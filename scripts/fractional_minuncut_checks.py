"""Exact finite checks for the fractional signed-color-cover theorems.

Small enumerations check primal/dual equality directly, compare expected edge
cost to full enumeration of orders and flips, and execute the rounded integer-
weight MW witness algorithm. All calculations are exact rational/integer.
"""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from random import Random

from exact_round4 import beta, signed_objective


def global_cost(edges, y):
    return sum((w for (i,j),(w,sgn) in edges.items() if y[i] != sgn*y[j]),F(0))


def local_cost(edges, x):
    return sum((w*abs(x[i]-sgn*x[j]) for (i,j),(w,sgn) in edges.items()),F(0))


def best_coloring(n, edges):
    return min((global_cost(edges,y), y) for y in product((-1,1),repeat=n))


def min_beta_nonnegative(edges, p):
    return min(c/m for x in product((-1,0,1),repeat=len(p)) if any(x)
               for c,m in [signed_objective(edges,p,x)] if m>0)


def test_exact_identity(rng):
    games=check=0
    for n in range(1,6):
        for smp in range(8):
            edges={ij:(F(rng.randrange(4),rng.randrange(1,4)),rng.choice((-1,1)))
                   for ij in combinations(range(n),2)}
            U,y=best_coloring(n,edges)
            p=[sum((w for (u,v),(w,sgn) in edges.items() if i in (u,v) and y[u]!=sgn*y[v]),F(0))
               for i in range(n)]
            assert sum(p)==2*U
            for x in product((-1,0,1),repeat=n):
                if not any(x):continue
                c,m=signed_objective(edges,p,x)
                assert m<=c
                check+=1
            for _ in range(4):
                pp=[F(rng.randrange(1,10)) for i in range(n)]
                pp=[z/sum(pp) for z in pp]
                assert min_beta_nonnegative(edges,pp)<=2*U
            if U:
                p=[z/(2*U) for z in p]
                assert min_beta_nonnegative(edges,p)==2*U
            else:
                assert min_beta_nonnegative(edges,[F(1,n)]*n)==0
            games+=1
    # Balanced component gives zero for every strictly positive p, but closed
    # simplex can assign it zero mass and certify the unbalanced component.
    ed={(0,1):(F(1),-1),(1,2):(F(1),-1),(0,2):(F(1),-1),(3,4):(F(1),-1)}
    U,y=best_coloring(5,ed)
    assert U==1 and min_beta_nonnegative(ed,[F(1,5)]*5)==0
    p=[sum((w for (u,v),(w,sgn) in ed.items() if i in (u,v) and y[u]!=sgn*y[v]),F(0))/(2*U) for i in range(5)]
    assert min_beta_nonnegative(ed,p)==2
    return games,check


def order_probability(order, weights):
    rest=sum(weights)
    prob=F(1)
    for j in order:
        prob*=weights[j]/rest
        rest-=weights[j]
    return prob


def edge_first_cost(x, i, j, sgn):
    return F(abs(x[i]-sgn*x[j]),2)


def expected_order(edges, cols, weights, chosen):
    rest=set(range(len(cols)))-set(chosen)
    ans=F(0)
    for (i,j),(w,sgn) in edges.items():
        first=next((k for k in chosen if cols[k][i] or cols[k][j]),None)
        if first is not None:
            ans+=w*edge_first_cost(cols[first],i,j,sgn)
        else:
            rel=[k for k in rest if cols[k][i] or cols[k][j]]
            assert rel
            rr=sum(weights[k] for k in rel)
            ans+=w*sum(weights[k]*edge_first_cost(cols[k],i,j,sgn) for k in rel)/rr
    return ans


def derand_round(n, edges, cols, weights):
    # Consolidate equal vectors so the set list used by exact algorithms is small.
    merged={}
    for x,t in zip(cols,weights):
        if t:
            merged[x]=merged.get(x,F(0))+t
    cols=list(merged);weights=list(merged.values())
    assert all(sum(t for x,t in zip(cols,weights) if x[i])>=1 for i in range(n))
    chosen=[]
    prev=expected_order(edges,cols,weights,chosen)
    goal=prev
    for _ in range(len(cols)):
        rem=set(range(len(cols)))-set(chosen)
        rr=sum(weights[k] for k in rem)
        cand={k:expected_order(edges,cols,weights,chosen+[k]) for k in rem}
        assert sum(weights[k]*cand[k] for k in rem)/rr==prev
        j=min(rem,key=lambda k:(cand[k],k))
        assert cand[j]<=prev
        prev=cand[j];chosen.append(j)
    owner=[next(j for j in chosen if cols[j][i]) for i in range(n)]
    def expected_flips(fixed):
        ret=F(0)
        for (u,v),(w,sgn) in edges.items():
            a,b=owner[u],owner[v]
            if a==b:
                ret+=w*int(cols[a][u]!=sgn*cols[b][v])
            elif a in fixed and b in fixed:
                ret+=w*int(cols[a][u]*fixed[a]!=sgn*cols[b][v]*fixed[b])
            else:
                ret+=w/2
        return ret
    fixed={}
    assert expected_flips(fixed)==prev
    for k in set(owner):
        a=expected_flips({**fixed,k:-1});b=expected_flips({**fixed,k:1})
        assert (a+b)/2==prev
        fixed[k]= -1 if a<=b else 1
        prev=min(a,b)
    y=tuple(cols[owner[i]][i]*fixed[owner[i]] for i in range(n))
    cost=global_cost(edges,y)
    assert cost==prev and cost<=goal
    assert cost<=sum(t*local_cost(edges,x) for x,t in zip(cols,weights))/2
    return y,cost


def test_round(rng):
    instances=orders=0
    for n in range(2,5):
        for _ in range(5):
            ed={ij:(F(rng.randrange(5),rng.randrange(1,4)),rng.choice((-1,1)))
                for ij in combinations(range(n),2)}
            cols=[tuple(rng.choice((-1,0,1)) for j in range(n)) for k in range(3)]
            cols=[x for x in cols if any(x)]
            cols.append(tuple(rng.choice((-1,1)) for j in range(n)))
            weights=[F(rng.randrange(1,4),rng.randrange(1,5)) for x in cols]
            coverage=min(sum(t for x,t in zip(cols,weights) if x[i]) for i in range(n))
            weights=[t/coverage for t in weights]
            q=len(cols);order_mean=F(0);prob=F(0)
            for order in permutations(range(q)):
                pp=order_probability(order,weights);prob+=pp
                owner=[next(j for j in order if cols[j][i]) for i in range(n)]
                cond=F(0)
                for flips in product((-1,1),repeat=q):
                    y=tuple(cols[owner[i]][i]*flips[owner[i]] for i in range(n))
                    cond+=global_cost(ed,y)/2**q
                assert cond==expected_order(ed,cols,weights,list(order))
                order_mean+=pp*cond
                orders+=1
            assert prob==1 and order_mean==expected_order(ed,cols,weights,[])
            assert order_mean<=sum(t*local_cost(ed,x) for x,t in zip(cols,weights))/2
            _,got=derand_round(n,ed,cols,weights)
            assert got<=order_mean
            instances+=1
    return instances,orders


def run_mw(n,edges,C):
    m=len(edges)
    U,y=best_coloring(n,edges);Fopt=2*U
    assert m>0 and Fopt>0  # test instances are connected unbalanced
    labs=[x for x in product((-1,0,1),repeat=n) if any(x)]
    costs={x:local_cost(edges,x) for x in labs}
    assert min(costs.values())>0
    Q=(16*C*m*n).__ceil__();T=(32*C*m*(n-1).bit_length()).__ceil__()
    q=[F(1)]*n;sums=[F(0)]*n;selected=[]
    for k in range(T):
        p=[z/sum(q) for z in q]
        r=[1+(Q*z).__floor__() for z in p]
        rp=[F(v,sum(r)) for v in r]
        assert all(1<=v<=Q+1 for v in r)
        assert sum(abs(a-b) for a,b in zip(p,rp))<=F(2*n,Q)<=1/(8*C*m)
        ratios={x:costs[x]/sum(r[i] for i in range(n) if x[i]) for x in labs}
        best=min(ratios.values())
        # choose adversarial near-worst actual C-approximate witness, not exact min
        x=max((v for v in labs if ratios[v]<=C*best),key=lambda v:(ratios[v],v))
        a=[F(abs(v),costs[x]) for v in x]
        assert sum(p_i*a_i for p_i,a_i in zip(p,a))>=3/(4*C*Fopt)
        q=[value*(1-a_i/2) for value,a_i in zip(q,a)]
        sums=[u+v for u,v in zip(sums,a)]
        selected.append(x)
    h=min(sums)/T
    assert h>=1/(4*C*Fopt)
    weights=[1/(h*T*costs[x]) for x in selected]
    assert sum(t*costs[x] for t,x in zip(weights,selected))==1/h
    _,cost=derand_round(n,edges,selected,weights)
    assert U<=cost<=4*C*U
    return T,cost,U


def test_mw():
    instances=[(3,{(0,1),(1,2),(0,2)}),(4,{(0,1),(1,2),(0,2),(2,3)}),
               (4,set(combinations(range(4),2)))]
    loops=0
    for n,es in instances:
        ed={ij:(F(1),-1) for ij in es}
        for C in (F(1),F(3,2)):
            t,got,opt=run_mw(n,ed,C);loops+=t
            assert got>=opt
    return len(instances)*2,loops


if __name__=='__main__':
    rng=Random(333456)
    print('primal/dual exact signed games / ternary inequalities:',test_exact_identity(rng))
    print('fractional covers / fully enumerated priority orders:',test_round(rng))
    print('MW source cases / actual oracle calls:',test_mw())
    print('PASS: constructive finite replay of the fractional identity and witness reduction.')
