"""Finite Fraction checks for Theorem 38 and its four-label Shapley counterexample."""
from fractions import Fraction as F
from itertools import combinations,product
from random import Random
from exact_round4 import pair,threshold,direct_price,cut,degree


def violates(q,typ,a,b):
    if typ==q: return a==b # Max-q-Cut equality violation
    return (b-a)%q!=typ


def full(q,edges,y):
    return sum((w*violates(q,t,y[i],y[j]) for (i,j),(w,t) in edges.items()),F(0))


def partial(q,edges,x):
    ans=F(0)
    for (i,j),(w,t) in edges.items():
        u,v=x[i],x[j]
        if u is not None and v is not None:ans+=w*violates(q,t,u,v)
        elif u is not None or v is not None:ans+=w*(F(1,q) if t==q else F(q-1,q))
    return ans


def test():
    rng=Random(38);cases=checks=0
    for q in (2,3,4):
        for n in (2,3,4):
            for _ in range(5):
                ed={ij:(F(rng.randrange(1,4),rng.randrange(1,4)),rng.randrange(q+1))
                    for ij in combinations(range(n),2)}
                U,y=min((full(q,ed,y),y) for y in product(range(q),repeat=n))
                p=[sum((w*violates(q,t,y[u],y[v])/2 for (u,v),(w,t) in ed.items() if i in (u,v)),F(0))
                   for i in range(n)]
                assert sum(p)==U
                for x in product((None,*range(q)),repeat=n):
                    c=partial(q,ed,x);mass=sum(p[i] for i,a in enumerate(x) if a is not None)
                    assert mass<=c
                    if U and mass: assert c/(mass/U)>=U
                    # exact averaging of replacements from the cyclic action
                    av=sum(full(q,ed,tuple(y[i] if a is None else (a+g)%q for i,a in enumerate(x))) for g in range(q))/q
                    out=sum((w*violates(q,t,y[i],y[j]) for (i,j),(w,t) in ed.items()
                             if x[i] is None and x[j] is None),F(0))
                    assert av==out+c and U<=av
                    checks+=1
                cases+=1
    return cases,checks


def counterexample():
    q=4;ed={(0,1):(F(1),0),(1,2):(F(1),0),(0,2):(F(1),2)}
    U=min(full(q,ed,y) for y in product(range(q),repeat=3));assert U==1
    beta=min(partial(q,ed,x)/sum(a is not None for a in x)
             for x in product((None,*range(q)),repeat=3) if any(a is not None for a in x))
    assert beta==F(1,3)
    w={pair(q*i+r,q*j+(r+t)%q):v for (i,j),(v,t) in ed.items() for r in range(q)}
    b={pair(q*i+r,q*i+s):F(1) for i in range(3) for r,s in combinations(range(q),2)}
    M=F(1,10);spokes=[M*(q-1)]*12
    T=frozenset(q*i+r for i in range(3) for r in (0,2))
    assert cut(w,T)==0 and cut(b,T)/sum(degree(b,i) for i in T)==F(2,3)
    assert direct_price(spokes,w,b,T,1)==M
    found,_,_=threshold(spokes,w,b)
    assert found<=M<F(3,2)*M
    return beta,found


if __name__=='__main__':
    print('transitive CSP cases / exact partial and rotation checks:',test())
    print('four-label counterexample (local ratio, anchored threshold):',counterexample())
    print('PASS: finite Fraction replay; no new complexity result inferred from enumerations')
