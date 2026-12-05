"""Independent exact finite checks for Round 3 (stdlib Fraction; no frozen-code import).

Enumeration is only a small-instance oracle.  The production-style star separation
uses weighted independent set, and is polynomial for the degree-two path/cycle case.
The universal theorems and complexity reductions are mathematical, not finite tests.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product, permutations
from math import lcm
import random
import sys


def pairs(n):
    return list(combinations(range(n), 2))


def bit(mask, i):
    return (mask >> i) & 1


def mask_of(vertices):
    return sum(1 << i for i in vertices)


class Game:
    def __init__(self, n, s, w, b):
        self.n = n
        self.s = tuple(map(F, s))
        self.w = {tuple(sorted(e)): F(q) for e, q in w.items() if q}
        self.b = {tuple(sorted(e)): F(q) for e, q in b.items() if q}
        assert len(self.s) == n and all(q >= 0 for q in self.s)
        assert all(0 <= i < j < n and q > 0 for g in (self.w, self.b) for (i, j), q in g.items())
        self.dw = self.degrees(self.w)
        self.db = self.degrees(self.b)

    def degrees(self, g):
        d = [F(0)] * self.n
        for (i, j), q in g.items():
            d[i] += q
            d[j] += q
        return d

    def components(self, mask):
        c = sum((q for i, q in enumerate(self.s) if bit(mask, i)), F(0))
        c += sum((q for (i, j), q in self.w.items() if bit(mask, i) != bit(mask, j)), F(0))
        d = sum((q for i, q in enumerate(self.db) if bit(mask, i)), F(0))
        inside = sum((q for (i, j), q in self.b.items() if bit(mask, i) and bit(mask, j)), F(0))
        return c, d, inside

    def slack(self, lam, orientation, mask):
        c, d, inside = self.components(mask)
        q = d if orientation == 0 else 2*d-3*inside
        return c/2-lam*q/3

    def ratio(self, orientation, mask):
        c, d, inside = self.components(mask)
        q = d if orientation == 0 else 2*d-3*inside
        return 3*c/(2*q) if q else None

    def relaxed(self, lam, mask):
        c, d, _ = self.components(mask)
        correction = sum((min(self.w.get(e, 0), lam*b) for e, b in self.b.items()
                          if bit(mask, e[0]) and bit(mask, e[1])), F(0))
        return c/2-2*lam*d/3+correction

    def relaxed_direct(self, lam, mask):
        a = sum(((self.s[i]+self.dw[i])/2-2*lam*self.db[i]/3
                 for i in range(self.n) if bit(mask, i)), F(0))
        return a-sum((max(self.w.get(e, 0)-lam*self.b.get(e, 0), 0)
                      for e in self.w.keys() | self.b.keys()
                      if bit(mask, e[0]) and bit(mask, e[1])), F(0))

    def relaxed_ratio(self, mask):
        c, d, _ = self.components(mask)
        if not d:
            return None
        lo, rlo = F(0), c/2
        if not rlo:
            return lo
        breaks = sorted({self.w.get(e, 0)/b for e, b in self.b.items()
                         if self.w.get(e, 0) and bit(mask, e[0]) and bit(mask, e[1])})
        for hi in breaks:
            rhi = self.relaxed(hi, mask)
            if rhi <= 0:
                return lo+rlo*(hi-lo)/(rlo-rhi)
            lo, rlo = hi, rhi
        return lo+3*rlo/(2*d)

    def all_thresholds(self):
        out, true, relax = [], [], []
        for mask in range(1 << self.n):
            r0 = self.ratio(0, mask)
            r1 = self.ratio(1, mask)
            rr = self.relaxed_ratio(mask)
            if r0 is not None:
                out.append((r0, mask))
                relax += [(r0, mask, 0), (rr, mask, 1)]
                true += [(r0, mask, 0), (r1, mask, 1)]
        return min(out)[0], min(true)[0], min(relax)[0]

    def actual_random_order_slacks(self, lam):
        # Definition from permutations, for small n only; anchor index n.
        rewards = [(mask_of((self.n, i)), q) for i, q in enumerate(self.s)]
        rewards += [(mask_of(e), q) for e, q in self.w.items()]
        rewards += [(mask_of((*e, self.n)), -lam*q) for e, q in self.b.items()]
        worth = [sum((q for e, q in rewards if e & z == e), F(0))
                 for z in range(1 << (self.n+1))]
        phi = [F(0)]*(self.n+1)
        orders = list(permutations(range(self.n+1)))
        for order in orders:
            z = 0
            for i in order:
                zz = z | (1 << i)
                phi[i] += worth[zz]-worth[z]
                z = zz
        phi = [q/len(orders) for q in phi]
        assert sum(phi) == worth[-1]
        return [sum((q for i, q in enumerate(phi) if bit(z, i)), F(0))-worth[z]
                for z in range(1 << (self.n+1))]


def solve_mwis(weights, edges, degree_two=False):
    """Return exact value and bitmask. DP for maximum degree <=2, branch for tiny general tests."""
    weights = tuple(map(F, weights))
    n = len(weights)
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    assert not degree_two or all(len(x) <= 2 for x in adj)

    def path_dp(order):
        before = prev = (F(0), 0)
        for i in order:
            before, prev = prev, max(prev, (before[0]+weights[i], before[1] | 1 << i))
        return prev

    seen = set()
    total, chosen = F(0), 0
    for seed in range(n):
        if seed in seen:
            continue
        comp, todo = set(), [seed]
        while todo:
            i = todo.pop()
            if i in comp:
                continue
            comp.add(i)
            todo.extend(adj[i]-comp)
        seen |= comp
        if all(len(adj[i]) <= 2 for i in comp):
            end = [i for i in comp if len(adj[i]) <= 1]
            start = min(end) if end else min(comp)
            order, prev = [start], None
            while True:
                neighbors = adj[order[-1]]-{prev, start}
                if not neighbors:
                    break
                j = min(neighbors)
                prev = order[-1]
                order.append(j)
            assert len(order) == len(comp)
            if end:
                value, picked = path_dp(order)
            else:
                a = path_dp(order[1:])
                v, z = path_dp(order[2:-1])
                value, picked = max(a, (v+weights[start], z | 1 << start))
        else:
            neigh = {i: mask_of(adj[i]) for i in comp}

            @lru_cache(None)
            def rec(active):
                if not active:
                    return F(0), 0
                i = max((i for i in comp if bit(active, i)), key=lambda j: (neigh[j] & active).bit_count())
                a = rec(active & ~(1 << i))
                v, z = rec(active & ~(1 << i) & ~neigh[i])
                return max(a, (v+weights[i], z | 1 << i))

            value, picked = rec(mask_of(comp))
        total += value
        chosen |= picked
    assert all(not (bit(chosen, i) and bit(chosen, j)) for i, j in edges)
    assert total == sum((weights[i] for i in range(n) if bit(chosen, i)), F(0))
    return total, chosen


def soft_mwis(unaries, penalties, degree_two=False):
    """Twice-subdivision transfer, decoding original terminals."""
    weights = list(unaries)
    n = len(weights)
    edges = []
    for (i, j), p in penalties.items():
        a, b = len(weights), len(weights)+1
        weights += [p, p]
        edges.extend([(i, a), (a, b), (b, j)])
    value, chosen = solve_mwis(weights, edges, degree_two=degree_two)
    return value-sum(penalties.values(), F(0)), chosen & ((1 << n)-1)


def star_separate(g, lam, degree_two=False):
    """Exact actual violation or None, center index n-1; no coalition enumeration."""
    c = g.n-1
    assert all(j == c for i, j in g.w) and all(j < c for i, j in g.b)
    w = [g.w.get((i, c), F(0)) for i in range(c)]
    a0 = [(g.s[i]+g.dw[i])/2-lam*g.db[i]/3 for i in range(c)]
    a1 = [(g.s[i]+g.dw[i])/2-2*lam*g.db[i]/3 for i in range(c)]
    ac = (g.s[c]+g.dw[c])/2

    def answer(o, z):
        q = g.slack(lam, o, z)
        return (o, z) if q < 0 else None

    z = mask_of(i for i in range(c) if a0[i] < 0)
    if ans := answer(0, z):
        return ans
    z = (1 << c) | mask_of(i for i in range(c) if a0[i]-w[i] < 0)
    if ans := answer(0, z):
        return ans
    for i in range(c):
        if a1[i] < 0:
            return answer(1, 1 << i)
    q, z = soft_mwis([w[i]-a1[i] for i in range(c)],
                     {e: lam*b for e, b in g.b.items()}, degree_two)
    assert ac-q == g.slack(lam, 1, z | (1 << c))
    return answer(1, z | (1 << c))


def star_threshold(g, degree_two=False):
    """Rational bisection with decoded exact critical coalition."""
    if not g.b:
        return None, None
    denom = lcm(*(q.denominator for q in [*g.s, *g.w.values(), *g.b.values()]))
    B = int(denom*sum(g.b.values(), F(0)))
    W = int(denom*(sum(g.s, F(0))+sum(g.w.values(), F(0))))
    lo, hi = F(0), F(3*W+1)
    assert star_separate(g, lo, degree_two) is None
    assert star_separate(g, hi, degree_two) is not None
    while hi-lo >= F(1, (4*B)**2):
        mid = (lo+hi)/2
        if star_separate(g, mid, degree_two) is None:
            lo = mid
        else:
            hi = mid
    witness = star_separate(g, hi, degree_two)
    root = g.ratio(*witness)
    assert lo <= root < hi and star_separate(g, root, degree_two) is None
    assert g.slack(root, *witness) == 0 and g.slack(root+1, *witness) < 0
    return root, witness


def star_from_conflict(n, b, s, spoke, reward=F(1,4)):
    return Game(n+1, s+[spoke], {(i,n):reward for i in range(n)}, b)


def matching_sharp(m, h=F(1,5)):
    n = 2*m
    return star_from_conflict(n, {(2*i,2*i+1):1 for i in range(m)}, [F(1)]*n, h, F(1))


def path_padding(edges, start, t):
    for ix in range(t):
        a = start+3*ix
        edges[(a,a+1)] = edges[(a+1,a+2)] = 1
    return start+3*t


def decision_reduction(n, edges, K, weights=None):
    assert n > 0 and K > 0
    weights = list(weights or [1]*n)
    A = max(weights)
    b = dict.fromkeys(edges,1)
    d = [sum(i in e for e in b) for i in range(n)]
    assert all(d)
    t=n+1
    N=path_padding(b,n,t)
    weights += [A]*(3*t)
    Kp=K+2*A*t
    d = [sum(i in e for e in b) for i in range(N)]
    delta=F(1,4*A)
    w=delta*A
    s=[w-2*delta*weights[i]+F(4*d[i],3) for i in range(N)]
    Ac=delta*(F(Kp)-F(1,2))
    return star_from_conflict(N,b,s,2*Ac-N*w,w)


def value_reduction(n, edges):
    b = dict.fromkeys(edges,1)
    d = [sum(i in e for e in b) for i in range(n)]
    dummy = set()
    nxt=n
    for i in range(n):
        for _ in range(3-d[i]):
            b[(i,nxt)] = 1
            dummy.add(nxt)
            nxt += 1
    N=path_padding(b,nxt,4*n)
    d = [sum(i in e for e in b) for i in range(N)]
    delta=F(1,4)
    s=[F(4*d[i],3)+(delta if i in dummy else -delta) for i in range(N)]
    Ac=delta*(8*n+F(n,8))
    return star_from_conflict(N,b,s,2*Ac-N*delta,delta)


def f_value(x):
    return F(1,4)*(x-F(1,8))/(2*x+F(16,3))


def brute_q(weights, penalties):
    return max((sum((F(q) for i,q in enumerate(weights) if bit(z,i)),F(0))-
                sum((F(q) for (i,j),q in penalties.items() if bit(z,i) and bit(z,j)),F(0)),z)
               for z in range(1 << len(weights)))


def brute_alpha(n, edges, weights=None):
    weights=weights or [1]*n
    return max(sum(weights[i] for i in range(n) if bit(z,i)) for z in range(1 << n)
               if all(not (bit(z,i) and bit(z,j)) for i,j in edges))


def test_general(rng):
    for n in range(2,6):
        for _ in range(6):
            w={e:F(rng.randint(0,5), rng.randint(1,3)) for e in pairs(n)}
            b={e:F(rng.randint(0,4), rng.randint(1,3)) for e in pairs(n)}
            if not any(b.values()):
                b[(0,1)]=1
            g=Game(n,[F(rng.randint(0,6),2) for _ in range(n)],w,b)
            lam=F(rng.randint(0,6),3)
            direct=g.actual_random_order_slacks(lam)
            for z in range(1 << n):
                assert g.slack(lam,0,z)==direct[z]
                assert g.slack(lam,1,z)==direct[((1 << (n+1))-1)^z]
                assert g.relaxed(lam,z)==g.relaxed_direct(lam,z)>=g.slack(2*lam,0,z)
            o,t,r=g.all_thresholds()
            assert r <= t <= o <= 2*r
    print('GENERAL: 24 seeded rational games; every coalition vs random-order Shapley, exact three thresholds, retained interaction identity.', flush=True)


def test_gadgets(rng):
    for n in range(2,6):
        for _ in range(14):
            w=[F(rng.randint(-4,6),2) for _ in range(n)]
            b={e:F(rng.randint(0,6),3) for e in pairs(n) if rng.random()<.45}
            val,z=soft_mwis(w,b)
            assert val==brute_q(w,b)[0]
            got=sum((q for i,q in enumerate(w) if bit(z,i)),F(0))-sum((q for (i,j),q in b.items() if bit(z,i) and bit(z,j)),F(0))
            assert val == got
    for n in range(2,8):
        for ring in (False, True):
            if ring and n < 3: continue
            w=[F(rng.randint(-2,6),3) for _ in range(n)]
            b={(i,i+1):F(rng.randint(0,3),2) for i in range(n-1)}
            if ring: b[(0,n-1)]=F(3,2)
            assert soft_mwis(w,b,True)[0]==brute_q(w,b)[0]
    print('GADGET: 56 general signed-unary examples and 11 weighted path/cycle examples, exact MWIS decoded value matches enumeration.',flush=True)


def test_star(rng):
    for m in range(1,6):
        h=F(1,5)
        g=matching_sharp(m,h)
        o,t,r=g.all_thresholds()
        assert (o,t,r)==(F(3,2)+3*h/(4*m),F(3,2),F(3,4)+3*h/(8*m))
        assert star_threshold(g,True)[0]==t
        print(f'SHARP m={m}: out={o}, true={t}, relax={r}, ratio={t/r}',flush=True)
    for m in (10,40):
        assert star_threshold(matching_sharp(m),True)[0] == F(3,2)
    for n in range(2,8):
        for _ in range(5):
            s=[F(rng.randint(0,8),3) for _ in range(n)]
            w={(i,n):F(rng.randint(1,4),2) for i in range(n)}
            b={(i,i+1):rng.randint(1,3) for i in range(n-1)}
            if n >= 3 and rng.random()<.5: b[(0,n-1)]=rng.randint(1,3)
            g=Game(n+1,s+[F(rng.randint(0,6),3)],w,b)
            assert star_threshold(g,True)[0]==g.all_thresholds()[1]
    print('STAR: matching families m=1..5 enlarged to m=10,40 by path DP; 30 exact random degree-two threshold/witness checks.',flush=True)


def test_hardness(rng):
    decisions=values=weighted=0
    for n in range(1,5):
        all_e=pairs(n)
        for flags in range(1 << len(all_e)):
            edges=[e for j,e in enumerate(all_e) if bit(flags,j)]
            alpha=brute_alpha(n,edges)
            d=[sum(i in e for e in edges) for i in range(n)]
            if all(d):
                for K in range(1,n+1):
                    g=decision_reduction(n,edges,K)
                    bad=star_separate(g,F(1))
                    assert bool(bad)==(alpha>=K)
                    if bad:
                        assert g.slack(F(1),*bad)<0 and bad[0]==1 and bit(bad[1],g.n-1)
                    decisions+=1
                a=[rng.randint(0,4) for _ in range(n)]
                if max(a)>0:
                    K=rng.randint(1,sum(a)+1)
                    g=decision_reduction(n,edges,K,a)
                    assert bool(star_separate(g,F(1)))==(brute_alpha(n,edges,a)>=K)
                    weighted+=1
            g=value_reduction(n,edges)
            want=1-f_value(F(alpha,n))
            got,wit=star_threshold(g)
            assert F(7,8)<got<1 and want==got and all(q>0 for q in g.s)
            assert wit[0]==1 and bit(wit[1],g.n-1) and g.slack(got,*wit)==0
            values+=1
    print(f'HARDNESS: {decisions} unweighted and {weighted} weighted decision reductions; all {values} labelled simple graphs up to 4 vertices, exact value-encoding thresholds.',flush=True)


def base_cut(n,w,z):
    return sum((q for (i,j),q in w.items() if bit(z,i)!=bit(z,j)),F(0))


def tensor_game(n,w,k,M):
    v=list(product(range(n),repeat=k))
    idx={x:i for i,x in enumerate(v)}
    W={}
    for x,i in idx.items():
        for d in range(k):
            for a in range(x[d]+1,n):
                q=w.get((x[d],a),0)
                if q:
                    y=x[:d]+(a,)+x[d+1:]
                    W[(i,idx[y])]=F(q,n**(k+1))
    N=len(v)
    return Game(N,[M/N]*N,W,dict.fromkeys(pairs(N),F(1,N*(N-1)))),v


def test_tensor(rng):
    count=0
    for n,k in ((2,2),(3,2)):
        for _ in range(3):
            w={e:F(rng.randint(1,8)) for e in pairs(n)}
            sigma,A=min((base_cut(n,w,z)/F(z.bit_count()*(n-z.bit_count())),z)
                        for z in range(1,(1<<n)-1))
            if A.bit_count()>n/2: A^=(1<<n)-1
            a=sigma
            K=16
            g,v=tensor_game(n,w,k,K*a)
            N=g.n
            for z in range(1<<N):
                p=F(z.bit_count(),N)
                W=base_cut(N,g.w,z)
                assert W>=sigma*p*(1-p)
                sections=F(0)
                for d in range(k):
                    for others in product(range(n),repeat=k-1):
                        sect=mask_of(i for i in range(n) if bit(z,v.index(others[:d]+(i,)+others[d:])))
                        sections+=base_cut(n,w,sect)/n**(k+1)
                assert W==sections
            T=mask_of(i for i,x in enumerate(v) if all(bit(A,a) for a in x))
            p0=F(A.bit_count(),n)
            assert base_cut(N,g.w,T)==k*p0**(k-1)*base_cut(n,w,A)/n**2
            yes_bound=g.ratio(1,T)
            assert F(4,3)*yes_bound< F(3,2)*K*a
            g_no,_=tensor_game(n,w,k,sigma/2)
            assert g_no.all_thresholds()[1]==F(3,4)*sigma
            count+=1
    print(f'TENSOR: {count} exact Cartesian-product instances; all subsets checked for coordinate energy and variance lower bound; yes/no gap ratios.',flush=True)


def test_multicut(rng):
    count=0
    for _ in range(8):
        n=6
        demand={(0,1):1,(2,3):1,(4,5):1}
        w={e:F(rng.randint(0,4)) for e in pairs(n) if e not in demand}
        full=dict(w)
        A=mask_of(i for i in range(n) if i%2==0)
        C=base_cut(n,w,A)
        if not C: continue
        K=64
        D=len(demand)
        M=K*C/D
        zeta=C/n
        removed=F(0)
        marked=set()
        while 8*len(marked)<7*D:
            d=[sum(i in e for e in demand) for i in range(n)]
            g=Game(n,[M*q+zeta for q in d],w,demand)
            result=min((g.ratio(o,T),o,T) for T in range(1<<n) for o in range(2)
                       if g.ratio(o,T) is not None)
            root,o,T=result
            assert root<F(3,2)*M and o==1
            crossed={e for e in demand if bit(T,e[0])!=bit(T,e[1])}
            cost=base_cut(n,w,T)
            assert crossed and cost<M*len(crossed)
            # Verify the inference on every potentially qualifying coalition, not just chosen ones.
            for Z in range(1<<n):
                q=g.ratio(1,Z)
                if q is not None and q<F(3,2)*M:
                    k=sum(bit(Z,i)!=bit(Z,j) for i,j in demand)
                    assert k>0 and base_cut(n,w,Z)<M*k
            removed+=cost
            w={e:q for e,q in w.items() if bit(T,e[0])==bit(T,e[1])}
            demand={e:q for e,q in demand.items() if e not in crossed}
            marked|=crossed
        assert removed<=M*D
        assert removed==sum(full.values(),F(0))-sum(w.values(),F(0))
        count+=1
    print(f'MULTICUT: {count} small complete-side examples, exact local witness inequalities and iterative cost charging.',flush=True)


def main():
    assert sys.version_info >= (3,9)
    seed=20261202
    rng=random.Random(seed)
    print(f'Python {sys.version.split()[0]}; Fraction arithmetic; seed={seed}',flush=True)
    test_general(rng)
    test_gadgets(rng)
    test_star(rng)
    test_hardness(rng)
    test_tensor(rng)
    test_multicut(rng)
    print('PASS — independent finite checks only; complexity and universal proofs are mathematical statements.',flush=True)


if __name__=='__main__':
    main()
