"""Independent finite replay of Round 4. All assertions use exact Fraction; no solvers.

The game oracle evaluates the actual unordered pair and triple unanimity dividends
on both real coalition orientations; it does not use the formula being checked.
The tests are finite regression checks, not proofs of asymptotic complexity.
"""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random


def subsets(n, nonempty=False, proper=False):
    for z in range(1 if nonempty else 0, 2**n - int(proper)):
        yield frozenset(i for i in range(n) if z & (1 << i))


def pair(i, j):
    assert i != j
    return min(i, j), max(i, j)


def cut(w, T):
    return sum((v for (i, j), v in w.items() if (i in T) != (j in T)), F(0))


def degree(b, i):
    return sum((v for ij, v in b.items() if i in ij), F(0))


def direct_price(s, supply, penalty, T, orient):
    """Actual coalition: orient=0 anchor-out T; orient=1 complement including a."""
    n = len(s)
    anchor = n
    U = T if orient == 0 else frozenset(range(n + 1)) - T
    positive = {**supply, **{(i, anchor): z for i, z in enumerate(s)}}
    cost = sum((w * F(len(U.intersection(e)), 2) for e, w in positive.items()
                if 0 < len(U.intersection(e)) < 2), F(0))
    loss = sum((b * F(len(U.intersection((anchor, *e))), 3) for e, b in penalty.items()
                if 0 < len(U.intersection((anchor, *e))) < 3), F(0))
    return None if loss == 0 else cost / loss


def formula(s, w, b, T, orient):
    d = sum((degree(b, i) for i in T), F(0))
    e = cut(b, T)
    c = sum((s[i] for i in T), F(0)) + cut(w, T)
    den = 2*d if orient == 0 else d + 3*e
    return None if den == 0 else 3*c/den


def threshold(s, w, b, crosscheck=True):
    best = None
    for T in subsets(len(s)):
        for j in (0, 1):
            q = direct_price(s, w, b, T, j)
            if crosscheck:
                assert q == formula(s, w, b, T, j)
            if q is not None and (best is None or q < best[0]):
                best = q, T, j
    assert best is not None
    return best


def uniform(n, w, b, M):
    P = {(i, j): b for i, j in combinations(range(n), 2)}
    return [M*b*(n-1)]*n, P


def lo(M, g):
    return min(3*M/2, 3*(M+g)/4)


def up(M, g):
    return min(3*M/2, 6*M/5 + 3*g/5)


def min_uniform(n, w):
    return min((cut(w, T)/ (len(T)*(n-len(T))), tuple(sorted(T)))
               for T in subsets(n, True, True))


def test_uniform(rng):
    game_count = cuts = brackets = 0
    for n in range(2, 7):
        for sample in range(5):
            w = {e: F(rng.randrange(8), rng.randrange(1, 6))
                 for e in combinations(range(n), 2)}
            if sample == 0:
                w = {e:x for e,x in w.items() if 0 not in e}
            b, M = F(rng.randrange(1, 6), rng.randrange(1, 8)), F(rng.randrange(1, 11), 5)
            s, P = uniform(n, w, b, M)
            exact, _, _ = threshold(s, w, P)
            gamma0, _ = min_uniform(n, w)
            gamma = gamma0 / b
            assert lo(M, gamma) <= exact <= up(M, gamma)
            game_count += 1
            cuts += 2 * 2**n
            for T in subsets(n, True, True):
                if len(T) > n/2:
                    continue
                g = cut(w, T) / (b*len(T)*(n-len(T)))
                assert min(3*M/2, direct_price(s, w, P, T, 1)) <= up(M, g)
            for C in (F(1), F(3, 2), F(2), F(3), F(11)):
                rho = max(F(8, 5), 4*C/(2*C+1))
                assert 1 <= rho < 2
                for u in (F(0), F(1, 4), F(1, 2), F(1)):
                    v = gamma * (1+u*(C-1))
                    assert lo(M, v/C) <= exact <= up(M, v)
                    assert up(M, v) <= rho * lo(M, v/C)
                    brackets += 1
    return game_count, cuts, brackets


def tensor_graph(n, k, w):
    words = list(product(range(n), repeat=k))
    idx = {u: i for i, u in enumerate(words)}
    new = {}
    for i, u in enumerate(words):
        for h in range(k):
            for v in range(u[h]+1, n):
                t = u[:h] + (v,) + u[h+1:]
                new[pair(i, idx[t])] = w.get(pair(u[h], v), F(0))/n**(k+1)
    return words, idx, new


def sections(n, k, words, idx, T):
    for h in range(k):
        for z in product(range(n), repeat=k-1):
            yield frozenset(i for i in range(n)
                            if idx[z[:h]+(i,)+z[h:]] in T)


def test_tensor():
    tests = [(2, 2, {(0, 1): F(3, 5)}), (2, 3, {(0, 1): F(1)}),
             (3, 2, {(0, 1): F(1, 3), (0, 2): F(5, 2), (1, 2): F(3, 7)}),
             (3, 2, {(0, 1): F(2, 9)})]
    checks = decodes = 0
    rho, K = F(6, 5), F(14)
    for n, k, w in tests:
        words, idx, W = tensor_graph(n,k,w)
        N = len(words)
        P = {(i,j):F(1,N*(N-1)) for i,j in combinations(range(N),2)}
        sigma, A = min_uniform(n,w)
        A = frozenset(A)
        if len(A)*2 > n:
            A = frozenset(range(n)) - A
        R = frozenset(i for i,u in enumerate(words) if set(u)<=A)
        assert cut(W,R) == k*F(len(A),n)**(k-1)*cut(w,A)/n**2
        assert rho * (1+F(k,K)) < 2-F(3,2**(k+1))
        scales = (F(1),) if not sigma else (sigma/(4*K), sigma, 2*sigma)
        for a in scales:
            M = K*a
            s = [M/N]*N
            opt, _, _ = threshold(s, W, P)
            if sigma >= 2*M:
                assert opt == 3*M/2
            if sigma <= a:
                assert rho*opt < 3*M/2
            for T in subsets(N):
                p = F(len(T),N)
                sec = list(sections(n,k,words,idx,T))
                var = sum((F(len(A0),n)*(1-F(len(A0),n)) for A0 in sec),F(0))/n**(k-1)
                EE = sum((cut(w,A0)/n**2 for A0 in sec),F(0))/n**(k-1)
                assert EE == cut(W,T) and var >= p*(1-p)
                assert cut(P,T) == p*(1-p)*F(N,N-1)
                checks += 1
                z = direct_price(s,W,P,T,1)
                if z is not None and z < 3*M/2:
                    vals = [cut(w,A0)/(len(A0)*(n-len(A0))) for A0 in sec if 0<len(A0)<n]
                    assert vals and min(vals) < 2*M
                    decodes += 1
    return len(tests), checks, decodes


def signed_objective(edges, p, x):
    mass = sum((p[i]*abs(z) for i,z in enumerate(x)),F(0))
    cost = sum((w*abs(x[i]-sgn*x[j]) for (i,j),(w,sgn) in edges.items()),F(0))
    return cost, mass


def beta(edges, p):
    return min((c/m,x) for x in product((-1,0,1),repeat=len(p)) if any(x)
               for c,m in [signed_objective(edges,p,x)])


def symmetric_game(edges,p,M):
    n = len(p)
    b = {(2*i,2*i+1):v for i,v in enumerate(p)}
    s = [M*p[i//2] for i in range(2*n)]
    w = {}
    for (i,j),(v,sgn) in edges.items():
        for q in range(2):
            w[pair(2*i+q,2*j+(q if sgn==1 else 1-q))] = v
    return s,w,b


def test_symmetric(rng):
    game_count = checks = decodes = 0
    for n in range(1,6):
        for smp in range(4):
            edges = {ij:(F(rng.randrange(6),rng.randrange(1,5)),rng.choice((-1,1)))
                     for ij in combinations(range(n),2)}
            p = [F(rng.randrange(1,6),rng.randrange(1,5)) for i in range(n)]
            g,xopt = beta(edges,p)
            for M in (F(1,5),F(3),max(g,F(1,20))):
                s,w,b = symmetric_game(edges,p,M)
                actual,_,_ = threshold(s,w,b)
                assert actual == lo(M,g)
                game_count+=1
                T0 = frozenset(2*i+(z>0) for i,z in enumerate(xopt) if z)
                assert direct_price(s,w,b,T0,1)==3*(M+g)/4
                for T in subsets(2*n):
                    flip = frozenset(i^1 for i in T)
                    A = T-flip
                    x = tuple(int(2*i+1 in T)-int(2*i in T) for i in range(n))
                    cost,mass = signed_objective(edges,p,x)
                    assert mass==cut(b,T)==cut(b,A)
                    assert cost==cut(w,A)<=cut(w,T)
                    assert cut(w,T)==cut(w,flip)
                    near=direct_price(s,w,b,T,1)
                    if near is not None and near<3*M/2:
                        assert mass>0 and cost/mass<M
                        decodes+=1
                    checks+=1
                for C in (F(1),F(3,2),F(2),F(5),F(8)):
                    for u in (F(0),F(1,3),F(1)):
                        v=g*(1+u*(C-1))
                        assert lo(M,v/C)<=actual<=lo(M,v)<=2*C/(C+1)*lo(M,v/C)
    return game_count,checks,decodes


def lift_game(s,w,b,M,r):
    n=len(s)
    # Current b has integer weights and every vertex has positive penalty degree.
    blocks=[[] for _ in range(n)]
    bb={}
    for (i,j),m in b.items():
        assert m.denominator==1 and m>0
        for _ in range(int(m)):
            u=2*len(bb);v=u+1
            blocks[i].append(u);blocks[j].append(v);bb[(u,v)]=F(1)
    assert all(blocks) and all(s[i]==M*len(z) for i,z in enumerate(blocks))
    ss=[M]*(2*len(bb));W={}
    L=2*r*M*len(bb)+1
    for block in blocks:
        for v in block[1:]:
            W[pair(block[0],v)]=L
    for (i,j),z in w.items():
        if z:
            target=next(pair(a,c) for a in blocks[i] for c in blocks[j] if pair(a,c) not in bb)
            W[target]=z
    assert not set(W)&set(bb)
    return ss,W,bb,blocks


def test_lift():
    models=[]
    # Overlapping complete loss and reward case, including N=2 and doubled loss.
    for n in (2,3):
        w={ij:F(1+sum(ij),3) for ij in combinations(range(n),2)}
        b={ij:F(2) for ij in combinations(range(n),2)}
        M=F(7,5);s=[M*2*(n-1)]*n
        models.append((s,w,b,M))
    # All-negative source path and triangle; symmetric supply/penalty disjoint.
    for edges in ({(0,1):(F(1),-1),(1,2):(F(1),-1)},
                  {(i,j):(F(1),-1) for i,j in combinations(range(3),2)}):
        p=[sum((e[0] for ij,e in edges.items() if i in ij),F(0)) for i in range(3)]
        M=F(1,2)
        s,w,b=symmetric_game(edges,p,M)
        models.append((s,w,b,M))
    split_checks=0
    r=F(19,10)
    for s,w,b,M in models:
        ss,W,bb,blocks=lift_game(s,w,b,M,r)
        old,_,_=threshold(s,w,b)
        new,_,_=threshold(ss,W,bb)
        assert old==new
        for T in subsets(len(ss)):
            if any(0<len(T.intersection(z))<len(z) for z in blocks):
                for orient in (0,1):
                    price=direct_price(ss,W,bb,T,orient)
                    assert price is None or price>r*3*M/2
                split_checks+=1
            else:
                projected=frozenset(i for i,z in enumerate(blocks) if set(z)<=T)
                for orient in (0,1):
                    assert direct_price(ss,W,bb,T,orient)==direct_price(s,w,b,projected,orient)
    return len(models),split_checks


def min_uncut(n,w):
    W=sum(w.values(),F(0))
    return W-max(cut(w,T) for T in subsets(n))


def test_recursive(rng):
    charge_steps=0
    for n in range(3,7):
        for trial in range(5):
            w={ij:F(rng.randrange(5),rng.randrange(1,4)) for ij in combinations(range(n),2)}
            W=sum(w.values(),F(0))
            if not W:continue
            U=min_uncut(n,w)
            eta=max(F(1,19),U/W)
            rem=set(range(n));label={};total_bound=F(0);charged=F(0)
            while True:
                cur={ij:z for ij,z in w.items() if set(ij)<=rem and z>0}
                Wj=sum(cur.values(),F(0))
                if Wj<=eta*W:
                    for i in rem:label[i]=1
                    charged+=Wj
                    assert charged<=total_bound+eta*W
                    break
                vertices=sorted(i for i in rem if degree(cur,i)>0)
                rel={j:i for i,j in enumerate(vertices)}
                edges={pair(rel[i],rel[j]):(z,-1) for (i,j),z in cur.items()}
                p=[degree(cur,i) for i in vertices]
                g,x=beta(edges,p)
                assert g<=U/Wj
                selected={vertices[i] for i,z in enumerate(x) if z}
                assert selected
                for i,z in enumerate(x):
                    if z:label[vertices[i]]=z
                inside=sum((z for ij,z in cur.items() if set(ij)<=selected and label[ij[0]]==label[ij[1]]),F(0))
                border=cut(cur,selected)
                removed=sum((z for ij,z in cur.items() if set(ij)&selected),F(0))
                mass=sum((degree(cur,i) for i in selected),F(0))
                assert inside+border<=g*mass and mass<=2*removed
                assert g*mass<=2*U*removed/Wj
                charged+=inside+border;total_bound+=2*U*removed/Wj
                rem-=selected;charge_steps+=1
            actual=sum((z for (i,j),z in w.items() if label[i]==label[j]),F(0))
            assert actual<=charged
    return charge_steps


if __name__ == '__main__':
    rng=Random(20261203)
    print('uniform games / coalition-orientations / brackets:',test_uniform(rng))
    print('tensor source instances / all-section checks / blocker decodings:',test_tensor())
    print('symmetric signed games / projected sets / low-price decodings:',test_symmetric(rng))
    print('unit matching lift games / split sets screened:',test_lift())
    print('recursive MinUncut exact charging stages:',test_recursive(rng))
    print('PASS: all finite Fraction tests completed; no external complexity theorem tested.')
