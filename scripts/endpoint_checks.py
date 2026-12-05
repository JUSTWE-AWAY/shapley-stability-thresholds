"""Finite exact checks for Proposition 37 and the one-center 7/4 barrier."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from exact_round4 import subsets, degree, cut, threshold, direct_price


def check_game(n,w,b,s):
    d=[degree(b,i) for i in range(n)]
    def dm(T):return sum(d[i] for i in T)
    def cm(T):return cut(w,T)+sum(s[i] for i in T)
    r=min(cm(T)/dm(T) for T in subsets(n) if dm(T))
    v,_,_=threshold(s,w,b)
    if r==0:
        assert v==0
        return None
    Z=[T for T in subsets(n) if cm(T)==r*dm(T)]
    for A in Z:
        for B in Z:
            assert A&B in Z and A|B in Z
    f=lambda T: bool(dm(T)) and dm(T)==cut(b,T)
    B=any(f(T) for T in Z)
    candidate=None
    for i in range(n):
        if not d[i]:continue
        Zi=[S for S in Z if i in S]
        if not Zi:continue
        T=frozenset.intersection(*Zi)
        assert T in Z and i in T
        if f(T):candidate=T;break
    assert B==(candidate is not None)==(v==3*r/4)
    if candidate is not None:
        assert direct_price(s,w,b,candidate,1)==v
    else:
        assert 3*r/2<2*v
    return B


def test_endpoint():
    rng=Random(20261203);out={None:0,False:0,True:0}
    for n in range(2,6):
        es=list(combinations(range(n),2))
        for k in range(16):
            b={e:F(rng.randrange(4),rng.randrange(1,4)) for e in es}
            if not any(b.values()):b[es[0]]=F(1)
            w={e:F(rng.randrange(4),rng.randrange(1,3)) for e in es}
            if k%4==0: w={}
            if k%2==0: s=[F(k%3,2)*degree(b,i) for i in range(n)]
            else:s=[F(rng.randrange(5),rng.randrange(1,4)) for i in range(n)]
            o=check_game(n,w,b,s);out[o]+=1
    assert all(out.values())
    return out


def test_center_barrier():
    tests=0
    for S,L,H in product((F(k,12) for k in range(0,25)),repeat=3):
        if S+L<F(4,3):continue
        lim=F(3,4)*min(2*L+H,2*S-F(2,3)+H)
        if lim<=0:continue
        for bp in (lim/3,lim):
            yes=3*(S+L+H)/ (4*(1+bp))
            Z=S+L+H
            assert yes>=Z/(1+Z)>=F(4,7)
            tests+=1
    assert F(3)*(F(5,6)+F(1,2))/(4*(1+F(3,4)))==F(4,7)
    return tests


if __name__=='__main__':
    print('endpoint games (zero / strict / exact-two):',test_endpoint())
    print('center inequalities:',test_center_barrier())
    print('PASS: finite exact endpoint and one-center checks')
