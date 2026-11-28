"""Verify the cyclic three-progression level-two pseudomoment certificate by exact arithmetic."""
from fractions import Fraction as F
from itertools import combinations
import sys

def check(n, p=F(1,1000)):
    assert n>=7 and all(n%i for i in range(2,int(n**.5)+1))
    inv2=pow(2,-1,n);inv3=pow(3,-1,n)
    direction=lambda x:min(x%n,(-x)%n)
    pairs=list(combinations(range(n),2))
    def describe(S):
        a,b=S
        return (frozenset(S),(a+b)*inv2%n,{(2*a-b)%n,(2*b-a)%n},
                {(2*a+b)*inv3%n,(a+2*b)*inv3%n},direction(a-b))
    desc={S:describe(S) for S in pairs}
    e=p**4;c=p**3;b=p**2
    w=2*p**5/(1-p);u2=p**3*(1-p)
    def both(T,U):
        s,ms,es,ws,ds=desc[T]
        t,mt,et,wt,dt=desc[U]
        crossings=len(s&et)+len(t&es)+int(ms in t)+int(mt in s)
        par=int(ms==mt)+int(ds==dt)
        ratio=len(es&et)+len(ws&wt)+int(ds==direction(2*dt))+int(dt==direction(2*ds))
        base=e+u2*len(s&t)-e*crossings+w*(2*par+ratio)
        return base,(crossings,par,ratio)
    def canonical(K):
        seq=sorted(K)
        if len(seq)==2:return b
        aps=sum(int((a+c-2*z)%n==0) for z in seq for a,c in combinations([x for x in seq if x!=z],2))
        if len(seq)==3:return 0 if aps else p**3
        # Compute the two genuinely symmetric four-site counts directly.
        par=ratio=0
        for ab in combinations(seq,2):
            cd=[t for t in seq if t not in ab]
            par+=int((sum(ab)-sum(cd))%n==0)
            ratio+=int(direction(2*(ab[0]-ab[1]))==direction(cd[0]-cd[1]))
        assert par%2==0
        return 0 if aps else e+w*(par+ratio)
    # Affine maps act transitively on unordered pairs. Checking all pairs against
    # the fixed row {0,1} therefore checks the whole matrix and diagonal dominance.
    row=(0,1)
    rad=F(0)
    shared=disjoint=0
    cov=b-both(row,row)[0]
    for S in pairs:
        base,counts=both(row,S)
        K=set(row)|set(S)
        actual=canonical(K)
        if S==row:continue
        if len(K)==4:
            independent=sum((x+z-2*y)%n==0 for y in K for x,z in combinations(K-{y},2))
            assert counts[0]==independent
        error=abs(base-actual)
        if error:
            if len(K)==3:shared+=1
            else:disjoint+=1
            rad+=error
    assert cov==p**2-e-2*u2-8*w
    assert shared<=36 and disjoint<=312
    assert cov>rad and cov>F(99,100)*p**2
    print('prime',n,'shared exceptions',shared,'disjoint exceptions',disjoint,'residual diagonal',cov,'radius',rad)

if __name__=='__main__':
    for p in map(int,sys.argv[1:] or [7,11,17,29,43,97]):check(p)
