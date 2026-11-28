"""Exact finite tests of the triple-to-four extension correction, compressed by affine orbits."""
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache
import sys

def eliminate(A,b):
    Z=[[F(x) for x in row]+[F(y)] for row,y in zip(A,b)]
    n=len(Z)
    for j in range(n):
        i=next(k for k in range(j,n) if Z[k][j])
        Z[j],Z[i]=Z[i],Z[j]
        pivot=Z[j][j]
        Z[j]=[v/pivot for v in Z[j]]
        for k in range(n):
            if k==j or not Z[k][j]:continue
            w=Z[k][j]
            Z[k]=[x-w*y for x,y in zip(Z[k],Z[j])]
    return [r[-1] for r in Z]

def check(n,D):
    a=F(D,n); b=a*F(D-1,n-1); c=b*F(D-2,n-5)
    w=2*c*c/(a-b);e=((D-3)*c-18*w)/(n-12)
    def shape(T):
        x,y,z=T
        v=(z-x)*pow((y-x)%n,-1,n)%n
        inv=pow(v,-1,n);u=pow((1-v)%n,-1,n)
        return min(v,inv,(1-v)%n,(1-inv)%n,u,(1-u)%n)
    AP=shape((0,1,2))
    shapes=sorted(set(shape((0,1,k)) for k in range(2,n))-{AP})
    ix={s:i for i,s in enumerate(shapes)}
    def types(K):return [shape(T) for T in combinations(K,3)]
    def sizes(K):
        par=ratio=0
        for x,y in combinations(K,2):
            z,t=(v for v in K if v!=x and v!=y)
            par+=int((x+y-z-t)%n==0)
            ratio+=int((2*(x-y)-(z-t))%n==0)+int((2*(x-y)+(z-t))%n==0)
        return par+ratio
    H=[];r=[]
    for s in shapes:
        T=(0,1,s);row=[0]*len(shapes);total=F(0)
        for x in range(n):
            if x in T:continue
            K=(*T,x);ts=types(K)
            if AP in ts:continue
            for t in ts:row[ix[t]]+=1
            total+=e+w*sizes(K)
        H.append(row);r.append((D-3)*c-total)
    g=eliminate(H,r)
    assert all(sum(k*h for k,h in zip(row,g))==z for row,z in zip(H,r))
    def desc(S):
        x,y=S
        direction=lambda z:min(z%n,(-z)%n)
        return (set(S),(x+y)*pow(2,-1,n)%n,{(2*x-y)%n,(2*y-x)%n},
                {(2*x+y)*pow(3,-1,n)%n,(x+2*y)*pow(3,-1,n)%n},direction(x-y))
    def dist(z):return min(z%n,(-z)%n)
    row=(0,1);s,m,es,ws,ds=desc(row)
    radius=F(0); perturb=F(0)
    for T in combinations(range(n),2):
        t,h,et,wt,dt=desc(T)
        if t==s:continue
        cross=len(s&et)+len(t&es)+int(m in t)+int(h in s)
        par=int(m==h)+int(ds==dt)
        ratio=len(es&et)+len(ws&wt)+int(ds==dist(2*dt))+int(dt==dist(2*ds))
        base=e+(c-e)*len(s&t)-e*cross+w*(2*par+ratio)
        K=tuple(s|t)
        if len(K)==3:
            z=0 if shape(K)==AP else c
        else:
            ts=types(K)
            if AP in ts:z=0
            else:
                delta=sum(g[ix[v]] for v in ts)
                perturb+=abs(delta)
                z=e+w*sizes(K)+delta
        radius+=abs(z-base)
    diag=b-2*c+e-8*w
    print('prime',n,'D',D,'triple orbits',len(shapes),'residual ratio',float(radius/diag),'correction row sum',float(perturb),'exact PSD by dominance',bool(diag>=radius))
    return diag>=radius

if __name__=='__main__':
    for z in sys.argv[1:] or ['101,4','167,5','251,6']:
        n,d=map(int,z.split(','))
        assert check(n,d)
