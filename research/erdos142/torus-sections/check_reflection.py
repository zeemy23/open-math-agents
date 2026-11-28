"""Evaluate every affine vertex of the upper-cap reflection bound over Q(sqrt(2))."""
from itertools import combinations_with_replacement, product
from verifica_parametro import Surd, J, V, F, G, R, half, q as b, rr, ell

ZERO=Surd(0)
ONE=Surd(1)
ENDS=range(4)
PAIRS=list(combinations_with_replacement(ENDS,2))

def caps(u):
    return [(rr(u), half-ell(u)-b*(F-u)), (rr(u)-half+b*(G-u), -ell(u))]

def endsum(u, indices):
    ends=[x for interval in caps(u) for x in interval]
    return sum((ends[i] for i in indices),ZERO)

def reflection(intervals,t):
    # The endpoints used here lie between -1/2 and 1/2 and t between -1 and 1.
    return sum((max(ZERO,min(z,t-c+k)-max(a,t-d+k))
                for (a,z),(c,d) in product(intervals,repeat=2) for k in range(-2,3)),ZERO)

def certify():
    # For each u the convolution is affine between successive endpoint sums mod 1.
    # Along each such vertex it is affine in u until two endpoint sums coincide mod 1.
    breaks={ZERO,J}
    for left,right in combinations_with_replacement(PAIRS,2):
        at_zero=endsum(ZERO,left)-endsum(ZERO,right)
        at_j=endsum(J,left)-endsum(J,right)
        if at_j==at_zero: continue
        for k in range(-2,3):
            cut=J*(k-at_zero)/(at_j-at_zero)
            if ZERO<cut<J:breaks.add(cut)
    equal_at=set(PAIRS)
    for u in sorted(breaks):
        I=caps(u)
        target=b*(V-u)
        assert all(a<z for a,z in I)
        for edge in PAIRS:
            measured=reflection(I,endsum(u,edge))
            assert measured>=target
            if measured!=target:equal_at.discard(edge)
    assert equal_at
    print('critical heights:',len(breaks),'boundary functions per height:',len(PAIRS),'persistent equality:',sorted(equal_at))
    for u in sorted(breaks):
        print('  u =',u.a,'+',u.b,'sqrt(2)')
if __name__=='__main__':
    certify()
