"""Build the moment matrix directly from four-site moments and check positivity.

Pure Python proves positive definiteness for the two small primes. NumPy supplies
an additional floating-point check when a larger prime is requested.
"""
from functools import cache
from itertools import combinations
import sys

DEN = 999 * 1000**4


def audit(q):
    assert q >= 7 and all(q % j for j in range(2, int(q**0.5) + 1))
    triples = {frozenset((x, (x+s)%q, (x+2*s)%q))
               for x in range(q) for s in range(1, q)}
    @cache
    def moment(vertices):
        n = len(vertices)
        if n >= 3 and any(frozenset(trip) in triples for trip in combinations(vertices, 3)):
            return 0
        if n < 4:
            return DEN // 1000**n
        a, b, c, d = sorted(vertices)
        correction = 0
        for u, v, s, t in ((a,b,c,d), (a,c,b,d), (a,d,b,c)):
            correction += 2 * ((u+v-s-t) % q == 0)
            for x,y in ((u-v,s-t),(s-t,u-v)):
                correction += ((2*x-y) % q == 0 or (2*x+y) % q == 0)
        return 999 + 2*correction

    mons = [frozenset(m) for k in range(3) for m in combinations(range(q), k)]
    matrix = [[moment(i|j) for j in mons] for i in mons]
    if q <= 11:
        # Fraction-free symmetric elimination. The successive pivots are the
        # leading principal minors. Sylvester's criterion is exact here.
        prev = 1
        for j in range(len(matrix)):
            pivot = matrix[j][j]
            assert pivot > 0
            for k in range(j+1, len(matrix)):
                for l in range(k, len(matrix)):
                    value, rem = divmod(pivot*matrix[k][l]-matrix[j][k]*matrix[j][l], prev)
                    assert rem == 0
                    matrix[k][l] = value
            prev = pivot
        print(f"q={q}, order={len(mons)}, every leading principal minor strictly positive (exact)")
    else:
        import numpy as np
        eig = np.linalg.eigvalsh(np.array(matrix, dtype=np.float64)/DEN)
        assert eig[0] > 0
        print(f"q={q}, order={len(mons)}, minimum eigenvalue {eig[0]:.12g} (floating point)")


if __name__ == "__main__":
    for prime in map(int, sys.argv[1:] or [7, 11]):
        audit(prime)
