"""Check the affine-fibre fourth-moment identity by exact finite enumeration."""
from collections import Counter
from fractions import Fraction
from itertools import product


def difference_energy(points, moduli):
    counts = Counter(
        tuple((x - y) % n for x, y, n in zip(a, b, moduli))
        for a in points for b in points
    )
    return sum(count * count for count in counts.values())


def excess(points, moduli):
    order = 1
    for modulus in moduli:
        order *= modulus
    return Fraction(order * difference_energy(points, moduli), len(points) ** 4) - 1


def progression_free(points, moduli, length):
    points = set(points)
    for base in points:
        for second in points - {base}:
            if all(
                tuple((x + j * (y - x)) % n for x, y, n in zip(base, second, moduli))
                in points for j in range(2, length)
            ):
                return False
    return True


def check_case(q, rows, p, seed, length):
    outer = [(x,) for x in rows]
    inner = [(x,) for x in seed]
    assert progression_free(outer, (q,), length)
    assert progression_free(inner, (p,), length)
    outer_fourth = excess(outer, (q,))
    inner_fourth = excess(inner, (p,))
    inner_second = Fraction(p, len(seed)) - 1
    e = len(rows)
    term1 = Fraction(q, e ** 3) * inner_fourth
    term2 = Fraction(q, e ** 2 * (p - 1)) * inner_second ** 2
    prediction = outer_fourth + term1 + Fraction(2 * (e - 1), e) * term2

    maps = [(a, b) for a in range(1, p) for b in range(p)]
    total, samples = Fraction(), 0
    for family in product(maps, repeat=e):
        points = [
            (x, (a * y + b) % p)
            for x, (a, b) in zip(rows, family) for y in seed
        ]
        assert progression_free(points, (q, p), length)
        fourth = excess(points, (q, p))
        assert fourth >= outer_fourth + max(term1, term2)
        total += fourth
        samples += 1
    actual = total / samples
    assert actual == prediction
    print(f"k={length}, Q={q}, P={p}, {samples} choices, exact mean J4={actual}")
    return samples


if __name__ == "__main__":
    cases = [
        (3, (0, 1), 5, (0, 2), 3),
        (5, (0, 1), 7, (0, 1, 3), 3),
        (7, (0, 1, 3), 5, (2,), 3),
        (7, (0, 1, 2), 5, (0, 1, 2), 4),
    ]
    samples = sum(check_case(*case) for case in cases)
    print(f"Verified all {samples} choices.")
