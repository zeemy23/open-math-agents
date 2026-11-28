"""Check each finite modified polygon using Deldor14's pinned exact torus checker."""
from dataclasses import dataclass
from itertools import product

import verifica_parametro as base
from verifica_poligono import excludes, projected_vertices


@dataclass(frozen=True)
class Fibre(base.Cell):
    # A finite dyadic truncation uses right and left limits at its jump heights.
    plateaus: tuple
    single_tent: bool

    def edges(self, height):
        if self.layer == "L":
            return super().edges(height)
        u = height - base.half
        shift = base.Surd(0)
        if self.single_tent:
            shift = base.q * base.positive(min(u - base.J, base.V - u))
        else:
            for start, end in self.plateaus:
                if base.half + start <= self.a and self.b <= base.half + end:
                    shift = base.q * (u - start)
                    break
        f = base.q * base.positive(base.F - u)
        g = base.q * base.positive(base.G - u) + shift
        v = base.q * base.positive(base.V - u) / 2 - shift / 2
        if self.layer == "+":
            return base.rr(u), base.half - base.ell(u) - max(f, v)
        return base.rr(u) - base.half + g, -base.ell(u) - v


def verify(depth=None):
    zero = base.Surd(0)
    cuts = [] if depth is None else [
        base.V - (base.V - base.J) / (2 ** i) for i in range(depth + 1)
    ]
    plateaus = tuple(zip(cuts, cuts[1:]))
    offsets = sorted({zero, base.J, base.F, base.V, base.G, base.R, *cuts})
    lower = [zero, base.R, base.Surd(base.half)]
    upper = [base.half + u for u in offsets]
    cells = [
        Fibre(a, b, layer, plateaus, depth is None)
        for layer, knots in [("L", lower), ("+", upper), ("-", upper)]
        for a, b in zip(knots, knots[1:])
    ]
    area = zero
    primary = secondary = 0
    for fibre in cells:
        left, right = fibre.edges(fibre.a), fibre.edges(fibre.b)
        bound = {"L": (-base.half, base.half), "+": (0, base.half), "-": (-base.half, 0)}[fibre.layer]
        for lo, hi in (left, right):
            assert bound[0] <= lo <= hi <= bound[1]
        width_sum = left[1] - left[0] + right[1] - right[0]
        assert width_sum > 0
        assert max(abs(b-a) for a, b in zip(left, right)) <= 3 * (fibre.b - fibre.a)
        area += (fibre.b - fibre.a) * width_sum / 2
    assert area == base.Surd(base.Q(17, 28), base.Q(-3, 14))
    for x, y, z in product(cells, repeat=3):
        vertices = projected_vertices(x, y, z)
        if vertices:
            for winding in (-1, 0, 1):
                excludes(x, y, z, vertices, winding)
                primary += 1
        lo, hi = max(x.a, y.a, z.a), min(x.b, y.b, z.b)
        if lo >= hi:
            continue
        for winding in (-1, 0, 1):
            multiplier = 1 if x.layer == "L" else 2
            if multiplier*winding + x.offset() + z.offset() - 2*y.offset() < 0:
                excludes(x, y, z, [(lo, lo, lo), (hi, hi, hi)], winding)
                secondary += 1
    return primary, secondary


if __name__ == "__main__":
    for shape, depth, expected in [("continuous tent", None, (162, 52)), ("three dyadic plateaus", 3, (222, 72))]:
        counts = verify(depth)
        assert counts == expected, counts
        print(f"{shape}: exact area (17-6√2)/28; {counts[0]} primary and {counts[1]} horizontal exclusions")
