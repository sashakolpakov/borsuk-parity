"""Additional exact certificates for Xiang's four-dimensional Borsuk argument."""
import math
from contextlib import redirect_stdout
from fractions import Fraction as Q
from functools import lru_cache
from io import StringIO
from itertools import pairwise
from pathlib import Path

from xiang import large as base

HERE = Path(__file__).resolve().parent
LOWER = Q(".36626")
UPPER = Q(".36635")
ANCHOR = Q(".36405")
ORDER = 6
MIXES = (Q(1,10), Q(1,4), Q(1,2))
TARGET = Q(".9999999")  # squared diameter
SCORES = ".45379091 .4453461 .24497089 .00350339"


@lru_cache(None)
def mixed_basis(weight):
    """Conditional degree terms for w = weight*w1 + (1-weight)*w2."""
    a, b = weight.numerator, weight.denominator
    polynomials = [set() for _ in range(3)]
    for counts in base.parts(ORDER, 7):
        columns = [[], [], []]
        for j in range(1, ORDER + 1):
            matrix = base.expected(counts[:6], j)
            sums = [0]*4
            for i in range(3):
                for k in range(4):
                    sums[k] += matrix[4*i+k]
                common = 3*(2*j-1)*sum(sums)
                row1 = common + 12*sums[-1]
                row2 = common + 6*sum(sums[-2:])
                columns[i].append(a*row1 + (b-a)*row2)
        for i in range(3):
            polynomials[i].add(tuple(columns[i]))
    return polynomials


def extra_rows(l, u, a, b):
    original = base.data(l, u, a, b, ORDER)
    d = Q(3,8)-l+b*b
    s = 16*d/(1-8*d)
    den, _ = base.basis(ORDER)
    terms = [factor*s**j for j, factor in enumerate(den, 1)]
    common = math.lcm(*(t.denominator for t in terms))
    terms = [int(t*common) for t in terms]
    costs = base.costs(s, ORDER)
    for w in MIXES:
        adjusted = []
        for i, polys in enumerate(mixed_basis(w)):
            mixed = Q(max(base.dot(row, terms) for row in polys),
                      w.denominator*common)
            gain = w*costs[i]+(1-w)*costs[3+i]-mixed
            assert gain >= 0
            correction = Q(math.floor(base.sqlo(2)*gain*10**7),10**7)
            adjusted.append(w*original[1][i]+(1-w)*original[2][i]+correction)
        original.append((*adjusted, *original[1][3:]))
    return original


def main():
    if not __debug__:
        raise SystemExit("Assertions required")
    # Check the scalar preconditions of Xiang's geometry at the new endpoints.
    assert Q(3,8)-ANCHOR < (1-3*(1-2*ANCHOR))**2
    assert ANCHOR > Q(1,3) and 4*(1-ANCHOR)<3
    for x in (Q(0), Q(1,5)):
        assert (1-2*x)*(Q(3,8)-LOWER)+Q(3,8)*x*x<Q(2,75)
    assert 15*LOWER/16>Q(1,4)
    assert LOWER>Q(1,3) and UPPER<Q(".61")**2
    assert 2*Q(".156")**2<(1-2*UPPER)**2
    assert 2*UPPER+UPPER*base.sqhi(4*UPPER/3)/base.sqlo(2)<1
    anchor = extra_rows(ANCHOR, Q(".375"), Q(0), Q(0))
    bound = base.run(anchor[1:4]+anchor[5:], SCORES, target=TARGET)
    assert bound < TARGET
    rows = [row for row in base.load([HERE/"xiang"/"large.json"]) if row[0]==UPPER]
    assert len(rows)==52 and LOWER-rows[0][2]**2 >= ANCHOR
    end = rows[0][2]
    boxes = 0
    for i, (_, _, a, b, theta) in enumerate(rows):
        assert end == a and 0 < a < b <= Q(".156")
        end = b
        if i in (2,3):
            theta = rows[4][-1]
        splits = [a, (a+b)/2, b] if i in (0,1,19,26,41) else [a,b]
        for z, w in pairwise(splits):
            F = extra_rows(LOWER, UPPER, z, w)
            with redirect_stdout(StringIO()):
                value = base.run(F, theta, lower=Q(-1), target=TARGET)
            assert value < TARGET
            bound = max(bound, value)
            boxes += 1
    assert boxes == 57 and 16*end**2 > UPPER
    print('Checked four anchors and', boxes, 'new boxes.')
    print('All squared diameters below',TARGET,'of the original squared diameter.')


if __name__ == '__main__':
    main()
