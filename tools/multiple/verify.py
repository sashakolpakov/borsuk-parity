"""Exact checks of multiple Borsuk bounds. Requires only the standard library."""
import csv
import sys
from fractions import Fraction as F
from functools import lru_cache
from math import comb, floor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent / 'chords'))
from certify import cap_lower, success

MULTIPLICITIES = (2, 3, 10, 100)
# Pullagurla, Explicit upper bounds for Borsuk numbers in dimension 6 and in
# dimensions 11 to 24, Table 1. The four s-columns in that order.
PREVIOUS = dict(enumerate([
    (4451, 4758, 6434, 20165),
    (6163, 6555, 8713, 26216),
    (8451, 8954, 11746, 34154),
    (11458, 12112, 15726, 44958),
    (15536, 16368, 20953, 57905),
    (20824, 21865, 27677, 74229),
    (27789, 29117, 36481, 95385),
    (37105, 38770, 48102, 122622),
    (49173, 51297, 63100, 157186),
    (64569, 67254, 82183, 201133),
    (84487, 87868, 106704, 256503),
], 14))
SCALE = 10**500


def ceildiv(x, y):
    assert x >= 0 and y > 0
    return (x+y-1)//y


def powers_up(a, b, n):
    """Integer upper bound on SCALE*(a/b)^n by rounded squaring."""
    v = SCALE
    x = ceildiv(SCALE*a, b)
    while n:
        if n & 1:
            v = ceildiv(v*x, SCALE)
        x = ceildiv(x*x, SCALE)
        n //= 2
    return v


def probabilities(n, p, k):
    """Integer upper bounds on SCALE*Pr(Bin(n,p)=i) for 0<=i<=k."""
    a = p.numerator
    b = p.denominator
    assert 0 < a < b and 0 <= k <= n
    value = powers_up(b-a, b, n)
    yield value
    for i in range(1, k+1):
        value = ceildiv(value*(n-i+1)*a, i*(b-a))
        yield value


@lru_cache(None)
def balanced(s):
    return tuple(F(sum(comb(i, h) for h in range(max(0, i+1-s), min(s, i+1))), 2**i)
                 for i in range(2*s-1))


def rank_cutoff(d, r):
    a = (1-4*r)**2
    assert 0 < r < F(1, 4) and d*(1-a)**2 < 4*a
    return floor((d+1)/(2*(1-d*(1-a)**2/(4*a))))


def row(d, s, radius, n, method):
    r = F(radius, 10**8)
    p, C = success(d, r), cap_lower(d, r*r)
    assert 0 < C < p < 1 and 4*r < 1
    pmf = list(probabilities(n, p, 2*s-2))
    if method == 'plain':
        residual = s*floor(F(sum(pmf), SCALE)/C)
    else:
        assert method == 'layers'
        D = rank_cutoff(d, r)
        mass = F(0)
        total = F(0)
        for prob, weight in zip(pmf, balanced(s)):
            mass += F(prob, SCALE)*weight
            x = mass/C
            total += min(x, (x+D)/2)
        residual = floor(total)
    return d, s, radius, n, residual, n+residual+s


def check(method):
    with (HERE/(method+'.csv')).open() as file:
        rows = [tuple(map(int, z)) for z in list(csv.reader(file))[1:]]
    assert [(d, s) for d, s, *_ in rows] == [(d, s) for d in PREVIOUS for s in MULTIPLICITIES]
    values = {}
    for d, s, r, n, extra, value in rows:
        assert row(d, s, r, n, method) == (d, s, r, n, extra, value)
        assert value < PREVIOUS[d][MULTIPLICITIES.index(s)]
        values[d, s] = value
    return values


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to retain all checks.')
    a = check('plain')
    b = check('layers')
    print('d    s=2     s=3    s=10    s=100')
    for d in PREVIOUS:
        print(f'{d:2d}', ' '.join(f'{b[d,s]:7,d}' for s in MULTIPLICITIES))
    assert all(b[key] < a[key] for key in a)
    print(f'All {len(b)} layered and {len(a)} plain bounds passed.')
