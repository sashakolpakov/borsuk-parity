"""Generate natural number witnesses for Lean's polar triangle proof.

Run python3 -B tools/chords/adaptive.py from the repository root. This is a
search procedure only. Lean verifies every parameter, every vertex inequality
and the coverage of the triangle independently of the search.
"""
import argparse
import csv
from io import StringIO
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from pathlib import Path

import certify as cert

S = 10**24
Q = 10**100
PI = 3141592653589793238462643383279502884197169400
HERE = Path(__file__).resolve().parent


def parameters(d, radius, a, b, kind):
    single = kind in ('light', 'limit')
    r = radius * 10**12
    f = F(r, S)
    # Illumination stores twice the probability. LimitRow rounds before
    # doubling. Both single-patch proofs use the same field twice.
    prob = cert.success(d, f, single, a, b)*10**50
    p = 2*int(prob) if kind == 'limit' else int(2*prob if single else prob)
    q0, _, M0, t0, _, _ = cert.geometry(d, f, single)
    unit = F(cert.slope(d, cert.scaled(q0), cert.scaled(M0))*S, cert.S*10**6)
    A, R = int(a*unit), int(b*unit)
    m = d-1
    rho = PI*S//(2*10**45)+1 if d % 2 == 0 else 4*10**20*S//314159265358979323846+1
    normal = 2*Q*10**45//PI if d % 2 == 0 else Q
    for j in range(2 + d % 2, d, 2):
        rho = rho*(j*j-1)//(j*j)+1
        normal = normal*j//(j-1)
    M = S//2+r
    H = M if single else S//2+cert.ceildiv(rho*r, isqrt(2*S*S))
    s = isqrt(m*S*S//(2*d))+1
    q = isqrt(S*S-(r+s)**2)
    t = int(t0*S)
    c = S-(S+2*r)**2//(2*S)
    g = isqrt((2*S+2*t)*S)+1
    cs = S-cert.ceildiv((S*S+g*r)**2, 2*S**3)
    T = cert.ceildiv(p*Q*S, normal*10**50)
    B = isqrt(2*c*A)+1
    return d, radius, p, s, q, t, c, cs, g, H, M, A, R, T, B


def mesh(params):
    d, _, _, _, q, t, c, cs, _, H, M, A, R, T, B = params
    den = q*S**d*Q

    @lru_cache(None)
    def sine(b):
        return isqrt(S*S*q*q//(q*q+b*b))

    @lru_cache(None)
    def factor(b, k):
        v = 0
        r2 = sine(b)**2
        for i in reversed(range(k)):
            n = d-2+2*i
            v = (Q*S*S+(n+2)*r2*v)//((n+1)*S*S)
        return v

    @lru_cache(None)
    def margin(x, b, k):
        num = sine(b)**d*((b-x)*Q+b*factor(b, k))
        loss = max(B-isqrt(R*x), 0)**2
        pos = A*S*S*c + A*q*q*cs + R*x*S*S + 2*A*t*H*x
        neg = A*(d-1)*(x-H)**2*S + R*H*S*S + A*q*q*(S+c) + A*t*H*H + loss*S*S
        return (num*S**4//den + pos - neg)//S**3 - T

    # Any nonincreasing sequence w in the intersection of all the
    # incident left and reflected right half-lines certifies the mesh.
    kmax = 100
    xs = [i*M//4 for i in range(5)]
    for _ in range(60):
        upper, lower = {}, {}
        for a, b in zip(xs, xs[1:]):
            for x in (a, b):
                hi = margin(x, b, kmax), (a, b)
                lo = -margin(2*M-x, 2*M-a, kmax), (a, b)
                upper[x] = min(hi, upper.get(x, hi))
                lower[x] = max(lo, lower.get(x, lo))
        split = set()
        best = upper[0]
        for x in xs:
            best = min(best, upper[x])
            if best[0] < max(0, lower[x][0]):
                split.add(best[1])
                if lower[x][0] > 0:
                    split.add(lower[x][1])
        if not split:
            break
        xs = sorted(set(xs) | {(a+b)//2 for a, b in split})
    else:
        raise ValueError((params, len(xs), sorted(split)[:3]))

    # Average the largest and smallest admissible weights, then shorten
    # each cap recurrence until one more step would break a vertex bound.
    low, high = {}, {}
    for i, x in enumerate(xs):
        high[x] = min(upper[x][0], high[xs[i-1]] if i else upper[x][0])
    minimum = 0
    for x in reversed(xs):
        minimum = max(lower[x][0], minimum)
        low[x] = minimum
    w = {x: (low[x]+high[x])//2 for x in xs}

    def steps(a, b, wa, wb):
        lo, hi = -1, kmax
        while hi-lo > 1:
            k = (lo+hi)//2
            if margin(a, b, k) >= wa and margin(b, b, k) >= wb:
                hi = k
            else:
                lo = k
        return hi

    for i, x in enumerate(xs):
        y = 2*M-x
        lk = steps(xs[i-1], x, w[xs[i-1]], w[x]) if i else 0
        rk = steps(2*M-xs[i+1], y, -w[xs[i+1]], -w[x]) if x < M else 0
        yield x, w[x], isqrt(R*x), isqrt(R*y), sine(x), lk, sine(y), rk


def rows():
    with (HERE/'chords.csv').open() as stream:
        for d, kind, r, a, b, _, _ in list(csv.reader(stream))[1:]:
            if int(d) < 40:
                radius = 1 if kind == 'limit' else int(r)*10**4
                params = parameters(int(d), radius, int(a), int(b), kind)
                yield params, list(mesh(params))


def literal(items):
    return '⟨' + ','.join(map(str, items)) + '⟩'


def group_text(i, batch):
    """Keep elaboration and kernel replay manageable on small machines."""
    with StringIO() as stream:
        print('''module

public import BorsukParity.AdaptiveChain

@[expose] public section

/-! Generated by tools/chords/adaptive.py. Every edge is checked by kernel reduction. -/

namespace BorsukParity.Adaptive

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000''', file=stream)
        names = []
        for j, (params, nodes) in enumerate(batch):
            name = f'row{i}_{j}'
            names.append(name)
            lines = ',\n    '.join(map(literal, nodes[1:]))
            print(f'''
def {name} : Ticket :=
  ⟨{literal(params)},
    ready_of_certified (a := {literal(nodes[0])})
      (bs := [
    {lines} ]) (by decide +kernel)⟩''', file=stream)
        print(f'''
def batch{i} : List Ticket := [
  {', '.join(names)} ]

end BorsukParity.Adaptive''', file=stream)
        return stream.getvalue()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='check the witnesses without writing')
    args = parser.parse_args()
    data = iter(rows())
    total = 0
    for i in range(6):
        batch = [next(data) for _ in range(14)]
        total += sum(len(nodes)-1 for _, nodes in batch)
        path = HERE.parents[1]/'BorsukParity'/f'AdaptiveRows{i}.lean'
        text = group_text(i, batch)
        if args.check:
            if path.read_text() != text:
                raise SystemExit(f'Certificate mismatch in {path.name}')
        else:
            path.write_text(text)
    if next(data, None) is not None:
        raise SystemExit('Unexpected additional certificate')
    print(f'{"Checked" if args.check else "Generated"} 84 meshes with {total} cells.')


if __name__ == '__main__':
    main()
