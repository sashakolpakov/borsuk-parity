"""Check illumination and limiting multiplicity bounds using exact arithmetic."""
from fractions import Fraction as F
from math import ceil, floor
from pathlib import Path
import csv
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "chords"))
from certify import down, log_upper, success

RADII = (2149562, 1960054, 1797864, 1657707, 1535559, 1428306,
         1333499, 1249189, 1173802, 1106060, 1044910)
# Pullagurla, Theorem 1 with the refinements from Section 4.6, and Table 1.
PRIOR = (4063, 5667, 7825, 10650, 14492, 19528, 26146, 35020, 46542, 61234, 80285)
PRIOR_LIMIT = (70165, 88508, 111457, 140144, 175976, 220701,
               276487, 346027, 432660, 540529, 674768)


def row(d, radius):
    r = F(radius, 10**8)
    assert r > 0 and (1+4*r)**2 < 2
    p = success(d, r, single=True)
    p0 = success(d, F(0), single=True)
    assert 0 < 2*p < 2*p0 < 1
    lam = down(sum((2*p)**j / j for j in range(1, 18)))
    M = (1 + 1/(2*r))**d
    assert M*lam > 2
    A = log_upper(M*lam/2)
    k = ceil(A/lam)
    slack = k*lam-A
    assert 0 <= slack < lam
    extra = floor(2/(lam*(1+slack)))
    bound = 2*k+extra
    limit = ceil(1000/p0)
    assert bound < PRIOR[d-14] and limit < PRIOR_LIMIT[d-14]
    return d, radius, k, extra, bound, limit


def main():
    if not __debug__:
        raise SystemExit("Run without -O so all certificate checks are active.")
    rows = [row(d, radius) for d, radius in enumerate(RADII, 14)]
    if sys.argv[1:] == ["--csv"]:
        writer = csv.writer(sys.stdout, lineterminator="\n")
        writer.writerow(["dimension", "radius_times_1e8", "pairs", "cleanup",
                         "illumination", "limit_times_1000"])
        writer.writerows(rows)
    else:
        with Path(__file__).with_name("illumination.csv").open() as f:
            expect = [tuple(map(int, row)) for row in list(csv.reader(f))[1:]]
        assert rows == expect
        for d, _, k, extra, bound, limit in rows:
            print(f"d={d:2}  2*{k} + {extra} = {bound}   "
                  f"limit <= {limit//1000}.{limit%1000:03}")
        print(f"All {len(rows)} illumination and multiplicity bounds passed.")


if __name__ == "__main__":
    main()
