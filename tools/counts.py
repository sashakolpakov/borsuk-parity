"""Recompute Table 1 of the paper. Only Python's standard library is needed."""

from itertools import permutations
from pathlib import Path
import re

# Tuples of length three are parity-coupled, length two is a direct product.
BLOCKS = {
    12: (4, 4, 4), 13: (4, 4, 5), 14: (4, 5, 5), 15: (5, 5, 5),
    16: (4, 6, 6), 17: (4, 6, 7), 18: (6, 6, 6), 19: (6, 6, 7),
    20: (7, 13),
}


def labels(i, k, nk):
    """Number of choices after recording the ordered blocks and signed axis."""
    costs = [2**k, (1 if i >= 7 else 2)*nk]
    if i in (4, 6) and k >= 6:
        split = 2 if (i, k) == (4, 6) else 1
        costs.append(2**(k-1) + 2*k*split)
    return min(costs)


def reproduce():
    counts = {4: 15, 5: 32, 6: 44}
    for n in range(7, 21):
        if n <= 11:
            count = 2**(n-1) + 2*n - int(n >= 10)
        else:
            sizes = BLOCKS[n]
            assert sum(sizes) == n
            if len(sizes) == 2:
                a, b = sizes
                count = counts[a]*counts[b]
            else:
                # permutations() retains all six choices even for repeated sizes.
                count = 2**(n-2) + sum(
                    2*i*labels(i, k, counts[k]) for i, _, k in permutations(sizes)
                )
        counts[n] = count
        yield n+2, count, count+2


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions require running without -O.")
    tex = (Path(__file__).resolve().parents[1]/"paper"/"borsuk.tex").read_text()
    tex = tex.split(r"\label{tab:counts}", 1)[1].split(r"\end{tabular}", 1)[0]
    printed = re.findall(r"(?m)^(\d+)&([0-9,]+)&([0-9,]+)&", tex)
    rows = [tuple(int(s.replace(",", "")) for s in row) for row in printed]
    actual = list(reproduce())
    assert rows == actual, (rows, actual)
    for d, spherical, parts in actual:
        print(f"d={d:2d}   N_{d-2} <= {spherical:6d}   b({d}) <= {parts:6d}")
    print(f"All {len(rows)} rows agree with the paper.")
