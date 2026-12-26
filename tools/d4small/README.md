# Small circumradius in four dimensions

The [manuscript appendix](../../paper/borsuk.pdf) gives the geometric and
topological arguments behind the finite tests. Run these commands from the
repository root with Python 3 and Clang. The second command checks the
weaker threshold 0.3092201 that uses only the elementary phase bound.

```sh
python3 -B tools/d4small/verify.py
python3 -B tools/d4small/verify.py --elementary
```

The script checks SHA-256 digests, modifies temporary copies of the
certificate and verifier, and compiles with signed overflow traps.
All numerical decisions use integers. The main check at 0.3092204 has
1,653 original two-phase leaves, 311 and 46,399 strengthened separation
leaves, 178,555 tree nodes and 29,560,414 three-dimensional leaves.
The elementary check has 178,555 tree nodes and 29,770,128
three-dimensional leaves.

Both inputs come from [Chucheng Xiang's v1.0.0 release](https://zenodo.org/records/25246007).
The compressed tree and C verifier retain the MIT notices of
[Xiang](certificates/LICENSE) and [Pullagurla](verification/pullagurla/LICENSE),
respectively.

[Large-radius check](../d4/README.md) · [Manuscript source](../../paper/borsuk.tex)
