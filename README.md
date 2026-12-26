# Borsuk partitions, diameter chords and images of projective spaces

**Alexander Kolpakov** · [Read the paper](paper/borsuk.pdf) · [LaTeX source](paper/borsuk.tex) · [Hexagon 2612.08201](https://hexagonmath.org/abs/2612.08201)

How many pieces does it take to partition a bounded set so that every
piece has strictly smaller diameter? Write $b(d)$ for the number that
suffices for every set of positive diameter in Euclidean dimension $d$.
The paper studies this question through pairs of points at the diameter.

## Results for arbitrary sets

| Dimension | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 18 | 20 | 22 | 24 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Upper bound | 80 | 146 | 276 | 533 | 1,047 | 1,585 | 2,142 | 2,871 | 5,050 | 8,688 | 14,689 | 24,490 |

**In dimension nine**, fourteen caps cover the directions near the signed
axes in seven coordinates. The remaining directions receive one of 64 sign
patterns. If the product of the signs is negative, reverse a sign at a
coordinate of smallest magnitude. Directions sharing a label have
nonnegative inner product. Chen's reduction adds two pieces, giving 80.

**In dimension twenty**, 8,576 sampled directions reach an endpoint of
enough diameter chords that 111 more pieces handle the missed chords.
The remaining points fit in one final piece. Tables 2 and 3 also give
bounds for other dimensions, multiple covers and illumination.

**As the dimension grows**, Theorem 15 bounds both the Borsuk number
and the illumination number of bodies of constant width by
$(1.18468+o(1))^d$. Section 14 explains how choosing a pole from the
contact directions and changing latitude give the estimate. It also
compares the result with other proposed exponential bounds.

## When do $d+1$ pieces suffice?

The rank-one projectors onto lines in real four-space
[need at least eleven pieces](https://github.com/openai/math/blob/main/lean/docs/156.md)
in their nine-dimensional affine span. **Every proper orthogonal projection**
to positive dimension $d$ takes at most $d+1$ pieces, even when projection
decreases the diameter. The upper bounds below use the new diameter.

| Dimension of the projection | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|
| Every projection | 5 | 6 | 7 | 8 | 9 |
| Almost every projection | 2 | 3 | 4 | 8 | 9 |

In dimension eight the count is always exact. In dimension four the
five-piece bound holds for every nonconstant affine image.

For the **complex projective plane** in its projector embedding, every
affine image of positive dimension $d$ takes at most $d+1$ pieces.
For $6\le d\le 8$ equality holds exactly when the nonzero singular values
of the linear part agree. For $2\le d\le 5$ orthogonal projections alone
exhibit both $d$ and $d+1$ pieces.

These results leave the unrestricted question open in dimensions four
through eight.

## Where to find the proofs

| Topic | Location in the paper |
|---|---|
| Sign patterns, omission of one signed axis and Chen's reduction | Part I, §§2–7 |
| Chord sampling, polar probabilities, illumination and the exponential bound | Part II, §§8–14 |
| Finite sets, including the sharp eight-point bound in dimension four for a diameter pair in every triple | Part III, §§15–16 |
| Reduction to the closure of points with at least two diameter neighbors | Theorem 22 and §§17–18 |
| Exact counts for constant-width bodies in dimensions four through eight | Corollary 33 |
| Projections and affine images of the real example | Theorems 35–37 |
| Complex projectors, equality cases and multiple covers | §§24–26 |
| Five parts in four dimensions for squared circumradius divided by squared diameter at most 0.3092204 or at least 0.36626 | Appendix A |
| Inputs for reproducing the chord tables | Appendix B |

## Verification

[Lean 4.35.0](lean-toolchain) verifies Theorems 1 and 3 and the
[middle chord estimates](BorsukParity/Middle.lean) in §21.1.
[The main declaration](BorsukParity.lean) uses
[Chen's pinned reduction](https://github.com/zsc907/Borsuk_research/tree/41e9519e06cdbe77e3640f34a551fdd3a3c13a58)
and its definition of a strict partition. The other proofs are written
mathematics. The computational checks cover the following claims.

- [Spherical counts](tools/counts.py) and [generator products](tools/small/check_cap.py).
- [Chord certificates](tools/chords/chords.csv) and [exact verifier](tools/chords/certify.py) for 90 bounds, plus the [latitude inequalities](tools/chords/latitude.py).
- [Nine-point graph enumeration](tools/tetrahedra.py), [large-radius checks](tools/d4/README.md) and [small-radius checks](tools/d4small/README.md).

With elan, Git and Python 3.10 or later, run the following from the root.
The first run downloads the pinned dependencies. The main audit checks
the Lean build and axioms, the tables and their inputs, the enumeration
and the large-radius certificate.

```sh
lake exe cache get
python3 -B tools/audit.py
```

The small-radius certificate requires Clang. The independent symbolic
check of the matrix example in §21.1 requires SymPy.

```sh
python3 -B tools/d4small/verify.py
python3 -B tools/rankfree.py
```

To build the paper with TeX Live, run three passes for the contents and
cross-references.

```sh
cd paper
for pass in 1 2 3; do
  pdflatex -interaction=nonstopmode -halt-on-error borsuk.tex || exit 1
done
```

## Attribution

The manuscript is released under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
The reduction and small covers adapt [Chen Zhisui's work](https://hexagonmath.org/abs/2612.05638v1)
under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The radius checks include work by Chucheng Xiang and Aditya Reddy
Pullagurla with their licenses. Alexander Kolpakov directed the
investigation. OpenAI Codex assisted with discovery, checking,
formalization and writing.
