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

### Lean proofs

[Lean 4.35.0](lean-toolchain) verifies **Theorems 1 and 3** in all stated
dimensions. In [the root module](BorsukParity.lean), `sphere_parity`
gives the closed cover of the unit sphere and `borsuk_bound` gives the
strict partition with $2^{d-3}+2d-2$ parts for $d\ge9$. The latter uses
[Chen's pinned reduction](https://github.com/zsc907/Borsuk_research/tree/41e9519e06cdbe77e3640f34a551fdd3a3c13a58).
The formalization has grown since the verification note in the PDF.

**Theorem 22** holds for every covering multiplicity $s\ge1$. Let $E$
be the closure of the points with at least two diameter neighbors.
[The branching proof](BorsukParity/Branching.lean) gives

$$b_{s,D}(E)\le b_{s,D}(X)\le\max\{2s+d-1,b_{s,D}(E)\}.$$

It keeps the original threshold $D$ even if $E$ is empty or has smaller
diameter. The same file proves the compact core corollary.
[The several-neighbor theorem](BorsukParity/Strata.lean) in §18 also
holds for every $s$. The Lean proof counts the distinct labels tied
across all the neighbors, so it can use constant perturbations of the
scores.

| Section | Further results checked in Lean |
|---|---|
| §§8–9 | [Independent sampling](BorsukParity/Sampling.lean), [selection](BorsukParity/Selection.lean), [pairing](BorsukParity/Pairing.lean) and the [rank bound](BorsukParity/RankBound.lean) give both the [ordinary](BorsukParity/SampledCover.lean) and [paired](BorsukParity/PairedCover.lean) selection bounds. Lean also checks [endpoint contraction and joint width](BorsukParity/Chords.lean), [the two disjoint polar events](BorsukParity/PatchPolars.lean) and [the contact height estimate](BorsukParity/PatchHeight.lean). |
| §§10–11 | [Polar estimates](BorsukParity/Polars.lean) include the height-loss infimum, the variance deduction and the attained triangle minimum. [Polar and cap integration](BorsukParity/PolarIntegral.lean) and [passage from finite to compact contacts](BorsukParity/CompactPolar.lean) use the spherical coordinate law stated in `HasCotangentLaw`. |
| §14 | [The balanced pole](BorsukParity/Pole.lean) uses Brouwer's theorem and a measurable maximizing contact. [The convexity and spectral estimates](BorsukParity/Balanced.lean), [latitude calculation](BorsukParity/Latitude.lean), [retention probability](BorsukParity/Retention.lean), [target intervals](BorsukParity/Targets.lean) and [net argument](BorsukParity/Nets.lean) isolate the inputs to the [three exponential bounds](BorsukParity/Asymptotic.lean). |
| §§17, 26 | [Multiple covers](BorsukParity/Multiplicity.lean) extend from any subset containing all diameter endpoints of a compact set. [Closure and convex hulls](BorsukParity/Hulls.lean) preserve the label counts in the cases stated in the paper. |
| §21.1 | [The middle chord argument](BorsukParity/Middle.lean) gives the weighted ball and squared distance inequalities and uniqueness of the diameter neighbor in the image. |
| §§24–26 | [Contractions](BorsukParity/Contractions.lean) preserve the counts for projection onto the subspace of preserved lengths when it retains the diameter. [The affine reduction](BorsukParity/AffineProjectors.lean) and [complex projector calculation](BorsukParity/ProjectorGeometry.lean) give the affine dimension plus one bound for the complex projective plane **assuming the diameter-preserving projection bound of §24**. |

### What the numerical proofs require

For each trial count $n$, `borsuk_of_paired_probability` takes a
lower bound $P$ for success on every patch and a lower bound $C>0$
for opposite cap pairs. With $B=\lfloor(1-P)^n/C\rfloor$ and the
rank cutoff $D$ of §8 it gives $n+\min\{B,\lfloor(B+D)/2\rfloor\}+1$
pieces. [The integer certificates](BorsukParity/TrialData.lean) and
[their proof](BorsukParity/TrialBounds.lean) verify this calculation
for **all 24 single-cover rows** in the chord file, including the
additional dimensions 75, 100 and 200. The Python verifier recomputes
the rational inputs and compares them with Lean's list.

The two probability inequalities remain hypotheses of
`TrialData.table_partition`. For the balanced method,
[`table_partition_of_balanced`](BorsukParity/BalancedTrials.lean)
reduces them to the spherical coordinate law, a spectral moment bound
and two scalar integral comparisons, with the geometric parameters
specified in its statement. The analytic estimates for the other rows
also remain partly outside Lean. Python checks the full 90-row computation.

[The illumination proof](BorsukParity/Illumination.lean) covers all
11 entries in Table 3 given the isodiametric inequality and the
one-patch probability estimate. It uses [antipodal sampling and repair](BorsukParity/Light.lean)
with [normalized volume on the thickened set](BorsukParity/Centers.lean).

For the [11 limiting ratios](BorsukParity/Limit.lean), the exact
verifier recomputes the single-patch estimates at radius $10^{-12}$.
Each printed slope $L$ still satisfies $Lp>1$ for the corresponding
rational success bound $p$. Given this probability bound, Lean proves
$b_s(d)\le\lfloor Ls\rfloor$ for all sufficiently large $s$.
[The proof](BorsukParity/LargeCovers.lean) uses a fixed finite net and
[rounds up the masses of membership patterns](BorsukParity/Frequency.lean).
Its overhead is independent of $s$ and can be very large. The 44
finite multiple-cover entries still use the Python certificates.

For Theorem 15 the missing step is a uniform lower bound on the
measure of a single polar. The formal proof allows a subexponential
loss and proves the partition, multiple-cover and illumination rates
from that estimate. For the retained pairs, Lean includes the interval
and cap factors in a total loss of at most $16d^4$. The remaining
inputs include the sampling laws, moment estimates, the geometric
bound on the shifted support and the separate small-support case. The finite-set and dimension-specific projection
classifications also retain written proof steps.

### Reproducing the checks

[The axiom audit](AxiomAudit.lean) checks the transitive dependencies of
every declaration in the local Lean modules, including private lemmas.
It allows only `propext`, `Classical.choice` and `Quot.sound`.
[The audit script](tools/audit.py) checks the module list against the
source tree, both for the axiom audit and for kernel replay. Its default
run also checks the following computations.

- [Spherical counts](tools/counts.py) and [generator products](tools/small/check_cap.py).
- [Chord certificates](tools/chords/chords.csv) and [exact verifier](tools/chords/certify.py) for 90 bounds, plus the [latitude inequalities](tools/chords/latitude.py).
- [Nine-point graph enumeration](tools/tetrahedra.py) and [large-radius checks](tools/d4/README.md).

With elan, Git and Python 3.10 or later, run the following from the root.
The first run downloads the pinned dependencies. The audit defaults to
one Lean worker. Set `LEAN_NUM_THREADS` to override this.

```sh
lake exe cache get
python3 -B tools/audit.py
```

To check just the formal proofs and replay the local modules through
the Lean kernel, run `python3 -B tools/audit.py --lean-only --replay`.

The [small-radius certificate](tools/d4small/README.md) requires Clang. The independent symbolic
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
