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

[Lean 4.35.0](lean-toolchain) verifies **Theorems 1, 3 and 15**
in all stated dimensions. In [the root module](BorsukParity.lean), `sphere_parity`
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
| §§10–11 | [Polar estimates](BorsukParity/Polars.lean) include the height-loss infimum, variance deduction and attained triangle minimum. [Spherical disintegration](BorsukParity/SphereLaw.lean) derives the cotangent law in every axis from volume in the unit ball. This gives [polar and cap integrals](BorsukParity/PolarIntegral.lean) and the [passage from finite to compact contacts](BorsukParity/CompactPolar.lean). |
| §13 | [Independent trials with two possible hit sides](BorsukParity/DoubleTrials.lean) and [simultaneous sampling](BorsukParity/MultiSample.lean) give the [finite multiplicity theorem](BorsukParity/MultiCover.lean). |
| §14 | [The balanced pole](BorsukParity/Pole.lean), [shifted contact estimates](BorsukParity/LatitudeShift.lean), [the small-support case](BorsukParity/LatitudeMean.lean) and [the retained pairs](BorsukParity/LatitudeSampling.lean) enter the [three exponential bounds](BorsukParity/LatitudeRate.lean). Lean also proves the [spectral expansion](BorsukParity/SphereExpansion.lean) used in these estimates. |
| §§17, 26 | [Multiple covers](BorsukParity/Multiplicity.lean) extend from any subset containing all diameter endpoints of a compact set. [Closure and convex hulls](BorsukParity/Hulls.lean) preserve the label counts in the cases stated in the paper. |
| §21.1 | [The middle chord argument](BorsukParity/Middle.lean) gives the weighted ball and squared distance inequalities and uniqueness of the diameter neighbor in the image. |
| §§24–26 | [Projector diameters, diameter pairs and unique lifts](BorsukParity/ProjectionDiameter.lean), [the low-rank cases](BorsukParity/ProjectionLowRank.lean), [balanced subspaces](BorsukParity/BalancedRank.lean) and [the reduction to the top singular subspace](BorsukParity/AffineTop.lean). |

### What the numerical proofs require

For each trial count $n$, `borsuk_of_paired_probability` takes a
lower bound $P$ for success on every patch and a lower bound $C>0$
for opposite cap pairs. With $B=\lfloor(1-P)^n/C\rfloor$ and the
rank cutoff $D$ of §8 it gives $n+\min\{B,\lfloor(B+D)/2\rfloor\}+1$
pieces. [The integer certificates](BorsukParity/TrialData.lean) and
[their proof](BorsukParity/TrialBounds.lean) verify this calculation
for **all 24 single-cover rows** in the chord file, including the
additional dimensions 75, 100 and 200.

For **all 44 finite multiple-cover rows**, [`table_multicover`](BorsukParity/MultiCover.lean)
uses the same patch and cap hypotheses. Conditional on the number
of successes, [an even split](BorsukParity/Split.lean) between the
two sides maximizes the chance that neither reaches $s$ hits. A single
sample controls the sum of the repair costs. If a chord has $i$ hits
in total and neither end has $s$, each level from $i$ through $2s-2$
supplies at least one more hit. [This leaves a residual set](BorsukParity/MultiRepair.lean)
of strictly smaller diameter. The [integer certificates](BorsukParity/MultiData.lean)
and [rounding proof](BorsukParity/MultiBounds.lean) carry this argument
through the last repair level for $s=2,3,10,100$.

Lean proves the cap-pair estimate $C$ for **all 68 cover rows**.
The proof uses a [two-step recurrence](BorsukParity/SphereMoment.lean)
and [integer bounds on the resulting integrals](BorsukParity/NarrowCap.lean).
The remaining success estimate depends on the row.

| Rows | Status of the success estimate in Lean |
|---|---|
| 6 partitions in dimensions 40, 50, 62, 75, 100 and 200 | **Proved.** [`TrialData.large_partition`](BorsukParity/SphericalBounds.lean) gives the six piece counts for every bounded set of positive diameter. It uses the [balanced parameters](BorsukParity/SuccessArithmetic.lean) and the [success integral](BorsukParity/SuccessBounds.lean). |
| 18 partitions in dimensions 14–31 and 44 finite multiple covers | [The uniform-sphere theorems](BorsukParity/SphereTrials.lean) assume [`PairedPatchBound`](BorsukParity/PairPolars.lean). For a finite set of diameter one, the two opposite contact polars must have probabilities whose **sum** is at least $P$. Lean proves the passage to compact sets. |

For the second group, [the finite-patch proof](BorsukParity/PatchAveraging.lean)
constructs both poles and measurable maximizing contacts. It proves
the [joint mean-width estimate](BorsukParity/JointWidth.lean) and
[the recurrence for its dimension factor](BorsukParity/WidthAverage.lean).
The [contact correlation](BorsukParity/ContactEnergy.lean) and support
variance use two estimates under the same law on pairs. Lean now
[proves the displacement estimate](BorsukParity/SupportDisplacement.lean)
for every measurable field in a ball. For the parameters of §10 the
remaining analytic input is `SupportCorrelation`, the upper bound for
the expected inner product of two maximizing support points.

The scalar parameters and grid bounds are separate inputs. Lean checks
the [triangular minimum scan, interpolation and right tangents](BorsukParity/TriangleMesh.lean).
The evaluation of the 8,192 cells, including the midpoint quadrature
and rounding of the slopes and endpoint values, remains in Python.
The [exact verifier](tools/chords/certify.py) compares the inputs of
all 90 rows with the Lean tables.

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
Its overhead is independent of $s$ and can be very large.

### Theorem 15 and the projector classifications

Lean proves **Theorem 15** in both forms. For every $b>1.18468$ and
every multiplicity sequence with $\log s(d)=o(d)$, the [eventual
bound](BorsukParity/SphericalBounds.lean) gives at most $b^d$ pieces,
covering sets or illuminating directions in all sufficiently large
dimensions. [`theorem15_limsup`](BorsukParity/RateLimsup.lean) gives
the paper’s two limsup inequalities for the least universal counts.
Illumination here concerns convex bodies of constant width.

The [pair construction](BorsukParity/SpherePair.lean) gives a uniform
first direction and a second at a fixed angle. Lean proves symmetry
under exchange, the conditional moments and the transverse variance
bound. Averaging a [power of a linear function](BorsukParity/LatitudePolynomial.lean)
gives a polynomial of the same or lower degree. Its leading coefficient
determines the action on the [orthogonal degree spaces](BorsukParity/DegreeExpansion.lean).
[Density](BorsukParity/PowerDensity.lean) extends this calculation to
[square-integrable vector fields](BorsukParity/VectorSpectrum.lean).
Identifying the [constant and linear terms](BorsukParity/LowDegrees.lean)
then proves the [tangent-sphere expansion](BorsukParity/SphereExpansion.lean)
for every ambient dimension $d\ge14$. This supplies both the six
finite bounds above and the [latitude sampler](BorsukParity/LatitudeSampler.lean)
used in the exponential estimate.

For every rank-$d$ orthogonal projection of the complex projective plane
with $d\ge2$, [the lower bound](BorsukParity/ProjectionLower.lean)
is $b_s\ge 2s+d-2$. If every linear score on the projected set has
opposite extrema of equal magnitude, Lean proves $b_s=2s+d-1$.
The proof uses [Mario Ullrich’s formalization of Borsuk–Ulam](https://github.com/mario-ullrich/Lean-ContMeasurements/blob/648540615f985c0487fc0247dc38e2fa04677f53/BasicResults/BorsukUlam.lean).
For [two explicit plane projections](BorsukParity/ProjectionExamples.lean),
the axial plane requires exactly $2s$ labels and the diagonal plane
requires exactly $3s$.

For **ranks six through eight**, [the stronger lower bound](BorsukParity/HighProjections.lean)
for the complex projective plane is $b_s\ge\max\{3s,2s+d-1\}$.
In particular, a partition requires at least $d+1$ pieces.
The [eight-dimensional model](BorsukParity/ColumnDimension.lean)
uses centered Hermitian projectors of order three. An orthogonal triple
gives the $3s$ term. For the dimension term, a [mixture on a complex
line](BorsukParity/BlochMixture.lean) supplies a second ray with the
same omitted coordinates. A [compact relation](BorsukParity/MixtureLabels.lean)
keeps all possible representatives at a repeated eigenvalue. Opposite
directions give diameter pairs, so [Borsuk–Ulam](BorsukParity/AntipodalLabels.lean)
applies without a continuous choice of eigenvectors. The same bound
holds for a linear contraction that preserves lengths on a subspace
of dimension $d\ge6$. Its image has diameter $\sqrt{2}$.

For an affine image of positive diameter $D$, [strict diameter loss](BorsukParity/AffineLoss.lean)
means $D<\sqrt{2}\,\lVert T\rVert$ for the linear part $T$. Write
$d$ for the rank of $T$ and $r$ for the dimension of the kernel of
$(D^2/2)I-T^*T$. Lean proves [the rank estimate](BorsukParity/DefectRank.lean)
$r\le\min\{4,d-1\}$ and [both bounds from §26](BorsukParity/AffineRatio.lean)

$$2s+\max\{0,r-1\}\le b_s\le 2s+r.$$

The [upper bound](BorsukParity/AffineKernel.lean) uses a continuous map
on oriented diameter pairs. In particular, six pieces suffice for $s=1$
and $b_s/s$ tends to two. At equality in the diameter estimate, projection
onto the top singular subspace preserves the covering counts.

The general projection upper bound [reduces to unbalanced subspaces of rank at least three](BorsukParity/BalancedLower.lean).
Proving that $d+1$ pieces suffice in that case, including in ranks
six through eight, still relies on the written proof.
The genericity results and the extension of the §26 mixture argument
to real projectors and other matrix sizes also remain outside Lean.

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
