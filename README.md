# Borsuk partitions, diameter chords and images of projective spaces

[![Paperlane Lean: builds](https://pragyaangaur.dev/paperlane/lean/sashakolpakov/borsuk-parity.svg)](https://pragyaangaur.dev/paperlane/lean/sashakolpakov/borsuk-parity.html)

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

### The 90 numerical bounds

[The four table theorems](BorsukParity/CertifiedBounds.lean) include the
probability estimates and the integer rounding. No external numerical
inequality is a hypothesis of these theorems.

| Lean theorem in `BorsukParity.TrialData` | Rows | Conclusion |
|---|---:|---|
| `partition_all` | 24 | A strict partition in each dimension from 14 through 31 and in dimensions 40, 50, 62, 75, 100 and 200 |
| `multicover_all` | 44 | A strict multiple cover for $s=2,3,10,100$ in each dimension from 14 through 24 |
| `illumination_all` | 11 | The stated number of illuminating directions for a compact convex body of constant width |
| `limit_all` | 11 | For each printed slope $L$, at most $\lfloor Ls\rfloor$ pieces for all sufficiently large $s$ |

The partition and cover results apply to every bounded set of positive
diameter. The last two columns of Table 3 concern dimensions 14 through 24.

**Spherical probabilities.** For two opposite patches the relevant success
bound $P$ is on the sum of the two polar probabilities. The proof uses the
[joint mean width](BorsukParity/JointWidth.lean), the
[contact energy](BorsukParity/ContactEnergy.lean) and two estimates under
the same law on pairs of directions. The first controls
[displacement](BorsukParity/SupportDisplacement.lean). The second,
[`support_correlation`](BorsukParity/SupportBound.lean), bounds the
expected inner product of maximizing support points. To prove it, Lean
[controls the error at nearby directions](BorsukParity/SupportDifference.lean)
and [takes a limit](BorsukParity/SupportLimit.lean) to express each vector
component through the adjacent scalar degrees. The
[norm identity](BorsukParity/SupportNorm.lean) and
[coefficient bounds](BorsukParity/SupportCoefficients.lean) then give
the estimate after [summation](BorsukParity/SupportSeries.lean).

**Numerical certificates.** For each of 84 rows, Lean uses a nonuniform
subdivision of half the polar triangle. A cell and its reflection use
separate [affine lower bounds](BorsukParity/AdaptiveTangent.lean) on the
cap integral. A decreasing allowance at the vertices records how much
surplus on one side can compensate for a shortfall on the other. This
lets [interpolation](BorsukParity/AdaptiveInterpolation.lean) cover the
whole triangle, including pairs in different cells. The 84 meshes have
62 to 93 cells each, 6,400 in total. Lean checks the
[integer inequalities](BorsukParity/AdaptiveEdges.lean) by kernel reduction
and [matches each certificate](BorsukParity/AdaptiveTable.lean) to the
dimension, radius and probability used for that row. The
[search script](tools/chords/adaptive.py) regenerates the witnesses.
The [independent Python verifier](tools/chords/certify.py) uses the
paper's uniform 8,192-cell calculation and compares the inputs for all
90 rows with the Lean tables. The six largest dimensions use the
[balanced parameters](BorsukParity/SuccessArithmetic.lean) and
[success integral](BorsukParity/SuccessBounds.lean).

**Counts and repairs.** Lean proves the cap-pair lower bound $C$ for
all 68 cover rows by a [two-step recurrence](BorsukParity/SphereMoment.lean)
and [integer enclosures](BorsukParity/NarrowCap.lean). For $n$ trials
write $B=\lfloor(1-P)^n/C\rfloor$ and let $D$ be the rank cutoff of §8.
The [one-fold bound](BorsukParity/TrialBounds.lean) is
$n+\min\{B,\lfloor(B+D)/2\rfloor\}+1$. For higher multiplicities,
given the total number of successes, [an even split](BorsukParity/Split.lean)
maximizes the probability that neither end reaches $s$ hits.
[One sample](BorsukParity/MultiSample.lean) controls the sum of the
repair costs. The [repair argument](BorsukParity/MultiRepair.lean) and
[integer rounding](BorsukParity/MultiBounds.lean) cover all levels through $2s-2$.

**Single patches.** [The single-patch theorem](BorsukParity/AdaptiveProbability.lean)
uses the unit chords starting in a ball of radius $r$. The
[ball-patch hypothesis](BorsukParity/BallPatch.lean) distinguishes those
contact sets from the more general input to Theorem 15. For illumination,
[antipodal sampling](BorsukParity/Light.lean) uses
[normalized volume on the thickened set](BorsukParity/Centers.lean).
Lean proves the [isodiametric inequality](BorsukParity/Isodiametric.lean)
by reflecting parts of the set into a slightly enlarged ball.
For the [limiting ratios](BorsukParity/Limit.lean), the fixed positive
radius $10^{-12}$ gives a rational probability $p$ with $Lp>1$.
[Rounding the pattern masses](BorsukParity/Frequency.lean) costs a fixed
number of extra pieces independent of $s$.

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
balanced bounds above and the [latitude sampler](BorsukParity/LatitudeSampler.lean)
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
For a single cover [the exact count](BorsukParity/ProjectorRanks.lean)
is $d+1$.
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

The high-rank upper bounds use three covers.

| Rank | Pieces | How the cover handles a possible diameter pair |
|---|---:|---|
| 8 | 9 | [Nine reference rays](BorsukParity/SICReferences.lean) define nine squared overlaps. Near equality, the three small overlaps specify a line of the affine plane of order three. [Choosing labels from the next parallel line](BorsukParity/SICChoices.lean) separates the [closed pieces](BorsukParity/SICCover.lean) without moving the reference rays. |
| 7 | 8 | [Seven phase cells](BorsukParity/PhaseLattice.lean) leave only pairs of disjoint supports to check. An [eighth label](BorsukParity/ProjectorEight.lean) covers a cap about the middle eigenvector of the omitted form. |
| 6 | 7 | [Two omitted coordinates](BorsukParity/PhaseAxes.lean) allow a [change of basis](BorsukParity/PhaseMix.lean) or a rotation of one coordinate. In the latter case [one phase cell absorbs a neighborhood of the middle axis](BorsukParity/PhasePatch.lean). |

The [remaining projection upper bound](BorsukParity/ProjectorRanks.lean)
concerns unbalanced subspaces of ranks three through five.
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

To check that the mesh search reproduces the committed Lean witnesses,
run `python3 -B tools/chords/adaptive.py --check`.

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
