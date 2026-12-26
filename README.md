# Sharp Borsuk partitions of projector images and bounds for arbitrary sets

**Alexander Kolpakov**

[Hexagon 2612.08201](https://hexagonmath.org/abs/2612.08201) · [Merged manuscript (PDF)](paper/borsuk.pdf) · [LaTeX](paper/borsuk.tex) · [Lean statements](BorsukParity.lean)

## Every proper projection of the nine-dimensional counterexample

[Follow-up paper (PDF)](paper/projections.pdf) · [LaTeX](paper/projections.tex)

The rank-one projectors onto lines in real four-space
[need at least 11 parts](https://github.com/openai/math/blob/main/lean/docs/156.md)
in their nine-dimensional affine span. **Every orthogonal projection onto a
proper affine subspace of positive dimension $d$ takes at most $d+1$ parts.**
The comparison is with the diameter *after* projection, even if it decreased.

| Dimension $d$ | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|
| Upper bound for every projection | 5 | 6 | 7 | 8 | 9 |
| Upper bound for almost every projection | 2 | 3 | 4 | 8 | 9 |

Theorems 1 and 2 of the follow-up give these bounds. In dimension eight
the count is always exact. **In dimension four the five-part result extends
to every nonconstant affine image** (Theorem 6). Equivalently, it holds for
the joint range of any four real quadratic forms on the unit sphere in
four variables. It also holds for the convex hull of that range.

Theorem 3 treats all projections of the complex projective plane in its
projector embedding. In dimensions two through five both $d$ and $d+1$
occur. An open dense set of full measure has Borsuk number $d$.
In dimensions six through eight the answer is always $d+1$.
The follow-up uses the diameter-neighbor results in the merged manuscript.
These statements concern the indicated families. The unrestricted problem
in dimensions four through eight remains open.

## When do d + 1 parts suffice?

A Borsuk partition divides a bounded set of positive diameter into
parts of strictly smaller diameter. The revised paper proves that
**exactly $d+1$ parts are needed for families of bodies of constant width
in every dimension from 4 to 8**.

Start with all matrices $qq^*-I/3$ for unit vectors $q$. Take their
orthogonal image $C$ in any $d$-dimensional linear subspace of the
traceless symmetric or Hermitian matrices, with Frobenius distance.

| Vectors | Dimension of image | Exact number of parts |
|---|---:|---:|
| Real three-space | 4 | 5 |
| Real three-space | 5 | 6 |
| Complex three-space | 6 | 7 |
| Complex three-space | 7 | 8 |
| Complex three-space | 8 | 9 |

The count persists for **every superset of $C$ in the projection space
that preserves the diameter**. The largest such superset is the
intersection of the closed balls of radius $\sqrt 2$ centered at
points of $C$. Corollary 27 proves that this intersection is itself
a convex body of constant width $\sqrt 2$. The unprojected complex
set was previously treated by [Kang](https://doi.org/10.5281/zenodo.23432031)
and [Li](https://zenodo.org/records/24791487).

### What happens to the nine-dimensional counterexample?

Before projection, the real rank-one orthogonal projectors of order
four [need at least 11 parts](https://github.com/openai/math/blob/main/lean/docs/156.md).
**Every orthogonal projection from their affine span to eight dimensions
requires exactly nine.** [Pullagurla](https://doi.org/10.5281/zenodo.24864360)
previously proved the nine-part upper bound and a five-part upper bound
for projections of the real projective plane. We give a matching lower
bound and an analytic construction. It uses two polar regions, six
angular sectors and a spare label that lets sectors exchange partners
without losing the strict diameter gap. Theorem 21 and Corollary 28
show that even partially shortening just one direction drops the
number to nine.

A [supplement on multiple covers](notes/projector-multiplicity.md)
considers what happens when each point needs several labels.

### Which points can force a counterexample?

Let $X$ be compact of diameter $D>0$ in $\mathbb R^d$. Keep the points at
distance $D$ from at least two distinct points, then take their closure
$E$. Write $b_{s,D}$ for the fewest sets of diameter strictly below $D$
needed to cover every point at least $s$ times. Theorem 29 proves

$$ b_{s,D}(X)\le \max\{2s+d-1,b_{s,D}(E)\}. $$

For a body of constant width this is an equality. In particular, if
$X$ needs more than $d+1$ parts, $E$ alone needs exactly as many parts
at the original threshold.

Corollary 33 gives the **$d+1$ bound for compact semialgebraic sets**
when the vectors from each point to all its diameter neighbors are
linearly independent. This includes the case of at most two neighbors
per point. The same bound holds with the independence condition if
semialgebraicity is replaced by uniform separation of distinct points
sharing a diameter neighbor.

### Finite sets

Theorem 16 gives at most $d+1$ parts if, after setting aside one point,
every remaining triple contains a pair at the original diameter. The
partition includes the point set aside. The theorem allows one such
exception per component of the graph of shorter pairs, and also gives
a criterion in terms of weighted triangles.

In dimension four the largest set of distinct points in which every
triple contains a diameter pair has **eight** points. Theorem 19 proves
the upper bound and recalls Yi's construction. This answers the
four-dimensional part of [Yi's Question 7.1](https://zenodo.org/records/23567486/files/three-diametral-configurations.pdf#page=11).

In dimension four, two supplements give five parts for arbitrary bounded
sets of positive diameter $D$ and circumradius $R$ when
[$R^2/D^2\le 0.3092204$](tools/d4small/README.md)
or [$R^2/D^2\ge 0.36626$](tools/d4/README.md).
These refinements use Xiang's reductions.
These results leave the unrestricted partition problem open in
dimensions 4 through 8.

## Bounds for arbitrary bounded sets

Write $b(d)$ for the fewest parts sufficient in Euclidean dimension $d$.
The set may be infinite. There is no regularity assumption on the pieces.

| Dimension | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 18 | 20 | 22 | 24 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Upper bound | 80 | 146 | 276 | 533 | 1,047 | 1,610 | 2,180 | 2,929 | 5,181 | 8,966 | 15,255 | 25,600 |

The first bound is $b(d)\le 2^{d-3}+2d-2$ for $d\ge9$. Omitting one
signed axis saves another piece for $d\ge12$. From dimension 14 the
second construction estimates the chance of reaching either end of
each diameter chord. In dimension 20 this gives 8,851 sampled directions,
114 further pieces for the remaining chords and one final piece.

The paper also treats multiple covers and illumination of bodies of
constant width. In dimensions 14–24 the arithmetic checks reproduce
77 improvements across seven columns compared with
[Pullagurla's Section 7 and Table 1](https://zenodo.org/records/24734223/files/borsuk-explicit-bounds.pdf).
This is a comparison to that source, with no claim of optimality.

The case $d=9$ uses the unit sphere in seven coordinates. First take the
fourteen caps of angular radius $45^\circ$ around the signed axes.
For each remaining direction read the signs of the coordinates. If their
product is negative, reverse one of the signs where the absolute coordinate
is smallest. The resulting 64 labels give classes in which all inner
products are nonnegative. Chen's reduction gives two further pieces.
Thus $14+64+2=80$.

## What Lean verifies

The project pins Lean 4.35.0, Mathlib and
[Chen Zhisui's formal reduction](https://github.com/zsc907/Borsuk_research/tree/41e9519e06cdbe77e3640f34a551fdd3a3c13a58).
The reduction is built from its source as a dependency. The conclusion
uses the upstream definition
[StrictPartition](https://github.com/zsc907/Borsuk_research/blob/41e9519e06cdbe77e3640f34a551fdd3a3c13a58/BorsukFormal/Basic.lean).
It gives pairwise disjoint subsets with the required union and with
strictly smaller metric diameters. Some indexed pieces may be empty.

| File | Statement or argument |
|---|---|
| [Cap.lean](BorsukParity/Cap.lean) | Nonnegative inner products within each cap and the estimate outside the caps |
| [Signs.lean](BorsukParity/Signs.lean) | Nonnegative inner products for a common corrected sign pattern |
| [Labels.lean](BorsukParity/Labels.lean) | Construction and completeness of the even sign labels |
| [Cover.lean](BorsukParity/Cover.lean) | Closure, conical extension and the spherical covering theorem |
| [BorsukParity.lean](BorsukParity.lean) | Theorem 1 for all $d=k+3$ with $k\ge6$, including the explicit 9, 10 and 11 dimensional statements |
| [Middle.lean](BorsukParity/Middle.lean) | The two distance inequalities for the middle chord in Section 1.1 of the follow-up and uniqueness of its opposite endpoint |
| [AxiomAudit.lean](AxiomAudit.lean) | Partition definition and transitive theorem dependencies |

Lean verifies Theorems 1 and 3 of the merged manuscript and the two
middle-chord lemmas above. The full projection theorems have written proofs.
The projector proofs are self-contained and require no computation.
The optional [symbolic check](tools/rankfree.py) of the four-dimensional
example uses SymPy and runs with `python3 tools/rankfree.py`.
The following independent checks use Python integers and rational arithmetic.

| Check | Scope |
|---|---|
| [Spherical counts](tools/counts.py) | All 14 rows of Table 1 |
| [Generator pairs](tools/small/check_cap.py) | Both parities in the omitted-axis construction |
| [Diameter chords](tools/chords/certify.py) | Probabilities, derivative tests, rank bound and counts in Table 2 |
| [Multiple covers](tools/multiple/verify.py) and [illumination](tools/illumination/verify.py) | Counts and limiting ratios in Table 3 |
| [Nine-vertex enumeration](tools/tetrahedra.py) | 10,117 choices, 24 surviving the graph conditions, split into 23 and 1 |
| [Four-dimensional supplement](tools/d4/verify.py) | Four-anchor bound and 57 additional boxes |

The [small-radius check](tools/d4small/README.md) is separate from
the default audit. Run `python3 -B tools/d4small/verify.py` with Clang
installed. The matching certificate, checker and upstream licenses
are included.

## Reproduction

Run the following from the repository root with [elan](https://github.com/leanprover/elan)
and Git installed. The first run needs network access for dependencies.
Keep the committed Lake manifest to use the exact revisions.

```sh
lake exe cache get
lake build BorsukParity
lake env lean AxiomAudit.lean
python3 tools/counts.py
python3 tools/verify.py
python3 tools/tetrahedra.py
python3 -B tools/d4/verify.py
```

After fetching the cache, `python3 tools/audit.py` runs the build, checks
the axiom output and verifies the counts in one command.
The axiom audit should list only `propext`, `Classical.choice` and
`Quot.sound`. The arithmetic check needs only Python 3.10 or later.
Build the article with a standard TeX Live installation by running

```sh
cd paper
pdflatex -interaction=nonstopmode -halt-on-error borsuk.tex
pdflatex -interaction=nonstopmode -halt-on-error borsuk.tex
```

## Version history and attribution

The [first version](https://hexagonmath.org/abs/2612.08201v1) and
[its proof repository](https://github.com/sashakolpakov/borsuk-parity/tree/7da1f6ba3f854a590858a8ecce539a8d0aaf4afe)
remain available. The revised manuscript incorporates both the parity
and diameter-chord results. The numerical supplement includes
[Chucheng Xiang's source and data](tools/d4/xiang) under the MIT license.

The manuscript is released under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
Its geometric reduction and small covers adapt arguments from
[Chen Zhisui](https://hexagonmath.org/abs/2612.05638v1) under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The paper credits the related constructions of Tolmachev, NerimoZ and
Tanaka. Upstream repositories remain separate dependencies.
OpenAI Codex assisted with proof discovery, mathematical checking,
the manuscript and formalization.
