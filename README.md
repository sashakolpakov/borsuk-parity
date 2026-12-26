# Borsuk partitions from sign parities

**Alexander Kolpakov**

Every bounded set of positive diameter in nine-dimensional Euclidean space
can be partitioned into at most **80 sets of strictly smaller diameter**.
The bound in ten dimensions is **146**.

[Hexagon 2612.08201v1](https://hexagonmath.org/abs/2612.08201v1) · [Manuscript (PDF)](paper/borsuk.pdf) · [LaTeX source](paper/borsuk.tex) · [Lean statements](BorsukParity.lean)

## Main theorem

Write $b(d)$ for the smallest number of pieces sufficient for every such
set in dimension $d$. For each integer $d\ge9$ we prove

$$b(d)\le 2^{d-3}+2d-2.$$

The set may be infinite. There is no regularity assumption on the pieces.
The paper includes a proof of the geometric reduction as well as
the new spherical covering arguments.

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
| [AxiomAudit.lean](AxiomAudit.lean) | Partition definition and transitive theorem dependencies |

The stronger bounds obtained by coupling several blocks in Sections 3–5
are proved in the manuscript. [The table check](tools/counts.py) checks
the arithmetic for all 14 rows separately. These refinements are outside
the scope of the Lean proof.

## Reproduction

Run the following from the repository root with [elan](https://github.com/leanprover/elan)
and Git installed. The first run needs network access for dependencies.
Keep the committed Lake manifest to use the exact revisions.

```sh
lake exe cache get
lake build BorsukParity
lake env lean AxiomAudit.lean
python3 tools/counts.py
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

## Attribution

The manuscript is released under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
Its geometric reduction and small covers adapt arguments from
[Chen Zhisui](https://hexagonmath.org/abs/2612.05638v1) under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The paper credits the related constructions of Tolmachev, NerimoZ and
Tanaka. Upstream repositories remain separate dependencies.
OpenAI Codex assisted with proof discovery, mathematical checking,
the manuscript and formalization.
