# Five-part Borsuk partitions in four dimensions

**Theorem.** Let \(X\subset\mathbb R^4\) be bounded of positive diameter
\(D\) and circumradius \(R\). A partition into at most five pieces, each
of squared diameter at most \(0.9999999D^2\), exists if either

* \(R^2/D^2\ge0.36626\), or
* four points of the closed convex hull have their own squared
  circumradius at least \(0.36405D^2\).

The two thresholds in [Chucheng Xiang, Theorems 1.1 and 1.2](https://zenodo.org/records/25246007/files/paper.pdf)
are \(0.36635\) and \(0.3641\). This is an incremental extension of
that proof. Together with the [small-radius supplement](../d4small/README.md)
it leaves the general range \(0.3092204<R^2/D^2<0.36626\) open. The four-point
hypothesis does not give a radius-only threshold of \(0.36405\).

## Proof using Xiang's reduction

Use \(D=1\) and the notation of Sections 2–4 of the cited preprint.
In a sorted chamber let \(z_j\) be the three nonnegative coordinate
gaps, \(t\) the height, \(q\) the squared norm. Each of the three
averaged ball inequalities has the form
\[
 q+\sum_j C_{kj}z_j+(a+b)t\le1-l+(b-a)L_t .
\]
Here \(C_{kj}\) is a lower bound on \(-2X_j^{\mathsf T}Bw_k\)
and \(w_k\) gives equal mass to the final \(k\) labels. The sixth-order
calculation in Xiang bounds each coefficient by maximizing the truncated
series over a multiset of six draws from six edges and the zero type.
Write \(P_{kj}(c)\) for the nonconstant part of the truncated series
averaged over orderings of the count vector \(c\), and
\(U_{kj}=\max_c P_{kj}(c)\). The scalar tail bounds there are \(E_{kj}\).
The coefficient before downward rounding is
\[
 -\sqrt2\big(X_j^{\mathsf T}w_k+U_{kj}+E_{kj}\big).
\]

We add three further valid inequalities. For
\(\xi\in\{1/10,1/4,1/2\}\), average the balls with
\(w=\xi w_1+(1-\xi)w_2\). The two series use the **same** draw
distribution, since both depend on the same deficit matrix. The
nonconstant part for this mixture is bounded by
\[
 U_{\xi j}=\max_c\big(\xi P_{1j}(c)+(1-\xi)P_{2j}(c)\big).
\]
Indeed each ordered-product term in the series is affine in \(w\),
and conditioning on \(c\) commutes with the mixture. Use the weighted
mean of the original tail bounds by the triangle inequality. Thus we
can take the weighted mean of the two rounded coefficients and add
\[
 10^{-7}\left\lfloor10^7(\sqrt2)_{\rm lo}
   \big(\xi U_{1j}+(1-\xi)U_{2j}-U_{\xi j}\big)\right\rfloor .
\]
Here \((\sqrt2)_{\rm lo}\) denotes the lower rational approximation to
\(\sqrt2\) in Xiang's code. The bracket is nonnegative by taking the
maximum separately in each term. This justifies every new cut in
`verify.py`, including the direction of rounding.

For the four-point test use Xiang's four-anchor argument with
\(S_*=0.36405\), the three new cuts, and the original four score
coefficients. In particular the lower height is \(-1/2\), and we
impose neither the fifth contact constraint nor \(q\le u\). The checker
verifies \(3/8-S_*<(1-3(1-2S_*))^2\) and checks both closed score
regions by rational polytope clipping and vertex enumeration.

The original theorem covers \(r=R^2\ge0.36635\). On the additional
interval \([0.36626,0.36635]\) there are four or five supporting
contacts by the variance identity. Four are covered by the preceding
test. For five, the face lemma still applies, since the convex quadratic
\((1-2\mu)(3/8-r)+3\mu^2/8\) is below \(2/75\) at both endpoints
\(0,1/5\) for \(r=0.36626\). The projected face has squared minimum
radius \(S=r-h^2\) where \(16h^2\le r\). Thus \(h\le0.047\) gives
\(S\ge0.364051>S_*\), while \(h\ge0.152\) is impossible.
The remaining heights use 57 closed rectangles across the whole new
radius interval. These use the first 52 rows of Xiang's table, indexed
from zero. Bisect the height intervals in rows \(0,1,19,26,41\), and
in rows \(2,3\) use the score from row \(4\). Keep the other scores.
The code verifies coverage and all ball and vertex inequalities.
Rearrangement as in Xiang's Section 4 bounds the squared diameter in
each of the five closed regions. Assign overlaps to the first region
containing each point to obtain the partition.

## Reproduction

Run `python3 -B tools/d4/verify.py` from the repository root
using Python 3.10 or later with assertions enabled. This verifies the
new cases with rational arithmetic. Xiang's theorem supplies the
previously covered range. The proof of the geometric reduction is
on paper.

The files `xiang/large.py` and `xiang/large.json` are unchanged copies
of `verification/large.py` and `certificates/large.json` from
[Xiang's release v1.0.0](https://zenodo.org/records/25246007).
His MIT license is included. The new script imports the numerical
routines directly so it needs no external package or network access.
