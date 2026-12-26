# A five-part partition for small circumradius in four dimensions

Let \(D>0\) be the diameter of a bounded subset of Euclidean four-space,
and \(R\) its circumradius. The methods below give five parts of
strictly smaller diameter if \(R^2/D^2\le 0.3092204\). The advance
over \(0.30922\) is numerically small. The improvement uses the
topology of the tangent bundle of the sphere to bound how many
phase circles can approach the three-class estimate simultaneously.

This note uses the notation and geometric reduction in Sections 5 and
6 of [Chucheng Xiang's paper](https://zenodo.org/records/25246007/files/paper.pdf),
which develops [Aditya Reddy Pullagurla's three-phase method](https://doi.org/10.5281/zenodo.24829824).
All decimals in the proof denote exact rationals. Normalize \(D=1\),
take the closure and translate a circumcenter to the origin. Set
\(r=0.3092204\), the squared radius of the permitted enclosing ball.

## Finite inequalities

Use the same fifteen labels, endpoint boxes and admissibility
conditions as Xiang at this new \(r\). Write \(R_q\) for rotation
in the first two axes by \(q\). The following hold.

1. For admissible endpoints \(x=tU\) and \(y=t'V'\) of opposite types,
   \(F(q)=\|x-R_q y\|^2>1\) throughout \([0.175,1.5]\).
2. On \([0.45,1.42]\) we have \(F(q)>1.059\).
3. The second part of Xiang's phase exclusion holds with
   \(h_*=0.139642\), \(\beta_*=0.112011\) and
   \(\delta_*=0.027631\).

Here are the modifications to the numerical proof. The same interval
bounds give the first inequality. For the second one we use
\(k(q)=(2\cos q+\sqrt5\sin q)/3\) and \(l=k'\).
On \([0.45,0.8]\), use \(k\ge0.9,\ l\le0.43\).
On \([0.8,1.42]\), use \(k\ge0.836,\ l\le0.042\).
Indeed \(k>0\) is concave and \(l\) decreasing. The endpoint checks
follow from alternating Taylor bounds through powers 10 and 11 for
cosine and sine, with \(2.23606<\sqrt5<2.23607\).
The interval calculation uses the same product bounds as in the
first inequality and raises the squared-distance threshold to 1.059.

For the third inequality we keep the original trigonometric entries
of the stored certificates. Admissible endpoints satisfy
\(C\ge0.92\), \(0\le Z\le0.09\), and \(t\ge0.53\). In fact,
\(C\ge3\nu/2\) gives \(\nu\le2/3\), and
\(0.53^2+0.31+2\cdot0.53\cdot0.557\cdot2/3<1\).
The bound for \(Z\) follows from \(s\le1/10\) and
\(\sqrt W\ge 3-5s\). For \(0\le q\le0.14\) we have \(l\ge0.64\).
Hence

\[
 F'(q)=2tt'[l(CC'-ZZ')+k(CZ'+ZC')]
 \ge 2(0.53)^2(0.64)(0.92^2-0.09^2)>0.30.
\]

If the three new cross distances were all at most one, then
at the original angles \(h_0,\delta,\beta\) their squared distances
would be at most \(1-e_i\) with
\((e_1,e_2,e_3)=10^{-8}(660,330,330)\).
A distance leaf may therefore test \(F(h_0)>1-e_1\).
If this test is inconclusive, bisect endpoint boxes recursively.
At a quadratic leaf the old polynomial
\(G_4+\sum_{i=1}^3\lambda_i G_i\) would be at least
\(\sum_i\lambda_i e_i\), since
\(G_i=1-F_i\) for these cross pairs and \(G_4\ge0\).
The same positive semidefinite witness then suffices if its
certified upper bound is smaller than this new threshold.
The verifier distributes this allowance among the four
endpoint maxima, rounds each increment down and
rechecks all four bounds. The old tree is modified by removing 31
infeasibility leaves and their parent splits, testing their siblings
on the whole parent boxes, and moving two cuts in the first
endpoint's \(d\)-coordinate. The verifier checks the resulting
tree from its root. It retains the original angle entries in the
tree header. The measure comparison for the increased angles is
proved below.

## A topological constraint on high-measure fibers

For one label use Xiang's enlarged bad set on the rotation group.
This is the compact set of frames admitting an admissible pair at
distance one in the rotated set. Fix the fourth axis and vary the
first three by all oriented frames in its orthogonal complement.
The third axis \(p\) ranges over the unit sphere \(S^2\).
The possible first axes over \(p\) form the unit tangent circle at
\(p\). The second axis is then fixed by orientation. Write \(E_p\)
for the bad phases on this circle and measure their length in radians.

The first and third finite inequalities give Xiang's conclusions on
each circle. The bad phases split into at most four compact classes
of span less than \(0.175\), separated by gaps longer than \(1.5\).
Each class has measure at most \(h_*\). Indeed, when its extreme
phases are \(0,H\) with \(H>h_*\), the ordering of the extreme
endpoints can be arranged by reflection as in Xiang. Any bad
middle phase in \([\beta_*,H-\delta_*]\) would contradict the third
inequality. In particular \( |E_p|\le3h_*\), as four classes
give total measure at most \(2\pi-6\).

Call \(p\) high if \(|E_p|>0.365\). Each high fiber has exactly three
classes. Each has measure greater than \(0.365-2h_*\), and each gap
has length less than \(2\pi-3-0.365\).

Suppose two high centers are within \(0.06\) of the same point \(p\)
in spherical distance. Rotate their frames to \(p\) using shortest
rotations. Between the two resulting bad sets no phases can have
circular separation in \([0.45,1.42]\). To see this, compare the
earlier first-type endpoint with the later second-type endpoint
along the shorter arc. The original squared distance was at most
one. During transport the relative rotation has path length at most
\(0.12\). While the squared distance is at least one, its derivative
per unit angle is at most

\[
 2\sqrt{\|x\|^2\|y\|^2-(x\cdot y)^2}
 \le 2\sqrt{r^2-(1/2-r)^2}=\sqrt{4r-1}<0.49
\]

in absolute value, by projecting the velocity perpendicular to
the moving endpoint. Hence the final squared distance is at most
\(1+0.12\cdot0.49<1.059\), contradicting the second inequality.

Every class of the first set must have a point within \(0.45\) of
the second set. Otherwise the entire class would lie in a single gap
of the second set, with clearance exceeding \(1.42\) on either side.
This is impossible since

\[
 2(1.42)+0.365-2h_*>2\pi-3-0.365.
\]

The class lies in a single such gap because its span is less than
\(0.175\). A close pair of classes has every cross separation below
\(0.45\), by the forbidden interval and \(0.45+2(0.175)<1.42\).
No two different classes can match the same one since
\(2(0.45)+0.175<1.5\). Thus the three classes match bijectively.

If the open spherical caps of radius \(0.06\) about high points
covered \(S^2\), take a finite subcover. For each center choose a unit
tangent vector from each of its three classes and transport the triple
continuously to its cap by shortest rotation. In an oriented
orthonormal tangent frame, multiply the three complex unit coordinates.
These products are local sections of the third tensor power of the
complex tangent line. On overlapping caps the products differ in
argument by at most \(3(0.45)<\pi/2\), by the matching just proved.
Multiplying each section by the positive part of \(0.06\) minus
distance from its center, extending by zero, and summing gives a
continuous nowhere-zero section. Indeed its value has positive real
inner product with any one of the active products.

Such a section is impossible. In the two complex stereographic
charts related by \(w=1/z\), tangent vectors transform by
\(-1/z^2\). Cubing gives transition \(-1/z^6\) along the equator.
The two nonzero coordinate functions would each have winding number
zero there, since each extends across its disk, whereas their ratio
has winding number of absolute value six.

There is therefore an open cap of radius \(0.06\) containing no high
point. Its area fraction is
\((1-\cos(0.06))/2>0.000899\). Averaging over the sphere gives

\[
 \operatorname{avg}_p |E_p|
 \le (1-0.000899)3h_*+0.000899(0.365)
 =0.418877520526<2\pi/15.
\]

The bound holds for every fixed fourth axis. Haar averaging and the
union bound over fifteen labels give a frame with no bad label.
The five closed simplex cones intersected with the compact set then
have diameter strictly less than one. Assign overlaps in order and
restrict back to the original set.

## Why a generic rotation alone does not work

For \(0.3<r<1/3\) put \(c=\sqrt{1-1/(4r)}\).
In the bisector plane take unit vectors \(a,b\) so that \(a\) is
the center of one simplex cone and its two opposite pair bisectors are
\(a/\sqrt6\pm\sqrt{5/6}\,b\). Take the three points
\[
 x,y=\sqrt r(ca\pm\sqrt{1-c^2}\,b),\qquad z=-\sqrt r\,a.
\]
The origin belongs to the triangle. Its circumradius is \(\sqrt r\),
and \(\|x-y\|=1\) while \(\|x-z\|^2=\|y-z\|^2=2r(1+c)<1\).
Since \(c>1/\sqrt6\), both \(x,y\) are positive combinations of their
respective bisectors and \(a\), hence strictly inside the same cone.
An open set of nearby orientations thus fails for this same triangle.
This example only rules out a measure-zero argument for bad rotations.

## Reproduction

Use Python 3 and Clang with signed overflow traps. This directory
includes the two inputs from [Xiang's v1.0.0 release](https://zenodo.org/records/25246007).
The certificate is gzip-compressed. The original MIT notices from
[Xiang](certificates/LICENSE) and [Pullagurla](verification/pullagurla/LICENSE)
apply to the certificate and the latter's C verifier. The script checks
both uncompressed files against their SHA-256 digests. It modifies
a temporary copy of the certificate and of the C verifier. All
numerical decisions use integers.

Run this from the repository root.

```sh
python3 -B tools/d4small/verify.py
```

A successful check at the stated threshold gives 1,653 original
two-phase leaves, 311 and 46,399 leaves on the two subintervals
for the strengthened separation test, 178,555 tree nodes and
29,560,414 three-dimensional leaves.

For a weaker version append `--elementary` to the same command. This
proves \(r=0.3092201\) using \(h_*=0.139626\),
\(\beta_*=0.112003\), \(\delta_*=0.027623\) and
\(10^{-8}(180,90,90)\) for the three allowances. Here \(45h_*<2\pi\)
so the elementary union bound works directly. The successful run
checked 178,555 tree nodes and 29,770,128 three-dimensional leaves.
