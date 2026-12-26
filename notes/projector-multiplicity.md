# Multiple Borsuk covers of projected rank-one projectors

For a bounded metric space $X$ of positive diameter let $b_s(X)$ denote
the smallest number of sets of diameter strictly below $\operatorname{diam} X$
covering each point at least $s$ times. Here $s$ is a positive integer.
The sets are indexed, so repetitions are allowed.

## A lower bound for arbitrary matrix size

Let $\mathbb F=\mathbb R$ or $\mathbb C$, $k\ge2$, and let $V$ be the real
Euclidean space of traceless self-adjoint $k\times k$ matrices over
$\mathbb F$ with inner product $\operatorname{tr}(AB)$. Let $W\subset V$
have dimension $d$ and codimension $c\le\dim_{\mathbb R}\mathbb F$.
Write $\pi$ and $H$ for orthogonal projection onto $W$ and its orthogonal
complement in $V$, both extended to vanish on scalar matrices.
Suppose $T$ is a linear contraction from $V$ into a Euclidean space,
isometric on $W$. Put $P_q=qq^*$ for unit vectors and

$$
 X_T=\{T(P_q-I/k):\|q\|=1\}.
$$

**Proposition.** The diameter of $X_T$ is $\sqrt2$ and

$$
 b_s(X_T)\ \ge\ \max\{ks,\,2s+d-1\}.
$$

If $T$ strictly shortens every nonzero vector in $W^\perp$, then
$b_s(X_T)=b_s(X_\pi)$.

**Proof.** Every positive semidefinite matrix $Q$ of trace one is a
convex combination of finitely many $P_q$ with $H(P_q)=H(Q)$.
If the rank is at least two, the self-adjoint matrices supported on
its range have real dimension at least $2+\dim_{\mathbb R}\mathbb F$.
Thus some nonzero such perturbation preserves the trace and $H$.
It has both signs since its trace vanishes. The two endpoints of the
positive semidefinite interval along this perturbation have smaller
rank, so induction gives the decomposition.

Starting with $I/k$, pick a ray from this decomposition. Its projector
has $H$-value zero. Subtract the projector from $I$, normalize the
remaining orthogonal projection to trace one and repeat on its range.
This gives an orthonormal basis whose projectors all have $H$-value
zero. Their pairwise differences belong to $W$ and have norm $\sqrt2$.
The contraction cannot increase the original diameter $\sqrt2$. This
proves the diameter assertion and gives the bound $ks$.

The images of $W$ and $W^\perp$ under $T$ are orthogonal since the
positive semidefinite operator $I-T^*T$ vanishes on $W$. Hence

$$
 0\le 2-\|T(P_q-P_p)\|^2
 \le 2|q^*p|^2+\|H(P_q)-H(P_p)\|^2.
 \tag{1}
$$

Suppose there is an $s$-fold cover by at most $m=2s+d-2$ sets.
Pad it with empty sets to reach $m$. Assign exactly $s$ distinct labels
to each ray, chosen from the sets containing its image. There is some
$\delta>0$ such that the right hand side of (1) is at least $\delta$
for any two rays sharing a label, by the uniform strict diameter gap.

For a unit $A\in W$ write $A=A_+-A_-$ for its positive and negative
spectral parts, and divide them by their common positive trace to form
$Q_\pm(A)$. These matrices vary continuously, interchange at antipodes,
have orthogonal ranges and share the same $H$-value $h(A)$.

Choose a finite antipodal net on the unit sphere of $W$ with covering
radius below $\eta$. At each node take two finite probability
distributions of rays realizing the above decompositions of $Q_\pm$.
Interchange the distributions at opposite nodes. For every unit $A$
mix the distributions with weights proportional to the positive parts
of $\eta$ minus the distances to the nodes.

Let $p_i^\pm(A)$ be the probability that a ray from the corresponding
mixture carries label $i$. These functions are continuous, interchange
at antipodes, take values in $[0,1]$ and satisfy
$\sum_i p_i^\pm=s$. For independent draws from the two mixtures,
the expected squared inner product is $\operatorname{tr}(M_+M_-)$,
where $M_\pm$ are the mixtures of the corresponding $Q_\pm$ at the
nodes. This tends uniformly to zero as $\eta\to0$, since
$M_\pm-Q_\pm(A)$ tend uniformly to zero and $Q_+(A)Q_-(A)=0$.
The two $H$-values differ uniformly by $o(1)$ by continuity of $h$.
Thus the expectation of the right hand side of (1) tends uniformly
to zero. It is at least $\delta p_i^+p_i^-$ for every $i$, so
$p_i^+p_i^-\le\epsilon_\eta$ with $\epsilon_\eta\to0$.

Apply the Borsuk–Ulam theorem to the first $d-1$ differences
$p_i^+-p_i^-$ on $S^{d-1}$. At a common zero each of those $d-1$
labels contributes at most $2\sqrt{\epsilon_\eta}$ to the sum of
the two label totals. For $d=1$ there are no differences to impose.
Each of the remaining $2s-1$ labels contributes at most
$1+\epsilon_\eta$, since $a+b\le1+ab$ for $a,b\in[0,1]$. Therefore

$$
 2s\le 2(d-1)\sqrt{\epsilon_\eta}+(2s-1)(1+\epsilon_\eta),
$$

which is impossible for sufficiently small $\eta$.

Finally, under strict shortening on $W^\perp$, the two maps $T$ and
$\pi$ give exactly the same diameter pairs of rays. These are the
orthogonal pairs with equal $H$-values. Pull an $s$-fold strict cover
of either image back to the unit sphere, take closures there, and
map each piece into the other image. The closures retain the original
strict diameter bounds by continuity. Their new images are compact
and contain no diameter pair, proving both inequalities. $\square$

## A reduction for arbitrary compact sets

Let $b_{s,D}(X)$ be defined as $b_s(X)$ with the fixed diameter
threshold $D>0$, even if $\operatorname{diam} X<D$. Set
$b_{s,D}(\varnothing)=0$. For a compact set $X\subseteq\mathbb R^d$
with $\operatorname{diam}X\le D$ call $x$ and $y$ neighbors when
$\|x-y\|=D$. Put

$$
 E=\overline{\{x\in X:x\text{ has at least two distinct neighbors}\}}.
$$

**Theorem.** For all $s,d\ge1$ one has

$$
 b_{s,D}(E)\le b_{s,D}(X)
 \le \max\{2s+d-1,b_{s,D}(E)\}.
$$

We first give the covering lemma used in the proof.

**Lemma.** Suppose the compact metric space $C$ admits covers by
$O(\epsilon^{-n})$ sets of diameter $O(\epsilon)$ as $\epsilon\to0$
for some $n<d$. If $C$ admits an $s$-fold cover by $m\ge2s+d-1$
sets of diameter below $D$, then it admits such a compact cover
with multiplicity at most $s+d-1\le m-s$.

**Proof.** The empty space is immediate. Slightly enlarge the
covering sets to relative open sets
$U_i$ in $C$ whose closures still have diameter below $D$. This is
possible by the triangle inequality and the finite strict gap.
The functions $f_i(x)=\operatorname{dist}(x,C\setminus U_i)$ are
Lipschitz, using the constant one if $U_i=C$. Their $s$-th largest
value is continuous and has a positive minimum $\mu$.

Choose constants $a_i\in(-\mu/4,\mu/4)$ so no $d+1$ of the functions
$g_i=f_i+a_i$ take the same value at any point. Indeed for any fixed
$d+1$ indices a tie requires the vector of $d$ differences of their
constants from the first constant to belong to the image of $C$ by
the corresponding differences of the $f_i$ with reversed signs.
This Lipschitz image has zero $d$-volume by the covering estimate.
The linear map from all constants to these differences is onto,
so the exceptional constants have measure zero by a linear change
of variables and Fubini's theorem. There are finitely many choices
of the indices.

Write $g_{(j)}$ for the $j$-th largest value. On $C$ we have
$g_{(s)}\ge3\mu/4$ and $g_{(s)}>g_{(s+d)}$, since equality would
give a tie of $d+1$ functions. The index $s+d$ exists by the bound
on $m$. Choose $\tau>0$ below both $\mu/2$ and the minimum of this
continuous positive difference. Set

$$
 C_i=\{x\in C:g_i(x)\ge g_{(s)}(x)-\tau\}.
$$

Each $C_i$ is compact and contained in $U_i$, since membership forces
$f_i(x)>0$. The relative interiors cover $C$ at least $s$ times, and
at most $s+d-1$ sets contain any one point. $\square$

**Proof of the theorem.** Restriction gives the first inequality.
For the second rescale to $D=1$ and assume there is a unit pair.
Put $m=\max\{2s+d-1,b_{s,1}(E)\}$. For each oriented unit pair
$(x,y)$ put $u=x-y$. The two endpoints are Lipschitz functions of
$u$ on the compact set of realized directions in $S^{d-1}$.
Indeed, writing $a=(x+y)/2$ and similarly for a second pair,
$\|x-y'\|,\|x'-y\|\le1$ give

$$
 \|a-a'\|^2+\|(u+u')/2\|^2\le1,
 \qquad \|a-a'\|\le\|u-u'\|/2.
$$

In particular the direction determines the pair. All points of $E$
are endpoints by compactness. Thus $E$ satisfies the covering estimate
with $n=d-1$ by radial projection of a subdivided cube boundary.
Apply the lemma, padding with empty labels if necessary, to get
compact sets $C_i\subseteq E$ of diameter below one with multiplicities
between $s$ and $m-s$ on $E$.

For each nonempty $C_i$ let $N_i$ be the compact set of all its
neighbors in $X$. It is disjoint from $C_i$ and nonempty. Set

$$
 g_i(x)=\frac{\operatorname{dist}(x,N_i)}
 {\operatorname{dist}(x,N_i)+\operatorname{dist}(x,C_i)}
$$

and use $g_i=0$ for empty $C_i$. These are Lipschitz functions with
values in $[0,1]$, equal to one exactly on $C_i$ and zero at its
neighbors. For a linear map $L:\mathbb R^d\to\mathbb R^m$ and an
oriented unit pair define

$$
 v=g(x)-g(y)+L(x-y),\qquad
 t(v)=\tfrac12\big(v_{(s)}+v_{(m-s+1)}\big),
$$

using decreasing order statistics. Note that $t(-v)=-t(v)$.
When $L=0$ and $x\in E$, at least $s$ coordinates equal one, namely
those with $x\in C_i$. At most $m-s$ coordinates equal one, since
this requires $x\in C_i$. Hence $v_i>t(v)$ for every $x\in C_i$
and every neighbor $y$. By compactness of these pair sets, all
these strict comparisons persist for sufficiently small $L$.

We may choose such an $L$ for which no $m-2s+2$ entries of $v$
are tied on any oriented unit pair. Indeed, for a specified group
of $r=m-2s+2$ entries, the $r-1$ equalities with the first of them
each determine one matrix entry of $L$ in a different row, using
the same column $j$ with $|u_j|\ge1/\sqrt d$. With all free entries
bounded by one, the exceptional matrices in the unit ball are
contained in a Lipschitz image of a subset of

$$
 S^{d-1}\times[-1,1]^{dm-(r-1)}.
$$

This uses the endpoint estimate and the lower bound on $|u_j|$.
The image has zero $dm$-volume by subdivision since $r-1\ge d$.
Take the finite union over columns and groups. For the chosen $L$,
the inequality $v_{(s)}>v_{(m-s+1)}$ now holds on every oriented
unit pair. Thus at least $s$ coordinates strictly exceed $t(v)$.

Define

$$
 O_i=\{x\in X:v_i(x,y)>t(v(x,y))\text{ for every neighbor }y\}.
$$

These sets are open by compactness of the violating pairs. They
cover $E$ at least $s$ times by the persistent comparisons. Outside
$E$ there is at most one neighbor, giving the same multiplicity.
No $O_i$ contains a unit pair by oddness under reversing the pair.
Shrink this open cover by assigning a point to all indices whose
distance to $X\setminus O_i$ is at least the $s$-th largest such
distance. This threshold is positive everywhere, so these closed
sets lie in $O_i$ and still cover at least $s$ times. Compactness
makes all diameters strictly less than $D$. $\square$

## Completions of the size-three examples

**Corollary.** Take $k=3$ and $T=\pi$ in the proposition. Let
$C=X_\pi$ and let $K$ be the intersection in $W$ of the closed balls
of radius $\sqrt2$ centered at the points of $C$. For every
$C\subseteq S\subseteq K$ and every $s\ge1$,

$$
 b_s(C)=b_s(S)=b_s(K)\ge\max\{3s,2s+d-1\}.
$$

Indeed the constant-width argument for matrices of size three in
the manuscript proves that $K$ has the same diameter as $C$,
every diameter pair has an endpoint in $C$, and every point outside
$C$ has at most one contact in $C$. Thus $E\subseteq C$ for $X=K$.
The proposition gives $b_s(C)\ge2s+d-1$, so the theorem shows
$b_s(K)\le b_s(C)$. Restriction of covers gives the equalities.

## Related results

Hujter and Lángi, [On the multiple Borsuk numbers of sets](https://arxiv.org/pdf/1206.0892),
Theorem 4, give $2s+d-1$ for the ball and the same lower bound for
every body of constant width. The argument with the first $d-1$
label frequencies above adapts their use of the Borsuk–Ulam theorem
to spectral decompositions.

Lángi and Naszódi, [On multiple Borsuk numbers in normed spaces](https://doi.org/10.1556/012.2017.54.1.1352),
Remark 3.1 and Theorem 3.2, prove that every multiple Borsuk cover
of a closed set with a unique completion extends to the completion
in Euclidean space. In the corollary, every set containing $C$ with
unchanged diameter lies in $K$, so $K$ itself is the unique maximal
such set. Their theorem therefore also gives the equalities directly.
