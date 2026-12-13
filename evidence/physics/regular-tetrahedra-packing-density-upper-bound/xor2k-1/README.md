# A quantitative void bound from edge neighborhoods

For arbitrary packings by congruent regular tetrahedra I obtain
\[
 4000/4671\le\phi_T\le 1-655229/10^{20}.
\]
This improves the stated 2011 upper estimate but falls short of 0.99.
The upper argument uses local balls as in Gravel, Elser and Kallus
(Discrete Comput. Geom. 46, 2011, arXiv:1008.2830). The key estimates
here compare caps at two radii and use a sum of distances to wedge axes.
All decimals below denote rationals. Boundaries of solids can be ignored
in volume calculations. Local finiteness follows from disjoint interiors,
positive common volume and bounded diameter.

## Wedges in balls

Take unit edge length. The internal dihedral angle is
\(\theta=\arccos(1/3)\) by the dot products of the face normals.
Write \(A=\theta/(2\pi)\), \(a=.19591<A<b=.19592\).
For a dihedral wedge of this angle and a ball whose center is outside
the open wedge, put \(z=\) distance to the edge line divided by ball radius.
For \(0\le z\le 1\) its volume fraction satisfies
\[
 a-lz\le W\le b+uz+vz^2,\qquad
 (l,u,v)=(.434,.354,.076).
\]

To prove this, scale to radius one and project perpendicular to the edge.
At fixed distance from the edge the ball's chord length parallel to the
edge is a nonincreasing function of angular separation from the center's
projected direction (use zero for a miss). Its integral over the sector
decreases as the center direction moves from the bisector to the opposite
bisector. Indeed the derivative of the moving angular integral is the
far endpoint value minus the near endpoint value, ordered by their cosines
even across the angular cut. Thus the minimum is on the opposite bisector
and the maximum allowed is along a boundary ray. At zero distance the
fraction is A.

Translate the ball along the chosen direction. The volume derivative is
the sum over the two faces of inward normal speed times face area inside
the ball. This follows by holding the ball fixed and translating the
wedge oppositely, integrating the swept slabs (their overlap is of second
order). Along the opposite bisector each speed is
\(-\sin(\theta/2)\) and each area is at most half a unit disk since
the center projects behind the edge on both faces. Dividing by
\(4\pi/3\) gives loss rate at most \(3\sin(\theta/2)/4<l\).
Along a boundary ray only the other face contributes, with speed
\(\sin\theta\). At displacement s the disk center on that plane is
\(s\cos\theta\) ahead of the edge, so the area is at most
\(\pi/2+2s\cos\theta\) by bounding strip width times diameter.
Integration gives coefficients \(3\sin\theta/8<u\) and
\(3\sin\theta\cos\theta/(4\pi)<v\).
The script checks these by squaring. It brackets pi using Machin's
identity and alternating arctangent sums, then compares alternating
cosine bounds with 1/3 to certify a and b.

## Obtaining enough usable edge length

Set \(D=.032,\ S=4D,\ R=D/3\). Trim .2 from each end of every edge.
At every remaining point the two nonincident face planes are at least
\(.2\sqrt{2/3}\) away (linear interpolation of the tetrahedron altitude).
We need this to exceed S+D.
This strict inequality is checked. Distinct trimmed edges of the same
tetrahedron are separated by at least .2, by the 60 degree angle at a
common vertex or the opposite-line distance \(1/\sqrt2\).

Discard trimmed points within D of any packing vertex. For a fixed
vertex, every trimmed edge meeting its D-ball gives a full wedge
description of its tetrahedron throughout the concentric S-ball by the
preceding margins. These tetrahedra are distinct since \(2D<.2\).
The vertex cannot be interior to any tetrahedron. If the line distance
is \(pD\), the discarded length is at most \(2D\sqrt{1-p^2}\).
The volume fraction in the S-ball is at least
\[
 a-(lD/S)p\ge w\sqrt{1-p^2},\qquad w=.162,
\]
by Cauchy-Schwarz and \(w^2+(lD/S)^2<a^2\).
Summing bounds the cost per vertex by \(2D/w\).
Thus the usable length per tetrahedron after boundary errors is at least
\(L=6(1-2\cdot .2)-8D/w>0\).

## Local alternatives at a usable point X

In the open R-ball about X each tetrahedron with positive intersection
is a half-space or wedge restricted to the ball. Indeed if three planes
cut the ball their common vertex is at distance at most 3R. The matrix
of three unit outward normal rows has row Gram matrix with diagonal 1
and off-diagonal -1/3, hence smallest singular value \(1/\sqrt3\).
Apply its inverse to the three signed distances. This would contradict
the vertex exclusion. Other planes leave the whole ball on the allowed
side. No solid contains X in its interior since X is on a packed edge.

List the wedges by increasing line distance \(d_i\), starting with
the given edge at zero, padding with infinity. Put
\(P_k=\sum_{i=1}^k d_i\). Use \(f=.94<\sin\theta\).
At any radius B at most R, wedges with \(d_i\ge B/f\) give just
caps or empty intersections. Indeed in perpendicular projection the
ball subtends an angular interval of half-width at most
\(\arcsin f<\theta\) from the edge. Its midpoint is outside the open
sector. If it meets the sector, it enters across one ray and cannot
reach the other. The entering half-plane alone suffices on this disk
(the interval also cannot reach the opposite extension of the entering
ray since its total width is less than pi). All such caps and those
from single planes occupy at most half the ball.

Use these parameters in descending k order.

| k | t | h | x |
|---|---|---|---|
|5|.774|.042|.7633|
|4|.353|.171|.2871|
|3|.137|.085|.0678|
|2|.52|.131|.4845|
|1|.66|0|.2676|

Set \(B_5=.38 f R\) and
\(B_{k-1}=h_k B_k/(1/f+h_{k-1})\).
For at least one k,
\[
 P_k\le h_k B_k,\qquad d_{k+1}\ge B_k/f.
\]
Take the largest k passing the first test, which always exists by
\(P_1=0\). For k below five the second follows by subtracting
\(P_k\) from the failed next sum. For five, a closer sixth would give
total fraction in the R-ball at least
\(6a-l(h_5+1/f)B_5/R>1\), impossible.

## Two radii

Fix this row and abbreviate \(B=B_k\). In the B-ball the first k
wedges leave at most \(m=1-ka+lh\) for all caps by the lower
estimate. A cap at normalized plane distance y has fraction
\(F(y)=(2-3y+y^3)/4\) for \(0\le y\le1\), zero above 1,
by disk integration. At radius \(r=tB\) its fraction becomes
\(F(y/t)\). As a function of the original fraction this is increasing
(in the weak sense) and convex. Its slope is zero for \(y\ge t\)
and otherwise \((1-y^2/t^2)/(t(1-y^2))\), increasing as y decreases.
Hence under total budget m the smaller-ball sum is bounded by filling
\(n=\lfloor 2m\rfloor\) hemispheres and one residual cap. Indeed moving
mass from the smaller to the larger of two partial entries until one
hits an endpoint can only increase the sum, and zero entries can be
appended to exhaust the budget.
The table satisfies \(F(x)\ge m-n/2\), giving upper bound
\(n/2+F(x/t)\).
For the first k wedges the sum of normalized distances is at most
\(z=h/t<1\), so the sum of squares is at most \(z^2\).
The script certifies the positive void fraction
\[
 g_k=1-kb-uz-vz^2-n/2-F(x/t)>0
\]
at the fixed radius \(r_k=t_k B_k\) for this row.

## Integrating the void

Take a window of radius H (balls or cubes) and count N tetrahedra
with centers inside. Those within any fixed distance of its boundary
number \(O(H^2)\) uniformly by disjoint volume in a thickened shell.
Consequently usable length on the counted tetrahedra is at least
\(NL-O(H^2)\), allowing for all vertices of exterior tetrahedra
that could affect the count. Partition the usable points by their
selected row, counting each edge separately. These sets are measurable
by local finiteness and the plane and distance tests.

For each row integrate the void volume of its r-balls along the
corresponding length. By Fubini each void point contributes at most
10r in this integral. Indeed the trimmed edges within r come from
distinct tetrahedra, each described by a wedge throughout the S-ball
about that void point since \(r<D\). Six would occupy fraction
at least \(6(a-lr/S)>1\), checked for every row. Each of at most
five lines gives length at most 2r. If E is void volume in the window
enlarged by 2, the integrated lower bounds therefore give
\[
 NL-O(H^2)\le E C,\qquad
 C=\sum_k\frac{10r_k}{g_k(4\pi_{\rm lo}/3)r_k^3}.
\]
Here \(\pi_{\rm lo}=3.1415926\).
For tetrahedron volume \(V=\sqrt2/12\), E equals window volume
minus NV up to \(O(H^2)\). Dividing by window volume and taking
upper limits bounds every upper density by \(V/(V+L/C)\).
The script increases V to .117852 and rounds this upper bound upward
to a multiple of \(10^{-20}\).

## Lower endpoint and reproduction

The periodic example uses the double dimer of Chen, Engel and Glotzer,
Discrete Comput. Geom. (2010), DOI 10.1007/s00454-010-9273-0,
arXiv:0912.4210. The function packing gives integer coordinates
scaled by 320. Two tetrahedra share p,q,r and two are their negatives
translated by shift. The lattice generators are the three pairwise
sums of a,b,c in that function. Six squared distances per solid
certify regularity and determinants give the cell and solid volumes.

For every pair T,U in the motif, intersection with U translated by
a lattice vector v requires v in T-U. Dotting with each cross product
of the other two generators bounds the corresponding absolute integer
coefficient by the maximum absolute dot product on vertex differences
divided by the absolute lattice determinant. The script enumerates
these inclusive integer ranges, skipping only the identical copy
and using reversal symmetry. In every case it finds a nonzero integer
axis n with
\(\max_T n\cdot x\le\min_U n\cdot x+n\cdot v\).
This directly separates interiors, including in contact cases.
Thus the volume ratio is attained.

Run with Python 3.12 using `python3 -I run.py`. All tests and the
returned endpoints use integers and Fraction arithmetic.
