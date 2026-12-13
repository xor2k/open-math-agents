# Complete facet enumeration for (3,3,4,2)

The number of classes is **159**, including positivity. The computation
also gives 23,973,264 labelled facets. These agree with the list reported
by Jesus and Zambrini Cruzeiro, Phys. Rev. A 108, 052220 (2023),
[Sec. IV](https://arxiv.org/abs/2212.03212). Neither that list nor a
completeness assumption about it is used. We enumerate possible spaces
of functions vanishing on tight vertices directly.

## Coordinates and facet test

Number settings from 0, Alice outcomes from 0 to 3, and identify Bob's
strategy with the integer $i$ whose three bits are his outputs, low bit
first. Write $X_i=(1,b_0,b_1,b_2)$. In homogeneous coordinates use the
40 entries
$$
 v(f,i)=\big(X_i,\ ([f(x)=a]X_i)_{x=0,1,2;\ a=0,1,2}\big)
$$
in the indicated nested order. These entries are constants, marginals
and joint probabilities. The omitted entries follow by subtraction
using normalization and marginalization. The ten Alice functions are
independent by varying one answer at a time from the all-3 strategy.
The four Bob functions are independent by evaluation at zero and the
unit vectors. The products are therefore independent on the Cartesian
product of strategies. The affine dimension is 39.

For a nonzero slack function $q\ge 0$ in these coordinates, its tight
vertices define a facet exactly when the space of linear forms vanishing
on them has dimension one (homogeneous rank 39). Write
$$
 q(f,i)=\sum_{x=0}^2 P_{x,f(x)}(i)
$$
where each of the twelve planes $P_{xa}$ is affine on Bob's cube.
This describes all forms above, since a common Bob term can be placed
in every outcome of one setting. The only redundancy is adding to all
outcomes of setting $x$ a common affine function $A_x$ with
$\sum_x A_x=0$. Indeed a representation of zero has identical planes
within each setting by varying one answer.

Let $h_x(i)=\min_a P_{xa}(i)$ and let $S$ be the set of $i$ where
$\sum_x h_x(i)=0$. This sum is the minimum over Alice strategies,
so it is strictly positive off $S$. Define
$$
 T_{xa}=\{i\in S:P_{xa}(i)=h_x(i)\}.
$$
At each $i\in S$ the tight Alice strategies are the Cartesian product
of the three sets of minimizing answers. Thus the twelve subsets encode
the entire tight set and are recoverable from it.

## Why interpolation suffices

Suppose some $T_{xa}$ fails to affinely span the cube. Choose a nonzero
affine $L$ vanishing there. The form $[f(x)=a]L(i)$ vanishes on all
tight strategies and is nonzero. For a facet it must be proportional
to $q$, so after absorbing the factor, $L$ is nonnegative on the cube.
Every such $L$ is a nonnegative constant (its minimum) plus a sum of
nonnegative multiples of $b_j$ or $1-b_j$, by choosing the literal
according to the sign of each coefficient. The constant can also be
split using $1=b_0+(1-b_0)$. Hence $q$ is a sum of nonnegative multiples
of joint positivity forms. Each nonzero summand vanishes on all tight
vertices and must be proportional to $q$. This gives just one class,
with $3\cdot3\cdot4\cdot2$ distinct events, verified by checking one
representative. Its exceptional outcome is tight on a square only.

For every remaining facet all twelve sets span. Fix a four-point affine
basis $B_0$ in $S$. Subtract from each setting the plane interpolating
its heights on $B_0$. These three planes sum to zero since they do on
a basis. This fixes the redundancy uniquely. The heights on $S$ now
have just $d=|S|-4$ coordinates per setting, indexed by $D=S\setminus B_0$.
In what follows height vectors are extended by zeros on $B_0$.

For a spanning $T\subseteq S$ choose an affine basis $B\subseteq T$,
and let $I_B u$ interpolate heights $u$ on $B$. The equations
$$
 (I_B u)(i)-u(i)=0\qquad(i\in T)
$$
express exactly that the restriction to $T$ is affine. Define $U_x$
by imposing these equations for all four $T_{xa}$ at setting $x$.
This subspace is independent of basis choices.

**Dimension criterion.** The space of forms vanishing on the tight
strategies is isomorphic to
$$
 \ker\left(U_0\oplus U_1\oplus U_2\longrightarrow\mathbb R^d,
 \quad (u_0,u_1,u_2)\mapsto u_0+u_1+u_2\right).
$$
Indeed, for any such form, at each $i\in S$ varying one tight answer
while fixing the others shows that all its planes for that setting's
tight answers agree there. These common values sum to zero. Normalize
them on $B_0$ as above. Conversely the common values in the kernel
uniquely reconstruct every plane by interpolation on its spanning set,
and their sum on each tight strategy is zero. No inequalities are
needed in this linear dimension calculation.

Consequently $d=0$ cannot give a facet. For a facet the sum of the three
dimensions is at most $d+1$, and at least two spaces must be nonzero
since the sum map on a single summand is injective. Also if a normalized
height is zero, all four interpolating planes are zero, all four sets
equal $S$, and $U_x=0$.

## Exhaustive search in run.py

* For each orbit of subsets $S$ of size 5 through 8, take its least
  member and skip it if it has no basis. For every basis $B$ in $S$,
  form all the rows $(I_B u)(i)-u(i)$ for $i\in S\setminus B$.
  Starting with the empty row space, `flats` adds one independent row
  at a time, retaining unique reduced row spaces. Every span of a subset
  occurs because it has an independent generating subset. Their null
  spaces thus include every possible $U_x$.
* For given heights, `choices` tries every basis to obtain every possible
  plane. It keeps planes at or above the heights on $S$ and records the
  full equality mask (bit $i$ for point $i$). Equal masks determine the
  same plane because they span. It takes all multisets of four masks
  covering $S$, grouping them by the actual combined row space of
  their equations. It records the minimum plane value at each outside
  point. For one-dimensional $U_x$, both signs of a generator suffice
  to test whether any nonzero height realizes that space, since positive
  scaling preserves comparisons. This is the only advance pruning of
  individual spaces.
* Try all unordered triples of retained spaces subject to the dimension
  conditions. Concatenate their basis columns and compute the kernel
  above. For dimension one, try both signs of a generator, discarding
  zero heights in positive-dimensional spaces. Look up all choices with
  exactly the required row spaces. Use the common scale of the kernel
  generator for all settings. Accept a product of choices exactly when
  the three minima sum strictly positively at every outside point.
  On $S$ the sum of minima is already zero by coverage and the kernel
  equation. Thus the specified tight set is exact. The dimension
  criterion proves sufficiency, and every facet passes these steps.
* Sorting masks within each setting and sorting the three resulting
  tuples removes exactly Alice's relabellings. Bob acts by all 6 bit
  permutations and 8 bit flips (all XOR translations). After selecting
  $S$, only its stabilizer remains, since $S$ is recoverable. The code
  checks closure and keeps the lexicographic minimum of each orbit.
  There is no party exchange. For the labelled count, before quotienting
  by this stabilizer, multiply each Alice-sorted pattern by the number
  of distinct permutations of its three tuples and of each tuple's four
  entries, and by the orbit size of $S$.

As intermediate checks, the seven proper subset representatives give
no additional facets. For the full cube the numbers of retained spaces
in dimensions 0 through 4 are 1, 11, 98, 20, 1. There are 5,733 patterns
after Alice sorting, giving 158 classes before adding positivity.

## Exact arithmetic and access to the list

Run `python3 -I run.py`. The generator `representatives()` yields each
pair of masks and primitive integer coefficients $c$ for $c\cdot v\ge0$.
For example, from this directory run
`python3 -c 'import run; print(*run.representatives(), sep="\n")'`.
For every representative, including positivity, `check_facet` constructs
the tight rows directly among all 512 vertices, checks nullity one,
and verifies strict positivity on every remaining vertex after orienting
the normal.

All calculations use Python integers. Elimination clears a column by
cross multiplication with a positive pivot and divides rows by their
gcd. The resulting primitive pivot rows are unique since rescaling
each to pivot one gives ordinary reduced row echelon form. Null vectors
set one free coordinate to the product of pivots and the other free
coordinates to zero, then remove common factors. Interpolation reduces
the basis matrix augmented by the identity. Multiplying its inverse
by the product of positive pivots clears denominators. Plane comparisons
use this positive scale, and outside values use the least common
multiple of all such scales before minima or sums are taken. There are
no floating-point decisions, random samples or external data files.
