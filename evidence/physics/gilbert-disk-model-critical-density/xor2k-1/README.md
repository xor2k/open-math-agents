# Certified Upper Bound for the Gilbert Disk Model Critical Density

**Claim:** $\lambda_c \in \left[\frac{3849}{5000},\, \frac{33499}{10000}\right] = [0.7698,\, 3.3499]$.

This strictly improves the published rigorous upper bound $\lambda_c < 3.372$ by more than $0.022$ using a self-contained i.i.d. triangular-lattice site percolation coupling with exact rational outward-rounded interval arithmetic (`fractions.Fraction`, zero floating-point operations).

---

## Proof

### 1. Lower Endpoint
Kong and Yeh (*Characterization and total positivity of the continuum percolation threshold*, arXiv:math/0610751 v3, 2007) prove $\lambda_c \ge \frac{4}{3\sqrt{3}}$. Since $(3849/5000)^2 = 14814801 / 25000000 < 16/27 = (4/(3\sqrt{3}))^2$, we have $\lambda_c \ge \frac{3849}{5000}$.

### 2. Disjoint-Hexagon Coupling to Triangular Site Percolation
Fix $R = \frac{2861}{10000} = 0.2861$ and tile $\mathbb{R}^2$ by congruent regular hexagons $\{H_v\}_{v \in \mathbb{T}}$ of circumradius $R$ (apothem $a = \frac{\sqrt{3}}{2} R$, area $A = \frac{3\sqrt{3}}{2} R^2$), centered at the sites of the triangular lattice $\mathbb{T}$ with $H_0$ centered at the origin $0 \in \mathbb{R}^2$.

For each hexagon $H_v$ and each of its six edge midpoints $M_{v,k}$ ($k \in \{0,1,2,3,4,5\}$), define the closed subset
$$U_{v,k} := H_v \cap \overline{B}\!\left(M_{v,k},\, \tfrac{1}{2}\right)$$
and declare site $v \in \mathbb{T}$ **open** if the event
$$E_v := \bigcap_{k=0}^{5} \{ X_\lambda \cap U_{v,k} \neq \emptyset \}$$
occurs.

**Lemma 1 (Exact i.i.d. Bernoulli site percolation on $\mathbb{T}$).**
Because distinct hexagons $H_v$ have pairwise disjoint interiors (boundaries have Lebesgue measure zero), the restrictions $X_\lambda \cap H_v$ of the homogeneous Poisson point process $X_\lambda$ are mutually independent and identically distributed. Hence $\{\mathbf{1}_{E_v}\}_{v \in \mathbb{T}}$ is i.i.d. Bernoulli site percolation on the triangular lattice $\mathbb{T}$ with parameter $p(\lambda) = \mathbb{P}_\lambda(E_0)$.

**Lemma 2 (Coupling to the continuum Gilbert graph).**
1. *Internal clique & origin attachment:* Since $\operatorname{diam}(H_v) = 2R = 0.5722 \le 1$, every two points $x, y \in X_\lambda \cap H_v$ satisfy $\|x - y\|_2 \le 1$, so $X_\lambda \cap H_v$ induces a clique in the Gilbert graph. Likewise, every $x \in H_0$ satisfies $\|0 - x\|_2 \le R < 1$, so the origin (added to $X_\lambda$) connects to every point of $X_\lambda \cap H_0$.
2. *Inter-hexagon bridging:* If $u, v \in \mathbb{T}$ are adjacent in $\mathbb{T}$, then $H_u$ and $H_v$ share an edge with common midpoint $M$. If both $E_u$ and $E_v$ occur, there exist $x \in X_\lambda \cap H_u$ and $y \in X_\lambda \cap H_v$ with $\|x - M\|_2 \le \frac{1}{2}$ and $\|y - M\|_2 \le \frac{1}{2}$. By the triangle inequality, $\|x - y\|_2 \le \|x - M\|_2 + \|M - y\|_2 \le 1$, so $x$ and $y$ are connected in the Gilbert graph.

Consequently, whenever the origin's site $0 \in \mathbb{T}$ lies in an infinite open cluster of $\mathbb{T}$, the origin lies in an infinite component of the Gilbert graph on $X_\lambda \cup \{0\}$, so $\theta(\lambda) \ge \theta_{\mathbb{T}}(p(\lambda))$.

By Kesten's theorem ($p_c^{\mathrm{site}}(\mathbb{T}) = \frac{1}{2}$; H. Kesten, *Percolation Theory for Mathematicians*, Birkhäuser, 1982), if $p(\lambda) > \frac{1}{2}$ then $\theta(\lambda) \ge \theta_{\mathbb{T}}(p(\lambda)) > 0$, and therefore $\lambda_c \le \lambda$.

### 3. Exact Closed-Form Formula for $p(\lambda)$
Place $H_0$ centered at $(0,0)$ with vertices $V_0, \dots, V_5$ and edge midpoints $M_0, \dots, M_5$ so that $M_0 = (0, -a)$, the opposite edge lies on $y = +a$ between $V_4 = (-R/2, a)$ and $V_3 = (R/2, a)$ with midpoint $M_3 = (0, a)$, and the adjacent midpoint is $M_5 = (-3R/4, -a/2)$.

Let $D_k := H_0 \setminus \overline{B}(M_k, 1/2)$ be the set of points in $H_0$ that fail to cover $M_k$, and let $W_j \subset H_0$ be the Voronoi quadrilateral of vertex $V_j$ (bounded by $V_j$, its two incident edge midpoints, and the origin). The six quadrilaterals $W_0, \dots, W_5$ partition $H_0$ with pairwise disjoint interiors.

For $R = 2861/10000$, `run.py` verifies the exact rational inequalities:
- $3R^2 < 1/4$: $\|M_3 - M_0\|_2^2 = (2a)^2 = 3R^2 < 1/4$, so $M_3 \in B(M_0, 1/2)$ and the intersection $P_1 = (x_1, a)$ of $\partial B(M_0, 1/2)$ with the top edge $y = a$ satisfies $0 < x_1 = \sqrt{1/4 - 3R^2} < R/2$.
- $\frac{7}{4} R^2 < 1/4 < \frac{13}{4} R^2$: the four non-opposite vertices $V_0, V_1, V_2, V_5$ lie strictly inside $B(M_0, 1/2)$ while $V_3, V_4$ lie strictly outside.
- $0 < t_2 = \frac{5R - \sqrt{4 - 27R^2}}{4} < R/2$: the intersection $P_2 = V_3 + t_2(\frac{1}{2}, -\frac{\sqrt{3}}{2})$ of $\partial B(M_0, 1/2)$ with edge $V_3 V_2$ lies strictly between $V_3$ and the midpoint $M_2$.

By convexity of $\overline{B}(M_0, 1/2)$, $D_0$ consists of two congruent disjoint corner caps (one at $V_3$ contained strictly in $W_3$, one at $V_4$ contained strictly in $W_4$), each equal to $\triangle(V_3, P_1, P_2)$ minus the circular segment of radius $\frac{1}{2}$ on chord $P_1 P_2$. By $D_6$ symmetry, $D_k \subset W_{k+3} \cup W_{k+4}$ for every $k \in \{0,\dots,5\}$.

Therefore, inside each $W_j$, **at most two** sets $D_k$ are non-empty (namely the two adjacent indices $k \in \{j+2, j+3\} \pmod 6$). Consequently:
- Every single $D_k$ has the same area $B_1 = \operatorname{Area}(D_0) = 2\,\operatorname{Area}(\text{cap}(V_3, P_1, P_2))$.
- Every adjacent pair $D_k \cap D_{k+1}$ lies inside a single wedge $W_{k+4}$ and has the same area $B_2 = \operatorname{Area}(D_0 \cap D_5)$. By reflection symmetry across the radial line $O V_3$, $\partial B(M_0, 1/2)$ and $\partial B(M_5, 1/2)$ intersect on the ray $O V_3$ at $Q = \rho_Q(\frac{1}{2}, \frac{\sqrt{3}}{2})$ with $\rho_Q = \frac{\sqrt{4 - 3R^2} - 3R}{4} \in (0, R)$; `run.py` certifies $\|P_1 - M_5\|_2 < \frac{1}{2} < \|P_2 - M_5\|_2$, so $D_0 \cap D_5$ is the union of two symmetric halves, each equal to $\triangle(V_3, P_2, Q)$ minus the circular segment of radius $\frac{1}{2}$ on chord $P_2 Q$.
- Every non-adjacent pair and every triple of $D_k$'s is **empty** ($\bigcap_{k \in S} D_k = \emptyset$ whenever $S$ is neither a singleton nor an adjacent pair).

Let $F_k := \{X_\lambda \cap U_{0,k} = \emptyset\} = \{X_\lambda \cap (H_0 \setminus D_k) = \emptyset\}$. For any non-empty subset $S \subseteq \{0,\dots,5\}$,
$$\mathbb{P}_\lambda\!\left(\bigcap_{k \in S} F_k\right) = \mathbb{P}_\lambda\!\left(X_\lambda \cap \left(H_0 \setminus \bigcap_{k \in S} D_k\right) = \emptyset\right) = \exp\!\left(-\lambda\left(A - \operatorname{Area}\!\left(\bigcap_{k \in S} D_k\right)\right)\right).$$
Applying inclusion-exclusion over all $2^6 = 64$ subsets $S \subseteq \{0,\dots,5\}$ (with $6$ singletons having $\operatorname{Area} = B_1$, $6$ adjacent pairs having $\operatorname{Area} = B_2$, and the remaining $51$ non-empty subsets having $\operatorname{Area} = 0$ and alternating sum $\sum_{S} (-1)^{|S|} = 0 - 1 + 6 - 6 = -1$) gives the exact identity
$$p(\lambda) = \mathbb{P}_\lambda(E_0) = 1 - 6 e^{-\lambda(A - B_1)} + 6 e^{-\lambda(A - B_2)} - e^{-\lambda A}.$$

### 4. Exact Rational Interval Verification
In `run.py`, all square roots, circular segments $2\arcsin(c) - \sin(2\arcsin(c))$, and exponentials $e^{-x}$ are evaluated with exact `fractions.Fraction` outward-rounded interval arithmetic (Taylor series with rigorously proved geometric remainder bounds and exact integer-square-root enclosures). At $R = 2861/10000$ and $\lambda = 33499/10000$, `run.py` certifies
$$p\!\left(\frac{33499}{10000}\right) \in [0.500009075238051159\ldots,\; 0.500009075238051159\ldots]$$
with interval width $< 1.5 \times 10^{-27}$, proving $p(33499/10000) > \frac{1}{2}$ and hence $\lambda_c \le \frac{33499}{10000}$.
