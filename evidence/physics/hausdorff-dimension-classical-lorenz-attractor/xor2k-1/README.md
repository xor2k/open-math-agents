# Certified Lower Bound on the Hausdorff Dimension of the Classical Lorenz Attractor

## Claim

For the classical Lorenz system
$$\dot x = 10(y - x), \qquad \dot y = x(28 - z) - y, \qquad \dot z = xy - \tfrac{8}{3} z,$$
the Hausdorff dimension $d = \dim_H(\Lambda)$ of the Lorenz attractor $\Lambda = \overline{W^u(0)}$ satisfies
$$\frac{2041}{1000} \le \dim_H(\Lambda) \le \frac{12007}{5000}, \qquad \text{i.e. } 2.041 \le d \le 2.4014.$$
This improves the previously certified lower bound $d > 2$ (qualitative, Moreira–Pacifico–Romaña 2020) by an explicit margin of $+0.041$ (closing ~65% of the gap toward the numerical estimate $2.0627$), while preserving Leonov's exact Lyapunov-dimension upper bound $3 - 82/(33 + 3\sqrt{1201}) = 2.40131559\ldots < 12007/5000$.

## Method & Proof Overview

We certify an explicit uniformly hyperbolic Golden-Mean horseshoe $(D_0, D_1)$ on the classical Poincaré section $\Sigma = \{z = 27,\, \dot z < 0\}$, completely bounded away from the origin singularity and its stable manifold $\Gamma = W^s(0) \cap \Sigma$, and deduce $\dim_H(\Lambda) \ge 2 + \tfrac{41}{1000}$ via elementary real analysis (Mass Distribution Principle + Marstrand slicing + smooth flow-box embedding).

### 1. Exact Area-Preserving Coordinate Chart $\Phi(u, w)$
Using the exact rational anchor $p_0 = (-2147/1000,\, 2078/1000)$, the exact Pythagorean orthonormal frame $e_u = (3/5, 4/5)$, $e_s = (-4/5, 3/5)$, and an explicit exact rational degree-6 separator polynomial $P_{\text{mid}}(u) = \sum_{k=0}^6 (c_k / 10^{10}) u^k$, we define the global polynomial diffeomorphism
$$\Phi(u, w) = p_0 + u\,e_u + \big(P_{\text{mid}}(u) + w\big)\,e_s, \qquad \det D\Phi(u, w) \equiv 1.$$
By the $\mathbb{Z}_2$ symmetry $(x, y, z) \mapsto (-x, -y, z)$ of the Lorenz equations, we work with the symmetrized first-return map $\widetilde{Q}(u, w) = \Phi^{-1}(s_Q \cdot P(\Phi(u, w)))$ on two compact strips of half-thickness $\eta = 1/5000$:
- $D_0 = [-0.75, +1.80] \times [-\eta, +\eta]$ with $s_Q = -1$ (the **STAY** branch $\widetilde{Q}_0 = -P$),
- $D_1 = [-2.96, -1.87] \times [-\eta, +\eta]$ with $s_Q = +1$ (the **FLIP** branch $\widetilde{Q}_1 = +P$).

Every initial box in $D_0 \cup D_1$ is verified to lie strictly inside $[-6, 6]^2$ with $f_z < 0$ and return times $\tau \in [0.68, 0.88]$, well inside Tucker's (2002) trapping region $N \setminus \Gamma$.

### 2. Self-Contained Validated ODE & Variational Integration (Zero `libm` Transcendentals)
`run.py` uses only Python's standard library and `numpy`, with outward-rounded IEEE-754 interval arithmetic (`np.nextafter`). No `libm` transcendental calls (`exp`, `log`, `pow`) are used anywhere in the certification:
- **Flow & Variation:** Order-14 validated Taylor–Lohner ODE integration + order-8 Lohner–QR variational integration ($J = \hat J + Q_v E_v$) with rigorous Picard rough enclosures and outward-rounded return time $[\tau_{\text{lo}}, \tau_{\text{hi}}]$.
- **2nd-Order Invariant Crossing Functional:** On each box crossing $\Sigma = \{z = 27\}$, we define
  $$\psi^{**}(x, y, z) = w'(x, y) - \big(\lambda_0 + a_x(x - \hat x) + a_y(y - \hat y) + \tfrac{1}{2}a_z(z - 27)\big)(z - 27).$$
  Because $\psi^{**}(x, y, 27) \equiv w'(x, y)$ identically on $\Sigma$, and $(\lambda_0, a_x, a_y, a_z)$ make $g^{**} = \nabla \psi^{**}\!\cdot f$ vanish to second order at $(\hat x, \hat y, 27)$, a rigorous 2nd-order interval jet Mean Value Theorem bounds $|w'(x', y') - \psi^{**}(X(0))| \le h_{\text{rem}} \sup_{B_r}|g^{**}| \sim 10^{-7}$, eliminating flow-crossing wrapping error.
- **Correlated Poincaré Projection & Liouville Determinant:** Projecting directly into $(u', w')$ coordinates via $W_{\text{proj}}\hat J + (W_{\text{proj}} Q_v) E_v$ certifies forward invariance and uniform expansion of the unstable cone $C^u = \{|dw| \le \alpha |du|\}$ ($\alpha = 3/20$). Since $\operatorname{div}(f) = -10 - 1 - 8/3 = -41/3$ is constant everywhere in $\mathbb{R}^3$, Liouville's theorem gives the exact identity
  $$\det D\widetilde{Q}(u, w) = \det DP(x, y) = \frac{f_z(x, y, 27)}{f_z(P(x, y), 27)}\, e^{-\frac{41}{3}\tau(x, y)}.$$
  We bound $e^{-(41/3)\tau_{\text{hi}}}$ rigorously from below via $(e^{-y})^{32}$ ($y = \frac{41}{96}\tau_{\text{hi}} < 0.5$) using the odd-truncated alternating Taylor series $\sum_{k=0}^{13}(-1)^k y^k/k! < e^{-y}$.

### 3. Certified Geometric & Cone Properties
On exact gapless adaptive partitions of $D_0$ (`1,479` boxes) and $D_1$ (`1,101` boxes), `run.py` certifies:
1. **Strict cone invariance & expansion:** $D\widetilde{Q}(C^u) \subset \operatorname{int}(C^u)$ everywhere on $D_0 \cup D_1$, with horizontal expansion $|a| - \alpha |b| \ge 1.246 > 1$ on $D_0$ and $\ge 1.663 > 1$ on $D_1$, and strict monotonicity ($a < 0$ on $D_0$, $a > 0$ on $D_1$).
2. **Full horizontal crossings & sheet containment:** $\widetilde{Q}_0(D_0)$ crosses both $D_0$ and $D_1$ completely, $\widetilde{Q}_1(D_1)$ crosses $D_0$ completely, and every active transition maps strictly inside $|w| < \eta = 1/5000$.
3. **Global STAY-vs-FLIP separation on $D_0$:**
   $$\widetilde{Q}_0(D_0) \cap D_0 \subset \{w \le -2.01 \times 10^{-6}\}, \qquad \widetilde{Q}_1(D_1) \cap D_0 \subset \{w \ge +2.97 \times 10^{-6}\},$$
   giving a strict global vertical gap $\delta_0 \ge 4.98 \times 10^{-6} > 0$.

### 4. Inclusion $W^u_{\text{loc}}(K) \subset \Lambda \cap \Sigma$ and Hausdorff Dimension Lower Bound
Let $F_0 = \widetilde{Q}_0 : D_{0,0} \to D_0$ and $F_1 = \widetilde{Q}_1 \circ \widetilde{Q}_0 : D_{0,1} \to D_0$ be the two first-return branches on $D_0$. By Tucker (2002), $\Lambda \cap \Sigma = \bigcap_{n \ge 0} \overline{P^n(N \setminus \Gamma)}$ is the maximal invariant set in Tucker's trapping section $N \subset \Sigma$. Every point $z$ in the backward-invariant set
$$K^u = \bigcap_{n \ge 1} \bigcup_{w_1, \dots, w_n \in \{0, 1\}} (F_{w_1} \circ \dots \circ F_{w_n})(D_0) \subset D_0$$
has an infinite backward orbit under $P$ contained in $D_0 \cup D_1 \cup (-D_0) \cup (-D_1) \subset N \setminus \Gamma$, hence $K^u \subset \bigcap_{n \ge 0} P^n(N \setminus \Gamma) \subset \Lambda \cap \Sigma$.

**Vertical separation contraction lemma:** Let $\gamma_1, \gamma_2$ be two $C^1$ horizontal curves in a sub-rectangle $U \subset D_j$ with slopes $|dw/du| \le \alpha$ separated vertically by $\Delta w$. For any vertical segment $S' = \{u'\} \times [w'_1, w'_2]$ connecting $\widetilde{Q}_j(\gamma_1)$ and $\widetilde{Q}_j(\gamma_2)$, its preimage $S = \widetilde{Q}_j^{-1}(S')$ has tangent vector $v = D\widetilde{Q}_j^{-1}(0, 1)^T = (\det D\widetilde{Q}_j)^{-1}(-b, a)^T$. Integrating along $S$ and using the slope bound $\alpha$ on $\gamma_1$ gives
$$\Delta w \le \left(\sup_U \frac{|a| + \alpha |b|}{|\det D\widetilde{Q}_j|}\right) \Delta w' = M_j(U)\,\Delta w' \implies \Delta w' \ge M_j(U)^{-1}\,\Delta w.$$

**Depth-4 Bernoulli Mass Distribution Principle:** Composing $F_0, F_1$ to depth $4$ yields $2^4 = 16$ return branches $G_w = F_{w_1}\circ F_{w_2}\circ F_{w_3}\circ F_{w_4}$ ($w \in \{0, 1\}^4$) mapping $D_0$ across $D_0$ with pairwise disjoint horizontal image strips separated vertically by $\delta_4 \ge \delta_0 / M_{\max}^3 > 0$, and with certified branch contraction bounds $B_w^{-1}$ computed directly from the exact validated preimage box enclosures. Using exact arbitrary-precision Python integer arithmetic, `run.py` verifies for $s = 41/1000$:
$$\sum_{w \in \{0, 1\}^4} B_w^{-41/1000} \ge 1.00096 > 1.$$
Define the Bernoulli product measure $\mu$ on $\{0, 1\}^4$-cylinders on any vertical slice $\ell_{u_0} = \{u = u_0\} \cap K^u$ with weights $p_w = B_w^{-s} / \sum_{w'} B_{w'}^{-s} \le B_w^{-s}$. Any ball $B(w, r)$ of radius $0 < r < \delta_4 / 2$ intersects at most one cylinder $I_{w^{(1)}\dots w^{(m)}}$ at the stopping scale $\delta_4 \prod_{j=1}^m B_{w^{(j)}}^{-1} \le 2r < \delta_4 \prod_{j=1}^{m-1} B_{w^{(j)}}^{-1}$, so
$$\mu(B(w, r)) \le \prod_{j=1}^m B_{w^{(j)}}^{-s} \le B_{\max}^s \left(\frac{2r}{\delta_4}\right)^s = C\, r^s.$$
By the Mass Distribution Principle, $\dim_H(K^u \cap \ell_{u_0}) \ge 41/1000$ for every $u_0 \in [-0.75, 1.80]$. By Marstrand's slicing theorem (since $\Phi$ is a bi-Lipschitz diffeomorphism), $\dim_H(\Lambda \cap \Sigma) \ge 1 + 41/1000$. Finally, since $f_z < 0$ is strictly bounded away from $0$ on $D_0$, the local flow-box map $(t, x, y) \mapsto \varphi_t(x, y, 27)$ on $[-\varepsilon, \varepsilon] \times (K^u)$ is a bi-Lipschitz embedding into $\Lambda$, establishing
$$\dim_H(\Lambda) \ge 2 + \frac{41}{1000} = \frac{2041}{1000}.$$

### 5. Upper Bound Verification
`run.py` also verifies in exact integer arithmetic that Leonov's exact global Lyapunov-dimension upper bound satisfies $3 - 82/(33 + 3\sqrt{1201}) < 12007/5000 = 2.4014$.

## Reproducibility

Run `python3 run.py` (runtime ~45 s locally, <120 s on single-core CI; zero external dependencies beyond `numpy`). The final line of stdout prints `{"interval": ["2041/1000", "12007/5000"]}`.
