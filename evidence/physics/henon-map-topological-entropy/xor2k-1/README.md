# Certified Non-Trivial Upper Bound for the Topological Entropy of the Classical Hénon Map

**Claim:** $h_{\mathrm{top}}(H|_K) \in \left[\frac{46469}{100000},\; \frac{137}{200}\right] = [0.46469,\; 0.685]$.

For the classical Hénon map $H(x,y) = \left(1 + y - \frac{7}{5} x^2,\; \frac{3}{10} x\right)$ on the compact set $K$ of all bounded full orbits in $\mathbb{R}^2$, this strictly improves the only previously known rigorous upper bound $h_{\mathrm{top}}(H|_K) \le \log 2 = 0.693147\ldots$ (Newhouse 1988; Banff Open Problem #29, arXiv:2312.03907 §7.2.1).

The verification in `run.py` trusts **zero floating-point operations**: every geometric enclosure, SCC decomposition, hyperbolicity cone inequality, projective sector image, Rayleigh quotient upper bound, multiplicative potential edge check, and logarithm bound is certified in exact integer / `fractions.Fraction` arithmetic (NumPy float64 is used solely as an untrusted oracle to propose candidate integer potentials $\phi$).

---

## Proof

### 1. Lower Endpoint
Newhouse, Berz, Grote and Makino (*Contemp. Math.* 469, 2008, 243–270) rigorously prove $h_{\mathrm{top}}(H|_K) > 0.46469 = \frac{46469}{100000}$.

### 2. Escaping Box $K \subset B_0 := [-2, 2] \times \left[-\frac{16}{25}, \frac{16}{25}\right]$
Let $V_+ := \{(x, y) \in \mathbb{R}^2 : |x| \ge 2,\; |x| \ge |y|\}$ and $V_- := \{(x, y) \in \mathbb{R}^2 : |y| \ge 2,\; |y| \ge |x|\}$.
- For any $(x, y) \in V_+$,
  $$|x_1| = \left|1 + y - \frac{7}{5} x^2\right| \ge \frac{7}{5} x^2 - |x| - 1 \ge |x|\left(\frac{14}{5} - 1 - \frac{1}{2}\right) = \frac{13}{10}|x|, \qquad |y_1| = \frac{3}{10}|x| < |x_1|.$$
  Hence $H(V_+) \subset V_+$ and $|x_n| \ge (13/10)^n |x_0| \to +\infty$, so $K \cap V_+ = \emptyset$.
- Since $H^{-1}(x, y) = \left(\frac{10}{3} y,\; x - 1 + \frac{7}{5}\left(\frac{10}{3} y\right)^2\right)$, for any $(x, y) \in V_-$,
  $$|x_{-1}| = \frac{10}{3}|y|, \qquad |y_{-1}| \ge \frac{140}{9} y^2 - |y| - 1 \ge |y|\left(\frac{280}{9} - 1 - \frac{1}{2}\right) > 29|y| > |x_{-1}|.$$
  Hence $H^{-1}(V_-) \subset V_-$ and $|y_{-n}| \ge 29^n |y_0| \to +\infty$, so $K \cap V_- = \emptyset$.
- Every $(x, y) \notin [-2, 2]^2$ lies in $V_+ \cup V_-$, so $K \subset [-2, 2]^2$. Since $H(K) = K$ and $y_1 = \frac{3}{10} x_0$, every $(x, y) \in K$ satisfies $|y| \le \frac{3}{5} < \frac{16}{25}$, proving $K \subset B_0$.

### 3. Exact Dyadic SCC Decomposition & Ergodic Measure Localization
At each dyadic depth $d = 1, \dots, 10$, subdivide active closed boxes of $B_0$ into $2 \times 2$ closed dyadic sub-boxes and form the exact outer transition graph $G_d$ with a directed edge $B \to B'$ whenever the exact rational interval box $H(B)$ intersects the closed box $B'$ (computed in exact integer arithmetic).

**Lemma 1 (Localization of ergodic invariant measures).**
Let $\mu$ be any ergodic $H$-invariant Borel probability measure on $K$, and suppose $\operatorname{supp}(\mu) \subseteq \bigcup_{B \in \mathcal{B}_d} B$ for a finite collection $\mathcal{B}_d$ of closed boxes. Then there exists a single non-trivial strongly connected component (SCC) $C$ of $G_d$ such that $\operatorname{supp}(\mu) \subseteq \bigcup_{B \in C} B$.

*Proof.* Because $\mu$ is ergodic, there exists a point $z \in \operatorname{supp}(\mu)$ whose forward orbit $\{H^n(z)\}_{n \ge 0}$ is dense in $\operatorname{supp}(\mu)$. Let $S \subseteq \mathcal{B}_d$ be the set of boxes visited infinitely often by $\{H^n(z)\}_{n \ge 0}$. Since $\mathcal{B}_d$ is finite, there exists $N_0$ such that $H^n(z) \in \bigcup_{B \in S} B$ for all $n \ge N_0$. Because $\bigcup_{B \in S} B$ is closed and $\{H^n(z)\}_{n \ge N_0}$ is dense in $\operatorname{supp}(\mu)$, we have $\operatorname{supp}(\mu) \subseteq \bigcup_{B \in S} B$. Moreover, for any $B_1, B_2 \in S$, there exist $N_0 \le n_1 < n_2 < n_3$ with $H^{n_1}(z) \in B_1$, $H^{n_2}(z) \in B_2$, and $H^{n_3}(z) \in B_1$; every orbit step $H^k(z) \in B^{(k)},\; H^{k+1}(z) \in B^{(k+1)}$ implies $H(B^{(k)}) \cap B^{(k+1)} \neq \emptyset$, producing directed paths $B_1 \leadsto B_2 \leadsto B_1$ in $G_d$. Hence $S$ lies in a single non-trivial SCC of $G_d$. $\square$

By induction on $d = 1, \dots, 10$, pruning all boxes outside non-trivial SCCs at each depth never loses any point of $\operatorname{supp}(\mu)$. At depth $d = 10$, `run.py` certifies that $G_{10}$ has one main SCC $C_{\mathrm{attr}}$ (`14,054` boxes) and that **every** box in all remaining non-trivial SCCs lies strictly inside the rectangle
$$U_- := \left[-\frac{114}{100},\; -\frac{112}{100}\right] \times \left[-\frac{35}{100},\; -\frac{33}{100}\right]$$
around the saddle fixed point $P_-$.

### 4. Exact Cone-Hyperbolicity on $U_-$ (Zero Entropy Outside $C_{\mathrm{attr}}$)
For any two points $z = (x_1, y_1), w = (x_2, y_2) \in U_-$, the exact algebraic identity
$$H(z) - H(w) = M(s)(z - w), \qquad M(s) := \begin{pmatrix} s & 1 \\ 3/10 & 0 \end{pmatrix}, \qquad s := -\frac{7}{5}(x_1 + x_2) \in \left[\frac{784}{250},\; \frac{798}{250}\right]$$
holds. In the exact rational basis $P = \begin{pmatrix} 10 & 1 \\ 1 & -3 \end{pmatrix}$ ($\det P = -31$), $B(s) = P^{-1} M(s) P$ is affine in $s$. Evaluating $B(s)$ at the two endpoints $s_{\min}, s_{\max}$ in exact `fractions.Fraction` arithmetic, `run.py` certifies that for all $s \in [s_{\min}, s_{\max}]$:
$$|B_{00}(s)| - |B_{01}(s)| > 2 \qquad\text{and}\qquad |B_{10}(s)| + |B_{11}(s)| < \frac{1}{2}.$$
If two distinct points $z, w \in U_-$ had full orbits $\{H^n(z)\}_{n\in\mathbb{Z}}, \{H^n(w)\}_{n\in\mathbb{Z}} \subset U_-$, write $(\Delta_u^{(n)}, \Delta_s^{(n)}) = P^{-1}(H^n(z) - H^n(w))$:
- If $|\Delta_u^{(n_0)}| \ge |\Delta_s^{(n_0)}| > 0$ for some $n_0$, induction gives $|\Delta_u^{(n_0+k)}| \ge 2^k |\Delta_u^{(n_0)}| \to \infty$ (contradicting boundedness in $U_-$).
- Otherwise $|\Delta_s^{(n)}| > |\Delta_u^{(n)}|$ for all $n \in \mathbb{Z}$, giving $|\Delta_s^{(n+1)}| < \frac{1}{2}|\Delta_s^{(n)}|$ and hence $|\Delta_s^{(-k)}| > 2^k |\Delta_s^{(0)}| \to \infty$ (contradiction).

Thus $U_-$ contains at most **one** full orbit (namely $\{P_-\}$). Consequently, every ergodic $H$-invariant probability measure supported in any non-attractor SCC is a single point mass $\delta_{P_-}$ with Kolmogorov–Sinai entropy $h_{\delta_{P_-}}(H) = 0$.

### 5. Exact Rational Projective Lyapunov Certificate on $C_{\mathrm{attr}}$
Coarsen $C_{\mathrm{attr}}$ to depth $d_c = 9$ (every box of $C_{\mathrm{attr}}$ lies in one of these closed depth-9 boxes) and partition $\mathbb{RP}^1$ into $N_\theta = 64$ sectors $S_t = \operatorname{cone}(v_t, v_{t+1})$ bounded by exact integer rays $v_k = (p_k, q_k)$ verified strictly counter-clockwise via exact integer cross products.

For each depth-9 box with $x \in [x_0, x_1]$, set $a = -\frac{14}{5} x \in [a_0, a_1]$ so $DH(x, y) = \begin{pmatrix} a & 1 \\ 3/10 & 0 \end{pmatrix}$.
1. **Exact sector image (`exact_sector_image_bins`):** Because each sector $S_t$ lies in $\{v_1 \ge 0\}$ (for $t < N_\theta/2$) or $\{v_1 \le 0\}$ (for $t \ge N_\theta/2$), and $\det DH(a) = -\frac{3}{10} < 0$ reverses orientation while increasing $a$ moves rays strictly clockwise, $DH(a)(S_t)$ is contained in the exact wedge between $\pm DH(a_1) v_{t+1}$ and $\pm DH(a_0) v_t$. All overlapping sectors $S_j$ are found using exact `Fraction` cross products (zero trigonometry).
2. **Exact Rayleigh expansion upper bound (`exact_rayleigh_upper_bound`):** For $M_a := DH(a)^T DH(a) = \begin{pmatrix} a^2 + 9/100 & a \\ a & 1 \end{pmatrix}$, a rational $U = R_{\mathrm{num}}/10^4$ satisfies $\frac{\|DH(a) v\|_2^2}{\|v\|_2^2} \le U$ for all $a \in [a_0, a_1]$ and all $v = \lambda_1 v_t + \lambda_2 v_{t+1}$ ($\lambda_1, \lambda_2 \ge 0$) whenever $Q_a(v) = v^T (U I - M_a) v \ge 0$ at both endpoints $a \in \{a_0, a_1\}$ (by convexity in $a$). Copositivity of this $2 \times 2$ quadratic form on $\lambda_1, \lambda_2 \ge 0$ is verified in exact `Fraction` arithmetic by
   $$c_{11} \ge 0, \qquad c_{22} \ge 0, \qquad \text{and}\quad \big(c_{12} \ge 0 \;\text{ or }\; c_{12}^2 \le c_{11} c_{22}\big).$$
3. **Exact integer multiplicative potential check:** Using an untrusted float64 damped max-plus oracle to propose strictly positive integers $\phi[u] \in [1, 25000]$, `run.py` explicitly verifies `int64` non-overflow (`< 2^62`) and checks in exact integer arithmetic across **every** edge $(u \to v)$ of the projective transition graph that
   $$R_{\mathrm{num}}(u) \cdot \phi[v]^2 \cdot 50^2 \le 10^4 \cdot 99^2 \cdot \phi[u]^2, \qquad \text{i.e.}\qquad \frac{\|DH(z) w\|_2^2}{\|w\|_2^2} \cdot \frac{\phi[v]^2}{\phi[u]^2} \le \left(\frac{99}{50}\right)^2.$$
   Multiplying along any orbit $z_0, z_1, \dots, z_n$ in $C_{\mathrm{attr}}$ with any unit vector $w_0 \in S^1$ telescopes the $\phi$ factors, yielding
   $$\|DH^n(z_0) w_0\|_2 \le \frac{\max \phi}{\min \phi} \left(\frac{99}{50}\right)^n \implies \chi_1(z_0) = \lim_{n\to\infty} \frac{1}{n} \log \|DH^n(z_0)\|_2 \le \log\!\left(\frac{99}{50}\right).$$

### 6. Ruelle's Inequality, Variational Principle & Exact Logarithm Bound
By Ruelle's inequality (D. Ruelle, *Bol. Soc. Bras. Mat.* 9, 1978, 83–87), every ergodic $H$-invariant Borel probability measure $\mu$ supported in $C_{\mathrm{attr}}$ satisfies
$$h_\mu(H) \le \int \max(0, \chi_1(z))\, d\mu(z) \le \log\!\left(\frac{99}{50}\right).$$
By the variational principle and ergodic decomposition (Walters, *An Introduction to Ergodic Theory*, Ch. 8),
$$h_{\mathrm{top}}(H|_K) = \sup_{\mu \text{ ergodic on } K} h_\mu(H) \le \max\!\left(0,\; \log\!\left(\frac{99}{50}\right)\right) = \log\!\left(\frac{99}{50}\right).$$
Finally, `verify_log_upper_bound` certifies in exact `fractions.Fraction` arithmetic (via the positive alternating-free series $\log x = 2 \sum_{k=0}^\infty \frac{1}{2k+1} \left(\frac{x-1}{x+1}\right)^{2k+1}$ with geometric tail bound) that
$$\log\!\left(\frac{99}{50}\right) \le \frac{137}{200} = 0.685 < \log 2.$$
