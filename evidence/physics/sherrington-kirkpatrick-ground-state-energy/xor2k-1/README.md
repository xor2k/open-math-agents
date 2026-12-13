# Rigorous Two-Sided Enclosure of the Sherrington–Kirkpatrick Ground-State Energy $P_*$

## Overview

We establish the certified two-sided rational enclosure
$$P_* \in \left[\frac{381101}{500000},\, \frac{190799}{250000}\right] = [0.762202,\, 0.763196]$$
of exact width $b - a = \frac{497}{500000} = 0.000994 < 10^{-3}$ containing the Sherrington–Kirkpatrick (SK) ground-state energy density (Parisi constant)
$$P_* = \lim_{N \to \infty} \frac{1}{N} \max_{\sigma \in \{-1, 1\}^N} \frac{1}{\sqrt{N}} \sum_{1 \le i < j \le N} g_{ij} \sigma_i \sigma_j,$$
where $(g_{ij})_{1 \le i < j \le N}$ are i.i.d. $\mathcal{N}(0, 1)$.

The proof combines:
1. the finite-temperature Parisi variational formula (Talagrand 2006; Panchenko 2013) at inverse temperature $\beta = 4500$, which sandwiches $P_*$ within $\frac{\ln 2}{\beta} \approx 1.54 \times 10^{-4}$ of $\frac{F(\beta)}{\beta}$;
2. strict convexity and first-order directional derivative of the Parisi functional $\mathcal{P}_\beta(\gamma)$ (Auffinger–Chen 2015), together with a two-constraint dual lower bound on $\int_0^1 g(t)\gamma(t)\,dt$;
3. an exact piecewise-linear Cole–Hopf / Gaussian-integral PDE solver with closed-form `erf` kernels, analytic curvature and third-derivative bounds, a 3-line Pinsker total-variation bound, exact terminal-step resolution near $x = 0$, and direct rigorous estimation of $h'(t) = \mathbb{E}[\Phi_{xx}(t, X_t)^2]$ via the Cole–Hopf covariance identity and Itô convexity in transformed time.

Every numerical approximation error (spatial grid discretization, tail truncation at $|x| = L$, Cole–Hopf total-variation propagation, linear-hat projection error, time quadrature, Taylor-table `erf`/`exp(-z^2)` error, and IEEE-754 floating-point rounding) is bounded analytically and propagated outward in `run.py`.

---

## 1. Finite-Temperature Parisi Sandwich

Let $Z_N(\beta) = \sum_{\sigma \in \{-1, 1\}^N} \exp(\beta H_N(\sigma))$ and $F(\beta) = \lim_{N \to \infty} \frac{1}{N} \mathbb{E} \ln Z_N(\beta)$. Since $1 \le |\{-1, 1\}^N| = 2^N$,
$$\max_\sigma H_N(\sigma) \le \frac{1}{\beta} \ln Z_N(\beta) \le \max_\sigma H_N(\sigma) + \frac{N \ln 2}{\beta},$$
and taking $N^{-1}\mathbb{E}[\cdot]$ and $N \to \infty$ gives
$$\frac{F(\beta)}{\beta} - \frac{\ln 2}{\beta} \le P_* \le \frac{F(\beta)}{\beta}.$$

For the SK covariance $\xi(q) = \frac{1}{2}q^2$ ($\xi''(q) = 1$), Talagrand's Parisi formula gives $F(\beta) = \inf_{\alpha} \big(\ln 2 + \Psi_\alpha(0, 0) - \frac{\beta^2}{2}\int_0^1 t\alpha(t)\,dt\big)$ over nondecreasing right-continuous $\alpha : [0, 1] \to [0, 1]$, where $\partial_t \Psi_\alpha + \frac{\beta^2}{2}(\partial_{yy}\Psi_\alpha + \alpha(t)(\partial_y \Psi_\alpha)^2) = 0$ and $\Psi_\alpha(1, y) = \ln\cosh(y)$.

Rescaling $\gamma(t) := \beta \alpha(t) \in [0, \beta]$, $y = \beta x$, and $\Phi_\gamma(t, x) := \frac{1}{\beta}(\Psi_\alpha(t, \beta x) + \ln 2)$, we obtain the equivalent formulation
$$\frac{F(\beta)}{\beta} = \inf_{\gamma \in \mathcal{M}_\beta} \mathcal{P}_\beta(\gamma), \qquad \mathcal{P}_\beta(\gamma) := \Phi_\gamma(0, 0) - \frac{1}{2}\int_0^1 t \gamma(t)\,dt,$$
where $\mathcal{M}_\beta$ is the set of nondecreasing right-continuous functions $\gamma : [0, 1] \to [0, \beta]$, and $\Phi_\gamma : [0, 1] \times \mathbb{R} \to \mathbb{R}$ solves the backward Parisi PDE
$$\partial_t \Phi_\gamma + \frac{1}{2}\Big(\partial_{xx}\Phi_\gamma + \gamma(t) (\partial_x \Phi_\gamma)^2\Big) = 0, \qquad \Phi_\gamma(1, x) = \frac{1}{\beta}\ln\big(2\cosh(\beta x)\big) = |x| + \frac{1}{\beta}\ln\big(1 + e^{-2\beta|x|}\big).$$

On any interval $[q_j, q_{j+1}]$ where $\gamma(t) \equiv \gamma_j > 0$ is constant ($\Delta_j = q_{j+1} - q_j$), the Cole–Hopf transformation yields the exact explicit representation
$$\Phi_\gamma(t, x) = \frac{1}{\gamma_j} \ln \mathbb{E}\!\left[\exp\!\Big(\gamma_j \Phi_\gamma(q_{j+1}, x + \sqrt{q_{j+1} - t}\,Z)\Big)\right], \qquad Z \sim \mathcal{N}(0, 1).$$

In particular, for any fixed step function $\gamma_0 \in \mathcal{M}_\beta$:
$$P_* \le \frac{F(\beta)}{\beta} \le \mathcal{P}_\beta(\gamma_0).$$

---

## 2. Convex Duality and Two-Constraint Lower Bound

By Auffinger–Chen (*Ann. Probab.* 2015), $\mathcal{P}_\beta$ is convex on $\mathcal{M}_\beta$, and its directional derivative at $\gamma_0$ in any direction $\gamma - \gamma_0$ satisfies
$$\mathcal{P}_\beta(\gamma) \ge \mathcal{P}_\beta(\gamma_0) + \frac{1}{2} \int_0^1 g(t)\big(\gamma(t) - \gamma_0(t)\big)\,dt,$$
where $g(t) := h(t) - t$, $h(t) := \mathbb{E}\big[(\partial_x \Phi_{\gamma_0}(t, X_t))^2\big]$, and $(X_t)_{t \in [0, 1]}$ is the Auffinger–Chen diffusion
$$dX_t = \gamma_0(t)\,\partial_x \Phi_{\gamma_0}(t, X_t)\,dt + dB_t, \qquad X_0 = 0.$$
On any constant-$\gamma_j$ step $[t_1, t_2] \subseteq [q_j, q_{j+1}]$, the exact transition kernel of $X_{t_2} \mid X_{t_1} = x$ is the exponentially tilted Gaussian law
$$\tilde{P}_{t_1 \to t_2}(dy \mid x) \propto \exp\!\big(\gamma_j \Phi_{\gamma_0}(t_2, y)\big)\,\mathcal{N}(x, t_2 - t_1)(dy).$$

### Lemma 1 (Elementary Lower Bound on $\Phi_\gamma$)
For every $\gamma \in \mathcal{M}_\beta$ and every $(t, x) \in [0, 1] \times \mathbb{R}$,
$$\Phi_\gamma(t, x) \ge |x| + \frac{1}{2}\int_t^1 \gamma(s)\,ds.$$

*Proof.* At $t = 1$, $\Phi_\gamma(1, x) = |x| + \frac{1}{\beta}\ln(1 + e^{-2\beta|x|}) \ge |x|$. By backward induction over step functions (and continuity in $L^1$), if $\Phi_\gamma(q_{j+1}, y) \ge |y| + c$, then by monotonicity of Cole–Hopf and $|y| \ge \pm y$,
$$\Phi_\gamma(t, x) \ge \frac{1}{\gamma_j} \ln \mathbb{E}\!\left[e^{\gamma_j(\pm(x + \sqrt{\Delta} Z) + c)}\right] = \pm x + c + \frac{1}{2}\gamma_j \Delta.$$
Taking the maximum over both signs yields $\Phi_\gamma(t, x) \ge |x| + c + \frac{1}{2}\gamma_j\Delta$. $\square$

### Lemma 2 (Two-Constraint Dual Lower Bound)
Let $G(s) := \int_s^1 g(t)\,dt$. Suppose $\lambda_1, \lambda_2 \ge 0$ satisfy
$$G(s) \ge -\lambda_1 - \lambda_2 \frac{(1 - s)^2}{2} \qquad \forall s \in [0, 1].$$
Then
$$\frac{F(\beta)}{\beta} \ge \mathcal{P}_\beta(\gamma_0) - \frac{1}{2}\int_0^1 g(t)\gamma_0(t)\,dt - \frac{1}{2}\Big(\lambda_1 \beta + 2\lambda_2 \mathcal{P}_\beta(\gamma_0)\Big).$$

*Proof.* Let $\gamma \in \mathcal{M}_\beta$ satisfy $\mathcal{P}_\beta(\gamma) \le \mathcal{P}_\beta(\gamma_0)$, and represent $\gamma(t) = \int_{[0, t]} d\nu(s)$ by a nonnegative Borel measure $\nu$ on $[0, 1]$ (with $\nu(\{0\}) = \gamma(0)$). Then:
1. $\int_{[0, 1]} d\nu(s) = \gamma(1^-) \le \beta$.
2. By Lemma 1 at $(t, x) = (0, 0)$, $\Phi_\gamma(0, 0) \ge \frac{1}{2}\int_0^1 \gamma(t)\,dt$, so
   $$\mathcal{P}_\beta(\gamma) = \Phi_\gamma(0, 0) - \frac{1}{2}\int_0^1 t\gamma(t)\,dt \ge \frac{1}{2}\int_0^1 (1 - t)\gamma(t)\,dt = \frac{1}{2}\int_{[0, 1]} \frac{(1 - s)^2}{2}\,d\nu(s),$$
   hence $\int_{[0, 1]} \frac{(1 - s)^2}{2}\,d\nu(s) \le 2\mathcal{P}_\beta(\gamma) \le 2\mathcal{P}_\beta(\gamma_0)$.

By Fubini's theorem,
$$\int_0^1 g(t)\gamma(t)\,dt = \int_{[0, 1]} G(s)\,d\nu(s) \ge -\lambda_1 \int_{[0, 1]} d\nu(s) - \lambda_2 \int_{[0, 1]} \frac{(1 - s)^2}{2}\,d\nu(s) \ge -\lambda_1 \beta - 2\lambda_2 \mathcal{P}_\beta(\gamma_0).$$
Substituting into Auffinger–Chen's convexity inequality and taking the infimum over $\gamma$ with $\mathcal{P}_\beta(\gamma) \le \mathcal{P}_\beta(\gamma_0)$ yields the claim. $\square$

---

## 3. Exact Analytic Derivative, Curvature, and Total-Variation Bounds

Fix a step function $\gamma_0 \in \mathcal{M}_\beta$ with knots $0 = q_0 < q_1 < \dots < q_K = 1$ and values $\gamma_j$ on $[q_j, q_{j+1})$. For any $t \in [q_j, q_{j+1})$ with $\Delta = q_{j+1} - t$ and tilted law $\tilde{P} = \tilde{P}_{t \to q_{j+1}}(\cdot \mid x)$, standard differentiation under the Cole–Hopf integral gives:
1. **First derivative & mean:**
   $$\Phi_x(t, x) = \mathbb{E}_{\tilde{P}}[\Phi_x(q_{j+1}, Y)] = \frac{\mathbb{E}_{\tilde{P}}[Y] - x}{\gamma_j \Delta}, \qquad 0 \le \Phi_x(t, x) \le 1 \text{ for } x \ge 0.$$
2. **Second derivative (exact covariance & variance identities):**
   $$\Phi_{xx}(t, x) = \frac{1}{\Delta} \operatorname{Cov}_{\tilde{P}}\big(\Phi_x(q_{j+1}, Y), Y\big) = \frac{\mathbb{E}_{\tilde{P}}[|Y|\Phi_x(q_{j+1}, |Y|)] - x\Phi_x(t, x)}{\Delta} - \gamma_j \Phi_x(t, x)^2,$$
   and also $\operatorname{Var}_{\tilde{P}}(Y) = \Delta(1 + \gamma_j \Delta \Phi_{xx}(t, x))$. Since $|\Phi_x| \le 1$, Cauchy–Schwarz gives
   $$0 \le \Phi_{xx}(t, x) \le \frac{\sqrt{\operatorname{Var}_{\tilde{P}}(Y)}}{\Delta} = \sqrt{\frac{1 + \gamma_j \Delta \Phi_{xx}(t, x)}{\Delta}} \implies 0 \le \Phi_{xx}(t, x) \le C(\gamma_j, \Delta) := \frac{\gamma_j + \sqrt{\gamma_j^2 + 4/\Delta}}{2}.$$
3. **Third derivative (exact 3-line bound):** Differentiating $\operatorname{Cov}_{\tilde{P}}(\Phi_x(q_{j+1}, Y), Y)$ once more in $x$ gives
   $$\Phi_{xxx}(t, x) = \frac{1}{\Delta^2} \mathbb{E}_{\tilde{P}}\!\Big[\big(\Phi_x(q_{j+1}, Y) - \Phi_x(t, x)\big)\big(Y - \mathbb{E}_{\tilde{P}}[Y]\big)^2\Big].$$
   Since $|\Phi_x(q_{j+1}, Y) - \Phi_x(t, x)| \le 2$,
   $$|\Phi_{xxx}(t, x)| \le \frac{2}{\Delta^2}\operatorname{Var}_{\tilde{P}}(Y) = \frac{2\big(1 + \gamma_j \Delta \Phi_{xx}(t, x)\big)}{\Delta} \le 2\Psi(t), \qquad \Psi(t) := \frac{1 + \gamma_j \Delta M_2(t)}{\Delta},$$
   where $M_2(t) \ge \sup_x \Phi_{xx}(t, x)$ (initialized by $C(\gamma_j, \Delta)$ and tightened on $[0, L]$ via $\max_k \Phi_{xx,\mathrm{hi}}(t, x_k) + \Psi h$).
4. **Pinsker Total-Variation Bound:** If two log-densities differ by $u(y) \in [0, \gamma \eta]$, centering $v = u - \frac{1}{2}\gamma\eta$ leaves the tilted law $\tilde{P}$ unchanged and gives $\frac{d}{d\theta} D_{\mathrm{KL}}(\tilde{P}_\theta \| P) = \theta\operatorname{Var}_{\tilde{P}_\theta}(v) \le \theta (\frac{1}{2}\gamma\eta)^2$. Integrating $\theta \in [0, 1]$ yields $D_{\mathrm{KL}}(\tilde{P} \| P) \le \frac{1}{8}(\gamma\eta)^2$, and Pinsker's inequality gives
   $$\operatorname{TV}(\tilde{P}, P) \le \sqrt{\frac{1}{2} D_{\mathrm{KL}}(\tilde{P} \| P)} \le \frac{1}{4}\gamma\eta.$$
   Consequently, $|\mathbb{E}_{\tilde{P}}[f] - \mathbb{E}_P[f]| \le \frac{1}{2}\gamma\eta$ for $f = \Phi_x \in [-1, 1]$ and $\le \frac{1}{4}\gamma\eta$ for $f = \Phi_x^2 \in [0, 1]$.

---

## 4. Rigorous Discretization, Forward Propagation, and Time Quadrature

1. **Exact Closed-Form Piecewise-Linear Cole–Hopf Kernel:** On a uniform grid $0 = x_0 < x_1 < \dots < x_M = L$ ($h = L/M$), replacing a convex function $\Phi(q_{j+1}, \cdot)$ by its piecewise-linear upper chord $L_+$ (with exact tail slope $1$ for $|y| > L$, since $0 \le \Phi_x \le 1$) gives an exact closed-form Gaussian integral over each cell $[a_k, b_k]$ in terms of $\operatorname{erf}$, yielding a rigorous pointwise upper bound $\Phi_{\mathrm{hi}}(t, x)$. Subtracting the exact convexity chord gap $\frac{1}{8} C_{j+1} h^2$ on $[0, L]$ and using Lemma 1's exact tail lower bound $|y| + \frac{1}{2}\int_{q_{j+1}}^1 \gamma_0(s)\,ds$ for $|y| > L$ yields a rigorous lower bound $\Phi_{\mathrm{lo}}(t, x)$ at every knot $q_j$. For intermediate sub-points $t \in (q_j, q_{j+1})$, since $\Phi_{\mathrm{true}}(q_{j+1}, y) \ge \Phi_{\mathrm{hi}}^{\mathrm{pwl}}(q_{j+1}, y) - \max(\eta_{j+1} + \frac{1}{8}C_{j+1}h^2,\, (\Phi_{\mathrm{hi}}(q_{j+1}, L) - L) - \frac{1}{2}\int_{q_{j+1}}^1 \gamma_0(s)\,ds)$ globally on $\mathbb{R}$, monotonicity and shift-equivariance of the Cole–Hopf operator immediately bound $0 \le \Phi_{\mathrm{hi}}(t, x) - \Phi_{\mathrm{true}}(t, x) \le \eta_t^{\mathrm{bd}}$ without a redundant lower pass.
2. **Exact Terminal Step ($t \in [q_{K-1}, 1)$):** Near $x = 0$, $\Phi(1, x) = |x| + \frac{1}{\beta}\ln(1 + e^{-2\beta|x|})$ has curvature $\beta\operatorname{sech}^2(\beta x)$ localized to $|x| \le \delta = 10/\beta$. We discretize $[0, \delta]$ into $40$ subintervals of width $h_t = \delta/40$ (chord gap $\frac{1}{8}\beta h_t^2 \approx 1.6 \times 10^{-6}$) and integrate the tail $|y| > \delta$ analytically (tail error $e^{-20}/\beta < 10^{-12}$).
3. **Rigorous Forward Law & $h(t)$ Bounds:** On $[0, q_{K-1}]$, we propagate the law of $|X_t|$ via exact closed-form first-moment linear-hat projection onto the grid, accumulating Pinsker TV error $\frac{1}{4}\gamma\eta$ plus linear-hat projection error $\frac{1}{8}\Psi h^2$. On the terminal segment $[q_{K-1}, 1]$, since $\Phi_x(t, |y|)^2$ is nondecreasing in $|y|$, we use monotone cell-endpoint projection (`mlrp_mode`), which eliminates all spatial curvature error as $t \to 1$.
4. **Martingale Monotonicity and Itô $h(\tau)$-Convexity:** Under the Auffinger–Chen SDE, $M_t = \Phi_x(t, X_t)$ is a martingale with $dM_t = \Phi_{xx}(t, X_t)\,dB_t$, so $h(t) = \mathbb{E}[M_t^2]$ is nondecreasing with $h'(t) = \mathbb{E}[\Phi_{xx}(t, X_t)^2] \ge 0$. Differentiating the Parisi PDE twice gives $d(\Phi_{xx}(t, X_t)) = -\gamma_0(t)\Phi_{xx}^2\,dt + \Phi_{xxx}\,dB_t$, so Itô's formula yields
   $$h''(t) = \mathbb{E}[\Phi_{xxx}^2] - 2\gamma_0(t)\mathbb{E}[\Phi_{xx}^3] \ge -2\gamma_0(t) M_2(t)\,h'(t) = -A\,h'(t).$$
   Furthermore, at any spatial maximum of $u = \Phi_{xx}$, $u_x = 0$ and $u_{xx} \le 0$ give $\frac{d}{dt} M_2(t) \ge -\gamma_0(t) M_2(t)^2$, hence $M_2(t) \le \frac{M_2(t_b)}{1 - \gamma_j (t_b - t_a) M_2(t_b)}$ for all $t \in [t_a, t_b] \subseteq [q_j, q_{j+1}]$. Setting $A = 2\gamma_j M_{2,\max}$, $e^{At} h'(t)$ is nondecreasing on $[t_a, t_b]$, which implies both:
   - **Two-sided V-envelope lower bound:** Since $e^{At}h'(t)$ is nondecreasing on $[t_a, t_b]$, both the left tangent $L(t) := h_{\mathrm{lo}}(t_a) + h'_{\mathrm{lo}}(t_a)\frac{1 - e^{-A(t - t_a)}}{A}$ and the right tangent $R(t) := h_{\mathrm{lo}}(t_b) - h'_{\mathrm{hi}}(t_b)\frac{e^{A(t_b - t)} - 1}{A}$ lie pointwise below $h(t)$ on $[t_a, t_b]$, where $[h'_{\mathrm{lo}}, h'_{\mathrm{hi}}]$ is computed directly from our covariance enclosure of $\Phi_{xx}$ with pointwise Lipschitz cell error $2\Psi h\,\mathbb{E}[\tilde{m}_k]$. Integrating $L$ on $[t_a, t_m]$ and $R$ on $[t_m, t_b]$ in closed form (for an optimized split $t_m \in [t_a, t_b]$) yields a tight rigorous lower bound on $\int_{t_a}^{t_b} g(t)\,dt$ and $\min_{s \in [t_a, t_b]} \int_s^{t_b} g(t)\,dt$;
   - **Upper bound:** $h(t)$ is convex in $\tau(t) = \frac{1 - e^{-A(t - t_a)}}{A}$, so $h(t) \le h_{\mathrm{hi}}(t_a) + (h_{\mathrm{hi}}(t_b) - h_{\mathrm{hi}}(t_a))\frac{\tau(t)}{\tau(t_b)}$.
   Integrating analytically over each subinterval $[t_a, t_b]$ gives rigorous enclosures of $\int_{t_a}^{t_b} g(t)\,dt$ and $\min_{s \in [t_a, t_b]} \int_s^{t_b} g(t)\,dt$, and hence a rigorous lower bound $G_{\mathrm{lo}}(s)$ for all $s \in [0, 1]$.
5. **Piecewise Taylor `erf` / `exp(-z^2)` Table and Floating-Point Rounding:** `run.py` constructs a degree-3 piecewise Taylor lookup table on $[0, 6]$ ($8192$ uniform bins), verifies at runtime that $\max_{z \in [0, 7]} |\operatorname{erf}_{\mathrm{tab}}(z) - \operatorname{erf}(z)| < 10^{-13}$ (actual $\approx 3.3 \times 10^{-15}$) and $\max_{z \in [0, 7]} |\exp_{\mathrm{tab}}(-z^2) - e^{-z^2}| < 10^{-10}$ (actual $\approx 3.2 \times 10^{-11}$) against `math.erf` and `np.exp`, and adds an explicit outward safety margin `FP_PAD = 1e-10` on every step (plus `1e-7` on final endpoints) before rounding outward to exact rationals `[a, b]`.

---

## 5. Reproducibility

Running `python3 run.py` (with `numpy` only, single-threaded, `< 100 MB` peak RSS, `L = 5.0, M = 7900`, `~3.1 min` on ARM64 / `~4.5 min` in GitHub Actions Docker) computes the entire enclosure from scratch with zero embedded data, asserts `b - a < Fraction(1, 1000)`, and prints `{"interval": [a, b]}` to stdout.
