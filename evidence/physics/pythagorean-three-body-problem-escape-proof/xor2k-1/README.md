# Burrau's Pythagorean Three-Body Problem: Rigorous Proof of Permanent Collision-Free Escape ($\chi = 1$)

## Claim

$$\chi \in [1, 1], \qquad \text{i.e. } \chi = 1.$$

Starting from Burrau's (1913) initial conditions — masses $m_1 = 3$, $m_2 = 4$, $m_3 = 5$ at rest at $q_1(0) = (1, 3)$, $q_2(0) = (-2, -1)$, $q_3(0) = (1, -1)$ with $G = 1$ — the unique classical solution of the planar Newtonian three-body problem satisfies:

1. **Global collision-freedom:** $q_i(t) \ne q_j(t)$ for all $i \ne j$ and all $t \ge 0$ (maximal interval of existence $[0, +\infty)$).
2. **Permanent escape of the lightest body:** $|q_1(t) - \frac{4 q_2(t) + 5 q_3(t)}{9}| \to +\infty$ linearly as $t \to +\infty$.
3. **Permanent bounded binary:** $|q_2(t) - q_3(t)| \le a = 1.65$ (in fact strictly bounded above and away from zero) for all $t \ge T$.

---

## Proof Overview

The proof consists of two self-contained parts, both verified end-to-end by `run.py` using only Python stdlib + `numpy`:

1. **Part I (Validated Integration on $[0, T]$, $T \approx 64$):** A hybrid 128-bit outward-rounded arbitrary-precision fixed-point center integrator coupled with an IEEE-754 outward-rounded float64 interval Lohner–QR variational enclosure integrates the exact initial data through all close approaches and pair switches in piecewise Levi-Civita regularized coordinates, proving both:
   - strict collision-freedom ($|q_i(t) - q_j(t)| > 0$ for all $i \ne j$) on the entire interval $[0, T]$, and
   - a tight validated enclosure of the full phase-space state $(q(T), \dot q(T))$ at an escape time $T \approx 64$.
2. **Part II (Analytic Escape, Boundedness, and Global No-Collision Theorem for $t \ge T$):** An elementary 4-step theorem (radial acceleration inequality, energy conservation, bootstrap on $|r(t)| < a$, and a direct tidal-torque integral bound on the binary angular momentum $L_{\text{bin}}$) proves that any trajectory inside the certified enclosure at time $T$ escapes linearly to infinity while keeping the $(m_2, m_3)$ binary permanently bounded and strictly collision-free for all $t \ge T$.

---

## Part I: Regularized Equations and Validated Integration

### 1. Jacobi and Piecewise Levi-Civita Coordinates

At any stage we select a close binary pair $(a, b) \subset \{1, 2, 3\}$ and third body $c$, with $m_{ab} = m_a + m_b$ and total mass $M = m_1 + m_2 + m_3 = 12$. Because the centre of mass is fixed at the origin ($\sum_i m_i q_i = 0$, $\sum_i m_i \dot q_i = 0$), the planar configuration is parameterized without loss of generality by Jacobi coordinates

$$r = q_b - q_a, \qquad R = q_c - \frac{m_a q_a + m_b q_b}{m_{ab}},$$

from which $q_c = \frac{m_{ab}}{12} R$, $q_{\text{cm},ab} = -\frac{m_c}{12} R$, $q_a = q_{\text{cm},ab} - \frac{m_b}{m_{ab}} r$, $q_b = q_{\text{cm},ab} + \frac{m_a}{m_{ab}} r$. Setting

$$d_a = q_c - q_a = R + \frac{m_b}{m_{ab}} r, \qquad d_b = q_c - q_b = R - \frac{m_a}{m_{ab}} r, \qquad g_\alpha = \frac{d_\alpha}{|d_\alpha|^3},$$

the exact Newtonian equations of motion are

$$\ddot r = -m_{ab}\frac{r}{|r|^3} + F_p, \qquad F_p = m_c(g_b - g_a), \qquad \ddot R = a_R := -\frac{12 m_a}{m_{ab}} g_a - \frac{12 m_b}{m_{ab}} g_b.$$

Applying the Levi-Civita transformation $r = L(u)u = (u_1^2 - u_2^2,\; 2 u_1 u_2)$, $|r| = |u|^2 = u_1^2 + u_2^2$, with fictitious time $dt = |u|^2\,ds$ and $w = u' = du/ds$ (so $\dot r = \frac{2 L(u) w}{|u|^2}$), and introducing the binary Kepler energy $h_{\text{bin}} = \frac{1}{2}|\dot r|^2 - \frac{m_{ab}}{|r|} = \frac{2|w|^2 - m_{ab}}{|u|^2}$, yields the polynomial-denominator-free 9-dimensional autonomous ODE for $Y = (u_1, u_2, w_1, w_2, R_x, R_y, V_x, V_y, h_{\text{bin}})$:

$$\begin{aligned}
u' &= w, \\
w' &= \tfrac{1}{2} h_{\text{bin}}\, u + \tfrac{1}{2} |u|^2 L(u)^T F_p, \\
R' &= |u|^2 V, \\
V' &= |u|^2 a_R, \\
h_{\text{bin}}' &= 2 (L(u) w) \cdot F_p,
\end{aligned}$$

together with $t' = |u|^2$. Along any solution with initial data satisfying $2|w(0)|^2 - h_{\text{bin}}(0)|u(0)|^2 = m_{ab}$, this invariant is preserved identically ($\frac{d}{ds}(2|w|^2 - h_{\text{bin}}|u|^2 - m_{ab}) \equiv 0$).

### 2. Exact Initial Data ($t = 0$)

For pair $(a, b) = (2, 3)$ ($m_a = 4$, $m_b = 5$, $m_c = 3$, $m_{ab} = 9$):

$$r(0) = (3, 0), \qquad R(0) = \left(\tfrac{4}{3}, 4\right), \qquad \dot r(0) = \dot R(0) = (0, 0),$$

so $u(0) = (\sqrt{3}, 0)$, $w(0) = (0, 0)$, $h_{\text{bin}}(0) = -3$, and the conserved total energy is exact:

$$E = -\frac{3 \cdot 4}{5} - \frac{3 \cdot 5}{4} - \frac{4 \cdot 5}{3} = -\frac{769}{60}.$$

### 3. Validated Hybrid Integrator (Zero `libm` Transcendental Dependence)

Every arithmetic operation in `run.py` is rigorously outward-rounded using only $+, -, \times, /, \sqrt{\cdot}$:

- **128-bit Fixed-Point Bigint Intervals (scale $2^{128}$):** Used for the center trajectory $\hat Y$ (`lc_taylor_center_bigint`, order $p = 18$) and center pair-switches (`switch_center_bigint`), with exact Python integer bit-shifts `lo >> 128`, `-((-hi) >> 128)`, `divmod`, and `math.isqrt`.
- **IEEE-754 Float64 Intervals:** Directed outward rounding via `math.nextafter` / `np.nextafter` (1 full ULP outward on every floating-point result). Matrix multiplication `iv_matmul` uses exact midpoint-radius enclosure $A_r = \max(\operatorname{up}(A_h - A_m), \operatorname{up}(A_m - A_l))$ with Higham's inner-product rounding bound ($16 \cdot 2^{-52} |A_m||B_m|$ plus subnormal floor $10^{-305}$). Near-orthogonal matrix inversion `iv_inv_near_orth` bounds $Q^{-1} = (I + E + E^2 + \dots) Q^T$ via rigorous Neumann series on $E = I - Q^T Q$.
- **Lohner–QR Step Enclosure:** At step $k$, the true state lies in $Y \in \hat Y + Q e$, with box hull $Y_{\text{hull}} = \operatorname{hull}(\hat Y + Q e,\; \hat Y)$ guaranteeing $[\hat Y, Y] \subseteq Y_{\text{hull}}$ for every Mean Value Theorem application.
  1. **Picard Rough Enclosure:** Find an exact dyadic step $h = m \cdot 2^{-30}$ and box $B$ satisfying $Y_{\text{hull}} + [0, h] f(B) \subseteq B$, with $|d_a(B)|^2 > 0$, $|d_b(B)|^2 > 0$, and $|u(B)|^2 > 0$. By Banach/Schauder fixed point theorem, the unique solution exists on $[0, h]$ and stays inside $B$, certifying strict collision-freedom of all three body pairs throughout $[0, h]$ and $dt = \int_0^h |u(s)|^2 ds > 0$.
  2. **Center + Taylor Remainder:** Evaluate $\sum_{j=0}^{p-1} c_j(\hat Y) h^j$ in 128-bit bigint intervals and add the float64 interval remainder $c_p(B) h^p$ (and similarly $c_p^{(t)}(B) h^p = \frac{1}{p} (|u|^2)_{p-1}(B) h^p$ for physical time $t$).
  3. **Variational Matrix & QR Reparameterization:** Compute $A \supseteq D\Phi_h(Y_{\text{hull}})$ via order-9 forward-mode variational Taylor expansion with Picard Gronwall remainder on $(B, B_V)$, update $Q_{\text{new}}$ by QR of $\operatorname{mid}(AQ)\operatorname{diag}(\operatorname{rad}(e))$, and enclose $e_{\text{new}} \supseteq Q_{\text{new}}^{-1} z + (Q_{\text{new}}^{-1} A Q) e$.
- **Validated Pair Switches:** Whenever a non-regularized pair becomes closer than $0.8 |r|$, we apply the smooth coordinate diffeomorphism $\Psi_{\text{old}\to\text{new}}$ (choosing the Levi-Civita square-root branch strictly away from the branch cut) via 128-bit center evaluation plus exact forward-mode AD interval Jacobian $D\Psi(Y_{\text{hull}})$.

---

## Part II: Analytic Escape, Boundedness, and Global No-Collision Theorem ($t \ge T$)

Let the state at time $T$ be in pair $(2, 3)$, with $r = q_3 - q_2$, $R = q_1 - \frac{4 q_2 + 5 q_3}{9}$, $\rho = |R|$, $d_{12} = q_1 - q_2 = R + \frac{5}{9} r$, $d_{13} = q_1 - q_3 = R - \frac{4}{9} r$, binary angular momentum $L_{\text{bin}} = \frac{20}{9} (r \times \dot r)$, and exact conserved total energy

$$E = \frac{10}{9}|\dot r|^2 + \frac{9}{8}|\dot R|^2 - \frac{20}{|r|} - \frac{12}{|d_{12}|} - \frac{15}{|d_{13}|} = -\frac{769}{60}.$$

**Theorem.** *Fix $a > 0$ and set $c = \frac{5}{9} a$. Suppose at time $T$ the solution satisfies:*
- **(C1)** $\rho(T) > c$ and $\dot\rho(T) > 0$;
- **(C2)** $v_\infty^2 := \dot\rho(T)^2 - \dfrac{24}{\rho(T) - c} > 0$;
- **(C3)** $|r(T)| < a$ and $K := -E + \dfrac{9}{8} v_\infty^2 - \dfrac{27}{\rho(T) - c} > 0$ with $\dfrac{20}{K} < a$;
- **(C4)** $|L_{\text{bin}}(T)| > \Delta L_{\max} := \dfrac{20 a^2}{v_\infty}\left(\dfrac{1}{2(\rho(T)-c)^2} + \dfrac{c}{3(\rho(T)-c)^3}\right)$.

*Then the solution extends collision-free to all $t \in [T, +\infty)$, with $\rho(t) \ge \rho(T) + v_\infty(t - T) \to +\infty$ and $\dfrac{9 L_{\min}^2}{800} \le |r(t)| \le \dfrac{20}{K} < a$ for all $t \ge T$, where $L_{\min} := |L_{\text{bin}}(T)| - \Delta L_{\max} > 0$.*

### Proof

Let $[T, T_{\max})$ be the maximal forward interval of existence of the collision-free solution starting at $T$, and define $T_1 = \sup\{t \in [T, T_{\max}) : |r(s)| < a \text{ for all } s \in [T, t]\}$. By (C3) and continuity, $T_1 > T$.

1. **Distance lower bounds on $[T, T_1)$:** Since $|r| < a$ and $\frac{4}{9} < \frac{5}{9}$, the triangle inequality gives
   $$|d_{12}| = \left|R + \tfrac{5}{9} r\right| \ge \rho - c, \qquad |d_{13}| = \left|R - \tfrac{4}{9} r\right| \ge \rho - \tfrac{4}{9}a \ge \rho - c.$$

2. **Monotonic linear escape on $[T, T_1)$:** Since $\ddot R = -\frac{16}{3}\frac{d_{12}}{|d_{12}|^3} - \frac{20}{3}\frac{d_{13}}{|d_{13}|^3}$ and $\frac{16}{3} + \frac{20}{3} = 12$,
   $$\ddot\rho = \frac{R \cdot \ddot R}{\rho} + \frac{|\dot R|^2 - \dot\rho^2}{\rho} \ge -|\ddot R| \ge -\frac{16/3}{|d_{12}|^2} - \frac{20/3}{|d_{13}|^2} \ge -\frac{12}{(\rho - c)^2}.$$
   While $\dot\rho > 0$, multiplying by $2\dot\rho$ gives $\frac{d}{dt}\!\left(\dot\rho^2 - \frac{24}{\rho - c}\right) = 2\dot\rho\!\left(\ddot\rho + \frac{12}{(\rho - c)^2}\right) \ge 0$. By (C1)–(C2), $\dot\rho(t)^2 \ge v_\infty^2 + \frac{24}{\rho(t)-c} > v_\infty^2$, so $\dot\rho(t) \ge v_\infty > 0$ and $\rho(t) \ge \rho(T) + v_\infty(t - T) \ge \rho(T)$ for all $t \in [T, T_1)$.

3. **Strict binary trapping ($T_1 = T_{\max}$):** On $[T, T_1)$, using $|\dot R|^2 \ge \dot\rho^2 \ge v_\infty^2$ and $\frac{12}{|d_{12}|} + \frac{15}{|d_{13}|} \le \frac{27}{\rho(T) - c}$, the binary energy satisfies
   $$E_{\text{bin}}(t) := \frac{10}{9}|\dot r|^2 - \frac{20}{|r|} = E - \frac{9}{8}|\dot R|^2 + \frac{12}{|d_{12}|} + \frac{15}{|d_{13}|} \le E - \frac{9}{8} v_\infty^2 + \frac{27}{\rho(T) - c} = -K < 0.$$
   Hence $\frac{20}{|r(t)|} \ge -E_{\text{bin}}(t) \ge K$, giving $|r(t)| \le \frac{20}{K} < a$ strictly throughout $[T, T_1)$. If $T_1 < T_{\max}$, continuity would give $|r(T_1)| \le \frac{20}{K} < a$, contradicting the definition of $T_1$. Thus $T_1 = T_{\max}$.

4. **Tidal-torque angular momentum bound and global existence ($T_{\max} = +\infty$):** Since $\frac{d L_{\text{bin}}}{dt} = \frac{20}{9}(r \times \ddot r) = \frac{20}{9}(r \times F_p)$ with $F_p = 3\!\left(\frac{R - \frac{4}{9} r}{|d_{13}|^3} - \frac{R + \frac{5}{9} r}{|d_{12}|^3}\right)$ and $r \times r = 0$,
   $$\frac{d L_{\text{bin}}}{dt} = \frac{20}{3}(r \times R)\left(\frac{1}{|d_{13}|^3} - \frac{1}{|d_{12}|^3}\right).$$
   Applying the Mean Value Theorem to $g(u) = |R + u r|^{-3}$ on $u \in [-\frac{4}{9}, \frac{5}{9}]$ (an interval of length $1$), where $|g'(u)| = 3|R+ur|^{-5}|(R+ur)\cdot r| \le \frac{3|r|}{|R+ur|^4} \le \frac{3 a}{(\rho - c)^4}$, yields
   $$\left|\frac{d L_{\text{bin}}}{dt}\right| \le \frac{20}{3}(a\rho)\cdot\frac{3 a}{(\rho - c)^4} = \frac{20 a^2 \rho}{(\rho - c)^4}.$$
   Changing variable to $\rho$ via $dt = d\rho/\dot\rho \le d\rho/v_\infty$ and writing $\rho = (\rho - c) + c$, for every $t \in [T, T_{\max})$:
   $$\int_T^t \left|\frac{d L_{\text{bin}}}{ds}\right| ds \le \frac{20 a^2}{v_\infty}\int_{\rho(T)}^\infty \frac{(\rho - c) + c}{(\rho - c)^4}\,d\rho = \frac{20 a^2}{v_\infty}\left(\frac{1}{2(\rho(T)-c)^2} + \frac{c}{3(\rho(T)-c)^3}\right) = \Delta L_{\max}.$$
   By (C4), $|L_{\text{bin}}(t)| \ge |L_{\text{bin}}(T)| - \Delta L_{\max} = L_{\min} > 0$ on $[T, T_{\max})$. Since $E_{\text{bin}}(t) < 0$, we have $\frac{10}{9}|\dot r|^2 < \frac{20}{|r|}$, i.e. $|\dot r| < \sqrt{18/|r|}$, and hence
   $$L_{\min} \le |L_{\text{bin}}(t)| = \frac{20}{9}|r \times \dot r| \le \frac{20}{9}|r||\dot r| \le \frac{20}{9}\sqrt{18|r|} \implies |r(t)| \ge \frac{9 L_{\min}^2}{800} > 0.$$
   Thus all three pairwise distances stay uniformly bounded below by positive constants on $[T, T_{\max})$ ($|r| \ge \frac{9 L_{\min}^2}{800} > 0$ and $|d_{12}|, |d_{13}| \ge \rho(T) - c > 0$), so velocities and accelerations stay bounded on every finite time interval. By standard ODE continuation, $T_{\max} = +\infty$, completing the proof that $\chi = 1$. $\square$

---

## Certified Numerical Output

Running `run.py` from scratch (8,357 validated Levi-Civita steps, 26 validated pair switches, `234 s` on 1 CPU) certifies:

| Quantity | Certified Enclosure / Bound | Requirement |
|---|---|---|
| Final time $T$ | $[64.0687909954,\; 64.0687909955]$ | finite $T > 0$ |
| Max state radius at $T$ | $1.773 \times 10^{-7}$ | — |
| Total energy $E$ | $[-12.8207241336,\; -12.8126091853]$ | contains $-769/60 \approx -12.8166666667$ |
| $\rho(T) = |R(T)|$ | $[14.2001632519,\; 14.2001634470]$ | $> c = 5a/9 = 11/12 \approx 0.9167$ |
| $\dot\rho(T)$ | $[2.5268331674,\; 2.5268333588]$ | $> 0$ |
| Asymptotic escape speed $v_\infty$ | $\ge 2.13965713$ | $> 0$ (C2) |
| $|r(T)|$ | $[0.0342770210,\; 0.0342771410]$ | $< a = 1.65$ |
| Permanent upper bound $20/K$ | $\le 1.25514070$ | $< a = 1.65$ (C3) |
| $|L_{\text{bin}}(T)|$ | $\ge 0.74406792$ | $> \Delta L_{\max} \le 0.07542803$ (C4) |
| Permanent $|L_{\text{bin}}(t)|$ ($t \ge T$) | $\ge 0.66863989$ | $> 0 \implies |r(t)| \ge 0.00502964 > 0$ forever |

All hypotheses (C1)–(C4) hold with wide safety margins, certifying $\chi \in [1, 1]$.
