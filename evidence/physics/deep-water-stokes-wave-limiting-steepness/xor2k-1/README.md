# Rigorous Enclosure of the Extreme Deep-Water Stokes Wave Steepness

## Result

We prove that the steepness $s_{\mathrm{ext}} = H / \lambda$ of the unique extreme ($120^\circ$-corner) $2\pi$-periodic irrotational gravity wave on deep water satisfies

$$
s_{\mathrm{ext}} \in \left[\frac{112850787}{800000000},\; \frac{705317421}{5000000000}\right] = [0.14106348375,\; 0.14106348420],
$$

an interval of width $4.5 \times 10^{-10}$ (over $22\times$ tighter than the $10^{-8}$ target).

## Functional Setting and Uniqueness

In Levi-Civita / Nekrasov variables, let $\theta(s)$ denote the free-surface inclination angle as a function of the conformal-disk angle $s \in [0, \pi]$ (crest at $s = 0$, trough at $s = \pi$), extended oddly to $[-\pi, \pi]$. The extreme Stokes wave satisfies the limiting Nekrasov singular integral equation in the Banach space $C([0, \pi])$ equipped with the supremum norm $\|\cdot\|_\infty$:

$$
\theta(s) = T(\theta)(s) := \frac{1}{3\pi} \int_0^\pi K(s, t)\,\frac{\sin\theta(t)}{I(\theta)(t)}\,dt,
\qquad
K(s, t) := \ln\left|\frac{\sin\frac{s+t}{2}}{\sin\frac{s-t}{2}}\right|,
\qquad
I(\theta)(t) := \int_0^t \sin\theta(u)\,du.
$$

Global uniqueness of the odd positive solution $\theta \in C((0, \pi))$ of Nekrasov's limiting integral equation with $\theta(s) > 0$ on $(0, \pi)$, $\theta(0^+) = \pi/6$, and $\theta(\pi) = 0$ is established by **K. Kobayashi, *On the global uniqueness of Stokes' wave of extreme form*, IMA J. Appl. Math. 75(5) (2010), 647–660**. Hence any fixed point $\theta^* = T(\theta^*) \in C([0, \pi])$ with $\theta^*(s) > 0$ on $(0, \pi)$ is the unique extreme Stokes wave.

From $\frac{dx + i\,dy}{ds} = \frac{c\,e^{i\theta(s)}}{(3gc\,I(\theta)(s))^{1/3}}$, the height integrates in closed form to $H = \frac{3}{2} c (3gc)^{-1/3} I(\theta)(\pi)^{2/3}$ while the wavelength is $\lambda = 2 c (3gc)^{-1/3} \int_0^\pi \frac{\cos\theta(s)}{I(\theta)(s)^{1/3}}\,ds$, giving

$$
s_{\mathrm{ext}} = \frac{H}{\lambda} = \frac{3\big(I(\theta^*)(\pi)\big)^{2/3}}{4 \int_0^\pi \frac{\cos\theta^*(s)}{\big(I(\theta^*)(s)\big)^{1/3}}\,ds}.
$$

## Proof Structure (Verified by `run.py`)

All floating-point calculations in `run.py` are executed in self-contained outward-rounded IEEE-754 interval arithmetic (`nextafter` outward rounding for $+, -, \times, /, \sqrt{\cdot}$; range-reduced Taylor series with explicit Lagrange remainder bounds for $\sin, \cos, \ln, \exp, x^\alpha$; and Machin/$\operatorname{atanh}$ exact `Fraction` bounds for $\pi$ and $\ln 2$, with no reliance on `libm` ULP bounds).

1. **Exact Conjugate-Operator Formulation & Analytic Corner Basis:**
   Since $\frac{1}{\pi}\int_0^\pi K(s, t) f'(t)\,dt = -\mathcal{C}[f](s)$ for even $2\pi$-periodic $f$ (where $\mathcal{C}$ is the periodic Hilbert transform mapping $\cos(nt) \mapsto \sin(nt)$ and $1 \mapsto 0$) and $\frac{1}{3\pi}\int_0^\pi K(s, t)\frac{1}{2}\cot\frac{t}{2}\,dt = \frac{\pi - s}{6}$, Nekrasov's operator takes the exact form
   $$
   T(\theta)(s) = \frac{\pi - s}{6} - \frac{1}{3}\mathcal{C}\!\left[\ln\frac{I(\theta)(t)}{\sin(t/2)}\right]\!(s).
   $$
   Because $(1 - \zeta)^\alpha$ is holomorphic on $|\zeta| < 1$ and continuous on $|\zeta| \le 1$ for every $\alpha > 0$, we have the exact identity $\mathcal{C}\!\left[(2\sin\frac{t}{2})^\alpha \cos(\frac{\alpha(\pi-t)}{2})\right](s) = -(2\sin\frac{s}{2})^\alpha \sin(\frac{\alpha(\pi-s)}{2})$. Defining
   $$
   G(t) := \sum_{k=1}^{12} \gamma_k \left(2\sin\frac{t}{2}\right)^{\alpha_k}\cos\frac{\alpha_k(\pi - t)}{2} + \sum_{n=1}^{50} b_n \cos(nt),
   \qquad
   \bar\theta(s) := \frac{\pi - s}{6} - \frac{1}{3}\mathcal{C}[G](s),
   $$
   with explicit Grant/Stokes corner exponents $\alpha_1 \approx \mu_1 = 0.8026790737666899$ (root of $\tan(\frac{\pi\mu}{2}) = \sqrt{3}(\mu+1)$) and higher combinations, the residual is $T(\bar\theta) - \bar\theta = -\frac{1}{3}\mathcal{C}[r]$ with $r(t) := \ln\frac{\bar I(t)}{\sin(t/2)} - G(t) \in H^1(-\pi, \pi)$. By Parseval and Cauchy–Schwarz,
   $$
   \|T(\bar\theta) - \bar\theta\|_\infty \le \frac{1}{3}\sqrt{\frac{\pi}{3}}\,\|r'\|_{L^2(0, \pi)}.
   $$

2. **Rigorous Residual Bound (`Step 2`):**
   Using an explicit analytical bound on $[0, 10^{-10}]$ and degree-4 Taylor-jet interval arithmetic with rigorous Simpson integration on $7{,}100$ graded panels covering $[10^{-10}, \pi]$, `run.py` certifies $\|r'\|_{L^2(0, \pi)} \le 5.70 \times 10^{-11}$, yielding
   $$
   \|T(\bar\theta) - \bar\theta\|_\infty \le 1.944 \times 10^{-11}.
   $$

3. **Direct Contraction Bound in $C([0, \pi])$ (`Step 3`):**
   By Fubini's theorem and integration by parts, $DT(\bar\theta)[v](s) = \frac{1}{3\pi}\int_0^\pi \mathcal{K}_{\bar\theta}(s, u)\cos\bar\theta(u) v(u)\,du$, where writing $\bar J(t) := \bar I(t)/\sin(t/2)$,
   $$
   \mathcal{K}_{\bar\theta}(s, u) = \frac{1}{\bar I(s)}\left[\ln\left|\frac{a+b}{a-b}\right| - a\ln\frac{1+b}{1-b}\right] - \int_u^\pi \frac{\sin s}{\cos t - \cos s}\frac{\bar J(s) - \bar J(t)}{\bar J(s)\bar I(t)}\,dt
   \qquad (a = \cos\tfrac{s}{2},\; b = \cos\tfrac{u}{2}).
   $$
   Applying the triangle inequality and Fubini reduces $\|DT(\bar\theta)\|_\infty$ to two 1D integrals, rigorously bounded on $(0, 0.03]$ (analytically via $\sin(u/2) = x\sin(s/2)$ and $\int_0^\infty |\ln|\frac{x^2}{1-x^2}||\,dx = 4\ln(\sqrt{2}+1)$) and on $[0.03, \pi]$ (via $290 \times 466$ interval panels with exact logarithmic singularity integration), certifying
   $$
   \|DT(\bar\theta)\|_{L^\infty \to L^\infty} \le 0.93827 < 1.
   $$

4. **Lipschitz Bound, Banach Contraction, and Positivity (`Step 4`):**
   Using the elementary identity $\frac{1}{3\pi}\int_0^\pi K(s, t)\frac{dt}{t} \le \frac{2}{3} + \frac{1}{3} = 1$ (splitting at $t = \pi/2$), any $\theta$ in $\mathcal{B}_\rho(\bar\theta) := \{\theta \in C([0, \pi]) : \|\theta - \bar\theta\|_\infty \le \rho\}$ satisfies $\|DT(\theta) - DT(\bar\theta)\|_\infty \le A\rho$ with $A \le 227.75$. For $\rho = 6.315 \times 10^{-10}$, we obtain $q_{\mathrm{ball}} \le 0.938273 < 1$ and a unique fixed point $\theta^* \in \mathcal{B}_\rho(\bar\theta)$ with $\|\theta^* - \bar\theta\|_\infty \le r^* \le 3.149 \times 10^{-10}$. A posteriori positivity $\theta^*(s) > 0$ on $(0, \pi)$ is certified directly from $\bar\theta > 1000 r^*$ on $[0, \pi - 10^{-2}]$, $\bar\theta' \le -0.139$ on $[\pi - 10^{-2}, \pi]$, and the positivity of the kernel $K(s, t)$ near $s = \pi$. By Kobayashi (2010), $\theta^*$ is the unique extreme Stokes wave.

5. **Enclosure of $H / \lambda$ (`Step 5`):**
   Propagating $\|\theta^* - \bar\theta\|_\infty \le r^*$ through the closed-form numerator $3 I^*(\pi)^{2/3}$ and rigorous Simpson integration of the denominator $4\int_0^\pi \cos\theta^*(s) I^*(s)^{-1/3}\,ds$ yields the certified rational enclosure printed on stdout.

## Reproduction

```bash
python3 run.py
```

Runtime is ~22 seconds on a single CPU using only Python stdlib and `numpy`.
