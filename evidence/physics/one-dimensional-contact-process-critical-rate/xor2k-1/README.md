# Certified Lower Bound $\lambda_c \ge 1.569$ for the One-Dimensional Contact Process

## 1. Claim

We certify that the critical infection rate $\lambda_c$ of the basic one-dimensional nearest-neighbour contact process on $\mathbb{Z}$ (recovery rate $1$, infection rate $\lambda$ per infected neighbour) satisfies
$$\lambda_c \in \left[\frac{1569}{1000},\; \frac{1942}{1000}\right] = [1.569,\; 1.942].$$

- **Upper bound ($\lambda_c \le 1.942$):** Established by Liggett (1995).
- **Lower bound ($\lambda_c \ge 1.569$):** Proved below and certified from scratch in `run.py` using an exact, overflow-checked `int64` Dynkin/Poisson supermartingale certificate on the $L = 22$ right-edge truncated Markov chain ($N = 2^{21} = 2{,}097{,}152$ states, zero embedded data, zero floating-point operations in verification). This improves Ziezold–Grillenberg (1988, $1.539$) by $+0.030$ and Sudbury (2001, $1.5517$) by $+0.0173$.

---

## 2. Half-Line Coupling and Reduction to Negative Edge Speed

Construct the basic 1D contact process on a single Harris graphical construction: independent rate-$1$ Poisson recovery marks at every site $x \in \mathbb{Z}$, and independent rate-$\lambda$ Poisson directed infection arrows $x \to x \pm 1$ for every site $x \in \mathbb{Z}$. For any initial set $A \subseteq \mathbb{Z}$, let $\xi_t^A \subseteq \mathbb{Z}$ denote the set of infected sites at time $t \ge 0$ obtained from these graphical paths.

By attractiveness (monotonicity of the Harris graphical construction), $A \subseteq B$ implies $\xi_t^A \subseteq \xi_t^B$ for all $t \ge 0$. In particular, coupling $\xi_t^{\{0\}}$ with the two half-line processes $\xi_t^{(-\infty, 0]}$ and $\xi_t^{[0, \infty)}$ yields
$$\xi_t^{\{0\}} \subseteq \xi_t^{(-\infty, 0]} \cap \xi_t^{[0, \infty)} \subseteq \big[l_t,\; r_t\big] \qquad \forall t \ge 0, \tag{1}$$
where $r_t := \max \xi_t^{(-\infty, 0]}$ is the rightmost infected site of the left half-line process and $l_t := \min \xi_t^{[0, \infty)}$ is the leftmost infected site of the right half-line process.

Fix an integer truncation depth $L \ge 2$ ($L = 22$ in `run.py`), and define the **re-infected half-line process** $(B_t)_{t \ge 0}$ with $B_0 = (-\infty, 0] \cap \mathbb{Z}$ on the same Harris graphical construction by enforcing at every instant that all sites at distance $\ge L$ behind the rightmost particle $R_t := \max B_t$ are permanently infected:
$$B_t \supseteq (-\infty,\; R_t - L] \cap \mathbb{Z} \qquad \forall t \ge 0.$$
Equivalently, $B_t$ evolves via the exact same Poisson recovery marks and infection arrows as $\xi_t^{(-\infty, 0]}$, except that recovery marks at sites $x \le R_t - L$ are suppressed and whenever $R_t$ jumps left, any newly covered site $x \le R_t' - L$ is instantaneously infected. Since we only ever *add* infections relative to $\xi_t^{(-\infty, 0]}$ and the graphical construction is monotone,
$$\xi_t^{(-\infty, 0]} \subseteq B_t \quad\text{and hence}\quad r_t \le R_t \qquad \forall t \ge 0. \tag{2}$$

---

## 3. Finite-State Right-Edge Markov Chain

Viewing $B_t$ relative to its rightmost particle $R_t$, define $\eta_t(k) := \mathbf{1}\{R_t - k \in B_t\}$ for $k \in \mathbb{Z}_{\ge 0}$. By construction, $\eta_t(0) \equiv 1$ and $\eta_t(k) \equiv 1$ for all $k \ge L$, so the relative state is completely encoded by the $(L-1)$-bit string
$$s_t = \big(\eta_t(1), \eta_t(2), \dots, \eta_t(L-1)\big) \in S := \{0, 1\}^{L-1}, \qquad |S| = N = 2^{L-1}.$$

The process $(s_t)_{t \ge 0}$ is a continuous-time Markov chain on the finite state space $S$ (Ziezold and Grillenberg, 1988) with the following transitions from any state $s \in S$:
1. **Rightward expansion ($R_t \to R_t + 1$, rate $\lambda$):** Site $R_t$ infects $R_t + 1$. Displacement of $R_t$ is $+1$, and the relative state shifts right with a new $1$ at $k = 1$:
   $$s \mapsto s_{\mathrm{inf},0} := \big(1, \eta(1), \dots, \eta(L-2)\big).$$
2. **Rightmost recovery ($R_t \to R_t - j(s)$, rate $1$):** Site $R_t$ recovers, where $j(s) := \min\{k \in \{1, \dots, L\} : \eta(k) = 1\}$. Displacement of $R_t$ is $-j(s)$, and the relative state shifts left by $j(s)$ padded with $1$s on the right (since $\eta(m) = 1$ for all $m \ge L$):
   $$s \mapsto s_{\mathrm{rec},0}, \qquad \eta'(m) = \eta(m + j(s)) \quad (1 \le m \le L-1).$$
3. **Interior recovery ($1 \le k \le L-1$ with $\eta(k) = 1$, rate $1$):** Site $R_t - k$ recovers; $R_t$ is unchanged (displacement $0$), and bit $k$ flips $1 \to 0$ ($s \mapsto s \oplus e_k$).
4. **Interior infection ($1 \le k \le L-1$ with $\eta(k) = 0$, rate $\lambda(\eta(k-1) + \eta(k+1))$):** Site $R_t - k$ is infected by its neighbours $R_t - (k-1)$ and $R_t - (k+1)$ (with boundary values $\eta(0) = 1$ and $\eta(L) = 1$); $R_t$ is unchanged (displacement $0$), and bit $k$ flips $0 \to 1$ ($s \mapsto s \oplus e_k$).

All other sites $x \le R_t - L$ are permanently infected and all sites $x \ge R_t + 2$ have no infected neighbours. The infinitesimal generator $Q_\lambda$ of $(s_t)$ acts on any function $\phi : S \to \mathbb{R}$ by
$$(Q_\lambda \phi)(s) = \lambda\big(\phi(s_{\mathrm{inf},0}) - \phi(s)\big) + \big(\phi(s_{\mathrm{rec},0}) - \phi(s)\big) + \sum_{k=1}^{L-1} r_k(s)\big(\phi(s \oplus e_k) - \phi(s)\big),$$
where $r_k(s) = 1$ if $\eta(k) = 1$ and $r_k(s) = \lambda(\eta(k-1) + \eta(k+1))$ if $\eta(k) = 0$. The instantaneous drift of $R_t$ in state $s$ is
$$d_\lambda(s) = \lambda \cdot (+1) + 1 \cdot (-j(s)) = \lambda - j(s).$$

Note that $(s_t)$ is **irreducible** on $S$: from any state $s$, successive infections reach the all-ones state $\mathbf{1} \in S$ (via $\eta(0) = 1$ propagating right), and from $\mathbf{1}$, interior recoveries reach any state $s \in S$. Thus $(s_t)$ has a unique stationary distribution $\pi$ on $S$ satisfying $\pi Q_\lambda = 0$.

---

## 4. Exact Supermartingale / Poisson Criterion for $\lambda_c \ge \lambda$

### Theorem (Finite-State Negative-Drift Certificate)
Let $\lambda = p/q \in \mathbb{Q}_{>0}$ ($p, q \in \mathbb{Z}_{>0}$). Suppose there exist a scaling integer $S_{\mathrm{int}} \in \mathbb{Z}_{>0}$ and an integer vector $\phi_{\mathrm{int}} : S \to \mathbb{Z}$ such that for every state $s \in S$,
$$p\big(\phi_{\mathrm{int}}(s_{\mathrm{inf},0}) - \phi_{\mathrm{int}}(s)\big) + q\big(\phi_{\mathrm{int}}(s_{\mathrm{rec},0}) - \phi_{\mathrm{int}}(s)\big) + \sum_{k=1}^{L-1} \tilde{r}_k(s)\big(\phi_{\mathrm{int}}(s \oplus e_k) - \phi_{\mathrm{int}}(s)\big) + S_{\mathrm{int}}(p - q j(s)) \le -1, \tag{3}$$
where $\tilde{r}_k(s) = q$ if $\eta(k) = 1$ and $\tilde{r}_k(s) = p(\eta(k-1) + \eta(k+1))$ if $\eta(k) = 0$. Then $\rho(\lambda) = 0$ and hence $\lambda_c \ge p/q$.

**Proof.** Set $\phi(s) := \phi_{\mathrm{int}}(s) / S_{\mathrm{int}}$. Dividing (3) by $q S_{\mathrm{int}} > 0$ gives
$$(Q_\lambda \phi)(s) + d_\lambda(s) \le -\varepsilon := -\frac{1}{q S_{\mathrm{int}}} < 0 \qquad \forall s \in S. \tag{4}$$
Multiplying (4) by the unique stationary distribution $\pi(s)$ and summing over $s \in S$ uses $(\pi Q_\lambda)\phi = 0$, giving
$$\tilde{\alpha}_L(\lambda) := \sum_{s \in S} \pi(s)\, d_\lambda(s) \le -\varepsilon < 0.$$
Write $R_t$ as the compensated jump process
$$R_t = \int_0^t d_\lambda(s_u)\,du + M_t,$$
where $M_t$ is a zero-mean martingale with uniformly bounded jump rates ($\le 1 + \lambda$) and bounded jump sizes ($\le L$). By the strong law of large numbers for bounded-jump martingales ($M_t / t \to 0$ a.s.) and the ergodic theorem for the irreducible finite-state Markov chain $(s_t)$ ($\frac{1}{t}\int_0^t d_\lambda(s_u)\,du \to \tilde{\alpha}_L(\lambda)$ a.s.),
$$\lim_{t \to \infty} \frac{R_t}{t} = \tilde{\alpha}_L(\lambda) \le -\varepsilon < 0 \qquad \text{almost surely.}$$
Hence $R_t \to -\infty$ a.s., and by (2), $r_t \le R_t \to -\infty$ a.s. By left-right reflection symmetry of the contact process on $\mathbb{Z}$, $l_t \to +\infty$ a.s. Therefore, almost surely there exists a finite random time $T < \infty$ with $l_T > r_T$; by (1), $\xi_T^{\{0\}} \subseteq [l_T, r_T] = \emptyset$, so $\rho(\lambda) = \mathbb{P}(\xi_t^{\{0\}} \ne \emptyset\ \forall t \ge 0) = 0$. Since $\rho$ is nondecreasing, $\lambda_c \ge \lambda = p/q$. $\square$

---

## 5. What `run.py` Certifies

`run.py` constructs the entire $L = 22$ ($N = 2{,}097{,}152$ states) right-edge Markov chain from scratch (zero embedded data) for $\lambda = 1569/1000$:
1. **Untrusted discovery:** Approximates the Poisson solution $\phi$ using diagonal-preconditioned Anderson-accelerated fixed-point iteration in `float32`.
2. **Exact integer certification:** Quantizes $\phi$ to an integer vector $\phi_{\mathrm{int}} \in \mathbb{Z}^N$ with scale $S_{\mathrm{int}} = 10^6$, verifies an explicit conservative overflow bound ensuring every intermediate sum lies strictly inside $[-2^{62}, 2^{62}]$, and checks inequality (3) in **pure exact `int64` arithmetic** (zero floating-point operations) on every single one of the $2{,}097{,}152$ states, asserting zero failures.
3. **Output:** Emits `{"interval": ["1569/1000", "1942/1000"]}`.

---

## 6. References

1. T. M. Liggett, *Improved upper bounds for the contact process critical value*, Ann. Probab. **23** (1995), 697–723.
2. H. Ziezold and C. Grillenberg, *On the critical infection rate of the one-dimensional basic contact process: numerical results*, J. Appl. Probab. **25** (1988), 1–8.
3. A. Sudbury, *Rigorous lower bounds for the critical infection rate in the diffusive contact process*, J. Appl. Probab. **38** (2001), 1074–1078.
