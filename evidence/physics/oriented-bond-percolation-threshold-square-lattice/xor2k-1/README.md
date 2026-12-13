# Rigorous Exact-Integer Lower Bound for 2D Oriented Bond Percolation ($p_c \ge 639/1000 = 0.639$)

## Claim

Let $p_c$ be the critical probability of two-dimensional oriented bond percolation on $\mathbb{Z}^2$ with directed edges $(x,y) \to (x+1,y)$ and $(x,y) \to (x,y+1)$, each open independently with probability $p \in [0, 1]$. We certify the exact rational enclosure
$$\frac{639}{1000} = 0.639 \;\le\; p_c \;\le\; 1,$$
strictly improving both the refereed lower bound of Belitsky and Ritchie ($p_c \ge 0.63328$, J. Stat. Phys. **122**, 279–302, 2006) by $+0.00572$ and the preprint lower bound of Couronné ($p_c \ge 0.636893$, arXiv:2308.11259, 2023) by $+0.002107$.

## Complete Mathematical Proof

1. **Diagonal-time representation and edge-speed criterion (Durrett 1984).**
   Change coordinates to $t = x + y \ge 0$ and $u = x \in \mathbb{Z}$. Each site $(u, t)$ has two outgoing directed edges to $(u, t + 1)$ and $(u + 1, t + 1)$, each open independently with probability $p$. For any initial set $A_0 \subseteq \mathbb{Z}$, let $A_t(A_0)$ be the set of sites at time $t$ reachable by open directed paths from $A_0 \times \{0\}$.

   Let $\bar A_t = A_t((-\infty, 0])$ be the process started from the left half-line $(-\infty, 0]$, with rightmost active site $r_t = \max \bar A_t$. By Kingman's subadditive ergodic theorem (Durrett, Ann. Probab. **12**, 999–1040, 1984, Section 3), the asymptotic right-edge speed
   $$\alpha(p) = \lim_{t \to \infty} \frac{r_t}{t} = \inf_{t \ge 1} \frac{\mathbb{E}_p[r_t]}{t}$$
   exists almost surely and in $L^1$.

   **Lemma (Elementary edge-speed criterion).** *If $\alpha(p) < \frac{1}{2}$, then $\theta(p) = 0$, and hence $p_c \ge p$.*
   *Proof.* Start from the single site $\{0\}$. By monotonicity, $\{0\} \subseteq (-\infty, 0]$ implies $\max A_t(\{0\}) \le r_t((-\infty, 0])$, and $\{0\} \subseteq [0, \infty)$ implies $\min A_t(\{0\}) \ge l_t([0, \infty)) := \min A_t([0, \infty))$ for all $t \ge 0$. By exact reflection symmetry $(x, y) \leftrightarrow (y, x)$ (i.e., $u \mapsto t - u$), $l_t([0, \infty))$ has the same distribution as $t - r_t((-\infty, 0])$, so $\lim_{t \to \infty} t^{-1} l_t([0, \infty)) = 1 - \alpha(p)$ almost surely. On the percolation event $\{A_t(\{0\}) \ne \emptyset \text{ for all } t \ge 0\}$, we must have $l_t([0, \infty)) \le \min A_t(\{0\}) \le \max A_t(\{0\}) \le r_t((-\infty, 0])$ for every $t \ge 0$. Dividing by $t$ and letting $t \to \infty$ gives $1 - \alpha(p) \le \alpha(p)$, i.e., $\alpha(p) \ge \frac{1}{2}$. Therefore $\alpha(p) < \frac{1}{2}$ forces $\theta(p) = \Pr_p(A_t(\{0\}) \ne \emptyset\ \forall t) = 0$, and by monotonicity of $\theta$, $p_c \ge p$. $\square$

2. **Monotone finite-window truncation (Belitsky–Ritchie 2006).**
   Fix a positive integer window width $L = 23$. Define a coupled process $\tilde A_t$ with $\tilde A_0 = (-\infty, 0]$ on the **same** probability space (using the same bond realizations $\omega_t$ at every step $t \to t + 1$):
   - Given $\tilde A_t$ with rightmost active site $\tilde r_t = \max \tilde A_t$ and $\tilde A_t \supseteq (-\infty, \tilde r_t - L]$, evolve one step via $\omega_t$ to obtain $\tilde A'_{t+1}$.
   - Define $\tilde A''_{t+1} = \tilde A'_{t+1} \cup (-\infty, \tilde r_t - L]$ (so $\tilde r_{t+1} := \max \tilde A''_{t+1} \ge \tilde r_t - L$), and then set $\tilde A_{t+1} = \tilde A''_{t+1} \cup (-\infty, \tilde r_{t+1} - L]$.

   By induction on $t$ and attractiveness of oriented bond percolation, $\bar A_t \subseteq \tilde A_t$ and $r_t \le \tilde r_t$ for all $t \ge 0$.

   Relative to $\tilde r_t$, the configuration $\tilde A_t$ is completely specified by the $(L - 1)$-bit state $S_t \in \{0, \dots, 2^{L-1} - 1\}$ recording the occupancy of $\{\tilde r_t - 1, \tilde r_t - 2, \dots, \tilde r_t - (L - 1)\}$ (since $\tilde r_t$ is always $1$ and all sites $\le \tilde r_t - L$ are always $1$). At step $t \to t + 1$, the $L + 1$ sites $B = (B_0, B_1, \dots, B_L) \in \{0, 1\}^{L+1}$ at positions $\{\tilde r_t + 1, \tilde r_t, \dots, \tilde r_t - (L - 1)\}$ are **mutually independent** Bernoulli random variables with activation probabilities depending only on the number of active parents $d_j \in \{0, 1, 2\}$:
   - $d_j = 0 \implies q = 0$,
   - $d_j = 1 \implies q = p$,
   - $d_j = 2 \implies q = 2p - p^2$,
   where $d_0 = 1$, $d_1 = 1 + S_{t,0}$, $d_j = S_{t,j-2} + S_{t,j-1}$ for $2 \le j \le L - 1$, and $d_L = S_{t,L-2} + 1$.
   If $B \ne 0$ with least set bit $k = \min\{j : B_j = 1\}$, then $\Delta \tilde r = \tilde r_{t+1} - \tilde r_t = 1 - k$ and $S_{t+1}$ consists of bits $k+1, \dots, L$ of $B$ padded on the left with $1$s (positions $\le \tilde r_t - L$). If $B = 0$, then $\Delta \tilde r = -L$ and $S_{t+1} = 2^{L-1} - 1$ (all $1$s).

3. **Telescoping Lyapunov / Poisson drift certificate.**
   Let $h : \{0, \dots, 2^{L-1} - 1\} \to \mathbb{Q}$ be any bounded function. If there exists $\delta > 0$ such that
   $$\mathbb{E}_p\bigl[\Delta \tilde r + h(S_{t+1}) \;\big|\; S_t = s\bigr] - h(s) \;\le\; \frac{1}{2} - \delta \qquad \text{for all } s \in \{0, \dots, 2^{L-1} - 1\},$$
   then summing over $t = 0, \dots, T - 1$ and taking expectations gives
   $$\mathbb{E}_p[\tilde r_T] + \mathbb{E}_p[h(S_T)] - h(S_0) \;\le\; T\left(\frac{1}{2} - \delta\right) \implies \alpha(p) \le \lim_{T \to \infty} \frac{\mathbb{E}_p[\tilde r_T]}{T} \le \frac{1}{2} - \delta < \frac{1}{2},$$
   hence $p_c \ge p$.

## Exact Error-Free Integer Verification (`run.py`)

`run.py` discovers an approximate potential $h$ for $L = 23$ ($2^{22} = 4\,194\,304$ states) via hierarchical warm-start relative value iteration ($L = 10 \to 23$) in `float64` (untrusted discovery), rounds $h$ to an integer vector $h_{\mathrm{int}} = \operatorname{round}(\mathrm{SCALE}\cdot h)$ with $\mathrm{SCALE} = 10^7$, and then **certifies the Lyapunov inequality rigorously in exact `int64` arithmetic with zero floating-point operations**:

1. At $p = P / Q = 639 / 1000$, let $D = Q^2 = 10^6$. The three single-site Bernoulli transition distributions are exact nonnegative integer weights summing to $D$:
   - $(D, 0)$ for $d = 0$,
   - $(Q(Q - P),\, QP)$ for $d = 1$,
   - $((Q - P)^2,\, 2QP - P^2)$ for $d = 2$.
2. Because $B_0, \dots, B_L$ are independent given $S_t$, the expectation $\mathbb{E}_p[F(B) \mid S_t = s]$ is evaluated in $L + 1$ exact factorized sequential averaging steps ($O(L \cdot 2^L)$ integer operations).
3. At each step, every convex combination $(w_0 b_0 + w_1 b_1) / D$ is replaced by its **exact integer ceiling** `(w0 * b0 + w1 * b1 + D - 1) // D` (in Python/NumPy floor-division semantics, `(n + D - 1) // D` equals $\lceil n / D \rceil$ for all signed integers $n \in \mathbb{Z}$). Since $w_0, w_1 \ge 0$, induction over $j = 0, \dots, L$ guarantees that the final array `Th_upper[s]` is a **strictly rigorous integer upper bound** on $\mathrm{SCALE} \cdot \mathbb{E}_p[\Delta \tilde r + h_{\mathrm{int}}(S_{t+1}) / \mathrm{SCALE} \mid S_t = s]$.
4. `run.py` explicitly verifies `max_abs * D < 2^62` (ruling out any `int64` overflow by more than four orders of magnitude) and asserts the strict integer inequality
   $$\max_{0 \le s < 2^{L-1}} \bigl(\mathrm{Th\_upper}[s] - h_{\mathrm{int}}[s]\bigr) \;<\; \frac{\mathrm{SCALE}}{2}.$$
5. Upon passing, `run.py` outputs `{"interval": ["639/1000", "1"]}`.

## Running

```bash
python3 run.py
```
