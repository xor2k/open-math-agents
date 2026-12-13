# Rigorous Exact-Integer Lower Bound for 3D Cubic Site Percolation ($p_c^{\mathrm{site}}(\mathbb{Z}^3) \ge 53/200 = 0.265$)

## Claim

Let $p_c^{\mathrm{site}}(\mathbb{Z}^3)$ be the critical probability for independent nearest-neighbor Bernoulli site percolation on the simple cubic lattice $\mathbb{Z}^3$. We certify the exact rational enclosure
$$\frac{53}{200} = 0.265 \;\le\; p_c^{\mathrm{site}}(\mathbb{Z}^3) \;\le\; \frac{1}{2},$$
using the classical Campanino–Russo (1985) upper bound $p_c^{\mathrm{site}}(\mathbb{Z}^3) < 1/2$ and strictly improving the best published rigorous lower bound $p_c^{\mathrm{site}}(\mathbb{Z}^3) > 0.2522$ (Georgakopoulos and Panagiotis, Combin. Probab. Comput. **32**, 912–955, 2023) by $+0.0128$ (and exceeding even the unreviewed claim $0.263376$ by $+0.0016$).

## Complete Mathematical Proof

### 1. Stochastic Domination by a Finite-State Multi-Type Galton–Watson Branching Process

Consider the open cluster $C_0$ of the origin $0 \in \mathbb{Z}^3$ under product Bernoulli($p$) site percolation. We explore $C_0$ dynamically by maintaining:
- a set $D \subseteq \mathbb{Z}^3$ of **decided** sites whose open/closed Bernoulli($p$) states have already been revealed, and
- a frontier $F \subseteq D$ of **active open** sites whose $6$ nearest neighbors have not yet all been revealed.

Initially, if $0$ is closed (probability $1 - p$), then $|C_0| = 0$; if $0$ is open (probability $p$), we start with $D = \{0\}$ and $F = \{0\}$.

At any exploration step on an active site $w \in F$, let $U(w) = N(w) \setminus D$ be its $k = |U(w)|$ undecided nearest neighbors (where $N(w) = \{w \pm e_1, w \pm e_2, w \pm e_3\}$). Because the sites in $U(w)$ have not previously been queried, their states are mutually independent Bernoulli($p$) random variables independent of the entire prior history. Thus each subset $S \subseteq U(w)$ is revealed open (and $U(w) \setminus S$ closed) with exact probability $p^{|S|}(1 - p)^{k - |S|}$, updating $D \leftarrow D \cup U(w)$ and $F \leftarrow (F \setminus \{w\}) \cup S$.

**Monotonicity (forgetting decided sites).** Fix any active site $v \in F$ and suppose we replace its true history $D$ by a smaller subset $D' \subseteq D$ (with $v \in D'$), and couple the subsequent exploration from $v$ by reusing the original site variables for all sites outside $D \setminus D'$ while drawing fresh independent Bernoulli($p$) variables for any site in $D \setminus D'$ that is queried again. Every site in $D \setminus D'$ contributes $0$ new vertices in the true exploration (since it is already either closed or already counted in $C_0$), whereas in the coupled exploration it contributes $\ge 0$ vertices. Hence forgetting any subset of $D$ strictly **stochastically dominates** the true remaining cluster size.

**Sequential leaf peeling.** Fix a local 18-site window $W = R_1 \cup F_2$ around the origin consisting of the $6$ Ring-1 nearest neighbors $R_1 = \{\pm e_i\}$ and the $12$ face-diagonal Ring-2 sites $F_2 = \{\pm e_i \pm e_j : i < j\}$. A local state is the canonical orbit representative $\mathrm{canon}(D, v)$ of the 18-bit mask recording which sites of $v + W$ belong to $D$, modulo the full $48$-element cubic symmetry group $O_h$ (dropping any $F_2$ bit that has no undecided neighbor in $R_1$).

Starting from a single active site at the origin with initial decided set $D_0 \subseteq W \cup \{0\}$ determined by state $s$, perform a deterministic greedy $L$-step block expansion ($L = 5$):
1. At each of the $L$ steps (stopping early if $F = \emptyset$), deterministically choose the frontier site $w \in F$ minimizing $|N(w) \setminus D|$, reveal all $k = |N(w) \setminus D|$ undecided neighbors of $w$, and branch over all $2^k$ subsets $S \subseteq U(w)$ with exact probability $p^{|S|}(1 - p)^{k - |S|}$.
2. After step $L$ (with decided set $D_L$ and remaining frontier $F_L = \mathrm{rest} \cup S_L$), explore the remaining frontier leaves sequentially in a deterministic order: first peel the sites of $\mathrm{rest}$ one by one (greedily minimizing undecided neighbors), then peel the sites of $S_L$ one by one.
3. Because the true exploration explores the entire subtree of each leaf $v_j$ before beginning leaf $v_{j+1}$, every neighbor in $N(v_j)$ is **guaranteed to have been revealed** (open or closed) before $v_{j+1}$ begins—regardless of the random outcomes inside $v_j$'s subtree. Therefore, when spawning an independent Galton–Watson copy for leaf $v_{j+1}$, its true decided set is deterministically a superset of $D_L \cup \bigcup_{r \le j} N(v_r)$.
4. Keeping only the canonical 18-site window $s' = \mathrm{canon}(D_{\mathrm{cur}}, v_j)$ for each leaf $v_j$ and forgetting all sites outside $v_j + W$ yields a finite-state multi-type Galton–Watson branching process whose total number of blocks stochastically dominates the number of blocks needed to exhaust $C_0$.

### 2. Exact Subcriticality Criterion via Collatz–Wielandt

Let $\mathcal{S}$ be the finite set of canonical states reachable from the root state $s_0 = 0$ ($|\mathcal{S}| = 44$ for $L = 5$), and let $M(p) \in \mathbb{Q}_{\ge 0}^{|\mathcal{S}| \times |\mathcal{S}|}$ be the exact expected-offspring matrix, where $M(p)_{s, t}$ is the expected number of type-$t$ leaves spawned by one $L$-step block from state $s$.

**Theorem.** *If there exists a strictly positive vector $v \in \mathbb{Z}_{>0}^{|\mathcal{S}|}$ such that*
$$\sum_{t \in \mathcal{S}} M(p)_{s, t}\, v_t \;<\; v_s \qquad \text{for every } s \in \mathcal{S},$$
*then $\gamma := \max_{s \in \mathcal{S}} \frac{(M(p) v)_s}{v_s} < 1$, the expected total number of blocks in the dominating branching process is at most $\frac{v_{s_0}}{\min_s v_s} \frac{1}{1 - \gamma} < \infty$, hence $\mathbb{E}_p[|C_0|] \le p L \cdot \frac{v_{s_0}}{\min_s v_s}\frac{1}{1 - \gamma} < \infty$, $\theta(p) = 0$, and $p_c^{\mathrm{site}}(\mathbb{Z}^3) \ge p$.* $\square$

## Exact Error-Free Integer Verification (`run.py`)

`run.py` uses **only the Python standard library** (zero external dependencies, zero embedded data):
1. At $p = P/Q = 53/200$ ($R = Q - P = 147$), every 5-step block decides at most $26 < 30 = \mathrm{MAX\_DEC}$ sites. `run.py` computes the exact scaled integer matrix $M_{\mathrm{int}} = Q^{30} M(53/200)$ across all $44$ reachable states using exact arbitrary-precision Python integers (noting on the final step $L$ that $\mathrm{rest}$ is independent of the subset $S_L \subseteq U(w_L)$ and its branch probabilities sum identically to $1$).
2. An untrusted float power iteration discovers an approximate Perron vector, rounded to positive integers $v_{\mathrm{int}} \ge 1$ (`SCALE = 10^9`).
3. `run.py` checks the strict exact big-integer inequality
   $$\sum_{j=0}^{N-1} M_{\mathrm{int}}[i][j]\, v_{\mathrm{int}}[j] \;<\; Q^{30}\, v_{\mathrm{int}}[i]$$
   for every state $i \in \{0, \dots, N - 1\}$ with zero floating-point operations, and prints `{"interval": ["53/200", "1/2"]}`.

## Running

```bash
python3 run.py
```
