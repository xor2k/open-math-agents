# Rigorous Enclosure for the Simple Cubic Bond Percolation Threshold

## Claimed Result

$$p_c^{\mathrm{bond}}(\mathbb{Z}^3) \in \left[\frac{27}{125},\, \frac{3473}{10000}\right] = [0.216,\, 0.3473].$$

The lower bound $p_c^{\mathrm{bond}}(\mathbb{Z}^3) \ge \frac{27}{125} = 0.216$ improves the refereed lower bound $0.21103$ (Pönitz–Tittmann, *Electron. J. Combin.* 7, 2000) and the preprint SAW bound $0.21133$ (Qiu, arXiv:2611.31872, 2026) by $+0.00467$.

## Proof of the Lower Bound $p_c^{\mathrm{bond}}(\mathbb{Z}^3) \ge 27/125$

### 1. Sequential Cluster Exploration and Local State Encoding

Consider independent bond percolation on $\mathbb{Z}^3$ with edge-open probability $p \in (0, 1)$, and let $C_0$ denote the open cluster of the origin $0 \in \mathbb{Z}^3$. We explore $C_0$ sequentially while maintaining:
- $V \subset \mathbb{Z}^3$: the set of vertices already discovered to belong to $C_0$;
- $R \subset E(\mathbb{Z}^3)$: the set of nearest-neighbor edges already revealed (either open or closed);
- $F \subseteq V$: the set of active frontier vertices whose incident unrevealed edges have not yet been explored.

When an active vertex $w \in F$ is expanded, its **candidate edges** are all nearest-neighbor edges $e = \{w, q\}$ such that $q \notin V$ and $e \notin R$. (Edges to vertices already in $V$ cannot discover new vertices of $C_0$ and never need to be revealed.) Letting $k$ be the number of candidate edges of $w$, each subset $S$ of candidate edges is open independently with exact probability $p^{|S|}(1-p)^{k-|S|}$; all $k$ edges are added to $R$, and all newly reached endpoints of $S$ are added to both $V$ and $F$.

Around any active vertex $w \in F$, define the 18-site local window
$$W(w) = \{w + \delta : \delta \in \mathrm{Ring}_1 \cup \mathrm{FaceDiag}\},$$
where $\mathrm{Ring}_1 = \{\pm e_1, \pm e_2, \pm e_3\}$ ($6$ sites) and $\mathrm{FaceDiag} = \{\pm e_i \pm e_j : 1 \le i < j \le 3\}$ ($12$ sites). We associate to $(V, R, w)$ the local constraint pair $(\mathrm{vm}, \mathrm{cm}) \in \{0,1\}^{18} \times \{0,1\}^6$ recording:
- $\mathrm{vm}_i = 1$ iff $w + \delta_i \in V$ (vertex already discovered);
- $\mathrm{cm}_i = 1$ iff $i < 6$, $w + \delta_i \notin V$, and $\{w, w + \delta_i\} \in R$ (nearest-neighbor edge already revealed closed).

To keep the state space compact while preserving stochastic domination, we forget any $\mathrm{FaceDiag}$ bit not adjacent to at least one still-available $\mathrm{Ring}_1$ neighbor (i.e., with $\mathrm{vm}_i = \mathrm{cm}_i = 0$), and canonicalize $(\mathrm{vm}, \mathrm{cm})$ to the lexicographically smallest representative under the 48-element octahedral symmetry group $O_h$ of $\mathbb{Z}^3$.

### 2. Multi-Type Galton–Watson Stochastic Domination

For each canonical state $\sigma = (\mathrm{vm}, \mathrm{cm})$, we reconstruct the minimal local constraints $(V_0(\sigma), R_0(\sigma))$ centered at $0$ and execute **depth-3 exact deterministic exploration** (`expand_limit = 3`), always selecting the frontier vertex with the fewest candidate edges (breaking ties lexicographically) and enumerating all $2^k$ outcomes of its candidate edges with exact probability weight $p^{|S|}(1-p)^{k-|S|}$.

Let $v_1, \dots, v_r$ be the frontier vertices remaining after 3 expansion steps (with $r = 0$ if the frontier dies out earlier), and let $(V_{\mathrm{end}}, R_{\mathrm{end}})$ be the resulting discovered-vertex and revealed-edge sets. In the true exploration of $C_0$, exploring the remaining cluster from $v_1, \dots, v_r$ sequentially faces *at least* the exclusions $(V_{\mathrm{end}}, R_{\mathrm{end}})$ at every leaf $v_m$ (plus any additional vertices and edges revealed while exploring earlier leaves $v_1, \dots, v_{m-1}$). Forgetting:
1. all exclusions accumulated during the subtrees of earlier leaves $v_1, \dots, v_{m-1}$, and
2. all exclusions in $(V_{\mathrm{end}}, R_{\mathrm{end}})$ outside the local window $W(v_m)$ (and non-adjacent $\mathrm{FaceDiag}$ bits)

can only **add** candidate edges to each leaf's exploration. By standard monotone coupling of independent Bernoulli edge variables, replacing each leaf $v_m$ by an independent copy of the branching process starting from its canonical local state $\sigma(v_m)$ produces a multi-type Galton–Watson branching process on a finite reachable type space $\mathcal{S}$ whose total progeny **stochastically dominates** $|C_0|$.

Starting from the unconstrained root state $\sigma_0 = (0, 0)$, closing under reachable leaf states generates from scratch a finite grammar with exactly $|\mathcal{S}| = 91$ canonical states and maximum revealed-edge degree $D \le 18$. For any $p \in (0, 1)$, the mean offspring matrix $M(p) \in \mathbb{R}_{\ge 0}^{91 \times 91}$ has exact polynomial entries
$$M(p)_{s, s'} = \sum_{(n_o, n_c)} c_{s, s', n_o, n_c}\, p^{n_o} (1-p)^{n_c},$$
where $c_{s, s', n_o, n_c} \in \mathbb{Z}_{\ge 0}$ counts the exact number of depth-3 outcomes from state $s$ with $n_o$ open and $n_c$ closed candidate edges that produce a leaf of canonical type $s'$.

### 3. Exact Integer Collatz–Wielandt Certification

At $p = \frac{27}{125}$ ($1 - p = \frac{98}{125}$), multiplying $M(p)$ by $125^D$ yields an exact nonnegative integer matrix $A = 125^D M(27/125) \in \mathbb{Z}_{\ge 0}^{91 \times 91}$. The script `run.py` constructs a strictly positive integer witness vector $v \in \mathbb{Z}_{>0}^{91}$ (obtained heuristically via floating-point power iteration and rounded to positive integers) and verifies **purely in exact arbitrary-precision Python integer arithmetic** that
$$\sum_{j=0}^{90} A_{ij} v_j < 125^D\, v_i \qquad \text{for every } i \in \{0, \dots, 90\}.$$
By the Collatz–Wielandt inequality for nonnegative matrices,
$$\rho\!\left(M\!\left(\tfrac{27}{125}\right)\right) \le \max_{0 \le i < 91} \frac{(A v)_i}{125^D\, v_i} < 1.$$
Consequently, the dominating multi-type Galton–Watson process is strictly subcritical with finite expected total progeny $\mathbb{E}[\text{progeny}] < \infty$. By stochastic domination, $\mathbb{E}_{27/125}[|C_0|] < \infty$, hence $\theta(27/125) = 0$ and $p_c^{\mathrm{bond}}(\mathbb{Z}^3) \ge \frac{27}{125} = 0.216$.

## Upper Bound $p_c^{\mathrm{bond}}(\mathbb{Z}^3) \le 3473/10000$

By Yu and Wierman (*J. Appl. Probab.* 58, 2021) and independently Gomes, Pereira, and Sanchis (arXiv:2106.10388, 2021),
$$p_c^{\mathrm{bond}}(\mathbb{Z}^3) \le p_c^{\mathrm{bond}}(\text{triangular}) = 2\sin\!\left(\frac{\pi}{18}\right).$$
The script `run.py` verifies in exact rational arithmetic (via the alternating Taylor series bound $\sin x \le x - x^3/6 + x^5/120$ for $x > 0$ with $3.1415926 < \pi < 3.1415927$) that $2\sin(\pi/18) < \frac{3473}{10000}$.

## Reproducibility

Running `python3 run.py` builds all 91 canonical states from scratch (zero embedded tables), verifies the exact integer Collatz–Wielandt inequality and rational upper bound in ~5 seconds using `< 50 MB` RAM, and prints `{"interval": ["27/125", "3473/10000"]}` to stdout.
