# Certified Upper Bound $\lambda_u \le 5.238$ for the Hard-Core Model on $\mathbb{Z}^2$

## 1. Claim

We certify that the uniqueness threshold $\lambda_u$ of the hard-core lattice gas on $\mathbb{Z}^2$ satisfies
$$\lambda_u \in \left[\frac{2538}{1000},\; \frac{5238}{1000}\right] = [2.538,\; 5.238].$$

- **Lower bound ($\lambda_u \ge 2.538$):** Established by Sinclair, Srivastava, Štefankovič, and Yin (2017) via strong spatial mixing on self-avoiding-walk trees.
- **Upper bound ($\lambda_u \le 5.238$):** Proved below and certified from scratch in `run.py` using exact, overflow-checked `int64` Collatz–Wielandt arithmetic (zero embedded data, zero floating-point operations in the verification stage). This improves the published upper bound $\lambda_u \le 5.3506$ of Blanca, Chen, Galvin, Randall, and Tetali (2019) by $-0.1126$.

---

## 2. Peierls Contours and Kotecký's $m$-Homogeneous Criterion

We follow the finite-volume setup of Blanca–Chen–Galvin–Randall–Tetali (2019, Section 3). Let $\mathcal{E} = \{(x,y)\in\mathbb{Z}^2 : x+y \text{ even}\}$ and $\mathcal{O} = \mathbb{Z}^2 \setminus \mathcal{E}$. For $n > m \ge 1$, let $U_k = \{-k, \dots, k\}^2$. Let $\mathcal{J}_n^e$ be the set of independent sets in $\mathbb{Z}^2$ extending $\mathcal{E} \setminus U_n$, and let $\mu_n^e$ be the Gibbs measure on $\mathcal{J}_n^e$ with weight proportional to $\lambda^{|I \cap U_n|}$ (and analogously $\mu_n^o$ for odd boundary conditions).

An independent set $I$ is *$m$-odd* (event $\mathcal{O}_m$) if no neighbor of any odd vertex in $U_m$ belongs to $I$, *$m$-even* (event $\mathcal{E}_m$) if no neighbor of any even vertex in $U_m$ belongs to $I$, and *$m$-homogeneous* (event $\mathcal{H}_m = \mathcal{E}_m \cup \mathcal{O}_m$). Write $\mathcal{B}_n^e = \mathcal{J}_n^e \cap \mathcal{O}_m$ and $\mathcal{A}_n^e = \mathcal{J}_n^e \cap \mathcal{H}_m$. If there exists $m = m(\lambda)$ such that for all $n > m$,
$$\mu_n^e(\mathcal{O}_m \mid \mathcal{H}_m) = \frac{w_\lambda(\mathcal{B}_n^e)}{w_\lambda(\mathcal{A}_n^e)} < \frac{1}{3}, \tag{1}$$
then by even/odd symmetry $\mu_n^o(\mathcal{O}_m \mid \mathcal{H}_m) > \frac{2}{3}$, so any weak subsequential limits $\mu^e, \mu^o$ satisfy $\mu^e(\mathcal{O}_m \mid \mathcal{H}_m) \le \frac{1}{3} < \frac{2}{3} \le \mu^o(\mathcal{O}_m \mid \mathcal{H}_m)$ and hence $|\mathcal{G}(\lambda)| \ge 2$.

Given $I \in \mathcal{B}_n^e$:
1. Let $I' = I \cup \{v \in \mathcal{O} : N(v) \cap I = \emptyset\}$ (note $I' \in \mathcal{B}_n^e$ contains all odd vertices of $U_m$).
2. Let $(I^{\mathcal{O}})^+$ be the set of odd vertices in $I'$ together with all their $\mathbb{Z}^2$-neighbors. Let $R$ be the 4-connected component of $(I^{\mathcal{O}})^+$ containing $U_m$. Since $I'$ extends $\mathcal{E} \setminus U_n$, $R \subseteq U_n$ is finite.
3. Every boundary edge $uv$ with $u \in R$ and $v \notin R$ satisfies
   $$u \in \mathcal{E} \setminus I \quad\text{and}\quad v \in \mathcal{O} \setminus I'. \tag{2}$$
   Indeed, if $u \in \mathcal{O} \cap R$ then $u \in I'$, so all four neighbors of $u$ lie in $(I^{\mathcal{O}})^+$ and hence in $R$, contradicting $v \notin R$; thus $u \in \mathcal{E}$ and $v \in \mathcal{O}$. Moreover $u \notin I$ (since $u$ has a neighbor in $I' \cap \mathcal{O}$, and $I'$ is independent) and $v \notin I'$ (else $v \in (I^{\mathcal{O}})^+$ adjacent to $u \in R$, forcing $v \in R$).
4. Let $U_\infty$ be the unique infinite 4-connected component of $\mathbb{Z}^2 \setminus R$ (containing $\mathbb{Z}^2 \setminus U_n$), and define the outer contour
   $$\gamma = \gamma(I) = \{uv \in E(\mathbb{Z}^2) : u \in R,\; v \in U_\infty\}.$$

---

## 3. Structural Strengthening: Jordan Curve Exclusion of Degree-4 Dual Vertices

Embed $\mathbb{Z}^2$ canonically in $\mathbb{R}^2$, and represent the dual lattice $(\mathbb{Z}^2)^* = \mathbb{Z}^2 + (\tfrac{1}{2}, \tfrac{1}{2})$ with each dual vertex $(a,b)^* = (a+\tfrac{1}{2}, b+\tfrac{1}{2})$ at the center of the unit primal square $Q_{a,b} = [a, a+1] \times [b, b+1]$. For each edge $uv \in \gamma$ ($u \in R$, $v \in U_\infty$), orient the perpendicular dual edge $e^* \in \gamma^*$ so that $u \in R$ lies on its **left** and $v \in U_\infty$ lies on its **right**.

### Lemma 1 (Zero Degree-4 Dual Vertices)
For every unit square $Q$ of $\mathbb{Z}^2$ with corners $u, v, s, t$ in cyclic order ($u, s \in \mathcal{E}$ and $v, t \in \mathcal{O}$), at most two of the four boundary edges $\{uv, vs, st, tu\}$ belong to $\gamma$. Consequently, every dual vertex touched by $\gamma^*$ has in-degree $1$ and out-degree $1$ in $\gamma^*$.

**Proof.** Suppose without loss of generality that $uv \in \gamma$, so $u \in R$ and $v \in U_\infty$. Consider the membership of $s, t$ in $R$:
- *Case i ($t \in R, s \notin R$):* Impossible by (2) applied to the edge $ts$, since $t \in \mathcal{O}$.
- *Case ii ($s \notin R, t \notin R$):* Neither $vs$ nor $st$ joins $R$ to $\mathbb{Z}^2 \setminus R$, so at most $\{uv, tu\} \subseteq \gamma$.
- *Case iii ($s \in R, t \in R$):* Neither $st$ nor $tu$ joins $R$ to $\mathbb{Z}^2 \setminus R$, so at most $\{uv, vs\} \subseteq \gamma$.
- *Case iv ($s \in R, t \notin R$):* We show that $t \notin U_\infty$, so neither $tu$ nor $st$ belongs to $\gamma$. Assume for contradiction that $t \in U_\infty$. Because $R$ is 4-connected, there is a simple lattice path $P_R \subseteq R$ from $u$ to $s$. Because $U_\infty$ is 4-connected and $v, t \in U_\infty$, there is a simple lattice path $P_\infty \subseteq U_\infty$ from $v$ to $t$. Note that $P_R$ and $P_\infty$ are vertex-disjoint (as $R \cap U_\infty = \emptyset$), their edges are disjoint segments of the planar grid $\mathbb{Z}^2$, and neither path meets the open interior $\operatorname{int}(Q)$. Closing $P_R$ with the straight open diagonal segment $\overline{us} \subset \overline{Q}$ forms a piecewise-linear simple closed curve $C_R \subset \mathbb{R}^2$. The straight diagonal $\overline{vt} \subset \overline{Q}$ intersects $C_R$ transversely at the single point $c_Q$ (the center of $Q$). By the Jordan Curve Theorem, $v$ and $t$ lie in distinct connected components of $\mathbb{R}^2 \setminus C_R$. Yet $P_\infty$ is a connected curve in $\mathbb{R}^2 \setminus C_R$ joining $v$ to $t$, a contradiction. Thus $t \notin U_\infty$, and only $\{uv, vs\}$ belong to $\gamma$.

In all feasible cases, exactly two boundary edges of $Q$ lie in $\gamma$, one entering $c_Q$ and one leaving $c_Q$ under the left-$R$/right-$U_\infty$ orientation. $\square$

### Corollary 2 (Simple Alternating Dual Cycle)
The oriented dual graph $\gamma^*$ is a **single simple (vertex-self-avoiding) closed cycle** in $(\mathbb{Z}^2)^*$ of length $|\gamma^*| = 4\ell \ge 8m + 4$, obeying the alternating parity rule:
- Every even dual vertex $(a,b)^*$ ($a+b$ even) has its outgoing step horizontal ($\text{E}$ or $\text{W}$);
- Every odd dual vertex $(a,b)^*$ ($a+b$ odd) has its outgoing step vertical ($\text{N}$ or $\text{S}$).

In particular, every step of $\gamma^*$ makes a $90^\circ$ Left or Right turn, never goes straight, never reverses, and never revisits any dual vertex.

**Proof.** By Lemma 1, $\gamma^*$ is a vertex-disjoint union of simple closed cycles in $(\mathbb{Z}^2)^*$, and by orientation each cycle keeps $R$ inside and $U_\infty$ outside (for any $uv \in \gamma$, $v \in U_\infty$ must lie in the exterior of its cycle, else every path from $v$ to $\mathbb{Z}^2 \setminus U_n$ would cross the cycle and hit $R$). No cycle can enclose another (any exterior vertex $v \in U_\infty$ of an inner cycle would be separated from $\mathbb{Z}^2 \setminus U_n$ by the outer cycle), and two cycles with disjoint interiors would separate their interior vertices in $R$ (contradicting 4-connectivity of $R$). Thus $\gamma^*$ is a single simple closed cycle enclosing $R \supseteq U_m$.

For the parity rule, consider the four possible directed dual steps out of $(a,b)^* = (a+\tfrac{1}{2}, b+\tfrac{1}{2})$:
- East $(a,b)^* \to (a+1,b)^*$ has primal vertex $(a+1,b+1)$ on its left, which is in $\mathcal{E}$ iff $a+b$ is even.
- West $(a,b)^* \to (a-1,b)^*$ has primal vertex $(a,b)$ on its left, which is in $\mathcal{E}$ iff $a+b$ is even.
- North $(a,b)^* \to (a,b+1)^*$ has primal vertex $(a,b+1)$ on its left, which is in $\mathcal{E}$ iff $a+b$ is odd.
- South $(a,b)^* \to (a,b-1)^*$ has primal vertex $(a+1,b)$ on its left, which is in $\mathcal{E}$ iff $a+b$ is odd.

By (2), every left vertex lies in $\mathcal{E}$, establishing the alternating rule. Because horizontal and vertical steps strictly alternate around the closed cycle, the counts of East, West, North, and South steps satisfy $E = W$, $N = S$, and $E + W = N + S$, so $|\gamma^*| = 4E$ is a multiple of $4$. Finally, because $\gamma^*$ encloses $U_m = [-m, m]^2$, its $x$-projection covers $[-m-\tfrac{1}{2}, m+\tfrac{1}{2}]$ of width $2m+1$, forcing $E = W \ge 2m+1$ and hence $|\gamma^*| = 4E \ge 8m + 4$. $\square$

---

## 4. Contour Counting via the Memory-$K$ L/R-Symmetric Automaton

Let $\mathcal{C}_\ell^m$ be the set of all contours $\gamma(I)$ of length $4\ell$ arising from $I \in \mathcal{B}_n^e$ (necessarily $\ell \ge 2m+1$). Because $\gamma^*$ encloses the origin $(0,0) \in U_m$ and has length $4\ell$, the ray $\{(t, \tfrac{1}{2}) : t \ge 0\}$ intersects $\gamma^*$ at some dual vertex $(x_0, 0)^*$ with $0 \le x_0 \le 2\ell$. Specifying $(x_0, 0)^*$ (at most $2\ell + 1$ choices) and the outgoing direction from $(x_0, 0)^*$ (2 choices) unfolds $\gamma^*$ into a $(4\ell-1)$-step vertex-self-avoiding alternating walk $(w_0, w_1, \dots, w_{4\ell-1})$ whose $4\ell$ vertices are pairwise distinct and whose final closure step $w_{4\ell-1} \to w_0$ is uniquely determined. By lattice symmetry, all 4 initial directions have identical count $a_L$ of $L$-step alternating vertex-SAWs starting with $(0,0)^* \to (1,0)^*$, yielding
$$|\mathcal{C}_\ell^m| \le 2(2\ell + 1)\, a_{4\ell - 1}. \tag{3}$$

Fix $K = 35$. Every $L$-step alternating vertex-SAW ($L \ge K$) has its first $K$ steps forming a $K$-step alternating vertex-SAW, encoded up to L/R reflection symmetry across the initial step by a $(K-1)$-bit turn sequence (with leading turn bit $0 = \text{L}$). There are $N = 5{,}914{,}635$ canonical $K$-step states (representing $2N$ oriented $K$-step walks). For each canonical state $s$, extending by turn $b \in \{\text{L}, \text{R}\}$ is valid only if the $(K+1)$-th vertex is distinct from all $K+1$ vertices of the current $K$-step window (forbidding all loops of length $\le K+1 = 36$), transitioning to the L/R-canonicalized suffix state $t_b(s)$. Let $A \in \mathbb{Z}_{\ge 0}^{N \times N}$ be the transition matrix (counting with multiplicity $2$ if $t_{\text{L}}(s) = t_{\text{R}}(s)$):
$$(A v)_s = \mathbf{1}_{t_{\text{L}}(s) \text{ valid}}\, v_{t_{\text{L}}(s)} + \mathbf{1}_{t_{\text{R}}(s) \text{ valid}}\, v_{t_{\text{R}}(s)}.$$
Since any globally vertex-self-avoiding alternating walk of length $L \ge K$ satisfies the local window avoidance at every step $K+1, \dots, L$,
$$a_L \le 2 \sum_{s=0}^{N-1} (A^{L-K} \mathbf{1})_s \qquad \forall L \ge K. \tag{4}$$

---

## 5. Exact Zero-Float Collatz–Wielandt Certification and Phase Coexistence

Suppose $v \in \mathbb{Z}_{>0}^N$ (strictly positive on every state, $v_s \ge 1$) and $P, Q \in \mathbb{Z}_{>0}$ satisfy
$$Q \cdot (A v)_s \le P \cdot v_s \qquad \forall s \in \{0, \dots, N-1\}. \tag{5}$$
Since $\mathbf{1} \le v$ componentwise and $A \ge 0$, induction on $t = L - K \ge 0$ yields $(A^t \mathbf{1})_s \le (A^t v)_s \le \mu^t v_s$ with $\mu = P/Q$, so by (3) and (4), for all $\ell$ with $4\ell - 1 \ge K$:
$$|\mathcal{C}_\ell^m| \le 2(2\ell + 1) C \mu^{4\ell - 1}, \qquad C = 2 \mu^{-K} \sum_{s=0}^{N-1} v_s. \tag{6}$$

Applying the shift-and-augment Peierls flow $\varphi(I) = \{I_s \cup S : S \subseteq \tilde{I}_s\} \subseteq \mathcal{A}_n^e$ with $f(I, J) = \lambda^{|S|} (1+\lambda)^{-|\tilde{I}_s|}$ (Blanca et al., 2019, Section 3.2: choosing $s \in \{(\pm 1,0), (0,\pm 1)\}$ with $|\tilde{I}_s| \ge |\gamma|/4 = \ell$, and noting $I$ is uniquely determined by $(J, s, \gamma)$), we have $\sum_{J \in \varphi(I)} f(I, J) = 1$ and, for every $J \in \mathcal{A}_n^e$ and $m$ large enough that $8m + 3 \ge K$,
$$\sum_{I : J \in \varphi(I)} \lambda^{|I \cap U_n| - |J \cap U_n|} f(I, J) \le 4 \sum_{\ell \ge 2m+1} \frac{|\mathcal{C}_\ell^m|}{(1+\lambda)^\ell} \le 8 C \mu^{-1} \sum_{\ell \ge 2m+1} (2\ell + 1) \left(\frac{\mu^4}{1+\lambda}\right)^\ell. \tag{7}$$

For every $\lambda > \mu^4 - 1$, we have $\mu^4 / (1+\lambda) < 1$, so the series on the right-hand side of (7) converges and tends to $0$ as $m \to \infty$. Choosing $m = m(\lambda)$ sufficiently large yields a uniform bound $< 1/3$ for all $n > m$, establishing (1) and therefore phase coexistence for all $\lambda > \mu^4 - 1$. Hence
$$\lambda_u \le \mu^4 - 1 = \left(\frac{P}{Q}\right)^4 - 1.$$

### What `run.py` Certifies

`run.py` constructs the entire $K = 35$ automaton ($N = 5{,}914{,}635$ states) from scratch via DFS (zero embedded data), discovers an approximate eigenvector via float32 power iteration, quantizes it to a strictly positive `int32` vector $v \ge 1$, performs monotone exact-integer repair, and runs an independent overflow-checked `int64` audit verifying (5) across all $5{,}914{,}635$ states with
$$P = 15{,}803{,}717, \qquad Q = 10{,}000{,}000 \qquad (\mu = 1.5803717).$$
Finally, `run.py` verifies in exact `fractions.Fraction` arithmetic that
$$\left(\frac{15{,}803{,}717}{10{,}000{,}000}\right)^4 - 1 = 5.23787943\ldots \le \frac{5238}{1000} = 5.238,$$
certifying $\lambda_u \in [2538/1000,\; 5238/1000]$.

---

## 6. References

1. A. Blanca, Y. Chen, D. Galvin, D. Randall, and P. Tetali, *Phase coexistence for the hard-core model on $\mathbb{Z}^2$*, Combin. Probab. Comput. **28** (2019), 1–22, [arXiv:1611.01115](https://arxiv.org/abs/1611.01115).
2. A. Sinclair, P. Srivastava, D. Štefankovič, and Y. Yin, *Spatial mixing and the connective constant: Optimal bounds*, Probab. Theory Relat. Fields **168** (2017), 153–197, [arXiv:1306.0431](https://arxiv.org/abs/1306.0431).
