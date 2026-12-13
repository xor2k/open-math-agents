# Rigorous Exact-Integer Upper Bound for the Residual Entropy of Cubic Ice ($w \le 76117/50000 = 1.52234$)

## Claim

Let $w = \lim_{n \to \infty} E(D_n)^{1/N_n}$ be the residual-entropy configuration constant (number of Eulerian orientations per oxygen atom) of the ice model on the diamond lattice (cubic ice $I_c$). We certify the exact rational enclosure
$$\frac{3}{2} = 1.5 \;\le\; w \;\le\; \frac{76117}{50000} = 1.52234,$$
using the classical lower bound $w \ge 3/2$ valid for every 4-regular graph (Lieb–Wu / Schrijver 1983) and strictly improving the previous upper bound $w \le 1.52769873835$ (Chen and Ran, arXiv:2608.07613, Oct 2026) by $-0.0053587$ (cutting over $26\%$ of the remaining gap to the Monte Carlo estimate $w \approx 1.507466$).

## Complete Mathematical Proof

### 1. Exact `[001]` 4-Layer Coordinate Representation of the Diamond Lattice

In the conventional cubic diamond crystal of lattice constant $4$ (sublattice $A$: $(0,0,0), (0,2,2), (2,0,2), (2,2,0) \bmod 4$; sublattice $B = A + (1,1,1) \bmod 4$), rotate the horizontal plane by $45^\circ$ via $u = (x + y)/2$, $v = (x - y)/2$. The nearest-neighbor bonds from $A$ to $B$ have vectors $(\pm 1, 0, +1)$ and $(0, \pm 1, -1)$ in $(u, v, z)$. On a periodic box $D(N_u, N_v, L_z)$ with $u \in \mathbb{Z}_{N_u}$, $v \in \mathbb{Z}_{N_v}$ ($N_u, N_v$ even) and $z \in \mathbb{Z}_{4 L_z}$ (total vertices $N = N_u N_v L_z$), the four layers $z \bmod 4$ are:
- $z \equiv 0$: $(u\text{ even}, v\text{ even})$ with two upward bonds to $(u \pm 1, v, z+1)$,
- $z \equiv 1$: $(u\text{ odd}, v\text{ even})$ with two upward bonds to $(u, v \pm 1, z+1)$,
- $z \equiv 2$: $(u\text{ odd}, v\text{ odd})$ with two upward bonds to $(u \pm 1, v, z+1)$,
- $z \equiv 3$: $(u\text{ even}, v\text{ odd})$ with two upward bonds to $(u, v \pm 1, z+1)$.

Orient every bond as a binary variable $b_e \in \{0, 1\}$, where $b_e = 1$ means the proton arrow points upward ($z \to z+1$) and $b_e = 0$ means downward ($z+1 \to z$). Since every vertex has exactly two downward-incident bonds and two upward-incident bonds, the 2-in, 2-out ice rule at vertex $a$ holds if and only if
$$\sum_{e \text{ below } a} b_e \;=\; \sum_{e \text{ above } a} b_e \;\in\; \{0, 1, 2\}.$$
Hence, between layers, each vertex $a$ at layer $z$ communicates with layers above and below **only** through its single incoming upward-flux trit $n(a) = \sum_{e \text{ below } a} b_e \in \{0, 1, 2\}$.

### 2. Elementary Schur Trace Bound for Iterated 1D Slab Doubling

**Lemma (Cyclic Schur–Frobenius inequality).** *For every finite real matrix $K$ and every integer $M \ge 2$,*
$$|\operatorname{Tr}(K^M)| \;\le\; \|K\|_F^M \;=\; \left(\sum_{a, b} K_{a, b}^2\right)^{M/2}.$$
*Proof.* Let $K = U T U^*$ be a Schur upper-triangularization with eigenvalues $\lambda_i = T_{ii}$. Then
$$|\operatorname{Tr}(K^M)| = \left|\sum_i \lambda_i^M\right| \le \sum_i |\lambda_i|^M \le \left(\sum_i |\lambda_i|^2\right)^{M/2} \le \left(\sum_{i, j} |T_{ij}|^2\right)^{M/2} = \|K\|_F^M. \qquad \square$$

Fix an even slab width $W = 4$, and take $N_u = M_x W$, $N_v = M_y W$ with $M_x, M_y \ge 2$ and any $L_z \ge 1$ ($N = 16 M_x M_y L_z$ atoms):

1. **Doubling along $u$ ($X$-axis).** Partition $D(4 M_x, 4 M_y, L_z)$ into $M_x$ disjoint translates $S_0, \dots, S_{M_x-1}$ of the width-$4$ slab $u \in \{0, 1, 2, 3\}$ (periodic in $v$ and $z$). Every bond crossing a cut plane $u = 4k - \tfrac{1}{2}$ connects $S_{k-1}$ to $S_k$. Letting $K_X(\sigma_L, \sigma_R)$ denote the number of valid ice configurations inside one slab conditioned on the binary orientations $(\sigma_L, \sigma_R)$ of the bonds crossing $u = -\tfrac{1}{2}$ and $u = \tfrac{7}{2}$, we have $E(D(4 M_x, 4 M_y, L_z)) = \operatorname{Tr}(K_X^{M_x})$. By the Lemma,
   $$E(D(4 M_x, 4 M_y, L_z)) \;\le\; \left(\sum_{\sigma_L, \sigma_R} K_X(\sigma_L, \sigma_R)^2\right)^{M_x / 2} = E\bigl(D_X^{(2)}\bigr)^{M_x / 2},$$
   where $D_X^{(2)}$ is the 2-replica $X$-slab consisting of two copies ($r_x \in \{0, 1\}$) of the width-$4$ slab constrained to carry identical arrow orientations on their left boundary bonds ($u = -\tfrac{1}{2}$) and right boundary bonds ($u = \tfrac{7}{2}$).

2. **Doubling along $v$ ($Y$-axis).** Every $X$-bond (internal or tied boundary) of $D_X^{(2)}$ sits at a fixed integer $v$. Partition $D_X^{(2)}$ along $v$ into $M_y$ disjoint translates $P_0, \dots, P_{M_y-1}$ of the width-$4$ prism $v \in \{0, 1, 2, 3\}$. Letting $K_Y(\tau_B, \tau_T)$ denote the number of valid configurations inside one prism of $D_X^{(2)}$ conditioned on the $Y$-bonds crossing $v = -\tfrac{1}{2}$ and $v = \tfrac{7}{2}$ (across both $r_x \in \{0, 1\}$), we have $E(D_X^{(2)}) = \operatorname{Tr}(K_Y^{M_y})$. Applying the Lemma a second time gives
   $$E(D_X^{(2)}) \;\le\; \left(\sum_{\tau_B, \tau_T} K_Y(\tau_B, \tau_T)^2\right)^{M_y / 2} = E\bigl(D_{XY}^{(4)}\bigr)^{M_y / 2},$$
   where $D_{XY}^{(4)}$ is the 4-replica prism ($r_x, r_y \in \{0, 1\}$, $u, v \in \{0, 1, 2, 3\}$, $z \in \mathbb{Z}_{4 L_z}$) containing $64 L_z$ vertices ($16$ vertices per layer $z$, with $X$-boundary bonds tied between $r_x = 0, 1$ at fixed $r_y$, and $Y$-boundary bonds tied between $r_y = 0, 1$ at fixed $r_x$).

3. **Exact 4-layer transfer operator $T_4$.** Between $z = 0 \to 1$, the 16 atoms per layer decouple into four independent 2-replica width-$4$ 1D chains along $u$ (one for each $(r_y, v) \in \{0,1\} \times \{0,2\}$), each governed by the exact $81 \times 81$ nonnegative integer matrix $M_{01}$. Between $z = 1 \to 2$, the 16 atoms decouple into four independent 2-replica width-$4$ 1D chains along $v$ governed by the same $M_{01}$. Between $z = 2 \to 3$ and $z = 3 \to 4$, the shifted parity layers are governed by $M_{23} = M_{01}^\top$ along $u$ and $v$, respectively. Hence
   $$E\bigl(D_{XY}^{(4)}\bigr) \;=\; \operatorname{Tr}(T_4^{L_z}), \qquad T_4 = L_4 L_3 L_2 L_1,$$
   where $L_1 = X(M_{01})$, $L_2 = Y(M_{01})$, $L_3 = X(M_{23})$, $L_4 = Y(M_{23})$ act on $\mathbb{R}^{3^{16}}$ ($3^{16} = 43\,046\,721$ states).

4. **Collatz–Wielandt upper bound.** Suppose there exist strictly positive vectors $v_0, v_1, v_2, v_3 \in \mathbb{Z}_{>0}^{3^{16}}$ (in particular $v_0 \ge 1$ entrywise) and a positive rational $q = P/Q$ satisfying
   $$L_1 v_0 \le q v_1, \quad L_2 v_1 \le q v_2, \quad L_3 v_2 \le q v_3, \quad L_4 v_3 \le q v_0$$
   entrywise. Since every $L_k$ has nonnegative entries, $T_4 v_0 \le q^4 v_0$, and by induction $T_4^{L_z} v_0 \le q^{4 L_z} v_0$ for all $L_z \ge 1$. For every state $s$, $(T_4^{L_z})_{s,s} v_0(s) \le (T_4^{L_z} v_0)(s) \le q^{4 L_z} v_0(s)$, so $(T_4^{L_z})_{s,s} \le q^{4 L_z}$ and thus $\operatorname{Tr}(T_4^{L_z}) \le 3^{16} q^{4 L_z}$. Combining steps 1–4 gives, for all $M_x, M_y \ge 2$ and $L_z \ge 1$:
   $$E(D(4 M_x, 4 M_y, L_z))^{\frac{1}{16 M_x M_y L_z}} \;\le\; \left(3^{16} q^{4 L_z}\right)^{\frac{1}{64 L_z}} \;=\; 3^{\frac{1}{4 L_z}}\, q^{1/16}.$$
   Letting $M_x, M_y, L_z \to \infty$ yields the unconditional rigorous bound
   $$w \;\le\; q^{1/16} \;=\; \left(\frac{P}{Q}\right)^{1/16}.$$

## Exact Error-Free Integer Verification (`run.py`)

`run.py` has zero embedded data and performs two cleanly separated stages:
1. **Untrusted discovery:** Constructs the exact $81 \times 81$ integer matrices $M_{01}$ and $M_{23} = M_{01}^\top$ directly from the 2-replica width-$4$ bond enumeration, runs 8 `float32` power iterations of $T_4$ to find an approximate Perron vector, and rounds it to a strictly positive `int32` vector $v_0 \ge 1$ (`SCALE = 10^8`).
2. **Exact zero-float `int64` certification:** Fixes $P/Q = 8321211 / 10000$ and verifies in exact `fractions.Fraction` arithmetic that $(P/Q)^4 \le (76117/50000)^{64}$. Using sparse exact `int64` arithmetic with explicit overflow assertions before every single axis multiplication (and before every `Q`/`P` scaling), `run.py` computes $v_1 = \lceil Q (L_1 v_0) / P \rceil$, $v_2 = \lceil Q (L_2 v_1) / P \rceil$, $v_3 = \lceil Q (L_3 v_2) / P \rceil$ (guaranteeing $L_k v_{k-1} \le (P/Q) v_k$ with zero rounding error) and certifies $Q (L_4 v_3) \le P v_0$ across all $43\,046\,721$ states (performing monotone upward exact-integer repair on any failing entries until `n_fail == 0`). Upon passing, it prints `{"interval": ["3/2", "76117/50000"]}`.

## Running

```bash
python3 run.py
```
