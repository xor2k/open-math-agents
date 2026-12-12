# Certified Enclosure for the Dimer-Singlet Phase Boundary of the Spin-1/2 Shastry-Sutherland Model

## Claim
$$g_d \in \left[\frac{1}{2},\; \frac{88}{125}\right] = [0.5,\; 0.704]$$

The upper endpoint $b = 88/125 = 0.704$ strictly improves upon the published rigorous upper bound $0.7050$ of Löw and Müller-Hartmann (arXiv:cond-mat/0104385, 32-site cluster product state). The lower endpoint $a = 1/2$ is the classic Shastry-Sutherland (1981) triangle decomposition bound.

## Upper Bound Proof ($g_d \le 88/125 = 0.704$)

### 1. Exact Periodic Tiling by $6 \times 6$ Empty-Plaquette Tiles
The Shastry-Sutherland Hamiltonian on $\mathbb{Z}^2$ is
$$H(g) = \sum_{\text{dimers}} \mathbf{S}_i \cdot \mathbf{S}_j + g \sum_{\text{square bonds}} \mathbf{S}_i \cdot \mathbf{S}_j,$$
where diagonal dimers cover every site once with period $2$ in both $x$ and $y$:
- A-dimers: $(2a, 2b) \text{--} (2a+1, 2b+1)$,
- B-dimers: $(2a+2, 2b+1) \text{--} (2a+1, 2b+2)$.

We partition $\mathbb{Z}^2$ into congruent $6 \times 6$ open rectangles ($N = 36$ sites per tile):
$$T_{u,v} = \{(6u + x,\; 6v + y) : x \in \{0,\dots,5\},\; y \in \{1,\dots,6\}\}, \quad (u, v) \in \mathbb{Z}^2.$$
Each tile consists of $3 \times 3 = 9$ complete disjoint empty square plaquettes. Because $6$ is a multiple of the lattice period $2$, every tile $T_{u,v}$ is isomorphic and carries identical bond counts per tile:
- **Internal bonds:** $12$ dimers (weight $1$) and $60$ square bonds (weight $g$),
- **Inter-tile boundary bonds:** $6$ dimers (weight $1$) and $12$ square bonds (weight $g$),
giving $12 + 6 = 18 = N/2$ dimers and $60 + 12 = 72 = 2N$ square bonds per $36$-site tile.

### 2. Explicit Real Integer Matrix Product State (MPS) Variational Witness
We equip every tile $T_{u,v}$ independently with the same explicit real state $|\psi\rangle \in (\mathbb{Z}^2)^{\otimes 36} \subset (\mathbb{C}^2)^{\otimes 36}$, forming the infinite-lattice product state $|\Psi\rangle = \bigotimes_{u,v} |\psi\rangle_{u,v}$ (equivalently on any $6M \times 6M$ torus with $M \ge 2$, taking $M \to \infty$).

The vector $|\psi\rangle$ is encoded compactly as 36 exact `int8` Matrix Product State tensors $A_k^{[s]} \in \mathbb{Z}^{d_k \times d_{k+1}}$ ($s \in \{0, 1\}$, $d_0 = d_{36} = 1$, $\max_k d_k = 128$) embedded directly in `run.py` (`lzma` + `base85`) (plaquette-grouped snake ordering):
$$\langle s_0 \dots s_{35} | \psi \rangle = \prod_{k=0}^{35} A_k^{[s_k]} \in \mathbb{Z}.$$

Because $|\psi\rangle$ is **strictly real** and $S_i^y = \frac{1}{2}\sigma_i^y$ is purely imaginary skew-symmetric, $\langle \psi | S_i^y | \psi \rangle = 0$ identically for every site $i$. Therefore, on every inter-tile bond $(i \in T_{u,v},\; j \in T_{u',v'})$ between distinct tiles:
$$\langle \Psi | \mathbf{S}_i \cdot \mathbf{S}_j | \Psi \rangle = \frac{\langle \psi | S_i^x | \psi \rangle \langle \psi | S_j^x | \psi \rangle + \langle \psi | S_i^z | \psi \rangle \langle \psi | S_j^z | \psi \rangle}{\langle \psi | \psi \rangle^2}.$$
This holds identically for any real vector $|\psi\rangle$ without assuming $SU(2)$ or spin-flip symmetry.

### 3. Zero-Floating-Point-Trust Exact Integer Verification (Multi-Prime CRT)
Set $g = p/q = 88/125$. `run.py` certifies $e_0(p/q) < -3/8$ using **zero floating-point operations**:
1. **Exact integer magnitude bounds:** By submultiplicativity of the Frobenius norm,
   $$0 < Z := \langle \psi | \psi \rangle \le \prod_{k=0}^{35} \left(\|A_k^{[0]}\|_F^2 + \|A_k^{[1]}\|_F^2\right) =: B_Z \in \mathbb{Z}_{>0}.$$
   Since $\|4\mathbf{S}_i\cdot\mathbf{S}_j\|_{\mathrm{op}} = 3$, the scaled integer internal energy $E_{\mathrm{int}} := \langle \psi | 4(q H_{\mathrm{dim}}^{\mathrm{int}} + p H_{\mathrm{sq}}^{\mathrm{int}}) | \psi \rangle$ satisfies $|E_{\mathrm{int}}| \le 3(12q + 60p) B_Z =: M_{\mathrm{bound}}$, and every boundary magnetization $m_{i,\alpha} := \langle \psi | 2 S_i^\alpha | \psi \rangle$ ($\alpha \in \{x, z\}$) satisfies $|m_{i,\alpha}| \le B_Z$.
2. **Overflow-free modular contractions:** `run.py` selects distinct primes $p_r < 2^{24}$ whose product exceeds $2 M_{\mathrm{bound}}$. Every intermediate matrix product in `np.int64` is strictly bounded by $128 \cdot p_r^2 < 2^{55} \ll 2^{63}$, guaranteeing zero integer overflow. Modulo each $p_r$, `run.py` contracts the exact integer MPS norm environments and exact integer sparse MPO for $4(q H_{\mathrm{dim}}^{\mathrm{int}} + p H_{\mathrm{sq}}^{\mathrm{int}})$.
3. **Exact arbitrary-precision reconstruction & Rayleigh-Ritz inequality:** Via the Chinese Remainder Theorem, `run.py` reconstructs the exact Python `int` values of $Z$, $E_{\mathrm{int}}$, and all $20$ boundary site magnetizations $m_{i,x}, m_{i,z}$, forms the exact inter-tile boundary sum
   $$E_{\mathrm{bdry}} = \sum_{(i,j) \in \mathcal{B}_{\mathrm{dim}}} q(m_{i,x} m_{j,x} + m_{i,z} m_{j,z}) + \sum_{(i,j) \in \mathcal{B}_{\mathrm{sq}}} p(m_{i,x} m_{j,x} + m_{i,z} m_{j,z}),$$
   and verifies in exact Python integer arithmetic that $Z > 0$ and
   $$8 (E_{\mathrm{int}} Z + E_{\mathrm{bdry}}) < -3 \cdot (4 q \cdot 36 \cdot Z^2),$$
   which is equivalent to $e_{\mathrm{var}}(88/125) < -3/8$. By the Rayleigh-Ritz variational principle and concavity of $e_0(g)$, $e_0(88/125) < -3/8$ and therefore $g_d \le 88/125 = 0.704$.

## Lower Bound ($g_d \ge 1/2$)
At $g = 1/2$, decomposing $H(1/2)$ into triangles (each consisting of one dimer with weight $1$ and two square bonds with weight $1/2$) gives $H_{\triangle} = \frac{1}{2}(\mathbf{S}_1 + \mathbf{S}_2 + \mathbf{S}_3)^2 - \frac{9}{8} + \frac{1}{2}(\mathbf{S}_1 \cdot \mathbf{S}_2) \succeq -\frac{3}{4}$ on every triangle (Shastry and Sutherland, *Physica B+C* **108**, 1069 (1981)), proving $e_0(1/2) = -3/8$ and $g_d \ge 1/2$.

## Verification
Requires only Python 3 standard library + `numpy`. Running `python3 run.py` performs the complete zero-float CRT verification (~50 s) and outputs:
```json
{"interval": ["1/2", "88/125"]}
```
