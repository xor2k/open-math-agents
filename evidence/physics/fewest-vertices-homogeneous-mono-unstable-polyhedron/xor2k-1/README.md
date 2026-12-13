# Explicit 15-Vertex Homogeneous Mono-Unstable Convex Polyhedron ($7 \le V_U \le 15$)

## Claim

Let $V_U$ be the minimum number of vertices of a homogeneous (uniform-density) convex polyhedron in $\mathbb{R}^3$ having exactly one unstable equilibrium (strict local maximum of $x \mapsto \|x - G\|$ on $\partial P$, where $G$ is the solid centre of mass). We certify
$$7 \le V_U \le 15,$$
improving the previously published upper bound $V_U \le 18$ (Bozóki, Domokos, Papp, and Regős, arXiv:2401.17906) by three vertices.

- **Lower bound ($V_U \ge 7$):** Established by Bozóki, Domokos, Papp, and Regős (2024, arXiv:2401.17906), who proved that no homogeneous convex polyhedron with at most $6$ vertices is mono-unstable.
- **Upper bound ($V_U \le 15$):** Certified by an explicit convex simplicial polyhedron $P \subset \mathbb{R}^3$ with $15$ integer vertices (`VERTICES` in `run.py`, coordinates in $\mathbb{Z}^3$) and $26$ triangular facets (`FACES`), verified in exact integer and rational arithmetic (`0.025 s`, zero floating-point operations).

## Exact Verification Procedure (`run.py`)

`run.py` performs the following checks strictly in exact Python `int` and `fractions.Fraction` arithmetic:

1. **Closed oriented 2-manifold boundary:** Verifies that the $26$ triangles in `FACES` define $39$ undirected edges, every directed edge $(u,v)$ appears once with its opposite $(v,u)$ appearing once, and $V - E + F = 15 - 39 + 26 = 2$.
2. **Strict convexity and extreme vertices:** For every oriented triangle $(a,b,c) \in \text{FACES}$, computes the exact integer outward normal $n = (V_b - V_a) \times (V_c - V_a) \ne 0$ and verifies
   $$\langle n,\, V_w \rangle = \langle n,\, V_a \rangle \quad (w \in \{a,b,c\}), \qquad \langle n,\, V_w \rangle < \langle n,\, V_a \rangle \quad (w \notin \{a,b,c\}).$$
   This simultaneously certifies that $P = \operatorname{conv}(\text{VERTICES})$, that all $15$ points are strictly extreme vertices of $P$, and that all $26$ triangles are distinct non-coplanar facets of $P$.
3. **Exact solid centre of mass $G$:** Computes the signed volume $6\,\mathrm{Vol}(P) = \sum_{(a,b,c)} \langle V_a, V_b \times V_c \rangle > 0$ and exact rational centroid
   $$G = \frac{\sum_{(a,b,c)} \langle V_a, V_b \times V_c \rangle (V_a + V_b + V_c)}{4 \cdot 6\,\mathrm{Vol}(P)} \in \mathbb{Q}^3$$
   via tetrahedral decomposition from the origin, and confirms $\langle n, G \rangle < \langle n, V_a \rangle$ for every facet (so $G \in \operatorname{int}(P)$).
4. **Exact unstable equilibrium count ($U = 1$) and nondegeneracy:** For every vertex $v \in \{0,\dots,14\}$ and every $w \ne v$, evaluates the exact integer inner product $\langle V_w - V_v,\, \mathrm{den}\cdot(V_v - G) \rangle$ (where $\mathrm{den} = 24\,\mathrm{Vol}(P) > 0$), confirms it is never zero, and verifies that **exactly one** vertex ($v^* = 3$) satisfies $\langle V_w - V_{v^*},\, V_{v^*} - G \rangle < 0$ for all $w \ne v^*$ (and equivalently for all neighbours $w \in N(v^*)$).
5. **Full equilibrium cross-check:** Also computes the exact number of stable faces ($S = 2$) and saddle edges ($H = 1$) in `Fraction` arithmetic, confirms nondegeneracy across all faces, edges, and vertices, and verifies the Poincaré–Hopf relation $S - H + U = 2 - 1 + 1 = 2$.

## Running

```bash
python3 run.py
```

Outputs `{"interval": ["7", "15"]}` in `< 0.05 s` using only the Python standard library.
