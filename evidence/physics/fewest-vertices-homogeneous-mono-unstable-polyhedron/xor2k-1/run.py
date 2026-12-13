#!/usr/bin/env python3
"""
Exact integer certificate proving V_U <= 15 for the fewest vertices of a
homogeneous mono-unstable convex polyhedron (improving the known upper bound 18 -> 15):

    7 <= V_U <= 15

Pure Python stdlib, 100% exact integer / rational arithmetic (zero floats).
"""
import json
from fractions import Fraction

# 15 explicit integer vertices in Z^3 (scaled by D = 1000)
VERTICES = (
    (-540, -148, 576),
    (-705, -158, 384),
    (-862, -140, -218),
    (-739, -73, -753),
    (-55, 45, -857),
    (252, 91, -791),
    (471, 118, -667),
    (-342, -132, 706),
    (205, -57, 722),
    (-824, -160, 119),
    (702, 130, 173),
    (-55, -64, 767),
    (625, 137, -509),
    (765, 102, -58),
    (725, 152, -315),
)

# 26 outward-oriented triangular faces forming the exact boundary of conv(VERTICES)
FACES = (
    (3, 4, 13),
    (1, 3, 2),
    (8, 2, 3),
    (8, 3, 13),
    (8, 11, 7),
    (6, 12, 13),
    (10, 1, 11),
    (10, 3, 1),
    (10, 4, 3),
    (10, 8, 13),
    (10, 11, 8),
    (9, 1, 2),
    (9, 7, 1),
    (9, 2, 8),
    (9, 8, 7),
    (0, 7, 11),
    (0, 11, 1),
    (0, 1, 7),
    (5, 13, 4),
    (5, 6, 13),
    (14, 13, 12),
    (14, 10, 13),
    (14, 12, 6),
    (14, 6, 5),
    (14, 4, 10),
    (14, 5, 4),
)


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def cross(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def verify():
    nV = len(VERTICES)
    nF = len(FACES)
    assert nV == 15 and nF == 26

    # 1. Verify closed oriented 2-manifold boundary & Euler characteristic V - E + F = 2
    dir_edges = set()
    undir_edges = set()
    nbs = [set() for _ in range(nV)]
    for a, b, c in FACES:
        assert len({a, b, c}) == 3
        for u, v in ((a, b), (b, c), (c, a)):
            assert (u, v) not in dir_edges, f"Duplicate directed edge {(u, v)}"
            dir_edges.add((u, v))
            undir_edges.add((min(u, v), max(u, v)))
            nbs[u].add(v)
            nbs[v].add(u)
    for u, v in dir_edges:
        assert (v, u) in dir_edges, f"Unmatched boundary edge {(u, v)}"
    nE = len(undir_edges)
    assert nE == 39 and nV - nE + nF == 2

    # 2. Verify strict convexity: every face normal n_k satisfies <n_k, V_w - V_a> < 0 for all w not in face
    #    This simultaneously proves P = conv(VERTICES), all 15 points are extreme vertices,
    #    and all 26 triangles are distinct non-coplanar facets of P.
    normals = []
    for a, b, c in FACES:
        n = cross(sub(VERTICES[b], VERTICES[a]), sub(VERTICES[c], VERTICES[a]))
        assert n != (0, 0, 0)
        rhs = dot(n, VERTICES[a])
        for w in range(nV):
            val = dot(n, VERTICES[w])
            if w in (a, b, c):
                assert val == rhs
            else:
                assert val < rhs, f"Convexity violated at vertex {w}"
        normals.append((n, rhs))

    # 3. Exact volume and homogeneous solid centre of mass G via tetrahedral decomposition from origin
    vol6 = 0
    g_num = [0, 0, 0]
    for a, b, c in FACES:
        v6 = dot(VERTICES[a], cross(VERTICES[b], VERTICES[c]))
        vol6 += v6
        for k in range(3):
            g_num[k] += v6 * (VERTICES[a][k] + VERTICES[b][k] + VERTICES[c][k])
    assert vol6 > 0
    den = 4 * vol6
    G = (Fraction(g_num[0], den), Fraction(g_num[1], den), Fraction(g_num[2], den))

    # Verify G lies strictly in the interior of P
    for n, rhs in normals:
        assert dot(n, G) < rhs

    # 4. Exact unstable equilibrium count (strict local maxima of ||x - G|| on boundary of P)
    #    A vertex v is unstable iff (V_w - V_v) . (V_v - G) < 0 for every adjacent vertex w
    #    (and equivalently for every vertex w != v of the convex polyhedron P).
    #    Scale by den > 0 for pure integer arithmetic: den * (V_v - G) = (den*V_v - g_num).
    unstable_by_nb = []
    unstable_by_all = []
    for vi in range(nV):
        dv_int = tuple(den * VERTICES[vi][k] - g_num[k] for k in range(3))
        nb_ok = True
        all_ok = True
        for w in range(nV):
            if w == vi:
                continue
            val = dot(sub(VERTICES[w], VERTICES[vi]), dv_int)
            assert val != 0, f"Degenerate vertex pair ({vi}, {w})"
            if val > 0:
                all_ok = False
                if w in nbs[vi]:
                    nb_ok = False
        assert nb_ok == all_ok
        if all_ok:
            unstable_by_all.append(vi)
        if nb_ok:
            unstable_by_nb.append(vi)

    assert len(unstable_by_nb) == 1 and unstable_by_nb == unstable_by_all

    # 5. Also verify exact stable face count S, saddle edge count H, nondegeneracy, and S - H + U = 2
    S = 0
    for (a, b, c), (n, rhs) in zip(FACES, normals):
        t = (rhs - dot(n, G)) / dot(n, n)
        p = (G[0] + t * n[0], G[1] + t * n[1], G[2] + t * n[2])
        signs = [dot(cross(n, sub(VERTICES[v], VERTICES[u])), sub(p, VERTICES[u]))
                 for u, v in ((a, b), (b, c), (c, a))]
        assert all(s != 0 for s in signs)
        if all(s > 0 for s in signs):
            S += 1
    H = 0
    for u, v in sorted(undir_edges):
        ev = sub(VERTICES[v], VERTICES[u])
        t = dot(sub(G, VERTICES[u]), ev) / dot(ev, ev)
        assert t != 0 and t != 1
        if 0 < t < 1:
            p = (VERTICES[u][0] + t * ev[0], VERTICES[u][1] + t * ev[1], VERTICES[u][2] + t * ev[2])
            dp = sub(p, G)
            vals = [dot(dp, sub(VERTICES[w], VERTICES[u])) for w in range(nV) if w != u and w != v]
            assert all(x != 0 for x in vals)
            if all(x < 0 for x in vals):
                H += 1
    assert S - H + len(unstable_by_nb) == 2


def main():
    verify()
    print(json.dumps({"interval": ["7", "15"]}))


if __name__ == "__main__":
    main()
