#!/usr/bin/env python3
"""
Rigorous computer-assisted proof that the classical Henon map
H(x, y) = (1 + y - (7/5) x^2, (3/10) x)
has NO attracting periodic orbit (sink) of period p <= 33 in Henon's
trapping quadrilateral Q, certifying theta = 1/p* in [0, 1/34].

Self-contained verified interval arithmetic (stdlib + numpy only; zero libm
transcendentals: only +, -, *, sqrt with IEEE-754 outward rounding via np.nextafter).
"""
import json
import sys
import time
import numpy as np

N_MAX = 33
K_GRAM = 18


def dn(x):
    return np.nextafter(x, -np.inf)


def up(x):
    return np.nextafter(x, np.inf)


# Rigorous outward enclosures of exact rational parameters:
# a = 7/5, b = 3/10, 2a = 14/5, 1/a = 5/7, 1/b = 10/3
A_LO, A_HI = float(dn(7.0 / 5.0)), float(up(7.0 / 5.0))
B_LO, B_HI = float(dn(3.0 / 10.0)), float(up(3.0 / 10.0))
A2_LO, A2_HI = float(dn(14.0 / 5.0)), float(up(14.0 / 5.0))
INVA_LO, INVA_HI = float(dn(5.0 / 7.0)), float(up(5.0 / 7.0))
INVB_LO, INVB_HI = float(dn(10.0 / 3.0)), float(up(10.0 / 3.0))

# Outer enclosure of x-projection of Q = conv{(-1.33,0.42),(1.32,0.133),(1.245,-0.14),(-1.06,-0.5)}
XMIN = float(dn(-133.0 / 100.0))
XMAX = float(up(132.0 / 100.0))


def iv_mul(al, ah, bl, bh):
    p1 = al * bl
    p2 = al * bh
    p3 = ah * bl
    p4 = ah * bh
    return dn(np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))), up(np.maximum(np.maximum(p1, p2), np.maximum(p3, p4)))


def iv_sqr(al, ah):
    lo = np.where((al <= 0.0) & (ah >= 0.0), 0.0, dn(np.minimum(al * al, ah * ah)))
    hi = up(np.maximum(al * al, ah * ah))
    return lo, hi


def contract_open_rigorous(lo, hi, signs, n_iter=6):
    M, L = lo.shape
    alive = np.ones(M, dtype=bool)
    for _ in range(n_iter):
        for j in range(1, L - 1):
            bx_l, bx_h = iv_mul(B_LO, B_HI, lo[:, j - 1], hi[:, j - 1])
            num_l = dn(dn(1.0 + bx_l) - hi[:, j + 1])
            num_h = up(up(1.0 + bx_h) - lo[:, j + 1])
            r_l, r_h = iv_mul(INVA_LO, INVA_HI, num_l, num_h)
            alive &= (r_h >= 0.0)
            sq_l = np.where(r_l <= 0.0, 0.0, dn(np.sqrt(np.maximum(0.0, r_l))))
            sq_h = up(np.sqrt(np.maximum(0.0, r_h)))
            pos = signs[:, j] > 0
            n_lo = np.where(pos, sq_l, -sq_h)
            n_hi = np.where(pos, sq_h, -sq_l)
            lo[:, j] = np.maximum(lo[:, j], n_lo)
            hi[:, j] = np.minimum(hi[:, j], n_hi)
            alive &= (lo[:, j] <= hi[:, j])

            x2_l, x2_h = iv_sqr(lo[:, j], hi[:, j])
            ax2_l, ax2_h = iv_mul(A_LO, A_HI, x2_l, x2_h)
            lo[:, j + 1] = np.maximum(lo[:, j + 1], dn(dn(1.0 + bx_l) - ax2_h))
            hi[:, j + 1] = np.minimum(hi[:, j + 1], up(up(1.0 + bx_h) - ax2_l))
            alive &= (lo[:, j + 1] <= hi[:, j + 1])

            t_l = dn(dn(lo[:, j + 1] - 1.0) + ax2_l)
            t_h = up(up(hi[:, j + 1] - 1.0) + ax2_h)
            b_l, b_h = iv_mul(INVB_LO, INVB_HI, t_l, t_h)
            lo[:, j - 1] = np.maximum(lo[:, j - 1], b_l)
            hi[:, j - 1] = np.minimum(hi[:, j - 1], b_h)
            alive &= (lo[:, j - 1] <= hi[:, j - 1])
    return alive


def contract_cyclic_gs(lo, hi, signs, n_iter=10):
    """Exact outward-rounded Gauss-Seidel cyclic contraction with live dead-row pruning."""
    p = lo.shape[1]
    for it in range(n_iter):
        if len(lo) == 0:
            return lo, hi, signs
        alive = np.ones(len(lo), dtype=bool)
        max_chg = 0.0
        for j in range(p):
            jm = (j - 1) % p
            jp = (j + 1) % p
            bx_l, bx_h = iv_mul(B_LO, B_HI, lo[:, jm], hi[:, jm])
            num_l = dn(dn(1.0 + bx_l) - hi[:, jp])
            num_h = up(up(1.0 + bx_h) - lo[:, jp])
            r_l, r_h = iv_mul(INVA_LO, INVA_HI, num_l, num_h)
            alive &= (r_h >= 0.0)
            sq_l = np.where(r_l <= 0.0, 0.0, dn(np.sqrt(np.maximum(0.0, r_l))))
            sq_h = up(np.sqrt(np.maximum(0.0, r_h)))
            pos = signs[:, j] > 0
            n_lo = np.where(pos, sq_l, -sq_h)
            n_hi = np.where(pos, sq_h, -sq_l)
            new_l = np.maximum(lo[:, j], n_lo)
            new_h = np.minimum(hi[:, j], n_hi)
            if it >= 2:
                chg = float(np.max(np.maximum(new_l - lo[:, j], hi[:, j] - new_h)))
                if chg > max_chg:
                    max_chg = chg
            lo[:, j] = new_l
            hi[:, j] = new_h
            alive &= (new_l <= new_h)

            x2_l, x2_h = iv_sqr(new_l, new_h)
            ax2_l, ax2_h = iv_mul(A_LO, A_HI, x2_l, x2_h)
            lo[:, jp] = np.maximum(lo[:, jp], dn(dn(1.0 + bx_l) - ax2_h))
            hi[:, jp] = np.minimum(hi[:, jp], up(up(1.0 + bx_h) - ax2_l))
            alive &= (lo[:, jp] <= hi[:, jp])
        if not np.all(alive):
            lo = lo[alive]
            hi = hi[alive]
            signs = signs[alive]
        if it >= 2 and max_chg < 1e-12:
            break
    return lo, hi, signs


def trace_not_sink_mask(lo, hi):
    """Return bool mask certifying |tr(DH^p)| > 1 + (3/10)^p >= 1 + det(DH^p)."""
    M, p = lo.shape
    m00_l = np.ones(M)
    m00_h = np.ones(M)
    m01_l = np.zeros(M)
    m01_h = np.zeros(M)
    m10_l = np.zeros(M)
    m10_h = np.zeros(M)
    m11_l = np.ones(M)
    m11_h = np.ones(M)
    for k in range(p):
        c_l, c_h = iv_mul(-A2_HI, -A2_LO, lo[:, k], hi[:, k])
        p00_l, p00_h = iv_mul(c_l, c_h, m00_l, m00_h)
        p01_l, p01_h = iv_mul(c_l, c_h, m01_l, m01_h)
        n00_l = dn(p00_l + m10_l)
        n00_h = up(p00_h + m10_h)
        n01_l = dn(p01_l + m11_l)
        n01_h = up(p01_h + m11_h)
        n10_l, n10_h = iv_mul(B_LO, B_HI, m00_l, m00_h)
        n11_l, n11_h = iv_mul(B_LO, B_HI, m01_l, m01_h)
        m00_l, m00_h, m01_l, m01_h = n00_l, n00_h, n01_l, n01_h
        m10_l, m10_h, m11_l, m11_h = n10_l, n10_h, n11_l, n11_h
    tr_l = dn(m00_l + m11_l)
    tr_h = up(m00_h + m11_h)
    bp = 1.0
    for _ in range(p):
        bp = float(up(bp * B_HI))
    thresh = float(up(1.0 + bp))
    return (tr_l > thresh) | (tr_h < -thresh)


def verify_chunk(signs_batch):
    M, p = signs_batch.shape
    lo = np.where(signs_batch > 0, 0.0, XMIN)
    hi = np.where(signs_batch > 0, XMAX, 0.0)
    # First quick 4-sweep pass eliminates most empty & already-hyperbolic boxes fast!
    lo, hi, s = contract_cyclic_gs(lo, hi, signs_batch, n_iter=5)
    if len(lo) == 0:
        return 0, 0
    ok = trace_not_sink_mask(lo, hi)
    n_cert = int(np.sum(ok))
    rem = ~ok
    lo, hi, s = lo[rem], hi[rem], s[rem]
    if len(lo) > 0:
        # Second deeper contraction pass on remaining boxes before bisecting
        lo, hi, s = contract_cyclic_gs(lo, hi, s, n_iter=12)
        if len(lo) > 0:
            ok = trace_not_sink_mask(lo, hi)
            n_cert += int(np.sum(ok))
            rem = ~ok
            lo, hi, s = lo[rem], hi[rem], s[rem]
    splits = 0
    while len(lo) > 0:
        splits += len(lo)
        assert splits < 1500000, f"Too many splits at p={p}, rem={len(lo)}"
        widths = hi - lo
        j_max = np.argmax(widths, axis=1)
        idx_r = np.arange(len(lo))
        mid = 0.5 * (lo[idx_r, j_max] + hi[idx_r, j_max])
        lo1 = lo.copy()
        hi1 = hi.copy()
        lo2 = lo.copy()
        hi2 = hi.copy()
        hi1[idx_r, j_max] = mid
        lo2[idx_r, j_max] = mid
        lo = np.concatenate([lo1, lo2], axis=0)
        hi = np.concatenate([hi1, hi2], axis=0)
        s = np.concatenate([s, s], axis=0)
        lo, hi, s = contract_cyclic_gs(lo, hi, s, n_iter=8)
        if len(lo) == 0:
            break
        ok = trace_not_sink_mask(lo, hi)
        n_cert += int(np.sum(ok))
        rem = ~ok
        lo, hi, s = lo[rem], hi[rem], s[rem]
    return n_cert, splits


def main():
    t0 = time.time()
    K = K_GRAM
    signs = np.array([[-1, -1], [-1, 1], [1, -1], [1, 1]], dtype=np.int8)
    lo = np.where(signs > 0, 0.0, XMIN)
    hi = np.where(signs > 0, XMAX, 0.0)
    for L in range(3, K + 1):
        M = len(signs)
        s_new = np.empty((2 * M, L), dtype=np.int8)
        s_new[:M, :-1] = signs
        s_new[:M, -1] = -1
        s_new[M:, :-1] = signs
        s_new[M:, -1] = 1
        lo_new = np.empty((2 * M, L), dtype=np.float64)
        hi_new = np.empty((2 * M, L), dtype=np.float64)
        lo_new[:M, :-1] = lo
        lo_new[:M, -1] = XMIN
        hi_new[:M, :-1] = hi
        hi_new[:M, -1] = 0.0
        lo_new[M:, :-1] = lo
        lo_new[M:, -1] = 0.0
        hi_new[M:, :-1] = hi
        hi_new[M:, -1] = XMAX
        alive = contract_open_rigorous(lo_new, hi_new, s_new, n_iter=6)
        signs = s_new[alive]
        lo = lo_new[alive]
        hi = hi_new[alive]

    bits = (signs > 0).astype(np.uint32)
    codes = np.zeros(len(signs), dtype=np.uint32)
    for j in range(K):
        codes = (codes << 1) | bits[:, j]
    valid_K = np.zeros(1 << K, dtype=np.bool_)
    valid_K[codes] = True

    mask_K = (1 << K) - 1
    valid_pref = [None] * (K + 1)
    valid_pref[K] = valid_K
    for L in range(K - 1, 0, -1):
        vp = valid_pref[L + 1]
        valid_pref[L] = vp[0::2] | vp[1::2]

    print(f"Built K={K} admissible language ({int(np.sum(valid_K))} valid words) in {time.time()-t0:.2f}s",
          file=sys.stderr, flush=True)

    def gen_valid_necklaces(p):
        out = []
        a = [0] * (p + 1)
        vp = valid_pref
        vK = valid_K

        def rec(t, period, cur_bits):
            if t > p:
                if p % period == 0:
                    if p >= K:
                        b = cur_bits
                        for idx in range(1, K):
                            b = ((b << 1) | a[idx]) & mask_K
                            if not vK[b]:
                                return
                    else:
                        w = a[1:]
                        rep = w * ((K // p) + 2)
                        b = 0
                        for idx in range(K):
                            b = (b << 1) | rep[idx]
                        if not vK[b]:
                            return
                        for idx in range(1, p):
                            b = ((b << 1) | rep[idx + K - 1]) & mask_K
                            if not vK[b]:
                                return
                    out.append(a[1:])
                return
            b0 = a[t - period]
            nb = ((cur_bits << 1) | b0) & mask_K
            if vK[nb] if t >= K else vp[t][nb]:
                a[t] = b0
                rec(t + 1, period, nb)
            if b0 == 0:
                nb1 = ((cur_bits << 1) | 1) & mask_K
                if vK[nb1] if t >= K else vp[t][nb1]:
                    a[t] = 1
                    rec(t + 1, t, nb1)

        rec(1, 1, 0)
        return out

    tot_necks = 0
    tot_boxes = 0
    tot_splits = 0
    for p in range(1, N_MAX + 1):
        tp = time.time()
        necks = gen_valid_necklaces(p)
        if not necks:
            print(f"p={p:2d}: 0 candidate necklaces ({time.time()-tp:.2f}s)", file=sys.stderr, flush=True)
            continue
        arr = np.where(np.array(necks, dtype=np.int8) > 0, 1, -1).astype(np.int8)
        oc = 0
        sp = 0
        for st in range(0, len(arr), 15000):
            c_oc, c_sp = verify_chunk(arr[st : st + 15000])
            oc += c_oc
            sp += c_sp
        tot_necks += len(necks)
        tot_boxes += oc
        tot_splits += sp
        print(f"p={p:2d}: necks={len(necks):6d} | cert_boxes={oc:6d} | splits={sp:6d} | {time.time()-tp:.2f}s (tot {time.time()-t0:.1f}s)",
              file=sys.stderr, flush=True)

    print(f"\nCERTIFIED: NO ATTRACTING PERIODIC ORBIT OF PERIOD <= {N_MAX} IN Q!", file=sys.stderr)
    print(f"  Total necklaces={tot_necks}, certified non-sink boxes={tot_boxes}, splits={tot_splits}, runtime={time.time()-t0:.2f}s",
          file=sys.stderr)
    print(json.dumps({"interval": ["0", f"1/{N_MAX + 1}"]}))


if __name__ == "__main__":
    main()
