"""Standalone Frankl Union-Closed Conjecture Record Solver & Zero-Float Rational Verifier.

Strictly beats Asaka Astronage's 38.50905% (770181/2000000, Dec 4 2026) world record
via free peel threshold optimization (z = 31/100), correlation cap optimization (rho = 49/100),
mesh-error focused grid refinement (N = 134), and two-stage S=20 -> S=122 Dantzig-Wolfe
column generation with a 100% zero-float fractions.Fraction / int certificate verifier.

Usage:
  Solve + save cert + verify:
    python astronage_record_breaker.py --num 38513 --den 100000 --stages 122 --out astronage_record_breaker_cert.json.gz
  Independent pure-stdlib zero-float verification of saved certificate:
    python astronage_record_breaker.py --verify-only astronage_record_breaker_cert.json.gz
"""
import argparse
import gc
import gzip
import hashlib
import json
import os
import sys
import time
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt, lcm

# Outward-rounded 150-bit fixed-point binary entropy & logarithm engine (zero floats!)
P_BITS = 150
ONE = 1 << P_BITS

UNIT_X = 10**8
UNIT_K = 10**9
FE_PHASE = 10**14
AFF_SCALE = 10**10
MESH_SCALE = 10**11
SCALE = 10**11


def _atanh_fixed(Z: int, up: bool) -> int:
    NT = 50
    z2 = (Z * Z + (ONE - 1 if up else 0)) >> P_BITS
    pw = Z
    s = 0
    for j in range(NT):
        t = pw // (2 * j + 1) if not up else -((-pw) // (2 * j + 1))
        s += t
        pw = (pw * z2 + (ONE - 1 if up else 0)) >> P_BITS
    if up:
        tail = -((-ONE * 9) // (8 * (2 * NT + 1) * (3 ** (2 * NT + 1)))) + 2 * NT + 2
        s += tail
    return s


def _ln_m(m: F):
    z = (m - 1) / (m + 1)
    zlo = (z.numerator * ONE) // z.denominator
    zhi = -((-z.numerator * ONE) // z.denominator)
    return 2 * _atanh_fixed(zlo, False), 2 * _atanh_fixed(zhi, True)


LN2 = (2 * _atanh_fixed(ONE // 3, False), 2 * _atanh_fixed(-((-ONE) // 3), True))
assert 0 < LN2[0] < LN2[1] and F(LN2[1], ONE) < F("0.693148")


@lru_cache(maxsize=None)
def ln_bounds(y: F):
    y = F(y)
    assert y > 0
    k = y.numerator.bit_length() - y.denominator.bit_length()
    m = y / (F(2) ** k)
    while m >= 2:
        m /= 2
        k += 1
    while m < 1:
        m *= 2
        k -= 1
    lo, hi = _ln_m(m)
    if k >= 0:
        lo += k * LN2[0]
        hi += k * LN2[1]
    else:
        lo += k * LN2[1]
        hi += k * LN2[0]
    return F(lo, ONE), F(hi, ONE)


@lru_cache(maxsize=None)
def hb(x: F):
    x = F(x)
    assert 0 <= x <= 1
    if x == 0 or x == 1:
        return F(0), F(0)
    a = ln_bounds(x)
    b = ln_bounds(1 - x)
    lo = -x * a[1] - (1 - x) * b[1]
    hi = -x * a[0] - (1 - x) * b[0]
    return max(lo, F(0)), hi


def hlo(x: F) -> F:
    return hb(x)[0]


def Lrho_exact(rho: F, s0: F, w: F) -> F:
    M, C, a, b = F(203, 100), F(246, 100), F(115, 1000), F(37, 100)
    beta = max(F(0), s0 - C * w)
    assert s0 > C * w
    t = min(1 / (M * w), 4 * beta * M / rho)
    K = 1 + 2 * t * beta / M - (t * t * rho) / (4 * M * M)
    r = F(isqrt((K * 10**18).__floor__()), 10**9)
    assert r > 0 and r * r <= K
    return 1 / ((a / r + b) ** 2)


def isqrt_ceil_scaled(frac: F, scale: int) -> int:
    num = frac.numerator * (scale * scale)
    den = frac.denominator
    q = (num + den - 1) // den
    r = isqrt(q)
    if r * r < q:
        r += 1
    return r


def integer_envelope(grid_int, values):
    vertices = []
    for i, yi in enumerate(values):
        while len(vertices) > 1:
            a, b = vertices[-2:]
            if (values[b] - values[a]) * (grid_int[i] - grid_int[b]) < (yi - values[b]) * (grid_int[b] - grid_int[a]):
                break
            vertices.pop()
        vertices.append(i)
    out = list(values)
    for a, b in zip(vertices, vertices[1:]):
        for i in range(a + 1, b):
            out[i] = values[a] + (values[b] - values[a]) * (grid_int[i] - grid_int[a]) // (grid_int[b] - grid_int[a])
    return out


def integer_correction(grid_int, values, alternatives, sharp=True):
    faces = [integer_envelope(grid_int, [b - a for b, a in zip(alt, values)]) for alt in alternatives]
    faces.append([0] * len(grid_int))
    best = [max(range(len(faces)), key=lambda j: faces[j][i]) for i in range(len(grid_int))]
    top = [faces[j][i] for i, j in enumerate(best)]
    error = [0] * len(grid_int)
    for i, (a, b) in enumerate(zip(best, best[1:])):
        if a != b:
            left = top[i] - faces[b][i]
            right = top[i + 1] - faces[a][i + 1]
            gap = min(left, right)
            if sharp and left + right:
                gap = (left * right + left + right - 1) // (left + right)
            error[i] = max(error[i], gap)
            error[i + 1] = max(error[i + 1], gap)
    return [v - e for v, e in zip(top, error)]


def verify_scalar_exact(x_rat, amp_rat, vol_rat: F, f_int, pairs, fe_scale: int, hlo_cache: dict):
    PANELS = 8192
    HEIGHT = 1 << 85
    nodes = [(HEIGHT * hlo(F(i, PANELS))).__floor__() for i in range(PANELS + 1)]
    grid_den = lcm(*(v.denominator for v in x_rat))
    amp_den = lcm(*(v.denominator for v in amp_rat))
    den = lcm(grid_den**2, vol_rat.denominator * amp_den**2)
    xx = [int(v * grid_den) for v in x_rat]
    aa = [int(v * amp_den) for v in amp_rat]
    pscale = den // (grid_den**2)
    ascale = vol_rat.numerator * (den // (vol_rat.denominator * amp_den**2))
    factor = fe_scale**2
    rhs_scale = den * HEIGHT
    for i, j in pairs:
        num = xx[i] * xx[j] * pscale + aa[i] * aa[j] * ascale
        assert 0 <= num <= den
        k, left = divmod(PANELS * num, den)
        height = den * nodes[k]
        if left:
            height += left * (nodes[k + 1] - nodes[k])
        if height * factor < f_int[i] * f_int[j] * rhs_scale:
            q_val = F(num, den)
            if q_val not in hlo_cache:
                hlo_cache[q_val] = hlo(q_val)
            assert F(f_int[i] * f_int[j], factor) <= hlo_cache[q_val], ("scalar phase fail", i, j)


def check_gram_kernel_exact(x_rat, ker_dict, pairs, hlo_cache):
    N = len(x_rat)
    rho = F(ker_dict["rho_num"], ker_dict["rho_den"])
    u_int = ker_dict["u"]
    v_int = ker_dict["v"]
    w_int = ker_dict["w"]
    c_int = ker_dict["c"]
    u_rat = [[F(t, UNIT_K) for t in r] for r in u_int]
    has_u = any(any(t != 0 for t in r) for r in u_int)
    for i in range(N):
        assert sum(r[i] ** 2 for r in u_rat) <= rho * x_rat[i] * (1 - x_rat[i])
    UK2 = 2 * UNIT_K * UNIT_K
    Sk = []
    for i, j in pairs:
        q = x_rat[i] * x_rat[j] + (sum(r[i] * r[j] for r in u_rat) if has_u else 0)
        assert 0 <= q <= min(x_rat[i], x_rat[j]) and 1 - x_rat[i] - x_rat[j] + q >= 0
        if q not in hlo_cache:
            hlo_cache[q] = hlo(q)
        g = F(c_int[i] + c_int[j], UNIT_K) - F(sum((r[i] - r[j]) ** 2 for r in v_int), UK2)
        pl = F(sum((r[i] - r[j]) ** 2 for r in w_int), UK2)
        assert g + pl <= hlo_cache[q], ("kernel fail", i, j)
        Sk.append(g + (1 - rho) * pl)
    return Sk


def make_clock_lens(S: int):
    if S == 5:
        return [4] * 3 + [2] * 1 + [1] * 1
    if S == 20:
        return [4] * 15 + [2] * 2 + [1] * 3
    if S == 122:
        return [16] * 92 + [8] * 2 + [4] * 4 + [2] * 8 + [1] * 16
    if S == 244:
        return [16] * 184 + [8] * 4 + [4] * 8 + [2] * 16 + [1] * 32
    raise ValueError(f"Unsupported S={S}")


def verify_exact_certificate(cert: dict, verbose=True):
    """Pure Python stdlib (fractions.Fraction / int, ZERO float/numpy/scipy/highspy) verifier."""
    ts = time.time()
    p_rat = F(*cert["target"])
    s0 = 1 - p_rat
    z_rat = F(*cert["peel"])
    w_rat = F(*cert["tiny"])
    rho_rat = F(*cert["rho"])
    assert 0 < p_rat < F(1, 2) and 0 < w_rat < z_rat < F(693148, 10**6)
    S = cert["stages"]
    cl = cert["clockLengths"]
    assert len(cl) == S and all(type(v) is int and v > 0 for v in cl)
    weights = [F(S * l, sum(cl)) for l in cl] + [F(1)]
    grid_int = cert["grid"]
    N = len(grid_int)
    x_rat = [F(g, cert["unitX"]) for g in grid_int]
    assert x_rat[0] == 0 and x_rat[-1] == 1 and all(a < b for a, b in zip(x_rat, x_rat[1:]))
    pairs = [(i, j) for i in range(N) for j in range(i, N)]
    NP = len(pairs)

    L, H = [], []
    for t in x_rat:
        lo_t, hi_t = hb(t)
        L.append(lo_t)
        H.append(hi_t)
    err = [F(0)] * N
    for i in range(N - 1):
        l, r = x_rat[i], x_rat[i + 1]
        dl = r - l
        m = min(l * (1 - l), r * (1 - r))
        e = 2 * dl if m == 0 else min(2 * dl, dl * dl / (8 * m))
        err[i] = max(err[i], e)
        err[i + 1] = max(err[i + 1], e)
    mesh_sc = cert["meshScale"]
    a_mesh = [F(v, mesh_sc) for v in cert["meshInt"]]
    for i in range(N - 1):
        l, r = x_rat[i], x_rat[i + 1]
        dl = r - l
        if min(a_mesh[i], a_mesh[i + 1]) ** 2 < 2 * dl:
            assert 0 < l < r < 1 and 2 * min(l * (1 - l), r * (1 - r)) * (a_mesh[i] + a_mesh[i + 1]) ** 2 >= dl * dl
    asq = [t * t for t in a_mesh]
    Dk = [h + q for h, q in zip(H, asq)]
    Dn = [h + e for h, e in zip(H, err)]

    # Verify scalar lemma constants & record margin for uniform slack eta
    M_c, C_c, a_c, b_c = F(203, 100), F(246, 100), F(115, 1000), F(37, 100)
    beta = s0 - C_c * w_rat
    assert beta > 0
    L_vals = {}
    L_slack_eta = []
    for r_val in [F(1), rho_rat]:
        t_c = min(1 / (M_c * w_rat), 4 * beta * M_c / r_val)
        K_c = 1 + 2 * t_c * beta / M_c - t_c * t_c * r_val / (4 * M_c * M_c)
        r_r = F(isqrt((K_c * 10**18).__floor__()), 10**9)
        assert r_r > 0 and r_r * r_r < K_c
        L_vals[r_val] = 1 / ((a_c / r_r + b_c) ** 2)
        L_slack_eta.append((K_c - r_r * r_r) * M_c / (2 * t_c))
    L1 = L_vals[F(1)]
    L53 = L_vals[rho_rat]

    hlo_cache = {}
    Sk_high = check_gram_kernel_exact(x_rat, cert["kernels"]["Sk_high"], pairs, hlo_cache)
    Sk_mid = check_gram_kernel_exact(x_rat, cert["kernels"]["Sk_mid"], pairs, hlo_cache)
    G_ind = check_gram_kernel_exact(x_rat, cert["kernels"]["G_ind"], pairs, hlo_cache)
    G_cor = check_gram_kernel_exact(x_rat, cert["kernels"]["G_cor"], pairs, hlo_cache)

    def get_amp(tag):
        if tag == "neg1":
            return F(0), [F(0)] * N
        if tag == "ph0":
            return F(49657477, 10**8), [t * (1 - t) for t in x_rat]
        if tag == "x0":
            x0_r = F(82114526, 10**8)
            return F(1), [min((1 - x0_r) * t / x0_r, 1 - t) for t in x_rat]
        assert tag.startswith("a")
        ar = F(int(tag[1:]), 100)
        return F(1), [min((1 - ar) * t / ar, 1 - t) for t in x_rat]

    fe_sc = cert["fePhase"]
    phase_rats = {}
    for pname, pdict in cert["phases"].items():
        vol_r, amp_r = get_amp(pname)
        assert F(*pdict["vol"]) == vol_r
        f_int = pdict["f_int"]
        for t, b_ in zip(x_rat, amp_r):
            assert 0 <= b_ and vol_r * b_ * b_ <= min(t, 1 - t) ** 2
        verify_scalar_exact(x_rat, amp_r, vol_r, f_int, pairs, fe_sc, hlo_cache)
        phase_rats[pname] = [F(v, fe_sc) for v in f_int]

    G_ex0 = [phase_rats["neg1"][i] * phase_rats["neg1"][j] for i, j in pairs]
    G_excor = [phase_rats["x0"][i] * phase_rats["x0"][j] for i, j in pairs]

    aff_sc = cert["affScale"]
    aff_vals = {}
    hull_vals = {}
    sub_alts = [cert["affines"][str(m)]["vals"] for m in cert["subAltIds"]]
    lift_thresh = F(53, 100)
    for k_str, adict in cert["affines"].items():
        k_id = int(k_str)
        vals = adict["vals"]
        if adict["kind"] == "zero":
            assert vals == [0] * N
        else:
            assert adict["kind"] == "phase"
            t0_r = F(*adict["t0"])
            assert t0_r >= 0
            f_r = phase_rats[adict["pname"]]
            old = [((2 * t0_r * fi - t0_r * t0_r) * aff_sc).__floor__() for fi in f_r]
            lifted = [vals[i] > old[i] for i in range(N)]
            for i in range(N):
                if lifted[i]:
                    assert x_rat[i] >= lift_thresh
                else:
                    assert vals[i] <= old[i]
            for i, j in pairs:
                if lifted[i] or lifted[j]:
                    qij = x_rat[i] * x_rat[j]
                    if qij not in hlo_cache:
                        hlo_cache[qij] = hlo(qij)
                    assert vals[i] + vals[j] <= 2 * aff_sc * hlo_cache[qij], ("lift fail", k_id, i, j)
        hull_chk = integer_correction(grid_int, vals, sub_alts, sharp=True)
        assert hull_chk == adict["hull"], ("hull fail", k_id)
        aff_vals[k_id] = [F(v, aff_sc) for v in vals]
        hull_vals[k_id] = [F(v, aff_sc) for v in hull_chk]

    mults = cert["multipliers"]
    vU = mults["vU"]
    vS = mults["vS"]
    vE = mults["vE"]
    v_blend = mults["vBlend"]
    v_U2E = mults["vU2E"]
    v_fg = mults["vFiniteG"]
    assert vU >= 0 and vS >= 0 and v_blend >= 0 and v_U2E >= 0 and all(v >= 0 for v in v_fg)
    rhs = vU + vS + vE
    assert rhs == 0

    lo_E = F(vE) + F(vS) * L53 * 2 * s0 + F(v_blend) * L1 * 2 * s0 - 2 * F(v_U2E)
    lo_U = F(vU) - F(vS) * L53 - F(v_blend) * L1 + F(v_U2E)
    lo_V = F(-v_blend)
    g_S = F(-sum(v_fg))

    K_U_av = []
    for i, j in pairs:
        xp = x_rat[min(i + 1, N - 1)]
        ym = x_rat[max(j - 1, 0)]
        al1 = ym * (1 - xp) / (1 - xp * ym) if xp * ym != 1 else F(0)
        xp2 = x_rat[min(j + 1, N - 1)]
        ym2 = x_rat[max(i - 1, 0)]
        al2 = ym2 * (1 - xp2) / (1 - xp2 * ym2) if xp2 * ym2 != 1 else F(0)
        cij = max(F(0), F(1, 2) - al1) * asq[i] + max(F(0), F(1, 2) - al2) * asq[j]
        qij = x_rat[i] * x_rat[j]
        if qij not in hlo_cache:
            hlo_cache[qij] = hlo(qij)
        K_U_av.append(hlo_cache[qij] - cij - (H[i] + H[j]) / 2)

    Dk_av = [(Dk[i] + Dk[j]) / 2 for i, j in pairs]
    c_KU_ex = [vU * val for val in K_U_av]
    c_Sk_h = [vS * (sk - dk) for sk, dk in zip(Sk_high, Dk_av)]
    c_Sk_m = [vS * (sk - dk) for sk, dk in zip(Sk_mid, Dk_av)]

    marg_aff = [[F(0)] * N for _ in range(S + 1)]
    for b, sgn, k_i, v_po in mults["pairOrder"]:
        assert 0 <= b < S - 1 and v_po >= 0 and sgn in (-1, 1)
        if sgn == -1:
            assert x_rat[k_i] > 0
            h2 = [max(F(0), x_rat[k_i] - t) / x_rat[k_i] for t in x_rat]
        else:
            assert x_rat[k_i] < 1
            h2 = [max(F(0), t - x_rat[k_i]) / (1 - x_rat[k_i]) for t in x_rat]
        for i in range(N):
            marg_aff[b][i] += v_po * h2[i]
            marg_aff[b + 1][i] -= v_po * h2[i]

    q_fit = [F(*q) for q in cert["qFit"]]
    ad_seen = set()
    for j_st, off_num, v_ad in mults["adaptiveCharge"]:
        assert (j_st, off_num) not in ad_seen
        ad_seen.add((j_st, off_num))
        assert 1 <= j_st < S and v_ad >= 0
        off_r = F(off_num, 100)
        penalty = F(0)
        for k_st in range(j_st):
            B_r = min(F(85, 100), max(F(1, 100), 2 * q_fit[k_st] - 1 + off_r))
            assert 0 < B_r < 1
            plus_lo, plus_hi = ln_bounds(1 + B_r)
            minus_lo = ln_bounds(1 - B_r)[0]
            err_b = [
                ((x_rat[i_ + 1] - x_rat[i_]) ** 2 / (2 * (1 - B_r**2)))
                if (x_rat[i_] < (1 + B_r) / 2 and x_rat[i_ + 1] > F(1, 2))
                else F(0)
                for i_ in range(N - 1)
            ]
            wt_k = weights[k_st] + (weights[j_st] / 2 if k_st + 1 == j_st else F(0))
            for i_nd, xx in enumerate(x_rat):
                if 2 * xx <= 1:
                    raw = F(0)
                elif 2 * xx <= 1 + B_r:
                    raw = hlo(F(1, 2)) - hb(xx)[1]
                else:
                    raw = plus_lo * xx + minus_lo * (1 - xx)
                g_val = raw - max(err_b[i_nd - 1] if i_nd > 0 else F(0), err_b[i_nd] if i_nd < N - 1 else F(0))
                marg_aff[k_st][i_nd] += v_ad * wt_k * g_val
            penalty += plus_hi * (weights[k_st] + (weights[j_st] if k_st + 1 == j_st else F(0)))
        marg_aff[j_st][N - 1] -= v_ad * penalty
        for k_st in range(j_st, S + 1):
            wt_k = weights[k_st] * (F(1, 2) if k_st == j_st else F(1))
            for i in range(N):
                marg_aff[k_st][i] -= v_ad * wt_k * Dk[i]
        lo_E -= v_ad

    curv_cache = {}
    for b_cut, is_in, ch_l, v_io in mults["ioBudgets"]:
        assert v_io >= 0 and len(ch_l) == S
        j0 = b_cut + 1 if is_in else b_cut
        g_S += v_io
        lo_V += v_io
        lo_E -= v_io
        for i in range(N):
            marg_aff[S][i] -= v_io * Dk[i]
        for c_st in range(j0, S):
            k_c = ch_l[c_st]
            wt_c = weights[c_st]
            bv = aff_vals[k_c]
            hu = hull_vals[k_c]
            for i in range(N):
                marg_aff[c_st][i] += v_io * wt_c * (bv[i] - Dk[i])
                if j0 > 0:
                    marg_aff[j0 - 1][i] += v_io * wt_c * hu[i]
        if is_in:
            k_cand = ch_l[b_cut]
            wt_b = weights[b_cut]
            bv = aff_vals[k_cand]
            hu = hull_vals[k_cand]
            if k_cand not in curv_cache:
                curv = [F(0)] * N
                sl = F(0)
                for nd in range(1, N - 1):
                    sl += max(F(0), (bv[nd] - bv[nd - 1]) / (x_rat[nd] - x_rat[nd - 1]) - (bv[nd + 1] - bv[nd]) / (x_rat[nd + 1] - x_rat[nd]))
                    curv[nd + 1] = curv[nd] + sl * (x_rat[nd + 1] - x_rat[nd])
                curv_cache[k_cand] = curv
            curv = curv_cache[k_cand]
            for i in range(N):
                marg_aff[b_cut][i] += v_io * (wt_b / 2) * (bv[i] - Dk[i])
                marg_aff[b_cut + 1][i] -= v_io * (wt_b / 8) * curv[i]
                if b_cut > 0:
                    marg_aff[b_cut - 1][i] += v_io * ((wt_b / 2) * hu[i] + (wt_b / 8) * curv[i])

    a_m = mults["same"]
    b_m = mults["same2"]
    assert len(a_m) == S and sum(a_m) == 0 and len(b_m) == S and sum(b_m) == 0
    for b in range(S):
        for i in range(N):
            marg_aff[b][i] += a_m[b] * x_rat[i]

    D_P = 10**20
    TWO_DP = 2 * D_P
    C_X2 = TWO_DP // (cert["unitX"] ** 2)
    unique_wb = sorted(set(weights[:S]))
    base_h = [c_ku + c_sk for c_ku, c_sk in zip(c_KU_ex, c_Sk_h)]
    wb_base_int = {wb: [((wb * bh) * TWO_DP).__floor__() for bh in base_h] for wb in unique_wb}
    fg0, fg1, fg2, fg3 = v_fg
    mid_base_int = [
        ((c_KU_ex[p_i] + c_Sk_m[p_i] + fg0 * G_ind[p_i] + fg1 * G_cor[p_i] + fg2 * G_ex0[p_i] + fg3 * G_excor[p_i]) * TWO_DP).__floor__()
        for p_i in range(NP)
    ]
    sq_rats = [
        [s0 - t for t in x_rat],
        [max(F(0), t - F(1, 2)) for t in x_rat],
        [max(F(0), F(7, 10) - t) for t in x_rat],
        [F(1) if t > F(65, 100) else F(-1, 2) for t in x_rat],
    ]
    sq_ceil_int = [[-((-(sq_r[i] * sq_r[j] * TWO_DP)).__floor__()) for i, j in pairs] for sq_r in sq_rats]
    phi_high_floor = [
        [((s0 - t) * D_P).__floor__() for t in x_rat],
        [((t - 1) * D_P).__floor__() for t in x_rat],
        [((z_rat - d) * D_P).__floor__() for d in Dn],
        [((l - F(693148, 10**6)) * D_P).__floor__() for l in L],
    ]
    phi_mid_floor = [
        phi_high_floor[0],
        phi_high_floor[1],
        [((w_rat - d) * D_P).__floor__() for d in Dn],
        [((l - z_rat) * D_P).__floor__() for l in L],
    ]
    pair_ii = [i for i, _ in pairs]
    pair_jj = [j for _, j in pairs]
    pair_gx = [grid_int[i] * grid_int[j] * C_X2 for i, j in pairs]

    W_phi0_max = 0
    stage_mins = []
    for b in range(S + 1):
        rm = mults["stageRow"][b]
        sm = mults["stageSq"][b]
        assert len(rm) == 4 * N and all(v >= 0 for v in rm) and len(sm) == 4 and all(v >= 0 for v in sm)
        phi_u = [rm[t * N : (t + 1) * N] for t in range(4)]
        W_phi0_max = max(W_phi0_max, max(phi_u[0]))
        node_int = [(val * D_P).__floor__() for val in marg_aff[b]]
        pf = phi_high_floor if b < S else phi_mid_floor
        u0, u1, u2, u3 = phi_u
        p0, p1, p2, p3 = pf
        if b < S:
            base_b = wb_base_int[weights[b]]
            bm = b_m[b]
            row_vals = [
                base_b[k] + node_int[i] + node_int[j] + bm * g_ij
                + (2 * (u0[i]*p0[i] + u1[i]*p1[i] + u2[i]*p2[i] + u3[i]*p3[i])
                   if i == j else
                   (u0[i]*p0[j] + u0[j]*p0[i] + u1[i]*p1[j] + u1[j]*p1[i]
                    + u2[i]*p2[j] + u2[j]*p2[i] + u3[i]*p3[j] + u3[j]*p3[i]))
                for k, (i, j, g_ij) in enumerate(zip(pair_ii, pair_jj, pair_gx))
            ]
        else:
            row_vals = [
                mid_base_int[k] + node_int[i] + node_int[j]
                + (2 * (u0[i]*p0[i] + u1[i]*p1[i] + u2[i]*p2[i] + u3[i]*p3[i])
                   if i == j else
                   (u0[i]*p0[j] + u0[j]*p0[i] + u1[i]*p1[j] + u1[j]*p1[i]
                    + u2[i]*p2[j] + u2[j]*p2[i] + u3[i]*p3[j] + u3[j]*p3[i]))
                for k, (i, j) in enumerate(zip(pair_ii, pair_jj))
            ]
        for r_sq in range(4):
            sr = sm[r_sq]
            if sr:
                sc = sq_ceil_int[r_sq]
                row_vals = [rv - sr * sc[k] for k, rv in enumerate(row_vals)]
        stage_mins.append(F(min(row_vals), TWO_DP))

    cH = sum(stage_mins[:S])
    cM = stage_mins[S] + min(F(0), g_S)
    cL = lo_E + 2 * min(F(0), lo_U) + 2 * min(F(0), lo_V)

    A_grid = [F(t_, 1000) for t_ in (1000, 1001, 1002, 1005, 1010, 1020, 1050, 1100, 1200, 1500, 2000, 3000, 5000)]
    def B_fn(t_th):
        return max((t_th - max(dd - aa * ll for dd, ll in zip(Dn, L))) / aa for aa in A_grid)
    Bz = B_fn(z_rat)
    Bw = B_fn(w_rat)
    assert Bz > 0 and Bw > 0

    norm_cH = cH / (sum(weights[:S]) * Bz * SCALE)
    norm_cM = cM / (Bw * SCALE)
    norm_cL = cL / SCALE
    accepted = (cH > 0 and cM > 0 and cL > 0)

    K_L_slack = 2 * (F(vS) * L53 + F(v_blend) * L1)
    eta_max = min(cH / (S * max(1, W_phi0_max)), cM / max(1, W_phi0_max), cL / max(F(1), K_L_slack), *L_slack_eta)
    eta_cert = F(1, 10**12) if eta_max > F(2, 10**12) else eta_max / 2

    if verbose:
        print(f"  [ZERO-FLOAT VERIFY p={p_rat} ({float(p_rat):.7f}) | {'ACCEPT' if accepted else 'REJECT'}]", flush=True)
        print(f"    cH/S={float(cH/(S*SCALE)):+.8e} cM={float(cM/SCALE):+.8e} cL={float(cL/SCALE):+.8e}", flush=True)
        print(f"    norm_cH={float(norm_cH):+.8e} norm_cM={float(norm_cM):+.8e} norm_cL={float(norm_cL):+.8e}", flush=True)
        print(f"    uniform slack eta_max={float(eta_max):.4e}, certified eta={float(eta_cert):.4e} ({time.time()-ts:.2f}s)", flush=True)

    return dict(accepted=accepted, p_rat=p_rat, cH=cH, cM=cM, cL=cL, rhs=rhs, eta_max=eta_max, eta_cert=eta_cert, W_phi0_max=W_phi0_max)


# ================= SOLVER & CERTIFICATE GENERATION (only imports numpy/scipy/highspy here) =================

def build_grid_int():
    import numpy as np
    pts = set()
    for v in [0.0, 1e-7, 1e-6, 1e-5, 3e-5, 1e-4, 3e-4, 1e-3, 3e-3, 0.01, 0.025, 0.05, 0.08]:
        pts.add(round(v * UNIT_X))
    for v in np.linspace(0.11, 0.56, 20):
        pts.add(round(float(v) * UNIT_X))
    for v in np.linspace(0.58, 0.71, 46):
        pts.add(round(float(v) * UNIT_X))
    for v in np.linspace(0.71, 0.945, 42):
        pts.add(round(float(v) * UNIT_X))
    for v in [0.955, 0.965, 0.975, 0.983, 0.99, 0.994, 0.997, 0.999, 0.9997, 0.9999, 1.0 - 1e-5, 1.0 - 1e-6, 1.0 - 1e-7, 1.0]:
        pts.add(round(v * UNIT_X))
    return sorted(pts)


def make_gram_kernel_pure(x, bb, rho=1.0, focus_ranges=((0.58, 0.72),), rank_v=None, rank_w=None):
    import numpy as np
    from scipy.sparse import csc_matrix
    import highspy

    N = len(x)
    if rank_v is None: rank_v = N
    if rank_w is None: rank_w = N
    Q = np.outer(x, x) + np.outer(bb, bb)
    arr = np.clip(Q, 0.0, 1.0)
    H = np.zeros_like(arr, dtype=float)
    m = (arr > 0.0) & (arr < 1.0)
    H[m] = -arr[m] * np.log(arr[m]) - (1.0 - arr[m]) * np.log(1.0 - arr[m])

    in_foc = np.zeros(N, dtype=bool)
    for lo, hi in focus_ranges:
        in_foc |= (x >= lo) & (x <= hi)
    p = np.zeros(N)
    p[0] = 0.35
    p[in_foc] = 0.65 / max(1, int(np.sum(in_foc)))
    Hp = H @ p
    M = H - Hp[:, None] - Hp[None, :] + float(p @ Hp)
    w_eig = np.where((x == 0.0) | in_foc, 1.0, 0.01)
    sw = np.sqrt(w_eig)
    evals, evecs = np.linalg.eigh(M * np.outer(sw, sw))
    pos_idx = [k for k in np.argsort(evals)[::-1][:rank_v] if evals[k] > 1e-12]
    neg_idx = [k for k in np.argsort(evals)[:rank_w] if evals[k] < -1e-12]
    v_mat = (evecs[:, pos_idx] / sw[:, None]).T * np.sqrt(evals[pos_idx])[:, None] if pos_idx else np.zeros((0, N))
    w_mat = (evecs[:, neg_idx] / sw[:, None]).T * np.sqrt(-evals[neg_idx])[:, None] if neg_idx else np.zeros((0, N))
    diff_v = 0.5 * np.sum((v_mat[:, :, None] - v_mat[:, None, :]) ** 2, axis=0) if len(v_mat) else 0.0
    diff_w = 0.5 * np.sum((w_mat[:, :, None] - w_mat[:, None, :]) ** 2, axis=0) if len(w_mat) else 0.0
    R = H + diff_v - diff_w
    w_lp = p + 0.01 / N
    w_lp[0] = 5.0
    ii, jj = np.triu_indices(N)
    NP = len(ii)
    diag = (ii == jj); off = ~diag
    r_idx = np.concatenate([np.arange(NP, dtype=np.int32), np.where(off)[0].astype(np.int32)])
    c_idx = np.concatenate([ii.astype(np.int32), jj[off].astype(np.int32)])
    v_arr = np.concatenate([np.where(diag, 2.0, 1.0), np.ones(int(np.sum(off)))])
    A_ub = csc_matrix((v_arr, (r_idx, c_idx)), shape=(NP, N))
    h_lp = highspy.Highs()
    h_lp.setOptionValue("output_flag", False); h_lp.setOptionValue("threads", 1); h_lp.setOptionValue("solver", "simplex")
    lp = highspy.HighsLp(); lp.num_col_ = N; lp.num_row_ = NP
    lp.col_cost_ = -w_lp; lp.col_lower_ = np.full(N, -5.0); lp.col_upper_ = np.full(N, 5.0)
    lp.row_lower_ = np.full(NP, -highspy.kHighsInf); lp.row_upper_ = R[ii, jj]
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = A_ub.indptr; lp.a_matrix_.index_ = A_ub.indices; lp.a_matrix_.value_ = A_ub.data
    h_lp.passModel(lp); h_lp.run()
    assert h_lp.getModelStatus() == highspy.HighsModelStatus.kOptimal
    c_vec = np.array(h_lp.getSolution().col_value)
    gap = (c_vec[:, None] + c_vec[None, :] - diff_v + diff_w) - H
    if np.max(gap) > 1e-11:
        c_vec -= 0.5 * np.max(gap) + 1e-12
    return dict(c=c_vec, u=bb, v=v_mat, w=w_mat, rho=rho)


def quantize_gram_kernel(x_rat, ker_float, rho_rat: F, hlo_cache: dict):
    import numpy as np
    N = len(x_rat); pairs = [(i, j) for i in range(N) for j in range(i, N)]
    u_fl = np.asarray(ker_float["u"], dtype=float)
    if u_fl.ndim == 1: u_fl = u_fl[None, :]
    v_fl = np.asarray(ker_float["v"], dtype=float)
    w_fl = np.asarray(ker_float["w"], dtype=float)
    c_fl = np.asarray(ker_float["c"], dtype=float)
    u_int = [[int(r[i] * UNIT_K) for i in range(N)] for r in u_fl]
    for i in range(N):
        cap = rho_rat * x_rat[i] * (1 - x_rat[i])
        while sum(F(r[i], UNIT_K) ** 2 for r in u_int) > cap:
            for r in u_int:
                if r[i] > 0: r[i] -= 1
                elif r[i] < 0: r[i] += 1
    v_int = [[int(round(val * UNIT_K)) for val in r] for r in v_fl]
    w_int = [[int(round(val * UNIT_K)) for val in r] for r in w_fl]
    c_int = [int(round(val * UNIT_K)) for val in c_fl]
    u_rat = [[F(t, UNIT_K) for t in r] for r in u_int]
    has_u = any(any(t != 0 for t in r) for r in u_int)
    UK2 = 2 * UNIT_K * UNIT_K
    max_excess = F(0); dv_l = []; dw_l = []
    for i, j in pairs:
        q = x_rat[i] * x_rat[j] + (sum(r[i] * r[j] for r in u_rat) if has_u else 0)
        assert 0 <= q <= min(x_rat[i], x_rat[j]) and 1 - x_rat[i] - x_rat[j] + q >= 0
        if q not in hlo_cache: hlo_cache[q] = hlo(q)
        hq = hlo_cache[q]
        dv_i = sum((r[i] - r[j]) ** 2 for r in v_int)
        dw_i = sum((r[i] - r[j]) ** 2 for r in w_int)
        dv_l.append(dv_i); dw_l.append(dw_i)
        ex = F(c_int[i] + c_int[j], UNIT_K) - F(dv_i, UK2) + F(dw_i, UK2) - hq
        if ex > max_excess: max_excess = ex
    if max_excess > 0:
        shift = int(((max_excess / 2) * UNIT_K).__ceil__()) + 1
        c_int = [val - shift for val in c_int]
    Sk_exact = [
        F(c_int[i] + c_int[j], UNIT_K) - F(dv_i, UK2) + (1 - rho_rat) * F(dw_i, UK2)
        for (i, j), dv_i, dw_i in zip(pairs, dv_l, dw_l)
    ]
    return dict(rho_num=rho_rat.numerator, rho_den=rho_rat.denominator, u=u_int, c=c_int, v=v_int, w=w_int), Sk_exact


def build_rational_basis(p_rat: F, z_rat: F, w_rat: F, rho_rat: F, S: int, verbose=True):
    import numpy as np
    import psutil
    import highspy

    ts = time.time()
    highspy.Highs.resetGlobalScheduler(True)
    clock_lens = make_clock_lens(S)
    weights_rat = [F(S * l, sum(clock_lens)) for l in clock_lens] + [F(1)]
    grid_int = build_grid_int()
    x_rat = [F(g, UNIT_X) for g in grid_int]
    N = len(x_rat); pairs = [(i, j) for i in range(N) for j in range(i, N)]
    s0 = 1 - p_rat
    L, H = [], []
    for t in x_rat:
        lo_t, hi_t = hb(t)
        L.append(lo_t); H.append(hi_t)
    err = [F(0)] * N
    for i in range(N - 1):
        l, r = x_rat[i], x_rat[i + 1]; dl = r - l; m = min(l * (1 - l), r * (1 - r))
        e = 2 * dl if m == 0 else min(2 * dl, dl * dl / (8 * m))
        err[i] = max(err[i], e); err[i + 1] = max(err[i + 1], e)
    a_mesh_int = [isqrt_ceil_scaled(e, MESH_SCALE) for e in err]
    asq = [F(t, MESH_SCALE) ** 2 for t in a_mesh_int]
    Dk = [h + q for h, q in zip(H, asq)]; Dn = [h + e for h, e in zip(H, err)]

    hlo_cache = {}
    K_U_av_ex = []
    for i, j in pairs:
        xp = x_rat[min(i + 1, N - 1)]; ym = x_rat[max(j - 1, 0)]
        al1 = ym * (1 - xp) / (1 - xp * ym) if xp * ym != 1 else F(0)
        xp2 = x_rat[min(j + 1, N - 1)]; ym2 = x_rat[max(i - 1, 0)]
        al2 = ym2 * (1 - xp2) / (1 - xp2 * ym2) if xp2 * ym2 != 1 else F(0)
        cij = max(F(0), F(1, 2) - al1) * asq[i] + max(F(0), F(1, 2) - al2) * asq[j]
        qij = x_rat[i] * x_rat[j]
        if qij not in hlo_cache: hlo_cache[qij] = hlo(qij)
        K_U_av_ex.append(hlo_cache[qij] - cij - (H[i] + H[j]) / 2)

    x_fl = np.array([float(t) for t in x_rat])
    rho_fl = float(rho_rat); z_fl = float(z_rat)
    u_raw = np.where(x_fl < 0.62, 0.75 * x_fl, np.maximum(0.0, 0.35 * (0.72 - x_fl) / 0.10))
    u_high = np.minimum(u_raw, np.minimum(np.sqrt(rho_fl * x_fl * (1.0 - x_fl)), np.minimum(x_fl, 1.0 - x_fl)))
    mid_lo = 0.75 if z_fl >= 0.36 else (0.78 if z_fl >= 0.33 else 0.81)
    mid_hi = min(0.95, mid_lo + 0.12)
    u_gcor = np.minimum(0.75 * x_fl, np.minimum(x_fl, 1.0 - x_fl)) * (x_fl < 0.74)

    k_Sk_high, Sk_high_ex = quantize_gram_kernel(x_rat, make_gram_kernel_pure(x_fl, u_high, rho=rho_fl, focus_ranges=((0.58, 0.72),)), rho_rat, hlo_cache)
    k_Sk_mid,  Sk_mid_ex  = quantize_gram_kernel(x_rat, make_gram_kernel_pure(x_fl, np.zeros(N), rho=rho_fl, focus_ranges=((mid_lo, mid_hi),)), rho_rat, hlo_cache)
    k_G_ind,   G_ind_ex   = quantize_gram_kernel(x_rat, make_gram_kernel_pure(x_fl, np.zeros(N), rho=1.0, focus_ranges=((mid_lo, mid_hi),), rank_w=0), F(1), hlo_cache)
    k_G_cor,   G_cor_ex   = quantize_gram_kernel(x_rat, make_gram_kernel_pure(x_fl, u_gcor, rho=1.0, focus_ranges=((mid_lo, mid_hi),), rank_w=0), F(1), hlo_cache)

    phase_defs = [
        ("neg1", F(0), [F(0)] * N),
        ("ph0", F(49657477, 10**8), [t * (1 - t) for t in x_rat]),
    ] + [(f"a{a_n}", F(1), [min((1 - F(a_n, 100)) * t / F(a_n, 100), 1 - t) for t in x_rat]) for a_n in [64, 67, 70, 74, 79, 100]]
    x0_r = F(82114526, 10**8)
    phase_defs.append(("x0", F(1), [min((1 - x0_r) * t / x0_r, 1 - t) for t in x_rat]))

    phase_f_ints = {}; phase_f_rats = {}
    for pname, vol_r, amp_r in phase_defs:
        f_int = []
        for t, b_ in zip(x_rat, amp_r):
            q = t * t + vol_r * b_ * b_
            if q not in hlo_cache: hlo_cache[q] = hlo(q)
            f_int.append(isqrt((hlo_cache[q] * FE_PHASE).__floor__() * FE_PHASE))
        verify_scalar_exact(x_rat, amp_r, vol_r, f_int, pairs, FE_PHASE, hlo_cache)
        phase_f_ints[pname] = f_int; phase_f_rats[pname] = [F(val, FE_PHASE) for val in f_int]

    G_ex0_ex = [phase_f_rats["neg1"][i] * phase_f_rats["neg1"][j] for i, j in pairs]
    G_excor_ex = [phase_f_rats["x0"][i] * phase_f_rats["x0"][j] for i, j in pairs]

    lift_rows = {
        i: [(2 * AFF_SCALE * hlo_cache.setdefault(xi * x_rat[j], hlo(xi * x_rat[j]))).__floor__() for j in range(N)]
        for i, xi in enumerate(x_rat) if xi >= F(53, 100)
    }
    aff_specs = [("zero", None, F(0))]; aff_ints = [[0] * N]
    t0_list = [F(55, 100) + F(11 * m, 300) for m in range(10)]
    for pname in ["ph0", "a64", "a67", "a70", "a74", "a79", "a100"]:
        f_r = phase_f_rats[pname]
        for t0_r in t0_list:
            old = [((2 * t0_r * fi - t0_r * t0_r) * AFF_SCALE).__floor__() for fi in f_r]
            new = old.copy()
            for i in sorted(lift_rows):
                row_i = lift_rows[i]
                new[i] = max(old[i], min(row_i[i] // 2, min(row_i[j] - new[j] for j in range(N))))
            aff_specs.append(("phase", pname, t0_r)); aff_ints.append(new)

    sub_alt_ids = list(range(0, len(aff_ints), max(1, len(aff_ints) // 16)))
    sub_alts = [aff_ints[m] for m in sub_alt_ids]
    hull_ints = [integer_correction(grid_int, v, sub_alts, sharp=True) for v in aff_ints]

    L1_rat = Lrho_exact(F(1), s0, w_rat); L53_rat = Lrho_exact(rho_rat, s0, w_rat)
    sq_rats = [
        [s0 - t for t in x_rat], [max(F(0), t - F(1, 2)) for t in x_rat],
        [max(F(0), F(7, 10) - t) for t in x_rat], [F(1) if t > F(65, 100) else F(-1, 2) for t in x_rat],
    ]
    po_specs = [(-1, int(np.argmin(np.abs(x_fl - kv)))) for kv in [0.01, 0.20, 0.45, 0.58, 0.62]]
    po_h2_rats = {(sgn, k_i): [max(F(0), x_rat[k_i] - t) / x_rat[k_i] for t in x_rat] for sgn, k_i in po_specs}

    cum_w_num = 0; tot_cl = sum(clock_lens); q_fit_rat = []
    for b in range(S):
        cum_w_num += clock_lens[b]
        qf = min(F(3, 4), s0 / max(F(4, 5), 1 - F(14, 100) * F(cum_w_num, tot_cl)))
        q_fit_rat.append(F((qf * 10**6).__floor__(), 10**6))

    ad_gain_cache = {}
    for k_st in range(S - 1):
        for off_num in [-2, 0]:
            B_r = min(F(85, 100), max(F(1, 100), 2 * q_fit_rat[k_st] - 1 + F(off_num, 100)))
            plus_lo, plus_hi = ln_bounds(1 + B_r); minus_lo = ln_bounds(1 - B_r)[0]
            err_b = [((x_rat[i_+1] - x_rat[i_])**2 / (2 * (1 - B_r**2))) if (x_rat[i_] < (1 + B_r)/2 and x_rat[i_+1] > F(1, 2)) else F(0) for i_ in range(N - 1)]
            gain_v = [
                (F(0) if 2 * xx <= 1 else (hlo(F(1, 2)) - hb(xx)[1] if 2 * xx <= 1 + B_r else plus_lo * xx + minus_lo * (1 - xx)))
                - max(err_b[i_nd - 1] if i_nd > 0 else F(0), err_b[i_nd] if i_nd < N - 1 else F(0))
                for i_nd, xx in enumerate(x_rat)
            ]
            ad_gain_cache[(k_st, off_num)] = (gain_v, np.array([float(v) for v in gain_v]), plus_hi)
    ad_profiles = {
        (j_st, off_num): sum(
            ad_gain_cache[(k_st, off_num)][2] * (weights_rat[k_st] + (weights_rat[j_st] if k_st + 1 == j_st else F(0)))
            for k_st in range(j_st)
        )
        for j_st in range(max(1, int(0.58 * S)), S) for off_num in [-2, 0]
    }

    K_U_av_fl = np.array([float(v) for v in K_U_av_ex])
    Sk_high_fl = np.array([float(v) for v in Sk_high_ex])
    Sk_mid_fl = np.array([float(v) for v in Sk_mid_ex])
    G_ind_fl = np.array([float(v) for v in G_ind_ex])
    G_cor_fl = np.array([float(v) for v in G_cor_ex])
    G_ex0_fl = np.array([float(v) for v in G_ex0_ex])
    G_excor_fl = np.array([float(v) for v in G_excor_ex])

    del K_U_av_ex, Sk_high_ex, Sk_mid_ex, G_ind_ex, G_cor_ex, G_ex0_ex, G_excor_ex, phase_f_rats, lift_rows
    hlo_cache.clear(); ln_bounds.cache_clear(); hb.cache_clear(); gc.collect()

    if verbose:
        rss_now = psutil.Process(os.getpid()).memory_info().rss / (1024 * 1024)
        print(f"  [BASIS exact p={float(p_rat):.7f} z={float(z_rat):.3f} S={S} N={N}: 4 Gram + 9 phases + {len(aff_ints)} affines, RSS={rss_now:.1f}MB ({time.time()-ts:.2f}s)]", flush=True)

    return dict(
        p_rat=p_rat, s0=s0, z_rat=z_rat, w_rat=w_rat, rho_rat=rho_rat, S=S, clock_lens=clock_lens, weights_rat=weights_rat,
        grid_int=grid_int, x_rat=x_rat, x_fl=x_fl, L=L, H=H, err=err, a_mesh_int=a_mesh_int, asq=asq, Dk=Dk, Dn=Dn,
        L1_rat=L1_rat, L53_rat=L53_rat, K_U_av_fl=K_U_av_fl,
        k_Sk_high=k_Sk_high, Sk_high_fl=Sk_high_fl, k_Sk_mid=k_Sk_mid, Sk_mid_fl=Sk_mid_fl,
        k_G_ind=k_G_ind, G_ind_fl=G_ind_fl, k_G_cor=k_G_cor, G_cor_fl=G_cor_fl,
        phase_defs=phase_defs, phase_f_ints=phase_f_ints, G_ex0_fl=G_ex0_fl, G_excor_fl=G_excor_fl,
        aff_specs=aff_specs, aff_ints=aff_ints, sub_alt_ids=sub_alt_ids, hull_ints=hull_ints,
        sq_rats=sq_rats, po_specs=po_specs, po_h2_rats=po_h2_rats,
        q_fit_rat=q_fit_rat, ad_gain_cache=ad_gain_cache, ad_profiles=ad_profiles,
    )


def rebind_basis_for_S(basis, S_new: int):
    import numpy as np
    clock_lens = make_clock_lens(S_new)
    weights_rat = [F(S_new * l, sum(clock_lens)) for l in clock_lens] + [F(1)]
    x_rat = basis["x_rat"]; N = len(x_rat); s0 = basis["s0"]
    cum_w_num = 0; tot_cl = sum(clock_lens); q_fit_rat = []
    for b in range(S_new):
        cum_w_num += clock_lens[b]
        qf = min(F(3, 4), s0 / max(F(4, 5), 1 - F(14, 100) * F(cum_w_num, tot_cl)))
        q_fit_rat.append(F((qf * 10**6).__floor__(), 10**6))
    ad_gain_cache = {}
    for k_st in range(S_new - 1):
        for off_num in [-2, 0]:
            B_r = min(F(85, 100), max(F(1, 100), 2 * q_fit_rat[k_st] - 1 + F(off_num, 100)))
            plus_lo, plus_hi = ln_bounds(1 + B_r); minus_lo = ln_bounds(1 - B_r)[0]
            err_b = [((x_rat[i_+1] - x_rat[i_])**2 / (2 * (1 - B_r**2))) if (x_rat[i_] < (1 + B_r)/2 and x_rat[i_+1] > F(1, 2)) else F(0) for i_ in range(N - 1)]
            gain_v = [
                (F(0) if 2 * xx <= 1 else (hlo(F(1, 2)) - hb(xx)[1] if 2 * xx <= 1 + B_r else plus_lo * xx + minus_lo * (1 - xx)))
                - max(err_b[i_nd - 1] if i_nd > 0 else F(0), err_b[i_nd] if i_nd < N - 1 else F(0))
                for i_nd, xx in enumerate(x_rat)
            ]
            ad_gain_cache[(k_st, off_num)] = (gain_v, np.array([float(v) for v in gain_v]), plus_hi)
    ad_profiles = {
        (j_st, off_num): sum(
            ad_gain_cache[(k_st, off_num)][2] * (weights_rat[k_st] + (weights_rat[j_st] if k_st + 1 == j_st else F(0)))
            for k_st in range(j_st)
        )
        for j_st in range(max(1, int(0.58 * S_new)), S_new) for off_num in [-2, 0]
    }
    out = dict(basis)
    out.update(S=S_new, clock_lens=clock_lens, weights_rat=weights_rat, q_fit_rat=q_fit_rat, ad_gain_cache=ad_gain_cache, ad_profiles=ad_profiles)
    return out


def solve_dw_cert(basis, max_iter=24, tol=1e-7, seed_templates_W=None, collect_used_W=False, verbose=True):
    import numpy as np
    from scipy.sparse import csc_matrix
    import psutil
    import highspy

    highspy.Highs.resetGlobalScheduler(True)
    S = basis["S"]; x = basis["x_fl"]; N = len(x); NP = N * (N + 1) // 2
    s_val = float(basis["s0"]); z = float(basis["z_rat"]); w_tiny = float(basis["w_rat"])
    weights = np.array([float(v) for v in basis["weights_rat"]])
    L = np.array([float(v) for v in basis["L"]])
    Dn = np.array([float(v) for v in basis["Dn"]])
    Dk = np.array([float(v) for v in basis["Dk"]])
    ii, jj = np.triu_indices(N); diag_mask = (ii == jj); off_mask = ~diag_mask
    all_np = np.arange(NP, dtype=np.int32); off_cols = np.where(off_mask)[0].astype(np.int32)
    Dk_av = 0.5 * (Dk[ii] + Dk[jj])

    c_KU = basis["K_U_av_fl"]; Sk_high = basis["Sk_high_fl"]; Sk_mid = basis["Sk_mid_fl"]; c_Sk = Sk_high - Dk_av
    G_ind = basis["G_ind_fl"]; G_cor = basis["G_cor_fl"]; G_exact_0 = basis["G_ex0_fl"]; G_exact_cor = basis["G_excor_fl"]
    L1 = float(basis["L1_rat"]); L53 = float(basis["L53_rat"])
    sq_list = [np.array([float(v) for v in sq]) for sq in basis["sq_rats"]]
    xx_prod = x[ii] * x[jj]

    s_rows = np.concatenate([ii, jj[off_mask]]); s_cols = np.concatenate([all_np, off_cols])
    s_vals = np.concatenate([np.where(diag_mask, 1.0, 0.5), np.full(len(off_cols), 0.5)])
    M_sym = csc_matrix((s_vals, (s_rows, s_cols)), shape=(N, NP))

    p_rows, p_cols, p_vals, p_lo, p_hi = [np.zeros(NP, dtype=np.int32)], [all_np], [np.ones(NP)], [1.0], [1.0]
    for phi in [s_val - x, x - 1.0, z - Dn, L - 0.693148]:
        r0 = len(p_lo); v1 = np.where(diag_mask, phi[ii], 0.5 * phi[jj]); nz1 = (np.abs(v1) > 1e-12)
        p_rows.append((r0 + ii[nz1]).astype(np.int32)); p_cols.append(all_np[nz1]); p_vals.append(v1[nz1])
        v2 = 0.5 * phi[ii[off_mask]]; nz2 = (np.abs(v2) > 1e-12)
        p_rows.append((r0 + jj[off_mask][nz2]).astype(np.int32)); p_cols.append(off_cols[nz2]); p_vals.append(v2[nz2])
        p_lo.extend([-highspy.kHighsInf] * N); p_hi.extend([0.0] * N)
    for u_sq in sq_list:
        r0 = len(p_lo); val_s = -u_sq[ii] * u_sq[jj]; nz = (np.abs(val_s) > 1e-12)
        p_rows.append(np.full(int(np.sum(nz)), r0, dtype=np.int32)); p_cols.append(all_np[nz]); p_vals.append(val_s[nz])
        p_lo.append(-highspy.kHighsInf); p_hi.append(0.0)
    A_pr = csc_matrix((np.concatenate(p_vals), (np.concatenate(p_rows), np.concatenate(p_cols))), shape=(len(p_lo), NP))
    h_price = highspy.Highs()
    h_price.setOptionValue("output_flag", False); h_price.setOptionValue("threads", 1)
    h_price.setOptionValue("solver", "ipm"); h_price.setOptionValue("small_matrix_value", 1e-12)
    h_price.setOptionValue("ipm_optimality_tolerance", 1e-10)
    lp_pr = highspy.HighsLp(); lp_pr.num_col_ = NP; lp_pr.num_row_ = len(p_lo)
    lp_pr.col_cost_ = np.zeros(NP); lp_pr.col_lower_ = np.zeros(NP); lp_pr.col_upper_ = np.full(NP, highspy.kHighsInf)
    lp_pr.row_lower_ = np.array(p_lo); lp_pr.row_upper_ = np.array(p_hi)
    lp_pr.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp_pr.a_matrix_.start_ = A_pr.indptr; lp_pr.a_matrix_.index_ = A_pr.indices; lp_pr.a_matrix_.value_ = A_pr.data
    h_price.passModel(lp_pr)

    pool_pi, pool_m2, pool_u0, pool_s0 = [], [], [], []
    pool_W = [] if collect_used_W else None
    seen_tmpl = set()

    def add_template(W):
        m2_w = float(xx_prod @ W); u0_w = float(c_KU @ W); s0_w = float(c_Sk @ W)
        tkey = (round(m2_w, 7), round(u0_w, 7), round(s0_w, 7))
        pool_pi.append(M_sym.dot(W)); pool_m2.append(m2_w); pool_u0.append(u0_w); pool_s0.append(s0_w)
        if pool_W is not None: pool_W.append(W.copy())
        seen_tmpl.add(tkey)
        return len(pool_pi) - 1

    if seed_templates_W:
        for Ws in seed_templates_W:
            tkey = (round(float(xx_prod @ Ws), 7), round(float(c_KU @ Ws), 7), round(float(c_Sk @ Ws), 7))
            if tkey not in seen_tmpl: add_template(Ws)

    for q_t in [0.62, 0.64, 0.66, 0.68, 0.70, 0.74, 0.79, 0.84]:
        k_q = max(1, min(N - 1, int(np.searchsorted(x, q_t))))
        if x[k_q] <= s_val: k_q += 1
        wt_r = min(1.0, max(0.0, (q_t - x[k_q - 1]) / max(1e-12, x[k_q] - x[k_q - 1])))
        q_eff = (1 - wt_r) * x[k_q - 1] + wt_r * x[k_q]
        wt_q = min(1.0, (s_val + 0.002) / q_eff)
        if wt_q * ((1 - wt_r) * L[k_q - 1] + wt_r * L[k_q]) >= z + 0.002:
            pi_q = np.zeros(N); pi_q[0] = 1.0 - wt_q; pi_q[k_q - 1] += wt_q * (1.0 - wt_r); pi_q[k_q] += wt_q * wt_r
            add_template(np.where(diag_mask, pi_q[ii] * pi_q[jj], 2.0 * pi_q[ii] * pi_q[jj]))
    for vS_t in [0.0, 0.05, 0.10, 0.14, 0.30, 1.0]:
        h_price.changeColsCost(NP, all_np, (1.0 - vS_t) * c_KU + vS_t * c_Sk); h_price.run()
        if h_price.getModelStatus() == highspy.HighsModelStatus.kOptimal:
            add_template(np.array(h_price.getSolution().col_value))
    K0 = len(pool_pi)

    off_sc = NP
    idx_n, idx_m, idx_E, idx_U, idx_V, idx_gS, idx_m1, idx_m2, idx_sigp, idx_sign = range(off_sc, off_sc + 10)
    off_dn = off_sc + 10
    idx_dn = lambda b: off_dn + b
    off_lam0 = off_dn + (S + 1)

    rows, cols, vals, r_lo, r_hi = [], [], [], [], []
    def add_row(c_arr, v_arr, lo, hi):
        r = len(r_lo); c_arr = np.asarray(c_arr, dtype=np.int32); v_arr = np.asarray(v_arr, dtype=float)
        nz = (np.abs(v_arr) > 1e-13)
        rows.append(np.full(int(np.sum(nz)), r, dtype=np.int32)); cols.append(c_arr[nz]); vals.append(v_arr[nz])
        r_lo.append(lo); r_hi.append(hi); return r

    r_row0 = add_row([idx_n, idx_m, idx_E], [1.0, 1.0, 1.0], 1.0, 1.0)
    r_norm, r_m2, r_dn, r_m1 = [], [], [], []
    stage_pi_rows = [[] for _ in range(S)]
    for b in range(S):
        r_norm.append(add_row([idx_n], [-1.0 / S], 0.0, 0.0))
        r_m2.append(add_row([idx_m2], [-1.0], 0.0, 0.0))
        rd = add_row([idx_dn(b)], [-1.0], 0.0, 0.0); r_dn.append(rd); stage_pi_rows[b].append((rd, Dk.copy()))
        rm = add_row([idx_m1], [-1.0], 0.0, 0.0); r_m1.append(rm); stage_pi_rows[b].append((rm, x.copy()))

    r_Wphi = []
    for phi in [s_val - x, x - 1.0, w_tiny - Dn, L - z]:
        r0 = len(r_lo); v1 = np.where(diag_mask, phi[ii], 0.5 * phi[jj]); nz1 = (np.abs(v1) > 1e-12)
        rows.append((r0 + ii[nz1]).astype(np.int32)); cols.append(all_np[nz1]); vals.append(v1[nz1])
        v2 = 0.5 * phi[ii[off_mask]]; nz2 = (np.abs(v2) > 1e-12)
        rows.append((r0 + jj[off_mask][nz2]).astype(np.int32)); cols.append(off_cols[nz2]); vals.append(v2[nz2])
        r_lo.extend([-highspy.kHighsInf] * N); r_hi.extend([0.0] * N)
        r_Wphi.extend(range(r0, r0 + N))
    r_Wsq = [add_row(all_np, -u_sq[ii] * u_sq[jj], -highspy.kHighsInf, 0.0) for u_sq in sq_list]
    r_Wdn = add_row(np.append(all_np, idx_dn(S)), np.append(Dk_av, -1.0), 0.0, 0.0)
    r_Wm = add_row(np.append(all_np, idx_m), np.append(np.ones(NP), -1.0), 0.0, 0.0)
    r_finiteG = [add_row(np.append(all_np, idx_gS), np.append(Gk, -1.0), -highspy.kHighsInf, 0.0)
                 for Gk in [G_ind, G_cor, G_exact_0, G_exact_cor]]

    r_U = add_row(np.concatenate([all_np, np.array([idx_U, idx_E, idx_sigp, idx_sign], dtype=np.int32)]),
                  np.concatenate([weights[S] * c_KU, np.array([1.0, -1.0, -1.0, 1.0])]), -highspy.kHighsInf, 0.0)
    r_S = add_row(np.concatenate([all_np, np.array([idx_U, idx_E, idx_sigp, idx_sign], dtype=np.int32)]),
                  np.concatenate([weights[S] * (Sk_mid - Dk_av), np.array([-L53, L53 * 2.0 * s_val - 1.0, -1.0, 1.0])]), -highspy.kHighsInf, 0.0)
    r_blend = add_row([idx_E, idx_U, idx_V], [L1 * 2.0 * s_val, -L1, -1.0], -highspy.kHighsInf, 0.0)
    r_U2E = add_row([idx_U, idx_E], [1.0, -2.0], -highspy.kHighsInf, 0.0)

    po_rows = []
    for b in range(S - 1):
        for sgn, k_i in basis["po_specs"]:
            h2 = np.array([float(v) for v in basis["po_h2_rats"][(sgn, k_i)]])
            rp = len(r_lo); r_lo.append(-highspy.kHighsInf); r_hi.append(0.0)
            stage_pi_rows[b].append((rp, h2)); stage_pi_rows[b + 1].append((rp, -h2))
            po_rows.append((rp, b, sgn, k_i))

    ad_rows = []
    for (j_st, off_num), penalty_r in basis["ad_profiles"].items():
        c_dict = {}; stage_vecs = {}
        for k_st in range(j_st):
            gain = basis["ad_gain_cache"][(k_st, off_num)][1]
            wt_k = weights[k_st] + (0.5 * weights[j_st] if k_st + 1 == j_st else 0.0)
            if np.any(gain != 0): stage_vecs[k_st] = stage_vecs.get(k_st, np.zeros(N)) + wt_k * gain
        ej = np.zeros(N); ej[N - 1] = -float(penalty_r)
        stage_vecs[j_st] = stage_vecs.get(j_st, np.zeros(N)) + ej
        for k_st in range(j_st, S + 1):
            c_dict[idx_dn(k_st)] = c_dict.get(idx_dn(k_st), 0.0) + weights[k_st] * (-0.5 if k_st == j_st else -1.0)
        c_dict[idx_E] = c_dict.get(idx_E, 0.0) - 1.0
        ra = add_row(list(c_dict.keys()), list(c_dict.values()), -highspy.kHighsInf, 0.0)
        for k_st, sv in stage_vecs.items():
            if np.any(np.abs(sv) > 1e-13): stage_pi_rows[k_st].append((ra, sv))
        ad_rows.append((ra, j_st, off_num))

    aff_bank = np.array([[val / AFF_SCALE for val in row] for row in basis["aff_ints"]])
    hull_bank = np.array([[val / AFF_SCALE for val in row] for row in basis["hull_ints"]])

    def build_io_spec(b_cut, is_in, ch):
        j0 = b_cut + 1 if is_in else b_cut
        sc_dict = {idx_gS: 1.0, idx_V: 1.0, idx_E: -1.0, idx_dn(S): -1.0}
        pi_specs = {}
        if is_in:
            k_cand = int(ch[b_cut]); bv = aff_bank[k_cand]; curv = np.zeros(N); slope = 0.0
            for nd in range(1, N - 1):
                sl_l = (bv[nd] - bv[nd - 1]) / (x[nd] - x[nd - 1]); sl_r = (bv[nd + 1] - bv[nd]) / (x[nd + 1] - x[nd])
                slope += max(0.0, sl_l - sl_r); curv[nd + 1] = curv[nd] + slope * (x[nd + 1] - x[nd])
            pi_specs[b_cut] = pi_specs.get(b_cut, np.zeros(N)) + 0.5 * weights[b_cut] * bv
            sc_dict[idx_dn(b_cut)] = sc_dict.get(idx_dn(b_cut), 0.0) - 0.5 * weights[b_cut]
            if np.any(curv): pi_specs[b_cut + 1] = pi_specs.get(b_cut + 1, np.zeros(N)) - (weights[b_cut] / 8.0) * curv
            if b_cut > 0:
                pi_specs[b_cut - 1] = pi_specs.get(b_cut - 1, np.zeros(N)) + 0.5 * weights[b_cut] * hull_bank[k_cand] + (weights[b_cut] / 8.0) * curv
        hs = np.zeros(N)
        for c_st in range(j0, S):
            k_c = int(ch[c_st]); wt_c = weights[c_st]
            sc_dict[idx_dn(c_st)] = sc_dict.get(idx_dn(c_st), 0.0) - wt_c
            pi_specs[c_st] = pi_specs.get(c_st, np.zeros(N)) + wt_c * aff_bank[k_c]
            if j0 > 0: hs += wt_c * hull_bank[k_c]
        if j0 > 0: pi_specs[j0 - 1] = pi_specs.get(j0 - 1, np.zeros(N)) + hs
        return sc_dict, pi_specs

    stage_cols = [[] for _ in range(S)]; num_vars = off_lam0 + S * K0
    def add_col_entries(b, k_idx):
        pi_w = pool_pi[k_idx]; m2_w = pool_m2[k_idx]; u0_w = pool_u0[k_idx]; s0_w = pool_s0[k_idx]
        r_idx = [r_norm[b], r_m2[b], r_U, r_S]; v_idx = [1.0, m2_w, weights[b] * u0_w, weights[b] * s0_w]
        for r_id, vec_n in stage_pi_rows[b]:
            dot_v = float(vec_n @ pi_w)
            if abs(dot_v) > 1e-13: r_idx.append(r_id); v_idx.append(dot_v)
        return np.array(r_idx, dtype=np.int32), np.array(v_idx, dtype=float)

    added_stage_cols = set()
    for b in range(S):
        for k in range(K0):
            cid = off_lam0 + b * K0 + k; ri, vi = add_col_entries(b, k)
            rows.append(ri); cols.append(np.full(len(ri), cid, dtype=np.int32)); vals.append(vi)
            stage_cols[b].append((cid, k))
            added_stage_cols.add((b, round(pool_m2[k], 9), round(pool_u0[k], 9), round(pool_s0[k], 9)))

    io_rows = []; ch0 = tuple([0] * S); sc0, ps0 = build_io_spec(0, False, ch0)
    r0_c = list(sc0.keys()); r0_v = list(sc0.values())
    for b, vec_n in ps0.items():
        for cid, k in stage_cols[b]:
            dv_c = float(vec_n @ pool_pi[k])
            if abs(dv_c) > 1e-13: r0_c.append(cid); r0_v.append(dv_c)
    rb0 = add_row(r0_c, r0_v, -highspy.kHighsInf, 0.0)
    for b, vec_n in ps0.items(): stage_pi_rows[b].append((rb0, vec_n))
    io_rows.append((rb0, 0, False, ch0))

    R_all = np.concatenate(rows); C_all = np.concatenate(cols); V_all = np.concatenate(vals)
    master = highspy.Highs()
    master.setOptionValue("output_flag", False); master.setOptionValue("threads", 1)
    master.setOptionValue("solver", "ipm"); master.setOptionValue("small_matrix_value", 1e-12)
    A_m = csc_matrix((V_all, (R_all, C_all)), shape=(len(r_lo), num_vars))
    lp = highspy.HighsLp(); lp.num_col_ = num_vars; lp.num_row_ = len(r_lo)
    cost = np.zeros(num_vars); cost[idx_sigp] = 1.0; cost[idx_sign] = -1.0; lp.col_cost_ = cost
    lp.col_lower_ = np.zeros(num_vars); lp.col_upper_ = np.full(num_vars, highspy.kHighsInf)
    lp.row_lower_ = np.array(r_lo); lp.row_upper_ = np.array(r_hi)
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise; lp.a_matrix_.start_ = A_m.indptr; lp.a_matrix_.index_ = A_m.indices; lp.a_matrix_.value_ = A_m.data
    master.passModel(lp)
    del rows, cols, vals, R_all, C_all, V_all, A_m, lp; gc.collect()

    last_cols = 1; dual_lb = -1.0; sig = 0.0; is_full = False
    for it in range(max_iter):
        t0 = time.time()
        if it == 1: master.setOptionValue("solver", "simplex")
        master.run()
        assert master.getModelStatus() == highspy.HighsModelStatus.kOptimal
        t_mas = time.time() - t0
        sol = master.getSolution(); xv = np.array(sol.col_value); dv = np.array(sol.row_dual)
        sig = xv[idx_sigp] - xv[idx_sign]

        pi_mat = np.zeros((S, N))
        for b in range(S):
            for cid, k in stage_cols[b]:
                if xv[cid] > 1e-14: pi_mat[b] += xv[cid] * pool_pi[k]

        aff_scores = aff_bank @ pi_mat.T; hull_scores = hull_bank @ pi_mat.T
        bdg_tol = 4e-6 if it < 8 else (2e-6 if S <= 25 else 1.5e-6)
        cand_cuts = []
        for j0 in range(S):
            if j0 == 0: ch = np.argmax(aff_scores, axis=0); b_cut = 0; is_in = False
            else:
                bc = j0 - 1; ch = np.argmax(aff_scores + hull_scores[:, bc:bc+1], axis=0)
                ch[bc] = int(np.argmax(0.5 * aff_scores[:, bc] + (0.5 * hull_scores[:, bc - 1] if bc > 0 else 0.0)))
                b_cut = bc; is_in = True
            sc_d, ps_d = build_io_spec(b_cut, is_in, ch)
            lhs_v = sum(coef * xv[cid] for cid, coef in sc_d.items()) + sum(float(vec_n @ pi_mat[b]) for b, vec_n in ps_d.items())
            if lhs_v > bdg_tol: cand_cuts.append((lhs_v, b_cut, is_in, tuple(int(c) for c in ch), sc_d, ps_d))
        cand_cuts.sort(key=lambda t: -t[0])
        n_b = 0
        for lhs_v, b_cut, is_in, ch_t, sc_d, ps_d in cand_cuts[:(55 if it < 6 else 35)]:
            rc_ids = list(sc_d.keys()); rc_vals = list(sc_d.values())
            for b, vec_n in ps_d.items():
                for cid, k in stage_cols[b]:
                    dv_c = float(vec_n @ pool_pi[k])
                    if abs(dv_c) > 1e-13: rc_ids.append(cid); rc_vals.append(dv_c)
            new_r_id = master.getNumRow()
            master.addRow(-highspy.kHighsInf, 0.0, len(rc_ids), np.array(rc_ids, dtype=np.int32), np.array(rc_vals, dtype=float))
            for b, vec_n in ps_d.items(): stage_pi_rows[b].append((new_r_id, vec_n))
            io_rows.append((new_r_id, b_cut, is_in, ch_t)); n_b += 1

        vU = max(0.0, -float(dv[r_U])); vS = max(0.0, -float(dv[r_S]))
        stage_etas = np.array([float(dv[r_norm[b]]) for b in range(S)])
        stage_lam2s = np.array([float(dv[r_m2[b]]) for b in range(S)])
        stage_mus = np.zeros((S, N))
        for b in range(S):
            mu_b = np.zeros(N)
            for r_id, vec_n in stage_pi_rows[b]:
                if r_id < len(dv) and dv[r_id] != 0.0: mu_b += dv[r_id] * vec_n
            stage_mus[b] = mu_b

        if S <= 25 or it == max_iter - 1 or it >= 10 or (it >= 8 and n_b <= 2 and last_cols <= 10):
            price_stages = list(range(S)); is_full = True
        else:
            stride = max(1, S // 16); shift = it % stride
            price_stages = sorted(set(list(range(shift, S, stride)) + list(range(max(0, S - 22), S))))
            is_full = (len(price_stages) == S)

        t1 = time.time(); base_obj = vU * c_KU + vS * c_Sk
        min_rc = 0.0; sum_neg_rc = 0.0; new_templates_W = []
        for b in price_stages:
            mu_b = stage_mus[b]; lam2_b = stage_lam2s[b]; eta_b = stage_etas[b]
            cost_W = weights[b] * base_obj - 0.5 * (mu_b[ii] + mu_b[jj]) - lam2_b * xx_prod
            h_price.changeColsCost(NP, all_np, cost_W); h_price.run()
            assert h_price.getModelStatus() == highspy.HighsModelStatus.kOptimal
            W_new = np.array(h_price.getSolution().col_value)
            rc_b = float(cost_W @ W_new) - eta_b
            min_rc = min(min_rc, rc_b)
            if rc_b < 0.0: sum_neg_rc += rc_b
            if rc_b < -tol: new_templates_W.append((b, W_new))

        cand_per_stage = [[] for _ in range(S)]
        for b_src, Wn in new_templates_W:
            k_id = add_template(Wn)
            pi_w = pool_pi[k_id]; m2_w = pool_m2[k_id]; u0_w = pool_u0[k_id]; s0_w = pool_s0[k_id]
            rc_all = weights[:S] * (vU * u0_w + vS * s0_w) - (stage_mus @ pi_w) - stage_lam2s * m2_w - stage_etas
            target_bbs = set(int(bb) for bb in np.where(rc_all < -tol)[0])
            for bb_nb in range(max(0, b_src - 2), min(S, b_src + 2)): target_bbs.add(bb_nb)
            for bb in target_bbs:
                key = (bb, round(m2_w, 9), round(u0_w, 9), round(s0_w, 9))
                if key not in added_stage_cols: cand_per_stage[bb].append((float(rc_all[bb]), k_id, key))

        n_cols = 0
        for bb in range(S):
            if not cand_per_stage[bb]: continue
            cand_per_stage[bb].sort(key=lambda t: t[0])
            for rc_val, k_id, key in cand_per_stage[bb][:min(3 if it < 6 else 4, len(cand_per_stage[bb]))]:
                added_stage_cols.add(key); ri, vi = add_col_entries(bb, k_id)
                cid = master.getNumCol(); master.addCol(0.0, 0.0, highspy.kHighsInf, len(ri), ri, vi)
                stage_cols[bb].append((cid, k_id)); n_cols += 1

        dual_lb = sig + sum_neg_rc / S
        if verbose:
            rss_cur = psutil.Process(os.getpid()).memory_info().rss / (1024 * 1024)
            dlb_s = f" dualLB={dual_lb:+.8f}" if is_full else ""
            print(f"    it {it:2d}{'*' if is_full else ' '}: sig={sig:+.8f}{dlb_s} n={xv[idx_n]:.3f} m={xv[idx_m]:.3f} E={xv[idx_E]:.3f} vS={vS:.3f} bdg={n_b} +cols={n_cols} min_rc={min_rc:+.2e} RSS={rss_cur:.0f}MB ({t_mas:.2f}s+{time.time()-t1:.2f}s)", flush=True)

        if is_full and n_b == 0 and (n_cols == 0 or (dual_lb > 1.5e-6 and min_rc > -5e-5)):
            break
        last_cols = n_cols

    used_W = None
    if pool_W is not None:
        used_ids = sorted({k for b in range(S) for cid, k in stage_cols[b] if xv[cid] > 1e-8})
        used_W = [pool_W[k] for k in used_ids]

    return dict(
        sig=sig, dual_lb=dual_lb, xv=xv, dv=dv, h_price=h_price, master=master, used_W=used_W,
        r_row0=r_row0, r_norm=r_norm, r_m2=r_m2, r_dn=r_dn, r_m1=r_m1,
        r_Wphi=r_Wphi, r_Wsq=r_Wsq, r_Wdn=r_Wdn, r_Wm=r_Wm, r_finiteG=r_finiteG,
        r_U=r_U, r_S=r_S, r_blend=r_blend, r_U2E=r_U2E,
        po_rows=po_rows, ad_rows=ad_rows, io_rows=io_rows,
    )


def exact_curv_rat(x_rat, bv_int):
    N = len(x_rat); base = [F(val, AFF_SCALE) for val in bv_int]; curv = [F(0)] * N; slope = F(0)
    for nd in range(1, N - 1):
        sl_l = (base[nd] - base[nd - 1]) / (x_rat[nd] - x_rat[nd - 1])
        sl_r = (base[nd + 1] - base[nd]) / (x_rat[nd + 1] - x_rat[nd])
        slope += max(F(0), sl_l - sl_r); curv[nd + 1] = curv[nd] + slope * (x_rat[nd + 1] - x_rat[nd])
    return curv


def extract_certificate(basis, solve_res, verbose=True):
    import numpy as np
    import highspy

    ts = time.time()
    S = basis["S"]; x_rat = basis["x_rat"]; N = len(x_rat); NP = N * (N + 1) // 2
    weights = basis["weights_rat"]; Dk = basis["Dk"]
    dv = solve_res["dv"]; ii, jj = np.triu_indices(N); all_np = np.arange(NP, dtype=np.int32)

    vU = max(0, int(round(-float(dv[solve_res["r_U"]]) * SCALE)))
    vS = max(0, int(round(-float(dv[solve_res["r_S"]]) * SCALE)))
    vE = -(vU + vS)
    v_blend = max(0, int(round(-float(dv[solve_res["r_blend"]]) * SCALE)))
    v_U2E = max(0, int(round(-float(dv[solve_res["r_U2E"]]) * SCALE)))
    v_finiteG = [max(0, int(round(-float(dv[r_id]) * SCALE))) for r_id in solve_res["r_finiteG"]]

    po_mults = [[b, sgn, k_i, max(0, int(round(-float(dv[rp]) * SCALE)))]
                for rp, b, sgn, k_i in solve_res["po_rows"] if int(round(-float(dv[rp]) * SCALE)) > 0]
    ad_mults = [[j_st, off_num, max(0, int(round(-float(dv[ra]) * SCALE)))]
                for ra, j_st, off_num in solve_res["ad_rows"] if int(round(-float(dv[ra]) * SCALE)) > 0]

    io_mults = []; active_aff_ids = set()
    for r_id, b_cut, is_in, ch_t in solve_res["io_rows"]:
        if r_id < len(dv):
            v_io = max(0, int(round(-float(dv[r_id]) * SCALE)))
            if v_io > 0:
                io_mults.append([b_cut, 1 if is_in else 0, list(ch_t), v_io])
                j0 = b_cut + 1 if is_in else b_cut
                if is_in: active_aff_ids.add(ch_t[b_cut])
                for c_st in range(j0, S): active_aff_ids.add(ch_t[c_st])

    a_mults = [-int(round(float(dv[solve_res["r_m1"][b]]) * SCALE)) for b in range(S)]; a_mults[0] = -sum(a_mults[1:])
    b_mults = [-int(round(float(dv[solve_res["r_m2"][b]]) * SCALE)) for b in range(S)]; b_mults[0] = -sum(b_mults[1:])

    marg_aff = [[F(0)] * N for _ in range(S + 1)]
    for b, sgn, k_i, v_po in po_mults:
        h2 = basis["po_h2_rats"][(sgn, k_i)]
        for i in range(N): d = v_po * h2[i]; marg_aff[b][i] += d; marg_aff[b + 1][i] -= d
    for j_st, off_num, v_ad in ad_mults:
        penalty_r = basis["ad_profiles"][(j_st, off_num)]
        for k_st in range(j_st):
            gain_v = basis["ad_gain_cache"][(k_st, off_num)][0]
            wt_k = weights[k_st] + (weights[j_st] / 2 if k_st + 1 == j_st else F(0))
            for i in range(N): marg_aff[k_st][i] += v_ad * wt_k * gain_v[i]
        marg_aff[j_st][N - 1] -= v_ad * penalty_r
        for k_st in range(j_st, S + 1):
            wt_k = weights[k_st] * (F(1, 2) if k_st == j_st else F(1))
            for i in range(N): marg_aff[k_st][i] -= v_ad * wt_k * Dk[i]

    curv_cache = {}
    for b_cut, is_in, ch_l, v_io in io_mults:
        j0 = b_cut + 1 if is_in else b_cut
        for i in range(N): marg_aff[S][i] -= v_io * Dk[i]
        for c_st in range(j0, S):
            k_c = ch_l[c_st]; wt_c = weights[c_st]
            bv_int = basis["aff_ints"][k_c]; hu_int = basis["hull_ints"][k_c]
            for i in range(N):
                marg_aff[c_st][i] += v_io * wt_c * (F(bv_int[i], AFF_SCALE) - Dk[i])
                if j0 > 0: marg_aff[j0 - 1][i] += v_io * wt_c * F(hu_int[i], AFF_SCALE)
        if is_in:
            k_cand = ch_l[b_cut]; wt_b = weights[b_cut]
            bv_int = basis["aff_ints"][k_cand]; hu_int = basis["hull_ints"][k_cand]
            if k_cand not in curv_cache: curv_cache[k_cand] = exact_curv_rat(x_rat, bv_int)
            curv = curv_cache[k_cand]
            for i in range(N):
                marg_aff[b_cut][i] += v_io * (wt_b / 2) * (F(bv_int[i], AFF_SCALE) - Dk[i])
                marg_aff[b_cut + 1][i] -= v_io * (wt_b / 8) * curv[i]
                if b_cut > 0: marg_aff[b_cut - 1][i] += v_io * ((wt_b / 2) * F(hu_int[i], AFF_SCALE) + (wt_b / 8) * curv[i])

    h_price = solve_res["h_price"]
    c_KU_fl = basis["K_U_av_fl"]; Dk_fl = np.array([float(v) for v in Dk])
    c_Sk_fl = basis["Sk_high_fl"] - 0.5 * (Dk_fl[ii] + Dk_fl[jj])
    xx_prod_fl = basis["x_fl"][ii] * basis["x_fl"][jj]; x_av_fl = 0.5 * (basis["x_fl"][ii] + basis["x_fl"][jj])
    stage_row_mults, stage_sq_mults = [], []
    vU_f = vU / SCALE; vS_f = vS / SCALE
    for b in range(S):
        wb = float(weights[b]); ma_b = np.array([float(v) / SCALE for v in marg_aff[b]])
        cost_b = wb * (vU_f * c_KU_fl + vS_f * c_Sk_fl) + 0.5 * (ma_b[ii] + ma_b[jj]) + (a_mults[b] / SCALE) * x_av_fl + (b_mults[b] / SCALE) * xx_prod_fl
        h_price.changeColsCost(NP, all_np, cost_b); h_price.run()
        assert h_price.getModelStatus() == highspy.HighsModelStatus.kOptimal
        dv_b = h_price.getSolution().row_dual
        stage_row_mults.append([max(0, int(round(-float(dv_b[1 + k]) * SCALE))) for k in range(4 * N)])
        stage_sq_mults.append([max(0, int(round(-float(dv_b[1 + 4 * N + k]) * SCALE))) for k in range(4)])

    stage_row_mults.append([max(0, int(round(-float(dv[rid]) * SCALE))) for rid in solve_res["r_Wphi"]])
    stage_sq_mults.append([max(0, int(round(-float(dv[rid]) * SCALE))) for rid in solve_res["r_Wsq"]])

    export_ids = sorted(active_aff_ids | set(basis["sub_alt_ids"]))
    affines_dict = {
        str(k_id): dict(
            kind=basis["aff_specs"][k_id][0], pname=basis["aff_specs"][k_id][1],
            t0=[basis["aff_specs"][k_id][2].numerator, basis["aff_specs"][k_id][2].denominator],
            vals=basis["aff_ints"][k_id], hull=basis["hull_ints"][k_id],
        )
        for k_id in export_ids
    }

    cert = dict(
        version="Frankl-Round16-ExactCert-v1",
        target=[basis["p_rat"].numerator, basis["p_rat"].denominator],
        peel=[basis["z_rat"].numerator, basis["z_rat"].denominator],
        tiny=[basis["w_rat"].numerator, basis["w_rat"].denominator],
        rho=[basis["rho_rat"].numerator, basis["rho_rat"].denominator],
        stages=S, clockLengths=basis["clock_lens"], grid=basis["grid_int"],
        meshScale=MESH_SCALE, meshInt=basis["a_mesh_int"],
        unitX=UNIT_X, unitK=UNIT_K, fePhase=FE_PHASE, affScale=AFF_SCALE, priceScale=SCALE,
        kernels=dict(Sk_high=basis["k_Sk_high"], Sk_mid=basis["k_Sk_mid"], G_ind=basis["k_G_ind"], G_cor=basis["k_G_cor"]),
        phases={name: dict(vol=[vol.numerator, vol.denominator], amp_tag=name, f_int=basis["phase_f_ints"][name]) for name, vol, _ in basis["phase_defs"]},
        subAltIds=basis["sub_alt_ids"], affines=affines_dict,
        qFit=[[q.numerator, q.denominator] for q in basis["q_fit_rat"]],
        poSpecs=[[s, k] for s, k in basis["po_specs"]],
        multipliers=dict(
            vU=vU, vS=vS, vE=vE, vBlend=v_blend, vU2E=v_U2E, vFiniteG=v_finiteG,
            pairOrder=po_mults, adaptiveCharge=ad_mults, ioBudgets=io_mults,
            same=a_mults, same2=b_mults, stageRow=stage_row_mults, stageSq=stage_sq_mults,
        ),
    )
    if verbose:
        print(f"  [CERT EXTRACTED: {len(po_mults)} po, {len(ad_mults)} ad, {len(io_mults)} io, {len(affines_dict)} affines ({time.time()-ts:.2f}s)]", flush=True)
    return cert


def main():
    ap = argparse.ArgumentParser(description="Frankl Record Breaker & Pure-Rational Certificate Verifier")
    ap.add_argument("--verify-only", type=str, default=None, help="Verify saved .json.gz certificate (zero third-party imports)")
    ap.add_argument("--num", type=int, default=38513, help="Target frequency numerator (default 38513 -> 0.38513)")
    ap.add_argument("--den", type=int, default=100000, help="Target frequency denominator (default 100000)")
    ap.add_argument("--z-num", type=int, default=31); ap.add_argument("--z-den", type=int, default=100)
    ap.add_argument("--w-num", type=int, default=9);  ap.add_argument("--w-den", type=int, default=100)
    ap.add_argument("--rho-num", type=int, default=49); ap.add_argument("--rho-den", type=int, default=100)
    ap.add_argument("--stages", type=int, default=122)
    ap.add_argument("--out", type=str, default=r"C:\Users\rafal\odkrycia\exp_frankl_l8\astronage_record_breaker_cert.json.gz")
    args = ap.parse_args()

    if args.verify_only:
        with gzip.open(args.verify_only, "rb") as f:
            raw = f.read()
        sha = hashlib.sha256(raw).hexdigest()
        cert = json.loads(raw.decode("utf-8"))
        del raw
        print(f"Loaded {args.verify_only} (sha256={sha})", flush=True)
        ver = verify_exact_certificate(cert, verbose=True)
        print("FINAL VERDICT:", "ACCEPT" if ver["accepted"] else "REJECT", f"target={ver['p_rat']} eta_cert={ver['eta_cert']}", flush=True)
        sys.exit(0 if ver["accepted"] else 1)

    p_rat = F(args.num, args.den); z_rat = F(args.z_num, args.z_den); w_rat = F(args.w_num, args.w_den); rho_rat = F(args.rho_num, args.rho_den)
    print(f"=== Frankl Record Breaker: target={p_rat} ({float(p_rat):.7f}) vs Astronage 770181/2000000 (0.3850905) ===", flush=True)
    basis = build_rational_basis(p_rat, z_rat, w_rat, rho_rat, S=args.stages, verbose=True)

    seed_W = None
    if args.stages > 25:
        print("=== Phase 1: S=20 warm-start extreme template discovery ===", flush=True)
        basis_20 = rebind_basis_for_S(basis, 20)
        res20 = solve_dw_cert(basis_20, max_iter=18, collect_used_W=True, verbose=True)
        seed_W = res20["used_W"]
        print(f"Warm-start extracted {len(seed_W)} extreme W templates from S=20.", flush=True)
        del res20, basis_20; gc.collect()

    print(f"=== Phase 2: S={args.stages} full exact solve ===", flush=True)
    res = solve_dw_cert(basis, max_iter=24, seed_templates_W=seed_W, verbose=True)
    del seed_W; gc.collect()
    print(f"SOLVE COMPLETE: sig={res['sig']:+.8f} dualLB={res['dual_lb']:+.8f}", flush=True)
    if res["dual_lb"] <= 0:
        print("REJECT: dualLB <= 0; increase margin or stages.", flush=True)
        sys.exit(1)

    cert = extract_certificate(basis, res, verbose=True)
    del basis, res; gc.collect()

    raw_bytes = json.dumps(cert, separators=(",", ":")).encode("utf-8")
    with gzip.open(args.out, "wb", compresslevel=6) as f:
        f.write(raw_bytes)
    sha = hashlib.sha256(raw_bytes).hexdigest()
    del raw_bytes, cert; gc.collect()
    print(f"Saved certificate: {args.out} ({os.path.getsize(args.out)} bytes, sha256={sha})", flush=True)

    # Reload from disk cleanly and verify using pure stdlib Fractions/int
    with gzip.open(args.out, "rb") as f:
        cert_disk = json.loads(f.read().decode("utf-8"))
    ver = verify_exact_certificate(cert_disk, verbose=True)
    print("FINAL VERDICT:", "ACCEPT" if ver["accepted"] else "REJECT", f"target={ver['p_rat']} eta_cert={ver['eta_cert']}", flush=True)
    sys.exit(0 if ver["accepted"] else 1)


if __name__ == "__main__":
    main()
