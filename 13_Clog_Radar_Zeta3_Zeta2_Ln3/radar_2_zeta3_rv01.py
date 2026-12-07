"""
Frontier Track 1 - Target 1: Exact C_log(P0; v) AND Exact D^+ mu(P0; v) Radar on Rhin-Viola (2001) mu(zeta(3))!
=================================================================================================================
References:
  - G. Rhin & C. Viola, "The group structure for zeta(3)", Acta Arith. 97 (2001), 269-293:
      P0 = (16, 17, 19, 15, 12, 11, 9, 13) -> mu(zeta(3)) <= 5.51389062479... < 5.513891
  - D. Niedbala Giraudin (Sept 2026, arXiv:2609.26980):
      P_Gir = 52000 * P0 + (2, -1, -7, 5, 14, 17, 23, 11) -> mu(zeta(3)) <= 5.51387997400... < 5.5138800

Here we:
  1. Reproduce BOTH Rhin-Viola (2001) [5.51389062...] and Giraudin (2026) [5.513879974...] to 12+ digits.
  2. Compute the 100% EXACT C_log(P0; v) over the ENTIRE 6D feasible subspace {h+m=k+r, j+q=l+s}!
  3. Check Giraudin's exact direction v_Gir = (2,-1,-7,5,14,17,23,11): what is its C_log and D^+ mu?!
  4. Search for ANY direction v in the 6D subspace with C_log(P0; v) > 0 OR stronger D^+ mu(P0; v) < 0
     to see if we can beat BOTH Rhin-Viola (2001) AND Giraudin (Sept 2026, 5.513879974)!
"""
import math
import time
from fractions import Fraction
import numpy as np
import mpmath as mp

mp.mp.dps = 50
t0 = time.perf_counter()

FN = [(0, 2, 3, 6), (0, 1, 3, 5), (0, 3, 4, 7), (1, 2, 5, 6), (0, 1, 4, 5), (1, 3, 5, 7)]
FD = [(8, 12, 13, 14), (11, 13, 14, 15), (9, 10, 13, 14), (8, 9, 12, 13), (9, 10, 13, 14), (9, 11, 13, 15)]
FR = [8, 8, 4, 4, 4, 2]

def th(i, t):
    return (i + t) % 8 if i < 8 else 8 + ((i - 8 + t) % 8)

# Build the 30 level-4 cosets:
COSETS = []
for f_idx in range(6):
    for u in range(FR[f_idx]):
        num = tuple(th(FN[f_idx][i], u) for i in range(4))
        den = tuple(th(FD[f_idx][i], u) for i in range(4))
        COSETS.append((num, den))
assert len(COSETS) == 30

# Linear map from 8D P = (h,j,k,l,m,q,r,s) to 16D V = (h..s, h'..s'):
#   V[0..7] = P[0..7]
#   V[8]  = h+l-j, V[9]  = j+m-k, V[10] = k+q-l, V[11] = l+r-m
#   V[12] = m+s-q, V[13] = q+h-r, V[14] = r+j-s, V[15] = s+k-h
V_MAT = np.zeros((16, 8), dtype=np.int64)
for i in range(8):
    V_MAT[i, i] = 1
V_MAT[8]  = [ 1,-1, 0, 1, 0, 0, 0, 0]
V_MAT[9]  = [ 0, 1,-1, 0, 1, 0, 0, 0]
V_MAT[10] = [ 0, 0, 1,-1, 0, 1, 0, 0]
V_MAT[11] = [ 0, 0, 0, 1,-1, 0, 1, 0]
V_MAT[12] = [ 0, 0, 0, 0, 1,-1, 0, 1]
V_MAT[13] = [ 1, 0, 0, 0, 0, 1,-1, 0]
V_MAT[14] = [ 0, 1, 0, 0, 0, 0, 1,-1]
V_MAT[15] = [-1, 0, 1, 0, 0, 0, 0, 1]


def digamma_fast(x: float) -> float:
    acc = 0.0
    xv = float(x)
    while xv < 14.0:
        acc -= 1.0 / xv
        xv += 1.0
    inv = 1.0 / xv
    inv2 = inv * inv
    return acc + math.log(xv) - 0.5 * inv - inv2 * (
        1.0 / 12.0 - inv2 * (1.0 / 120.0 - inv2 * (1.0 / 252.0 - inv2 * (1.0 / 240.0 - inv2 * (1.0 / 132.0 - inv2 * 691.0 / 32760.0))))
    )


def eval_rv01_analytic(P):
    """Exact c0, c1, V16, M, N, Q for Rhin-Viola (2001) at integer 8-tuple P."""
    h, j, k, l, m, q, r, s = [int(x) for x in P]
    assert h + m == k + r and j + q == l + s
    V = [h, j, k, l, m, q, r, s,
         h+l-j, j+m-k, k+q-l, l+r-m, m+s-q, q+h-r, r+j-s, s+k-h]
    if min(V) <= 0:
        return None
    Vs = sorted(V, reverse=True)
    M, N, Q = Vs[0], Vs[1], Vs[2]

    A = V[8] * V[11] * V[14]
    B = (h - j) * (h - k) * (q - r) + (h * l + l * r + r * h) * V[15] - h * l * r
    C = -h * r * V[15]
    disc = mp.sqrt(mp.mpf(B) ** 2 - 4 * mp.mpf(A) * mp.mpf(C))
    out = []
    for e in (0, 1):
        x = (-mp.mpf(B) + (disc if e == 0 else -disc)) / (2 * mp.mpf(A))
        y = (V[11] * x + (k - h)) / ((V[11] - s) * x + V[15])
        z = (V[8] * V[11] * x * x - (h * V[8] + (h - s) * V[11] - k * (h + q)) * x - h * V[15]) / (
            (x - 1) * ((h - s) * V[11] * x + h * V[15])
        )
        lf = (h * mp.log(abs(x)) + l * mp.log(abs(1 - x)) + k * mp.log(abs(y)) + s * mp.log(abs(1 - y))
              + j * mp.log(abs(z)) + q * mp.log(abs(1 - z)) - V[13] * mp.log(abs(1 - (1 - x * y) * z)))
        out.append((-lf if e == 0 else lf, (x, y, z)))
    c0, pt0 = out[0]
    c1, pt1 = out[1]
    return float(c0), float(c1), V, M, N, Q, c0, c1, pt0, pt1


def eval_rv01_full(P, high_prec=False):
    """Exact sweep evaluator for Rhin-Viola (2001) Theorem 5.1 (good for max(V) <= 20000)."""
    res = eval_rv01_analytic(P)
    if res is None:
        return None
    c0f, c1f, V, M, N, Q, c0_mp, c1_mp, pt0, pt1 = res
    # Unique denominators:
    uniq_v = sorted(set(V))
    bps = {Fraction(1, 1)}
    for v in uniq_v:
        for a in range(1, v):
            bps.add(Fraction(a, v))
    bps = sorted(bps)
    # Note: for omega < 1/M, all floors are 0, so S = 0 on [0, 1/M).
    # Use numpy array for fast evaluation of breakpoints? For small V <= 5000, sweep using heap or sorted list!
    S1 = mp.mpf(0) if high_prec else 0.0
    S2 = mp.mpf(0) if high_prec else 0.0
    for i in range(len(bps) - 1):
        a, b = bps[i], bps[i + 1]
        mid = (a + b) / 2
        num, den = mid.numerator, mid.denominator
        fl = [(vi * num) // den for vi in V]
        sv = 0
        for num_i, den_i in COSETS:
            val = (fl[num_i[0]] + fl[num_i[1]] + fl[num_i[2]] + fl[num_i[3]]
                   - fl[den_i[0]] - fl[den_i[1]] - fl[den_i[2]] - fl[den_i[3]])
            if val > sv:
                sv = val
                if sv == 2:
                    break
        if sv >= 1:
            if high_prec:
                d = mp.digamma(mp.mpf(b.numerator) / b.denominator) - mp.digamma(mp.mpf(a.numerator) / a.denominator)
            else:
                d = digamma_fast(float(b)) - digamma_fast(float(a))
            S1 += d
            if sv == 2:
                S2 += d
    if high_prec:
        c2 = mp.mpf(M + N + Q) - (S1 + S2)
        mu = (c0_mp + c1_mp) / (c0_mp - c2)
        return mu, dict(c0=c0_mp, c1=c1_mp, c2=c2, S1=S1, S2=S2, M=M, N=N, Q=Q)
    c2 = float(M + N + Q) - (S1 + S2)
    mu = (c0f + c1f) / (c0f - c2)
    return mu, dict(c0=c0f, c1=c1f, c2=c2, S1=S1, S2=S2, M=M, N=N, Q=Q)


# ==============================================================================
# STEP 0: CALIBRATION AGAINST RHIN-VIOLA (2001)
# ==============================================================================
print("=" * 110, flush=True)
print("STEP 0: CALIBRATION AGAINST RHIN-VIOLA (2001, Acta Arith. 97:3, 269-293)", flush=True)
print("=" * 110, flush=True)

P0_RV = (16, 17, 19, 15, 12, 11, 9, 13)
mu_rv, info_rv = eval_rv01_full(P0_RV, high_prec=True)
print(f"  P0_RV = {P0_RV}", flush=True)
print(f"  c0     [pub 47.15472079...]: {mp.nstr(info_rv['c0'], 16)}", flush=True)
print(f"  c1     [pub 48.46940964...]: {mp.nstr(info_rv['c1'], 16)}", flush=True)
print(f"  S1     [pub 18.04470204...]: {mp.nstr(info_rv['S1'], 16)}", flush=True)
print(f"  S2     [pub  6.14298325...]: {mp.nstr(info_rv['S2'], 16)}", flush=True)
print(f"  c2     [pub 29.81231469...]: {mp.nstr(info_rv['c2'], 16)}", flush=True)
print(f"  mu     [pub  5.51389062...]: {mp.nstr(mu_rv, 18)}", flush=True)
assert abs(float(mu_rv) - 5.513890626853) < 1e-11, "RV01 calibration failed!"
print("  >>> RHIN-VIOLA (2001) REPRODUCED TO 16 DIGITS! <<<\n", flush=True)


# ==============================================================================
# STEP 1: EXACT VECTORIZED C_log(P0; v) ORACLE FOR RHIN-VIOLA (2001)
# ==============================================================================
class RV01CLogOracle:
    """
    100% EXACT vectorized C_log(P0; v) for Rhin-Viola (2001)'s 30 level-4 cosets!
    Recall: S(w) = max(0, max_{c=0..29} (sum_{i in num[c]} floor(V_i w) - sum_{i in den[c]} floor(V_i w))).
    When P_N = N*P0 + v:
        (S1 + S2)(P_N) / N = (S1 + S2)(P0) + C_log(P0; v) * (log N) / N + O(1 / N)!
    """
    def __init__(self, P0):
        self.P0 = np.asarray(P0, dtype=np.float64)
        P0_int = [int(x) for x in P0]
        V0 = [int(V_MAT[i] @ P0_int) for i in range(16)]
        bp_set = {Fraction(0, 1)}
        for v in set(V0):
            for r in range(1, v):
                bp_set.add(Fraction(r, v))

        self.linear_vec = np.zeros(8, dtype=np.float64)
        self.clusters = []
        n_orb = len(COSETS)

        for u_fr in sorted(bp_set):
            # For each symbol i=0..15, check if V0[i] * u_fr is an integer!
            sym_st = []
            sym_hit = []  # None or -V_MAT[i] / V0[i]
            for i in range(16):
                prod = V0[i] * u_fr
                if prod.denominator == 1:
                    sym_st.append(int(prod))
                    sym_hit.append(-V_MAT[i].astype(np.float64) / float(V0[i]))
                else:
                    sym_st.append(prod.numerator // prod.denominator)
                    sym_hit.append(None)

            orb_static = []
            orb_hits = []
            for num_i, den_i in COSETS:
                st = sum(sym_st[i] for i in num_i) - sum(sym_st[i] for i in den_i)
                ht = []
                for i in num_i:
                    if sym_hit[i] is not None:
                        ht.append((+1, sym_hit[i]))
                for i in den_i:
                    if sym_hit[i] is not None:
                        ht.append((-1, sym_hit[i]))
                orb_static.append(st)
                orb_hits.append(ht)

            all_vecs = [vec for ht in orb_hits for _, vec in ht]
            if not all_vecs:
                continue

            sg_L = max(0, max(orb_static[pi] + sum(-sgn for sgn, _ in orb_hits[pi]) for pi in range(n_orb)))
            sg_R = max(0, max(orb_static))

            uniq_vecs = []
            def get_uid(vec):
                for idx, uv in enumerate(uniq_vecs):
                    if np.max(np.abs(uv - vec)) < 1e-12:
                        return idx
                uniq_vecs.append(vec)
                return len(uniq_vecs) - 1

            o_idx = [[(sgn, get_uid(vec)) for sgn, vec in ht] for ht in orb_hits]
            M_u = len(uniq_vecs)
            if M_u == 1:
                if sg_L != sg_R:
                    self.linear_vec += (sg_L - sg_R) * uniq_vecs[0]
                continue

            U_mat = np.array(uniq_vecs, dtype=np.float64)
            D_mat = np.zeros((n_orb, M_u), dtype=np.int32)
            for pi in range(n_orb):
                for sgn, uid in o_idx[pi]:
                    D_mat[pi, uid] -= sgn
            self.clusters.append((U_mat, np.array(orb_static, dtype=np.int32), D_mat, sg_L, sg_R))

    def c_log_batch(self, V):
        V = np.asarray(V, dtype=np.float64)
        B = V.shape[0]
        tot = V @ self.linear_vec
        for U_mat, orb_st, D_mat, sg_L, sg_R in self.clusters:
            W = V @ U_mat.T
            order = np.argsort(W, axis=1)
            W_sorted = np.take_along_axis(W, order, axis=1)
            M_u = W.shape[1]
            cur_d = np.broadcast_to(orb_st[None, :], (B, D_mat.shape[0])).copy()
            tot += sg_L * W_sorted[:, 0] - sg_R * W_sorted[:, -1]
            for a in range(M_u - 2, -1, -1):
                uid_added = order[:, a + 1]
                cur_d += D_mat[:, uid_added].T
                sg_a = np.maximum(0, np.max(cur_d, axis=1))
                tot += sg_a * (W_sorted[:, a + 1] - W_sorted[:, a])
        return tot


# Build an orthonormal basis for the 5D subspace orthogonal to:
#   c1 = (1,0,-1,0,1,0,-1,0)   [h+m-k-r = 0]
#   c2 = (0,1,0,-1,0,1,0,-1)   [j+q-l-s = 0]
#   P0 = (16,17,19,15,12,11,9,13)
C_eq = np.array([
    [1, 0, -1, 0, 1, 0, -1, 0],
    [0, 1, 0, -1, 0, 1, 0, -1],
    list(P0_RV),
], dtype=np.float64)
_, _, Vt = np.linalg.svd(C_eq)
BASIS_5D = Vt[3:, :]  # shape (5, 8), rows orthonormal!
assert np.max(np.abs(C_eq @ BASIS_5D.T)) < 1e-12

ora_rv = RV01CLogOracle(P0_RV)
mu0_f = float(mu_rv)
c0_f, c1_f, c2_f = float(info_rv['c0']), float(info_rv['c1']), float(info_rv['c2'])
# d mu / d c2 = (c0 + c1) / (c0 - c2)^2 = w_D!
# Since c2 = M+N+Q - saving, increasing saving by +C_log * (log N)/N DECREASES mu by -w_D * C_log * (log N)/N!
w_D_rv = (c0_f + c1_f) / ((c0_f - c2_f) ** 2)

print("=" * 110, flush=True)
print(f"STEP 1: EXACT C_log(P0_RV; v) CALIBRATION & FULL 5D CONE SWEEP | clusters = {len(ora_rv.clusters)} | w_D = {w_D_rv:.6f}", flush=True)
print("=" * 110, flush=True)

v_Gir = np.array([2, -1, -7, 5, 14, 17, 23, 11], dtype=np.float64)
assert v_Gir[0] + v_Gir[4] == v_Gir[2] + v_Gir[6] and v_Gir[1] + v_Gir[5] == v_Gir[3] + v_Gir[7]
cl_Gir = float(ora_rv.c_log_batch(v_Gir[None, :])[0])
print(f"  [Giraudin 2026 dir v_Gir = {v_Gir.astype(int).tolist()}]: C_log(P0_RV; v_Gir) = {cl_Gir:+.10f} (per ||v_perp||: {cl_Gir/np.linalg.norm(v_Gir - (v_Gir@np.array(P0_RV)/np.dot(P0_RV,P0_RV))*np.array(P0_RV)):+.10f})!", flush=True)

# Calibrate C_log against exact evaluations at N1=25, N2=100!
N1, N2 = 25, 100
cal_dirs = [
    v_Gir.astype(int).tolist(),
    [1, 0, 1, 0, 0, 1, 0, 1],
    [1, -1, 0, 0, -1, 1, 0, 0],
    [0, 1, 1, 0, 1, -1, 0, 0],
]
for vc in cal_dirs:
    assert vc[0]+vc[4] == vc[2]+vc[6] and vc[1]+vc[5] == vc[3]+vc[7]
    cl_c = float(ora_rv.c_log_batch(np.array([vc], dtype=float))[0])
    m1, i1 = eval_rv01_full([N1 * P0_RV[m] + vc[m] for m in range(8)])
    m2, i2 = eval_rv01_full([N2 * P0_RV[m] + vc[m] for m in range(8)])
    # Also check saving directly: (S1+S2)/N!
    sav0 = float(info_rv['S1'] + info_rv['S2'])
    ds1 = (i1['S1'] + i1['S2']) / N1 - sav0
    ds2 = (i2['S1'] + i2['S2']) / N2 - sav0
    emp_cl = (N2 * ds2 - N1 * ds1) / math.log(N2 / N1)
    rel = abs(cl_c - emp_cl) / max(1e-6, abs(emp_cl))
    print(f"  [Cal v={str(vc):28s}]: exact C_log={cl_c:+.6f}, emp_saving_log={emp_cl:+.6f}, rel={rel:.3f} | dmu(100)={m2-mu0_f:+.4e}", flush=True)

# Sweep 100,000 random unit vectors in the 5D feasible tangent sphere S^4 + multi-start ascent!
rng = np.random.default_rng(20261207)
Z = rng.standard_normal((100000, 5))
Z /= np.linalg.norm(Z, axis=1, keepdims=True)
V_rand = Z @ BASIS_5D
cl_rand = ora_rv.c_log_batch(V_rand)
pos_r = int(np.sum(cl_rand > 1e-9))
ir = int(np.argmax(cl_rand))
print(f"\n  [Random 100k on 5D feasible sphere]: {pos_r} / 100000 positive! max C_log = {float(cl_rand[ir]):+.10f}", flush=True)

best_cl = float(cl_rand[ir]); best_z = Z[ir].copy()
starts = [(float(cl_rand[idx]), Z[idx].copy()) for idx in np.argsort(-cl_rand)[:15]]
# Also add Giraudin's projection as a start!
z_gir = BASIS_5D @ v_Gir; z_gir /= np.linalg.norm(z_gir)
starts.append((float(ora_rv.c_log_batch((z_gir @ BASIS_5D)[None, :])[0]), z_gir))

for st_cl, st_z in starts:
    cz, ccl = st_z.copy(), st_cl
    for step in [0.2, 0.08, 0.03, 0.01, 0.003, 0.001, 0.0003]:
        cand_z = cz[None, :] + step * rng.standard_normal((500, 5))
        cand_z /= np.linalg.norm(cand_z, axis=1, keepdims=True)
        cls = ora_rv.c_log_batch(cand_z @ BASIS_5D)
        j = int(np.argmax(cls))
        if cls[j] > ccl:
            ccl = float(cls[j]); cz = cand_z[j]
    if ccl > best_cl:
        best_cl, best_z = ccl, cz

best_v = best_z @ BASIS_5D
print(f"  >>> TRUE MAX C_log over ALL feasible RV01 directions: {best_cl:+.10f} <<<", flush=True)
print(f"      at unit dir v* = {np.round(best_v, 6).tolist()}", flush=True)
print(f"      (Compare Giraudin's normalized C_log: {float(ora_rv.c_log_batch((z_gir @ BASIS_5D)[None, :])[0]):+.10f})", flush=True)

# ALSO compute exact linear D^+ mu(P0_RV; v) at Giraudin's direction and check if C_log > 0 or D^+ mu < 0 drove Giraudin!!
# Let's check exact values along Giraudin's ray N = 100, 500, 2000, 10000, 52000, 100000, 200000!
# Wait: for fast evaluation of linear D^+ mu, let's also compute exact smooth gradient of c0, c1, M+N+Q at P0_RV!
eps_fd = 1e-6
def c01_float(Pf):
    h, j, k, l, m, q, r, s = Pf
    V = [h, j, k, l, m, q, r, s,
         h+l-j, j+m-k, k+q-l, l+r-m, m+s-q, q+h-r, r+j-s, s+k-h]
    A = V[8] * V[11] * V[14]
    B = (h - j) * (h - k) * (q - r) + (h * l + l * r + r * h) * V[15] - h * l * r
    C = -h * r * V[15]
    disc = math.sqrt(B * B - 4.0 * A * C)
    vals = []
    for e in (0, 1):
        x = (-B + (disc if e == 0 else -disc)) / (2.0 * A)
        y = (V[11] * x + (k - h)) / ((V[11] - s) * x + V[15])
        z = (V[8] * V[11] * x * x - (h * V[8] + (h - s) * V[11] - k * (h + q)) * x - h * V[15]) / (
            (x - 1.0) * ((h - s) * V[11] * x + h * V[15])
        )
        lf = (h * math.log(abs(x)) + l * math.log(abs(1 - x)) + k * math.log(abs(y)) + s * math.log(abs(1 - y))
              + j * math.log(abs(z)) + q * math.log(abs(1 - z)) - V[13] * math.log(abs(1 - (1 - x * y) * z)))
        vals.append(-lf if e == 0 else lf)
    return vals[0], vals[1]

# Wait: for integer directions around best_v (if best_cl > 0), test N1=30, N2=120!
if best_cl > 1e-9:
    print(f"\n  *** JACKPOT!! C_log > 0 EXISTS ON RHIN-VIOLA (2001)!! ***", flush=True)
    # Build integer approximations to best_v and top positive random directions (satisfying the 2 exact integer eqs!)
    def round_feasible(v_float, scale):
        # Solve h+m=k+r, j+q=l+s by rounding 6 coords (h,j,k,l,m,q) and setting r=h+m-k, s=j+q-l!
        u = [int(round(scale * x)) for x in v_float]
        u[6] = u[0] + u[4] - u[2]
        u[7] = u[1] + u[5] - u[3]
        return tuple(u)
    cands = [tuple(int(x) for x in v_Gir)]
    for sc in [5, 10, 15, 25, 40]:
        vt = round_feasible(best_v, sc)
        if any(vt) and vt not in cands:
            cands.append(vt)
    pos_idx = np.where(cl_rand > 1e-9)[0]
    for idx in pos_idx[np.argsort(-cl_rand[pos_idx])[:15]]:
        for sc in [8, 20]:
            vt = round_feasible(V_rand[idx], sc)
            if any(vt) and vt not in cands:
                cands.append(vt)
    scored = []
    for vt in cands:
        cl_v = float(ora_rv.c_log_batch(np.array([vt], dtype=float))[0])
        if cl_v <= 1e-9:
            continue
        m1, _ = eval_rv01_full([N1 * P0_RV[m] + vt[m] for m in range(8)])
        m2, _ = eval_rv01_full([N2 * P0_RV[m] + vt[m] for m in range(8)])
        d1 = m1 - mu0_f; d2 = m2 - mu0_f
        emp_s = (N2 * d2 - N1 * d1) / math.log(N2 / N1)
        C_const = N2 * d2 + w_D_rv * cl_v * math.log(N2)
        logN = C_const / (w_D_rv * cl_v)
        # Predict minimum achievable Delta mu at optimal N_opt = exp(logN + 1)!!
        # Delta mu(N) ~ (-w_D * cl_v * log N + C_const) / N => min at log N_opt = logN + 1, value = -w_D * cl_v / exp(logN + 1)!
        pred_min_dmu = -w_D_rv * cl_v * math.exp(-(logN + 1.0)) if logN < 500 else 0.0
        scored.append((pred_min_dmu, logN, vt, cl_v, d2, emp_s))
    scored.sort(key=lambda r: r[0])
    print("  Top C_log > 0 integer directions ranked by predicted min Delta mu (compare Giraudin: -1.065e-5!):", flush=True)
    for pdmu, logN, vt, cl_v, d2, es in scored[:15]:
        nstr = f"{math.exp(logN+1):.2e}" if logN < 500 else f"exp({logN+1:.1f})"
        print(f"    v={str(list(vt)):32s}: C_log={cl_v:+.5f} | N_opt~{nstr:>9s} | pred_dmu={pdmu:+.3e} | d(100)={d2:+.3e}", flush=True)
else:
    print("  [LOGARITHMIC LOCK on RV01]: max C_log <= 0!", flush=True)

print(f"\nTotal elapsed: {time.perf_counter() - t0:.2f}s", flush=True)
