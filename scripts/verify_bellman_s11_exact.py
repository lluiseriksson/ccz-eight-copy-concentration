"""
Exact zero-float integer Bellman verification of Theorem 5a:
Global parity-sector optimality p_{S_11}^{Stab} = 12/14 (= m_3(psi) across all 3 sectors)
over ALL 4095 nontrivial 6-qubit Paulis (153 S_4 x Z_2 Clifford symmetry orbits)
on the joint 2-dimensional subspace span(|v_11>, |w_bad>).

Uses ONLY exact Python int / Fraction / NumPy int64 Gaussian-integer arithmetic.
Zero floats, zero complex128, zero tolerances.
"""
from fractions import Fraction
from collections import Counter
from multiprocessing import Pool
import itertools
import json
import os
import time
import numpy as np


def walsh_int(n):
    dim = 1 << n
    ix = np.arange(dim, dtype=np.int64)
    M = ix[:, None] & ix[None, :]
    par = np.zeros((dim, dim), dtype=np.int64)
    while np.any(M):
        par ^= (M & 1)
        M >>= 1
    W = 1 - 2 * par
    M2 = ix[:, None] & ix[None, :]
    pop = np.zeros((dim, dim), dtype=np.int64)
    while np.any(M2):
        pop += (M2 & 1)
        M2 >>= 1
    return W, pop


W_TBL = {}
POP_TBL = {}
IX_TBL = {}
for _n in (3, 4, 5, 6):
    W_TBL[_n], POP_TBL[_n] = walsh_int(_n)
    IX_TBL[_n] = np.arange(1 << _n, dtype=np.int64)


def pauli_exps_int(vre, vim, n):
    """Exact integer matrix E[a, b] = <v | (-i)^(a.b) Z^a X^b | v> (real, since P is Hermitian)."""
    assert vre.dtype == np.int64 and vim.dtype == np.int64
    assert int(np.max(np.abs(vre))) < (1 << 27) and int(np.max(np.abs(vim))) < (1 << 27), "int64 overflow guard"
    ix = IX_TBL[n]
    sh_re = vre[ix[None, :] ^ ix[:, None]]
    sh_im = vim[ix[None, :] ^ ix[:, None]]
    prod_re = vre[None, :] * sh_re + vim[None, :] * sh_im
    prod_im = vre[None, :] * sh_im - vim[None, :] * sh_re
    W = W_TBL[n]
    E_re = W @ prod_re.T
    E_im = W @ prod_im.T
    pop = POP_TBL[n] % 4
    out = np.empty_like(E_re)
    m0 = pop == 0
    m1 = pop == 1
    m2 = pop == 2
    m3 = pop == 3
    out[m0] = E_re[m0]
    out[m1] = E_im[m1]
    out[m2] = -E_re[m2]
    out[m3] = -E_im[m3]
    return out


def is_ccz_3_exact(vre, vim):
    # By Parseval's identity on 3 qubits (sum_{P} <P>^2 = 8), c1 == 1 and ch == 28
    # uniquely forces 1 + 28*(1/4) = 8, hence all remaining 35 Paulis have <P> = 0.
    assert vre.dtype == np.int64 and vim.dtype == np.int64
    assert int(np.max(np.abs(vre))) < (1 << 27) and int(np.max(np.abs(vim))) < (1 << 27), "int64 overflow guard"
    nrm = int(np.sum(vre * vre + vim * vim))
    if nrm == 0:
        return False
    E = np.abs(pauli_exps_int(vre, vim, 3))
    c1 = int(np.sum(E == nrm))
    ch = int(np.sum(2 * E == nrm))
    return (c1 == 1) and (ch == 28)


def reduce_exact(vre, vim, wre, wim, denom, a, b, n, eig):
    """Exact Gaussian-integer Pauli projection and Clifford qubit reduction from n -> n-1 qubits.
    True norm^2 of v is (sum(vre^2+vim^2)) / denom.
    """
    assert int(np.max(np.abs(vre))) < (1 << 26) and int(np.max(np.abs(vim))) < (1 << 26), "int64 overflow guard"
    ix = IX_TBL[n]
    W = W_TBL[n]
    p_ab = int(POP_TBL[n][a, b] % 4)
    Wa = W[a]

    def proj_one(re, im):
        sh_re = re[ix ^ b] * Wa
        sh_im = im[ix ^ b] * Wa
        if p_ab == 0:
            pre, pim = sh_re, sh_im
        elif p_ab == 1:
            pre, pim = sh_im, -sh_re
        elif p_ab == 2:
            pre, pim = -sh_re, -sh_im
        else:
            pre, pim = -sh_im, sh_re
        if eig == 1:
            return re + pre, im + pim
        return re - pre, im - pim

    vre1, vim1 = proj_one(vre, vim)
    if not (np.any(vre1) or np.any(vim1)):
        return None
    wre1, wim1 = proj_one(wre, wim)
    new_denom = denom * 4

    # Local Cliffords on j where (b >> j) & 1:
    for j in range(n):
        if (b >> j) & 1:
            mask = 1 << j
            is0 = (ix & mask) == 0
            is1 = ~is0
            use_sdag = bool((a >> j) & 1)
            for idx_pair in (0, 1):
                if idx_pair == 0:
                    re, im = vre1, vim1
                else:
                    re, im = wre1, wim1
                if use_sdag:
                    r1, i1 = im[is1].copy(), -re[is1].copy()
                else:
                    r1, i1 = re[is1], im[is1]
                rn = np.empty_like(re)
                in_ = np.empty_like(im)
                rn[is0] = re[is0] + r1
                in_[is0] = im[is0] + i1
                rn[is1] = re[is0] - r1
                in_[is1] = im[is0] - i1
                if idx_pair == 0:
                    vre1, vim1 = rn, in_
                else:
                    wre1, wim1 = rn, in_
            new_denom *= 2

    mask_ab = a | b
    q = (mask_ab & -mask_ab).bit_length() - 1
    other = mask_ab ^ (1 << q)
    if other:
        par = (1 - W[other]) >> 1
        nix = ix ^ (par << q)
        vre1, vim1 = vre1[nix], vim1[nix]
        wre1, wim1 = wre1[nix], wim1[nix]

    bit_q = (ix >> q) & 1
    sel0 = bit_q == 0
    sel1 = ~sel0
    has0 = bool(np.any(vre1[sel0]) or np.any(vim1[sel0]) or np.any(wre1[sel0]) or np.any(wim1[sel0]))
    sel = sel0 if has0 else sel1
    vr, vi = vre1[sel], vim1[sel]
    wr, wi = wre1[sel], wim1[sel]
    # Reduce common powers of 2 jointly on (v, w) to keep numbers tiny and exact!
    while (new_denom % 4 == 0) and (not np.any(vr & 1)) and (not np.any(vi & 1)) and (not np.any(wr & 1)) and (not np.any(wi & 1)):
        vr = vr >> 1
        vi = vi >> 1
        wr = wr >> 1
        wi = wi >> 1
        new_denom //= 4
    nv_num = int(np.sum(vr * vr + vi * vi))
    return vr, vi, wr, wi, new_denom, Fraction(nv_num, new_denom)


def solve_n4_exact(vre, vim, wre, wim, denom):
    nv = int(np.sum(vre * vre + vim * vim))
    if nv == 0:
        return Fraction(0)
    nw = int(np.sum(wre * wre + wim * wim))
    if nw > 0:
        Ew = pauli_exps_int(wre, wim, 4)
        cands = np.argwhere(np.abs(Ew) == nw)
        best = Fraction(0)
        for a, b in cands:
            if a == 0 and b == 0:
                continue
            eig = -1 if Ew[a, b] > 0 else 1
            res = reduce_exact(vre, vim, wre, wim, denom, int(a), int(b), 4, eig)
            if res is not None:
                vr, vi, wr, wi, _, nv_f = res
                assert not (np.any(wr) or np.any(wi))
                if nv_f > best and is_ccz_3_exact(vr, vi):
                    best = nv_f
        return best
    else:
        Ev = pauli_exps_int(vre, vim, 4)
        nv_f = Fraction(nv, denom)
        # Check free stabilizer reduction first
        stabs = np.argwhere(np.abs(Ev) == nv)
        for a, b in stabs:
            if a == 0 and b == 0:
                continue
            eig = 1 if Ev[a, b] > 0 else -1
            res = reduce_exact(vre, vim, wre, wim, denom, int(a), int(b), 4, eig)
            if res is not None and is_ccz_3_exact(res[0], res[1]):
                return nv_f
        best = Fraction(0)
        for a in range(16):
            for b in range(16):
                if a == 0 and b == 0:
                    continue
                tot = Fraction(0)
                for eig in (1, -1):
                    if nv + eig * int(Ev[a, b]) == 0:
                        continue
                    res = reduce_exact(vre, vim, wre, wim, denom, a, b, 4, eig)
                    if res is not None and is_ccz_3_exact(res[0], res[1]):
                        tot += res[5]
                if tot > best:
                    best = tot
                    if best == nv_f:
                        return best
        return best


def solve_n5_exact(vre, vim, wre, wim, denom):
    nv = int(np.sum(vre * vre + vim * vim))
    if nv == 0:
        return Fraction(0)
    nw = int(np.sum(wre * wre + wim * wim))
    Ev = pauli_exps_int(vre, vim, 5)
    nv_f = Fraction(nv, denom)
    if nw > 0:
        Ew = pauli_exps_int(wre, wim, 5)
        for a in range(32):
            for b in range(32):
                if a == 0 and b == 0:
                    continue
                if abs(int(Ev[a, b])) == nv and abs(int(Ew[a, b])) == nw:
                    eig = 1 if Ev[a, b] > 0 else -1
                    res = reduce_exact(vre, vim, wre, wim, denom, a, b, 5, eig)
                    return solve_n4_exact(res[0], res[1], res[2], res[3], res[4]) if res is not None else Fraction(0)
    best = Fraction(0)
    for a in range(32):
        for b in range(32):
            if a == 0 and b == 0:
                continue
            ev_ab = int(Ev[a, b])
            pp = Fraction(nv + ev_ab, 2 * denom)
            pm = Fraction(nv - ev_ab, 2 * denom)
            vp_val = Fraction(0)
            if pp > 0:
                rp = reduce_exact(vre, vim, wre, wim, denom, a, b, 5, 1)
                if rp is not None:
                    vp_val = solve_n4_exact(rp[0], rp[1], rp[2], rp[3], rp[4])
            if vp_val + pm <= best:
                continue
            vm_val = Fraction(0)
            if pm > 0:
                rm = reduce_exact(vre, vim, wre, wim, denom, a, b, 5, -1)
                if rm is not None:
                    vm_val = solve_n4_exact(rm[0], rm[1], rm[2], rm[3], rm[4])
            if vp_val + vm_val > best:
                best = vp_val + vm_val
                if best == nv_f:
                    return best
    return best


def build_v11_wbad_and_orbits():
    v11 = np.zeros(64, dtype=np.int64)
    wbad = np.zeros(64, dtype=np.int64)
    opts = [(0, 0, "a"), (1, 0, "b"), (0, 1, "c")]
    for t0 in opts:
        for t1 in opts:
            for t2 in opts:
                for t3 in opts:
                    if (t0[0] ^ t1[0] ^ t2[0] ^ t3[0]) == 1 and (t0[1] ^ t1[1] ^ t2[1] ^ t3[1]) == 1:
                        idx = (t0[0] << 5) | (t0[1] << 4) | (t1[0] << 3) | (t1[1] << 2) | (t2[0] << 1) | t2[1]
                        s = sorted([t0[2], t1[2], t2[2], t3[2]])
                        if s == ["a", "a", "b", "c"]:
                            v11[idx] = 2
                        elif s == ["b", "b", "b", "c"]:
                            v11[idx] = 1
                            wbad[idx] = 1
                        elif s == ["b", "c", "c", "c"]:
                            v11[idx] = 1
                            wbad[idx] = -1
    # True norm^2 of v11 is 56 / 4 = 14, true norm^2 of wbad is 8 / 4 = 2!
    assert int(np.dot(v11, v11)) == 56 and int(np.dot(wbad, wbad)) == 8 and int(np.dot(v11, wbad)) == 0

    # Build 48-element S_4 x Z_2 Clifford symmetry group
    lin_ops = []
    for pi in itertools.permutations(range(4)):
        for swap_pq in (0, 1):
            mp = np.zeros(64, dtype=np.int64)
            for idx in range(64):
                p = [(idx >> 5) & 1, (idx >> 3) & 1, (idx >> 1) & 1]
                q = [(idx >> 4) & 1, (idx >> 2) & 1, (idx >> 0) & 1]
                p.append(1 ^ p[0] ^ p[1] ^ p[2])
                q.append(1 ^ q[0] ^ q[1] ^ q[2])
                if swap_pq:
                    p, q = q, p
                np_ = [p[pi[i]] for i in range(3)]
                nq_ = [q[pi[i]] for i in range(3)]
                mp[idx] = (np_[0] << 5) | (nq_[0] << 4) | (np_[1] << 3) | (nq_[1] << 2) | (np_[2] << 1) | nq_[2]
            assert np.array_equal(v11[mp], v11)
            assert np.array_equal(wbad[mp], wbad) or np.array_equal(wbad[mp], -wbad)
            c0 = int(mp[0])
            cols = [int(mp[1 << j]) ^ c0 for j in range(6)]
            M = np.zeros((6, 6), dtype=np.int64)
            for j in range(6):
                for i in range(6):
                    M[i, j] = (cols[j] >> i) & 1
            aug = np.hstack([M.copy(), np.eye(6, dtype=np.int64)])
            for r in range(6):
                piv = r + int(np.argmax(aug[r:, r]))
                aug[[r, piv]] = aug[[piv, r]]
                for rr in range(6):
                    if rr != r and aug[rr, r]:
                        aug[rr] ^= aug[r]
            MinvT = aug[:, 6:].T
            b_cols = [sum(int(M[i, j]) << i for i in range(6)) for j in range(6)]
            a_cols = [sum(int(MinvT[i, j]) << i for i in range(6)) for j in range(6)]
            lin_ops.append((a_cols, b_cols))

    def apply_lin(x, cols):
        out = 0
        for j in range(6):
            if (x >> j) & 1:
                out ^= cols[j]
        return out

    visited = set()
    orbits = []
    for a in range(64):
        for b in range(64):
            if (a == 0 and b == 0) or (a, b) in visited:
                continue
            orb = set()
            for a_cols, b_cols in lin_ops:
                orb.add((apply_lin(a, a_cols), apply_lin(b, b_cols)))
            visited |= orb
            orbits.append((a, b, len(orb)))
    assert len(orbits) == 153 and sum(x[2] for x in orbits) == 4095
    return v11, wbad, orbits


_V11, _WBAD, _ORBITS = build_v11_wbad_and_orbits()
_Z64 = np.zeros(64, dtype=np.int64)


def _eval_orbit(args):
    idx_o, a, b, sz = args
    rp = reduce_exact(_V11, _Z64, _WBAD, _Z64, 4, a, b, 6, 1)
    rm = reduce_exact(_V11, _Z64, _WBAD, _Z64, 4, a, b, 6, -1)
    vp_val = solve_n5_exact(rp[0], rp[1], rp[2], rp[3], rp[4]) if rp is not None else Fraction(0)
    vm_val = solve_n5_exact(rm[0], rm[1], rm[2], rm[3], rm[4]) if rm is not None else Fraction(0)
    tot = vp_val + vm_val
    return (idx_o, a, b, sz, str(vp_val), str(vm_val), str(tot))


if __name__ == "__main__":
    t0 = time.time()
    n_procs = min(8, os.cpu_count() or 1)
    tasks = [(i, a, b, sz) for i, (a, b, sz) in enumerate(_ORBITS)]
    with Pool(processes=n_procs) as pool:
        results = pool.map(_eval_orbit, tasks)

    hist = Counter()
    best = Fraction(0)
    records = []
    for idx_o, a, b, sz, vp_s, vm_s, tot_s in results:
        tot = Fraction(tot_s)
        hist[tot] += sz
        if tot > best:
            best = tot
        records.append({
            "orbit_id": idx_o,
            "rep_a": a,
            "rep_b": b,
            "orbit_size": sz,
            "plus_val": vp_s,
            "minus_val": vm_s,
            "total_val": tot_s,
        })

    assert best == Fraction(12, 1), f"Expected exact max 12, got {best}"
    assert hist == {Fraction(12, 1): 2275, Fraction(10, 1): 868, Fraction(8, 1): 952}, f"Unexpected hist: {hist}"

    cert_dir = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "certificates")
    os.makedirs(cert_dir, exist_ok=True)
    cert_path = os.path.join(cert_dir, "bellman_s11_153_orbits.json")
    with open(cert_path, "w", encoding="utf-8") as f:
        json.dump({
            "theorem": "Exact Parity-Sector Bellman Optimality on S_11",
            "total_paulis": 4095,
            "symmetry_group_order": 48,
            "num_orbits": 153,
            "v11_norm2": 14,
            "wbad_norm2": 2,
            "global_max_norm2": str(best),
            "ratio_to_m3": str(best / Fraction(12)),
            "distribution": {str(k): v for k, v in sorted(hist.items(), reverse=True)},
            "orbits": records,
        }, f, indent=2)

    print(f"EXACT ZERO-FLOAT 153-ORBIT BELLMAN VERIFICATION COMPLETE in {int(time.time() - t0)}s ({n_procs} CPUs)!")
    print(f"  Global max on S_11 = {best} / 14 (ratio to m_3 = {best / Fraction(12)})")
    print(f"  Distribution across all 4095 Paulis: {dict((str(k), v) for k, v in sorted(hist.items(), reverse=True))}")
    print(f"  Certificate written to: {cert_path}")
