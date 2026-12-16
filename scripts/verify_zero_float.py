"""
Exact zero-float verification suite for Cycle #107 (QIQCOP op_bc61eaba5c332fec):
Universal Eight-Copy Magic State Concentration to |CCZ>.

All arithmetic uses exact Python int / Fraction / Gaussian integers Z[i] (or NumPy int64).
Zero floating-point literals, zero float/complex types, zero tolerances.
"""
from fractions import Fraction
from math import comb
from collections import Counter
import time
import numpy as np


# =============================================================================
# 0. EXACT GAUSSIAN INTEGER (re, im) IN NUMPY int64 (ZERO FLOATS)
# =============================================================================
class GVec:
    """Exact vector of Gaussian integers (re, im) in int64."""
    __slots__ = ("re", "im")

    def __init__(self, re, im=None):
        self.re = np.asarray(re, dtype=np.int64)
        self.im = np.zeros_like(self.re, dtype=np.int64) if im is None else np.asarray(im, dtype=np.int64)

    def copy(self):
        return GVec(self.re.copy(), self.im.copy())

    def __add__(self, other):
        return GVec(self.re + other.re, self.im + other.im)

    def __sub__(self, other):
        return GVec(self.re - other.re, self.im - other.im)

    def scale_int(self, k):
        return GVec(self.re * k, self.im * k)

    def mul_i(self):
        return GVec(-self.im, self.re)

    def mul_minus_i(self):
        return GVec(self.im, -self.re)

    def norm2_int(self):
        return int(np.sum(self.re.astype(object) ** 2 + self.im.astype(object) ** 2))

    def is_zero(self):
        return bool(np.all(self.re == 0) and np.all(self.im == 0))


# Exact 8-qubit gate primitives (qubit 0 = MSB bit 7, qubit 7 = LSB bit 0).
IDX8 = np.arange(256, dtype=np.int64)


def apply_pauli_str_gvec(v, s):
    """Exact action of 8-qubit Pauli string s (in {I,X,Y,Z}^8) on GVec (unitary, scale 1)."""
    a = 0
    b = 0
    ny = 0
    for q, ch in enumerate(s):
        bit = 7 - q
        if ch == "Z":
            a |= (1 << bit)
        elif ch == "X":
            b |= (1 << bit)
        elif ch == "Y":
            a |= (1 << bit)
            b |= (1 << bit)
            ny += 1
        elif ch != "I":
            raise ValueError(f"Bad Pauli char {ch}")
    par = np.zeros(256, dtype=np.int64)
    m = a & IDX8
    while np.any(m):
        par ^= (m & 1)
        m >>= 1
    sgn = 1 - 2 * par
    res = GVec(v.re[IDX8 ^ b] * sgn, v.im[IDX8 ^ b] * sgn)
    rem = ny % 4
    if rem == 1:
        res = res.mul_minus_i()
    elif rem == 2:
        res = res.scale_int(-1)
    elif rem == 3:
        res = res.mul_i()
    return res


def apply_proj_2(v, s, eig):
    """Exact action of (I + eig * P_s) [i.e. 2 * projector, scale 2]."""
    pv = apply_pauli_str_gvec(v, s)
    return v + pv if eig == 1 else v - pv


def apply_1q_x(v, q):
    bit = 7 - q
    return GVec(v.re[IDX8 ^ (1 << bit)], v.im[IDX8 ^ (1 << bit)])


def apply_1q_z(v, q):
    bit = 7 - q
    sgn = 1 - 2 * ((IDX8 >> bit) & 1)
    return GVec(v.re * sgn, v.im * sgn)


def apply_1q_s(v, q):
    bit = 7 - q
    is1 = ((IDX8 >> bit) & 1) == 1
    re = v.re.copy()
    im = v.im.copy()
    re[is1], im[is1] = -v.im[is1], v.re[is1]
    return GVec(re, im)


def apply_1q_sdag(v, q):
    bit = 7 - q
    is1 = ((IDX8 >> bit) & 1) == 1
    re = v.re.copy()
    im = v.im.copy()
    re[is1], im[is1] = v.im[is1], -v.re[is1]
    return GVec(re, im)


def apply_1q_h_sqrt2(v, q):
    """Exact action of sqrt(2) * H_q = [[1, 1], [1, -1]] on qubit q."""
    bit = 7 - q
    mask = 1 << bit
    is0 = (IDX8 & mask) == 0
    is1 = ~is0
    re = np.empty_like(v.re)
    im = np.empty_like(v.im)
    re[is0] = v.re[is0] + v.re[is1]
    im[is0] = v.im[is0] + v.im[is1]
    re[is1] = v.re[is0] - v.re[is1]
    im[is1] = v.im[is0] - v.im[is1]
    return GVec(re, im)


def apply_1q_hsh_2(v, q):
    """Exact action of 2 * (H S H)_q = [[1+i, 1-i], [1-i, 1+i]]."""
    return apply_1q_h_sqrt2(apply_1q_s(apply_1q_h_sqrt2(v, q), q), q)


def apply_cnot(v, c, t):
    bc, bt = 7 - c, 7 - t
    nix = IDX8 ^ (((IDX8 >> bc) & 1) << bt)
    return GVec(v.re[nix], v.im[nix])


def apply_perm(v, perm):
    re = np.transpose(v.re.reshape((2,) * 8), perm).reshape(256)
    im = np.transpose(v.im.reshape((2,) * 8), perm).reshape(256)
    return GVec(re, im)


def apply_b4_4(v):
    r"""Exact action of 4 * B_pair^{\otimes 4} where sqrt(2)*B_pair = (sqrt(2)*H x I) CNOT_{0->1}."""
    out = v.copy()
    for p in range(4):
        out = apply_cnot(out, 2 * p, 2 * p + 1)
        out = apply_1q_h_sqrt2(out, 2 * p)
    return out


def dec_b1_bell_2sqrt2(v):
    v = apply_cnot(v, 3, 5)
    v = apply_cnot(v, 1, 7)
    v = apply_1q_x(v, 7)
    v = apply_cnot(v, 2, 0)
    v = apply_cnot(v, 4, 0)
    v = apply_cnot(v, 6, 0)
    v = apply_1q_x(v, 0)
    v = apply_cnot(v, 2, 4)
    v = apply_1q_h_sqrt2(v, 2)
    v = apply_cnot(v, 1, 3)
    v = apply_cnot(v, 1, 6)
    v = apply_1q_h_sqrt2(v, 1)
    v = apply_1q_h_sqrt2(v, 6)
    return apply_perm(v, (4, 3, 6, 0, 1, 2, 5, 7))


def dec_b2_bell_2sqrt2(v):
    v = apply_cnot(v, 3, 5)
    v = apply_1q_x(v, 5)
    v = apply_cnot(v, 1, 7)
    v = apply_cnot(v, 0, 2)
    v = apply_cnot(v, 4, 2)
    v = apply_cnot(v, 6, 2)
    v = apply_1q_x(v, 2)
    v = apply_cnot(v, 0, 6)
    v = apply_1q_h_sqrt2(v, 0)
    v = apply_cnot(v, 3, 1)
    v = apply_cnot(v, 3, 4)
    v = apply_1q_h_sqrt2(v, 3)
    v = apply_1q_h_sqrt2(v, 4)
    return apply_perm(v, (6, 1, 4, 0, 2, 3, 5, 7))


def dec_b3_bell_2sqrt2(v):
    v = apply_cnot(v, 0, 6)
    v = apply_cnot(v, 2, 6)
    v = apply_cnot(v, 4, 6)
    v = apply_1q_x(v, 6)
    v = apply_cnot(v, 1, 7)
    v = apply_cnot(v, 3, 7)
    v = apply_cnot(v, 5, 7)
    v = apply_1q_x(v, 7)
    v = apply_cnot(v, 2, 5)
    v = apply_cnot(v, 3, 5)
    v = apply_cnot(v, 4, 5)
    v = apply_1q_x(v, 5)
    for t in (1, 2, 3, 4):
        v = apply_cnot(v, 0, t)
    v = apply_1q_z(v, 0)
    v = apply_1q_h_sqrt2(v, 0)
    v = apply_1q_sdag(v, 2)
    v = apply_1q_sdag(v, 4)
    v = apply_cnot(v, 1, 2)
    v = apply_cnot(v, 1, 4)
    v = apply_1q_h_sqrt2(v, 1)
    v = apply_1q_s(v, 2)
    v = apply_1q_s(v, 4)
    v = apply_cnot(v, 3, 2)
    v = apply_cnot(v, 3, 4)
    v = apply_1q_h_sqrt2(v, 3)
    return apply_perm(v, (2, 4, 3, 0, 1, 5, 6, 7))


def dec_b4_bell_2sqrt2(v):
    return dec_b3_bell_2sqrt2(apply_perm(v, (2, 3, 0, 1, 4, 5, 6, 7)))


def dec_b5_bell_2sqrt2(v):
    # Matches Protocols.lean swapPair01(swapPair12(v)) and Table 2:
    # swap pair (2,3)<->(4,5), then swap pair (0,1)<->(2,3), then dec_b3.
    v = apply_perm(v, (0, 1, 4, 5, 2, 3, 6, 7))
    v = apply_perm(v, (2, 3, 0, 1, 4, 5, 6, 7))
    return dec_b3_bell_2sqrt2(v)


CCZ_INT = np.zeros(256, dtype=np.int64)
for x0 in (0, 1):
    for x1 in (0, 1):
        for x2 in (0, 1):
            CCZ_INT[(x0 << 7) | (x1 << 6) | (x2 << 5)] = -1 if (x0 & x1 & x2) else 1


# =============================================================================
# 1. VERIFY THEOREM 1: EXACT UNIVERSAL CP CEILINGS FOR n = 6, 7, 8, 9 (AND n=10)
# =============================================================================
def verify_theorem_1():
    print("=== [THEOREM 1] Exact Rational Invariant-Theoretic CP Ceilings (n=6..10) ===")

    def invert_frac_matrix(M):
        m = len(M)
        aug = [row[:] + [Fraction(1 if i == j else 0) for j in range(m)] for i, row in enumerate(M)]
        for col in range(m):
            piv = next(r for r in range(col, m) if aug[r][col] != 0)
            aug[col], aug[piv] = aug[piv], aug[col]
            pv = aug[col][col]
            aug[col] = [x / pv for x in aug[col]]
            for r in range(m):
                if r != col and aug[r][col] != 0:
                    f = aug[r][col]
                    aug[r] = [aug[r][j] - f * aug[col][j] for j in range(2 * m)]
        return [row[m:] for row in aug]

    expected = {6: Fraction(1, 2), 7: Fraction(7, 8), 8: Fraction(7, 6), 9: Fraction(7, 5)}
    for n in (6, 7, 8, 9, 10):
        d = n - 5
        polys = []
        for r in range(d):
            coeffs = [Fraction(0)] * (n + 1)
            coeffs[r + 1] += Fraction(1)
            coeffs[r + 5] -= Fraction(1)
            polys.append(coeffs)
        G = [[sum(polys[r][k] * polys[s][k] / Fraction(comb(n, k)) for k in range(n + 1)) for s in range(d)] for r in range(d)]
        Ginv = invert_frac_matrix(G)
        is_diag = all(Ginv[r][s] == 0 for r in range(d) for s in range(d) if r != s)
        if n <= 9:
            assert is_diag, f"Expected diagonal Ginv at n={n}!"
            ratios = [Ginv[r][r] / Fraction(comb(d - 1, r)) for r in range(d)]
            assert len(set(ratios)) == 1, f"Non-constant ratio at n={n}: {ratios}"
            cn = ratios[0] / Fraction(6)
            assert cn == expected[n], f"Mismatch at n={n}: {cn} != {expected[n]}"
            print(f"  n={n}: Ginv = {ratios[0]} * diag({[comb(d-1, r) for r in range(d)]}) => EXACT c_{n}^CP = {cn}")
        else:
            assert not is_diag, "Expected non-diagonal Ginv at n=10!"

            def eval_ratio_n10(ur, ui, vr, vi):
                def gmul(p, q):
                    return (p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0])

                def gpow(p, k):
                    res = (Fraction(1), Fraction(0))
                    for _ in range(k):
                        res = gmul(res, p)
                    return res

                u, v = (Fraction(ur), Fraction(ui)), (Fraction(vr), Fraction(vi))
                n2 = ur * ur + ui * ui + vr * vr + vi * vi
                mon = [gmul(gpow(u, 4 - r), gpow(v, r)) for r in range(5)]
                tot = Fraction(0)
                for r in range(5):
                    for s in range(5):
                        if Ginv[r][s] != 0:
                            re_prod = mon[r][0] * mon[s][0] + mon[r][1] * mon[s][1]
                            tot += Ginv[r][s] * re_prod
                return tot / (Fraction(n2) ** 4 * Fraction(6))

            r1 = eval_ratio_n10(2, 0, 1, 0)
            r2 = eval_ratio_n10(2, 0, 1, 1)
            assert r1 == Fraction(16231, 10200) and r2 == Fraction(17485, 11016)
            assert r1 - r2 == Fraction(139, 34425)
            print(f"  n=10: Ginv NON-DIAGONAL (Ginv[0][4]={Ginv[0][4]}) => ratio(2,1)={r1} != ratio(2,1+i)={r2} (diff={r1 - r2})")

    # Exact symbolic 4-variable polynomial identity: 12 * |Phi_6(u,v)|^2 == (|u|^2+|v|^2)^6 - x^6 - y^6 - z^6
    def pmul(p, q):
        out = {}
        for k1, v1 in p.items():
            for k2, v2 in q.items():
                k = (k1[0] + k2[0], k1[1] + k2[1], k1[2] + k2[2], k1[3] + k2[3])
                out[k] = out.get(k, 0) + v1 * v2
        return {k: v for k, v in out.items() if v != 0}

    def padd(p, q, sgn=1):
        out = dict(p)
        for k, v in q.items():
            out[k] = out.get(k, 0) + sgn * v
        return {k: v for k, v in out.items() if v != 0}

    def ppow(p, e):
        res = {(0, 0, 0, 0): 1}
        for _ in range(e):
            res = pmul(res, p)
        return res

    def cmul(A, B):
        return (padd(pmul(A[0], B[0]), pmul(A[1], B[1]), -1), padd(pmul(A[0], B[1]), pmul(A[1], B[0]), 1))

    def csub(A, B):
        return (padd(A[0], B[0], -1), padd(A[1], B[1], -1))

    def cpow(A, e):
        res = ({(0, 0, 0, 0): 1}, {})
        for _ in range(e):
            res = cmul(res, A)
        return res

    ur = {(1, 0, 0, 0): 1}
    ui = {(0, 1, 0, 0): 1}
    vr = {(0, 0, 1, 0): 1}
    vi = {(0, 0, 0, 1): 1}
    U, V = (ur, ui), (vr, vi)
    Phi6 = cmul(cmul(U, V), csub(cpow(U, 4), cpow(V, 4)))
    lhs = pmul({(0, 0, 0, 0): 12}, padd(pmul(Phi6[0], Phi6[0]), pmul(Phi6[1], Phi6[1]), 1))
    x = pmul({(0, 0, 0, 0): 2}, padd(pmul(ur, vr), pmul(ui, vi), 1))
    y = pmul({(0, 0, 0, 0): 2}, padd(pmul(ur, vi), pmul(ui, vr), -1))
    r2 = padd(padd(pmul(ur, ur), pmul(ui, ui), 1), padd(pmul(vr, vr), pmul(vi, vi), 1), 1)
    z = padd(padd(pmul(ur, ur), pmul(ui, ui), 1), padd(pmul(vr, vr), pmul(vi, vi), 1), -1)
    rhs = padd(padd(padd(ppow(r2, 6), ppow(x, 6), -1), ppow(y, 6), -1), ppow(z, 6), -1)
    assert lhs == rhs
    print("  [OK] Exact polynomial identity 12*|Phi_6(u,v)|^2 == (|u|^2+|v|^2)^6 - x^6 - y^6 - z^6 verified!")


# =============================================================================
# 2. VERIFY THEOREMS 2 & 3: FULL 256-DIM EXACT PROTOCOLS Lambda_stab AND Lambda_CSP
# =============================================================================
def verify_theorems_2_and_3():
    print("\n=== [THEOREMS 2 & 3] Full 256-Dim Exact Gaussian-Integer Verification ===")
    paulis = {
        "X8": "XXXXXXXX",
        "Z8": "ZZZZZZZZ",
        "Q": "ZXZXZXZX",
        "M0": "IIZZZZII",
        "Z1": "IIYYYYII",
        "Z2": "YYIIYYII",
        "Z3": "YYYYIIII",
    }
    basis = [GVec(np.eye(256, dtype=np.int64)[i]) for i in range(256)]
    names = list(paulis.keys())
    for i in range(len(names)):
        for j in range(i + 1, len(names)):
            s1, s2 = paulis[names[i]], paulis[names[j]]
            for k in range(256):
                ab = apply_pauli_str_gvec(apply_pauli_str_gvec(basis[k], s2), s1)
                ba = apply_pauli_str_gvec(apply_pauli_str_gvec(basis[k], s1), s2)
                assert (ab - ba).is_zero(), f"Non-commuting: {names[i]}, {names[j]} at |{k}>"
    for k in range(256):
        z12 = apply_pauli_str_gvec(apply_pauli_str_gvec(basis[k], paulis["Z2"]), paulis["Z1"])
        z3 = apply_pauli_str_gvec(basis[k], paulis["Z3"])
        assert (z12 - z3).is_zero()
    print("  [OK] All 7 Paulis (X8, Z8, Q, M0, Z1, Z2, Z3) mutually commute and Z1*Z2 == Z3 on all 256 basis states!")

    def apply_U11(v):
        return v.copy()

    def apply_U01(v):
        out = v.copy()
        for q in range(8):
            out = apply_1q_sdag(out, q)
        return out

    def apply_U10(v):
        out = v.copy()
        for q in range(8):
            out = apply_1q_hsh_2(out, q)
        return out

    for k in range(256):
        e = basis[k]
        s00 = apply_proj_2(apply_proj_2(e, paulis["Z8"], 1), paulis["X8"], 1)
        s11 = apply_proj_2(apply_proj_2(e, paulis["Z8"], -1), paulis["X8"], -1)
        s01 = apply_proj_2(apply_proj_2(e, paulis["Z8"], -1), paulis["X8"], 1)
        s10 = apply_proj_2(apply_proj_2(e, paulis["Z8"], 1), paulis["X8"], -1)
        assert ((s00 + s11 + s01 + s10) - e.scale_int(4)).is_zero()
        assert apply_U01(e).norm2_int() == 1
        assert apply_U10(e).norm2_int() == 256 * 256

        qp = apply_proj_2(e, paulis["Q"], 1)
        qm = apply_proj_2(e, paulis["Q"], -1)
        st_sum = (apply_proj_2(qp, paulis["M0"], 1) + apply_proj_2(qp, paulis["M0"], -1)
                  + apply_proj_2(qm, paulis["Z1"], -1) + apply_proj_2(qm, paulis["Z1"], 1))
        assert (st_sum - e.scale_int(4)).is_zero()

        csp_qp = (apply_proj_2(qp, paulis["M0"], 1) + apply_proj_2(qp, paulis["M0"], -1)).scale_int(2)
        csp_qm_acc = (apply_proj_2(qm, paulis["Z1"], -1) + apply_proj_2(qm, paulis["Z2"], -1)
                      + apply_proj_2(qm, paulis["Z3"], -1))
        csp_qm_rej = apply_proj_2(apply_proj_2(qm, paulis["Z1"], 1), paulis["Z2"], 1)
        assert ((csp_qp + csp_qm_acc + csp_qm_rej) - e.scale_int(8)).is_zero()

        u01_s01 = apply_U01(s01)
        assert (apply_pauli_str_gvec(u01_s01, paulis["X8"]) + u01_s01).is_zero()
        assert (apply_pauli_str_gvec(u01_s01, paulis["Z8"]) + u01_s01).is_zero()
        u10_s10 = apply_U10(s10)
        assert (apply_pauli_str_gvec(u10_s10, paulis["X8"]) + u10_s10).is_zero()
        assert (apply_pauli_str_gvec(u10_s10, paulis["Z8"]) + u10_s10).is_zero()

    print("  [OK] Exact CPTP completeness sum K^dag K == I_256 verified on all 256 basis states for BOTH Lambda_stab and Lambda_CSP!")

    uD = []
    for k in range(9):
        arr = np.array([1 if bin(x).count("1") == k else 0 for x in range(256)], dtype=np.int64)
        uD.append(GVec(arr))

    s11_specs = [
        ("Q+_M0+", lambda v: apply_proj_2(apply_proj_2(v, paulis["Q"], 1), paulis["M0"], 1), dec_b1_bell_2sqrt2),
        ("Q+_M0-", lambda v: apply_proj_2(apply_proj_2(v, paulis["Q"], 1), paulis["M0"], -1), dec_b2_bell_2sqrt2),
        ("Q-_Z1-", lambda v: apply_proj_2(apply_proj_2(v, paulis["Q"], -1), paulis["Z1"], -1), dec_b3_bell_2sqrt2),
        ("Q-_Z2-", lambda v: apply_proj_2(apply_proj_2(v, paulis["Q"], -1), paulis["Z2"], -1), dec_b4_bell_2sqrt2),
        ("Q-_Z3-", lambda v: apply_proj_2(apply_proj_2(v, paulis["Q"], -1), paulis["Z3"], -1), dec_b5_bell_2sqrt2),
    ]

    expected_S11 = [(0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (-1, 0), (0, 0), (-1, 0), (0, 0)]
    expected_S01 = [(0, 0), (0, -1), (0, 0), (0, 1), (0, 0), (0, 1), (0, 0), (0, -1), (0, 0)]

    for sec_name, p_sec_fn, u_sec_fn, u_scale in [
        ("S11", lambda v: apply_proj_2(apply_proj_2(v, paulis["Z8"], -1), paulis["X8"], -1), apply_U11, 1),
        ("S01", lambda v: apply_proj_2(apply_proj_2(v, paulis["Z8"], -1), paulis["X8"], 1), apply_U01, 1),
        ("S10", lambda v: apply_proj_2(apply_proj_2(v, paulis["Z8"], 1), paulis["X8"], -1), apply_U10, 256),
    ]:
        total_scale = 64 * u_scale
        for bname, tail_fn, dec_fn in s11_specs:
            got = []
            for k in range(9):
                w = dec_fn(apply_b4_4(tail_fn(u_sec_fn(p_sec_fn(uD[k])))))
                assert w.re[0] % total_scale == 0 and w.im[0] % total_scale == 0
                c_re = int(w.re[0] // total_scale)
                c_im = int(w.im[0] // total_scale)
                assert np.all(w.re == c_re * total_scale * CCZ_INT)
                assert np.all(w.im == c_im * total_scale * CCZ_INT)
                got.append((c_re, c_im))
            if sec_name == "S11":
                assert got == expected_S11, f"S11 mismatch on {bname}: {got}"
            elif sec_name == "S01":
                assert got == expected_S01, f"S01 mismatch on {bname}: {got}"
            else:
                assert all(got[k] == (0, 0) for k in (0, 1, 3, 4, 5, 7, 8)), f"S10 non-zero: {got}"
                assert got[2][0] ** 2 + got[2][1] ** 2 == 4 and got[6] == (-got[2][0], -got[2][1])
        print(f"  [OK] Sector {sec_name}: ALL 5 branches decoded IDENTICALLY to |CCZ>|0^5> across all 9 Dicke states! coeffs={got}")

    def cm(a, b):
        return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])

    for nm, u, v in [
        ("|0>", (1, 0), (0, 0)), ("|1>", (0, 0), (1, 0)),
        ("|+>", (1, 0), (1, 0)), ("|->", (1, 0), (-1, 0)),
        ("|+i>", (1, 0), (0, 1)), ("|-i>", (1, 0), (0, -1)),
    ]:
        u4 = cm(cm(u, u), cm(u, u))
        v4 = cm(cm(v, v), cm(v, v))
        phi = cm(cm(u, v), (u4[0] - v4[0], u4[1] - v4[1]))
        assert phi == (0, 0)
    print("  [OK] Phi_6(u,v) = 0 verified on all 6 pure single-qubit stabilizer states!")


# =============================================================================
# 3. VERIFY THEOREM 4: EXACT 4-QUBIT RESIDUAL STATE |eta_-> (2/3 vs 1)
# =============================================================================
def verify_theorem_4():
    print("\n=== [THEOREM 4] Exact Verification of 4-Qubit Flat-Spectrum State |eta_-> ===")
    v11 = np.zeros(64, dtype=np.int64)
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
                        elif s in (["b", "b", "b", "c"], ["b", "c", "c", "c"]):
                            v11[idx] = 1
    idx6 = np.arange(64, dtype=np.int64)
    vm = v11 - v11[idx6 ^ 63]
    vm5 = vm[:32].copy()
    assert int(np.dot(vm5, vm5)) == 48
    # Measuring Z_{p0} Z_{q0} = +1 (which kills |w_bad> completely!) selects bit 4 == 0 of vm5:
    eta = vm5[:16].copy()
    n_eta = int(np.dot(eta, eta))
    assert n_eta == 24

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

    W4, pop4 = walsh_int(4)
    W3, pop3 = walsh_int(3)
    ix4 = np.arange(16, dtype=np.int64)
    ix3 = np.arange(8, dtype=np.int64)

    sh_e = eta[ix4[None, :] ^ ix4[:, None]]
    raw_e = W4 @ (eta[None, :] * sh_e).T
    sp_e = Counter(Fraction(0 if (pop4[a, b] % 2) else abs(int(raw_e[a, b])), n_eta) for a in range(16) for b in range(16))
    assert sp_e == {Fraction(1): 1, Fraction(1, 3): 135, Fraction(0): 120}, f"Unexpected |eta_-> spectrum: {sp_e}"

    def spec_3q_gvec(g):
        nrm = g.norm2_int()
        if nrm == 0:
            return None, 0
        sh_re = g.re[ix3[None, :] ^ ix3[:, None]]
        sh_im = g.im[ix3[None, :] ^ ix3[:, None]]
        prod_re = g.re[None, :] * sh_re + g.im[None, :] * sh_im
        prod_im = g.re[None, :] * sh_im - g.im[None, :] * sh_re
        E_re = W3 @ prod_re.T
        E_im = W3 @ prod_im.T
        cnt = Counter()
        for a in range(8):
            for b in range(8):
                rem = int(pop3[a, b] % 4)
                r, im_ = int(E_re[a, b]), int(E_im[a, b])
                if rem == 0:
                    val, chk = r, im_
                elif rem == 1:
                    val, chk = im_, -r
                elif rem == 2:
                    val, chk = -r, -im_
                else:
                    val, chk = -im_, r
                assert chk == 0
                cnt[Fraction(abs(val), nrm)] += 1
        return tuple(sorted(cnt.items(), reverse=True)), nrm

    def reduce_4_to_3_exact(vec_int, a, b, eig):
        p_ab = int(pop4[a, b] % 4)
        sh = vec_int[ix4 ^ b] * W4[a]
        z16 = np.zeros(16, dtype=np.int64)
        if p_ab == 0:
            pv = GVec(sh, z16)
        elif p_ab == 1:
            pv = GVec(z16, -sh)
        elif p_ab == 2:
            pv = GVec(-sh, z16)
        else:
            pv = GVec(z16, sh)
        v1 = GVec(vec_int, z16)
        v1 = v1 + pv if eig == 1 else v1 - pv
        if v1.is_zero():
            return None, Fraction(0)
        cur = v1
        scale_pow2 = 4
        for j in range(4):
            if (b >> j) & 1:
                mask = 1 << j
                is0 = (ix4 & mask) == 0
                is1 = ~is0
                if (a >> j) & 1:
                    re1 = cur.im[is1].copy()
                    im1 = -cur.re[is1].copy()
                else:
                    re1 = cur.re[is1]
                    im1 = cur.im[is1]
                re_new = np.empty(16, dtype=np.int64)
                im_new = np.empty(16, dtype=np.int64)
                re_new[is0] = cur.re[is0] + re1
                im_new[is0] = cur.im[is0] + im1
                re_new[is1] = cur.re[is0] - re1
                im_new[is1] = cur.im[is0] - im1
                cur = GVec(re_new, im_new)
                scale_pow2 *= 2
        mask_ab = a | b
        q = (mask_ab & -mask_ab).bit_length() - 1
        other = mask_ab ^ (1 << q)
        if other:
            par = (1 - W4[other]) >> 1
            nix = ix4 ^ (par << q)
            cur = GVec(cur.re[nix], cur.im[nix])
        bit_q = (ix4 >> q) & 1
        g0 = GVec(cur.re[bit_q == 0], cur.im[bit_q == 0])
        g1 = GVec(cur.re[bit_q == 1], cur.im[bit_q == 1])
        assert g0.is_zero() or g1.is_zero()
        out = g1 if g0.is_zero() else g0
        return out, Fraction(out.norm2_int(), scale_pow2)

    CCZ_SPEC = ((Fraction(1), 1), (Fraction(1, 2), 28), (Fraction(0), 35))
    STAB_SPEC = ((Fraction(1), 8), (Fraction(0), 56))
    HOGGAR_SPEC = ((Fraction(1), 1), (Fraction(1, 3), 63))

    def apply_3q_cnot(re, im, c, t):
        flip = np.where((ix3 & (1 << c)) != 0, ix3 ^ (1 << t), ix3)
        return re[flip], im[flip]

    def apply_3q_h2(re, im, q):
        m = 1 << q
        i0 = ix3[(ix3 & m) == 0]
        i1 = i0 | m
        nre, nim = np.empty(8, dtype=np.int64), np.empty(8, dtype=np.int64)
        nre[i0], nim[i0] = re[i0] + re[i1], im[i0] + im[i1]
        nre[i1], nim[i1] = re[i0] - re[i1], im[i0] - im[i1]
        return nre, nim

    def apply_3q_s(re, im, q):
        is1 = ((ix3 >> q) & 1) == 1
        nre, nim = re.copy(), im.copy()
        nre[is1], nim[is1] = -im[is1], re[is1]
        return nre, nim

    def is_explicit_ccz_clifford(g):
        r"""Constructively certifies in exact Gaussian integers that 3-qubit state g is
        Clifford-equivalent to |CCZ> (maps a maximal commuting half-expectation triple
        to Z_0,Z_1,Z_2 via H,S,CNOT and matches H^{\otimes 3}|CCZ> up to X,S,CZ,Z)."""
        re, im = g.re.copy(), g.im.copy()
        nrm = int(np.sum(re * re + im * im))
        sh_re = re[ix3[None, :] ^ ix3[:, None]]
        sh_im = im[ix3[None, :] ^ ix3[:, None]]
        E_re = W3 @ (re[None, :] * sh_re + im[None, :] * sh_im).T
        E_im = W3 @ (re[None, :] * sh_im - im[None, :] * sh_re).T
        half_set = set()
        for aa in range(8):
            for bb in range(8):
                rem = int(pop3[aa, bb] % 4)
                val = int(E_re[aa, bb]) if rem == 0 else (int(E_im[aa, bb]) if rem == 1 else (-int(E_re[aa, bb]) if rem == 2 else -int(E_im[aa, bb])))
                if 2 * abs(val) == nrm:
                    half_set.add((aa, bb))
        if len(half_set) != 28:
            return False

        def comm3(p, q):
            return (bin(p[0] & q[1]).count("1") + bin(p[1] & q[0]).count("1")) % 2 == 0

        hs_list = sorted(half_set)
        triple = None
        for i, g1 in enumerate(hs_list):
            for j in range(i + 1, len(hs_list)):
                g2 = hs_list[j]
                if not comm3(g1, g2):
                    continue
                g12 = (g1[0] ^ g2[0], g1[1] ^ g2[1])
                if g12 not in half_set:
                    continue
                for k in range(j + 1, len(hs_list)):
                    g3 = hs_list[k]
                    if not (comm3(g1, g3) and comm3(g2, g3)):
                        continue
                    if ((g1[0] ^ g3[0], g1[1] ^ g3[1]) in half_set
                            and (g2[0] ^ g3[0], g2[1] ^ g3[1]) in half_set
                            and (g12[0] ^ g3[0], g12[1] ^ g3[1]) in half_set):
                        triple = [g1, g2, g3]
                        break
                if triple:
                    break
            if triple:
                break
        if triple is None:
            return False

        def tab_h(tab, q):
            m = 1 << q
            return [((aa & ~m) | (bb & m), (bb & ~m) | (aa & m)) for aa, bb in tab]

        def tab_s(tab, q):
            m = 1 << q
            return [(aa ^ (bb & m), bb) for aa, bb in tab]

        def tab_cnot(tab, c, t):
            mc, mt = 1 << c, 1 << t
            return [(aa ^ (mc if (aa & mt) else 0), bb ^ (mt if (bb & mc) else 0)) for aa, bb in tab]

        tab = list(triple)
        cre, cim = re.copy(), im.copy()
        for col in range(3):
            aa, bb = tab[col]
            q_piv = next(q for q in range(col, 3) if ((aa >> q) & 1) or ((bb >> q) & 1))
            if (bb >> q_piv) & 1:
                if (aa >> q_piv) & 1:
                    cre, cim = apply_3q_s(cre, cim, q_piv)
                    tab = tab_s(tab, q_piv)
                cre, cim = apply_3q_h2(cre, cim, q_piv)
                tab = tab_h(tab, q_piv)
            if q_piv != col:
                for u, v in ((col, q_piv), (q_piv, col), (col, q_piv)):
                    cre, cim = apply_3q_cnot(cre, cim, u, v)
                    tab = tab_cnot(tab, u, v)
            for q in range(col + 1, 3):
                aa, bb = tab[col]
                if (bb >> q) & 1:
                    if (aa >> q) & 1:
                        cre, cim = apply_3q_s(cre, cim, q)
                        tab = tab_s(tab, q)
                    cre, cim = apply_3q_h2(cre, cim, q)
                    tab = tab_h(tab, q)
                aa, bb = tab[col]
                if (aa >> q) & 1:
                    cre, cim = apply_3q_cnot(cre, cim, q, col)
                    tab = tab_cnot(tab, q, col)
            while (not np.any(cre & 1)) and (not np.any(cim & 1)) and (np.any(cre) or np.any(cim)):
                cre >>= 1
                cim >>= 1
        xstar = int(np.argmax(cre * cre + cim * cim))
        cre, cim = cre[ix3 ^ xstar], cim[ix3 ^ xstar]
        a0, b0 = int(cre[0]), int(cim[0])
        d0 = a0 * a0 + b0 * b0
        if d0 == 0:
            return False
        rels = [(3, 0)]
        for k in range(1, 8):
            ak, bk = int(cre[k]), int(cim[k])
            rr, ri = 3 * (ak * a0 + bk * b0), 3 * (bk * a0 - ak * b0)
            if rr % d0 != 0 or ri % d0 != 0:
                return False
            qre, qim = rr // d0, ri // d0
            if qre * qre + qim * qim != 1:
                return False
            rels.append((qre, qim))
        target = [3, 1, 1, -1, 1, -1, -1, 1]
        for s_m in range(8):
            cur = []
            ok_r = True
            for k in range(8):
                r, im_ = rels[k]
                for _ in range(bin(k & s_m).count("1") % 4):
                    r, im_ = -im_, r
                if im_ != 0:
                    ok_r = False
                    break
                cur.append(r)
            if not ok_r:
                continue
            for c_m in range(8):
                for z_m in range(8):
                    ok = True
                    for k in range(8):
                        k0, k1, k2 = k & 1, (k >> 1) & 1, (k >> 2) & 1
                        par = (bin(k & z_m).count("1")
                               + (k0 & k1 if (c_m & 1) else 0)
                               + (k0 & k2 if (c_m & 2) else 0)
                               + (k1 & k2 if (c_m & 4) else 0)) & 1
                        val = -cur[k] if par else cur[k]
                        if val != target[k]:
                            ok = False
                            break
                    if ok:
                        return True
        return False

    cnt_135 = 0
    cnt_120 = 0
    for a in range(16):
        for b in range(16):
            if a == 0 and b == 0:
                continue
            g_p, np_ = reduce_4_to_3_exact(eta, a, b, 1)
            g_m, nm_ = reduce_4_to_3_exact(eta, a, b, -1)
            sp_p, _ = spec_3q_gvec(g_p)
            sp_m, _ = spec_3q_gvec(g_m)
            pair = sorted([(np_ / Fraction(n_eta), sp_p, g_p), (nm_ / Fraction(n_eta), sp_m, g_m)], key=lambda x: x[0], reverse=True)
            if [(pair[0][0], pair[0][1]), (pair[1][0], pair[1][1])] == [(Fraction(2, 3), CCZ_SPEC), (Fraction(1, 3), STAB_SPEC)]:
                assert is_explicit_ccz_clifford(pair[0][2]), f"Explicit Clifford-to-CCZ failed at ({a},{b})"
                cnt_135 += 1
            elif [(pair[0][0], pair[0][1]), (pair[1][0], pair[1][1])] == [(Fraction(1, 2), HOGGAR_SPEC), (Fraction(1, 2), HOGGAR_SPEC)]:
                cnt_120 += 1
            else:
                raise AssertionError(f"Unexpected outcome at ({a},{b}): {pair}")
    assert cnt_135 == 135 and cnt_120 == 120
    print("  [OK] ALL 255 4-qubit Paulis on |eta_-> classified & constructively Clifford-certified (ZERO FLOATS): 135 -> 2/3 CCZ + 1/3 Stab; 120 -> 1/2+1/2 Hoggar-3 (0 CCZ)!")


# =============================================================================
# 4. VERIFY EVEN-WEIGHT TRIPLE CLASSIFICATION (55 CANONICAL TRIPLES)
# =============================================================================
def verify_even_weight_triples():
    print("\n=== [THEOREM 5b] Exact Enumeration of Even-Weight Triples (55 Canonical) ===")

    def compositions(n, k):
        if k == 1:
            yield (n,)
            return
        for i in range(n + 1):
            for rest in compositions(n - i, k - 1):
                yield (i,) + rest

    pop8 = np.array([bin(x).count("1") for x in range(256)], dtype=np.int64)
    c_11 = {1: 7, 3: 1, 5: -1, 7: -7}
    c_01 = {1: 7, 3: -1, 5: -1, 7: 7}
    c_10 = {2: 4, 6: -4}
    V11 = GVec(np.array([c_11.get(int(pop8[x]), 0) for x in range(256)], dtype=np.int64))
    V01 = GVec(np.array([c_01.get(int(pop8[x]), 0) for x in range(256)], dtype=np.int64))
    V10 = GVec(np.array([c_10.get(int(pop8[x]), 0) for x in range(256)], dtype=np.int64))
    assert V11.norm2_int() == 896 and V01.norm2_int() == 896 and V10.norm2_int() == 896
    for Vvec in (V11, V01, V10):
        assert Vvec.re[0] == 0 and Vvec.re[255] == 0
        assert int(np.sum(Vvec.re)) == 0
        assert int(np.sum(Vvec.re * (1 - 2 * (pop8 % 2)))) == 0
        assert int(np.sum(Vvec.re[pop8 % 4 == 0]) - np.sum(Vvec.re[pop8 % 4 == 2])) == 0
        assert int(np.sum(Vvec.re[pop8 % 4 == 1]) - np.sum(Vvec.re[pop8 % 4 == 3])) == 0

    seen = set()
    nonzero_count = 0
    rank2_count = 0
    for tup in compositions(8, 8):
        n000, n100, n010, n001, n110, n101, n011, n111 = tup
        wa = n100 + n110 + n101 + n111
        wb = n010 + n110 + n011 + n111
        wc = n001 + n101 + n011 + n111
        if wa == 0 or wb == 0 or wc == 0 or wa % 2 or wb % 2 or wc % 2:
            continue
        if (n110 + n111) % 2 or (n101 + n111) % 2 or (n011 + n111) % 2:
            continue
        if (n100 == 0 and n010 == 0 and n001 == 0 and n110 == 0 and n101 == 0 and n011 == 0) and (n111 % 4 == 0):
            continue
        perms = [
            (n000, n100, n010, n001, n110, n101, n011, n111),
            (n000, n100, n001, n010, n101, n110, n011, n111),
            (n000, n010, n100, n001, n110, n011, n101, n111),
            (n000, n010, n001, n100, n011, n110, n101, n111),
            (n000, n001, n100, n010, n101, n011, n110, n111),
            (n000, n001, n010, n100, n011, n101, n110, n111),
        ]
        c = min(perms)
        if c in seen:
            continue
        seen.add(c)
        sa, sb, sc = [], [], []
        for bits, cnt in zip([(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1), (1, 1, 1)], tup):
            for _ in range(cnt):
                sa.append("Z" if bits[0] else "I")
                sb.append("X" if bits[1] else "I")
                sc.append("Y" if bits[2] else "I")
        sa, sb, sc = "".join(sa), "".join(sb), "".join(sc)
        tot_n2 = 0
        for Vvec in (V11, V01, V10):
            w = apply_proj_2(apply_proj_2(apply_proj_2(Vvec, sa, -1), sb, -1), sc, -1)
            tot_n2 += w.norm2_int()
        if tot_n2 > 0:
            nonzero_count += 1
            if n100 == 0 and n010 == 0 and n001 == 0 and n110 == 0 and n101 == 0 and n011 == 0:
                rank2_count += 1
    assert nonzero_count == 55 and rank2_count == 1
    print(f"  [OK] Exact integer enumeration confirmed: {nonzero_count} canonical even-weight triples with nonzero V_8 projection (1 rank-2 + 54 rank-3)!")


if __name__ == "__main__":
    t0 = time.time()
    verify_theorem_1()
    verify_theorems_2_and_3()
    verify_theorem_4()
    verify_even_weight_triples()
    print(f"\nALL ZERO-FLOAT VERIFICATIONS PASSED 100% in {int(time.time() - t0)}s!")
