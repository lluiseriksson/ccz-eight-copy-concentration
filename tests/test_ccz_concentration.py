"""
Pytest verification suite for Cycle #107 (QIQCOP op_bc61eaba5c332fec):
Universal Eight-Copy Magic State Concentration to |CCZ>.

Checks:
1. AST zero-float compliance (0 float literals, 0 float/complex calls, 0 float dtype references)
   on both verification scripts.
2. Theorem 1: Invariant-theoretic decomposition, Bloch identity, exact diagonal inverse Gram
   matrices for n in {6,7,8,9}, universal CP ceilings (1/2, 7/8, 7/6, 7/5), and exact n=10 break.
3. Theorems 2 & 3: Explicit 0-ancilla 4-measurement adaptive stabilizer protocol Lambda_stab (m_3)
   and 15-accepted-Kraus KSP/CSP instrument Lambda_CSP (7/6 m_3 = p_8^CP), including exact
   CPTP completeness, stabilizer annihilation, and Dicke-basis universal decoding.
4. Theorem 4: Universal ancilla elimination and exact 135/120 classification of all 255 nontrivial
   4-qubit Paulis on the residual state |eta_->.
5. Theorem 5a & 5b: Exact 153-orbit (4095-Pauli) Bellman optimality certificate (12/14 = m_3),
   live exact Bellman spot-checks on representative orbits, and exact enumeration of all 55
   canonical even-weight Venn triples (1 rank-2 + 54 rank-3).
"""
import ast
import hashlib
import json
import pathlib
import sys
from collections import Counter
from fractions import Fraction

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import verify_zero_float as vzf  # noqa: E402
import verify_bellman_s11_exact as vbs  # noqa: E402


def _ast_zero_float_counts(path: pathlib.Path):
    tree = ast.parse(path.read_text(encoding="utf-8"))
    float_lits = 0
    float_calls = 0
    float_names = 0
    bad_names = {
        "float", "complex", "float16", "float32", "float64", "complex64", "complex128",
        "sqrt", "sin", "cos", "tan", "log", "exp", "isclose", "allclose", "linalg",
    }
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_lits += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in bad_names:
            float_calls += 1
        elif isinstance(node, ast.Name) and node.id in bad_names:
            float_names += 1
        elif isinstance(node, ast.Attribute) and node.attr in bad_names:
            float_names += 1
    return (float_lits, float_calls, float_names)


def test_ast_zero_float_compliance():
    for rel in ("scripts/verify_zero_float.py", "scripts/verify_bellman_s11_exact.py"):
        counts = _ast_zero_float_counts(ROOT / rel)
        assert counts == (0, 0, 0), f"Floating-point reference in {rel}: AST={counts}"


def test_theorem_1_invariant_decomposition_and_cp_ceilings():
    vzf.verify_theorem_1()


def test_theorems_2_and_3_protocols_and_cptp():
    vzf.verify_theorems_2_and_3()


def test_theorem_4_residual_eta_minus_obstruction():
    vzf.verify_theorem_4()


def test_theorem_5b_even_weight_triples_55():
    vzf.verify_even_weight_triples()


def test_theorem_5a_bellman_certificate_integrity_and_spot_checks():
    cert_path = ROOT / "certificates" / "bellman_s11_153_orbits.json"
    cert_bytes = cert_path.read_bytes()
    assert hashlib.sha256(cert_bytes).hexdigest() == "d12b517b571dfbec351a63d5e7990c678054bdd08eba723ef72e66107a356fff"
    data = json.loads(cert_bytes.decode("utf-8"))

    assert data["total_paulis"] == 4095
    assert data["symmetry_group_order"] == 48
    assert data["num_orbits"] == 153
    assert data["v11_norm2"] == 14
    assert data["wbad_norm2"] == 2
    assert Fraction(data["global_max_norm2"]) == Fraction(12)
    assert Fraction(data["ratio_to_m3"]) == Fraction(1)

    orbits = data["orbits"]
    assert len(orbits) == 153
    assert sum(o["orbit_size"] for o in orbits) == 4095

    recomputed_dist = Counter()
    max_val = Fraction(0)
    for o in orbits:
        pv = Fraction(o["plus_val"])
        mv = Fraction(o["minus_val"])
        tv = Fraction(o["total_val"])
        assert pv + mv == tv
        assert tv <= Fraction(12)
        if tv > max_val:
            max_val = tv
        recomputed_dist[str(tv)] += o["orbit_size"]

    assert max_val == Fraction(12)
    assert dict(recomputed_dist) == {"12": 2275, "10": 868, "8": 952}
    assert data["distribution"] == {"12": 2275, "10": 868, "8": 952}

    # Live exact zero-float Bellman spot-checks across all three achieved values (8, 10, 12)
    pick_by_val = {}
    for o in orbits:
        tv = o["total_val"]
        if tv not in pick_by_val:
            pick_by_val[tv] = o
    assert set(pick_by_val.keys()) == {"8", "10", "12"}

    for tv, o in pick_by_val.items():
        oid, ra, rb, sz, pv, mv, tot = vbs._eval_orbit(
            (o["orbit_id"], o["rep_a"], o["rep_b"], o["orbit_size"])
        )
        assert oid == o["orbit_id"]
        assert (ra, rb, sz) == (o["rep_a"], o["rep_b"], o["orbit_size"])
        assert Fraction(pv) == Fraction(o["plus_val"])
        assert Fraction(mv) == Fraction(o["minus_val"])
        assert Fraction(tot) == Fraction(tv)
