# Refuting the 2/3 Conjecture for Eight-Copy Universal Magic State Concentration

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)  
**Target Open Problem:** QIQCOP `op_bc61eaba5c332fec` (*Optimal universal eight-copy concentration to a CCZ state*, derived from J. Rizzo and L. Leone, *Universal magic state concentration*, arXiv:2608.13376v1, 2026).

---

## Summary of Main Results

Let $m_3(\psi) = \frac{1}{2}(1 - x^6 - y^6 - z^6)$ be the linear stabilizer Rényi-3 monotone of an arbitrary pure single-qubit state $\ket{\psi}$. Rizzo and Leone (2026) proved $\frac{2}{3} m_3(\psi) \le p_8^*(\psi) \le \frac{7}{6} m_3(\psi)$ and left open whether $p_8^*(\psi) = \frac{2}{3} m_3(\psi)$.

This repository contains the complete LaTeX manuscript, pure-`Init` Lean 4.36.0 formalization, and zero-float exact verification suite establishing:

1. **Invariant-Theoretic Decomposition & Exact Universal CP Ceilings (Theorem 2.2):** Using Klein's octahedral invariant $\Phi_6(u,v) = uv(u^4-v^4)$, the orthogonal complement $\mathcal{V}_n = (\mathcal{S}_{\mathrm{stab}}^{(n)})^\perp = \Phi_6 \cdot \mathrm{Sym}^{n-6}(\mathbb{C}^2)$ has strictly diagonal Gram matrices for $n \in \{6,7,8,9\}$, yielding universal CP ceilings $p_n^{\mathrm{CP}}(\psi) \le c_n^{\mathrm{CP}} m_3(\psi)$ with $(c_6^{\mathrm{CP}}, c_7^{\mathrm{CP}}, c_8^{\mathrm{CP}}, c_9^{\mathrm{CP}}) = (\frac{1}{2}, \frac{7}{8}, \frac{7}{6}, \frac{7}{5})$, and an exact off-diagonal breakdown at $n=10$ ($(G_{10}^{-1})_{0,4} = \frac{25}{68} \neq 0$).
2. **Explicit 0-Ancilla Adaptive Stabilizer Protocol Refuting $p_8^* = \frac{2}{3} m_3$ (Theorem 3.2):** An explicit ancilla-free, catalyst-free stabilizer protocol $\Lambda_{\mathrm{stab}} \in \mathcal{U}_8$ using 4 mutually commuting Pauli measurements per branch (in the $U_S$-aligned frame) achieves $p_{\Lambda_{\mathrm{stab}}}(\psi) = m_3(\psi)$ identically for all pure qubit states $\psi$, refuting the $\frac{2}{3}$ conjecture by $+50\%$ and narrowing the eight-copy stabilizer window to $[1, \frac{7}{6}] m_3(\psi)$.
3. **Exact CKSP/KSP/CSP Saturation of the Universal CP Ceiling (Theorem 4.2):** An explicit completely Kraus-stabilizer-preserving ($\mathrm{CKSP}$, hence both $\mathrm{KSP}$ and $\mathrm{CSP}$) quantum instrument $\Lambda_{\mathrm{CSP}}$ with 15 accepted Kraus operators achieves $p_{\Lambda_{\mathrm{CSP}}}(\psi) = \frac{7}{6} m_3(\psi) = p_8^{\mathrm{CP}}(\psi)$ identically.
4. **Universal Ancilla Elimination & Residual 4-Qubit Obstruction (Theorems 5.1 & 5.2):** Stabilizer ancillas cannot increase universal conversion probability for any trivial-stabilizer target ($m \le n$). On the 4-qubit residual state $\ket{\eta_-} = \frac{1}{\sqrt{6}}(\ket{0001}+\ket{0010}+\ket{0100}+\ket{0110}+\ket{1000}+\ket{1001})$ (flat Pauli spectrum $\{1^1, (\frac{1}{3})^{135}, 0^{120}\}$), all 255 nontrivial 4-qubit Paulis partition into 135 Class I Paulis ($\frac{2}{3}\ket{\mathrm{CCZ}} \oplus \frac{1}{3}\mathrm{stab}$) and 120 Class II Paulis ($\frac{1}{2}+\frac{1}{2}$ non-CCZ Hoggar-type flat-spectrum branches), proving $p_{\max}^{\mathrm{Stab}}(\ket{\eta_-} \to \ket{\mathrm{CCZ}}) = \frac{2}{3} < 1 = p_{\max}^{\mathrm{CKSP}}(\ket{\eta_-} \to \ket{\mathrm{CCZ}})$.
5. **Exact Parity-Sector Bellman Optimality & 55 Even-Weight Triples (Theorem 6.3):** Exact zero-float Bellman dynamic programming across all 4095 nontrivial 6-qubit Paulis (153 orbits under $S_4 \times \mathbb{Z}_2$) proves $p_8^{\mathrm{Stab,par}}(\psi) = m_3(\psi) < \frac{7}{6} m_3(\psi) = p_8^{\mathrm{CKSP}}(\psi)$ for all parity-first protocols $\mathcal{U}_8^{\mathrm{par}}$, and classifies all 55 canonical even-weight Venn triples (1 rank-2 + 54 rank-3) as a necessary condition on unrestricted leaves. Whether any non-parity-first protocol in $\mathcal{U}_8 \setminus \mathcal{U}_8^{\mathrm{par}}$ can exceed $m_3(\psi)$ remains open.

---

## Verification & Reproducibility

### 1. Lean 4.36.0 pure-`Init` Formalization (`lean/CCZConc/`)
- **Zero external dependencies** (no Mathlib), **113 public theorems** (162 total), **54 headline theorems** audited in `CCZConc.AuditAxioms`.
- **Zero `sorry`, zero `Classical.choice`, zero `native_decide`** (all audited theorems depend solely on subsets of `{propext, Quot.sound}`).

```bash
cd lean
lake build --wfail
lake env lean CCZConc/AuditAxioms.lean
```

### 2. Zero-Float Python Suite (`scripts/`, `tests/`, `certificates/`)
- Audited via AST inspection (`AST=(0,0,0)`): zero floating-point literals, zero `float`/`complex` casts or dtypes, runtime `int64` overflow assertions.

```bash
pytest -W error -v tests/
```

To regenerate the full 153-orbit (4095-Pauli) Bellman optimality certificate from scratch (~9.5 minutes on 8 cores):

```bash
python -W error scripts/verify_bellman_s11_exact.py
```

---

## Repository Layout

- `paper/main.tex`, `paper/references.bib`: Complete LaTeX manuscript (CC-BY-4.0)
- `lean/`: Self-contained pure-`Init` Lean 4.36.0 library (`CCZConc/{Field,VecBase,Witnesses,EtaWitnesses,InvariantTheory,Protocols,Obstruction,AuditAxioms}.lean`)
- `scripts/verify_zero_float.py`: Zero-float verifier for Theorems 2.2, 3.2, 4.2, 5.2 (including constructive 3-qubit Clifford-to-CCZ certification for all 135 Class I branches), and 6.3(b) (55 triples)
- `scripts/verify_bellman_s11_exact.py`: Exact zero-float Bellman DP over all 4095 6-qubit Paulis (153 orbits)
- `certificates/bellman_s11_153_orbits.json`: Complete 153-orbit Bellman certificate
- `tests/test_ccz_concentration.py`: `pytest -W error` test suite

## Licenses

- Code, Lean 4 formalization, and certificates: **MIT License** (`LICENSE`)
- Manuscript (`paper/`): **CC-BY-4.0**
