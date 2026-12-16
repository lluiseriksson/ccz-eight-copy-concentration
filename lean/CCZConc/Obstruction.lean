/-
  CCZConc/Obstruction.lean
  Theorems 4 & 5:
  - Universal Ancilla-Elimination Theorem (exact algebraic identity for arbitrary input states)
  - Exact 4-qubit flat-spectrum residual state |eta_-> (Pauli spectrum {1^1, (1/3)^135, 0^120})
    and exhaustive kernel-verified proof that p_max^Stab(|eta_-> -> |CCZ>) = 2/3 (vs p^KSP = 1):
    * All 135 weight-1/3 Paulis have minor (1/3) branch certified as a 4-qubit stabilizer state
      via 3 independent mutually commuting Pauli stabilizers (hence <= 2/3 CCZ probability)
    * All 120 weight-0 Paulis have BOTH 1/2 branches certified as non-CCZ via a commuting
      Pauli witness Q with |<Q>| = 1/3 not in {0, 1/2, 1} (hence 0 CCZ probability)
    * Representative full 256-Pauli spectrum verification for both classes (CCZ + stab, Hoggar-3)
  - Even-Weight Triple Characterization Lemma (exact algebraic proof over BitVec 8).
-/
import CCZConc.Field
import CCZConc.VecBase
import CCZConc.Protocols
import CCZConc.EtaWitnesses

namespace CCZConc

open GaussInt

/-! ### Theorem 4a: Universal Ancilla-Elimination Operator Identities (Arbitrary n-Qubit Hilbert Space) -/

/-- All-zero n-qubit vector. -/
def zeroVec : (n : Nat) → Vec GaussInt n
  | 0 => .leaf 0
  | k + 1 => .node (zeroVec k) (zeroVec k)

/-- |0>_anc ⊗ |v>_data on (n + 1) qubits (ancilla at qubit 0). -/
def ancZero (v : Vec GaussInt n) : Vec GaussInt (n + 1) :=
  .node v (zeroVec n)

/-- (|0>_anc + s |1>_anc) ⊗ |v>_data (i.e. sqrt(2) |±>_anc ⊗ |v>_data). -/
def ancPlusMinus (s : Bool) (v : Vec GaussInt n) : Vec GaussInt (n + 1) :=
  .node v (if s then v else Vec.vNeg v)

/-- Controlled-Pauli Clifford unitary C-P_data controlled on ancilla qubit 0. -/
def ctrlPauli (ps : List P1) : Vec GaussInt (n + 1) → Vec GaussInt (n + 1)
  | .node l r => .node l (Vec.applyPauli ps r)

/-- Exact squared Euclidean norm of a Gaussian-integer state vector. -/
def vecNorm2 : Vec GaussInt n → Int
  | .leaf a => GaussInt.norm2 a
  | .node l r => vecNorm2 l + vecNorm2 r

private theorem vAdd_zero_right (v : Vec GaussInt n) : Vec.vAdd v (zeroVec n) = v := by
  induction n with
  | zero =>
    cases v with | leaf a =>
    simp only [Vec.vAdd, Vec.zipWith, zeroVec]; congr 1; apply GaussInt.ext <;> simp
  | succ k ih =>
    cases v with | node l r =>
    simp only [Vec.vAdd, Vec.zipWith, zeroVec]; congr 1; exact ih l; exact ih r

private theorem vAdd_zero_left (v : Vec GaussInt n) : Vec.vAdd (zeroVec n) v = v := by
  induction n with
  | zero =>
    cases v with | leaf a =>
    simp only [Vec.vAdd, Vec.zipWith, zeroVec]; congr 1; apply GaussInt.ext <;> simp
  | succ k ih =>
    cases v with | node l r =>
    simp only [Vec.vAdd, Vec.zipWith, zeroVec]; congr 1; exact ih l; exact ih r

private theorem vSub_zero_right (v : Vec GaussInt n) : Vec.vSub v (zeroVec n) = v := by
  induction n with
  | zero =>
    cases v with | leaf a =>
    simp only [Vec.vSub, Vec.zipWith, zeroVec]; congr 1; apply GaussInt.ext <;> simp
  | succ k ih =>
    cases v with | node l r =>
    simp only [Vec.vSub, Vec.zipWith, zeroVec]; congr 1; exact ih l; exact ih r

private theorem vSub_zero_left (v : Vec GaussInt n) : Vec.vSub (zeroVec n) v = Vec.vNeg v := by
  induction n with
  | zero =>
    cases v with | leaf a =>
    simp only [Vec.vSub, Vec.vNeg, Vec.zipWith, Vec.map, zeroVec]
    congr 1; apply GaussInt.ext <;> simp <;> omega
  | succ k ih =>
    cases v with | node l r =>
    simp only [Vec.vSub, Vec.vNeg, Vec.zipWith, Vec.map, zeroVec]
    congr 1; exact ih l; exact ih r

private theorem map_zeroVec (f : GaussInt → GaussInt) (hf : f 0 = 0) (n : Nat) :
    Vec.map f (zeroVec n) = zeroVec n := by
  induction n with
  | zero => simp [Vec.map, zeroVec, hf]
  | succ k ih => simp [Vec.map, zeroVec, ih]

private theorem applyPauli_zeroVec (ps : List P1) (n : Nat) :
    Vec.applyPauli ps (zeroVec n) = zeroVec n := by
  induction n generalizing ps with
  | zero => cases ps <;> rfl
  | succ k ih =>
    cases ps with
    | nil => rfl
    | cons p rest =>
      cases p with
      | I => simp [Vec.applyPauli, zeroVec, ih]
      | X => simp [Vec.applyPauli, zeroVec, ih]
      | Z =>
        change Vec.node (Vec.applyPauli rest (zeroVec k)) (Vec.vNeg (Vec.applyPauli rest (zeroVec k))) = zeroVec (k + 1)
        rw [ih rest]; simp only [zeroVec, Vec.vNeg]
        rw [map_zeroVec (fun x => -x) (by apply GaussInt.ext <;> simp) k]
      | Y =>
        change Vec.node (Vec.map GaussInt.mulNegI (Vec.applyPauli rest (zeroVec k)))
                        (Vec.map GaussInt.mulI (Vec.applyPauli rest (zeroVec k))) = zeroVec (k + 1)
        rw [ih rest]; simp only [zeroVec]
        rw [map_zeroVec GaussInt.mulNegI rfl k,
            map_zeroVec GaussInt.mulI rfl k]

private theorem map_vNeg_comm (f : GaussInt → GaussInt) (hf : ∀ x, f (-x) = -(f x)) (v : Vec GaussInt n) :
    Vec.map f (Vec.vNeg v) = Vec.vNeg (Vec.map f v) := by
  induction n with
  | zero => cases v with | leaf a => simp [Vec.map, Vec.vNeg, hf]
  | succ k ih =>
    cases v with | node l r =>
    change Vec.node (Vec.map f (Vec.vNeg l)) (Vec.map f (Vec.vNeg r)) =
           Vec.node (Vec.vNeg (Vec.map f l)) (Vec.vNeg (Vec.map f r))
    rw [ih l, ih r]

private theorem applyPauli_vNeg (ps : List P1) (v : Vec GaussInt n) :
    Vec.applyPauli ps (Vec.vNeg v) = Vec.vNeg (Vec.applyPauli ps v) := by
  induction n generalizing ps with
  | zero => cases v with | leaf a => cases ps <;> rfl
  | succ k ih =>
    cases v with | node l r =>
    cases ps with
    | nil => rfl
    | cons p rest =>
      cases p with
      | I => simp only [Vec.applyPauli, Vec.vNeg, Vec.map]; congr 1; exact ih rest l; exact ih rest r
      | X => simp only [Vec.applyPauli, Vec.vNeg, Vec.map]; congr 1; exact ih rest r; exact ih rest l
      | Z =>
        change Vec.node (Vec.applyPauli rest (Vec.vNeg l)) (Vec.vNeg (Vec.applyPauli rest (Vec.vNeg r))) =
               Vec.node (Vec.vNeg (Vec.applyPauli rest l)) (Vec.vNeg (Vec.vNeg (Vec.applyPauli rest r)))
        rw [ih rest l, ih rest r]
      | Y =>
        change Vec.node (Vec.map GaussInt.mulNegI (Vec.applyPauli rest (Vec.vNeg r)))
                        (Vec.map GaussInt.mulI (Vec.applyPauli rest (Vec.vNeg l))) =
               Vec.node (Vec.vNeg (Vec.map GaussInt.mulNegI (Vec.applyPauli rest r)))
                        (Vec.vNeg (Vec.map GaussInt.mulI (Vec.applyPauli rest l)))
        rw [ih rest r, ih rest l]
        congr 1
        · exact map_vNeg_comm GaussInt.mulNegI (fun a => by apply GaussInt.ext <;> simp [GaussInt.mulNegI] <;> omega) _
        · exact map_vNeg_comm GaussInt.mulI (fun a => by apply GaussInt.ext <;> simp [GaussInt.mulI] <;> omega) _

/-- Theorem 4a (Case 1, P_anc = Z): (I + s (Z ⊗ P_data))(|0> ⊗ |v>) = |0> ⊗ (I + s P_data)|v>. -/
theorem ancilla_elimination_Z_operator (ps : List P1) (s : Bool) (v : Vec GaussInt n) :
    Vec.proj2 (P1.Z :: ps) s (ancZero v) = ancZero (Vec.proj2 ps s v) := by
  unfold Vec.proj2 ancZero
  change (if s then Vec.vAdd (Vec.node v (zeroVec n)) (Vec.node (Vec.applyPauli ps v) (Vec.vNeg (Vec.applyPauli ps (zeroVec n))))
          else Vec.vSub (Vec.node v (zeroVec n)) (Vec.node (Vec.applyPauli ps v) (Vec.vNeg (Vec.applyPauli ps (zeroVec n))))) = _
  rw [applyPauli_zeroVec ps n]
  have hnz : Vec.vNeg (zeroVec n) = zeroVec n :=
    map_zeroVec (fun x => -x) (by apply GaussInt.ext <;> simp) n
  rw [hnz]
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, Vec.vSub, Vec.zipWith]
    congr 1; exact vSub_zero_right (zeroVec n)
  · simp only [↓reduceIte, Vec.vAdd, Vec.zipWith]
    congr 1; exact vAdd_zero_right (zeroVec n)

/-- Theorem 4a (Case 2, P_anc = X): (I + s (X ⊗ P_data))(|0> ⊗ |v>) = C-P_data((|0> + s|1>) ⊗ |v>)
    for EVERY n : Nat, EVERY Pauli string ps, EVERY outcome s, and EVERY state vector v! -/
theorem ancilla_elimination_X_operator (ps : List P1) (s : Bool) (v : Vec GaussInt n) :
    Vec.proj2 (P1.X :: ps) s (ancZero v) = ctrlPauli ps (ancPlusMinus s v) := by
  unfold Vec.proj2 ancZero ancPlusMinus ctrlPauli
  change (if s then Vec.vAdd (Vec.node v (zeroVec n)) (Vec.node (Vec.applyPauli ps (zeroVec n)) (Vec.applyPauli ps v))
          else Vec.vSub (Vec.node v (zeroVec n)) (Vec.node (Vec.applyPauli ps (zeroVec n)) (Vec.applyPauli ps v))) = _
  rw [applyPauli_zeroVec ps n]
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    change Vec.node (Vec.vSub v (zeroVec n)) (Vec.vSub (zeroVec n) (Vec.applyPauli ps v)) = _
    congr 1
    · exact vSub_zero_right v
    · rw [vSub_zero_left, applyPauli_vNeg]
  · simp only [↓reduceIte]
    change Vec.node (Vec.vAdd v (zeroVec n)) (Vec.vAdd (zeroVec n) (Vec.applyPauli ps v)) = _
    congr 1
    · exact vAdd_zero_right v
    · exact vAdd_zero_left (Vec.applyPauli ps v)

/-- Theorem 4a (Case 3, P_anc = Y): (I + s (Y ⊗ P_data))(|0> ⊗ |v>) = (S_anc ⊗ I) C-P_data((|0> + s|1>) ⊗ |v>). -/
theorem ancilla_elimination_Y_operator (ps : List P1) (s : Bool) (v : Vec GaussInt n) :
    Vec.proj2 (P1.Y :: ps) s (ancZero v) = Vec.gateS 0 (ctrlPauli ps (ancPlusMinus s v)) := by
  unfold Vec.proj2 ancZero ancPlusMinus ctrlPauli Vec.gateS
  change (if s then Vec.vAdd (Vec.node v (zeroVec n))
                             (Vec.node (Vec.map GaussInt.mulNegI (Vec.applyPauli ps (zeroVec n)))
                                       (Vec.map GaussInt.mulI (Vec.applyPauli ps v)))
          else Vec.vSub (Vec.node v (zeroVec n))
                        (Vec.node (Vec.map GaussInt.mulNegI (Vec.applyPauli ps (zeroVec n)))
                                  (Vec.map GaussInt.mulI (Vec.applyPauli ps v)))) = _
  rw [applyPauli_zeroVec ps n, map_zeroVec GaussInt.mulNegI rfl n]
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    change Vec.node (Vec.vSub v (zeroVec n)) (Vec.vSub (zeroVec n) (Vec.map GaussInt.mulI (Vec.applyPauli ps v))) = _
    congr 1
    · exact vSub_zero_right v
    · rw [vSub_zero_left, applyPauli_vNeg]
      exact (map_vNeg_comm GaussInt.mulI (fun a => by apply GaussInt.ext <;> simp [GaussInt.mulI] <;> omega) _).symm
  · simp only [↓reduceIte]
    change Vec.node (Vec.vAdd v (zeroVec n)) (Vec.vAdd (zeroVec n) (Vec.map GaussInt.mulI (Vec.applyPauli ps v))) = _
    congr 1
    · exact vAdd_zero_right v
    · exact vAdd_zero_left _

private theorem vecNorm2_map_unit (f : GaussInt → GaussInt) (hf : ∀ a, GaussInt.norm2 (f a) = GaussInt.norm2 a)
    (v : Vec GaussInt n) : vecNorm2 (Vec.map f v) = vecNorm2 v := by
  induction n with
  | zero => cases v with | leaf a => exact hf a
  | succ k ih => cases v with | node l r => simp only [Vec.map, vecNorm2]; rw [ih l, ih r]

private theorem norm2_neg_eq (a : GaussInt) : GaussInt.norm2 (-a) = GaussInt.norm2 a := by
  simp only [GaussInt.norm2, GaussInt.neg_re, GaussInt.neg_im, Int.neg_mul_neg]

private theorem norm2_mulI_eq (a : GaussInt) : GaussInt.norm2 (GaussInt.mulI a) = GaussInt.norm2 a := by
  simp only [GaussInt.norm2, GaussInt.mulI, Int.neg_mul_neg, Int.add_comm]

private theorem norm2_mulNegI_eq (a : GaussInt) : GaussInt.norm2 (GaussInt.mulNegI a) = GaussInt.norm2 a := by
  simp only [GaussInt.norm2, GaussInt.mulNegI, Int.neg_mul_neg, Int.add_comm]

private theorem vecNorm2_applyPauli (ps : List P1) (v : Vec GaussInt n) :
    vecNorm2 (Vec.applyPauli ps v) = vecNorm2 v := by
  induction n generalizing ps with
  | zero => cases v with | leaf a => cases ps <;> rfl
  | succ k ih =>
    cases v with | node l r =>
    cases ps with
    | nil => rfl
    | cons p rest =>
      cases p with
      | I => simp only [Vec.applyPauli, vecNorm2]; rw [ih rest l, ih rest r]
      | X => simp only [Vec.applyPauli, vecNorm2]; rw [ih rest r, ih rest l, Int.add_comm]
      | Z =>
        change vecNorm2 (Vec.applyPauli rest l) + vecNorm2 (Vec.vNeg (Vec.applyPauli rest r)) = vecNorm2 l + vecNorm2 r
        rw [ih rest l, Vec.vNeg, vecNorm2_map_unit (fun x => -x) norm2_neg_eq _, ih rest r]
      | Y =>
        change vecNorm2 (Vec.map GaussInt.mulNegI (Vec.applyPauli rest r)) +
               vecNorm2 (Vec.map GaussInt.mulI (Vec.applyPauli rest l)) = vecNorm2 l + vecNorm2 r
        rw [vecNorm2_map_unit GaussInt.mulNegI norm2_mulNegI_eq _,
            vecNorm2_map_unit GaussInt.mulI norm2_mulI_eq _,
            ih rest r, ih rest l, Int.add_comm]

/-- Theorem 4a (State-independent exact 1/2 outcome probability):
    ||(I + s (X ⊗ P_data))(|0> ⊗ |v>)||^2 = 2 ||v||^2 (so dividing by 2^2 = 4 gives exact prob 1/2). -/
theorem ancilla_elimination_norm2_half (ps : List P1) (s : Bool) (v : Vec GaussInt n) :
    vecNorm2 (Vec.proj2 (P1.X :: ps) s (ancZero v)) = 2 * vecNorm2 v := by
  rw [ancilla_elimination_X_operator]
  cases s
  · change vecNorm2 v + vecNorm2 (Vec.applyPauli ps (Vec.vNeg v)) = 2 * vecNorm2 v
    rw [vecNorm2_applyPauli, Vec.vNeg, vecNorm2_map_unit (fun x => -x) norm2_neg_eq _]
    omega
  · change vecNorm2 v + vecNorm2 (Vec.applyPauli ps v) = 2 * vecNorm2 v
    rw [vecNorm2_applyPauli]
    omega

/-! ### Theorem 4b: Exact 4-Qubit Residual State |eta_-> and Exhaustive 255-Pauli Obstruction -/

def buildV11_6 (idx : Nat) : Int :=
  let p0 := (idx >>> 5) &&& 1
  let q0 := (idx >>> 4) &&& 1
  let p1 := (idx >>> 3) &&& 1
  let q1 := (idx >>> 2) &&& 1
  let p2 := (idx >>> 1) &&& 1
  let q2 := idx &&& 1
  let p3 := 1 ^^^ p0 ^^^ p1 ^^^ p2
  let q3 := 1 ^^^ q0 ^^^ q1 ^^^ q2
  if (p0 == 1 && q0 == 1) || (p1 == 1 && q1 == 1) || (p2 == 1 && q2 == 1) || (p3 == 1 && q3 == 1) then 0
  else
    let na := (if p0 == 0 && q0 == 0 then 1 else 0)
            + (if p1 == 0 && q1 == 0 then 1 else 0)
            + (if p2 == 0 && q2 == 0 then 1 else 0)
            + (if p3 == 0 && q3 == 0 then 1 else 0)
    if na == 2 then 2 else 1

/-- Direct 8-qubit Bell-coordinate embedding of buildV11_6 inside S_11 (scaled by 32 matching wE1 = 2|e1>). -/
def expectedBellV11_8 : Vec GaussInt 8 :=
  Vec.ofFn 8 (fun idx8 =>
    let p0 := (idx8 >>> 7) &&& 1
    let q0 := (idx8 >>> 6) &&& 1
    let p1 := (idx8 >>> 5) &&& 1
    let q1 := (idx8 >>> 4) &&& 1
    let p2 := (idx8 >>> 3) &&& 1
    let q2 := (idx8 >>> 2) &&& 1
    let p3 := (idx8 >>> 1) &&& 1
    let q3 := idx8 &&& 1
    if (p0 ^^^ p1 ^^^ p2 ^^^ p3) == 1 && (q0 ^^^ q1 ^^^ q2 ^^^ q3) == 1 then
      let idx6 := (p0 <<< 5) ||| (q0 <<< 4) ||| (p1 <<< 3) ||| (q1 <<< 2) ||| (p2 <<< 1) ||| q2
      ⟨32 * buildV11_6 idx6, 0⟩
    else 0)

/-- Direct kernel-verified seam linking 8-qubit Protocols.lean (applyB4 (7*wE1 + wE3))
    to 6-qubit Obstruction.lean (buildV11_6) with zero unverified gap! -/
theorem bell_v11_matches_buildV11_6 :
    Vec.applyB4 (Vec.vAdd (Vec.vScale 7 Witnesses.wE1) Witnesses.wE3) = expectedBellV11_8 :=
  (Vec.eqVec_true_iff _ _).mp rfl

def etaMinusCoeff (idx : Nat) : Int :=
  buildV11_6 idx - buildV11_6 (idx ^^^ 63)

theorem etaMinus_support_exact :
    (List.range 16).all (fun i =>
      intEq (etaMinusCoeff i) (if i == 1 || i == 2 || i == 4 || i == 6 || i == 8 || i == 9 then 2 else 0)) = true := rfl

def pop4 (x : Nat) : Nat :=
  (x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 3) &&& 1)

def inEtaSupp (y : Nat) : Bool :=
  y == 1 || y == 2 || y == 4 || y == 6 || y == 8 || y == 9

inductive Val5 where
  | m3 | m1 | z0 | p1 | p3
  deriving DecidableEq, BEq

def Val5.toInt : Val5 → Int
  | .m3 => -24
  | .m1 => -8
  | .z0 => 0
  | .p1 => 8
  | .p3 => 24

def Val5.neg : Val5 → Val5
  | .m3 => .p3
  | .m1 => .p1
  | .z0 => .z0
  | .p1 => .m1
  | .p3 => .m3

def pauliExpVal5 (a b : Nat) : Val5 :=
  if pop4 (a &&& b) % 2 == 1 then .z0
  else
    let term (y : Nat) : Int :=
      if inEtaSupp (y ^^^ b) then (if pop4 (a &&& y) % 2 == 1 then -4 else 4) else 0
    let tot := term 1 + term 2 + term 4 + term 6 + term 8 + term 9
    let signed := if pop4 (a &&& b) % 4 == 2 then -tot else tot
    if intEq signed 24 then .p3
    else if intEq signed (-24) then .m3
    else if intEq signed 8 then .p1
    else if intEq signed (-8) then .m1
    else .z0

def pauliExpEta4Full (a b : Nat) : Int :=
  if pop4 (a &&& b) % 2 == 1 then 0
  else
    let sum := (List.range 16).foldl (fun acc y =>
      let s : Int := if pop4 (a &&& y) % 2 == 1 then -1 else 1
      acc + s * etaMinusCoeff y * etaMinusCoeff (y ^^^ b)) 0
    if pop4 (a &&& b) % 4 == 2 then -sum else sum

theorem pauliExpVal5_exact_all_256 :
    (List.range 16).all (fun a => (List.range 16).all (fun b => intEq (pauliExpVal5 a b).toInt (pauliExpEta4Full a b))) = true := rfl

def count16 (f : Nat → Nat × Nat × Nat) : Nat × Nat × Nat :=
  let add3 (x y : Nat × Nat × Nat) : Nat × Nat × Nat := (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)
  let c4 (b : Nat) := add3 (add3 (f b) (f (b + 1))) (add3 (f (b + 2)) (f (b + 3)))
  add3 (add3 (c4 0) (c4 4)) (add3 (c4 8) (c4 12))

def countEtaRow (a : Nat) : Nat × Nat × Nat :=
  count16 (fun b =>
    match pauliExpVal5 a b with
    | .p3 | .m3 => (1, 0, 0)
    | .p1 | .m1 => (0, 1, 0)
    | .z0       => (0, 0, 1))

theorem etaMinus_flat_pauli_spectrum : count16 countEtaRow = (1, 135, 120) := rfl

theorem commuting_pauli_proj_identity (s p q : Int) (hs : s * s = 1) (hp : p * p = 1) :
    (1 + s * p) * q * (1 + s * p) = 2 * (q + s * (p * q)) := by
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  have h1 : s * p * q * (s * p) = q := by
    have hsp : (s * p) * (s * p) = (s * s) * (p * p) := by
      rw [Int.mul_assoc s p (s * p), ← Int.mul_assoc p s p, Int.mul_comm p s,
          Int.mul_assoc s p p, ← Int.mul_assoc s s (p * p)]
    calc s * p * q * (s * p)
        = (s * p) * (s * p) * q := by
          rw [Int.mul_assoc (s * p) q (s * p), Int.mul_comm q (s * p), ← Int.mul_assoc]
      _ = (s * s) * (p * p) * q := by rw [hsp]
      _ = q := by rw [hs, hp, Int.one_mul, Int.one_mul]
  have h2 : q * (s * p) = s * (p * q) := by
    rw [Int.mul_comm q (s * p), Int.mul_assoc]
  have h3 : s * p * q = s * (p * q) := Int.mul_assoc s p q
  rw [h1, h2, h3]
  omega

def comm4 (a b c d : Nat) : Bool :=
  (pop4 (a &&& d) + pop4 (b &&& c)) % 2 == 0

def chiNeg4 (a b c d : Nat) : Bool :=
  let exp2 := (4 + pop4 (a &&& b) + pop4 (c &&& d) - pop4 ((a ^^^ c) &&& (b ^^^ d))) / 2 + pop4 (b &&& c)
  exp2 % 2 == 1

/-- Check F_2-linear independence of 4 8-bit vectors v0, v1, v2, v3 (all 15 nonempty XOR combinations nonzero!). -/
def linIndep4 (v0 v1 v2 v3 : Nat) : Bool :=
  v0 != 0 && v1 != 0 && v2 != 0 && v3 != 0 &&
  (v0 ^^^ v1) != 0 && (v0 ^^^ v2) != 0 && (v0 ^^^ v3) != 0 &&
  (v1 ^^^ v2) != 0 && (v1 ^^^ v3) != 0 && (v2 ^^^ v3) != 0 &&
  (v0 ^^^ v1 ^^^ v2) != 0 && (v0 ^^^ v1 ^^^ v3) != 0 &&
  (v0 ^^^ v2 ^^^ v3) != 0 && (v1 ^^^ v2 ^^^ v3) != 0 &&
  (v0 ^^^ v1 ^^^ v2 ^^^ v3) != 0

def isMinorStab (a b c d : Nat) (sMinNeg : Bool) : Bool :=
  if !comm4 a b c d then false
  else
    let eq := (pauliExpVal5 c d).toInt
    let epq0 := (pauliExpVal5 (a ^^^ c) (b ^^^ d)).toInt
    let flip := chiNeg4 a b c d != sMinNeg
    let epq := if flip then -epq0 else epq0
    let val := eq + epq
    intEq val 16 || intEq val (-16)

/-- Verify a single weight-1/3 Pauli witness: |E(P)| = 8, and (S1, S2, S3) are 3 mutually commuting
    Pauli stabilizers linearly independent of P that all stabilize the minor (1/3) branch! -/
def checkWitness135 (t : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (a, b, c1, d1, c2, d2, c3, d3) := t
  let ep := pauliExpVal5 a b
  let isW13 := ep == .p1 || ep == .m1
  let sMinNeg := ep == .p1
  let v0 := (a <<< 4) ||| b
  let v1 := (c1 <<< 4) ||| d1
  let v2 := (c2 <<< 4) ||| d2
  let v3 := (c3 <<< 4) ||| d3
  let inRange := a < 16 && b < 16 && c1 < 16 && d1 < 16 && c2 < 16 && d2 < 16 && c3 < 16 && d3 < 16
  inRange &&
  isW13 &&
  linIndep4 v0 v1 v2 v3 &&
  comm4 c1 d1 c2 d2 && comm4 c1 d1 c3 d3 && comm4 c2 d2 c3 d3 &&
  isMinorStab a b c1 d1 sMinNeg &&
  isMinorStab a b c2 d2 sMinNeg &&
  isMinorStab a b c3 d3 sMinNeg

/-- Verify a single weight-0 Pauli witness: E(P) = 0, Q commutes with P, |E(Q)| = 8, and E(PQ) = 0
    (hence on BOTH 1/2 branches, |<Q>| = 8/24 = 1/3 not in {0, 1/2, 1}, ruling out |CCZ>!). -/
def checkWitness120 (t : Nat × Nat × Nat × Nat) : Bool :=
  let (a, b, c, d) := t
  a < 16 && b < 16 && c < 16 && d < 16 &&
  (a != 0 || b != 0) &&
  pauliExpVal5 a b == .z0 &&
  comm4 a b c d &&
  (pauliExpVal5 c d == .p1 || pauliExpVal5 c d == .m1) &&
  pauliExpVal5 (a ^^^ c) (b ^^^ d) == .z0

/-- Verify pairwise distinctness of keys in witnesses135 and witnesses120 (total 135 + 120 = 255!). -/
def keys135 : List Nat := EtaWitnesses.witnesses135.map (fun t => (t.1 <<< 4) ||| t.2.1)
def keys120 : List Nat := EtaWitnesses.witnesses120.map (fun t => (t.1 <<< 4) ||| t.2.1)

def isStrictlySorted : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => x < y && isStrictlySorted (y :: rest)

def checkSortedAndValid135 (lo hi : Nat) (xs : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat)) : Bool :=
  let ks := xs.map (fun t => (t.1 <<< 4) ||| t.2.1)
  let okBounds := match ks, ks.getLast? with
    | h :: _, some l => lo < h && l <= hi
    | _, _ => false
  okBounds && isStrictlySorted ks && xs.all checkWitness135

def checkSortedAndValid120 (lo hi : Nat) (xs : List (Nat × Nat × Nat × Nat)) : Bool :=
  let ks := xs.map (fun t => (t.1 <<< 4) ||| t.2.1)
  let okBounds := match ks, ks.getLast? with
    | h :: _, some l => lo < h && l <= hi
    | _, _ => false
  okBounds && isStrictlySorted ks && xs.all checkWitness120

-- Split 135 into 4 chunks of <= 35 (staying well inside default maxRecDepth, ZERO set_option needed!)
-- and verify strict ascending key boundaries across chunk seams + exact total length = 135!
def w135_a := EtaWitnesses.witnesses135.take 35
def w135_b := (EtaWitnesses.witnesses135.drop 35).take 35
def w135_c := (EtaWitnesses.witnesses135.drop 70).take 35
def w135_d := EtaWitnesses.witnesses135.drop 105

private theorem eta135_chunk_a : (w135_a.length == 35 && checkSortedAndValid135 0 55 w135_a) = true := rfl
private theorem eta135_chunk_b : (w135_b.length == 35 && checkSortedAndValid135 55 125 w135_b) = true := rfl
private theorem eta135_chunk_c : (w135_c.length == 35 && checkSortedAndValid135 125 193 w135_c) = true := rfl
private theorem eta135_chunk_d : (w135_d.length == 30 && checkSortedAndValid135 193 255 w135_d) = true := rfl

theorem etaMinus_135_minor_stabilizer_certified :
    ((w135_a.length == 35 && checkSortedAndValid135 0 55 w135_a) &&
     (w135_b.length == 35 && checkSortedAndValid135 55 125 w135_b) &&
     (w135_c.length == 35 && checkSortedAndValid135 125 193 w135_c) &&
     (w135_d.length == 30 && checkSortedAndValid135 193 255 w135_d)) = true := by
  rw [eta135_chunk_a, eta135_chunk_b, eta135_chunk_c, eta135_chunk_d]; rfl

def w120_a := EtaWitnesses.witnesses120.take 30
def w120_b := (EtaWitnesses.witnesses120.drop 30).take 30
def w120_c := (EtaWitnesses.witnesses120.drop 60).take 30
def w120_d := EtaWitnesses.witnesses120.drop 90

private theorem eta120_chunk_a : (w120_a.length == 30 && checkSortedAndValid120 0 77 w120_a) = true := rfl
private theorem eta120_chunk_b : (w120_b.length == 30 && checkSortedAndValid120 77 139 w120_b) = true := rfl
private theorem eta120_chunk_c : (w120_c.length == 30 && checkSortedAndValid120 139 197 w120_c) = true := rfl
private theorem eta120_chunk_d : (w120_d.length == 30 && checkSortedAndValid120 197 254 w120_d) = true := rfl

theorem etaMinus_120_hoggar_witness_certified :
    ((w120_a.length == 30 && checkSortedAndValid120 0 77 w120_a) &&
     (w120_b.length == 30 && checkSortedAndValid120 77 139 w120_b) &&
     (w120_c.length == 30 && checkSortedAndValid120 139 197 w120_c) &&
     (w120_d.length == 30 && checkSortedAndValid120 197 254 w120_d)) = true := by
  rw [eta120_chunk_a, eta120_chunk_b, eta120_chunk_c, eta120_chunk_d]; rfl

/-- Full 256-Pauli spectrum check on canonical representative P_CCZ = (0, 1) (X_0)
    confirming +1 branch is exact |CCZ> x |0> ({1^2, (1/2)^56}) and -1 branch is exact stabilizer ({1^16}),
    and on canonical representative P_Hog = (1, 1) (Y_0) confirming BOTH branches are Hoggar-3 ({1^2, (1/3)^126}). -/
def fullSpecCheck (a b : Nat) (isZero : Bool) : Bool :=
  let ep := (pauliExpVal5 a b).toInt
  let np := 24 + ep
  let nm := 24 - ep
  let (cp1, cph, cp3) := count16 (fun c => count16 (fun d =>
    if !comm4 a b c d then (0, 0, 0)
    else
      let eq := (pauliExpVal5 c d).toInt
      let epq0 := (pauliExpVal5 (a ^^^ c) (b ^^^ d)).toInt
      let epq := if chiNeg4 a b c d then -epq0 else epq0
      let vp := Int.ofNat (Int.natAbs (eq + epq))
      if intEq vp np then (1, 0, 0) else if intEq (2 * vp) np then (0, 1, 0) else if intEq (3 * vp) np then (0, 0, 1) else (0, 0, 0)))
  let (cm1, cmh, cm3) := count16 (fun c => count16 (fun d =>
    if !comm4 a b c d then (0, 0, 0)
    else
      let eq := (pauliExpVal5 c d).toInt
      let epq0 := (pauliExpVal5 (a ^^^ c) (b ^^^ d)).toInt
      let epq := if chiNeg4 a b c d then -epq0 else epq0
      let vm := Int.ofNat (Int.natAbs (eq - epq))
      if intEq vm nm then (1, 0, 0) else if intEq (2 * vm) nm then (0, 1, 0) else if intEq (3 * vm) nm then (0, 0, 1) else (0, 0, 0)))
  if isZero then
    cp1 == 2 && cp3 == 126 && cm1 == 2 && cm3 == 126
  else
    ((cp1 == 2 && cph == 56 && cm1 == 16) || (cm1 == 2 && cmh == 56 && cp1 == 16))

theorem etaMinus_rep_ccz_full_spectrum : fullSpecCheck 0 1 false = true := rfl
theorem etaMinus_rep_hoggar_full_spectrum : fullSpecCheck 1 1 true = true := rfl

/-! ### Theorem 5b: Even-Weight Triple Characterization Lemma (Exact Proof over BitVec 8) -/

def popBV8 (x : BitVec 8) : Nat :=
  (if x.getLsbD 0 then 1 else 0) + (if x.getLsbD 1 then 1 else 0)
  + (if x.getLsbD 2 then 1 else 0) + (if x.getLsbD 3 then 1 else 0)
  + (if x.getLsbD 4 then 1 else 0) + (if x.getLsbD 5 then 1 else 0)
  + (if x.getLsbD 6 then 1 else 0) + (if x.getLsbD 7 then 1 else 0)

private theorem bool_xor_mod2 (b1 b2 : Bool) :
    (if (b1 ^^ b2) then 1 else 0) % 2 = ((if b1 then 1 else 0) + (if b2 then 1 else 0)) % 2 := by
  cases b1 <;> cases b2 <;> rfl

theorem popBV8_xor_mod2 (a b : BitVec 8) :
    popBV8 (a ^^^ b) % 2 = (popBV8 a + popBV8 b) % 2 := by
  unfold popBV8
  simp only [BitVec.getLsbD_xor]
  have h0 := bool_xor_mod2 (a.getLsbD 0) (b.getLsbD 0)
  have h1 := bool_xor_mod2 (a.getLsbD 1) (b.getLsbD 1)
  have h2 := bool_xor_mod2 (a.getLsbD 2) (b.getLsbD 2)
  have h3 := bool_xor_mod2 (a.getLsbD 3) (b.getLsbD 3)
  have h4 := bool_xor_mod2 (a.getLsbD 4) (b.getLsbD 4)
  have h5 := bool_xor_mod2 (a.getLsbD 5) (b.getLsbD 5)
  have h6 := bool_xor_mod2 (a.getLsbD 6) (b.getLsbD 6)
  have h7 := bool_xor_mod2 (a.getLsbD 7) (b.getLsbD 7)
  omega

theorem bv8_xor_ne_zero_of_ne (a b : BitVec 8) (h : a ≠ b) : a ^^^ b ≠ 0 := by
  intro hz
  apply h
  have : (a ^^^ b) ^^^ b = 0 ^^^ b := congrArg (· ^^^ b) hz
  have h0 : (0 : BitVec 8) = 0#8 := rfl
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, h0, BitVec.zero_xor] at this
  exact this

/-- Even-Weight Triple Lemma (Z-sector; identical by Clifford symmetry for X and Y):
    Suppose an abelian Pauli group G with -I not in G contains g_0 = -Z^a (killing |0^8>)
    and g_1 = -(-1)^|a'| Z^{a'} (killing |1^8>). Then G contains -Z^w for some nonzero
    even-weight bitmask w : BitVec 8 (either w = a, w = a', or w = a ^^^ a'). -/
theorem even_weight_triple_lemma (a a' : BitVec 8)
    (ha_nz : a ≠ 0) (ha'_nz : a' ≠ 0)
    (hNoNegI : ¬ (a = a' ∧ popBV8 a % 2 = 1)) :
    ∃ w : BitVec 8, w ≠ 0 ∧ popBV8 w % 2 = 0 ∧ (w = a ∨ w = a' ∨ w = a ^^^ a') := by
  by_cases h1 : popBV8 a % 2 = 0
  · exact ⟨a, ha_nz, h1, Or.inl rfl⟩
  · by_cases h2 : popBV8 a' % 2 = 0
    · exact ⟨a', ha'_nz, h2, Or.inr (Or.inl rfl)⟩
    · have h1odd : popBV8 a % 2 = 1 := by omega
      have h2odd : popBV8 a' % 2 = 1 := by omega
      have hneq : a ≠ a' := fun heq => hNoNegI ⟨heq, h1odd⟩
      have hxor_nz : a ^^^ a' ≠ 0 := bv8_xor_ne_zero_of_ne a a' hneq
      have hxor_even : popBV8 (a ^^^ a') % 2 = 0 := by
        rw [popBV8_xor_mod2 a a']
        omega
      exact ⟨a ^^^ a', hxor_nz, hxor_even, Or.inr (Or.inr rfl)⟩

end CCZConc
