/-
  CCZConc/VecBase.lean
  Complete binary tree representation of 2^n-dimensional state vectors over GaussInt.
-/
import CCZConc.Field

namespace CCZConc

inductive Vec (α : Type) : Nat → Type where
  | leaf : α → Vec α 0
  | node : Vec α n → Vec α n → Vec α (n + 1)

namespace Vec

def map (f : α → β) : Vec α n → Vec β n
  | .leaf a => .leaf (f a)
  | .node l r => .node (map f l) (map f r)

def zipWith (f : α → β → γ) : Vec α n → Vec β n → Vec γ n
  | .leaf a, .leaf b => .leaf (f a b)
  | .node l1 r1, .node l2 r2 => .node (zipWith f l1 l2) (zipWith f r1 r2)

def get : {n : Nat} → Vec α n → Nat → α
  | 0, .leaf a, _ => a
  | m + 1, .node l r, idx =>
    let half := 2 ^ m
    if idx < half then get l idx else get r (idx - half)

def ofFn : (n : Nat) → (Nat → α) → Vec α n
  | 0, f => .leaf (f 0)
  | n + 1, f =>
    let half := 2 ^ n
    .node (ofFn n f) (ofFn n (fun i => f (i + half)))

def eqG (a b : GaussInt) : Bool := GaussInt.beqG a b

def eqVec : Vec GaussInt n → Vec GaussInt n → Bool
  | .leaf a, .leaf b => eqG a b
  | .node l1 r1, .node l2 r2 => eqVec l1 l2 && eqVec r1 r2

theorem eqG_true_iff (a b : GaussInt) : eqG a b = true ↔ a = b :=
  GaussInt.beqG_true_iff a b

theorem eqVec_true_iff (u v : Vec GaussInt n) : eqVec u v = true ↔ u = v := by
  induction n with
  | zero =>
    cases u with | leaf a => cases v with | leaf b =>
    simp [eqVec, eqG_true_iff]
  | succ k ih =>
    cases u with | node ul ur => cases v with | node vl vr =>
    simp [eqVec, Bool.and_eq_true, ih]

end Vec

end CCZConc
