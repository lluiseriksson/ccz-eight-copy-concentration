/-
  CCZConc/Field.lean
  Exact Gaussian integers Z[i] in pure Lean 4.36.0 Init (zero Mathlib, zero Classical.choice, zero floats).
-/

namespace CCZConc

/-- Constructive Int equality using GMP-accelerated Nat.beq (zero Classical.choice). -/
def intEq : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.beq a b
  | Int.negSucc a, Int.negSucc b => Nat.beq a b
  | _, _ => false

theorem intEq_true_iff : ∀ (a b : Int), intEq a b = true ↔ a = b
  | Int.ofNat m, Int.ofNat n =>
    ⟨fun hm => congrArg Int.ofNat (Nat.eq_of_beq_eq_true hm),
     fun hm => by cases Int.ofNat.inj hm; exact Nat.beq_refl m⟩
  | Int.ofNat _, Int.negSucc _ =>
    ⟨fun h => Bool.noConfusion h, fun h => Int.noConfusion h⟩
  | Int.negSucc _, Int.ofNat _ =>
    ⟨fun h => Bool.noConfusion h, fun h => Int.noConfusion h⟩
  | Int.negSucc m, Int.negSucc n =>
    ⟨fun hm => congrArg Int.negSucc (Nat.eq_of_beq_eq_true hm),
     fun hm => by cases Int.negSucc.inj hm; exact Nat.beq_refl m⟩

structure GaussInt where
  re : Int
  im : Int
  deriving Repr

namespace GaussInt

def zero : GaussInt := ⟨0, 0⟩
def one  : GaussInt := ⟨1, 0⟩
def iUnit : GaussInt := ⟨0, 1⟩

def add (a b : GaussInt) : GaussInt := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : GaussInt) : GaussInt := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : GaussInt) : GaussInt := ⟨-a.re, -a.im⟩
def mul (a b : GaussInt) : GaussInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : GaussInt) : GaussInt := ⟨a.re, -a.im⟩
def norm2 (a : GaussInt) : Int := a.re * a.re + a.im * a.im
def scaleInt (k : Int) (a : GaussInt) : GaussInt := ⟨k * a.re, k * a.im⟩
def mulI (a : GaussInt) : GaussInt := ⟨-a.im, a.re⟩
def mulNegI (a : GaussInt) : GaussInt := ⟨a.im, -a.re⟩
def beqG (a b : GaussInt) : Bool := intEq a.re b.re && intEq a.im b.im

instance : Add GaussInt := ⟨add⟩
instance : Sub GaussInt := ⟨sub⟩
instance : Neg GaussInt := ⟨neg⟩
instance : Mul GaussInt := ⟨mul⟩
instance : OfNat GaussInt 0 := ⟨zero⟩
instance : OfNat GaussInt 1 := ⟨one⟩
instance : BEq GaussInt := ⟨beqG⟩

@[simp] theorem zero_re : (0 : GaussInt).re = 0 := rfl
@[simp] theorem zero_im : (0 : GaussInt).im = 0 := rfl
@[simp] theorem one_re : (1 : GaussInt).re = 1 := rfl
@[simp] theorem one_im : (1 : GaussInt).im = 0 := rfl
@[simp] theorem add_re (a b : GaussInt) : (a + b).re = a.re + b.re := rfl
@[simp] theorem add_im (a b : GaussInt) : (a + b).im = a.im + b.im := rfl
@[simp] theorem sub_re (a b : GaussInt) : (a - b).re = a.re - b.re := rfl
@[simp] theorem sub_im (a b : GaussInt) : (a - b).im = a.im - b.im := rfl
@[simp] theorem neg_re (a : GaussInt) : (-a).re = -a.re := rfl
@[simp] theorem neg_im (a : GaussInt) : (-a).im = -a.im := rfl
@[simp] theorem mul_re (a b : GaussInt) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] theorem mul_im (a b : GaussInt) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] theorem scaleInt_re (k : Int) (a : GaussInt) : (scaleInt k a).re = k * a.re := rfl
@[simp] theorem scaleInt_im (k : Int) (a : GaussInt) : (scaleInt k a).im = k * a.im := rfl

theorem ext {a b : GaussInt} (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a; cases b; cases hre; cases him; rfl

theorem beqG_true_iff (a b : GaussInt) : beqG a b = true ↔ a = b := by
  cases a with | mk r1 i1 => cases b with | mk r2 i2 =>
  simp only [beqG, Bool.and_eq_true, intEq_true_iff]
  exact ⟨fun ⟨h1, h2⟩ => ext h1 h2, fun h => by cases h; exact ⟨rfl, rfl⟩⟩

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := by
      simp [Int.negSucc_mul_negSucc]
    rw [h]
    exact Int.natCast_nonneg _

theorem norm2_nonneg (a : GaussInt) : 0 ≤ a.norm2 := by
  unfold norm2
  have h1 : 0 ≤ a.re * a.re := int_sq_nonneg a.re
  have h2 : 0 ≤ a.im * a.im := int_sq_nonneg a.im
  omega

theorem norm2_eq_zero_iff (a : GaussInt) : a.norm2 = 0 ↔ a = zero := by
  constructor
  · intro h
    unfold norm2 at h
    have h1 : 0 ≤ a.re * a.re := int_sq_nonneg a.re
    have h2 : 0 ≤ a.im * a.im := int_sq_nonneg a.im
    have hr : a.re * a.re = 0 := by omega
    have hi : a.im * a.im = 0 := by omega
    have hr0 : a.re = 0 := by
      cases Int.mul_eq_zero.mp hr with | inl h0 => exact h0 | inr h0 => exact h0
    have hi0 : a.im = 0 := by
      cases Int.mul_eq_zero.mp hi with | inl h0 => exact h0 | inr h0 => exact h0
    exact ext hr0 hi0
  · intro h; subst h; rfl

theorem norm2_mul (a b : GaussInt) : (a * b).norm2 = a.norm2 * b.norm2 := by
  unfold norm2
  simp only [mul_re, mul_im, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
  have h1 : a.re * b.re * (a.re * b.re) = a.re * a.re * (b.re * b.re) := by
    rw [Int.mul_assoc, ← Int.mul_assoc b.re a.re, Int.mul_comm b.re a.re, Int.mul_assoc, Int.mul_assoc]
  have h2 : a.im * b.im * (a.im * b.im) = a.im * a.im * (b.im * b.im) := by
    rw [Int.mul_assoc, ← Int.mul_assoc b.im a.im, Int.mul_comm b.im a.im, Int.mul_assoc, Int.mul_assoc]
  have h3 : a.re * b.im * (a.re * b.im) = a.re * a.re * (b.im * b.im) := by
    rw [Int.mul_assoc, ← Int.mul_assoc b.im a.re, Int.mul_comm b.im a.re, Int.mul_assoc, Int.mul_assoc]
  have h4 : a.im * b.re * (a.im * b.re) = a.im * a.im * (b.re * b.re) := by
    rw [Int.mul_assoc, ← Int.mul_assoc b.re a.im, Int.mul_comm b.re a.im, Int.mul_assoc, Int.mul_assoc]
  have hc1 : a.re * b.re * (a.im * b.im) = a.re * b.im * (a.im * b.re) := by
    rw [Int.mul_assoc, ← Int.mul_assoc b.re a.im, Int.mul_comm b.re a.im, Int.mul_assoc a.im b.re,
        Int.mul_comm b.re b.im, ← Int.mul_assoc a.im b.im, Int.mul_comm a.im b.im, Int.mul_assoc, Int.mul_assoc]
  have hc2 : a.im * b.im * (a.re * b.re) = a.re * b.im * (a.im * b.re) := by
    rw [Int.mul_comm (a.im * b.im), hc1]
  have hc3 : a.im * b.re * (a.re * b.im) = a.re * b.im * (a.im * b.re) := Int.mul_comm _ _
  rw [h1, h2, h3, h4, hc1, hc2, hc3]
  omega

theorem norm2_conj (a : GaussInt) : a.conj.norm2 = a.norm2 := by
  unfold norm2 conj; simp [Int.neg_mul, Int.mul_neg]

theorem norm2_scaleInt (k : Int) (a : GaussInt) : (scaleInt k a).norm2 = k * k * a.norm2 := by
  unfold norm2 scaleInt
  simp only [Int.mul_add]
  have h1 : k * a.re * (k * a.re) = k * k * (a.re * a.re) := by
    rw [Int.mul_assoc, ← Int.mul_assoc a.re k, Int.mul_comm a.re k, Int.mul_assoc, Int.mul_assoc]
  have h2 : k * a.im * (k * a.im) = k * k * (a.im * a.im) := by
    rw [Int.mul_assoc, ← Int.mul_assoc a.im k, Int.mul_comm a.im k, Int.mul_assoc, Int.mul_assoc]
  rw [h1, h2]

theorem mul_comm (a b : GaussInt) : a * b = b * a := by
  apply ext <;> simp only [mul_re, mul_im]
  · rw [Int.mul_comm a.re b.re, Int.mul_comm a.im b.im]
  · rw [Int.mul_comm a.re b.im, Int.mul_comm a.im b.re, Int.add_comm]

theorem mul_assoc (a b c : GaussInt) : (a * b) * c = a * (b * c) := by
  apply ext <;> simp only [mul_re, mul_im, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_assoc] <;> omega

theorem add_comm (a b : GaussInt) : a + b = b + a := by
  apply ext <;> simp only [add_re, add_im] <;> omega

theorem add_assoc (a b c : GaussInt) : (a + b) + c = a + (b + c) := by
  apply ext <;> simp only [add_re, add_im] <;> omega

theorem mul_add (a b c : GaussInt) : a * (b + c) = a * b + a * c := by
  apply ext <;> simp only [mul_re, mul_im, add_re, add_im, Int.mul_add] <;> omega

theorem add_mul (a b c : GaussInt) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem mul_sub (a b c : GaussInt) : a * (b - c) = a * b - a * c := by
  apply ext <;> simp only [mul_re, mul_im, sub_re, sub_im, Int.mul_sub] <;> omega

theorem sub_mul (a b c : GaussInt) : (a - b) * c = a * c - b * c := by
  rw [mul_comm, mul_sub, mul_comm c a, mul_comm c b]

theorem mulI_mulI (a : GaussInt) : mulI (mulI a) = -a := by
  apply ext <;> simp [mulI]

theorem mulNegI_mulI (a : GaussInt) : mulNegI (mulI a) = a := by
  apply ext <;> simp [mulI, mulNegI]

def pow (a : GaussInt) : Nat → GaussInt
  | 0     => one
  | n + 1 => a * pow a n

theorem norm2_pow (a : GaussInt) (n : Nat) : (pow a n).norm2 = a.norm2 ^ n := by
  induction n with
  | zero => simp [pow, one, norm2]
  | succ k ih =>
    simp only [pow, norm2_mul, ih]
    rw [Int.pow_succ, Int.mul_comm]

end GaussInt

end CCZConc
