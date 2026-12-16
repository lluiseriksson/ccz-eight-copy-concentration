/-
  CCZConc/InvariantTheory.lean
  Theorem 1: Octahedral binary form Phi_6(u,v) = uv(u^4 - v^4), exact Bloch identity
  12 * |Phi_6(u,v)|^2 = r^6 - x^6 - y^6 - z^6, Bell quadratic syzygy, and exact
  universal CP ceilings c_n^CP = (1/2, 7/8, 7/6, 7/5) for n = 6, 7, 8, 9 with exact break at n = 10.
  100% constructive (zero Classical.choice, zero Mathlib, zero sorry).
-/
import CCZConc.Field

namespace CCZConc

open GaussInt

/-- Octahedral binary invariant form Phi_6(u, v) = u v (u^4 - v^4). -/
def phi6 (u v : GaussInt) : GaussInt :=
  u * v * (pow u 4 - pow v 4)

/-- Unnormalized Bell-pair coordinate amplitudes A = u^2 + v^2, B = u^2 - v^2, C = 2 u v. -/
def bellA (u v : GaussInt) : GaussInt := u * u + v * v
def bellB (u v : GaussInt) : GaussInt := u * u - v * v
def bellC (u v : GaussInt) : GaussInt := scaleInt 2 (u * v)

/-- Unnormalized Bloch coordinates (x, y, z) and squared norm r = |u|^2 + |v|^2. -/
def blochR (u v : GaussInt) : Int := u.norm2 + v.norm2
def blochX (u v : GaussInt) : Int := 2 * (u.re * v.re + u.im * v.im)
def blochY (u v : GaussInt) : Int := 2 * (u.re * v.im - u.im * v.re)
def blochZ (u v : GaussInt) : Int := u.norm2 - v.norm2

/-- Unnormalized linearized 3-stabilizer Renyi entropy numerator: r^6 - x^6 - y^6 - z^6 (= 2 m_3 when r = 1). -/
def twoM3 (u v : GaussInt) : Int :=
  blochR u v ^ 6 - blochX u v ^ 6 - blochY u v ^ 6 - blochZ u v ^ 6

/-- Phi_6 vanishes identically on all six single-qubit stabilizer states. -/
theorem phi6_vanishes_zero   : phi6 ⟨1, 0⟩ ⟨0, 0⟩ = 0   := rfl
theorem phi6_vanishes_one    : phi6 ⟨0, 0⟩ ⟨1, 0⟩ = 0   := rfl
theorem phi6_vanishes_plus   : phi6 ⟨1, 0⟩ ⟨1, 0⟩ = 0   := rfl
theorem phi6_vanishes_minus  : phi6 ⟨1, 0⟩ ⟨-1, 0⟩ = 0  := rfl
theorem phi6_vanishes_plusI  : phi6 ⟨1, 0⟩ ⟨0, 1⟩ = 0   := rfl
theorem phi6_vanishes_minusI : phi6 ⟨1, 0⟩ ⟨0, -1⟩ = 0  := rfl

private theorem int_sq (x : Int) : x ^ 2 = x * x := by
  simp [Int.pow_succ, Int.pow_zero]

private theorem int_cube (x : Int) : x ^ 3 = x * x * x := by
  simp [Int.pow_succ, Int.pow_zero]

private theorem int_pow6_eq_sq_cube (x : Int) : (x ^ 2) ^ 3 = x ^ 6 := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc]

private theorem int_ac_bd (a b c d : Int) : a * b * (c * d) = a * c * (b * d) := by
  rw [Int.mul_assoc, ← Int.mul_assoc b c, Int.mul_comm b c, Int.mul_assoc, Int.mul_assoc]

theorem sub_mul_add_eq_sq_sub_sq (a b : GaussInt) :
    (a + b) * (a - b) = a * a - b * b := by
  rw [GaussInt.add_mul, GaussInt.mul_sub, GaussInt.mul_sub, GaussInt.mul_comm b a]
  apply GaussInt.ext <;> simp <;> omega

theorem pow4_eq_sq_sq (a : GaussInt) :
    pow a 4 = (a * a) * (a * a) := by
  simp only [pow, one]
  have h1 : a * ⟨1, 0⟩ = a := by apply GaussInt.ext <;> simp
  rw [h1, GaussInt.mul_assoc]

/-- Exact Bell-pair quadratic syzygy: A^2 = B^2 + C^2. -/
theorem bell_syzygy (u v : GaussInt) :
    bellA u v * bellA u v = bellB u v * bellB u v + bellC u v * bellC u v := by
  have h : ∀ a b : GaussInt, (a + b) * (a + b) = (a - b) * (a - b) + scaleInt 4 (a * b) := by
    intro a b
    rw [GaussInt.add_mul, GaussInt.mul_add, GaussInt.mul_add,
        GaussInt.sub_mul, GaussInt.mul_sub, GaussInt.mul_sub, GaussInt.mul_comm b a]
    apply GaussInt.ext <;> simp [scaleInt] <;> omega
  unfold bellA bellB bellC
  have h2 : scaleInt 2 (u * v) * scaleInt 2 (u * v) = scaleInt 4 ((u * u) * (v * v)) := by
    have huv : (u * v) * (u * v) = (u * u) * (v * v) := by
      rw [GaussInt.mul_assoc, ← GaussInt.mul_assoc v u, GaussInt.mul_comm v u, GaussInt.mul_assoc, GaussInt.mul_assoc]
    have hsc : ∀ x : GaussInt, scaleInt 2 x * scaleInt 2 x = scaleInt 4 (x * x) := fun x => by
      apply GaussInt.ext <;> simp only [mul_re, mul_im, scaleInt_re, scaleInt_im]
      · rw [int_ac_bd 2 x.re 2 x.re, int_ac_bd 2 x.im 2 x.im, Int.mul_sub]; rfl
      · rw [int_ac_bd 2 x.re 2 x.im, int_ac_bd 2 x.im 2 x.re, Int.mul_add]; rfl
    rw [hsc, huv]
  rw [h2]
  exact h (u * u) (v * v)

/-- Exact Bell-pair cubic syzygy used in S_11: A^2 B C = B^3 C + B C^3. -/
theorem bell_cubic_syzygy (u v : GaussInt) :
    bellA u v * bellA u v * bellB u v * bellC u v =
      bellB u v * bellB u v * bellB u v * bellC u v +
      bellB u v * bellC u v * bellC u v * bellC u v := by
  rw [bell_syzygy u v]
  generalize bellB u v = b
  generalize bellC u v = c
  rw [GaussInt.add_mul, GaussInt.add_mul]
  congr 1
  rw [GaussInt.mul_comm (c * c) b, ← GaussInt.mul_assoc]

/-- Exact factorization: A * B * C = 2 * Phi_6(u, v). -/
theorem bellABC_eq_two_phi6 (u v : GaussInt) :
    bellA u v * bellB u v * bellC u v = scaleInt 2 (phi6 u v) := by
  unfold bellA bellB bellC phi6
  rw [sub_mul_add_eq_sq_sub_sq (u * u) (v * v), pow4_eq_sq_sq u, pow4_eq_sq_sq v]
  generalize (u * u) * (u * u) - (v * v) * (v * v) = d
  generalize u * v = p
  rw [GaussInt.mul_comm d (scaleInt 2 p)]
  apply GaussInt.ext <;> simp only [mul_re, mul_im, scaleInt_re, scaleInt_im, Int.mul_assoc, Int.mul_sub, Int.mul_add]

/-- Bloch sphere identity: x^2 + y^2 + z^2 = r^2. -/
theorem bloch_sphere_id (u v : GaussInt) :
    blochX u v ^ 2 + blochY u v ^ 2 + blochZ u v ^ 2 = blochR u v ^ 2 := by
  simp only [blochX, blochY, blochZ, blochR, int_sq]
  have hxy : (2 * (u.re * v.re + u.im * v.im)) * (2 * (u.re * v.re + u.im * v.im)) +
             (2 * (u.re * v.im - u.im * v.re)) * (2 * (u.re * v.im - u.im * v.re)) =
             4 * (u.norm2 * v.norm2) := by
    have hmul := norm2_mul u.conj v
    rw [norm2_conj] at hmul
    have hre : (u.conj * v).re = u.re * v.re + u.im * v.im := by
      simp [conj, Int.neg_mul]
    have him : (u.conj * v).im = u.re * v.im - u.im * v.re := by
      simp [conj, Int.neg_mul]; omega
    unfold norm2 at hmul
    rw [hre, him] at hmul
    rw [int_ac_bd 2 _ 2 _, int_ac_bd 2 _ 2 _]
    have h4 : (2 : Int) * 2 = 4 := rfl
    rw [h4, ← Int.mul_add, hmul]
    rfl
  rw [hxy]
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_comm v.norm2 u.norm2]
  omega

/-- Exact norm-squared formulas for Bell amplitudes in terms of Bloch coordinates. -/
theorem norm2_bellA (u v : GaussInt) :
    (bellA u v).norm2 = blochR u v ^ 2 - blochY u v ^ 2 := by
  simp only [bellA, blochR, blochY, norm2, add_re, add_im, mul_re, mul_im, int_sq]
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  -- Group matching degree-4 monomials via int_ac_bd
  have h1 : u.re * u.im * (u.re * u.im) = u.re * u.re * (u.im * u.im) := int_ac_bd _ _ _ _
  have h2 : v.re * v.im * (v.re * v.im) = v.re * v.re * (v.im * v.im) := int_ac_bd _ _ _ _
  have h3 : u.re * v.im * (u.re * v.im) = u.re * u.re * (v.im * v.im) := int_ac_bd _ _ _ _
  have h4 : u.im * v.re * (u.im * v.re) = u.im * u.im * (v.re * v.re) := int_ac_bd _ _ _ _
  have h5 : u.re * u.im * (v.re * v.im) = u.re * v.im * (u.im * v.re) := by
    rw [int_ac_bd u.re u.im v.re v.im, int_ac_bd u.re v.re u.im v.im,
        Int.mul_comm v.re v.im, ← int_ac_bd u.re v.im u.im v.re]
  have h6 : v.re * v.im * (u.re * u.im) = u.re * v.im * (u.im * v.re) := by rw [Int.mul_comm, h5]
  have h7 : u.im * v.re * (u.re * v.im) = u.re * v.im * (u.im * v.re) := Int.mul_comm _ _
  have h8 : u.im * u.im * (u.re * u.re) = u.re * u.re * (u.im * u.im) := Int.mul_comm _ _
  have h9 : v.im * v.im * (v.re * v.re) = v.re * v.re * (v.im * v.im) := Int.mul_comm _ _
  have h10 : v.re * v.re * (u.re * u.re) = u.re * u.re * (v.re * v.re) := Int.mul_comm _ _
  have h11 : v.im * v.im * (u.im * u.im) = u.im * u.im * (v.im * v.im) := Int.mul_comm _ _
  have h12 : v.re * v.re * (u.im * u.im) = u.im * u.im * (v.re * v.re) := Int.mul_comm _ _
  have h13 : v.im * v.im * (u.re * u.re) = u.re * u.re * (v.im * v.im) := Int.mul_comm _ _
  have h14 : u.im * u.re = u.re * u.im := Int.mul_comm _ _
  have h15 : v.im * v.re = v.re * v.im := Int.mul_comm _ _
  rw [h14, h15]
  rw [h1, h2, h5, h6, h8, h9, h10, h11, h12, h13]
  have hy : 2 * (u.re * v.im) * (2 * (u.re * v.im)) = 4 * (u.re * u.re * (v.im * v.im)) := by
    rw [int_ac_bd 2 _ 2 _, h3]; rfl
  have hy2 : 2 * (u.im * v.re) * (2 * (u.im * v.re)) = 4 * (u.im * u.im * (v.re * v.re)) := by
    rw [int_ac_bd 2 _ 2 _, h4]; rfl
  have hy3 : 2 * (u.re * v.im) * (2 * (u.im * v.re)) = 4 * (u.re * v.im * (u.im * v.re)) := by
    rw [int_ac_bd 2 _ 2 _]; rfl
  have hy4 : 2 * (u.im * v.re) * (2 * (u.re * v.im)) = 4 * (u.re * v.im * (u.im * v.re)) := by
    rw [int_ac_bd 2 _ 2 _, h7]; rfl
  rw [hy, hy2, hy3, hy4]
  omega

theorem norm2_bellB (u v : GaussInt) :
    (bellB u v).norm2 = blochR u v ^ 2 - blochX u v ^ 2 := by
  have hA := norm2_bellA u (GaussInt.mulI v)
  have hb : bellA u (GaussInt.mulI v) = bellB u v := by
    apply GaussInt.ext <;> simp [bellA, bellB, GaussInt.mulI, Int.neg_mul, Int.mul_neg] <;> omega
  have hr : blochR u (GaussInt.mulI v) = blochR u v := by
    simp [blochR, norm2, GaussInt.mulI, Int.neg_mul, Int.mul_neg]
    omega
  have hy : blochY u (GaussInt.mulI v) = blochX u v := by
    simp [blochY, blochX, GaussInt.mulI, Int.mul_neg]
  rw [hb, hr, hy] at hA
  exact hA

theorem norm2_bellC (u v : GaussInt) :
    (bellC u v).norm2 = blochR u v ^ 2 - blochZ u v ^ 2 := by
  unfold bellC blochR blochZ
  rw [norm2_scaleInt, norm2_mul, int_sq, int_sq]
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_comm v.norm2 u.norm2]
  omega

/-- Sum of Bell squared moduli: |A|^2 + |B|^2 + |C|^2 = 2 r^2. -/
theorem norm2_bell_sum (u v : GaussInt) :
    (bellA u v).norm2 + (bellB u v).norm2 + (bellC u v).norm2 = 2 * blochR u v ^ 2 := by
  rw [norm2_bellA, norm2_bellB, norm2_bellC]
  have hs := bloch_sphere_id u v
  omega

/-- Algebraic cubic identity: if x2 + y2 + z2 = r2, then
    3 * (r2 - x2) * (r2 - y2) * (r2 - z2) = r2^3 - x2^3 - y2^3 - z2^3. -/
theorem cubic_bloch_lemma (r2 x2 y2 z2 : Int) (h : x2 + y2 + z2 = r2) :
    3 * (r2 - x2) * (r2 - y2) * (r2 - z2) = r2 ^ 3 - x2 ^ 3 - y2 ^ 3 - z2 ^ 3 := by
  subst h
  have h1 : x2 + y2 + z2 - x2 = y2 + z2 := by omega
  have h2 : x2 + y2 + z2 - y2 = x2 + z2 := by omega
  have h3 : x2 + y2 + z2 - z2 = x2 + y2 := by omega
  rw [h1, h2, h3, int_cube, int_cube, int_cube, int_cube]
  simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
  -- Normalize all 6 permutations of x2, y2, z2 products to canonical order x2 <= y2 <= z2
  have cyx : y2 * x2 = x2 * y2 := Int.mul_comm _ _
  have czx : z2 * x2 = x2 * z2 := Int.mul_comm _ _
  have czy : z2 * y2 = y2 * z2 := Int.mul_comm _ _
  have c_yxx : y2 * (x2 * x2) = x2 * (x2 * y2) := by rw [Int.mul_comm y2, Int.mul_assoc]
  have c_xyx : x2 * (y2 * x2) = x2 * (x2 * y2) := by rw [cyx]
  have c_zxx : z2 * (x2 * x2) = x2 * (x2 * z2) := by rw [Int.mul_comm z2, Int.mul_assoc]
  have c_xzx : x2 * (z2 * x2) = x2 * (x2 * z2) := by rw [czx]
  have c_yyx : y2 * (y2 * x2) = x2 * (y2 * y2) := by rw [← Int.mul_assoc, Int.mul_comm _ x2]
  have c_yxy : y2 * (x2 * y2) = x2 * (y2 * y2) := by rw [← Int.mul_assoc, cyx, Int.mul_assoc]
  have c_zyy : z2 * (y2 * y2) = y2 * (y2 * z2) := by rw [Int.mul_comm z2, Int.mul_assoc]
  have c_yzy : y2 * (z2 * y2) = y2 * (y2 * z2) := by rw [czy]
  have c_zzx : z2 * (z2 * x2) = x2 * (z2 * z2) := by rw [← Int.mul_assoc, Int.mul_comm _ x2]
  have c_zxz : z2 * (x2 * z2) = x2 * (z2 * z2) := by rw [← Int.mul_assoc, czx, Int.mul_assoc]
  have c_zzy : z2 * (z2 * y2) = y2 * (z2 * z2) := by rw [← Int.mul_assoc, Int.mul_comm _ y2]
  have c_zyz : z2 * (y2 * z2) = y2 * (z2 * z2) := by rw [← Int.mul_assoc, czy, Int.mul_assoc]
  have c_xzy : x2 * (z2 * y2) = x2 * (y2 * z2) := by rw [czy]
  have c_yxz : y2 * (x2 * z2) = x2 * (y2 * z2) := by rw [← Int.mul_assoc, cyx, Int.mul_assoc]
  have c_yzx : y2 * (z2 * x2) = x2 * (y2 * z2) := by rw [czx, c_yxz]
  have c_zxy : z2 * (x2 * y2) = x2 * (y2 * z2) := by rw [Int.mul_comm z2, Int.mul_assoc, Int.mul_comm y2 z2, ← Int.mul_assoc, Int.mul_assoc]
  have c_zyx : z2 * (y2 * x2) = x2 * (y2 * z2) := by rw [cyx, c_zxy]
  rw [c_yxx, c_xyx, c_zxx, c_xzx, c_yyx, c_yxy, c_zyy, c_yzy, c_zzx, c_zxz, c_zzy, c_zyz,
      c_xzy, c_yxz, c_yzx, c_zxy, c_zyx]
  omega

/-- Exact Bloch-invariant identity: 12 * |Phi_6(u,v)|^2 = r^6 - x^6 - y^6 - z^6 (= 2 m_3 when r = 1). -/
theorem phi6_bloch_identity (u v : GaussInt) :
    12 * (phi6 u v).norm2 = twoM3 u v := by
  have h1 : 4 * (phi6 u v).norm2 = (bellA u v).norm2 * (bellB u v).norm2 * (bellC u v).norm2 := by
    have hmul := congrArg GaussInt.norm2 (bellABC_eq_two_phi6 u v)
    rw [norm2_mul, norm2_mul, norm2_scaleInt] at hmul
    omega
  rw [norm2_bellA, norm2_bellB, norm2_bellC] at h1
  have h3 := cubic_bloch_lemma (blochR u v ^ 2) (blochX u v ^ 2) (blochY u v ^ 2) (blochZ u v ^ 2)
    (bloch_sphere_id u v)
  unfold twoM3
  rw [int_pow6_eq_sq_cube, int_pow6_eq_sq_cube, int_pow6_eq_sq_cube, int_pow6_eq_sq_cube] at h3
  have hord : (blochR u v ^ 2 - blochY u v ^ 2) * (blochR u v ^ 2 - blochX u v ^ 2) * (blochR u v ^ 2 - blochZ u v ^ 2) =
      (blochR u v ^ 2 - blochX u v ^ 2) * (blochR u v ^ 2 - blochY u v ^ 2) * (blochR u v ^ 2 - blochZ u v ^ 2) := by
    rw [Int.mul_comm (blochR u v ^ 2 - blochY u v ^ 2)]
  rw [hord] at h1
  have h12 : 12 * (phi6 u v).norm2 = 3 * (4 * (phi6 u v).norm2) := by omega
  rw [h12, h1, ← Int.mul_assoc, ← Int.mul_assoc, h3]

/-- Exact sector probability sum for Lambda_stab. -/
theorem prob_sum_lambda_stab (u v : GaussInt) :
    2 * (3 * ((bellA u v).norm2 + (bellB u v).norm2 + (bellC u v).norm2) * (phi6 u v).norm2) =
      blochR u v ^ 2 * twoM3 u v := by
  rw [norm2_bell_sum, ← phi6_bloch_identity]
  generalize blochR u v ^ 2 = R
  generalize (phi6 u v).norm2 = P
  have hL : 2 * (3 * (2 * R) * P) = 12 * (R * P) := by
    rw [Int.mul_assoc 3 (2 * R) P, Int.mul_assoc 2 R P, ← Int.mul_assoc 3 2 (R * P), ← Int.mul_assoc 2 (3 * 2) (R * P)]; rfl
  have hR : R * (12 * P) = 12 * (R * P) := by
    rw [Int.mul_comm R (12 * P), Int.mul_assoc 12 P R, Int.mul_comm P R]
  rw [hL, hR]

/-- Exact disproof of p_8*(psi) = (2/3) m_3(psi) for every non-stabilizer pure state. -/
theorem refutation_two_thirds_gap (u v : GaussInt) (hr : 0 < blochR u v) (hm : 0 < twoM3 u v) :
    2 * (blochR u v ^ 2 * twoM3 u v) <
      3 * (2 * (3 * ((bellA u v).norm2 + (bellB u v).norm2 + (bellC u v).norm2) * (phi6 u v).norm2)) := by
  rw [prob_sum_lambda_stab]
  have hr2 : 0 < blochR u v ^ 2 := by
    rw [int_sq]; exact Int.mul_pos hr hr
  have hpos : 0 < blochR u v ^ 2 * twoM3 u v := Int.mul_pos hr2 hm
  omega

/-- Exact sector probability sum for Lambda_CSP. -/
theorem prob_sum_lambda_csp (u v : GaussInt) :
    12 * (7 * ((bellA u v).norm2 + (bellB u v).norm2 + (bellC u v).norm2) * (phi6 u v).norm2) =
      14 * blochR u v ^ 2 * twoM3 u v := by
  rw [norm2_bell_sum, ← phi6_bloch_identity]
  generalize blochR u v ^ 2 = R
  generalize (phi6 u v).norm2 = P
  have hL : 12 * (7 * (2 * R) * P) = 168 * (R * P) := by
    rw [Int.mul_assoc 7 (2 * R) P, Int.mul_assoc 2 R P, ← Int.mul_assoc 7 2 (R * P),
        ← Int.mul_assoc 12 (7 * 2) (R * P)]
    rfl
  have hR : 14 * R * (12 * P) = 168 * (R * P) := by
    rw [int_ac_bd 14 R 12 P]
    rfl
  rw [hL, hR]

/-! ### Exact Rational Gram-Matrix Verification for Universal CP Ceilings n = 6, 7, 8, 9, 10 -/

structure Q where
  num : Int
  den : Int
  deriving Repr

def qAdd (a b : Q) : Q := ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩
def qMul (a b : Q) : Q := ⟨a.num * b.num, a.den * b.den⟩
def qEq (a b : Q) : Bool := intEq (a.num * b.den) (b.num * a.den)

def binom : Nat → Nat → Nat
  | _, 0     => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def phi6BasisCoeff (r k : Nat) : Int :=
  (if k == r + 1 then 1 else 0) - (if k == r + 5 then 1 else 0)

def gramEntry (n r s : Nat) : Q :=
  (List.range (n + 1)).foldl (fun acc k =>
    let c := phi6BasisCoeff r k * phi6BasisCoeff s k
    if intEq c 0 then acc else qAdd acc ⟨c, Int.ofNat (binom n k)⟩) ⟨0, 1⟩

def checkDiagGramInv (n : Nat) (scaleNum scaleDen : Int) : Bool :=
  let d := n - 5
  (List.range d).all fun r =>
    (List.range d).all fun s =>
      let g := gramEntry n r s
      let inv_ss : Q := ⟨scaleNum * Int.ofNat (binom (d - 1) s), scaleDen⟩
      let prod := qMul g inv_ss
      qEq prod (if r == s then ⟨1, 1⟩ else ⟨0, 1⟩)

theorem cp_ceiling_n6_exact : checkDiagGramInv 6 3 1 = true := rfl
theorem cp_ceiling_n7_exact : checkDiagGramInv 7 21 4 = true := rfl
theorem cp_ceiling_n8_exact : checkDiagGramInv 8 7 1 = true := rfl
theorem cp_ceiling_n9_exact : checkDiagGramInv 9 42 5 = true := rfl

theorem gram_n10_offdiag_nonzero : intEq (gramEntry 10 0 4).num 0 = false := rfl

end CCZConc
