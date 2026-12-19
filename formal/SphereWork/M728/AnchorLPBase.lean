import SphereWork.M728.MomentBounds
import SphereWork.M728.HighBridge
import SphereWork.M728.LowTargets
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Unconditional 5-anchor LP certificates for all 15 missing exponents
`n ∈ {6,7,9,10,11,13,14,15,16,18,19,20,21,22,23}` on `[-1, 121/200]`.
Every certificate enforces `c1 = 0, c2 ≥ 0, c3 ≥ 0, w_i ≥ 0`, so only
`moment2_lower` (`≥ 20/3`) and `moment3_lower` (`≥ -4`) are required,
with zero case splits on the 2-design moments. -/
namespace Sphere.Proofs.M728Work.AnchorLP

open Sphere Sphere.Tasks Sphere.Work.M728
open scoped BigOperators RealInnerProductSpace

def S48 : Nat := 281474976710656
lemma S48_eq_pow : S48 = 2 ^ 48 := by norm_num [S48]
lemma S48_pos_nat : 0 < S48 := by norm_num [S48]
lemma S48_pos_real : (0 : ℝ) < (S48 : ℝ) := by norm_num [S48]

structure Q48 where
  lo : Int
  hi : Int

structure NN48 where
  lo : Nat
  hi : Nat

def Q48.encl (a : Q48) (x : ℝ) : Prop :=
  (a.lo : ℝ) ≤ (S48 : ℝ) * x ∧ (S48 : ℝ) * x ≤ (a.hi : ℝ)

def NN48.encl (a : NN48) (x : ℝ) : Prop :=
  (a.lo : ℝ) ≤ (S48 : ℝ) * x ∧ (S48 : ℝ) * x ≤ (a.hi : ℝ)

def imin (a b : Int) : Int :=
  match a, b with
  | .ofNat m, .ofNat n => if Nat.ble m n then a else b
  | .negSucc _, .ofNat _ => a
  | .ofNat _, .negSucc _ => b
  | .negSucc m, .negSucc n => if Nat.ble m n then b else a

def imax (a b : Int) : Int :=
  match a, b with
  | .ofNat m, .ofNat n => if Nat.ble m n then b else a
  | .negSucc _, .ofNat _ => b
  | .ofNat _, .negSucc _ => a
  | .negSucc m, .negSucc n => if Nat.ble m n then a else b

def imul (a b : Int) : Int :=
  match a, b with
  | .ofNat m, .ofNat n => .ofNat (m * n)
  | .ofNat m, .negSucc n => Int.negOfNat (m * (n + 1))
  | .negSucc m, .ofNat n => Int.negOfNat ((m + 1) * n)
  | .negSucc m, .negSucc n => .ofNat ((m + 1) * (n + 1))

def fl48 (x : Int) : Int :=
  match x with
  | .ofNat n => .ofNat (n >>> 48)
  | .negSucc n => .negSucc (n >>> 48)

def cl48 (x : Int) : Int :=
  match x with
  | .ofNat n => .ofNat ((n + 281474976710655) >>> 48)
  | .negSucc n =>
    if Nat.ble n 281474976710654 then .ofNat 0
    else .negSucc ((n - 281474976710655) >>> 48)

def flDivN (a : Int) (d : Nat) : Int :=
  match a with
  | .ofNat n => .ofNat (n / d)
  | .negSucc n => .negSucc (n / d)

def clDivN (a : Int) (d : Nat) : Int :=
  match a with
  | .ofNat n => .ofNat ((n + d - 1) / d)
  | .negSucc n =>
    if Nat.ble (n + 1) (d - 1) then .ofNat 0
    else .negSucc ((n + 1 - d) / d)

def qRat (num : Int) (den : Nat) : Q48 :=
  ⟨flDivN (num * 281474976710656) den, clDivN (num * 281474976710656) den⟩

def nnRat (num den : Nat) : NN48 :=
  ⟨(num * 281474976710656) / den, (num * 281474976710656 + den - 1) / den⟩

def qAdd (a b : Q48) : Q48 := ⟨a.lo + b.lo, a.hi + b.hi⟩
def qSub (a b : Q48) : Q48 := ⟨a.lo - b.hi, a.hi - b.lo⟩
def qOne : Q48 := ⟨281474976710656, 281474976710656⟩

def qMul (a b : Q48) : Q48 :=
  let p0 := imul a.lo b.lo
  let p1 := imul a.lo b.hi
  let p2 := imul a.hi b.lo
  let p3 := imul a.hi b.hi
  ⟨fl48 (imin (imin p0 p1) (imin p2 p3)), cl48 (imax (imax p0 p1) (imax p2 p3))⟩

def qAbs (a : Q48) : Q48 :=
  let p := match a.lo, a.hi with
    | .ofNat l, .ofNat h => (l, h)
    | .negSucc l, .negSucc h => (h + 1, l + 1)
    | .negSucc l, .ofNat h => (0, if Nat.ble (l + 1) h then h else l + 1)
    | .ofNat _, .negSucc _ => (0, 0)
  ⟨.ofNat p.1, .ofNat p.2⟩

def qToNN (a : Q48) : NN48 :=
  ⟨a.lo.toNat, a.hi.toNat⟩

def nnOne : NN48 := ⟨281474976710656, 281474976710656⟩
def nnAdd (a b : NN48) : NN48 := ⟨a.lo + b.lo, a.hi + b.hi⟩
def nnMul (a b : NN48) : NN48 :=
  ⟨(a.lo * b.lo) >>> 48, (a.hi * b.hi + 281474976710655) >>> 48⟩
def nnSubQ (a b : NN48) : Q48 :=
  ⟨Int.ofNat a.lo - Int.ofNat b.hi, Int.ofNat a.hi - Int.ofNat b.lo⟩

def nnPowBin (acc base : NN48) : Nat → Nat → NN48
  | 0, _ => acc
  | _ + 1, 0 => acc
  | fuel + 1, n =>
    nnPowBin (if n % 2 == 1 then nnMul acc base else acc) (nnMul base base) fuel (n >>> 1)

def nnPow (base : NN48) (n : Nat) : NN48 := nnPowBin nnOne base 5 n

lemma imin_eq (a b : Int) : imin a b = min a b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      unfold imin; dsimp only
      cases hc : Nat.ble m n with
      | true =>
        have h : m ≤ n := Nat.ble_eq.mp hc
        simp only [if_true]
        exact (min_eq_left (Int.ofNat_le.mpr h)).symm
      | false =>
        have h : ¬ m ≤ n := fun hle => by have := Nat.ble_eq.mpr hle; rw [hc] at this; exact Bool.noConfusion this
        simp only [Bool.false_eq_true, if_false]
        exact (min_eq_right (Int.ofNat_le.mpr (Nat.le_of_not_le h))).symm
    | negSucc n => exact (min_eq_right (le_trans (Int.negSucc_le_zero n) (Int.natCast_nonneg m))).symm
  | negSucc m =>
    cases b with
    | ofNat n => exact (min_eq_left (le_trans (Int.negSucc_le_zero m) (Int.natCast_nonneg n))).symm
    | negSucc n =>
      unfold imin; dsimp only
      cases hc : Nat.ble m n with
      | true =>
        have h : m ≤ n := Nat.ble_eq.mp hc
        have hle : Int.negSucc n ≤ Int.negSucc m := by rw [Int.negSucc_eq, Int.negSucc_eq]; omega
        simp only [if_true]
        exact (min_eq_right hle).symm
      | false =>
        have h : ¬ m ≤ n := fun hle => by have := Nat.ble_eq.mpr hle; rw [hc] at this; exact Bool.noConfusion this
        have hle : Int.negSucc m ≤ Int.negSucc n := by rw [Int.negSucc_eq, Int.negSucc_eq]; omega
        simp only [Bool.false_eq_true, if_false]
        exact (min_eq_left hle).symm

lemma imax_eq (a b : Int) : imax a b = max a b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      unfold imax; dsimp only
      cases hc : Nat.ble m n with
      | true =>
        have h : m ≤ n := Nat.ble_eq.mp hc
        simp only [if_true]
        exact (max_eq_right (Int.ofNat_le.mpr h)).symm
      | false =>
        have h : ¬ m ≤ n := fun hle => by have := Nat.ble_eq.mpr hle; rw [hc] at this; exact Bool.noConfusion this
        simp only [Bool.false_eq_true, if_false]
        exact (max_eq_left (Int.ofNat_le.mpr (Nat.le_of_not_le h))).symm
    | negSucc n => exact (max_eq_left (le_trans (Int.negSucc_le_zero n) (Int.natCast_nonneg m))).symm
  | negSucc m =>
    cases b with
    | ofNat n => exact (max_eq_right (le_trans (Int.negSucc_le_zero m) (Int.natCast_nonneg n))).symm
    | negSucc n =>
      unfold imax; dsimp only
      cases hc : Nat.ble m n with
      | true =>
        have h : m ≤ n := Nat.ble_eq.mp hc
        have hle : Int.negSucc n ≤ Int.negSucc m := by rw [Int.negSucc_eq, Int.negSucc_eq]; omega
        simp only [if_true]
        exact (max_eq_left hle).symm
      | false =>
        have h : ¬ m ≤ n := fun hle => by have := Nat.ble_eq.mpr hle; rw [hc] at this; exact Bool.noConfusion this
        have hle : Int.negSucc m ≤ Int.negSucc n := by rw [Int.negSucc_eq, Int.negSucc_eq]; omega
        simp only [Bool.false_eq_true, if_false]
        exact (max_eq_right hle).symm

lemma imul_eq (a b : Int) : imul a b = a * b := by cases a <;> cases b <;> rfl

lemma nat_div_ceil_mul {n d : Nat} (hd : 0 < d) : n ≤ ((n + d - 1) / d) * d := by
  have hq := Nat.div_add_mod (n + d - 1) d
  have hr := Nat.mod_lt (n + d - 1) hd
  rw [mul_comm] at hq
  omega

lemma nat_neg_ceil_mul {n d : Nat} (hd : 0 < d) (hge : d ≤ n + 1) :
    ((n + 1 - d) / d + 1) * d ≤ n + 1 := by
  have hq := Nat.div_add_mod (n + 1 - d) d
  rw [mul_comm] at hq
  rw [add_mul, one_mul]
  omega

lemma m48_add (n : Nat) : n + 281474976710655 = n + S48 - 1 := by
  have h : 281474976710655 = S48 - 1 := by norm_num [S48]
  rw [h]; have := S48_pos_nat; omega

lemma m48_ge (n : Nat) (hn : ¬ n ≤ 281474976710654) : S48 ≤ n + 1 := by
  have h : S48 = 281474976710654 + 2 := by norm_num [S48]
  omega

lemma m48_sub (n : Nat) (hn : ¬ n ≤ 281474976710654) : n - 281474976710655 = n + 1 - S48 := by
  have h : S48 = 281474976710655 + 1 := by norm_num [S48]
  omega

lemma fl48_mul_le (x : Int) : fl48 x * (S48 : Int) ≤ x := by
  cases x with
  | ofNat n =>
    unfold fl48; dsimp only
    rw [Nat.shiftRight_eq_div_pow, ← S48_eq_pow]
    exact Int.ofNat_le.mpr (Nat.div_mul_le_self n S48)
  | negSucc n =>
    unfold fl48; dsimp only
    rw [Nat.shiftRight_eq_div_pow, ← S48_eq_pow, Int.negSucc_eq, Int.negSucc_eq]
    have hq := Nat.div_add_mod n S48
    have hr := Nat.mod_lt n S48_pos_nat
    have hN : n + 1 ≤ (n / S48 + 1) * S48 := by
      rw [add_mul, one_mul]; rw [mul_comm] at hq; omega
    have hI : ((n + 1 : Nat) : Int) ≤ (((n / S48 + 1) * S48 : Nat) : Int) := Int.ofNat_le.mpr hN
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one] at hI
    rw [neg_mul]; linarith

lemma cl48_neg_zero {n : Nat} : -(↑n + 1 : Int) ≤ (0 : Int) * (S48 : Int) := by
  rw [zero_mul]; linarith [Int.natCast_nonneg n]

lemma le_cl48_mul (x : Int) : x ≤ cl48 x * (S48 : Int) := by
  cases x with
  | ofNat n =>
    unfold cl48; dsimp only
    rw [Nat.shiftRight_eq_div_pow, ← S48_eq_pow, m48_add n]
    exact Int.ofNat_le.mpr (nat_div_ceil_mul (n := n) S48_pos_nat)
  | negSucc n =>
    unfold cl48; dsimp only
    rw [Nat.shiftRight_eq_div_pow, ← S48_eq_pow]
    cases hb : n.ble 281474976710654 with
    | true =>
      rw [if_pos rfl]
      exact cl48_neg_zero
    | false =>
      rw [if_neg Bool.false_ne_true]
      have hn : ¬ n ≤ 281474976710654 := fun h => by have := Nat.ble_eq.mpr h; rw [hb] at this; exact Bool.noConfusion this
      have hge := m48_ge n hn
      rw [m48_sub n hn]
      have hN := nat_neg_ceil_mul S48_pos_nat hge
      have hI : ((((n + 1 - S48) / S48 + 1) * S48 : Nat) : Int) ≤ ((n + 1 : Nat) : Int) := Int.ofNat_le.mpr hN
      simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one] at hI
      rw [Int.negSucc_eq, Int.negSucc_eq, neg_mul]; linarith

lemma flDivN_mul_le (a : Int) {d : Nat} (hd : 0 < d) : flDivN a d * (d : Int) ≤ a := by
  cases a with
  | ofNat n =>
    unfold flDivN; dsimp only
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
    exact_mod_cast Nat.div_mul_le_self n d
  | negSucc n =>
    unfold flDivN; dsimp only
    rw [Int.negSucc_eq, Int.negSucc_eq]
    have hq := Nat.div_add_mod n d
    have hr := Nat.mod_lt n hd
    have hN : n + 1 ≤ (n / d + 1) * d := by
      rw [add_mul, one_mul]; rw [mul_comm] at hq; omega
    have hI : ((n + 1 : Nat) : Int) ≤ (((n / d + 1) * d : Nat) : Int) := Int.ofNat_le.mpr hN
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one] at hI
    rw [neg_mul]; linarith

lemma le_clDivN_mul (a : Int) {d : Nat} (hd : 0 < d) : a ≤ clDivN a d * (d : Int) := by
  cases a with
  | ofNat n =>
    unfold clDivN; dsimp only
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
    exact_mod_cast nat_div_ceil_mul (n := n) hd
  | negSucc n =>
    unfold clDivN; dsimp only
    cases hb : (n + 1).ble (d - 1) with
    | true =>
      simp only [if_true, Int.negSucc_eq, Int.ofNat_eq_natCast]
      change -(↑n + 1 : Int) ≤ (0 : Int) * (d : Int)
      rw [zero_mul]; linarith [Int.natCast_nonneg n]
    | false =>
      simp only [Bool.false_eq_true, if_false, Int.negSucc_eq]
      have hn : ¬ n + 1 ≤ d - 1 := fun h => by have := Nat.ble_eq.mpr h; rw [hb] at this; exact Bool.noConfusion this
      have hge : d ≤ n + 1 := by omega
      have hN := nat_neg_ceil_mul hd hge
      have hI : ((((n + 1 - d) / d + 1) * d : Nat) : Int) ≤ ((n + 1 : Nat) : Int) := Int.ofNat_le.mpr hN
      simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one] at hI
      rw [neg_mul]; linarith

lemma qOne_sound : qOne.encl 1 := by norm_num [Q48.encl, qOne, S48]
lemma nnOne_sound : nnOne.encl 1 := by norm_num [NN48.encl, nnOne, S48]

lemma qRat_sound (num : Int) {den : Nat} (hd : 0 < den) : (qRat num den).encl ((num : ℝ) / (den : ℝ)) := by
  have hdr : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hd
  have h1 : (flDivN (num * 281474976710656) den : ℝ) * (den : ℝ) ≤ (num : ℝ) * (S48 : ℝ) := by
    have := flDivN_mul_le (num * 281474976710656) hd
    have hR : ((flDivN (num * 281474976710656) den * (den : Int) : Int) : ℝ) ≤ ((num * 281474976710656 : Int) : ℝ) := Int.cast_le.mpr this
    push_cast at hR; unfold S48; push_cast; linarith
  have h2 : (num : ℝ) * (S48 : ℝ) ≤ (clDivN (num * 281474976710656) den : ℝ) * (den : ℝ) := by
    have := le_clDivN_mul (num * 281474976710656) hd
    have hR : ((num * 281474976710656 : Int) : ℝ) ≤ ((clDivN (num * 281474976710656) den * (den : Int) : Int) : ℝ) := Int.cast_le.mpr this
    push_cast at hR; unfold S48; push_cast; linarith
  constructor
  · change (flDivN (num * 281474976710656) den : ℝ) ≤ (S48 : ℝ) * ((num : ℝ) / (den : ℝ))
    rw [mul_div_assoc']; exact (le_div_iff₀ hdr).mpr (by linarith)
  · change (S48 : ℝ) * ((num : ℝ) / (den : ℝ)) ≤ (clDivN (num * 281474976710656) den : ℝ)
    rw [mul_div_assoc']; exact (div_le_iff₀ hdr).mpr (by linarith)

lemma nnRat_sound (num : Nat) {den : Nat} (hd : 0 < den) : (nnRat num den).encl ((num : ℝ) / (den : ℝ)) := by
  have hdr : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hd
  have h1 : (((num * 281474976710656) / den : Nat) : ℝ) * (den : ℝ) ≤ (num : ℝ) * (S48 : ℝ) := by
    have hN := Nat.div_mul_le_self (num * 281474976710656) den
    have hR : ((((num * 281474976710656) / den) * den : Nat) : ℝ) ≤ ((num * 281474976710656 : Nat) : ℝ) := Nat.cast_le.mpr hN
    push_cast at hR; unfold S48; push_cast; linarith
  have h2 : (num : ℝ) * (S48 : ℝ) ≤ (((num * 281474976710656 + den - 1) / den : Nat) : ℝ) * (den : ℝ) := by
    have hN := nat_div_ceil_mul (n := num * 281474976710656) hd
    have hR : ((num * 281474976710656 : Nat) : ℝ) ≤ ((((num * 281474976710656 + den - 1) / den) * den : Nat) : ℝ) := Nat.cast_le.mpr hN
    push_cast at hR; unfold S48; push_cast; linarith
  constructor
  · change (((num * 281474976710656) / den : Nat) : ℝ) ≤ (S48 : ℝ) * ((num : ℝ) / (den : ℝ))
    rw [mul_div_assoc']; exact (le_div_iff₀ hdr).mpr (by linarith)
  · change (S48 : ℝ) * ((num : ℝ) / (den : ℝ)) ≤ (((num * 281474976710656 + den - 1) / den : Nat) : ℝ)
    rw [mul_div_assoc']; exact (div_le_iff₀ hdr).mpr (by linarith)

lemma qAdd_sound {a b : Q48} {x y : ℝ} (ha : a.encl x) (hb : b.encl y) : (qAdd a b).encl (x + y) := by
  unfold Q48.encl qAdd at *; push_cast; rw [mul_add]; exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩

lemma qSub_sound {a b : Q48} {x y : ℝ} (ha : a.encl x) (hb : b.encl y) : (qSub a b).encl (x - y) := by
  unfold Q48.encl qSub at *; push_cast; rw [mul_sub]; exact ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

lemma nnAdd_sound {a b : NN48} {x y : ℝ} (ha : a.encl x) (hb : b.encl y) : (nnAdd a b).encl (x + y) := by
  unfold NN48.encl nnAdd at *
  dsimp only
  rw [Nat.cast_add, Nat.cast_add, mul_add]
  exact ⟨add_le_add ha.1 hb.1, add_le_add ha.2 hb.2⟩

lemma nnSubQ_sound {a b : NN48} {x y : ℝ} (ha : a.encl x) (hb : b.encl y) : (nnSubQ a b).encl (x - y) := by
  unfold Q48.encl nnSubQ NN48.encl at *
  dsimp only
  simp only [Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast, mul_sub]
  exact ⟨sub_le_sub ha.1 hb.2, sub_le_sub ha.2 hb.1⟩

lemma qToNN_sound {a : Q48} {x : ℝ} (ha : a.encl x) (hx : 0 ≤ x) : (qToNN a).encl x := by
  unfold NN48.encl qToNN; unfold Q48.encl at ha
  have hSx : 0 ≤ (S48 : ℝ) * x := mul_nonneg S48_pos_real.le hx
  constructor
  · cases hl : a.lo with
    | ofNat m =>
      rw [hl] at ha; change (m : ℝ) ≤ (S48 : ℝ) * x; simpa using ha.1
    | negSucc m =>
      change ((0 : Nat) : ℝ) ≤ (S48 : ℝ) * x; simpa using hSx
  · cases hh : a.hi with
    | ofNat m =>
      rw [hh] at ha; change (S48 : ℝ) * x ≤ (m : ℝ); simpa using ha.2
    | negSucc m =>
      rw [hh] at ha; simp only [Int.cast_negSucc] at ha
      linarith [hSx, (Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ))]

lemma nnMul_sound {a b : NN48} {x y : ℝ} (ha : a.encl x) (hb : b.encl y) : (nnMul a b).encl (x * y) := by
  have hx0 : 0 ≤ (S48 : ℝ) * x := le_trans (Nat.cast_nonneg _) ha.1
  have hy0 : 0 ≤ (S48 : ℝ) * y := le_trans (Nat.cast_nonneg _) hb.1
  have hloN : ((a.lo * b.lo) >>> 48) * S48 ≤ a.lo * b.lo := by
    rw [Nat.shiftRight_eq_div_pow, ← S48_eq_pow]; exact Nat.div_mul_le_self _ _
  have hhiN : a.hi * b.hi ≤ ((a.hi * b.hi + 281474976710655) >>> 48) * S48 := by
    rw [Nat.shiftRight_eq_div_pow, ← S48_eq_pow]
    have hadd : a.hi * b.hi + 281474976710655 = a.hi * b.hi + S48 - 1 := by unfold S48; omega
    rw [hadd]; exact nat_div_ceil_mul S48_pos_nat
  have hloR : (((a.lo * b.lo) >>> 48 : Nat) : ℝ) * (S48 : ℝ) ≤ (a.lo : ℝ) * (b.lo : ℝ) := by exact_mod_cast hloN
  have hhiR : (a.hi : ℝ) * (b.hi : ℝ) ≤ (((a.hi * b.hi + 281474976710655) >>> 48 : Nat) : ℝ) * (S48 : ℝ) := by exact_mod_cast hhiN
  have h1 : (a.lo : ℝ) * (b.lo : ℝ) ≤ ((S48 : ℝ) * x) * ((S48 : ℝ) * y) :=
    mul_le_mul ha.1 hb.1 (Nat.cast_nonneg _) hx0
  have h2 : ((S48 : ℝ) * x) * ((S48 : ℝ) * y) ≤ (a.hi : ℝ) * (b.hi : ℝ) :=
    mul_le_mul ha.2 hb.2 hy0 (le_trans hx0 ha.2)
  have hXY : ((S48 : ℝ) * x) * ((S48 : ℝ) * y) = ((S48 : ℝ) * (x * y)) * (S48 : ℝ) := by ring
  constructor
  · change (((a.lo * b.lo) >>> 48 : Nat) : ℝ) ≤ (S48 : ℝ) * (x * y)
    nlinarith [S48_pos_real, hloR, h1, hXY]
  · change (S48 : ℝ) * (x * y) ≤ (((a.hi * b.hi + 281474976710655) >>> 48 : Nat) : ℝ)
    nlinarith [S48_pos_real, hhiR, h2, hXY]

lemma nnPowBin_sound (fuel n : Nat) (hn : n < 2 ^ fuel)
    {acc base : NN48} {u v : ℝ} (hu : acc.encl u) (hv : base.encl v) :
    (nnPowBin acc base fuel n).encl (u * v ^ n) := by
  induction fuel generalizing n acc base u v with
  | zero =>
    have h0 : n = 0 := by omega
    subst h0; simpa [nnPowBin] using hu
  | succ f ih =>
    cases n with
    | zero => simpa [nnPowBin] using hu
    | succ k =>
      have hk : (k + 1) >>> 1 < 2 ^ f := by
        rw [Nat.shiftRight_eq_div_pow, pow_one]
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      have hdiv : (k + 1) % 2 + 2 * ((k + 1) >>> 1) = k + 1 := by
        rw [Nat.shiftRight_eq_div_pow, pow_one]; omega
      have hdec : v ^ (k + 1) = v ^ ((k + 1) % 2) * (v * v) ^ ((k + 1) >>> 1) := by
        conv_lhs => rw [← hdiv]
        rw [pow_add, pow_mul, pow_two]
      unfold nnPowBin
      by_cases ho : (k + 1) % 2 == 1
      · simp only [ho, ↓reduceIte]
        rw [hdec, beq_iff_eq.mp ho, pow_one, ← mul_assoc]
        exact ih _ hk (nnMul_sound hu hv) (nnMul_sound hv hv)
      · simp only [ho, Bool.false_eq_true, ↓reduceIte]
        have hm : (k + 1) % 2 = 0 := by
          have : (k + 1) % 2 ≠ 1 := fun h => ho (beq_iff_eq.mpr h)
          omega
        rw [hdec, hm, pow_zero, one_mul]
        exact ih _ hk hu (nnMul_sound hv hv)

lemma nnPow_sound {base : NN48} {v : ℝ} (hv : base.encl v) {n : Nat} (hn : n < 32) :
    (nnPow base n).encl (v ^ n) := by
  simpa [nnPow, one_mul] using nnPowBin_sound 5 n (by simpa using hn) nnOne_sound hv

lemma qMul_sound {a b : Q48} {x y : ℝ} (ha : a.encl x) (hb : b.encl y) : (qMul a b).encl (x * y) := by
  set X := (S48 : ℝ) * x; set Y := (S48 : ℝ) * y
  have hXY : X * Y = ((S48 : ℝ) * (x * y)) * (S48 : ℝ) := by dsimp [X, Y]; ring
  have hloR : (fl48 (min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))) : ℝ) * (S48 : ℝ) ≤
      (min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) : ℝ) := by
    exact_mod_cast fl48_mul_le _
  have hhiR : (max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) : ℝ) ≤
      (cl48 (max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))) : ℝ) * (S48 : ℝ) := by
    exact_mod_cast le_cl48_mul _
  have hcorner :
      (min (min ((a.lo : ℝ) * (b.lo : ℝ)) ((a.lo : ℝ) * (b.hi : ℝ)))
            (min ((a.hi : ℝ) * (b.lo : ℝ)) ((a.hi : ℝ) * (b.hi : ℝ)))) ≤ X * Y ∧
      X * Y ≤ (max (max ((a.lo : ℝ) * (b.lo : ℝ)) ((a.lo : ℝ) * (b.hi : ℝ)))
                   (max ((a.hi : ℝ) * (b.lo : ℝ)) ((a.hi : ℝ) * (b.hi : ℝ)))) := by
    have h1 : (a.lo : ℝ) ≤ X := ha.1; have h2 : X ≤ (a.hi : ℝ) := ha.2
    have h3 : (b.lo : ℝ) ≤ Y := hb.1; have h4 : Y ≤ (b.hi : ℝ) := hb.2
    by_cases hX : 0 ≤ X
    · have hl : X * (b.lo : ℝ) ≤ X * Y := mul_le_mul_of_nonneg_left h3 hX
      have hr : X * Y ≤ X * (b.hi : ℝ) := mul_le_mul_of_nonneg_left h4 hX
      have c1 : min ((a.lo : ℝ) * (b.lo : ℝ)) ((a.hi : ℝ) * (b.lo : ℝ)) ≤ X * (b.lo : ℝ) := by
        by_cases hb0 : 0 ≤ (b.lo : ℝ)
        · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right h1 hb0)
        · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right h2 (le_of_not_ge hb0))
      have c2 : X * (b.hi : ℝ) ≤ max ((a.lo : ℝ) * (b.hi : ℝ)) ((a.hi : ℝ) * (b.hi : ℝ)) := by
        by_cases hb0 : 0 ≤ (b.hi : ℝ)
        · exact (mul_le_mul_of_nonneg_right h2 hb0).trans (le_max_right _ _)
        · exact (mul_le_mul_of_nonpos_right h1 (le_of_not_ge hb0)).trans (le_max_left _ _)
      constructor
      · refine le_trans ?_ (c1.trans hl); apply le_min
        · exact (min_le_left _ _).trans (min_le_left _ _)
        · exact (min_le_right _ _).trans (min_le_left _ _)
      · refine le_trans (hr.trans c2) ?_; apply max_le
        · exact (le_max_right _ _).trans (le_max_left _ _)
        · exact (le_max_right _ _).trans (le_max_right _ _)
    · have hXn : X ≤ 0 := le_of_not_ge hX
      have hl : X * (b.hi : ℝ) ≤ X * Y := mul_le_mul_of_nonpos_left h4 hXn
      have hr : X * Y ≤ X * (b.lo : ℝ) := mul_le_mul_of_nonpos_left h3 hXn
      have c1 : min ((a.lo : ℝ) * (b.hi : ℝ)) ((a.hi : ℝ) * (b.hi : ℝ)) ≤ X * (b.hi : ℝ) := by
        by_cases hb0 : 0 ≤ (b.hi : ℝ)
        · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right h1 hb0)
        · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right h2 (le_of_not_ge hb0))
      have c2 : X * (b.lo : ℝ) ≤ max ((a.lo : ℝ) * (b.lo : ℝ)) ((a.hi : ℝ) * (b.lo : ℝ)) := by
        by_cases hb0 : 0 ≤ (b.lo : ℝ)
        · exact (mul_le_mul_of_nonneg_right h2 hb0).trans (le_max_right _ _)
        · exact (mul_le_mul_of_nonpos_right h1 (le_of_not_ge hb0)).trans (le_max_left _ _)
      constructor
      · refine le_trans ?_ (c1.trans hl); apply le_min
        · exact (min_le_left _ _).trans (min_le_right _ _)
        · exact (min_le_right _ _).trans (min_le_right _ _)
      · refine le_trans (hr.trans c2) ?_; apply max_le
        · exact (le_max_left _ _).trans (le_max_left _ _)
        · exact (le_max_left _ _).trans (le_max_right _ _)
  unfold Q48.encl qMul; simp only [imul_eq, imin_eq, imax_eq]
  have hcast_min : ((min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) : Int) : ℝ) =
      min (min ((a.lo : ℝ) * (b.lo : ℝ)) ((a.lo : ℝ) * (b.hi : ℝ)))
          (min ((a.hi : ℝ) * (b.lo : ℝ)) ((a.hi : ℝ) * (b.hi : ℝ))) := by push_cast; rfl
  have hcast_max : ((max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) : Int) : ℝ) =
      max (max ((a.lo : ℝ) * (b.lo : ℝ)) ((a.lo : ℝ) * (b.hi : ℝ)))
          (max ((a.hi : ℝ) * (b.lo : ℝ)) ((a.hi : ℝ) * (b.hi : ℝ))) := by push_cast; rfl
  constructor
  · nlinarith [S48_pos_real, hloR, hcast_min, hcorner.1, hXY]
  · nlinarith [S48_pos_real, hhiR, hcast_max, hcorner.2, hXY]

lemma qAbs_sound {a : Q48} {x : ℝ} (ha : a.encl x) : (qAbs a).encl |x| := by
  have hab : a.lo ≤ a.hi := by exact_mod_cast (ha.1.trans ha.2)
  have heq : (S48 : ℝ) * |x| = |(S48 : ℝ) * x| := by rw [abs_mul, abs_of_pos S48_pos_real]
  unfold Q48.encl qAbs; rw [heq]
  unfold Q48.encl at ha
  cases hl : a.lo with
  | ofNat l =>
    cases hh : a.hi with
    | ofNat h =>
      rw [hl, hh] at ha; dsimp only; simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at ha ⊢
      rw [abs_of_nonneg ((Nat.cast_nonneg l).trans ha.1)]; exact ha
    | negSucc h => rw [hl, hh] at hab; exact absurd hab (by simp [Int.negSucc_eq]; omega)
  | negSucc l =>
    cases hh : a.hi with
    | negSucc h =>
      rw [hl, hh] at ha; dsimp only; simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_negSucc] at ha ⊢
      rw [abs_of_nonpos (by linarith [ha.2, (Nat.cast_nonneg (h + 1) : (0 : ℝ) ≤ ((h + 1 : Nat) : ℝ))])]
      constructor <;> linarith [ha.1, ha.2]
    | ofNat h =>
      rw [hl, hh] at ha; dsimp only
      have hmx : (if Nat.ble (l + 1) h then h else l + 1) = max (l + 1) h := by
        cases hc : Nat.ble (l + 1) h with
        | true => have hle := Nat.ble_eq.mp hc; simp [max_eq_right hle]
        | false =>
          have hle : ¬ l + 1 ≤ h := fun h1 => by have := Nat.ble_eq.mpr h1; rw [hc] at this; exact Bool.noConfusion this
          simp [max_eq_left (Nat.le_of_not_le hle)]
      rw [hmx]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_negSucc] at ha ⊢
      refine ⟨abs_nonneg _, abs_le.mpr ?_⟩
      have h1 : ((l + 1 : Nat) : ℝ) ≤ ((max (l + 1) h : Nat) : ℝ) := by exact_mod_cast le_max_left (l + 1) h
      have h2 : (h : ℝ) ≤ ((max (l + 1) h : Nat) : ℝ) := by exact_mod_cast le_max_right (l + 1) h
      constructor <;> linarith [ha.1, ha.2]

/-- Second-order Taylor lower bound on `[x0 - h, x0 + h]`. -/
lemma taylor2_nonneg_on_cell {P dP ddP : ℝ → ℝ} {x0 h M2 : ℝ}
    (hh : 0 ≤ h) (hM2 : 0 ≤ M2)
    (hP : ∀ t, HasDerivAt P (dP t) t)
    (hdP : ∀ t, HasDerivAt dP (ddP t) t)
    (hbd : ∀ t ∈ Set.Icc (x0 - h) (x0 + h), |ddP t| ≤ M2)
    (hcert : 0 ≤ P x0 - |dP x0| * h - M2 * h ^ 2 / 2)
    {x : ℝ} (hx : x ∈ Set.Icc (x0 - h) (x0 + h)) : 0 ≤ P x := by
  have hmid : 0 ≤ P x0 - |dP x0| * |x - x0| - M2 * |x - x0| ^ 2 / 2 := by
    have hdle : |x - x0| ≤ h := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h1 := mul_le_mul_of_nonneg_left hdle (abs_nonneg (dP x0))
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hdle 2) hM2
    linarith
  rcases lt_trichotomy x0 x with hlt | heq | hgt
  · set g := fun t => P t - (P x0 - |dP x0| * (t - x0) - M2 * (t - x0) ^ 2 / 2)
    have hgd (t : ℝ) : HasDerivAt g (dP t + |dP x0| + M2 * (t - x0)) t := by
      have h1 : HasDerivAt (fun s => s - x0) 1 t := (hasDerivAt_id t).sub_const x0
      have h2 : HasDerivAt (fun s => (s - x0) ^ 2) (2 * (t - x0)) t :=
        (h1.pow 2).congr_deriv (by ring)
      have h3 := (hP t).sub (((hasDerivAt_const t (P x0)).sub (h1.const_mul |dP x0|)).sub ((h2.const_mul M2).div_const 2))
      exact h3.congr_deriv (by ring)
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope g hlt
      (fun t _ => (hgd t).continuousAt.continuousWithinAt)
      (fun t _ => (hgd t).differentiableAt.differentiableWithinAt)
    rw [(hgd ξ).deriv] at hξ_eq
    obtain ⟨η, hη, hη_eq⟩ := exists_deriv_eq_slope dP hξ.1
      (fun t _ => (hdP t).continuousAt.continuousWithinAt)
      (fun t _ => (hdP t).differentiableAt.differentiableWithinAt)
    rw [(hdP η).deriv] at hη_eq
    have hη_in : η ∈ Set.Icc (x0 - h) (x0 + h) := ⟨by linarith [hη.1], by linarith [hη.2, hξ.2, hx.2]⟩
    have hdd_lo : -M2 ≤ ddP η := (abs_le.mp (hbd η hη_in)).1
    have hdξ_lo : -M2 * (ξ - x0) ≤ dP ξ - dP x0 := by
      have hpos : 0 < ξ - x0 := sub_pos.mpr hξ.1
      have := mul_le_mul_of_nonneg_right (hdd_lo.trans_eq hη_eq) hpos.le
      rwa [div_mul_cancel₀ _ hpos.ne'] at this
    have hgξ_nn : 0 ≤ dP ξ + |dP x0| + M2 * (ξ - x0) := by linarith [neg_abs_le (dP x0)]
    have hgx_nn : 0 ≤ g x - g x0 := by
      have hpos : 0 < x - x0 := sub_pos.mpr hlt
      have := mul_nonneg (hgξ_nn.trans_eq hξ_eq) hpos.le
      rwa [div_mul_cancel₀ _ hpos.ne'] at this
    have hgx0 : g x0 = 0 := by simp [g]
    rw [hgx0, sub_zero] at hgx_nn
    rw [abs_of_nonneg (sub_pos.mpr hlt).le] at hmid
    dsimp [g] at hgx_nn; linarith
  · subst heq; simp only [sub_self, abs_zero, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at hmid; exact hmid
  · set g := fun t => P t - (P x0 - |dP x0| * (x0 - t) - M2 * (x0 - t) ^ 2 / 2)
    have hgd (t : ℝ) : HasDerivAt g (dP t - |dP x0| - M2 * (x0 - t)) t := by
      have h1 : HasDerivAt (fun s => x0 - s) (-1) t :=
        ((hasDerivAt_const t x0).sub (hasDerivAt_id t)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s => (x0 - s) ^ 2) (-2 * (x0 - t)) t :=
        (h1.pow 2).congr_deriv (by ring)
      have h3 := (hP t).sub (((hasDerivAt_const t (P x0)).sub (h1.const_mul |dP x0|)).sub ((h2.const_mul M2).div_const 2))
      exact h3.congr_deriv (by ring)
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope g hgt
      (fun t _ => (hgd t).continuousAt.continuousWithinAt)
      (fun t _ => (hgd t).differentiableAt.differentiableWithinAt)
    rw [(hgd ξ).deriv] at hξ_eq
    obtain ⟨η, hη, hη_eq⟩ := exists_deriv_eq_slope dP hξ.2
      (fun t _ => (hdP t).continuousAt.continuousWithinAt)
      (fun t _ => (hdP t).differentiableAt.differentiableWithinAt)
    rw [(hdP η).deriv] at hη_eq
    have hη_in : η ∈ Set.Icc (x0 - h) (x0 + h) := ⟨by linarith [hη.1, hξ.1, hx.1], by linarith [hη.2]⟩
    have hdd_lo : -M2 ≤ ddP η := (abs_le.mp (hbd η hη_in)).1
    have hdξ_hi : dP ξ - dP x0 ≤ M2 * (x0 - ξ) := by
      have hpos : 0 < x0 - ξ := sub_pos.mpr hξ.2
      have := mul_le_mul_of_nonneg_right (hdd_lo.trans_eq hη_eq) hpos.le
      rw [div_mul_cancel₀ _ hpos.ne'] at this
      linarith
    have hgξ_np : dP ξ - |dP x0| - M2 * (x0 - ξ) ≤ 0 := by linarith [le_abs_self (dP x0)]
    have hgx_nn : 0 ≤ g x := by
      have hpos : 0 < x0 - x := sub_pos.mpr hgt
      have hgx0 : g x0 = 0 := by simp [g]
      have := mul_nonpos_of_nonpos_of_nonneg (hξ_eq.symm.le.trans hgξ_np) hpos.le
      rw [div_mul_cancel₀ _ hpos.ne', hgx0, zero_sub] at this
      linarith
    rw [abs_of_nonpos (sub_nonpos.mpr hgt.le)] at hmid
    dsimp [g] at hgx_nn; linarith

noncomputable def polyVal (n : Nat) (w0 w1 w2 w3 w4 c0 c2 c3 : ℝ) (x : ℝ) : ℝ :=
  let y := (3/4 : ℝ) * (1 + x)
  y ^ n - (w0 * y ^ 5 + w1 * y ^ 8 + w2 * y ^ 12 + w3 * y ^ 17 + w4 * y ^ 24) -
    (c0 + c2 * x ^ 2 + c3 * x ^ 3)

noncomputable def polyDer (n : Nat) (w0 w1 w2 w3 w4 c2 c3 : ℝ) (x : ℝ) : ℝ :=
  let y := (3/4 : ℝ) * (1 + x)
  ((3 * n : ℝ) / 4) * y ^ (n - 1) -
    (w0 * ((3 * 5 : ℝ) / 4) * y ^ 4 + w1 * ((3 * 8 : ℝ) / 4) * y ^ 7 +
     w2 * ((3 * 12 : ℝ) / 4) * y ^ 11 + w3 * ((3 * 17 : ℝ) / 4) * y ^ 16 +
     w4 * ((3 * 24 : ℝ) / 4) * y ^ 23) -
    (2 * c2 * x + 3 * c3 * x ^ 2)

noncomputable def polyDer2 (n : Nat) (w0 w1 w2 w3 w4 c2 c3 : ℝ) (x : ℝ) : ℝ :=
  let y := (3/4 : ℝ) * (1 + x)
  ((9 * n * (n - 1) : ℝ) / 16) * y ^ (n - 2) -
    (w0 * ((9 * 5 * 4 : ℝ) / 16) * y ^ 3 + w1 * ((9 * 8 * 7 : ℝ) / 16) * y ^ 6 +
     w2 * ((9 * 12 * 11 : ℝ) / 16) * y ^ 10 + w3 * ((9 * 17 * 16 : ℝ) / 16) * y ^ 15 +
     w4 * ((9 * 24 * 23 : ℝ) / 16) * y ^ 22) -
    (2 * c2 + 6 * c3 * x)

lemma polyVal_hasDerivAt {n : Nat} (hn : 2 ≤ n) (w0 w1 w2 w3 w4 c0 c2 c3 t : ℝ) :
    HasDerivAt (polyVal n w0 w1 w2 w3 w4 c0 c2 c3) (polyDer n w0 w1 w2 w3 w4 c2 c3 t) t := by
  have hy : HasDerivAt (fun s => (3/4 : ℝ) * (1 + s)) (3/4) t :=
    (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).const_mul (3/4 : ℝ)).congr_deriv (by ring)
  have hterm (k : Nat) : HasDerivAt (fun s => ((3/4 : ℝ) * (1 + s)) ^ k) (((3 * k : ℝ) / 4) * ((3/4 : ℝ) * (1 + t)) ^ (k - 1)) t :=
    (hy.pow k).congr_deriv (by ring)
  have hc : HasDerivAt (fun s => c0 + c2 * s ^ 2 + c3 * s ^ 3) (2 * c2 * t + 3 * c3 * t ^ 2) t :=
    (((hasDerivAt_const t c0).add (((hasDerivAt_id t).pow 2).const_mul c2)).add (((hasDerivAt_id t).pow 3).const_mul c3)).congr_deriv (by norm_num; ring)
  have h5 := (hterm 5).const_mul w0
  have h8 := (hterm 8).const_mul w1
  have h12 := (hterm 12).const_mul w2
  have h17 := (hterm 17).const_mul w3
  have h24 := (hterm 24).const_mul w4
  have hsum := ((hterm n).sub ((((h5.add h8).add h12).add h17).add h24)).sub hc
  exact hsum.congr_deriv (by unfold polyDer; dsimp only; norm_num; ring)

lemma polyDer_hasDerivAt {n : Nat} (hn : 2 ≤ n) (w0 w1 w2 w3 w4 c2 c3 t : ℝ) :
    HasDerivAt (polyDer n w0 w1 w2 w3 w4 c2 c3) (polyDer2 n w0 w1 w2 w3 w4 c2 c3 t) t := by
  have hy : HasDerivAt (fun s => (3/4 : ℝ) * (1 + s)) (3/4) t :=
    (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).const_mul (3/4 : ℝ)).congr_deriv (by ring)
  have hterm (k : Nat) (hk : 2 ≤ k) :
      HasDerivAt (fun s => ((3 * k : ℝ) / 4) * ((3/4 : ℝ) * (1 + s)) ^ (k - 1))
        (((9 * k * (k - 1) : ℝ) / 16) * ((3/4 : ℝ) * (1 + t)) ^ (k - 2)) t := by
    have hnat : ((k - 1 : Nat) : ℝ) = (k : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ k)
    have hsub : k - 1 - 1 = k - 2 := by omega
    exact ((hy.pow (k - 1)).const_mul ((3 * k : ℝ) / 4)).congr_deriv (by rw [hsub, hnat]; ring)
  have hc : HasDerivAt (fun s => 2 * c2 * s + 3 * c3 * s ^ 2) (2 * c2 + 6 * c3 * t) t :=
    (((hasDerivAt_id t).const_mul (2 * c2)).add (((hasDerivAt_id t).pow 2).const_mul (3 * c3))).congr_deriv (by norm_num; ring)
  have h5 := (hterm 5 (by decide)).const_mul w0
  have h8 := (hterm 8 (by decide)).const_mul w1
  have h12 := (hterm 12 (by decide)).const_mul w2
  have h17 := (hterm 17 (by decide)).const_mul w3
  have h24 := (hterm 24 (by decide)).const_mul w4
  have hsum := ((hterm n hn).sub ((((h5.add h8).add h12).add h17).add h24)).sub hc
  have hev : (polyDer n w0 w1 w2 w3 w4 c2 c3) =ᶠ[nhds t]
      (fun s => ((3 * n : ℝ) / 4) * ((3/4 : ℝ) * (1 + s)) ^ (n - 1) -
        (w0 * (((3 * (5 : Nat) : ℝ) / 4) * ((3/4 : ℝ) * (1 + s)) ^ (5 - 1)) +
         w1 * (((3 * (8 : Nat) : ℝ) / 4) * ((3/4 : ℝ) * (1 + s)) ^ (8 - 1)) +
         w2 * (((3 * (12 : Nat) : ℝ) / 4) * ((3/4 : ℝ) * (1 + s)) ^ (12 - 1)) +
         w3 * (((3 * (17 : Nat) : ℝ) / 4) * ((3/4 : ℝ) * (1 + s)) ^ (17 - 1)) +
         w4 * (((3 * (24 : Nat) : ℝ) / 4) * ((3/4 : ℝ) * (1 + s)) ^ (24 - 1))) -
        (2 * c2 * s + 3 * c3 * s ^ 2)) :=
    Filter.Eventually.of_forall fun s => by unfold polyDer; dsimp only; norm_num; ring
  exact (hsum.congr_of_eventuallyEq hev).congr_deriv (by unfold polyDer2; dsimp only; norm_num; ring)

lemma polyDer2_abs_le {n : Nat} (hn : 2 ≤ n) {w0 w1 w2 w3 w4 c2 c3 M2 : ℝ}
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3) (hw4 : 0 ≤ w4)
    (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hM : ((9 * n * (n - 1) : ℝ) / 16) * ((963 : ℝ) / 800) ^ (n - 2) +
          (w0 * ((9 * 5 * 4 : ℝ) / 16) * ((963 : ℝ) / 800) ^ 3 +
           w1 * ((9 * 8 * 7 : ℝ) / 16) * ((963 : ℝ) / 800) ^ 6 +
           w2 * ((9 * 12 * 11 : ℝ) / 16) * ((963 : ℝ) / 800) ^ 10 +
           w3 * ((9 * 17 * 16 : ℝ) / 16) * ((963 : ℝ) / 800) ^ 15 +
           w4 * ((9 * 24 * 23 : ℝ) / 16) * ((963 : ℝ) / 800) ^ 22) +
          (2 * c2 + 6 * c3) ≤ M2)
    {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 121 / 200) :
    |polyDer2 n w0 w1 w2 w3 w4 c2 c3 x| ≤ M2 := by
  have hy0 : 0 ≤ (3/4 : ℝ) * (1 + x) := by linarith
  have hy1 : (3/4 : ℝ) * (1 + x) ≤ 963 / 800 := by linarith
  have hp (k : Nat) : 0 ≤ ((3/4 : ℝ) * (1 + x)) ^ k ∧ ((3/4 : ℝ) * (1 + x)) ^ k ≤ ((963 : ℝ) / 800) ^ k :=
    ⟨pow_nonneg hy0 k, pow_le_pow_left₀ hy0 hy1 k⟩
  have hxabs : |x| ≤ 1 := abs_le.mpr ⟨hx1, by linarith⟩
  unfold polyDer2; dsimp only
  refine (abs_sub _ _).trans (le_trans (add_le_add (abs_sub _ _) (abs_add_le _ _)) ?_)
  have hn1 : (0 : ℝ) ≤ (9 * n * (n - 1) : ℝ) / 16 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  have ht0 : |((9 * n * (n - 1) : ℝ) / 16) * ((3/4 : ℝ) * (1 + x)) ^ (n - 2)| ≤ ((9 * n * (n - 1) : ℝ) / 16) * ((963 : ℝ) / 800) ^ (n - 2) := by
    rw [abs_of_nonneg (mul_nonneg hn1 (hp _).1)]; exact mul_le_mul_of_nonneg_left (hp _).2 hn1
  have ht1 : |w0 * ((9 * 5 * 4 : ℝ) / 16) * ((3/4 : ℝ) * (1 + x)) ^ 3 +
      w1 * ((9 * 8 * 7 : ℝ) / 16) * ((3/4 : ℝ) * (1 + x)) ^ 6 +
      w2 * ((9 * 12 * 11 : ℝ) / 16) * ((3/4 : ℝ) * (1 + x)) ^ 10 +
      w3 * ((9 * 17 * 16 : ℝ) / 16) * ((3/4 : ℝ) * (1 + x)) ^ 15 +
      w4 * ((9 * 24 * 23 : ℝ) / 16) * ((3/4 : ℝ) * (1 + x)) ^ 22| ≤
      w0 * ((9 * 5 * 4 : ℝ) / 16) * ((963 : ℝ) / 800) ^ 3 +
      w1 * ((9 * 8 * 7 : ℝ) / 16) * ((963 : ℝ) / 800) ^ 6 +
      w2 * ((9 * 12 * 11 : ℝ) / 16) * ((963 : ℝ) / 800) ^ 10 +
      w3 * ((9 * 17 * 16 : ℝ) / 16) * ((963 : ℝ) / 800) ^ 15 +
      w4 * ((9 * 24 * 23 : ℝ) / 16) * ((963 : ℝ) / 800) ^ 22 := by
    rw [abs_of_nonneg (by positivity)]
    have a0 := mul_le_mul_of_nonneg_left (hp 3).2 (show 0 ≤ w0 * ((9 * 5 * 4 : ℝ) / 16) by positivity)
    have a1 := mul_le_mul_of_nonneg_left (hp 6).2 (show 0 ≤ w1 * ((9 * 8 * 7 : ℝ) / 16) by positivity)
    have a2 := mul_le_mul_of_nonneg_left (hp 10).2 (show 0 ≤ w2 * ((9 * 12 * 11 : ℝ) / 16) by positivity)
    have a3 := mul_le_mul_of_nonneg_left (hp 15).2 (show 0 ≤ w3 * ((9 * 17 * 16 : ℝ) / 16) by positivity)
    have a4 := mul_le_mul_of_nonneg_left (hp 22).2 (show 0 ≤ w4 * ((9 * 24 * 23 : ℝ) / 16) by positivity)
    linarith
  have hc_ : |2 * c2| + |6 * c3 * x| ≤ 2 * c2 + 6 * c3 := by
    rw [abs_of_nonneg (by linarith), abs_mul, abs_of_nonneg (by linarith)]
    nlinarith
  linarith

lemma int_nonneg_of_match : ∀ z : Int,
    (match z with | .ofNat _ => true | .negSucc _ => false) = true → 0 ≤ z
  | .ofNat m, _ => Int.natCast_nonneg m
  | .negSucc _, h => Bool.noConfusion h

def cellPV (n : Nat) (w0 w1 w2 w3 w4 : NN48) (c0 c2 c3 : Q48) (xI : Q48) : Q48 :=
  let yI := qToNN (qMul ⟨211106232532992, 211106232532992⟩ (qAdd qOne xI))
  let y2 := nnMul yI yI
  let y3 := nnMul y2 yI
  let y4 := nnMul y2 y2
  let y5 := nnMul y4 yI
  let y8 := nnMul y4 y4
  let y12 := nnMul y8 y4
  let y16 := nnMul y8 y8
  let y17 := nnMul y16 yI
  let y24 := nnMul y16 y8
  let yN := nnMul (nnPow yI (n - 1)) yI
  let x2 := qMul xI xI
  let x3 := qMul x2 xI
  let pNeg := nnAdd (nnAdd (nnAdd (nnAdd (nnMul w0 y5) (nnMul w1 y8)) (nnMul w2 y12)) (nnMul w3 y17)) (nnMul w4 y24)
  qSub (nnSubQ yN pNeg) (qAdd (qAdd c0 (qMul c2 x2)) (qMul c3 x3))

def cellDV (n : Nat) (kN k5 k8 k12 k17 k24 : NN48) (c2_2 c3_3 : Q48) (xI : Q48) : Q48 :=
  let yI := qToNN (qMul ⟨211106232532992, 211106232532992⟩ (qAdd qOne xI))
  let y2 := nnMul yI yI
  let y3 := nnMul y2 yI
  let y4 := nnMul y2 y2
  let y7 := nnMul y4 y3
  let y8 := nnMul y4 y4
  let y11 := nnMul y8 y3
  let y16 := nnMul y8 y8
  let y23 := nnMul y16 y7
  let yNm1 := nnPow yI (n - 1)
  let x2 := qMul xI xI
  let dPos := nnMul kN yNm1
  let dNeg := nnAdd (nnAdd (nnAdd (nnAdd (nnMul k5 y4) (nnMul k8 y7)) (nnMul k12 y11)) (nnMul k17 y16)) (nnMul k24 y23)
  qSub (nnSubQ dPos dNeg) (qAdd (qMul c2_2 xI) (qMul c3_3 x2))

def checkMargin (pv dv hI m2h2 : Q48) : Bool :=
  match pv.lo - (qMul (qAbs dv) hI).hi - m2h2.hi with
  | .ofNat _ => true
  | .negSucc _ => false

def checkCell (n : Nat) (kN k5 k8 k12 k17 k24 : NN48)
    (w0 w1 w2 w3 w4 : NN48) (c0 c2 c3 c2_2 c3_3 hI m2h2 : Q48) (xI : Q48) : Bool :=
  checkMargin (cellPV n w0 w1 w2 w3 w4 c0 c2 c3 xI) (cellDV n kN k5 k8 k12 k17 k24 c2_2 c3_3 xI) hI m2h2

def checkRange (n : Nat) (kN k5 k8 k12 k17 k24 : NN48)
    (w0 w1 w2 w3 w4 : NN48) (c0 c2 c3 c2_2 c3_3 hI m2h2 stepI : Q48)
    (xI : Q48) : Nat → Bool
  | 0 => true
  | c + 1 =>
    if checkCell n kN k5 k8 k12 k17 k24 w0 w1 w2 w3 w4 c0 c2 c3 c2_2 c3_3 hI m2h2 xI
    then checkRange n kN k5 k8 k12 k17 k24 w0 w1 w2 w3 w4 c0 c2 c3 c2_2 c3_3 hI m2h2 stepI (qAdd xI stepI) c
    else false

lemma checkRange_mem {n : Nat} {kN k5 k8 k12 k17 k24 w0 w1 w2 w3 w4 : NN48}
    {c0 c2 c3 c2_2 c3_3 hI m2h2 stepI : Q48} {step x0 : ℝ}
    (hstep : stepI.encl step)
    {count : Nat} {xI : Q48} (hxI : xI.encl x0)
    (h : checkRange n kN k5 k8 k12 k17 k24 w0 w1 w2 w3 w4 c0 c2 c3 c2_2 c3_3 hI m2h2 stepI xI count = true)
    {k : Nat} (hk : k < count) :
    ∃ xkI : Q48, xkI.encl (x0 + (k : ℝ) * step) ∧
      checkCell n kN k5 k8 k12 k17 k24 w0 w1 w2 w3 w4 c0 c2 c3 c2_2 c3_3 hI m2h2 xkI = true := by
  induction count generalizing xI x0 k with
  | zero => omega
  | succ c ih =>
    unfold checkRange at h
    split_ifs at h with hc
    cases k with
    | zero => exact ⟨xI, by simpa using hxI, hc⟩
    | succ m =>
      have ⟨xkI, hxe, hxc⟩ := ih (qAdd_sound hxI hstep) h (k := m) (by omega)
      refine ⟨xkI, ?_, hxc⟩
      convert hxe using 1; push_cast; ring

lemma checkCell_margin_ok {pv dv hI m2h2 : Q48} {pvR dvR h M2 : ℝ}
    (hpv : pv.encl pvR) (hdv : dv.encl dvR) (hh : hI.encl h) (hm2 : m2h2.encl (M2 * h ^ 2 / 2))
    (hok : checkMargin pv dv hI m2h2 = true) :
    0 ≤ pvR - |dvR| * h - M2 * h ^ 2 / 2 := by
  unfold checkMargin at hok
  have hnn := int_nonneg_of_match _ hok
  have hd := qMul_sound (qAbs_sound hdv) hh
  have hR : (0 : ℝ) ≤ (pv.lo : ℝ) - ((qMul (qAbs dv) hI).hi : ℝ) - (m2h2.hi : ℝ) := by
    have h1 : (0 : ℝ) ≤ ((pv.lo - (qMul (qAbs dv) hI).hi - m2h2.hi : Int) : ℝ) := by exact_mod_cast hnn
    rwa [Int.cast_sub, Int.cast_sub] at h1
  have hpos : (0 : ℝ) ≤ (S48 : ℝ) * (pvR - |dvR| * h - M2 * h ^ 2 / 2) := by
    rw [mul_sub, mul_sub]; linarith [hpv.1, hd.2, hm2.2]
  exact nonneg_of_mul_nonneg_right hpos S48_pos_real

lemma cellPV_sound {n : Nat} (hn2 : 2 ≤ n) (hn32 : n ≤ 32)
    {w0R w1R w2R w3R w4R c0R c2R c3R x0 : ℝ}
    {w0 w1 w2 w3 w4 : NN48} {c0 c2 c3 xI : Q48}
    (hw0I : w0.encl w0R) (hw1I : w1.encl w1R) (hw2I : w2.encl w2R) (hw3I : w3.encl w3R) (hw4I : w4.encl w4R)
    (hc0I : c0.encl c0R) (hc2I : c2.encl c2R) (hc3I : c3.encl c3R)
    (hxI : xI.encl x0) (hx01 : -1 ≤ x0) :
    (cellPV n w0 w1 w2 w3 w4 c0 c2 c3 xI).encl (polyVal n w0R w1R w2R w3R w4R c0R c2R c3R x0) := by
  have h34 : (⟨211106232532992, 211106232532992⟩ : Q48).encl (3 / 4 : ℝ) := by norm_num [Q48.encl, S48]
  set y : ℝ := (3 / 4 : ℝ) * (1 + x0)
  have hyI := qToNN_sound (qMul_sound h34 (qAdd_sound qOne_sound hxI)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (by linarith [hx01]))
  have hy2 := nnMul_sound hyI hyI
  have hy3 := nnMul_sound hy2 hyI
  have hy4 := nnMul_sound hy2 hy2
  have hy5 := nnMul_sound hy4 hyI
  have hy8 := nnMul_sound hy4 hy4
  have hy12 := nnMul_sound hy8 hy4
  have hy16 := nnMul_sound hy8 hy8
  have hy17 := nnMul_sound hy16 hyI
  have hy24 := nnMul_sound hy16 hy8
  have hyN := nnMul_sound (nnPow_sound hyI (by omega : n - 1 < 32)) hyI
  have hx2I := qMul_sound hxI hxI
  have hx3I := qMul_sound hx2I hxI
  have hpNeg := nnAdd_sound (nnAdd_sound (nnAdd_sound (nnAdd_sound (nnMul_sound hw0I hy5) (nnMul_sound hw1I hy8))
      (nnMul_sound hw2I hy12)) (nnMul_sound hw3I hy17)) (nnMul_sound hw4I hy24)
  have hpv := qSub_sound (nnSubQ_sound hyN hpNeg)
      (qAdd_sound (qAdd_sound hc0I (qMul_sound hc2I hx2I)) (qMul_sound hc3I hx3I))
  have heq : y ^ (n - 1) * y - (w0R * (y * y * (y * y) * y) + w1R * (y * y * (y * y) * (y * y * (y * y))) +
      w2R * (y * y * (y * y) * (y * y * (y * y)) * (y * y * (y * y))) +
      w3R * (y * y * (y * y) * (y * y * (y * y)) * (y * y * (y * y) * (y * y * (y * y))) * y) +
      w4R * (y * y * (y * y) * (y * y * (y * y)) * (y * y * (y * y) * (y * y * (y * y))) * (y * y * (y * y) * (y * y * (y * y))))) -
      (c0R + c2R * (x0 * x0) + c3R * (x0 * x0 * x0)) = polyVal n w0R w1R w2R w3R w4R c0R c2R c3R x0 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    unfold polyVal; dsimp [y]; ring
  exact heq ▸ hpv

lemma cellDV_sound {n : Nat} (hn2 : 2 ≤ n) (hn32 : n ≤ 32)
    {w0R w1R w2R w3R w4R c2R c3R x0 : ℝ}
    {kN k5 k8 k12 k17 k24 : NN48} {c2_2 c3_3 xI : Q48}
    (hkN : kN.encl ((3 * n : ℝ) / 4))
    (hk5 : k5.encl (w0R * ((3 * 5 : ℝ) / 4)))
    (hk8 : k8.encl (w1R * ((3 * 8 : ℝ) / 4)))
    (hk12 : k12.encl (w2R * ((3 * 12 : ℝ) / 4)))
    (hk17 : k17.encl (w3R * ((3 * 17 : ℝ) / 4)))
    (hk24 : k24.encl (w4R * ((3 * 24 : ℝ) / 4)))
    (hc2_2I : c2_2.encl (2 * c2R)) (hc3_3I : c3_3.encl (3 * c3R))
    (hxI : xI.encl x0) (hx01 : -1 ≤ x0) :
    (cellDV n kN k5 k8 k12 k17 k24 c2_2 c3_3 xI).encl (polyDer n w0R w1R w2R w3R w4R c2R c3R x0) := by
  have h34 : (⟨211106232532992, 211106232532992⟩ : Q48).encl (3 / 4 : ℝ) := by norm_num [Q48.encl, S48]
  set y : ℝ := (3 / 4 : ℝ) * (1 + x0)
  have hyI := qToNN_sound (qMul_sound h34 (qAdd_sound qOne_sound hxI)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (by linarith [hx01]))
  have hy2 := nnMul_sound hyI hyI
  have hy3 := nnMul_sound hy2 hyI
  have hy4 := nnMul_sound hy2 hy2
  have hy7 := nnMul_sound hy4 hy3
  have hy8 := nnMul_sound hy4 hy4
  have hy11 := nnMul_sound hy8 hy3
  have hy16 := nnMul_sound hy8 hy8
  have hy23 := nnMul_sound hy16 hy7
  have hyNm1 := nnPow_sound hyI (by omega : n - 1 < 32)
  have hx2I := qMul_sound hxI hxI
  have hdPos := nnMul_sound hkN hyNm1
  have hdNeg := nnAdd_sound (nnAdd_sound (nnAdd_sound (nnAdd_sound (nnMul_sound hk5 hy4) (nnMul_sound hk8 hy7))
      (nnMul_sound hk12 hy11)) (nnMul_sound hk17 hy16)) (nnMul_sound hk24 hy23)
  have hdv := qSub_sound (nnSubQ_sound hdPos hdNeg) (qAdd_sound (qMul_sound hc2_2I hxI) (qMul_sound hc3_3I hx2I))
  have heq : (3 * n : ℝ) / 4 * y ^ (n - 1) -
      (w0R * ((3 * 5 : ℝ) / 4) * (y * y * (y * y)) +
       w1R * ((3 * 8 : ℝ) / 4) * (y * y * (y * y) * (y * y * y)) +
       w2R * ((3 * 12 : ℝ) / 4) * (y * y * (y * y) * (y * y * (y * y)) * (y * y * y)) +
       w3R * ((3 * 17 : ℝ) / 4) * (y * y * (y * y) * (y * y * (y * y)) * (y * y * (y * y) * (y * y * (y * y)))) +
       w4R * ((3 * 24 : ℝ) / 4) * (y * y * (y * y) * (y * y * (y * y)) * (y * y * (y * y) * (y * y * (y * y))) * (y * y * (y * y) * (y * y * y)))) -
      (2 * c2R * x0 + 3 * c3R * (x0 * x0)) = polyDer n w0R w1R w2R w3R w4R c2R c3R x0 := by
    unfold polyDer; dsimp [y]; ring
  exact heq ▸ hdv

lemma checkCell_sound {n : Nat} (hn2 : 2 ≤ n) (hn32 : n ≤ 32)
    {w0R w1R w2R w3R w4R c0R c2R c3R M2 h x0 : ℝ}
    (hh : 0 ≤ h) (hM2_nn : 0 ≤ M2)
    (hw0 : 0 ≤ w0R) (hw1 : 0 ≤ w1R) (hw2 : 0 ≤ w2R) (hw3 : 0 ≤ w3R) (hw4 : 0 ≤ w4R)
    (hc2 : 0 ≤ c2R) (hc3 : 0 ≤ c3R)
    (hM : ((9 * n * (n - 1) : ℝ) / 16) * ((963 : ℝ) / 800) ^ (n - 2) +
          (w0R * ((9 * 5 * 4 : ℝ) / 16) * ((963 : ℝ) / 800) ^ 3 +
           w1R * ((9 * 8 * 7 : ℝ) / 16) * ((963 : ℝ) / 800) ^ 6 +
           w2R * ((9 * 12 * 11 : ℝ) / 16) * ((963 : ℝ) / 800) ^ 10 +
           w3R * ((9 * 17 * 16 : ℝ) / 16) * ((963 : ℝ) / 800) ^ 15 +
           w4R * ((9 * 24 * 23 : ℝ) / 16) * ((963 : ℝ) / 800) ^ 22) +
          (2 * c2R + 6 * c3R) ≤ M2)
    {kN k5 k8 k12 k17 k24 w0 w1 w2 w3 w4 : NN48}
    {c0 c2 c3 c2_2 c3_3 hI m2h2 xI : Q48}
    (hkN : kN.encl ((3 * n : ℝ) / 4))
    (hk5 : k5.encl (w0R * ((3 * 5 : ℝ) / 4)))
    (hk8 : k8.encl (w1R * ((3 * 8 : ℝ) / 4)))
    (hk12 : k12.encl (w2R * ((3 * 12 : ℝ) / 4)))
    (hk17 : k17.encl (w3R * ((3 * 17 : ℝ) / 4)))
    (hk24 : k24.encl (w4R * ((3 * 24 : ℝ) / 4)))
    (hw0I : w0.encl w0R) (hw1I : w1.encl w1R) (hw2I : w2.encl w2R) (hw3I : w3.encl w3R) (hw4I : w4.encl w4R)
    (hc0I : c0.encl c0R) (hc2I : c2.encl c2R) (hc3I : c3.encl c3R)
    (hc2_2I : c2_2.encl (2 * c2R)) (hc3_3I : c3_3.encl (3 * c3R))
    (hhI : hI.encl h) (hm2h2I : m2h2.encl (M2 * h ^ 2 / 2))
    (hxI : xI.encl x0) (hxlo : -1 ≤ x0 - h) (hxhi : x0 + h ≤ 121 / 200)
    (hcell : checkCell n kN k5 k8 k12 k17 k24 w0 w1 w2 w3 w4 c0 c2 c3 c2_2 c3_3 hI m2h2 xI = true)
    {x : ℝ} (hx : x ∈ Set.Icc (x0 - h) (x0 + h)) :
    0 ≤ polyVal n w0R w1R w2R w3R w4R c0R c2R c3R x := by
  have hcert := checkCell_margin_ok
    (cellPV_sound hn2 hn32 hw0I hw1I hw2I hw3I hw4I hc0I hc2I hc3I hxI (by linarith))
    (cellDV_sound hn2 hn32 hkN hk5 hk8 hk12 hk17 hk24 hc2_2I hc3_3I hxI (by linarith))
    hhI hm2h2I hcell
  exact taylor2_nonneg_on_cell hh hM2_nn
    (fun t => polyVal_hasDerivAt hn2 _ _ _ _ _ _ _ _ t)
    (fun t => polyDer_hasDerivAt hn2 _ _ _ _ _ _ _ t)
    (fun t ht => polyDer2_abs_le hn2 hw0 hw1 hw2 hw3 hw4 hc2 hc3 hM
      (hxlo.trans ht.1) (ht.2.trans hxhi))
    hcert hx

lemma anchor_step {X : Points 8} (hX : Configuration X) (hcap : MaxLe X (121 / 200))
    {n : Nat} {w0 w1 w2 w3 w4 c0 c2 c3 : ℝ}
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3) (hw4 : 0 ≤ w4)
    (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hpoly : ∀ x : ℝ, -1 ≤ x → x ≤ 121 / 200 → 0 ≤ polyVal n w0 w1 w2 w3 w4 c0 c2 c3 x)
    (ha5 : normalizedJ 5 + 5/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 5))
    (ha8 : normalizedJ 8 + 22/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 8))
    (ha12 : normalizedJ 12 + 38/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 12))
    (ha17 : normalizedJ 17 + 70/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 17))
    (ha24 : normalizedJ 24 + 65/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 24))
    (hmargin : normalizedJ n <
      w0 * (normalizedJ 5 + 5/100) + w1 * (normalizedJ 8 + 22/100) +
      w2 * (normalizedJ 12 + 38/100) + w3 * (normalizedJ 17 + 70/100) +
      w4 * (normalizedJ 24 + 65/100) + 28 * c0 + (20/3) * c2 - 4 * c3) :
    normalizedJ n < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ n) := by
  have hpt : ∀ i j : Fin 8, i < j → 0 ≤ polyVal n w0 w1 w2 w3 w4 c0 c2 c3 ⟪X i, X j⟫ := by
    intro i j hij
    have h1 := abs_real_inner_le_norm (X i) (X j)
    rw [hX.2 i, hX.2 j, mul_one] at h1
    exact hpoly _ (abs_le.mp h1).1 (hcap i j hij)
  have hsum : 0 ≤ sumAllEdges (fun i j => polyVal n w0 w1 w2 w3 w4 c0 c2 c3 ⟪X i, X j⟫) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj =>
      hpt i j (Finset.mem_filter.mp hj).2
  have hexp : sumAllEdges (fun i j => polyVal n w0 w1 w2 w3 w4 c0 c2 c3 ⟪X i, X j⟫) =
      sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ n) -
      (w0 * sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 5) +
       w1 * sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 8) +
       w2 * sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 12) +
       w3 * sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 17) +
       w4 * sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 24) +
       28 * c0 + c2 * sumAllEdges (fun i j => ⟪X i, X j⟫ ^ 2) +
       c3 * sumAllEdges (fun i j => ⟪X i, X j⟫ ^ 3)) := by
    have hneg (f : EdgeWeight) : sumAllEdges (fun a b => -f a b) = -sumAllEdges f := by
      simpa [neg_one_mul] using sumAllEdges_scale (-1) f
    unfold polyVal scaledDot
    simp only [sub_eq_add_neg, neg_add_rev, sumAllEdges_add, hneg, sumAllEdges_scale, sumAllEdges_const]
    ring
  have hm2 : (20/3 : ℝ) ≤ sumAllEdges (fun i j => ⟪X i, X j⟫ ^ 2) := by
    linarith [moment2_lower hX.2, sq_nonneg ((∑ i : Fin 8, (X i 2) ^ 2) - 8/3)]
  have hm3 : (-4 : ℝ) ≤ sumAllEdges (fun i j => ⟪X i, X j⟫ ^ 3) := moment3_lower hX.2
  rw [hexp] at hsum
  nlinarith [mul_le_mul_of_nonneg_left ha5.le hw0, mul_le_mul_of_nonneg_left ha8.le hw1,
    mul_le_mul_of_nonneg_left ha12.le hw2, mul_le_mul_of_nonneg_left ha17.le hw3,
    mul_le_mul_of_nonneg_left ha24.le hw4, mul_le_mul_of_nonneg_left hm2 hc2,
    mul_le_mul_of_nonneg_left hm3 hc3]

theorem normalizedJ_eq_rad (n : Nat) : normalizedJ n = referenceRadical n := by
  rw [normalizedJ_formula]; rfl

end Sphere.Proofs.M728Work.AnchorLP
