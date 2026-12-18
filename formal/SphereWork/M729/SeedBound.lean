import SphereWork.M729.Rotations
import SphereWork.M729.FixedBounds

namespace Sphere.Proofs.M729Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable section

/-! Start at an argument divided by 2^50. The initial cubic and quadratic
    enclosures are evaluated at the working denominator times 2^200. -/

structure Trig (d : ℕ) (x : ℝ) (z : Spin) (e : ℕ) : Prop where
  cos : Close d (Real.cos x) z.c e
  sin : Close d (Real.sin x) z.s e

lemma Trig.c {d x z e} (h : Trig d x z e) : Near d (Real.cos x) z.c 1 e :=
  ⟨by simpa only [Nat.cast_one] using Real.abs_cos_le_one x, h.cos⟩

lemma Trig.s {d x z e} (h : Trig d x z e) : Near d (Real.sin x) z.s 1 e :=
  ⟨by simpa only [Nat.cast_one] using Real.abs_sin_le_one x, h.sin⟩

lemma Close.transfer {d x y u e} {f : ℕ} (h : Close d x u e)
    (he : |y-x| * (d:ℝ) + e ≤ (f:ℝ)) : Close d y u f := by
  unfold Close at h ⊢
  have h' := abs_le.mp (show |(y-x)*(d:ℝ)| ≤ |y-x| * d by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)])
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h]

def tiny (x : ℕ) := realOf x / (2:ℝ)^50
def allowance (j : ℕ) := 1024 * den * 6^j - 1

private lemma tiny_bound {x : ℕ} (hx : x ≤ 6*den) : |tiny x| ≤ 6/(2:ℝ)^50 := by
  have h0 : 0 ≤ realOf x := div_nonneg (Nat.cast_nonneg _) den_pos.le
  have h6 : realOf x ≤ 6 := (div_le_iff₀ den_pos).2 (by exact_mod_cast hx)
  rw [tiny, abs_div, abs_of_nonneg h0, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)^50)]
  exact div_le_div_of_nonneg_right h6 (by positivity)

private lemma tiny_close {x : ℕ} (hx : x ≤ 6*den) :
    Near big (tiny x) (enc big (x*2^150)) 1 0 := by
  refine ⟨(tiny_bound hx).trans (by norm_num), ?_⟩
  unfold Close enc base
  rw [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  have he : tiny x * (big:ℝ) = (x:ℝ)*2^150 := by
    rw [tiny, big, Nat.cast_mul, div_mul_eq_mul_div, ← mul_assoc, realOf_mul]
    norm_num [factor]
    ring
  rw [add_mul, he, sub_self, abs_zero, Nat.cast_zero]

set_option maxHeartbeats 500000 in
lemma seed_ok {x : ℕ} (hx : x ≤ 6*den) :
    Trig big (tiny x) (seed x) (allowance 0) := by
  have h := tiny_close hx
  have h₁ : Near big 1 (enc big big) 1 0 := by
    refine ⟨by norm_num, ?_⟩
    unfold Close enc base
    rw [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      show 64*(big:ℝ)+big = (64+1)*big by ring, sub_self, abs_zero, Nat.cast_zero]
  have h₂ := h.mul h
  have h₃ := h₂.mul h
  have hc := (h₁.sub (h₂.div 2)).err
  have hs := (h.sub (h₃.div 6)).err
  rw [Nat.cast_ofNat, ← sq] at hc
  rw [Nat.cast_ofNat, ← sq, ← pow_succ] at hs
  have ht := tiny_bound hx
  have hz : |tiny x| ≤ 1 := ht.trans (by norm_num)
  constructor
  · apply hc.transfer
    have hcos := (Real.cos_bound hz).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht 4) (by norm_num))
    apply (add_le_add (mul_le_mul_of_nonneg_right hcos (Nat.cast_nonneg (α := ℝ) big))
      le_rfl).trans
    norm_num [allowance, big, den, factor]
  · apply hs.transfer
    have hsin := (Real.sin_bound hz).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht 5) (by norm_num))
    apply (add_le_add (mul_le_mul_of_nonneg_right hsin (Nat.cast_nonneg (α := ℝ) big))
      le_rfl).trans
    norm_num [allowance, big, den, factor]

end
end Sphere.Proofs.M729Work
