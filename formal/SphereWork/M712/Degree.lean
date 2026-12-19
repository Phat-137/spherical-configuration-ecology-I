import SphereWork.M712.Bridge
import Mathlib.Analysis.MeanInequalities
noncomputable section
namespace Sphere.M712Bridge
open Sphere.Tasks

/-- The affine degree minorant used by test 8, per edge. The centre z
may be capped or rounded independently of the actual edge x. -/
theorem degree_minorant (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (m j : ℕ) (hj : m+1 ≤ j) :
    z^m * (1 - m*(z-1)) + j * (z^m * (x-1)) ≤ x^j := by
  have hp : (0:ℝ) < ↑(m+1 : ℕ) := by positivity
  let p := (j:ℝ) / ↑(m+1 : ℕ)
  have h := one_add_mul_self_le_rpow_one_add (show -1 ≤ x-1 by linarith)
    (show 1 ≤ p from (one_le_div₀ hp).mpr (by exact_mod_cast hj))
  rw [show 1+(x-1)=x by ring] at h
  have ep : (↑(m+1 : ℕ):ℝ)*p = j := by unfold p; field_simp
  have e : (x^p)^(m+1) = x^j := by
    rw [← Real.rpow_mul_natCast hx, mul_comm p, ep, Real.rpow_natCast]
  rcases hz.eq_or_lt with hz|hz
  · subst z
    cases m with
    | zero =>
      rw [← e]
      norm_num at ep ⊢
      rw [ep] at h ⊢
      linarith
    | succ m => simpa using pow_nonneg hx j
  have ht := one_add_mul_le_pow (show -2 ≤ x^p/z - 1 by
    linarith [div_nonneg (Real.rpow_nonneg hx p) hz.le]) (m+1)
  rw [show 1+(x^p/z-1)=x^p/z by ring, div_pow, e, le_div_iff₀ (by positivity)] at ht
  have he : (1 + (↑(m+1 : ℕ):ℝ) * (x^p/z-1))*z^(m+1) =
      z^m * (1-m*(z-1)) + (↑(m+1 : ℕ):ℝ)*z^m*(x^p-1) := by
    rw [pow_succ]; push_cast; field_simp; ring
  rw [he] at ht
  have hs := mul_le_mul_of_nonneg_left h (mul_nonneg hp.le (pow_nonneg hz.le m))
  linarith only [ht,hs,congrArg (fun v : ℝ => v*z^m*(x-1)) ep]

/-- Compare all twelve edge classes at once, with the multiplicities used
in the global angular certificate. -/
def weight (i : Fin 12) : ℝ := if 3 ≤ i.val ∧ i.val < 6 then 1 else 2

theorem compare_segment (x z : Fin 12 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hz : ∀ i, 0 ≤ z i)
    (m j : ℕ) (hj : m+1 ≤ j) (s b r : ℝ)
    (hs : s ≤ ∑ i, weight i * ((z i)^m * (x i-1)))
    (hb : b ≤ ∑ i, weight i * ((z i)^m * (1 - m*(z i-1))))
    (hr : r < b + j*s) :
    r < ∑ i, weight i * (x i)^j := by
  apply lt_of_lt_of_le hr
  apply le_trans (add_le_add hb (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg j)))
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hw : 0 ≤ weight i := by unfold weight; split <;> norm_num
  rw [mul_left_comm (j:ℝ) (weight i), ← mul_add]
  exact mul_le_mul_of_nonneg_left (degree_minorant _ _ (hx i) (hz i) m j hj) hw

/-- Only the two low moments are needed separately. -/
theorem exclude_segments {X : Points 7} {f : ℝ → ℝ} (href : M320) (hx : Configuration X)
    (hs : ShiftSeries f) (he : Energy (dot f) X ≤ Energy (dot f) reference7)
    (low : ∀ j, 0 < j → j ≤ 2 → shiftSum reference7 j ≤ shiftSum X j)
    (x : Fin 12 → ℝ) (hx0 : ∀ i, 0 ≤ x i)
    (scale : ℝ) (hp : 0 < scale)
    (edges : ∀ j : ℕ, (∑ i, weight i * (x i)^j) = scale^j * shiftSum X j)
    (cover : ∀ j : ℕ, 3 ≤ j → ∃ (m : ℕ) (z : Fin 12 → ℝ) (s b : ℝ),
      m+1 ≤ j ∧ (∀ i, 0 ≤ z i) ∧
      s ≤ ∑ i, weight i * ((z i)^m * (x i-1)) ∧
      b ≤ ∑ i, weight i * ((z i)^m * (1 - m*(z i-1))) ∧
      scale^j * shiftSum reference7 j < b + j*s) : False := by
  have high (j : ℕ) (hj : 3 ≤ j) : shiftSum reference7 j < shiftSum X j := by
    obtain ⟨m,z,s,b,hm,hz,h1,h2,h3⟩ := cover j hj
    have h := compare_segment x z hx0 hz m j hm s b _ h1 h2 h3
    rw [edges] at h
    exact lt_of_mul_lt_mul_left h (pow_nonneg hp.le _)
  refine exclude href hx hs he ?_ (high 3 le_rfl)
  intro j hj
  rcases le_or_gt j 2 with hl|hl
  · exact low _ hj hl
  · exact (high _ hl).le

end Sphere.M712Bridge
