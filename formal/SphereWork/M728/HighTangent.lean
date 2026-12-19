import SphereWork.M728.HighCombine
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace Sphere.Work.M728
open scoped BigOperators
noncomputable section

private theorem pow_tangent_at {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) {k : ℕ} (hk : 0 < k) :
    a^k + (k:ℝ)*a^(k-1)*(x-a) ≤ x^k := by
  cases k with
  | zero => omega
  | succ j =>
    by_cases ha₀ : a=0
    · subst a
      cases j with
      | zero => simp
      | succ i => simpa using pow_nonneg hx (i.succ.succ)
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha₀)
      have hq : 0 ≤ x/a := div_nonneg hx ha
      have hJ : (1:ℝ) ≤ (j.succ:ℕ) := by exact_mod_cast (Nat.succ_pos j)
      have h := one_add_mul_self_le_rpow_one_add (show -1 ≤ x/a-1 by linarith) hJ
      rw [show 1+(x/a-1)=x/a by ring, Real.rpow_natCast, div_pow] at h
      have h' := (le_div_iff₀ (pow_pos hap j.succ)).mp h
      calc
        _ = (1+(j.succ:ℝ)*(x/a-1))*a^j.succ := by
          rw [Nat.succ_sub_one, pow_succ]
          field_simp [ha₀]
          <;> ring
        _ ≤ _ := h'

/-- Derivative of the normalized single-edge power at a nonnegative base. -/
def highSlope (n : ℕ) (s : ℝ) : ℝ := (n:ℝ)*(3/4)*normalizedEdge s^(n-1)

lemma high_tangent {n : ℕ} (hn : 0 < n) {s t : ℝ} (hs : -1 ≤ s) (ht : -1 ≤ t) :
    normalizedEdge s^n+highSlope n s*(t-s) ≤ normalizedEdge t^n := by
  have hs' : 0 ≤ normalizedEdge s := by unfold normalizedEdge; linarith
  have ht' : 0 ≤ normalizedEdge t := by unfold normalizedEdge; linarith
  have h := pow_tangent_at ht' hs' hn
  have hdiff : normalizedEdge t-normalizedEdge s = (3/4)*(t-s) := by
    unfold normalizedEdge
    ring
  rw [hdiff] at h
  unfold highSlope
  convert h using 1 <;> ring

private lemma scalar_penalty (m E R : ℝ) (h : |E| ≤ R) :
    -(|m| * R) ≤ m*E := by
  have hh := (neg_abs_le (m*E))
  rw [abs_mul] at hh
  have h' := mul_le_mul_of_nonneg_left h (abs_nonneg m)
  linarith

/-- One weighted term at a Taylor leaf. The geometric interval determines the
remainder bound; positivity of the high power's second derivative is not an
additional hypothesis on the box. -/
lemma high_tangent_with_error {n : ℕ} (hn : 0 < n) {w c v lin R : ℝ} (hw : 0 ≤ w)
    (hc : -1 ≤ c) (hv : -1 ≤ v)
    (hgeom : |v-c-lin| ≤ R) :
    w*normalizedEdge c^n + (w*highSlope n c)*lin - |w*highSlope n c| * R ≤
      w*normalizedEdge v^n := by
  have ht := mul_le_mul_of_nonneg_left (high_tangent hn hc hv) hw
  have hp := scalar_penalty (w*highSlope n c) (v-c-lin) R hgeom
  nlinarith only [ht,hp]

end
end Sphere.Work.M728
