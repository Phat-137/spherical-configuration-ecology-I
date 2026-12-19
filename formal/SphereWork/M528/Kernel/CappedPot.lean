import SphereTasks.Part5
import Mathlib.Analysis.Complex.Exponential

/-!
# Basic analytic bounds for the capped potential

`cappedPot f M c H t = f t + c/H * exp (H * (t - M))`.

The estimates here are independent of any particular configuration and are
designed for the energy-gap arguments: the penalty is nonnegative, negligible
below the cap, dominates positive constraint violations linearly and
quadratically, and vanishes at rate `1/H` on the feasible side.
-/

noncomputable section

open scoped BigOperators
open Sphere Sphere.Tasks

namespace Sphere.Proofs.M528Work.Kernel

/-- The capped potential dominates the bare potential for `c ≥ 0`, `H > 0`. -/
theorem le_cappedPot {f : ℝ → ℝ} {M c H t : ℝ} (hc : 0 ≤ c) (hH : 0 < H) :
    f t ≤ cappedPot f M c H t := by
  unfold cappedPot
  have hpen : 0 ≤ c / H * Real.exp (H * (t - M)) :=
    mul_nonneg (div_nonneg hc hH.le) (Real.exp_pos _).le
  linarith

/-- Below the cap the penalty is at most `c/H`. -/
theorem cappedPot_le_add {f : ℝ → ℝ} {M c H t : ℝ}
    (hc : 0 ≤ c) (hH : 0 < H) (ht : t ≤ M) :
    cappedPot f M c H t ≤ f t + c / H := by
  unfold cappedPot
  have hle : Real.exp (H * (t - M)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hH.le (by linarith))
  have hcoef : 0 ≤ c / H := div_nonneg hc hH.le
  nlinarith [mul_le_mul_of_nonneg_left hle hcoef]

/-- Above the cap the penalty is at least `c/H`. -/
theorem cappedPot_ge_add {f : ℝ → ℝ} {M c H t : ℝ}
    (hc : 0 ≤ c) (hH : 0 < H) (ht : M ≤ t) :
    f t + c / H ≤ cappedPot f M c H t := by
  unfold cappedPot
  have hge : 1 ≤ Real.exp (H * (t - M)) :=
    Real.one_le_exp (mul_nonneg hH.le (by linarith))
  have hcoef : 0 ≤ c / H := div_nonneg hc hH.le
  nlinarith [mul_le_mul_of_nonneg_left hge hcoef]

/-- Linear-plus-quadratic lower bound for the exponential penalty above the cap:
for `t ≥ M`, `c/H * exp (H*(t-M)) ≥ c/H + c*(t-M) + c*H*(t-M)^2/2`. -/
theorem exp_penalty_quadratic_lower {M c H t : ℝ}
    (hc : 0 < c) (hH : 0 < H) (ht : M ≤ t) :
    c / H + c * (t - M) + c * H * (t - M) ^ 2 / 2 ≤
      c / H * Real.exp (H * (t - M)) := by
  set x : ℝ := H * (t - M)
  have hx : 0 ≤ x := mul_nonneg hH.le (by linarith)
  have hexp : 1 + x + x ^ 2 / 2 ≤ Real.exp x := Real.quadratic_le_exp_of_nonneg hx
  have hcoef : 0 ≤ c / H := (div_pos hc hH).le
  have h := mul_le_mul_of_nonneg_left hexp hcoef
  have hxdef : x = H * (t - M) := rfl
  calc c / H + c * (t - M) + c * H * (t - M) ^ 2 / 2
      = c / H * (1 + x + x ^ 2 / 2) := by
        rw [hxdef]
        field_simp [hH.ne']
    _ ≤ c / H * Real.exp x := h
    _ = c / H * Real.exp (H * (t - M)) := rfl

/-- Combining the linear and quadratic terms: for `t ≥ M`, if `H` is large
enough that `c ≥ 2*L` and `c*H ≥ 4*K`, then the penalty dominates the linear
and quadratic penalties `L*y + K*y^2` for `y = t - M`. -/
theorem exp_penalty_dominates {M c H t L K : ℝ}
    (hc : 0 < c) (hH : 0 < H) (ht : M ≤ t)
    (hL : L ≤ c) (_hK : 0 ≤ K) (hKc : K ≤ c * H / 2) :
    c / H + L * (t - M) + K * (t - M) ^ 2 ≤
      c / H * Real.exp (H * (t - M)) := by
  have hquad := exp_penalty_quadratic_lower hc hH ht
  set y : ℝ := t - M
  have hy : 0 ≤ y := by linarith
  have h1 : L * y ≤ c * y := mul_le_mul_of_nonneg_right hL hy
  have h2 : K * y ^ 2 ≤ (c * H / 2) * y ^ 2 := mul_le_mul_of_nonneg_right hKc (sq_nonneg y)
  have h3 : c * H * y ^ 2 / 2 = (c * H / 2) * y ^ 2 := by ring
  linarith

/-- First derivative of `cappedPot`. -/
theorem cappedPot_hasDerivAt {f f' : ℝ → ℝ} {M c H t : ℝ}
    (hf : HasDerivAt f (f' t) t) (hH : H ≠ 0) :
    HasDerivAt (cappedPot f M c H) (f' t + c * Real.exp (H * (t - M))) t := by
  unfold cappedPot
  have hlin : HasDerivAt (fun x : ℝ => H * (x - M)) H t := by
    have h := ((hasDerivAt_id t).sub_const M).const_mul H
    simpa using h
  have hexp := (hlin.exp).const_mul (c / H)
  have hsum := hf.add hexp
  convert hsum using 1
  field_simp [hH]

/-- Second derivative of the exponential penalty part. -/
theorem cappedPenalty_hasDerivAt {M c H t : ℝ} (hH : H ≠ 0) :
    HasDerivAt (fun t : ℝ => c / H * Real.exp (H * (t - M)))
      (c * Real.exp (H * (t - M))) t := by
  have hlin : HasDerivAt (fun x : ℝ => H * (x - M)) H t := by
    have h := ((hasDerivAt_id t).sub_const M).const_mul H
    simpa using h
  have hexp := (hlin.exp).const_mul (c / H)
  convert hexp using 1
  field_simp [hH]

/-- Convexity of the exponential penalty in `t`. -/
theorem convexOn_exp_penalty {M c H : ℝ} (hc : 0 ≤ c) (hH : 0 < H) :
    ConvexOn ℝ Set.univ (fun t : ℝ => c / H * Real.exp (H * (t - M))) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hconv : Real.exp (H * ((a * x + b * y) - M)) ≤
      a * Real.exp (H * (x - M)) + b * Real.exp (H * (y - M)) := by
    have h1 : H * ((a * x + b * y) - M) = a * (H * (x - M)) + b * (H * (y - M)) := by
      calc H * ((a * x + b * y) - M) = H * (a * x + b * y) - H * M := by ring
        _ = H * (a * x + b * y) - H * M * (a + b) := by rw [hab, mul_one]
        _ = a * (H * (x - M)) + b * (H * (y - M)) := by ring
    rw [h1]
    exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hcoef : 0 ≤ c / H := div_nonneg hc hH.le
  calc c / H * Real.exp (H * ((a * x + b * y) - M))
      ≤ c / H * (a * Real.exp (H * (x - M)) + b * Real.exp (H * (y - M))) :=
        mul_le_mul_of_nonneg_left hconv hcoef
    _ = a * (c / H * Real.exp (H * (x - M))) +
          b * (c / H * Real.exp (H * (y - M))) := by ring

/-- Exponential linearization: `|exp x - exp y| ≤ exp (max x y) * |x - y|`. -/
theorem abs_exp_sub_exp_le (x y : ℝ) :
    |Real.exp x - Real.exp y| ≤ Real.exp (max x y) * |x - y| := by
  have hkey : ∀ u v : ℝ, u ≤ v →
      Real.exp v - Real.exp u ≤ Real.exp v * (v - u) := by
    intro u v huv
    have hd : 0 ≤ v - u := by linarith
    have hlin : Real.exp (v - u) - 1 ≤ (v - u) * Real.exp (v - u) := by
      have h1 : 1 - (v - u) ≤ Real.exp (-(v - u)) := by
        have := Real.add_one_le_exp (-(v - u)); linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (v - u)).le
      have h3 : Real.exp (-(v - u)) * Real.exp (v - u) = 1 := by
        rw [← Real.exp_add]; ring_nf; simp
      nlinarith [h2, h3]
    have heq : Real.exp v - Real.exp u = Real.exp u * (Real.exp (v - u) - 1) := by
      rw [mul_sub, ← Real.exp_add]
      ring_nf
    rw [heq]
    have hm := mul_le_mul_of_nonneg_left hlin (Real.exp_pos u).le
    have hrew : Real.exp u * ((v - u) * Real.exp (v - u)) = Real.exp v * (v - u) := by
      calc Real.exp u * ((v - u) * Real.exp (v - u))
          = (Real.exp u * Real.exp (v - u)) * (v - u) := by ring
        _ = Real.exp v * (v - u) := by
            rw [← Real.exp_add]
            ring_nf
    linarith [hm, hrew]
  rcases le_total x y with hxy | hyx
  · have hmax : max x y = y := max_eq_right hxy
    have hnonneg : Real.exp x ≤ Real.exp y := Real.exp_le_exp.mpr hxy
    calc |Real.exp x - Real.exp y| = Real.exp y - Real.exp x := by
          rw [show Real.exp x - Real.exp y = -(Real.exp y - Real.exp x) by ring,
            abs_neg, abs_of_nonneg (by linarith)]
      _ ≤ Real.exp y * (y - x) := hkey x y hxy
      _ = Real.exp (max x y) * |x - y| := by
          rw [hmax, abs_of_nonpos (by linarith : x - y ≤ 0)]
          ring
  · have hmax : max x y = x := max_eq_left hyx
    have hnonneg : Real.exp y ≤ Real.exp x := Real.exp_le_exp.mpr hyx
    calc |Real.exp x - Real.exp y| = Real.exp x - Real.exp y := by
          rw [abs_of_nonneg (by linarith)]
      _ ≤ Real.exp x * (x - y) := hkey y x hyx
      _ = Real.exp (max x y) * |x - y| := by
          rw [hmax, abs_of_nonneg (by linarith : 0 ≤ x - y)]

end Sphere.Proofs.M528Work.Kernel
