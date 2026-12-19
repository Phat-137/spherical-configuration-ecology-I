import SphereWork.M528.M1Compact.ChartGap
import SphereWork.M528.M3P.Generic
import SphereWork.M528.M3P.Smooth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# From a chart-ball energy gap to a shape-annulus energy gap

This file contains the elementary metrics of the slice chart: `point x v`
moves at most `2‖v‖` from `x` when `‖x‖ = 1`, hence the shape distance from
`chartMap Z L x` to `Z` is at most `2‖L x‖`.  We then convert a strict `EH`
gap on a chart annulus into the shape-annulus gap used in `M5/AssembleFinal`.
-/

set_option maxHeartbeats 4000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M1Compact

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.M3P
open Sphere.Proofs.M528Work.M4

/-- The spherical point map moves by at most twice the tangent displacement. -/
lemma point_sub_norm_le (x v : E) (hx : ‖x‖ ≤ 1) :
    ‖point x v - x‖ ≤ 2 * ‖v‖ := by
  by_cases hv : v = 0
  · subst hv
    simp [point_zero]
  have hvne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hnormv : 0 ≤ ‖v‖ := norm_nonneg v
  have hrew : point x v - x =
      (Real.cos ‖v‖ - 1) • x + (Real.sin ‖v‖ / ‖v‖) • v := by
    rw [point]
    module
  rw [hrew]
  have h1 : ‖(Real.cos ‖v‖ - 1) • x‖ = |Real.cos ‖v‖ - 1| * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  have h2 : ‖(Real.sin ‖v‖ / ‖v‖) • v‖ = |Real.sin ‖v‖ / ‖v‖| * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  have hcos : |Real.cos ‖v‖ - 1| ≤ ‖v‖ := by
    have h := Real.abs_cos_sub_cos_le ‖v‖ 0
    simpa using h
  have hsin : |Real.sin ‖v‖ / ‖v‖| * ‖v‖ ≤ ‖v‖ := by
    have hvpos : 0 < ‖v‖ := lt_of_le_of_ne hnormv (Ne.symm hvne)
    rw [abs_div, abs_of_pos hvpos]
    have hcancel : |Real.sin ‖v‖| / ‖v‖ * ‖v‖ = |Real.sin ‖v‖| := by
      field_simp [hvne]
    rw [hcancel]
    have := Real.abs_sin_le_abs (x := ‖v‖)
    rwa [abs_of_nonneg hnormv] at this
  calc ‖(Real.cos ‖v‖ - 1) • x + (Real.sin ‖v‖ / ‖v‖) • v‖
      ≤ ‖(Real.cos ‖v‖ - 1) • x‖ + ‖(Real.sin ‖v‖ / ‖v‖) • v‖ := norm_add_le _ _
    _ = |Real.cos ‖v‖ - 1| * ‖x‖ + |Real.sin ‖v‖ / ‖v‖| * ‖v‖ := by rw [h1, h2]
    _ ≤ ‖v‖ * 1 + ‖v‖ := by
        have := mul_le_mul hcos hx (norm_nonneg x) hnormv
        linarith [hsin]
    _ = 2 * ‖v‖ := by ring

/-- The chart map moves the configuration by at most `2‖L x‖`. -/
lemma chartMap_sub_norm_le {Z : Points 7} (hZ : ∀ i, ‖Z i‖ = 1)
    (L : Vec 11 →ₗ[ℝ] Points 7) (x : Vec 11) :
    ‖chartMap Z L x - Z‖ ≤ 2 * ‖L x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Pi.sub_apply]
  have hfun : chartMap Z L x i - Z i = point (Z i) (L x i) - Z i := by
    rw [chartMap_apply]
  rw [hfun]
  calc ‖point (Z i) (L x i) - Z i‖ ≤ 2 * ‖L x i‖ :=
        point_sub_norm_le (Z i) (L x i) (by rw [hZ i])
    _ ≤ 2 * ‖L x‖ := by
        have hle : ‖L x i‖ ≤ ‖L x‖ := norm_le_pi_norm (L x) i
        linarith

/-- Shape distance from the chart map to the base point is controlled by the
chart coordinate. -/
lemma dist_shape_chartMap_le {Z : Points 7} (hZ : ∀ i, ‖Z i‖ = 1)
    (L : Vec 11 →ₗ[ℝ] Points 7) (x : Vec 11) :
    dist (shape (chartMap Z L x)) (shape Z) ≤ 2 * ‖L x‖ := by
  have h1 : dist (shape (chartMap Z L x)) (shape Z) ≤ ‖chartMap Z L x - Z‖ := by
    have h := dist_shape_le_norm (chartMap Z L x) Z
    simpa using h
  exact h1.trans (chartMap_sub_norm_le hZ L x)

/-- Convert a strict `EH` gap on a chart annulus into the shape-annulus gap
used in the M528 final assembly. -/
theorem hgap_shape_of_chart_gap
    {Z : ℝ → Points 7} {M : ℝ → ℝ} {Lf : ℝ → Vec 11 →ₗ[ℝ] Points 7}
    {c : ℝ} (hc : 0 < c)
    {s1 s2 : ℝ → ℝ}
    {ρ C CL : ℝ} (hρ : 0 < ρ) (hC : 0 < C) (hCL : 0 < CL)
    {δc : ℝ} (hδc : 0 < δc)
    (hZunit : ∀ δ, 0 < δ → δ < δc → ∀ i, ‖Z δ i‖ = 1)
    (hLup : ∀ δ, 0 < δ → δ < δc → ∀ x : Vec 11, ‖Lf δ x‖ ≤ CL * ‖x‖)
    (hchart : ∀ δ, 0 < δ → δ < δc → ∀ Y : Points 7, Configuration Y →
      dist (shape Y) (shape (Z δ)) < ρ →
      ∃ x : Vec 11, ‖x‖ ≤ C * dist (shape Y) (shape (Z δ)) ∧
        shape Y = shape (chartMap (Z δ) (Lf δ) x))
    {κ1 : ℝ} (hκ1 : 0 < κ1) {δg : ℝ} (hδg : 0 < δg)
    (hgap_chart : ∀ δ, 0 < δ → δ < δg → ∀ r0 > 0, r0 ≤ κ1 * δ →
      ∃ H0 : ℝ, ∀ H ≥ H0, ∀ s ∈ Set.Icc (s1 δ) (s2 δ), ∀ x : Vec 11,
        r0 ≤ ‖x‖ → ‖x‖ ≤ κ1 * δ →
        EH (softExp s) (M δ) c H (Z δ) <
          EH (softExp s) (M δ) c H (chartMap (Z δ) (Lf δ) x)) :
    ∃ κg > 0, ∃ δ3 > 0, ∀ δ, 0 < δ → δ < δ3 → ∀ r0 > 0, r0 ≤ κg * δ →
      ∃ H0 : ℝ, ∀ H ≥ H0, ∀ s ∈ Set.Icc (s1 δ) (s2 δ), ∀ Y : Points 7,
        Configuration Y →
        r0 ≤ dist (shape Y) (shape (Z δ)) →
        dist (shape Y) (shape (Z δ)) ≤ κg * δ →
        EH (softExp s) (M δ) c H (Z δ) < EH (softExp s) (M δ) c H Y := by
  classical
  let κg : ℝ := min (min (κ1 / (2 * C)) (κ1 / 2)) (2 * CL * κ1)
  have hκg : 0 < κg := by
    dsimp [κg]
    refine lt_min (lt_min ?_ ?_) ?_
    · exact div_pos hκ1 (by positivity)
    · exact div_pos hκ1 (by norm_num)
    · positivity
  have hκg_le_κ1 : κg ≤ κ1 := by
    have h1 : κg ≤ κ1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hκg_le_κ1C : C * κg ≤ κ1 := by
    have h1 : κg ≤ κ1 / (2 * C) := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : C * κg ≤ C * (κ1 / (2 * C)) :=
      mul_le_mul_of_nonneg_left h1 hC.le
    have h3 : C * (κ1 / (2 * C)) = κ1 / 2 := by
      field_simp [hC.ne']
    linarith
  have hκg_le_κ1L : κg / (2 * CL) ≤ κ1 := by
    have h1 : κg ≤ 2 * CL * κ1 := min_le_right _ _
    have h2 : κg / (2 * CL) ≤ (2 * CL * κ1) / (2 * CL) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    have h3 : (2 * CL * κ1) / (2 * CL) = κ1 := by
      field_simp [hCL.ne']
    linarith
  -- positive δ3 below the chart/gap thresholds and below ρ/κg
  let δs : ℝ := min (min δc δg) (ρ / κg)
  have hδs : 0 < δs := by
    dsimp [δs]
    refine lt_min (lt_min hδc hδg) ?_
    exact div_pos hρ hκg
  refine ⟨κg, hκg, δs, hδs, ?_⟩
  intro δ hδpos hδlt r0 hr0pos hr0κg
  have hδc' : δ < δc := lt_of_lt_of_le hδlt
    ((min_le_left _ _).trans (min_le_left _ _))
  have hδg' : δ < δg := lt_of_lt_of_le hδlt
    ((min_le_left _ _).trans (min_le_right _ _))
  have hδρ : δ < ρ / κg := lt_of_lt_of_le hδlt (min_le_right _ _)
  have hκgδρ : κg * δ < ρ := by
    have := (lt_div_iff₀ hκg).mp hδρ
    linarith [mul_comm κg δ]
  let r0' : ℝ := r0 / (2 * CL)
  have hr0'pos : 0 < r0' := div_pos hr0pos (by positivity)
  have hr0'le : r0' ≤ κ1 * δ := by
    have h1 : r0 / (2 * CL) ≤ (κg * δ) / (2 * CL) :=
      div_le_div_of_nonneg_right hr0κg (by positivity)
    have h2 : (κg * δ) / (2 * CL) = (κg / (2 * CL)) * δ := by ring
    have h3 : κg / (2 * CL) ≤ κ1 := hκg_le_κ1L
    have h4 : (κg / (2 * CL)) * δ ≤ κ1 * δ :=
      mul_le_mul_of_nonneg_right h3 hδpos.le
    linarith
  obtain ⟨H0, hH0⟩ := hgap_chart δ hδpos hδg' r0' hr0'pos hr0'le
  refine ⟨H0, ?_⟩
  intro H hH s hs Y hYcfg hdist_ge hdist_le
  have hdist_lt : dist (shape Y) (shape (Z δ)) < ρ :=
    lt_of_le_of_lt hdist_le hκgδρ
  obtain ⟨x, hxnorm, hxshape⟩ := hchart δ hδpos hδc' Y hYcfg hdist_lt
  have hx_low : r0' ≤ ‖x‖ := by
    have hshape_dist := dist_shape_chartMap_le (hZunit δ hδpos hδc') (Lf δ) x
    rw [← hxshape] at hshape_dist
    have hLx : ‖Lf δ x‖ ≤ CL * ‖x‖ := hLup δ hδpos hδc' x
    have hbound : dist (shape Y) (shape (Z δ)) ≤ 2 * (CL * ‖x‖) := by
      calc dist (shape Y) (shape (Z δ)) ≤ 2 * ‖Lf δ x‖ := hshape_dist
        _ ≤ 2 * (CL * ‖x‖) := by linarith
    have h1 : r0 ≤ 2 * CL * ‖x‖ := by linarith
    dsimp [r0']
    rw [div_le_iff₀ (by positivity : 0 < 2 * CL)]
    nlinarith [h1]
  have hx_high : ‖x‖ ≤ κ1 * δ := by
    have h1 : ‖x‖ ≤ C * dist (shape Y) (shape (Z δ)) := hxnorm
    have h2 : C * dist (shape Y) (shape (Z δ)) ≤ C * (κg * δ) :=
      mul_le_mul_of_nonneg_left hdist_le hC.le
    have h3 : C * (κg * δ) = (C * κg) * δ := by ring
    have h4 : (C * κg) * δ ≤ κ1 * δ := mul_le_mul_of_nonneg_right hκg_le_κ1C hδpos.le
    linarith
  have hgap := hH0 H hH s hs x hx_low hx_high
  have hEHshape : EH (softExp s) (M δ) c H (chartMap (Z δ) (Lf δ) x) =
      EH (softExp s) (M δ) c H Y := by
    apply EH_shape
    exact hxshape.symm
  linarith

end Sphere.Proofs.M528Work.M1Compact
