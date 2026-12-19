import SphereWork.M528.M3P.Generic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.LinearAlgebra.Projection

/-!
# Helpers for the uniform local criterion

Elementary one-variable estimates and finite-dimensional linear algebra used in
the source-paper proof of the exponential penalty local criterion (Section 7.2).
-/

noncomputable section
open scoped BigOperators Topology
open Filter Set

namespace Sphere.Proofs.M528Work.D3
open Sphere Sphere.Tasks

/-! ## The remainder inequality `exp t - 1 - t ≥ t^2/(2(1+|t|))` -/
lemma exp_sub_linear_ge (t : ℝ) : t ^ 2 / (2 * (1 + |t|)) ≤ Real.exp t - 1 - t := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    have bound := Real.quadratic_le_exp_of_nonneg ht
    calc
      t ^ 2 / (2 * (1 + t)) ≤ t ^ 2 / 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
      _ ≤ Real.exp t - 1 - t := by linarith
  · rw [abs_of_nonpos ht, div_le_iff₀ (by linarith)]
    let F := fun u : ℝ => (1 - u) * Real.exp u + u ^ 2 / 2
    have hF (u : ℝ) : HasDerivAt F (u * (1 - Real.exp u)) u := by
      have derivative := (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).mul
        (Real.hasDerivAt_exp u)).add ((hasDerivAt_pow 2 u).div_const 2)
      convert derivative using 1
      · funext z
        rfl
      · dsimp [id]
        ring
    have mono : AntitoneOn F (Set.Iic 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic _)
        (fun u _ => (hF u).continuousAt.continuousWithinAt)
        (fun u _ => (hF u).differentiableAt.differentiableWithinAt)
      intro u hu
      have hu' : u < 0 := by simpa using hu
      rw [(hF u).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg hu'.le
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hu'.le))
    have h := mono (show t ∈ Set.Iic (0 : ℝ) from ht) (Set.mem_Iic.mpr le_rfl) ht
    simp [F] at h
    nlinarith

/-! ## Line derivatives -/

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma hasDerivAt_line_fderiv {G : V → ℝ} {x v : V} {t : ℝ}
    (hG : DifferentiableAt ℝ (fderiv ℝ G) (x + t • v)) :
    HasDerivAt (fun s : ℝ => fderiv ℝ G (x + s • v) v)
      (fderiv ℝ (fderiv ℝ G) (x + t • v) v v) t := by
  have hl : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hc : HasDerivAt (fun s : ℝ => fderiv ℝ G (x + s • v))
      (fderiv ℝ (fderiv ℝ G) (x + t • v) v) t :=
    hG.hasFDerivAt.comp_hasDerivAt t hl
  have h := hc.clm_apply (hasDerivAt_const t v)
  simpa using h

lemma hasDerivAt_line_fderiv' {G : V → ℝ} {x v : V} {t : ℝ}
    (hG : DifferentiableAt ℝ (fderiv ℝ G) (x + t • v)) :
    HasDerivAt (fun s : ℝ => fderiv ℝ G (x + s • v) v)
      (hessAt G (x + t • v) v) t := by
  simpa [hessAt] using hasDerivAt_line_fderiv (G := G) (x := x) (v := v) (t := t) hG

/-- Second-order Taylor lower bound along a line, from a lower bound on the
second directional derivative. -/
theorem taylor2_ge_line {G : V → ℝ} {x v : V} {m : ℝ}
    (hC2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 G (x + t • v))
    (hm : ∀ t ∈ Set.Icc (0 : ℝ) 1, m ≤ hessAt G (x + t • v) v) :
    G x + fderiv ℝ G x v + m / 2 ≤ G (x + v) := by
  let φ : ℝ → ℝ := fun t => G (x + t • v)
  let φ1 : ℝ → ℝ := fun t => fderiv ℝ G (x + t • v) v
  have hderivφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ1 t) t := by
    intro t ht
    have hG : DifferentiableAt ℝ G (x + t • v) :=
      (hC2 t ht).differentiableAt (by norm_num)
    exact M3P.line_hasDerivAt (G := G) (x := x) (w := v) (t := t) hG
  have hderivφ1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ1 (hessAt G (x + t • v) v) t := by
    intro t ht
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ G) (x + t • v) :=
      (hC2 t ht).fderiv_right (m := 1) (by norm_num)
    have hG : DifferentiableAt ℝ (fderiv ℝ G) (x + t • v) :=
      h1.differentiableAt (by norm_num)
    exact hasDerivAt_line_fderiv' (G := G) (x := x) (v := v) (t := t) hG
  let χ : ℝ → ℝ := fun t => φ1 t - φ1 0 - m * t
  have hderivχ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt χ (hessAt G (x + t • v) v - m) t := by
    intro t ht
    have h1 := hderivφ1 t ht
    have h2 : HasDerivAt (fun s : ℝ => φ1 0 + m * s) m t := by
      have ha : HasDerivAt (fun s : ℝ => φ1 0 + m * s) (0 + m * 1) t :=
        (hasDerivAt_const t (φ1 0)).add ((hasDerivAt_id t).const_mul m)
      convert ha using 1
      ring
    have h := h1.sub h2
    convert h using 1
    funext s; dsimp [χ]; ring
  have hcontχ : ContinuousOn χ (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    exact (hderivχ t ht).continuousAt.continuousWithinAt
  have hdiffχ : DifferentiableOn ℝ χ (interior (Set.Icc (0 : ℝ) 1)) := by
    rw [interior_Icc]
    intro t ht
    have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    exact (hderivχ t htI).differentiableAt.differentiableWithinAt
  have hmonoχ : MonotoneOn χ (Set.Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) hcontχ hdiffχ
    intro t ht
    rw [interior_Icc] at ht
    have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    rw [(hderivχ t htI).deriv]
    linarith [hm t htI]
  have hχnonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ χ t := by
    intro t ht
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
    have := hmonoχ h0 ht ht.1
    simpa [χ] using this
  let ψ : ℝ → ℝ := fun t => φ t - φ 0 - φ1 0 * t - (m / 2) * t ^ 2
  have hderivψ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt ψ (φ1 t - φ1 0 - m * t) t := by
    intro t ht
    have h1 := hderivφ t ht
    have h2 : HasDerivAt (fun s : ℝ => φ 0 + φ1 0 * s + (m / 2) * s ^ 2)
        (φ1 0 + m * t) t := by
      have ha : HasDerivAt (fun s : ℝ => φ 0 + φ1 0 * s) (φ1 0) t := by
        have h := (hasDerivAt_const t (φ 0)).add ((hasDerivAt_id t).mul_const (φ1 0))
        convert h using 1
        · funext s; simp [mul_comm]
        · ring
      have hb : HasDerivAt (fun s : ℝ => (m / 2) * s ^ 2) (m * t) t := by
        have hb0 := (hasDerivAt_pow 2 t).const_mul (m / 2)
        convert hb0 using 1
        ring
      have hsum := ha.add hb
      convert hsum using 1
    have h := h1.sub h2
    convert h using 1
    · funext s; dsimp [ψ]; ring
    · ring
  have hcontψ : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    exact (hderivψ t ht).continuousAt.continuousWithinAt
  have hdiffψ : DifferentiableOn ℝ ψ (interior (Set.Icc (0 : ℝ) 1)) := by
    rw [interior_Icc]
    intro t ht
    have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    exact (hderivψ t htI).differentiableAt.differentiableWithinAt
  have hmonoψ : MonotoneOn ψ (Set.Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) hcontψ hdiffψ
    intro t ht
    rw [interior_Icc] at ht
    have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    rw [(hderivψ t htI).deriv]
    have := hχnonneg t htI
    dsimp [χ] at this
    linarith
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
  have := hmonoψ h0 h1 (by norm_num)
  simp [ψ, φ, zero_smul, add_zero] at this
  dsimp [φ1] at this
  simp only [zero_smul, add_zero] at this
  linarith

lemma hessAt_neg (G : V → ℝ) (x v : V) : hessAt (fun y => -G y) x v = - hessAt G x v := by
  unfold hessAt
  have h1 : fderiv ℝ (fun y => -G y) = fun y => - fderiv ℝ G y := by
    funext y
    exact fderiv_neg (𝕜 := ℝ) (f := G) (x := y)
  have h2 : fderiv ℝ (fun y => - fderiv ℝ G y) x = - fderiv ℝ (fderiv ℝ G) x := by
    exact fderiv_neg (𝕜 := ℝ) (f := fderiv ℝ G) (x := x)
  rw [h1, h2]
  simp only [neg_apply]

/-- Two-sided second-order Taylor bound from a bound on the variation of the
second directional derivative along the segment. -/
theorem taylor2_abs_le_line {G : V → ℝ} {x v : V} {δ : ℝ}
    (hC2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 G (x + t • v))
    (hδ : ∀ t ∈ Set.Icc (0 : ℝ) 1, |hessAt G (x + t • v) v - hessAt G x v| ≤ δ) :
    |G (x + v) - G x - fderiv ℝ G x v - (1 / 2) * hessAt G x v| ≤ δ / 2 := by
  have hlo := taylor2_ge_line (G := G) (x := x) (v := v)
    (m := hessAt G x v - δ) hC2
    (fun t ht => by
      have h := (abs_le.mp (hδ t ht)).1
      linarith)
  have hup := taylor2_ge_line (G := fun y => -G y) (x := x) (v := v)
    (m := -hessAt G x v - δ)
    (fun t ht => (hC2 t ht).neg)
    (fun t ht => by
      rw [hessAt_neg]
      have h := (abs_le.mp (hδ t ht)).2
      linarith)
  have hf : fderiv ℝ (fun y => -G y) x v = - fderiv ℝ G x v := by
    have h1 : fderiv ℝ (fun y => -G y) = fun y => - fderiv ℝ G y := by
      funext y
      exact fderiv_neg (𝕜 := ℝ) (f := G) (x := y)
    rw [h1]
    simp only [neg_apply]
  rw [hf] at hup
  rw [abs_le]
  constructor <;> linarith

end Sphere.Proofs.M528Work.D3

namespace Sphere.Proofs.M528Work.D3

lemma exp_neg_le_two_mul_div {η h : ℝ} (hη : 0 < η) (hh : 0 < h) :
    Real.exp (-η / (2 * h)) ≤ (2 / η) * h := by
  let u : ℝ := η / (2 * h)
  have hu : 0 < u := div_pos hη (mul_pos (by norm_num) hh)
  have h1 : 1 + u ≤ Real.exp u := by
    have := Real.add_one_le_exp u
    linarith
  have hexp : Real.exp (-η / (2 * h)) = (Real.exp u)⁻¹ := by
    rw [show -η / (2 * h) = -u by dsimp [u]; ring, Real.exp_neg]
  have h2 : Real.exp (-η / (2 * h)) ≤ 1 / (1 + u) := by
    rw [hexp]
    calc (Real.exp u)⁻¹ ≤ (1 + u)⁻¹ := inv_anti₀ (by linarith [hu]) h1
      _ = 1 / (1 + u) := by rw [one_div]
  refine le_trans h2 ?_
  rw [one_div]
  have h3 : 1 + u ≥ u := by linarith
  have h4 := inv_anti₀ hu h3
  have h5 : u⁻¹ = (2 / η) * h := by
    dsimp [u]
    rw [inv_div]
    ring
  simpa [h5] using h4

lemma mul_exp_le_inactive {c η h az : ℝ} (hc : 0 < c) (hη : 0 < η) (hh : 0 < h)
    (haz : az ≤ -η / 2) :
    c * Real.exp (az / h) ≤ (2 * c / η) * h := by
  have hdiv : az / h ≤ -η / (2 * h) := by
    have hneg : -η / (2 * h) = (-η / 2) / h := by
      field_simp [hh.ne']
    rw [hneg, div_le_div_iff_of_pos_right hh]
    linarith
  calc c * Real.exp (az / h)
      ≤ c * Real.exp (-η / (2 * h)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdiv) hc.le
    _ ≤ c * ((2 / η) * h) :=
        mul_le_mul_of_nonneg_left (exp_neg_le_two_mul_div hη hh) hc.le
    _ = (2 * c / η) * h := by ring

end Sphere.Proofs.M528Work.D3
