import SphereWork.M528.D3.Helpers
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open scoped BigOperators Topology
open Filter Set

namespace Sphere.Proofs.M528Work.D3
open Sphere Sphere.Tasks

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma norm_fderiv_sub_le_of_fderiv_bound {f : V → F} {x0 : V} {R M : ℝ}
    (hf : ∀ z ∈ Metric.closedBall x0 R, DifferentiableAt ℝ f z)
    (hfd : ∀ z ∈ Metric.closedBall x0 R, ‖fderiv ℝ f z‖ ≤ M)
    {x y : V} (hx : x ∈ Metric.closedBall x0 R) (hy : y ∈ Metric.closedBall x0 R) :
    ‖f x - f y‖ ≤ M * ‖x - y‖ := by
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := f) (s := Metric.closedBall x0 R) (C := M) hf hfd (convex_closedBall x0 R) hy hx
  simpa [norm_sub_rev] using h

lemma norm_fderiv_sub_le_of_hess_bound {G : V → ℝ} {x0 : V} {R M : ℝ}
    (hG : ∀ z ∈ Metric.closedBall x0 R, ContDiffAt ℝ 2 G z)
    (hH : ∀ z ∈ Metric.closedBall x0 R, ‖fderiv ℝ (fderiv ℝ G) z‖ ≤ M)
    {x y : V} (hx : x ∈ Metric.closedBall x0 R) (hy : y ∈ Metric.closedBall x0 R) :
    ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ M * ‖x - y‖ := by
  have hdiff : ∀ z ∈ Metric.closedBall x0 R, DifferentiableAt ℝ (fderiv ℝ G) z := by
    intro z hz
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ G) z :=
      (hG z hz).fderiv_right (m := 1) (by norm_num)
    exact h1.differentiableAt (by norm_num)
  exact norm_fderiv_sub_le_of_fderiv_bound
    (f := fderiv ℝ G) (x0 := x0) (R := R) hdiff hH hx hy

lemma taylor1_bound {G : V → ℝ} {x0 : V} {R M : ℝ}
    (hG : ∀ z ∈ Metric.closedBall x0 R, ContDiffAt ℝ 2 G z)
    (hH : ∀ z ∈ Metric.closedBall x0 R, ‖fderiv ℝ (fderiv ℝ G) z‖ ≤ M)
    (hM : 0 ≤ M) {x : V} (hx : x ∈ Metric.closedBall x0 R) :
    ‖G x - G x0 - fderiv ℝ G x0 (x - x0)‖ ≤ M * ‖x - x0‖ ^ 2 := by
  by_cases hx0 : x = x0
  · simp [hx0]
  have hnormpos : 0 < ‖x - x0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx0)
  let rho := ‖x - x0‖
  have hxmem : x ∈ Metric.closedBall x0 rho := by
    simp [Metric.mem_closedBall, dist_eq_norm, rho, norm_sub_rev]
  have hx0mem : x0 ∈ Metric.closedBall x0 rho := Metric.mem_closedBall_self hnormpos.le
  have hsub : Metric.closedBall x0 rho ⊆ Metric.closedBall x0 R := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
    have hxR : ‖x - x0‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hx
    have : ‖z - x0‖ ≤ ‖x - x0‖ := by simpa [rho] using hz
    linarith
  have hsub' : ∀ z ∈ Metric.closedBall x0 rho,
      HasFDerivWithinAt G (fderiv ℝ G z) (Metric.closedBall x0 rho) z := by
    intro z hz
    exact ((hG z (hsub hz)).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
  have hfd_bound : ∀ z ∈ Metric.closedBall x0 rho,
      ‖fderiv ℝ G z - fderiv ℝ G x0‖ ≤ M * rho := by
    intro z hz
    have h1 := norm_fderiv_sub_le_of_hess_bound (G := G) (x0 := x0) (R := rho)
      (fun w hw => hG w (hsub hw)) (fun w hw => hH w (hsub hw)) hz hx0mem
    have hzle : ‖z - x0‖ ≤ rho := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    exact h1.trans (mul_le_mul_of_nonneg_left hzle hM)
  have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := G) (f' := fun z => fderiv ℝ G z) (φ := fderiv ℝ G x0)
    (s := Metric.closedBall x0 rho) (C := M * rho) hsub' hfd_bound
    (convex_closedBall x0 rho) hx0mem hxmem
  have h' : ‖G x - G x0 - fderiv ℝ G x0 (x - x0)‖ ≤ (M * rho) * rho := by
    simpa [rho, norm_sub_rev] using h
  have : (M * rho) * rho = M * ‖x - x0‖ ^ 2 := by
    simp [rho, pow_two, mul_assoc]
  rwa [this] at h'

end Sphere.Proofs.M528Work.D3

namespace Sphere.Proofs.M528Work.D3
open Sphere Sphere.Tasks

lemma abs_hessAt_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : V → ℝ} {x v : V} {M : ℝ}
    (hM : ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ M) :
    |hessAt G x v| ≤ M * ‖v‖ ^ 2 := by
  unfold hessAt
  have h1 : ‖(fderiv ℝ (fderiv ℝ G) x) v‖ ≤ M * ‖v‖ := by
    calc ‖(fderiv ℝ (fderiv ℝ G) x) v‖
        ≤ ‖fderiv ℝ (fderiv ℝ G) x‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
      _ ≤ M * ‖v‖ := mul_le_mul_of_nonneg_right hM (norm_nonneg v)
  calc |((fderiv ℝ (fderiv ℝ G) x) v) v|
      = ‖((fderiv ℝ (fderiv ℝ G) x) v) v‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖(fderiv ℝ (fderiv ℝ G) x) v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
    _ ≤ (M * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg v)
    _ = M * ‖v‖ ^ 2 := by ring

lemma abs_hessAt_sub_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : V → ℝ} {x y v : V} {L : ℝ}
    (hL : ‖fderiv ℝ (fderiv ℝ G) x - fderiv ℝ (fderiv ℝ G) y‖ ≤ L * ‖x - y‖) :
    |hessAt G x v - hessAt G y v| ≤ L * ‖x - y‖ * ‖v‖ ^ 2 := by
  unfold hessAt
  have hdiff : ((fderiv ℝ (fderiv ℝ G) x) v) v - ((fderiv ℝ (fderiv ℝ G) y) v) v =
      (((fderiv ℝ (fderiv ℝ G) x - fderiv ℝ (fderiv ℝ G) y) v) v) := by
    simp [ContinuousLinearMap.sub_apply]
  rw [hdiff, ← Real.norm_eq_abs]
  have h1 : ‖((fderiv ℝ (fderiv ℝ G) x - fderiv ℝ (fderiv ℝ G) y) v) v‖ ≤
      ‖(fderiv ℝ (fderiv ℝ G) x - fderiv ℝ (fderiv ℝ G) y) v‖ * ‖v‖ :=
    ContinuousLinearMap.le_opNorm _ v
  have h2 : ‖(fderiv ℝ (fderiv ℝ G) x - fderiv ℝ (fderiv ℝ G) y) v‖ ≤
      ‖fderiv ℝ (fderiv ℝ G) x - fderiv ℝ (fderiv ℝ G) y‖ * ‖v‖ :=
    ContinuousLinearMap.le_opNorm _ v
  calc ‖((fderiv ℝ (fderiv ℝ G) x - fderiv ℝ (fderiv ℝ G) y) v) v‖
      ≤ (‖fderiv ℝ (fderiv ℝ G) x - fderiv ℝ (fderiv ℝ G) y‖ * ‖v‖) * ‖v‖ :=
        h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg v))
    _ ≤ (L * ‖x - y‖ * ‖v‖) * ‖v‖ := by
        gcongr
    _ = L * ‖x - y‖ * ‖v‖ ^ 2 := by ring

end Sphere.Proofs.M528Work.D3
