import SphereWork.M528.D3.SumCalc
import SphereWork.M528.D3.TaylorBounds

noncomputable section
open scoped BigOperators Topology
open Filter Set

namespace Sphere.Proofs.M528Work.M2Final

open Sphere Sphere.Tasks
open Sphere.Proofs.M528Work.D3

set_option maxHeartbeats 2000000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma two_ne_top_nat' : (2 : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞) := by decide

lemma fderiv_fderiv_add_sum_fin_clm {k : ℕ} (g : V → ℝ) (c : Fin k → ℝ)
    (a : Fin k → V → ℝ) {z : V}
    (hg : ContDiffAt ℝ 2 g z) (ha : ∀ i, ContDiffAt ℝ 2 (a i) z) :
    fderiv ℝ (fderiv ℝ (fun y => g y + ∑ i : Fin k, c i * a i y)) z =
      fderiv ℝ (fderiv ℝ g) z + ∑ i : Fin k, c i • fderiv ℝ (fderiv ℝ (a i)) z := by
  have hlin : ∀ i, ContDiffAt ℝ 2 (fun y => c i * a i y) z := fun i =>
    contDiffAt_const.mul (ha i)
  have hsum : ContDiffAt ℝ 2 (fun y => ∑ i : Fin k, c i * a i y) z :=
    contDiffAt_sum_fin hlin
  have hev := fderiv_add_eventually (f := g) (g := fun y => ∑ i : Fin k, c i * a i y) hg hsum
  have hg1 : DifferentiableAt ℝ (fderiv ℝ g) z :=
    ((hg.fderiv_right (m := 1) (by norm_num))).differentiableAt (by norm_num)
  have hs1 : DifferentiableAt ℝ (fderiv ℝ (fun y => ∑ i : Fin k, c i * a i y)) z :=
    (((hsum.fderiv_right (m := 1) (by norm_num))).differentiableAt (by norm_num))
  rw [hev.fderiv_eq]
  rw [fderiv_fun_add hg1 hs1]
  congr 1
  rw [fderiv_fderiv_sum_fin (fun i y => c i * a i y) z hlin]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hev2 : fderiv ℝ (fun y => c i * a i y) =ᶠ[𝓝 z]
      fun y => c i • fderiv ℝ (a i) y := by
    filter_upwards [(ha i).eventually two_ne_top_nat'] with y hy
    exact fderiv_const_mul (hy.differentiableAt (by norm_num)) (c i)
  rw [hev2.fderiv_eq]
  have hda : DifferentiableAt ℝ (fderiv ℝ (a i)) z :=
    (((ha i).fderiv_right (m := 1) (by norm_num))).differentiableAt (by norm_num)
  change fderiv ℝ (c i • fderiv ℝ (a i)) z = _
  rw [fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ (a i)) (c := c i)]
  rfl

end Sphere.Proofs.M528Work.M2Final
