import SphereWork.M528.M3P.Smooth

/-!
# Higher smoothness of the slice chart and compact-window bounds

Generalizes `point_contDiffAt` / `chartMap_contDiffAt` to arbitrary finite order
and records the joint smoothness of the chart energy in `(s, x)`.
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Filter

namespace Sphere.Proofs.M528Work.M4

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.M3P

theorem point_contDiffAt_n {n : ℕ} (x : E) {v : E} (hv : ‖v‖ < 1) :
    ContDiffAt ℝ n (point x) v := by
  have hfun : point x = fun w => cosR (‖w‖ ^ 2) • x + sincR (‖w‖ ^ 2) • w :=
    funext (point_series x)
  rw [hfun]
  have hn : |‖v‖ ^ 2| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [norm_nonneg v]
  have h1 : ContDiffAt ℝ n (fun w : E => ‖w‖ ^ 2) v := by
    have : (fun w : E => ‖w‖ ^ 2) = fun w => ⟪w, w⟫ := by
      funext w; rw [real_inner_self_eq_norm_sq]
    rw [this]
    exact (contDiff_id.inner ℝ contDiff_id).contDiffAt
  have hc : ContDiffAt ℝ n (fun w : E => cosR (‖w‖ ^ 2)) v :=
    (analyticAt_series cosC (fun k => coef_bound k) hn).contDiffAt.comp v h1
  have hs : ContDiffAt ℝ n (fun w : E => sincR (‖w‖ ^ 2)) v :=
    (analyticAt_series sincC (fun k => coef_bound k) hn).contDiffAt.comp v h1
  exact (hc.smul contDiffAt_const).add (hs.smul contDiffAt_id)

theorem chartMap_contDiffAt_n {n : ℕ} (X : Points 7) (L : Vec 11 →ₗ[ℝ] Points 7)
    {x : Vec 11} (hx : ∀ i, ‖L x i‖ < 1) :
    ContDiffAt ℝ n (chartMap X L) x := by
  have hfun : chartMap X L = fun y i => point (X i) (L y i) := by
    funext y i; exact chartMap_apply X L y i
  rw [hfun]
  refine contDiffAt_pi.mpr fun i => ?_
  change ContDiffAt ℝ n (fun y : Vec 11 => point (X i) (L y i)) x
  let Li : Vec 11 →L[ℝ] E := (ContinuousLinearMap.proj i).comp L.toContinuousLinearMap
  have hL : ContDiffAt ℝ n (fun y : Vec 11 => L y i) x := Li.contDiff.contDiffAt
  exact ContDiffAt.comp (f := fun y : Vec 11 => L y i) (g := point (X i)) x
    (point_contDiffAt_n (n := n) (X i) (hx i)) hL

end Sphere.Proofs.M528Work.M4
