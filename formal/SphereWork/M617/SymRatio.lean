import SphereWork.M617.Local.Model

/-!
Strict differentiability controls the difference between (q,(0,r)) and
(q,0) with no comparison required between the sizes of q and r.
-/

noncomputable section
namespace Sphere.M617.Local
open Sphere.Tasks Filter Asymptotics
open scoped Topology

theorem ratio_zero {W : Family} {P : Profile} (h : Model W P) :
    Tendsto (fun x : Plane × ℝ => x.2⁻¹ • W x.1 (0,x.2)) (𝓝 (0 : Plane × ℝ)) (𝓝 0) := by
  let F : Plane × Plane → V := fun p => W p.1 p.2
  let I : Plane →L[ℝ] Plane × Plane := ContinuousLinearMap.inr ℝ Plane Plane
  have hd (z : Plane) : fderiv ℝ F 0 (0,z) = 0 := by
    have dF : HasFDerivAt F (fderiv ℝ F 0) (I 0) := by
      rw [map_zero]
      exact h.analyticW.differentiableAt.hasFDerivAt
    have eq : fderiv ℝ (W 0) 0 = (fderiv ℝ F 0).comp I :=
      (dF.comp (0 : Plane) I.hasFDerivAt).fderiv
    have hj := jet_zero h.reduced.self_of_nhds z
    rw [jetOneLinear,eq] at hj
    exact hj
  let arg : Plane × ℝ → (Plane × Plane) × (Plane × Plane) :=
    fun x => ((x.1,(0,x.2)),(x.1,0))
  have t : Tendsto arg (𝓝 (0 : Plane × ℝ)) (𝓝 (0,0)) :=
    (show Continuous arg by unfold arg; fun_prop).continuousAt.tendsto
  have t₁ : Tendsto (fun x : Plane × ℝ => x.1) (𝓝 (0 : Plane × ℝ)) (𝓝 0) :=
    continuous_fst.continuousAt.tendsto
  have ho : (fun x : Plane × ℝ => W x.1 (0,x.2)) =o[𝓝 0] (fun x => x.2) := by
    refine isLittleO_iff.mpr fun c hc => ?_
    filter_upwards [t.eventually (h.analyticW.hasStrictFDerivAt.isLittleO.bound hc),
      t₁.eventually h.reduced] with x hbound hx
    have sub : (arg x).1 - (arg x).2 = (0,(0,x.2)) := by simp [arg, Prod.mk_sub_mk]
    change ‖W x.1 (0,x.2) - W x.1 0 - fderiv ℝ F 0 ((arg x).1 - (arg x).2)‖ ≤
      c * ‖(arg x).1 - (arg x).2‖ at hbound
    rw [sub,hd,hx.1,sub_zero,sub_zero] at hbound
    simpa [Prod.norm_def] using hbound
  exact ho.tendsto_inv_smul_nhds_zero

end Sphere.M617.Local
