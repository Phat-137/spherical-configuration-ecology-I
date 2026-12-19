import SphereWork.M617.Local.Model
import SphereWork.M617.Base.Final
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Specialization to the positive perturbation of the inverse kernel.
The stable-block estimate is established independently in Base.Final.
The two-dimensional parameter of M612 has an unused second coordinate here. -/
noncomputable section
namespace Sphere.M617.Local
open Sphere.Tasks Filter Set
open scoped Topology RealInnerProductSpace

theorem potential_zero : potential 0 = invOne := by
  ext t
  simp [potential, halfBranch]

theorem branch_model (h6 : M606) (h12 : M612) : ∃ W P, Model W P := by
  have hk : ∀ t ∈ InnerValues bipyramid, AnalyticAt ℝ
      (fun p : Plane × ℝ => potential p.1 p.2) (0,t) := by
    rintro _ ⟨i,j,hij,rfl⟩
    have hlt := (edge_le hij).trans_lt c1_lt
    have ht : AnalyticAt ℝ (fun p : Plane × ℝ => p.2) (0,⟪bipyramid i,bipyramid j⟫) :=
      analyticAt_snd
    have he : AnalyticAt ℝ (fun p : Plane × ℝ => p.1.1) (0,⟪bipyramid i,bipyramid j⟫) :=
      analyticAt_fst.comp analyticAt_fst
    unfold potential halfBranch invOne
    simp only [one_div]
    exact ((analyticAt_const.sub ht).inv (sub_ne_zero.mpr hlt.ne')).add
      (he.mul (analyticAt_rexp.comp ht))
  have hs : ∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (potential 0) bipyramid w := by
    rw [potential_zero]
    exact Sphere.M617.Base.stable_pos
  obtain ⟨W,P,hw,hp,he⟩ := h12 potential hk hs
  exact ⟨W,P,by rw [potential_zero]; exact h6.2,hs,hk,hw,hp,
    he.mono (fun _ h => h.1),he.mono (fun _ h => h.2)⟩

private theorem inv_an {t : ℝ} (ht : t < 1) : AnalyticAt ℝ invOne t := by
  unfold invOne
  simp only [one_div]
  exact (analyticAt_const.sub analyticAt_id).inv (sub_ne_zero.mpr ht.ne')

private theorem first_branch (η : ℝ) {t : ℝ} (ht : t < 1) :
    deriv (halfBranch η) t = deriv invOne t + η * deriv Real.exp t :=
  ((inv_an ht).differentiableAt.hasDerivAt.add
    ((Real.differentiable_exp t).hasDerivAt.const_mul η)).deriv

theorem critical_branch (η : ℝ) :
    criticalD (halfBranch η) = η * criticalD (expPot 1) := by
  have he : deriv (halfBranch η) =ᶠ[𝓝 (0:ℝ)]
      fun t => deriv invOne t + η * deriv Real.exp t := by
    filter_upwards [gt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
    exact first_branch η ht
  have h2 : iteratedDeriv 2 (halfBranch η) 0 =
      iteratedDeriv 2 invOne 0 + η * iteratedDeriv 2 Real.exp 0 := by
    simp only [show (2:ℕ) = 1+1 by decide,iteratedDeriv_succ,iteratedDeriv_zero]
    rw [he.deriv_eq]
    exact (((inv_an (t := 0) zero_lt_one).deriv.differentiableAt.hasDerivAt).add
      ((show AnalyticAt ℝ Real.exp 0 from analyticAt_rexp).deriv.differentiableAt.hasDerivAt.const_mul η)).deriv
  have hh : expPot 1 = Real.exp := by ext t; simp [expPot]
  have h0 := Sphere.M617.Base.critD_inv
  rw [hh]
  unfold criticalD at h0 ⊢
  rw [h2,first_branch η (t := pentCos) c1_lt,first_branch η (t := pentFar) c2_lt]
  linear_combination h0

def axisParam (η : ℝ) : Plane := (η,0)
theorem axis_limit : Tendsto axisParam (𝓝[>] (0:ℝ)) (𝓝 0) :=
  (tendsto_id.prodMk_nhds tendsto_const_nhds).mono_left nhdsWithin_le_nhds

theorem radial_data {W : Family} {P : Profile} (h : Model W P)
    (h13 : M613) (h14 : M614) (h16 : M616) :
    AnalyticAt ℝ (fun x : ℝ × Plane => P (axisParam x.1) x.2) 0 ∧
    0 < phaseDer (P 0) 1 ∧ 0 < radialDer (P 0) 2 ∧ radialDer (P 0) 1 = 0 ∧
    ∀ᶠ η in 𝓝[>] (0:ℝ), radialDer (P (axisParam η)) 1 < 0 := by
  have hr := h.reduced.self_of_nhds
  rw [potential_zero] at hr
  refine ⟨?_,?_,?_,?_,?_⟩
  · have ha : AnalyticAt ℝ (fun x : ℝ × Plane => (axisParam x.1,x.2)) 0 :=
      (analyticAt_fst.prod analyticAt_const).prod analyticAt_snd
    exact h.analyticP.comp_of_eq ha rfl
  · linarith [(h14.1 _ _ hr).1]
  · rw [(h13.2 _ _ hr).1]
    norm_num
  · rw [h.radial.self_of_nhds,potential_zero,Sphere.M617.Base.critD_inv,mul_zero]
  · filter_upwards [axis_limit.eventually h.radial, self_mem_nhdsWithin] with η ha hp
    change 0 < η at hp
    rw [ha]
    change 10 * criticalD (halfBranch η) < 0
    rw [critical_branch]
    exact mul_neg_of_pos_of_neg (by norm_num)
      (mul_neg_of_pos_of_neg hp (by linarith [h16.2.1]))

end Sphere.M617.Local
