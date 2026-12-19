import SphereWork.M614.LogPositive
import SphereWork.M614.ChartDerivative
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! The two potentials and the common first variation on the full chart. -/
noncomputable section
open scoped RealInnerProductSpace Topology
open Filter
namespace Sphere.Proofs.M614Work
open Sphere.Tasks

open Loc

def potential (b : Bool) : ℝ → ℝ := if b then negLog else invOne

def weight (b : Bool) (t : ℝ) : ℝ :=
  if b then invOne t else invOne t * invOne t

theorem base_lt (i j : Fin 7) (h : i < j) : ⟪bipyramid i,bipyramid j⟫ < 1 := by
  rw [bip_eq]
  fin_cases i <;> fin_cases j <;> try exact absurd h (by decide)
  · exact lt_of_eq_of_lt ipB_0_1 (by norm_num)
  · exact lt_of_eq_of_lt ipB_0_2 (by norm_num)
  · exact lt_of_eq_of_lt ipB_0_3 (by norm_num)
  · exact lt_of_eq_of_lt ipB_0_4 (by norm_num)
  · exact lt_of_eq_of_lt ipB_0_5 (by norm_num)
  · exact lt_of_eq_of_lt ipB_0_6 (by norm_num)
  · exact lt_of_eq_of_lt ipB_1_2 (by norm_num)
  · exact lt_of_eq_of_lt ipB_1_3 (by norm_num)
  · exact lt_of_eq_of_lt ipB_1_4 (by norm_num)
  · exact lt_of_eq_of_lt ipB_1_5 (by norm_num)
  · exact lt_of_eq_of_lt ipB_1_6 (by norm_num)
  · exact lt_of_eq_of_lt ipB_2_3 c1_lt
  · exact lt_of_eq_of_lt ipB_2_4 c2_lt
  · exact lt_of_eq_of_lt ipB_2_5 c2_lt
  · exact lt_of_eq_of_lt ipB_2_6 c1_lt
  · exact lt_of_eq_of_lt ipB_3_4 c1_lt
  · exact lt_of_eq_of_lt ipB_3_5 c2_lt
  · exact lt_of_eq_of_lt ipB_3_6 c2_lt
  · exact lt_of_eq_of_lt ipB_4_5 c1_lt
  · exact lt_of_eq_of_lt ipB_4_6 c2_lt
  · exact lt_of_eq_of_lt ipB_5_6 c1_lt

theorem pot_analytic (b : Bool) {t : ℝ} (ht : t < 1) :
    AnalyticAt ℝ (potential b) t := by
  have h : AnalyticAt ℝ (fun x : ℝ => 1-x) t := analyticAt_const.sub analyticAt_id
  cases b
  · exact analyticAt_const.div h (sub_ne_zero.mpr ht.ne.symm)
  · exact (h.log (sub_pos.mpr ht)).neg

theorem pot_hasDeriv (b : Bool) {t : ℝ} (ht : t < 1) :
    HasDerivAt (potential b) (weight b t) t := by
  cases b
  · have h := ((hasDerivAt_id' t).const_sub 1).inv (sub_ne_zero.mpr ht.ne.symm)
    have e : invOne = fun x : ℝ => (1 - x)⁻¹ := by funext x; simp [invOne]
    change HasDerivAt invOne (invOne t * invOne t) t
    rw [e]
    simpa [one_div, sq] using! h
  · exact negLog_hasDerivAt ht.ne

theorem weight_hasDeriv (b : Bool) {t : ℝ} (ht : t < 1) :
    HasDerivAt (weight b) (iteratedDeriv 2 (potential b) t) t := by
  have hh : weight b =ᶠ[𝓝 t] deriv (potential b) := by
    filter_upwards [gt_mem_nhds ht] with u hu
    exact (pot_hasDeriv b hu).deriv.symm
  have h : ContDiffAt ℝ 2 (potential b) t := (pot_analytic b ht).contDiffAt
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((h.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt.congr_of_eventuallyEq hh

theorem log_branch (hm : M612) : ∃ W P, reducedPent (potential true) W P := by
  have a : ∀ t ∈ InnerValues bipyramid, AnalyticAt ℝ
      (fun p : (ℝ × ℝ) × ℝ => potential true p.2) (0,t) := by
    rintro _ ⟨i,j,h,rfl⟩
    exact (pot_analytic true (base_lt i j h)).comp_of_eq
      (show AnalyticAt ℝ (fun x : (ℝ × ℝ) × ℝ => x.2) (0,⟪bipyramid i,bipyramid j⟫)
        from analyticAt_snd) rfl
  obtain ⟨W,P,_,_,h⟩ := hm (fun _ => potential true) a Loc.stable_pos
  exact ⟨W 0,P 0,h.self_of_nhds.1⟩

def Y (u : Points 7) : Points 7 := fun i => pointChart (bipyramid i) (u i)
def H (b : Bool) (u : Points 7) := Energy (dot (potential b)) (Y u)

@[simp] theorem Y_zero : Y 0 = bipyramid := by
  ext i
  simp [Y,pointChart]

theorem Y_smooth (u : Points 7) (i : Fin 7) :
    ContDiffAt ℝ 2 (fun w => Y w i) u := by
  have hi : ContDiffAt ℝ 2 (fun w : Points 7 => w i) u := by fun_prop
  have hq := hi.norm_sq ℝ
  have hpos : 1+‖u i‖^2 ≠ 0 := by positivity
  exact ((contDiffAt_const.add hq).inv hpos).smul
    (((contDiffAt_const.sub hq).smul contDiffAt_const).add ((show ContDiffAt ℝ 2 (fun _ : Points 7 => (2:ℝ)) u from contDiffAt_const).smul hi))

set_option maxHeartbeats 600000 in
theorem H_smooth (b : Bool) : ContDiffAt ℝ 2 (H b) 0 := by
  change ContDiffAt ℝ 2 (fun w : Points 7 => ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j), potential b ⟪Y w i, Y w j⟫) 0
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j hj
  have ht := base_lt i j (Finset.mem_filter.mp hj).2
  have hg : ⟪Y 0 i,Y 0 j⟫ < 1 := by simpa only [Y_zero] using ht
  have ha : ContDiffAt ℝ 2 (potential b) ⟪Y 0 i,Y 0 j⟫ := (pot_analytic b hg).contDiffAt
  exact ha.comp 0 ((Y_smooth 0 i).inner ℝ (Y_smooth 0 j))

end Sphere.Proofs.M614Work
