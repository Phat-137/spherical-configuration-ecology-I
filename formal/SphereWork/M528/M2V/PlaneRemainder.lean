import SphereWork.M528.M2V.ComposeBound
import SphereWork.M528.M1UniformTaylor
import SphereWork.M528.M527.SlackChart
import SphereWork.M528.M527.Comparison
import SphereWork.M528.M527.Assembly
import SphereWork.M528.M527.PlaneJets
import SphereWork.M528.M2Analytic
import SphereWork.M528.M2WindowBase

/-!
# The plane Taylor remainder as a function of two coordinates

This file defines the explicit Taylor remainder of the gap energy on the
facet plane `u ↦ facetPoint u.1 u.2` and records its uniform quartic bound,
analyticity and fourth-derivative bound.
-/

set_option maxHeartbeats 3000000

noncomputable section
open scoped Topology BigOperators Filter
open Filter Set

namespace Sphere.Proofs.M528Work.M2V

open Sphere Sphere.Tasks
open Sphere.Proofs.M527Work

private abbrev V2 := ℝ × ℝ

/-- Analyticity of `gapSquare`. -/
lemma analyticAt_gapSquare (z : Vec 3) :
    AnalyticAt ℝ (fun z : Vec 3 => gapSquare z) z := by
  unfold gapSquare
  have h := Finset.analyticAt_sum (f := fun i : Fin 3 => fun z : Vec 3 => (fun w : Vec 3 => w i) z ^ 2)
    Finset.univ (fun i hi => by
      have hlin : AnalyticAt ℝ (fun w : Vec 3 => w i) z :=
        (ContinuousLinearMap.proj (R := ℝ) i).analyticAt z
      exact hlin.pow 2)
  rw [show (∑ i : Fin 3, fun z : Vec 3 => z i ^ 2) =
      (fun z : Vec 3 => ∑ i : Fin 3, z i ^ 2) by
    funext z; rw [Finset.sum_apply]] at h
  exact h

/-- Analyticity of `gapProduct`. -/
lemma analyticAt_gapProduct (z : Vec 3) :
    AnalyticAt ℝ (fun z : Vec 3 => gapProduct z) z := by
  unfold gapProduct
  have h := Finset.analyticAt_prod (f := fun i : Fin 3 => fun z : Vec 3 => z i)
    Finset.univ (fun i hi => (ContinuousLinearMap.proj (R := ℝ) i).analyticAt z)
  rw [show (∏ i : Fin 3, fun z : Vec 3 => z i) =
      (fun z : Vec 3 => ∏ i : Fin 3, z i) by
    funext z; rw [Finset.prod_apply]] at h
  exact h

/-- The facet-plane parametrization `u ↦ facetPoint u.1 u.2` as a continuous
linear map. -/
def planeCoordCLM : V2 →L[ℝ] Vec 3 :=
  (ContinuousLinearMap.snd ℝ ℝ (Vec 3)).comp
    (facetLift.comp ((0 : V2 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ V2)))

lemma planeCoordCLM_apply (u : V2) :
    planeCoordCLM u = facetPoint u.1 u.2 := by
  simp [planeCoordCLM, facetLift_apply]

/-- The norm of the plane embedding is at most `2`. -/
lemma norm_planeCoordCLM_apply (u : V2) : ‖planeCoordCLM u‖ ≤ 2 * ‖u‖ := by
  rw [planeCoordCLM_apply]
  have hcoord : ∀ i : Fin 3, |facetPoint u.1 u.2 i| ≤ 2 * ‖u‖ := by
    intro i
    fin_cases i
    · change |-u.1 - u.2| ≤ 2 * ‖u‖
      have h1 : |u.1| ≤ ‖u‖ := by
        rw [Prod.norm_def, Real.norm_eq_abs]
        exact le_trans (le_max_left _ _) (le_refl _)
      have h2 : |u.2| ≤ ‖u‖ := by
        rw [Prod.norm_def, Real.norm_eq_abs]
        exact le_trans (le_max_right _ _) (le_refl _)
      have h : |-u.1 - u.2| ≤ |u.1| + |u.2| := by
        have h' := abs_add_le (-u.1) (-u.2)
        simpa [sub_eq_add_neg, abs_neg] using h'
      linarith
    · change |u.1| ≤ 2 * ‖u‖
      have h1 : |u.1| ≤ ‖u‖ := by
        rw [Prod.norm_def, Real.norm_eq_abs]
        exact le_trans (le_max_left _ _) (le_refl _)
      nlinarith [norm_nonneg u]
    · change |u.2| ≤ 2 * ‖u‖
      have h2 : |u.2| ≤ ‖u‖ := by
        rw [Prod.norm_def, Real.norm_eq_abs]
        exact le_trans (le_max_right _ _) (le_refl _)
      nlinarith [norm_nonneg u]
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  exact hcoord i

/-- The plane embedding as a continuous linear map has norm at most `2`. -/
lemma norm_planeCoordCLM_le : ‖planeCoordCLM‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound planeCoordCLM (by norm_num) ?_
  intro u
  simpa [mul_comm] using norm_planeCoordCLM_apply u

/-- The explicit quadratic-cubic Taylor polynomial on the facet plane. -/
def planeQ (s m : ℝ) (u : V2) : ℝ :=
  sevenCoef 2 s m / 6 * Sphere.Proofs.M526Work.gapSquare (planeCoordCLM u) +
    sevenCoef 3 s m / 2 * Sphere.Proofs.M526Work.gapProduct (planeCoordCLM u)

/-- The remainder of the gap-energy Taylor expansion at the center. -/
def planeR (s m : ℝ) (u : V2) : ℝ :=
  Sphere.Proofs.M526Work.reducedEnergy s (m, planeCoordCLM u) -
    Sphere.Proofs.M526Work.reducedEnergy s (m, 0) - planeQ s m u

/-- Uniform quartic bound for the plane Taylor remainder. -/
lemma planeR_quartic (hM523 : M523) :
    ∃ r C0 : ℝ, 0 < r ∧ 0 ≤ C0 ∧
      ∀ (s m : ℝ) (u : V2), |s - sevenThreshold| < r → |m - codeM| < r → ‖u‖ < r →
        0 < m → m < 1 / 4 → |planeR s m u| ≤ C0 * ‖u‖ ^ 4 := by
  obtain ⟨rT, CT, hrT, hCT, hT⟩ :=
    trueEnergyTaylor_joint (sevenThreshold_ne_zero hM523)
  refine ⟨min (rT / 4) 1, CT, lt_min (div_pos hrT (by norm_num)) one_pos, hCT, ?_⟩
  intro s m u hs hm hu hm0 hmq
  have hrpos : 0 < min (rT / 4) 1 := lt_min (div_pos hrT (by norm_num)) one_pos
  have hu_lt : ‖u‖ < rT / 4 := lt_of_lt_of_le hu (min_le_left _ _)
  have hs_lt : |s - sevenThreshold| < rT :=
    lt_of_lt_of_le hs (le_trans (min_le_left _ _) (by linarith [hrT]))
  have hm_lt : |m - codeM| < rT :=
    lt_of_lt_of_le hm (le_trans (min_le_left _ _) (by linarith [hrT]))
  have hz_norm : ‖planeCoordCLM u‖ < rT := by
    have h := norm_planeCoordCLM_apply u
    nlinarith [norm_nonneg u, hrT]
  have hsum : (∑ i, planeCoordCLM u i) = 0 := by
    rw [planeCoordCLM_apply]
    exact facetPoint_sum u.1 u.2
  have ht := hT s m (planeCoordCLM u) hs_lt hm_lt hz_norm hm0 hmq hsum
  have hE1 : Energy (dot (softExp s)) (gapPoints m (planeCoordCLM u)) =
      Sphere.Proofs.M526Work.reducedEnergy s (m, planeCoordCLM u) := by
    simpa [Sphere.Proofs.M526Work.reducedEnergy] using
      Sphere.Proofs.M526Work.gapEnergy_reduced (softExp s) m (planeCoordCLM u) hsum
  have hE0 : Energy (dot (softExp s)) (Sphere.Proofs.M526Work.center m) =
      Sphere.Proofs.M526Work.reducedEnergy s (m, 0) := by
    rw [Sphere.Proofs.M526Work.center_eq_gap_zero]
    have h0sum : (∑ i, (0 : Vec 3) i) = 0 := by simp
    simpa [Sphere.Proofs.M526Work.reducedEnergy] using
      Sphere.Proofs.M526Work.gapEnergy_reduced (softExp s) m (0 : Vec 3) h0sum
  have hR : |planeR s m u| ≤ CT * ‖planeCoordCLM u‖ ^ 4 / 24 := by
    unfold planeR planeQ
    rw [← hE1, ← hE0]
    convert ht using 2 <;> ring
  have hnormpow : ‖planeCoordCLM u‖ ^ 4 ≤ 16 * ‖u‖ ^ 4 := by
    have h := norm_planeCoordCLM_apply u
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h 4
    nlinarith [norm_nonneg u]
  have hC : CT * ‖planeCoordCLM u‖ ^ 4 / 24 ≤ CT * ‖u‖ ^ 4 := by
    have h16 : CT * ‖planeCoordCLM u‖ ^ 4 / 24 ≤ CT * (16 * ‖u‖ ^ 4) / 24 := by
      have := mul_le_mul_of_nonneg_left hnormpow hCT
      nlinarith
    have h24 : CT * (16 * ‖u‖ ^ 4) / 24 ≤ CT * ‖u‖ ^ 4 := by
      nlinarith [pow_nonneg (norm_nonneg u) 4, hCT]
    linarith
  exact le_trans hR hC


end Sphere.Proofs.M528Work.M2V
