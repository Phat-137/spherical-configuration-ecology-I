import SphereWork.M528.M2V.PlaneRemainder
import SphereWork.M528.M2V.ComposeBound
import SphereWork.M528.M2V.QuarticDerivBound
import Mathlib.Analysis.Analytic.Composition

/-!
# Joint analyticity of the plane Taylor remainder

This file treats `(s,m,u) ↦ planeR s m u` as a four-variable analytic
function near `(sevenThreshold, codeM, 0)` and derives uniform fourth
derivative bounds for its two-variable slices.
-/

set_option maxHeartbeats 4000000

noncomputable section
open scoped Topology BigOperators Filter
open Filter Set

namespace Sphere.Proofs.M528Work.M2V

open Sphere Sphere.Tasks
open Sphere.Proofs.M527Work

abbrev V2 := ℝ × ℝ
abbrev Q4 := ℝ × (ℝ × V2)

private def embedQ4Q3 : Q4 →L[ℝ] Sphere.Proofs.M528Work.Q3 :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × V2)).prod
    (facetLift.comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × V2)))

private def embedQ4Q3Zero : Q4 →L[ℝ] Sphere.Proofs.M528Work.Q3 :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × V2)).prod
    (((ContinuousLinearMap.fst ℝ ℝ V2).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × V2))).prod
      (0 : Q4 →L[ℝ] Vec 3))

private def projQ4P2 : Q4 →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × V2)).prod
    ((ContinuousLinearMap.fst ℝ ℝ V2).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × V2)))

private def projQ4V2 : Q4 →L[ℝ] V2 :=
  (ContinuousLinearMap.snd ℝ ℝ V2).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × V2))

def jointR (q : Q4) : ℝ := planeR q.1 q.2.1 q.2.2

private lemma embedQ4Q3_apply (s m : ℝ) (u : V2) :
    embedQ4Q3 (s, m, u) = (s, (m, facetPoint u.1 u.2)) := by
  ext <;> simp [embedQ4Q3, facetLift_apply]

private lemma embedQ4Q3Zero_apply (s m : ℝ) (u : V2) :
    embedQ4Q3Zero (s, m, u) = (s, (m, 0)) := by
  ext <;> simp [embedQ4Q3Zero]

private lemma projQ4P2_apply (s m : ℝ) (u : V2) :
    projQ4P2 (s, m, u) = (s, m) := by
  ext <;> simp [projQ4P2]

private lemma projQ4V2_apply (s m : ℝ) (u : V2) :
    projQ4V2 (s, m, u) = u := by
  simp [projQ4V2]

private lemma analyticAt_gapSquare526 (z : Vec 3) :
    AnalyticAt ℝ (fun z : Vec 3 => Sphere.Proofs.M526Work.gapSquare z) z := by
  unfold Sphere.Proofs.M526Work.gapSquare
  have h := Finset.analyticAt_sum (f := fun i : Fin 3 => fun z : Vec 3 => (fun w : Vec 3 => w i) z ^ 2)
    Finset.univ (fun i hi => by
      have hlin : AnalyticAt ℝ (fun w : Vec 3 => w i) z :=
        (ContinuousLinearMap.proj (R := ℝ) i).analyticAt z
      exact hlin.pow 2)
  rw [show (∑ i : Fin 3, fun z : Vec 3 => z i ^ 2) =
      (fun z : Vec 3 => ∑ i : Fin 3, z i ^ 2) by
    funext z; rw [Finset.sum_apply]] at h
  exact h

private lemma analyticAt_gapProduct526 (z : Vec 3) :
    AnalyticAt ℝ (fun z : Vec 3 => Sphere.Proofs.M526Work.gapProduct z) z := by
  unfold Sphere.Proofs.M526Work.gapProduct
  have h := Finset.analyticAt_prod (f := fun i : Fin 3 => fun z : Vec 3 => z i)
    Finset.univ (fun i hi => (ContinuousLinearMap.proj (R := ℝ) i).analyticAt z)
  rw [show (∏ i : Fin 3, fun z : Vec 3 => z i) =
      (fun z : Vec 3 => ∏ i : Fin 3, z i) by
    funext z; rw [Finset.prod_apply]] at h
  exact h

lemma jointR_analytic (hM523 : M523) :
    AnalyticAt ℝ jointR (sevenThreshold, codeM, (0 : V2)) := by
  let q0 : Q4 := (sevenThreshold, codeM, (0 : V2))
  have hs7 : sevenThreshold ≠ 0 := sevenThreshold_ne_zero hM523
  have hred : AnalyticAt ℝ (fun q : Sphere.Proofs.M528Work.Q3 =>
      Sphere.Proofs.M526Work.reducedEnergy q.1 (q.2.1, q.2.2))
      (sevenThreshold, codeM, (0 : Vec 3)) :=
    Sphere.Proofs.M528Work.reducedEnergy_analytic_joint hs7 codeM_pos codeM_quarter
  have hq3 : embedQ4Q3 q0 = (sevenThreshold, codeM, (0 : Vec 3)) := by
    simp [q0, embedQ4Q3_apply, facetPoint]
  have h1 : AnalyticAt ℝ (fun q : Q4 =>
      Sphere.Proofs.M526Work.reducedEnergy q.1 (q.2.1, facetPoint q.2.2.1 q.2.2.2)) q0 := by
    have h := hred.comp_of_eq (embedQ4Q3.analyticAt q0) hq3
    have hfun : (fun q : Q4 =>
        Sphere.Proofs.M526Work.reducedEnergy q.1 (q.2.1, facetPoint q.2.2.1 q.2.2.2)) =
        (fun q : Sphere.Proofs.M528Work.Q3 =>
          Sphere.Proofs.M526Work.reducedEnergy q.1 (q.2.1, q.2.2)) ∘ embedQ4Q3 := by
      funext q
      rcases q with ⟨s, m, u⟩
      simp [embedQ4Q3_apply]
    rw [hfun]
    exact h
  have hq3z : embedQ4Q3Zero q0 = (sevenThreshold, codeM, (0 : Vec 3)) := by
    simp [q0, embedQ4Q3Zero_apply]
  have h2 : AnalyticAt ℝ (fun q : Q4 =>
      Sphere.Proofs.M526Work.reducedEnergy q.1 (q.2.1, (0 : Vec 3))) q0 := by
    have h := hred.comp_of_eq (embedQ4Q3Zero.analyticAt q0) hq3z
    have hfun : (fun q : Q4 =>
        Sphere.Proofs.M526Work.reducedEnergy q.1 (q.2.1, (0 : Vec 3))) =
        (fun q : Sphere.Proofs.M528Work.Q3 =>
          Sphere.Proofs.M526Work.reducedEnergy q.1 (q.2.1, q.2.2)) ∘ embedQ4Q3Zero := by
      funext q
      rcases q with ⟨s, m, u⟩
      simp [embedQ4Q3Zero_apply]
    rw [hfun]
    exact h
  have hc2 : AnalyticAt ℝ (fun q : Q4 => sevenCoef 2 q.1 q.2.1) q0 := by
    have h := (Sphere.Proofs.M528Work.sevenCoef_joint_analytic 2 hs7).comp_of_eq
      (projQ4P2.analyticAt q0) (by simp [q0, projQ4P2_apply])
    have hfun : (fun q : Q4 => sevenCoef 2 q.1 q.2.1) =
        (fun p : ℝ × ℝ => sevenCoef 2 p.1 p.2) ∘ projQ4P2 := by
      funext q
      rcases q with ⟨s, m, u⟩
      simp [projQ4P2_apply]
    rw [hfun]
    exact h
  have hc3 : AnalyticAt ℝ (fun q : Q4 => sevenCoef 3 q.1 q.2.1) q0 := by
    have h := (Sphere.Proofs.M528Work.sevenCoef_joint_analytic 3 hs7).comp_of_eq
      (projQ4P2.analyticAt q0) (by simp [q0, projQ4P2_apply])
    have hfun : (fun q : Q4 => sevenCoef 3 q.1 q.2.1) =
        (fun p : ℝ × ℝ => sevenCoef 3 p.1 p.2) ∘ projQ4P2 := by
      funext q
      rcases q with ⟨s, m, u⟩
      simp [projQ4P2_apply]
    rw [hfun]
    exact h
  have hlinV : AnalyticAt ℝ (fun q : Q4 => planeCoordCLM (projQ4V2 q)) q0 :=
    (planeCoordCLM.comp projQ4V2).analyticAt q0
  have hsq : AnalyticAt ℝ (fun q : Q4 =>
      Sphere.Proofs.M526Work.gapSquare (planeCoordCLM (projQ4V2 q))) q0 := by
    have h := (analyticAt_gapSquare526 (planeCoordCLM (projQ4V2 q0))).comp_of_eq hlinV rfl
    simpa [Function.comp_def] using h
  have hpr : AnalyticAt ℝ (fun q : Q4 =>
      Sphere.Proofs.M526Work.gapProduct (planeCoordCLM (projQ4V2 q))) q0 := by
    have h := (analyticAt_gapProduct526 (planeCoordCLM (projQ4V2 q0))).comp_of_eq hlinV rfl
    simpa [Function.comp_def] using h
  have hQ : AnalyticAt ℝ (fun q : Q4 => planeQ q.1 q.2.1 q.2.2) q0 := by
    have hc2div : AnalyticAt ℝ (fun q : Q4 => sevenCoef 2 q.1 q.2.1 / 6) q0 :=
      hc2.div_const (c := (6 : ℝ))
    have hc3div : AnalyticAt ℝ (fun q : Q4 => sevenCoef 3 q.1 q.2.1 / 2) q0 :=
      hc3.div_const (c := (2 : ℝ))
    have h := (hc2div.mul hsq).add (hc3div.mul hpr)
    have hfun : (fun q : Q4 => planeQ q.1 q.2.1 q.2.2) =
        fun q : Q4 =>
          (sevenCoef 2 q.1 q.2.1 / 6) *
              Sphere.Proofs.M526Work.gapSquare (planeCoordCLM (projQ4V2 q)) +
            (sevenCoef 3 q.1 q.2.1 / 2) *
              Sphere.Proofs.M526Work.gapProduct (planeCoordCLM (projQ4V2 q)) := by
      funext q
      rcases q with ⟨s, m, u⟩
      simp [planeQ, projQ4V2_apply]
    rw [hfun]
    exact h
  have hmain : AnalyticAt ℝ
      ((fun q : Q4 => Sphere.Proofs.M526Work.reducedEnergy q.1 (q.2.1, facetPoint q.2.2.1 q.2.2.2)) -
       (fun q : Q4 => Sphere.Proofs.M526Work.reducedEnergy q.1 (q.2.1, (0 : Vec 3))) -
       (fun q : Q4 => planeQ q.1 q.2.1 q.2.2)) q0 :=
    (h1.sub h2).sub hQ
  have hfun : jointR = (fun q : Q4 =>
      Sphere.Proofs.M526Work.reducedEnergy q.1 (q.2.1, facetPoint q.2.2.1 q.2.2.2) -
        Sphere.Proofs.M526Work.reducedEnergy q.1 (q.2.1, (0 : Vec 3)) -
        planeQ q.1 q.2.1 q.2.2) := by
    funext q
    rcases q with ⟨s, m, u⟩
    simp [jointR, planeR, planeCoordCLM_apply]
  rw [hfun]
  exact hmain

end Sphere.Proofs.M528Work.M2V
