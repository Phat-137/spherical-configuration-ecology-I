import SphereWork.M528.CPV.VertexRegimeCopy
import SphereWork.M528.M527.Cap

/-!
# Vertex-regime rigidity for arbitrary vertex index, and the capMin corollary
-/

set_option maxHeartbeats 1200000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M5D5

open Sphere Sphere.Tasks
open Sphere.Proofs.M527Work
open Sphere.Proofs.M528Work.M3Inv
open Sphere.Proofs.M528Work.M3Win

lemma vertex_regime_eq
    (hM523 : M523) (hM524 : M524) :
    ∃ ε0 > 0, ∃ δ0 > 0, ∀ δ, 0 < δ → δ < δ0 →
      ∀ s ∈ Set.Icc (sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ)
          (sevenThreshold + (sevenRho0 hM523 hM524 + 1) * δ),
      ∀ z : Vec 3, (∑ i, z i) = 0 →
        (∃ i : Fin 3, ‖δ⁻¹ • z - idealVertex sevenL i‖ < ε0) →
        MaxLe (gapPoints (codeM + δ) z) (codeM + δ) →
        Energy (dot (softExp s)) (gapPoints (codeM + δ) z) ≤
          Energy (dot (softExp s))
            (gapLine (codeM + δ) (-(vertexWidth δ))) →
        shape (gapPoints (codeM + δ) z) =
          shape (gapLine (codeM + δ) (-(vertexWidth δ))) := by
  obtain ⟨ε0, hε0, δ0, hδ0, hmain⟩ := vertex_regime_i0 hM523 hM524
  refine ⟨ε0, hε0, δ0, hδ0, fun δ hδ hδlt s hs z hzsum hreg hmax henergy => ?_⟩
  obtain ⟨i, hi⟩ := hreg
  fin_cases i
  · exact hmain δ hδ hδlt s hs z hzsum hi hmax henergy
  · -- i = 1
    have hsum1 : (∑ j, cycleGap z j) = 0 := cycleGap_sum z hzsum
    have hshape1 : shape (gapPoints (codeM + δ) (cycleGap z)) =
        shape (gapPoints (codeM + δ) z) := shape_gap_cycle (codeM + δ) z hzsum
    have hreg1 : ‖δ⁻¹ • cycleGap z - idealVertex sevenL 0‖ < ε0 := by
      have hsc : δ⁻¹ • cycleGap z = cycleGap (δ⁻¹ • z) :=
        (cycleGap_scale δ⁻¹ z).symm
      rw [hsc]
      have hdist := cycleGap_dist_le (δ⁻¹ • z) (idealVertex sevenL 1)
      rw [cycleGap_ideal_one] at hdist
      exact lt_of_le_of_lt hdist (by simpa [idealVertex] using hi)
    have hmax1 : MaxLe (gapPoints (codeM + δ) (cycleGap z)) (codeM + δ) :=
      maxLe_of_shape hshape1 hmax
    have henergy1 : Energy (dot (softExp s)) (gapPoints (codeM + δ) (cycleGap z)) ≤
        Energy (dot (softExp s)) (gapLine (codeM + δ) (-(vertexWidth δ))) := by
      rw [energy_eq_of_shape hshape1 (softExp s)]
      exact henergy
    have h := hmain δ hδ hδlt s hs (cycleGap z) hsum1 hreg1 hmax1 henergy1
    rwa [hshape1] at h
  · -- i = 2
    have hsum1 : (∑ j, cycleGap z j) = 0 := cycleGap_sum z hzsum
    have hsum2 : (∑ j, cycleGap (cycleGap z) j) = 0 := cycleGap_sum (cycleGap z) hsum1
    have hshape1 : shape (gapPoints (codeM + δ) (cycleGap z)) =
        shape (gapPoints (codeM + δ) z) := shape_gap_cycle (codeM + δ) z hzsum
    have hshape2 : shape (gapPoints (codeM + δ) (cycleGap (cycleGap z))) =
        shape (gapPoints (codeM + δ) z) := by
      have h2 := shape_gap_cycle (codeM + δ) (cycleGap z) hsum1
      exact h2.trans hshape1
    have hreg2 : ‖δ⁻¹ • cycleGap (cycleGap z) - idealVertex sevenL 0‖ < ε0 := by
      have hsc1 : δ⁻¹ • cycleGap z = cycleGap (δ⁻¹ • z) := (cycleGap_scale δ⁻¹ z).symm
      have hsc2 : δ⁻¹ • cycleGap (cycleGap z) =
          cycleGap (cycleGap (δ⁻¹ • z)) := by
        rw [← cycleGap_scale δ⁻¹ (cycleGap z), hsc1]
      rw [hsc2]
      have hdist1 := cycleGap_dist_le (cycleGap (δ⁻¹ • z))
        (cycleGap (idealVertex sevenL 2))
      have hdist2 := cycleGap_dist_le (δ⁻¹ • z) (idealVertex sevenL 2)
      have hideq : cycleGap (cycleGap (idealVertex sevenL 2)) = idealVertex sevenL 0 :=
        cycleGap_ideal_two sevenL
      -- hdist1: ‖cycleGap (cycleGap x) − cycleGap (cycleGap (idealVertex 2))‖ ≤ ...
      have hdist1' : ‖cycleGap (cycleGap (δ⁻¹ • z)) - idealVertex sevenL 0‖ ≤
          ‖cycleGap (δ⁻¹ • z) - cycleGap (idealVertex sevenL 2)‖ := by
        have := hdist1
        rw [hideq] at this
        exact this
      refine lt_of_le_of_lt (le_trans hdist1' hdist2) ?_
      simpa [idealVertex] using hi
    have hmax2 : MaxLe (gapPoints (codeM + δ) (cycleGap (cycleGap z))) (codeM + δ) :=
      maxLe_of_shape hshape2 hmax
    have henergy2 : Energy (dot (softExp s)) (gapPoints (codeM + δ) (cycleGap (cycleGap z))) ≤
        Energy (dot (softExp s)) (gapLine (codeM + δ) (-(vertexWidth δ))) := by
      rw [energy_eq_of_shape hshape2 (softExp s)]
      exact henergy
    have h := hmain δ hδ hδlt s hs (cycleGap (cycleGap z)) hsum2 hreg2 hmax2 henergy2
    rwa [hshape2] at h

/-- Any cap-minimizer whose gap parameter lies in the vertex regime is shape-equal
to the mirror vertex. -/
theorem capMin_vertex_regime_eq
    (hM523 : M523) (hM524 : M524) :
    ∃ ε0 > 0, ∃ δ0 > 0, ∀ δ, 0 < δ → δ < δ0 →
      ∀ s ∈ Set.Icc (sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ)
          (sevenThreshold + (sevenRho0 hM523 hM524 + 1) * δ),
      ∀ X : Points 7, capMin (softExp s) (codeM + δ) X →
        ∀ z : Vec 3, (∑ i, z i) = 0 →
          shape X = shape (gapPoints (codeM + δ) z) →
          (∃ i : Fin 3, ‖δ⁻¹ • z - idealVertex sevenL i‖ < ε0) →
          shape X = shape (gapLine (codeM + δ) (-(vertexWidth δ))) := by
  obtain ⟨ε0, hε0, δ0, hδ0, hgen⟩ := vertex_regime_eq hM523 hM524
  have hcapEv : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Configuration (gapLine (codeM + δ) (-(vertexWidth δ))) ∧
        MaxLe (gapLine (codeM + δ) (-(vertexWidth δ))) (codeM + δ) := by
    filter_upwards [vertex_true_cap] with δ hδ
    simpa [vertexGaps_line] using hδ
  obtain ⟨δ1, hδ1, hδ1'⟩ := eventually_nhdsGT_iff_exists.mp hcapEv
  refine ⟨ε0, hε0, min δ0 δ1, lt_min hδ0 hδ1, fun δ hδ hδlt s hs X hX z hzsum hshape hreg => ?_⟩
  have hδ0' : δ < δ0 := lt_of_lt_of_le hδlt (min_le_left _ _)
  have hδ1'' : δ < δ1 := lt_of_lt_of_le hδlt (min_le_right _ _)
  obtain ⟨hZcfg, hZmax⟩ := hδ1' δ hδ hδ1''
  have hmaxX : MaxLe X (codeM + δ) := hX.2.1
  have hmaxZ : MaxLe (gapPoints (codeM + δ) z) (codeM + δ) :=
    maxLe_of_shape hshape.symm hmaxX
  have hEnX : Energy (dot (softExp s)) X ≤
      Energy (dot (softExp s)) (gapLine (codeM + δ) (-(vertexWidth δ))) :=
    hX.2.2 _ hZcfg hZmax
  have hEnZ : Energy (dot (softExp s)) (gapPoints (codeM + δ) z) ≤
      Energy (dot (softExp s)) (gapLine (codeM + δ) (-(vertexWidth δ))) := by
    rw [← energy_eq_of_shape hshape (softExp s)]
    exact hEnX
  have h := hgen δ hδ hδ0' s hs z hzsum hreg hmaxZ hEnZ
  exact hshape.trans h

end Sphere.Proofs.M528Work.M5D5
