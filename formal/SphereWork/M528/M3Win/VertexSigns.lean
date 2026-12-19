import SphereWork.M528.M3Win.WindowVertexContact

/-!
# Uniform vertex-curve first-variation signs

The minus curve is even by reflection, so its derivative vanishes uniformly.
The plus-curve negativity is reduced to a scalar hypothesis.
-/

set_option maxHeartbeats 1600000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set Finset

namespace Sphere.Proofs.M528Work.M3Win

open Sphere Sphere.Tasks Sphere.Work.M529
open Sphere.Proofs.M529Work.Geo Sphere.Proofs.M529Work.M3

/-- Vanishing of the first variation along the minus vertex curve, uniformly
on the window. -/
theorem firstVar_vertex_minus_window (hM523 : M523) {ρL ρU : ℝ} :
    ∃ δ0 > 0, ∀ δ, 0 < δ → δ < δ0 → ∀ ρ ∈ Set.Icc ρL ρU,
      firstVar (softExp (sevenThreshold + ρ * δ)) (vertexZ δ)
        (cvel (vCurveMinus δ)) = 0 := by
  have hs7pos : 0 < sevenThreshold := by
    have hlow : (3.6015637 : ℝ) < sevenThreshold :=
      Sphere.Proofs.M529Work.M3.internal_M523.1
    linarith
  obtain ⟨δdep, hδdeppos, hdep⟩ := eventually_nhdsGT_iff_exists.mp
    (Filter.eventually_all.mpr (fun i : Fin 3 =>
      Sphere.Proofs.M529Work.M2Types.eventually_vertex_depth_bounds i
        (w := vertexWidth) vertexWidth_lim))
  obtain ⟨δsym, hδsympos, hsym⟩ := eventually_nhdsGT_iff_exists.mp
    (rootParam_symmetric.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
  let Mρ : ℝ := max |ρL| |ρU| + 1
  have hMρpos : 0 < Mρ := by
    dsimp [Mρ]
    have h1 := le_max_left |ρL| |ρU|
    have h2 := abs_nonneg ρL
    linarith
  have hδdepev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < δdep :=
    nhdsWithin_le_nhds (Iio_mem_nhds hδdeppos)
  have hδsymev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < δsym :=
    nhdsWithin_le_nhds (Iio_mem_nhds hδsympos)
  have hsmallEv : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      δ < 1 / 4 - codeM ∧ δ < 1 / (2 * Mρ) := by
    have h1 : (0 : ℝ) < 1 / 4 - codeM := by linarith [Sphere.Proofs.M526Work.codeM_quarter]
    have h2 : (0 : ℝ) < 1 / (2 * Mρ) := by positivity
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h1),
      nhdsWithin_le_nhds (Iio_mem_nhds h2)] with δ hδ1 hδ2
    exact ⟨hδ1, hδ2⟩
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ ρ ∈ Set.Icc ρL ρU,
        firstVar (softExp (sevenThreshold + ρ * δ)) (vertexZ δ)
          (cvel (vCurveMinus δ)) = 0 := by
    filter_upwards [self_mem_nhdsWithin, hδdepev, hδsymev, hsmallEv]
      with δ hδpos hδdep' hδsym' hsmall
    intro ρ hρ
    have hδpos' : 0 < δ := hδpos
    have hMlt : codeM + δ < 1 / 4 := by linarith [hsmall.1]
    have hM0 : 0 < codeM + δ := by linarith [Sphere.Proofs.M526Work.codeM_pos, hδpos']
    have hdepδ := hdep δ hδpos' hδdep'
    have hsymδ := hsym δ hδpos' hδsym'
    have hρabs : |ρ| ≤ Mρ := by
      have h1 : |ρ| ≤ max |ρL| |ρU| := by
        rw [abs_le]; constructor
        · have := neg_abs_le ρL; have hle := le_max_left |ρL| |ρU|; have := hρ.1; linarith
        · have := le_abs_self ρU; have hle := le_max_right |ρL| |ρU|; have := hρ.2; linarith
      dsimp [Mρ]; linarith
    have hprod_lt : Mρ * δ < 1 / 2 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Mρ)).mp hsmall.2
      nlinarith
    have hsabs : |ρ * δ| < 1 := by
      have h1 : |ρ| * δ ≤ Mρ * δ := mul_le_mul_of_nonneg_right hρabs hδpos'.le
      rw [abs_mul, abs_of_pos hδpos']
      nlinarith
    have hgt : (1 : ℝ) < sevenThreshold := by
      have hlow2 : (3.6015637 : ℝ) < sevenThreshold :=
        Sphere.Proofs.M529Work.M3.internal_M523.1
      linarith
    have hs0 : 0 < sevenThreshold + ρ * δ := by
      have hlow := (abs_lt.mp hsabs).1
      linarith
    set s : ℝ := sevenThreshold + ρ * δ
    let H : ℝ → ℝ := fun t => facetEnergy s (rootParam δ + t • minusDir)
    have henergy : ∀ t : ℝ,
        Energy (dot (softExp s)) (vCurveMinus δ t) = H t := by
      intro t
      have hroot : rootParam δ = (δ, vertexWidth δ, vertexWidth δ) := hsymδ
      let w := vertexWidth δ
      have hpt : rootParam δ + t • minusDir = (δ, (w + t, w - t)) := by
        rw [hroot]
        apply Prod.ext
        · simp [minusDir]
        · apply Prod.ext <;> simp [minusDir, w] <;> ring
      have harg : vCurveMinus δ t = gapPoints (codeM + δ) (facetPoint (w + t) (w - t)) := by
        unfold vCurveMinus
        congr 1
        rw [show vertexGaps δ = facetPoint w w from rfl, facetPoint_minus_line]
      dsimp [H]
      rw [harg, hpt, facetEnergy_eq_gap_local]
    have hcomp : ∀ i : Fin 7,
        HasDerivAt (fun t : ℝ => vCurveMinus δ t i) (cvel (vCurveMinus δ) i) 0 := by
      intro i
      have h := vCurve_component_hasDerivAt δ hδpos' hMlt hdepδ gapDirMinus i
      change HasDerivAt (fun t : ℝ => gapPoints (codeM + δ) (vertexGaps δ + t • gapDirMinus) i)
        (cvel (fun t : ℝ => gapPoints (codeM + δ) (vertexGaps δ + t • gapDirMinus)) i) 0
      exact h
    have hderEnergy := hasDerivAt_energy_curve_of_hasDerivAt (s := s) hs0 hcomp
    have h0eq : vCurveMinus δ 0 = vertexZ δ := by
      unfold vCurveMinus
      rw [zero_smul, add_zero]
      exact (vertexZ_eq_gapPoints δ).symm
    have hderEnergy' : HasDerivAt (fun t : ℝ => Energy (dot (softExp s)) (vCurveMinus δ t))
        (firstVar (softExp s) (vertexZ δ) (cvel (vCurveMinus δ))) 0 := by
      simpa [h0eq] using hderEnergy
    have hderH : HasDerivAt H (firstVar (softExp s) (vertexZ δ) (cvel (vCurveMinus δ))) 0 :=
      hderEnergy'.congr_of_eventuallyEq (Eventually.of_forall fun t => (henergy t).symm)
    -- evenness
    have heven : ∀ t : ℝ, H (-t) = H t := by
      intro t
      have hroot := hsymδ
      have hpt : rootParam δ + (-t) • minusDir =
          reflectFacet (rootParam δ + t • minusDir) := by
        rw [hroot]
        have hreflect : reflectFacet ((δ, (vertexWidth δ, vertexWidth δ)) + t • minusDir) =
            (((δ, (vertexWidth δ, vertexWidth δ)) + t • minusDir).1,
              (((δ, (vertexWidth δ, vertexWidth δ)) + t • minusDir).2.2,
               ((δ, (vertexWidth δ, vertexWidth δ)) + t • minusDir).2.1)) := rfl
        rw [hreflect]
        apply Prod.ext
        · simp [minusDir]
        · apply Prod.ext <;> simp [minusDir] <;> ring
      dsimp [H]
      rw [hpt, facetEnergy_reflect]
    have hderNeg : HasDerivAt (fun t : ℝ => H (-t))
        (-(firstVar (softExp s) (vertexZ δ) (cvel (vCurveMinus δ)))) 0 := by
      have hneg : HasDerivAt (fun t : ℝ => -t) (-1) 0 := by
        have h := ((hasDerivAt_id (0 : ℝ))).const_mul (-1)
        simpa [id] using h
      have h := hderH.comp (0 : ℝ) hneg
      simpa [Function.comp_def] using h
    have heqfun : (fun t : ℝ => H (-t)) = H := funext heven
    rw [heqfun] at hderNeg
    have huniq := hderH.unique hderNeg
    linarith
  exact eventually_nhdsGT_iff_exists.mp hev

end Sphere.Proofs.M528Work.M3Win
