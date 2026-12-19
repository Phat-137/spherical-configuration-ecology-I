import SphereWork.M528.Finish.WindowSigns
import SphereWork.M528.M3Win.WindowCenterContact
import SphereWork.M528.M3Win.WindowVertexContact
import SphereWork.M528.M3Win.VertexSigns
import SphereWork.M528.M3Win.VertexPlusSign
import SphereWork.M528.M2CriticalWindow
import SphereWork.M528.M526.LowerSlopes

/-!
# Uniform positive-contact packages on the moving critical window

For the critical window `s = sevenThreshold + ρ δ` with
`ρ ∈ [ρL, ρU] ⊆ [sevenRho0 - 1, sevenRho0 + 1]`, both the centre and the
vertex configuration have positive contact multipliers uniformly in `δ`.
-/

set_option maxHeartbeats 3200000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.Finish

open Sphere Sphere.Tasks
open Sphere.Proofs.M528Work
open Sphere.Proofs.M528Work.M3Win
open Sphere.Work.M529
open Sphere.Proofs.M529Work.Geo
open Sphere.Proofs.M529Work.M3

/-- At the right endpoint `ρ0 + 1` of the window, the plus-curve limit is negative. -/
lemma plus_limit_neg_at_rho0_add_one (h523 : M523) (h524 : M524) :
    sevenL * (2 * (sevenK + (sevenRho0 h523 h524 + 1) * sevenAs) -
      3 * sevenL * sevenCoef 3 sevenThreshold codeM) < 0 := by
  have hρ0eq : sevenK + sevenRho0 h523 h524 * sevenAs =
      sevenL * sevenCoef 3 sevenThreshold codeM := by
    have h := sevenRho0_spec h523 h524
    unfold sevenXi at h
    unfold sevenK
    linarith
  have hApos : 0 < sevenAs := sevenAs_pos h523
  have hLpos : 0 < sevenL := Sphere.Proofs.M526Work.sevenL_pos
  have hkey : 2 * sevenAs < sevenL * sevenCoef 3 sevenThreshold codeM :=
    two_sevenAs_lt_sevenL_B0 h523
  have hinner : 2 * (sevenK + (sevenRho0 h523 h524 + 1) * sevenAs) -
      3 * sevenL * sevenCoef 3 sevenThreshold codeM =
      2 * sevenAs - sevenL * sevenCoef 3 sevenThreshold codeM := by
    linarith
  rw [hinner]
  nlinarith

/-- Uniform negativity of the plus vertex-curve first variation on the window. -/
lemma firstVar_vertex_plus_window (h523 : M523) (h524 : M524) {ρL ρU : ℝ}
    (hρU : ρU ≤ sevenRho0 h523 h524 + 1) :
    ∃ δ0 > 0, ∀ δ, 0 < δ → δ < δ0 → ∀ ρ ∈ Set.Icc ρL ρU,
      firstVar (softExp (sevenThreshold + ρ * δ)) (vertexZ δ)
        (cvel (vCurvePlus δ)) < 0 := by
  by_contra hbad
  rw [← M3Win.eventually_nhdsGT_iff_exists] at hbad
  rw [Filter.not_eventually] at hbad
  have hfreq : ∃ᶠ δ in 𝓝[>] (0 : ℝ), ∃ ρ ∈ Set.Icc ρL ρU,
      0 ≤ firstVar (softExp (sevenThreshold + ρ * δ)) (vertexZ δ)
        (cvel (vCurvePlus δ)) := by
    refine hbad.mono fun δ h => ?_
    push_neg at h
    obtain ⟨ρ, hρ, hnon⟩ := h
    exact ⟨ρ, hρ, hnon⟩
  obtain ⟨δs, hδtend, hseq⟩ := Filter.exists_seq_forall_of_frequently hfreq
  have hρex : ∀ n, ∃ ρ ∈ Set.Icc ρL ρU,
      0 ≤ firstVar (softExp (sevenThreshold + ρ * δs n)) (vertexZ (δs n))
        (cvel (vCurvePlus (δs n))) := fun n => by
    simpa only [exists_prop] using hseq n
  choose ρs hρsmem hgen using hρex
  obtain ⟨ρ, hρI, ψ, hψ, hρlim0⟩ := isCompact_Icc.tendsto_subseq hρsmem
  have hρlim : Tendsto (fun n => ρs (ψ n)) atTop (𝓝 ρ) := hρlim0
  have hδlim : Tendsto (fun n => δs (ψ n)) atTop (𝓝[>] (0 : ℝ)) :=
    hδtend.comp hψ.tendsto_atTop
  have hlim := M3Win.firstVar_plus_scaled_seq h523 hρlim hδlim
  have hρle : ρ ≤ sevenRho0 h523 h524 + 1 := le_trans hρI.2 hρU
  have hlimneg : sevenL * (2 * (sevenK + ρ * sevenAs) -
      3 * sevenL * sevenCoef 3 sevenThreshold codeM) < 0 := by
    have hApos : 0 < sevenAs := sevenAs_pos h523
    have hLpos : 0 < sevenL := Sphere.Proofs.M526Work.sevenL_pos
    have hcomp : 2 * (sevenK + ρ * sevenAs) - 3 * sevenL * sevenCoef 3 sevenThreshold codeM ≤
        2 * (sevenK + (sevenRho0 h523 h524 + 1) * sevenAs) -
          3 * sevenL * sevenCoef 3 sevenThreshold codeM := by
      nlinarith
    have hbase := plus_limit_neg_at_rho0_add_one h523 h524
    nlinarith [hcomp, hbase, hLpos]
  have hev := hlim.eventually (Iio_mem_nhds hlimneg)
  obtain ⟨n, hn1, hn2⟩ := (hev.and (hδlim.eventually self_mem_nhdsWithin)).exists
  have hge := hgen (ψ n)
  have hδpos : 0 < δs (ψ n) := hn2
  have hdiv_nonneg : 0 ≤ firstVar (softExp (sevenThreshold + ρs (ψ n) * δs (ψ n)))
      (vertexZ (δs (ψ n))) (cvel (vCurvePlus (δs (ψ n)))) / (δs (ψ n)) ^ 2 :=
    div_nonneg hge (sq_nonneg _)
  linarith

/-- Uniform positivity of the centre contact multipliers on the window. -/
lemma center_coeff_pos_window (h523 : M523) (h524 : M524) :
    0 < sevenK + (sevenRho0 h523 h524 - 1) * sevenAs := by
  have hρ0eq : sevenK + sevenRho0 h523 h524 * sevenAs =
      sevenL * sevenCoef 3 sevenThreshold codeM := by
    have h := sevenRho0_spec h523 h524
    unfold sevenXi at h
    unfold sevenK
    linarith
  have hkey : 2 * sevenAs < sevenL * sevenCoef 3 sevenThreshold codeM :=
    two_sevenAs_lt_sevenL_B0 h523
  have hApos : 0 < sevenAs := sevenAs_pos h523
  linarith

/-- Centre positive contact multipliers, uniform on the window. -/
theorem positiveContact7_center_window_win
    (h521 : M521) (h523 : M523) (h524 : M524) {ρL ρU : ℝ}
    (hρL : sevenRho0 h523 h524 - 1 ≤ ρL) :
    ∃ δ0 > 0, ∀ δ, 0 < δ → δ < δ0 → ∀ ρ ∈ Set.Icc ρL ρU,
      Sphere.Proofs.M528Work.M3P.positiveContact7
        (Sphere.Proofs.M526Work.center (codeM + δ)) (codeM + δ)
        (softExp (sevenThreshold + ρ * δ)) := by
  have hbase := center_coeff_pos_window h523 h524
  have hApos : 0 < sevenAs := sevenAs_pos h523
  have hpos : 0 < sevenK + ρL * sevenAs := by
    have : sevenK + (sevenRho0 h523 h524 - 1) * sevenAs ≤ sevenK + ρL * sevenAs := by
      nlinarith
    linarith
  exact M3Win.positiveContact7_center_window h521 h523 hpos

/-- Vertex positive contact multipliers, uniform on the window. -/
theorem positiveContact7_vertex_window_win
    (h521 : M521) (h523 : M523) (h524 : M524) {ρL ρU : ℝ}
    (hρU : ρU ≤ sevenRho0 h523 h524 + 1) :
    ∃ δ0 > 0, ∀ δ, 0 < δ → δ < δ0 → ∀ ρ ∈ Set.Icc ρL ρU,
      Sphere.Proofs.M528Work.M3P.positiveContact7
        (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)))
        (codeM + δ) (softExp (sevenThreshold + ρ * δ)) := by
  have hP := firstVar_vertex_plus_window (ρL := ρL) (ρU := ρU) h523 h524 hρU
  have hM := M3Win.firstVar_vertex_minus_window h523 (ρL := ρL) (ρU := ρU)
  obtain ⟨δZ, hδZpos, hZ⟩ := M3Win.positiveContact7_vertexZ_window h521 h523 hP hM
  refine ⟨δZ, hδZpos, fun δ hδ hδlt ρ hρ => ?_⟩
  have h := hZ δ hδ hδlt ρ hρ
  exact h

end Sphere.Proofs.M528Work.Finish
