import SphereWork.M528.CenterExact

/-!
# Positivity of `sevenCoef 2` on the moving critical window

A variant of `sevenCoef_two_window_uniform_lower` which only assumes the
scaled limit at the left endpoint is positive.
-/

set_option maxHeartbeats 1600000

noncomputable section
open scoped Topology BigOperators RealInnerProductSpace
namespace Sphere.Proofs.M528Work.M3Win

open Sphere Sphere.Tasks Sphere.Proofs.M526Work Filter

/-- Uniform positive lower bound for `sevenCoef 2 (s7+ρδ) (codeM+δ)/δ`
provided the limiting affine function is positive at the left endpoint. -/
lemma sevenCoef_two_window_pos_lower (h523 : M523) {ρL ρU : ℝ}
    (hpos : 0 < sevenK + ρL * sevenAs) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ρ ∈ Set.Icc ρL ρU,
      c ≤ sevenCoef 2 (sevenThreshold + ρ * δ) (codeM + δ) / δ := by
  let c0 := (sevenK + ρL * sevenAs) / 2
  have hc0 : 0 < c0 := by dsimp [c0]; linarith
  have hc0_lt : c0 < sevenK + ρL * sevenAs := by dsimp [c0]; linarith
  refine ⟨c0, hc0, ?_⟩
  by_contra hbad
  rw [Filter.not_eventually] at hbad
  have hfreq : ∃ᶠ δ in 𝓝[>] (0 : ℝ), ∃ ρ ∈ Set.Icc ρL ρU,
      sevenCoef 2 (sevenThreshold + ρ * δ) (codeM + δ) / δ < c0 := by
    refine hbad.mono fun δ h => ?_
    push_neg at h
    simpa only [exists_prop] using h
  obtain ⟨δs, hδtend, hseq⟩ := Filter.exists_seq_forall_of_frequently hfreq
  have hρex : ∀ n, ∃ ρ ∈ Set.Icc ρL ρU,
      sevenCoef 2 (sevenThreshold + ρ * δs n) (codeM + δs n) / δs n < c0 := by
    intro n
    have h := hseq n
    simpa only [exists_prop] using h
  choose ρs hρs hlt using hρex
  have hmem : ∀ n, ρs n ∈ Set.Icc ρL ρU := hρs
  obtain ⟨ρ, hρI, ψ, hψ, hρlim0⟩ := isCompact_Icc.tendsto_subseq hmem
  have hρlim : Tendsto (fun n => ρs (ψ n)) atTop (𝓝 ρ) := hρlim0
  have hδlim : Tendsto (fun n => δs (ψ n)) atTop (𝓝[>] (0 : ℝ)) :=
    hδtend.comp hψ.tendsto_atTop
  have hlim := Sphere.Proofs.M528Work.sevenCoef_two_window_seq h523 hρlim hδlim
  have hρge : ρL ≤ ρ := hρI.1
  have hAs := sevenAs_pos h523
  have hlim_gt : c0 < sevenK + ρ * sevenAs := by
    have : sevenK + ρL * sevenAs ≤ sevenK + ρ * sevenAs := by nlinarith
    linarith
  have hev := hlim.eventually (Ioi_mem_nhds hlim_gt)
  have hevlt : ∀ᶠ n in atTop,
      sevenCoef 2 (sevenThreshold + ρs (ψ n) * δs (ψ n)) (codeM + δs (ψ n)) /
        δs (ψ n) < c0 :=
    Eventually.of_forall fun n => hlt (ψ n)
  obtain ⟨n, hn1, hn2⟩ := (hev.and hevlt).exists
  linarith

end Sphere.Proofs.M528Work.M3Win
