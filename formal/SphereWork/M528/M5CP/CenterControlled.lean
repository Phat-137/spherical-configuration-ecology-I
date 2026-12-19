import SphereWork.M528.M5CP.CenterWeightsUniform
import SphereWork.M528.M5CP.LocalDataControlled
import SphereWork.M528.M2Final.CenterCriterion
import SphereWork.M528.M2Final.BranchPackage
import SphereWork.M528.M2Final.UniformDeriv
import SphereWork.M528.M3Win.WindowGeometry
import SphereWork.M528.M3Win.WindowKKTData
import SphereWork.M528.M3Win.WindowCenterContact
import SphereWork.M528.M3Win.WindowCoeffPos
import SphereWork.M528.Finish.WindowPackage
import SphereWork.M528.M6.LocalizationLarge

/-!
# Controlled local data and localization on the centre branch
-/

set_option maxHeartbeats 8000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M5CP

open Sphere Sphere.Tasks
open Sphere.Proofs.M528Work.M3P
open Sphere.Proofs.M528Work.D3
open Sphere.Proofs.M528Work.M2Final
open Sphere.Proofs.M528Work.M3Win
open Sphere.Work.M529
open Sphere.Proofs.M529Work.Geo
open Sphere.Proofs.M529Work.M3

/-- The centre branch configuration. -/
abbrev Zc (δ : ℝ) : Points 7 := Sphere.Work.M529.centerZ δ

/-- The cap level `codeM + δ`. -/
abbrev MM (δ : ℝ) : ℝ := codeM + δ

/-- Controlled `D3.LocalData` on the centre branch, taking the uniform chart,
right inverse and window geometric data as hypotheses. -/
theorem center_localData_controlled
    (hM521 : M521) (hM523 : M523) (hM524 : M524)
    {c : ℝ} (hc : 0 < c)
    {δ : ℝ} (hδ : 0 < δ) (hδM : codeM + δ < 1 / 4)
    (hs1pos : 0 < sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ)
    {cL CL K : ℝ} (hcL : 0 < cL) (hCL : 0 < CL) (hK : 0 < K)
    {L : Vec 11 →ₗ[ℝ] Points 7}
    (hLinj : Function.Injective L)
    (hLrange : Set.range L = {v | normalSlice (Zc δ) v})
    (hLlow : ∀ x : Vec 11, cL * ‖x‖ ≤ ‖L x‖)
    (hLup : ∀ x : Vec 11, ‖L x‖ ≤ CL * ‖x‖)
    (hLopNorm : ‖L.toContinuousLinearMap‖ ≤ CL)
    (hZsmall : ‖Zc δ - optSeven‖ ≤ 1)
    (hZc : Configuration (Zc δ)) (hZmax : MaxLe (Zc δ) (MM δ))
    (hfull : FullRank (Zc δ))
    (hrow : M3P.RowFull (Zc δ) (MM δ))
    (hactive : ∀ i j : Fin 7, i < j →
      (⟪Zc δ i, Zc δ j⟫ = MM δ ↔ (i, j) ∈ S9f))
    (hsurj : Function.Surjective (JI (Zc δ) L (MM δ)))
    (RJI : ((IF (Zc δ) (MM δ)) → ℝ) →L[ℝ] Vec 11)
    (hRJI : ∀ t, JI (Zc δ) L (MM δ) (RJI t) = t)
    (hRJInorm : ‖RJI‖ ≤ K)
    (hpc : ∀ s ∈ Set.Icc (sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ)
        (sevenThreshold + (sevenRho0 hM523 hM524 + 1) * δ),
        M3P.positiveContact7 (Zc δ) (MM δ) (softExp s))
    {c0 : ℝ} (hc0 : 0 < c0)
    (hsecond : ∀ ρ ∈ Set.Icc (sevenRho0 hM523 hM524 - 1)
        (sevenRho0 hM523 hM524 + 1),
      let s := sevenThreshold + ρ * δ
      ∀ v : Points 7, Tangent (Zc δ) v → normalSlice (Zc δ) v →
        (∀ i j : Fin 7, i < j → ⟪Zc δ i, Zc δ j⟫ = MM δ →
          edgeD (Zc δ) v i j = 0) →
        c0 * δ * ‖v‖ ^ 2 ≤
          secondVar (softExp s) (Zc δ) v +
            ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
              centerW s δ i j * (2 * ⟪v i, v j⟫ -
                (MM δ) * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)))
    {r0 G2 LG A1 A2 LA lmin0 lmax0 : ℝ}
    (hr0 : 0 < r0) (hr0L : ‖L.toContinuousLinearMap‖ * r0 < 1)
    (hG2nn : 0 ≤ G2) (hLGnn : 0 ≤ LG) (hA1nn : 0 ≤ A1) (hA2nn : 0 ≤ A2)
    (hLAnn : 0 ≤ LA)
    (hlmin0 : 0 < lmin0) (hlmax0 : 0 < lmax0)
    (hlam_bounds : ∀ s ∈ Set.Icc (sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ)
        (sevenThreshold + (sevenRho0 hM523 hM524 + 1) * δ),
      ∀ i : IF (Zc δ) (MM δ),
        lmin0 ≤ lam hsurj s i ∧ lam hsurj s i ≤ lmax0)
    (hG2b : ∀ s ∈ Set.Icc (sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ)
        (sevenThreshold + (sevenRho0 hM523 hM524 + 1) * δ),
      ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
        ‖fderiv ℝ (fderiv ℝ (M4.gFam (Zc δ) L s)) x‖ ≤ G2)
    (hLGb : ∀ s ∈ Set.Icc (sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ)
        (sevenThreshold + (sevenRho0 hM523 hM524 + 1) * δ),
      ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ∀ z ∈ Metric.closedBall (0 : Vec 11) r0,
        ‖fderiv ℝ (fderiv ℝ (M4.gFam (Zc δ) L s)) x -
          fderiv ℝ (fderiv ℝ (M4.gFam (Zc δ) L s)) z‖ ≤ LG * ‖x - z‖)
    (hA1b : ∀ m : Fin 49, ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ‖fderiv ℝ (M4.aFam (Zc δ) L (MM δ) m) x‖ ≤ A1)
    (hA2b : ∀ m : Fin 49, ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ‖fderiv ℝ (fderiv ℝ (M4.aFam (Zc δ) L (MM δ) m)) x‖ ≤ A2)
    (hLAb : ∀ m : Fin 49, ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ∀ z ∈ Metric.closedBall (0 : Vec 11) r0,
        ‖fderiv ℝ (fderiv ℝ (M4.aFam (Zc δ) L (MM δ) m)) x -
          fderiv ℝ (fderiv ℝ (M4.aFam (Zc δ) L (MM δ) m)) z‖ ≤ LA * ‖x - z‖) :
    let CA : ℝ := G2 + 49 * lmax0 * A2
    let c1 : ℝ := c0 * δ * cL ^ 2
    ∃ D : LocalData 11 49,
      D.K = Set.Icc (sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ)
          (sevenThreshold + (sevenRho0 hM523 hM524 + 1) * δ) ∧
      D.g = (fun s x => M4.gFam (Zc δ) L s x) ∧
      D.a = (fun m x => M4.aFam (Zc δ) L (MM δ) m x) ∧
      D.c = c ∧
      D.r0 = r0 ∧ D.G2 = G2 ∧ D.LG = LG ∧ D.A1 = A1 ∧ D.A2 = A2 ∧ D.LA = LA ∧
      D.lmin = lmin0 ∧ D.lmax = lmax0 ∧ D.c1 = c1 ∧
      D.Kcoer = (c1 / 2 + (2 * CA ^ 2 / c1 + CA)) * (‖RJI‖ + 1) ^ 2 := by
  classical
  let ρ0 := sevenRho0 hM523 hM524
  let ρL := ρ0 - 1
  let ρU := ρ0 + 1
  let Kset : Set ℝ := Set.Icc (sevenThreshold + ρL * δ) (sevenThreshold + ρU * δ)
  let CA : ℝ := G2 + 49 * lmax0 * A2
  let c1 : ℝ := c0 * δ * cL ^ 2
  have hρle : ρL ≤ ρU := by dsimp [ρL, ρU]; linarith
  have hs12 : sevenThreshold + ρL * δ ≤ sevenThreshold + ρU * δ := by
    nlinarith [mul_le_mul_of_nonneg_right hρle hδ.le]
  have hKcomp : IsCompact Kset := by dsimp [Kset]; exact isCompact_Icc
  have hKne : Kset.Nonempty := ⟨sevenThreshold + ρL * δ, le_rfl, hs12⟩
  have hKpos : ∀ s ∈ Kset, 0 < s := by
    intro s hs
    exact lt_of_lt_of_le hs1pos hs.1
  have hs1pos' : 0 < sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ := by
    simpa [ρL, ρ0] using hs1pos
  have hsKpos : ∀ s ∈ Kset, 0 < s := fun s hs =>
    lt_of_lt_of_le hs1pos' (by
      have h1 : sevenThreshold + (ρ0 - 1) * δ = sevenThreshold + ρL * δ := by rfl
      simpa [Kset, ρL] using hs.1)
  have hIne : (IF (Zc δ) (MM δ)).Nonempty := by
    have hmem : ((0, 1) : Fin 7 × Fin 7) ∈ S9f := by decide
    have h01 : ⟪Zc δ 0, Zc δ 1⟫ = MM δ := (hactive 0 1 (by decide)).mpr hmem
    refine ⟨M3P.pairIdx.symm (0, 1), ?_⟩
    rw [M2Final.mem_IF_iff]
    unfold M2Final.actF
    rw [Equiv.apply_symm_apply]
    exact ⟨by decide, h01⟩
  have hpos : ∀ s ∈ Kset, ∀ v : Vec 11,
      (∀ i : IF (Zc δ) (MM δ), fderiv ℝ (M4.aFam (Zc δ) L (MM δ) i.1) 0 v = 0) →
        c1 * ‖v‖ ^ 2 ≤ hessAt (fun x => M4.gFam (Zc δ) L s x +
          ∑ i : IF (Zc δ) (MM δ), lam hsurj s i * M4.aFam (Zc δ) L (MM δ) i.1 x) 0 v := by
    intro s hs v hv
    have hs0 : 0 < s := hsKpos s hs
    let ρ : ℝ := (s - sevenThreshold) / δ
    have hs_eq : s = sevenThreshold + ρ * δ := by
      dsimp [ρ]; field_simp [hδ.ne']; ring
    have hsI : s ∈ Set.Icc (sevenThreshold + ρL * δ) (sevenThreshold + ρU * δ) := by
      simpa [Kset] using hs
    have hρmem : ρ ∈ Set.Icc ρL ρU := by
      dsimp [ρ]
      constructor
      · rw [le_div_iff₀ hδ]
        have h := hsI.1
        dsimp [ρL] at h ⊢
        nlinarith
      · rw [div_le_iff₀ hδ]
        have h := hsI.2
        dsimp [ρU] at h ⊢
        nlinarith
    -- derivatives of active constraints at `L v` vanish
    have hactv : ∀ i j : Fin 7, i < j → ⟪Zc δ i, Zc δ j⟫ = MM δ →
        edgeD (Zc δ) (L v) i j = 0 := by
      intro i j hij heq
      let idx : Fin 49 := M3P.pairIdx.symm (i, j)
      have hidx : idx ∈ IF (Zc δ) (MM δ) := by
        rw [M2Final.mem_IF_iff]
        refine ⟨?_, ?_⟩
        · simpa [idx] using hij
        · simpa [idx] using heq
      have h0 := hv ⟨idx, hidx⟩
      have hpair : M3P.pairIdx idx = (i, j) := Equiv.apply_symm_apply M3P.pairIdx (i, j)
      have hfd := M4.aFam_fderiv_zero hZc.2 L (MM δ) idx (by simpa [hpair] using hij) v
      rw [h0] at hfd
      simpa [hpair] using hfd.symm
    have hsecv := hsecond ρ hρmem (L v) (M3P.normal_of_range hLrange v).1
      (M3P.normal_of_range hLrange v) hactv
    have hsecv' : c0 * δ * ‖L v‖ ^ 2 ≤
        secondVar (softExp s) (Zc δ) (L v) +
          ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
            centerW s δ i j * (2 * ⟪L v i, L v j⟫ -
              (MM δ) * (‖L v i‖ ^ 2 + ‖L v j‖ ^ 2)) := by
      have h := hsecv
      rw [← hs_eq] at h
      exact h
    have hhess := M2Final.center_hessAt_eq (δ := δ) (s := s) hδ hδM hs0
      hZc hfull hLrange hrow hactive hsurj v
    change c1 * ‖v‖ ^ 2 ≤ hessAt (fun x => M4.gFam (centerZ δ) L s x +
      ∑ i : IF (centerZ δ) (codeM + δ),
        lam hsurj s i * M4.aFam (centerZ δ) L (codeM + δ) i.1 x) 0 v
    rw [hhess]
    have hlowv : cL * ‖v‖ ≤ ‖L v‖ := hLlow v
    have hsq : c1 * ‖v‖ ^ 2 ≤ c0 * δ * ‖L v‖ ^ 2 := by
      dsimp [c1]
      have h1 : ‖v‖ ^ 2 ≤ (‖L v‖ / cL) ^ 2 := by
        have hvle : ‖v‖ ≤ ‖L v‖ / cL := by
          rw [le_div_iff₀ hcL]
          simpa [mul_comm] using hlowv
        have := pow_le_pow_left₀ (norm_nonneg v) hvle 2
        simpa using this
      have hcoef : 0 ≤ c0 * δ := mul_nonneg hc0.le hδ.le
      calc c0 * δ * cL ^ 2 * ‖v‖ ^ 2
          ≤ c0 * δ * cL ^ 2 * (‖L v‖ / cL) ^ 2 := by
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = c0 * δ * ‖L v‖ ^ 2 := by
            field_simp [hcL.ne']
    linarith
  obtain ⟨D, hDK, hDI, hDc, hDg, hDa, hDr0, hDG2, hDLG, hDA1, hDA2, hDLA,
    hDlmin, hDlmax, hDc1, hDKcoer⟩ :=
    controlled_localData (Z := Zc δ) (L := L) (M := MM δ) (c := c) (K := Kset)
      hKcomp hKne hsKpos hc hZc hZmax hfull hLinj hLrange hrow hIne hsurj RJI hRJI
      hr0 hr0L hG2nn hLGnn hA1nn hA2nn hLAnn hlmin0 hlmax0 (by dsimp [c1]; positivity)
      hpc hlam_bounds hG2b hLGb hA1b hA2b hLAb hpos
  refine ⟨D, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Kset, ρL, ρU, ρ0] using hDK
  · exact hDg
  · exact hDa
  · exact hDc
  · exact hDr0
  · exact hDG2
  · exact hDLG
  · exact hDA1
  · exact hDA2
  · exact hDLA
  · exact hDlmin
  · exact hDlmax
  · simpa [c1] using hDc1
  · simpa [CA, c1] using hDKcoer

end Sphere.Proofs.M528Work.M5CP
