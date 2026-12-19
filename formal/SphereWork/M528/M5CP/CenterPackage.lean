import SphereWork.M528.M5CP.CenterControlled
import SphereWork.M528.M2Final.BranchPackage
import SphereWork.M528.M2Final.UniformDeriv
import SphereWork.M528.M3Win.WindowGeometry
import SphereWork.M528.M3Win.WindowCenterContact
import SphereWork.M528.M3Win.WindowKKTData
import SphereWork.M528.M3Win.WindowCoeffPos
import SphereWork.M528.Finish.WindowPackage
import SphereWork.M528.M3Win.WindowCenterWeights

/-!
# Uniform controlled package for the centre branch
-/

set_option maxHeartbeats 8000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M5CP

open Sphere Sphere.Tasks
open Sphere.Proofs.M528Work
open Sphere.Proofs.M528Work.M3P
open Sphere.Proofs.M528Work.D3
open Sphere.Proofs.M528Work.M2Final
open Sphere.Proofs.M528Work.M3Win
open Sphere.Proofs.M528Work.Finish

private lemma chartP_eq_chartMap_cont (Z : Points 7) (L : Vec 11 →L[ℝ] Points 7)
    (s M : ℝ) (x : Vec 11) :
    chartP (Z, L, s, M) x = M3P.chartMap Z L.toLinearMap x := by
  funext i
  rw [M3P.chartMap_apply]
  rfl

private lemma gP_eq_gFam_cont (Z : Points 7) (L : Vec 11 →L[ℝ] Points 7)
    (s M : ℝ) (x : Vec 11) :
    gP (Z, L, s, M) x = M4.gFam Z L.toLinearMap s x := by
  have hc := chartP_eq_chartMap_cont Z L s M x
  simp only [gP, M4.gFam]
  rw [hc]

private lemma aP_eq_aFam_cont (m : Fin 49) (Z : Points 7)
    (L : Vec 11 →L[ℝ] Points 7) (s M : ℝ) (x : Vec 11) :
    aP m (Z, L, s, M) x = M4.aFam Z L.toLinearMap M m x := by
  have hc := chartP_eq_chartMap_cont Z L s M x
  simp only [aP, M4.aFam, M3P.aOf]
  rw [hc]

/-- Uniform constants for the centre branch controlled package. -/
structure CenterCtrlConstants where
  δ0 : ℝ
  hδ0 : 0 < δ0
  cL : ℝ
  hcL : 0 < cL
  CL : ℝ
  hCL : 0 < CL
  hCL10 : CL ≤ 10
  ρdec : ℝ
  hρdec : 0 < ρdec
  Cdec : ℝ
  hCdec : 0 < Cdec
  K : ℝ
  hK : 0 < K
  Cr0 : ℝ
  hCr0 : 0 < Cr0
  CG2 : ℝ
  hCG2 : 0 ≤ CG2
  CLG : ℝ
  hCLG : 0 ≤ CLG
  CA1 : ℝ
  hCA1 : 0 ≤ CA1
  CA2 : ℝ
  hCA2 : 0 ≤ CA2
  CLA : ℝ
  hCLA : 0 ≤ CLA
  Clmin : ℝ
  hClmin : 0 < Clmin
  Clmax : ℝ
  hClmax : 0 < Clmax
  Cc1 : ℝ
  hCc1 : 0 < Cc1
  CKcoef : ℝ
  hCKcoef : 0 < CKcoef

/-- Uniform controlled package for the centre branch on the critical window. -/
theorem center_controlled_package
    (hM521 : M521) (hM523 : M523) (hM524 : M524)
    {c : ℝ} (hc : 0 < c) :
    ∃ C : CenterCtrlConstants, ∃ Lf : ℝ → Vec 11 →ₗ[ℝ] Points 7,
      (∀ δ, 0 < δ → δ < C.δ0 →
        Function.Injective (Lf δ) ∧
        Set.range (Lf δ) = {v | normalSlice (Zc δ) v} ∧
        (∀ x : Vec 11, C.cL * ‖x‖ ≤ ‖Lf δ x‖) ∧
        (∀ x : Vec 11, ‖Lf δ x‖ ≤ C.CL * ‖x‖) ∧
        (∀ Y : Points 7, Configuration Y →
          dist (shape Y) (shape (Zc δ)) < C.ρdec →
          ∃ z : Vec 11, ‖z‖ ≤ C.Cdec * dist (shape Y) (shape (Zc δ)) ∧
            shape Y = shape (M3P.chartMap (Zc δ) (Lf δ) z)) ∧
        ∃ D : LocalData 11 49,
          D.K = Set.Icc (sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ)
              (sevenThreshold + (sevenRho0 hM523 hM524 + 1) * δ) ∧
          D.g = (fun s x => M4.gFam (Zc δ) (Lf δ) s x) ∧
          D.a = (fun m x => M4.aFam (Zc δ) (Lf δ) (MM δ) m x) ∧
          D.c = c ∧
          C.Cr0 ≤ D.r0 ∧ D.G2 ≤ C.CG2 ∧ D.LG ≤ C.CLG ∧ D.A1 ≤ C.CA1 ∧
          D.A2 ≤ C.CA2 ∧ D.LA ≤ C.CLA ∧ C.Clmin ≤ D.lmin ∧ D.lmax ≤ C.Clmax ∧
          C.Cc1 * δ ≤ D.c1 ∧ D.Kcoer ≤ C.CKcoef / δ) := by
  classical
  let ρ0 := sevenRho0 hM523 hM524
  let ρL := ρ0 - 1
  let ρU := ρ0 + 1
  have hρle : ρL ≤ ρU := by dsimp [ρL, ρU]; linarith
  have hs7pos : 0 < sevenThreshold := sevenThreshold_pos hM523
  -- branch package
  obtain ⟨δpkg, hδpkg, cL, hcL, CL, hCL, hCL10, cR, hcR, ρdec, hρdec,
    Cdec, hCdec, K, hK, Lf, hLf⟩ := M2Final.center_branch_package
  -- geometry
  obtain ⟨δgeom, hδgeom, hgeom⟩ := M3Win.center_window_geometry
  -- positive contacts
  obtain ⟨δpc, hδpc, hpcall⟩ := Finish.positiveContact7_center_window_win
    (h521 := hM521) (h523 := hM523) (h524 := hM524)
    (ρL := ρL) (ρU := ρU) (by dsimp [ρL]; linarith)
  -- second variation
  have hposCoef : 0 < sevenK + ρL * sevenAs := by
    have h := Finish.center_coeff_pos_window hM523 hM524
    simpa [ρL, ρ0] using h
  obtain ⟨δsec, hδsec, c0, hc0, hsecall⟩ :=
    M3Win.center_secondVar_lower_window (hM521 := hM521) (hM523 := hM523)
      (ρL := ρL) (ρU := ρU) hposCoef
  -- active contacts
  obtain ⟨δact, hδact, hactall⟩ :=
    M3Win.eventually_nhdsGT_iff_exists.mp
      Sphere.Work.M529.centerZ_active_eventually
  -- uniform weight bounds
  obtain ⟨δW, hδW, lmin0, hlmin0, lmax0, hlmax0, hWbounds⟩ :=
    wcC_wcA_uniform_window hM521 hM523 hM524
  -- smallness of Zc δ near optSeven
  obtain ⟨δZ, hδZ, hZsmallall⟩ : ∃ δZ > 0, ∀ δ, 0 < δ → δ < δZ →
      ‖Zc δ - optSeven‖ ≤ 1 := by
    have ht := Sphere.Work.M529.centerZ_tendsto
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖Zc δ - optSeven‖ ≤ 1 :=
      ht.eventually (Metric.closedBall_mem_nhds optSeven zero_lt_one)
    exact M3Win.eventually_nhdsGT_iff_exists.mp hev
  -- fixed positive s-interval containing the window
  let sL : ℝ := sevenThreshold / 2
  let sU : ℝ := 2 * sevenThreshold
  have hsLpos : 0 < sL := by dsimp [sL]; linarith
  have hsLU : sL ≤ sU := by dsimp [sL, sU]; linarith
  let Mρ : ℝ := max |ρL| |ρU| + 1
  have hMρpos : 0 < Mρ := by
    dsimp [Mρ]
    have h1 := le_max_left |ρL| |ρU|
    have h2 := abs_nonneg ρL
    linarith
  let δsWin : ℝ := sevenThreshold / (2 * (Mρ + 1))
  have hδsWin : 0 < δsWin := by
    dsimp [δsWin]
    refine div_pos hs7pos (mul_pos (by norm_num) (by linarith))
  -- radius and uniform derivative bounds
  let r0 : ℝ := 1 / (2 * (CL + 1))
  have hr0 : 0 < r0 := by dsimp [r0]; positivity
  have hCLr0 : CL * r0 < 1 := by
    dsimp [r0]
    have hden : 0 < 2 * (CL + 1) := by linarith
    rw [mul_one_div, div_lt_iff₀ hden]
    nlinarith
  obtain ⟨G2, G3, LG, A1, A2, A3, LA, hG2nn, hG3nn, hLGnn, hA1nn, hA2nn,
    hA3nn, hLAnn, hderiv⟩ :=
    M2Final.uniform_chart_deriv_bounds (sL := sL) (sU := sU) (CL := CL) (r0 := r0)
      hsLpos hsLU hCL.le hr0.le hCLr0
  -- thresholds
  let δM : ℝ := 1 / 4 - codeM
  have hδM : 0 < δM := by dsimp [δM]; linarith [Sphere.Proofs.M526Work.codeM_quarter]
  let δ0 : ℝ := min (min (min (min (min (min δpkg δgeom) (min δpc δsec))
      (min δact δW)) (min δZ δsWin)) δM) (1 / 2)
  have hδ0pos : 0 < δ0 := by
    dsimp [δ0]
    refine lt_min (lt_min (lt_min (lt_min (lt_min (lt_min hδpkg hδgeom)
      (lt_min hδpc hδsec)) (lt_min hδact hδW)) (lt_min hδZ hδsWin)) hδM)
      (by norm_num)
  -- uniform constants
  let CAc : ℝ := G2 + 49 * lmax0 * A2
  have hCAc_nn : 0 ≤ CAc := by
    dsimp [CAc]
    have h49 : 0 ≤ 49 * lmax0 * A2 :=
      mul_nonneg (mul_nonneg (by norm_num) hlmax0.le) hA2nn
    linarith
  let Cc1v : ℝ := c0 * cL ^ 2
  have hCc1v : 0 < Cc1v := by dsimp [Cc1v]; positivity
  let CKcoefv : ℝ := (Cc1v / 2 + (2 * CAc ^ 2 / Cc1v + CAc)) * (K + 1) ^ 2
  have hCKcoefv : 0 < CKcoefv := by
    dsimp [CKcoefv]
    have h1 : 0 < Cc1v / 2 + (2 * CAc ^ 2 / Cc1v + CAc) := by
      have h2 : 0 ≤ 2 * CAc ^ 2 / Cc1v := div_nonneg (by positivity) hCc1v.le
      linarith
    have h3 : 0 < (K + 1) ^ 2 := by positivity
    positivity
  refine ⟨⟨δ0, hδ0pos, cL, hcL, CL, hCL, hCL10, ρdec, hρdec, Cdec, hCdec, K, hK,
    r0, hr0, G2, hG2nn, LG, hLGnn, A1, hA1nn, A2, hA2nn, LA, hLAnn,
    lmin0, hlmin0, lmax0, hlmax0, Cc1v, hCc1v, CKcoefv, hCKcoefv⟩, Lf, ?_⟩
  intro δ hδ hδlt
  have hδle := hδlt
  simp only [δ0, lt_min_iff] at hδle
  rcases hδle with ⟨⟨⟨⟨⟨⟨hδpkg', hδgeom'⟩, ⟨hδpc', hδsec'⟩⟩,
    ⟨hδact', hδW'⟩⟩, ⟨hδZ', hδsWin'⟩⟩, hδM'⟩, hδhalf⟩
  have hδMlt : codeM + δ < 1 / 4 := by
    dsimp [δM] at hδM'; linarith
  have hδle1 : δ ≤ 1 := by linarith
  -- geometry at δ
  obtain ⟨hcfg, hmax, hfull, hrow, htype⟩ := hgeom δ hδ hδgeom'
  have hZc : Configuration (Zc δ) := hcfg
  have hZmax : MaxLe (Zc δ) (MM δ) := hmax
  -- chart package properties
  obtain ⟨hLinj, hLrange, hLlow, hLup, hrot, hdecode, RJI, hRJI, hRJInorm⟩ :=
    hLf δ hδ hδpkg'
  have hLopNorm : ‖(Lf δ).toContinuousLinearMap‖ ≤ CL := by
    refine ContinuousLinearMap.opNorm_le_bound _ hCL.le fun x => ?_
    simpa using hLup x
  have hr0L : ‖(Lf δ).toContinuousLinearMap‖ * r0 < 1 := by
    have h1 : ‖(Lf δ).toContinuousLinearMap‖ * r0 ≤ CL * r0 :=
      mul_le_mul_of_nonneg_right hLopNorm hr0.le
    linarith
  have hZsmall : ‖Zc δ - optSeven‖ ≤ 1 := hZsmallall δ hδ hδZ'
  -- window membership
  have hwin : ∀ ρ ∈ Set.Icc ρL ρU,
      sevenThreshold + ρ * δ ∈ Set.Icc sL sU := by
    intro ρ hρ
    have hρabs : |ρ| ≤ Mρ := by
      have h1 : |ρ| ≤ max |ρL| |ρU| := by
        rw [abs_le]
        constructor
        · have := neg_abs_le ρL
          have hle : |ρL| ≤ max |ρL| |ρU| := le_max_left _ _
          have := hρ.1; linarith
        · have := le_abs_self ρU
          have hle : |ρU| ≤ max |ρL| |ρU| := le_max_right _ _
          have := hρ.2; linarith
      dsimp [Mρ]; linarith
    have hprod : |ρ * δ| = |ρ| * δ := by rw [abs_mul, abs_of_pos hδ]
    have hprod_le : |ρ * δ| ≤ Mρ * δ := by
      rw [hprod]; exact mul_le_mul_of_nonneg_right hρabs hδ.le
    have hMδ : Mρ * δ < sevenThreshold / 2 := by
      have h := (lt_div_iff₀ (by positivity : 0 < 2 * (Mρ + 1))).mp hδsWin'
      nlinarith [hδ.le, hρabs, abs_nonneg ρ]
    have hbd := abs_le.mp (hprod_le.trans_lt hMδ |>.le)
    have hlow : -(sevenThreshold / 2) ≤ ρ * δ := by
      have := (abs_le.mp (le_of_lt (hprod_le.trans_lt hMδ))).1
      linarith
    have hhigh : ρ * δ ≤ sevenThreshold / 2 := by
      have := (abs_le.mp (le_of_lt (hprod_le.trans_lt hMδ))).2
      linarith
    constructor <;> dsimp [sL, sU] <;> linarith
  let Kset : Set ℝ := Set.Icc (sevenThreshold + ρL * δ) (sevenThreshold + ρU * δ)
  have hKsub : Kset ⊆ Set.Icc sL sU := by
    intro s hs
    dsimp [Kset] at hs
    obtain ⟨h1, h2⟩ := hs
    have hρ1 : (s - sevenThreshold) / δ ∈ Set.Icc ρL ρU := by
      constructor
      · rw [le_div_iff₀ hδ]; linarith
      · rw [div_le_iff₀ hδ]; linarith
    have hmem := hwin _ hρ1
    have hs_eq : s = sevenThreshold + ((s - sevenThreshold) / δ) * δ := by
      field_simp [hδ.ne']; ring
    rwa [hs_eq]
  have hs1pos : 0 < sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ := by
    have hmem := (hwin ρL ⟨le_rfl, hρle⟩).1
    dsimp [sL, ρL, ρ0] at hmem
    linarith
  -- positive contacts on K
  have hpc : ∀ s ∈ Kset, M3P.positiveContact7 (Zc δ) (MM δ) (softExp s) := by
    intro s hs
    have hsI : s ∈ Set.Icc (sevenThreshold + ρL * δ) (sevenThreshold + ρU * δ) := by
      simpa [Kset] using hs
    let ρ : ℝ := (s - sevenThreshold) / δ
    have hs_eq : s = sevenThreshold + ρ * δ := by
      dsimp [ρ]; field_simp [hδ.ne']; ring
    have hρmem : ρ ∈ Set.Icc ρL ρU := by
      constructor
      · rw [le_div_iff₀ hδ]; linarith [hsI.1]
      · rw [div_le_iff₀ hδ]; linarith [hsI.2]
    have h := hpcall δ hδ hδpc' ρ hρmem
    have h' : M3P.positiveContact7 (Zc δ) (MM δ) (softExp (sevenThreshold + ρ * δ)) := h
    rwa [← hs_eq] at h'
  -- second variation
  have hsecond : ∀ ρ ∈ Set.Icc ρL ρU,
      let s := sevenThreshold + ρ * δ
      ∀ v : Points 7, Tangent (Zc δ) v → normalSlice (Zc δ) v →
        (∀ i j : Fin 7, i < j → ⟪Zc δ i, Zc δ j⟫ = MM δ →
          edgeD (Zc δ) v i j = 0) →
        c0 * δ * ‖v‖ ^ 2 ≤
          secondVar (softExp s) (Zc δ) v +
            ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
              Sphere.Work.M529.centerW s δ i j * (2 * ⟪v i, v j⟫ -
                (MM δ) * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)) := by
    intro ρ hρ
    exact hsecall δ hδ hδsec' ρ hρ
  -- active set
  have hactive : ∀ i j : Fin 7, i < j →
      (⟪Zc δ i, Zc δ j⟫ = MM δ ↔ (i, j) ∈ Sphere.Work.M529.S9f) := by
    intro i j hij
    exact hactall δ hδ hδact' i j hij
  -- Jacobian surjectivity
  have hsurj : Function.Surjective (JI (Zc δ) (Lf δ) (MM δ)) :=
    M2Final.JI_surjective (Z := Zc δ) (L := Lf δ) (M := MM δ) hZc hfull hLrange hrow
  -- multiplier bounds
  have hlam_bounds : ∀ s ∈ Kset, ∀ i : IF (Zc δ) (MM δ),
      lmin0 ≤ M2Final.lam hsurj s i ∧ M2Final.lam hsurj s i ≤ lmax0 := by
    intro s hs i
    have hsI : s ∈ Set.Icc (sevenThreshold + ρL * δ) (sevenThreshold + ρU * δ) := by
      simpa [Kset] using hs
    have hs0 : 0 < s := by linarith [hsI.1, hs1pos]
    let ρ : ℝ := (s - sevenThreshold) / δ
    have hs_eq : s = sevenThreshold + ρ * δ := by
      dsimp [ρ]; field_simp [hδ.ne']; ring
    have hρmem : ρ ∈ Set.Icc ρL ρU := by
      constructor
      · rw [le_div_iff₀ hδ]; linarith [hsI.1]
      · rw [div_le_iff₀ hδ]; linarith [hsI.2]
    have hi := (M2Final.mem_IF_iff (Z := Zc δ) (M := MM δ) i.1).mp i.2
    have hp : (M3P.pairIdx i.1).1 < (M3P.pairIdx i.1).2 := hi.1
    have hmemS9 : M3P.pairIdx i.1 ∈ Sphere.Work.M529.S9f := (hactive _ _ hp).mp hi.2
    have hdisj := S9f_disj hmemS9
    have hWeq : M2Final.lam hsurj s i =
        Sphere.Work.M529.centerW s δ (M3P.pairIdx i.1).1 (M3P.pairIdx i.1).2 :=
      M2Final.lam_eq_centerW hδ hδMlt hs0 hZc hfull hLrange hrow hactive hsurj i
    have hcw := centerW_eq_wcA_or_wcC (s := s) (δ := δ) hp hdisj
    have hwc := hWbounds δ hδ hδW' ρ hρmem
    have hwc' : lmin0 ≤ wcC s δ ∧ wcC s δ ≤ lmax0 ∧
        lmin0 ≤ wcA s δ ∧ wcA s δ ≤ lmax0 := by
      simpa [hs_eq] using hwc
    rw [hWeq]
    rcases hcw with h | h <;> rw [h] <;>
      exact ⟨by linarith [hwc'.1, hwc'.2.2.1], by linarith [hwc'.2.1, hwc'.2.2.2]⟩
  -- derivative bounds specialised to δ
  have hS : ∀ s ∈ Kset, s ∈ Set.Icc sL sU := fun s hs => hKsub hs
  have hMmem : MM δ ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · dsimp [MM]; linarith [Sphere.Proofs.M526Work.codeM_pos, hδ]
    · dsimp [MM]; linarith [Sphere.Proofs.M526Work.codeM_quarter, hδMlt]
  have hG2b : ∀ s ∈ Kset, ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ‖fderiv ℝ (fderiv ℝ (M4.gFam (Zc δ) (Lf δ) s)) x‖ ≤ G2 := by
    intro s hs x hx
    have h := (hderiv (Zc δ) (Lf δ).toContinuousLinearMap (MM δ) s 0
      hZsmall hLopNorm (hS s hs) hMmem x hx).1
    have hfun : (fun y => gP (Zc δ, (Lf δ).toContinuousLinearMap, s, MM δ) y) =
        fun y => M4.gFam (Zc δ) (Lf δ) s y := by
      funext y
      exact gP_eq_gFam_cont (Zc δ) (Lf δ).toContinuousLinearMap s (MM δ) y
    rwa [hfun] at h
  have hLGb : ∀ s ∈ Kset, ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ∀ z ∈ Metric.closedBall (0 : Vec 11) r0,
        ‖fderiv ℝ (fderiv ℝ (M4.gFam (Zc δ) (Lf δ) s)) x -
          fderiv ℝ (fderiv ℝ (M4.gFam (Zc δ) (Lf δ) s)) z‖ ≤ LG * ‖x - z‖ := by
    intro s hs x hx z hz
    have h := (hderiv (Zc δ) (Lf δ).toContinuousLinearMap (MM δ) s 0
      hZsmall hLopNorm (hS s hs) hMmem x hx).2.2.1 z hz
    have hfun : (fun y => gP (Zc δ, (Lf δ).toContinuousLinearMap, s, MM δ) y) =
        fun y => M4.gFam (Zc δ) (Lf δ) s y := by
      funext y
      exact gP_eq_gFam_cont (Zc δ) (Lf δ).toContinuousLinearMap s (MM δ) y
    rwa [hfun] at h
  have haP_fun : ∀ (m : Fin 49) (s : ℝ) (x : Vec 11),
      aP m (Zc δ, (Lf δ).toContinuousLinearMap, s, MM δ) x =
        M4.aFam (Zc δ) (Lf δ) (MM δ) m x := by
    intro m s x
    exact aP_eq_aFam_cont m (Zc δ) (Lf δ).toContinuousLinearMap s (MM δ) x
  have hA1b : ∀ m : Fin 49, ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ‖fderiv ℝ (M4.aFam (Zc δ) (Lf δ) (MM δ) m) x‖ ≤ A1 := by
    intro m x hx
    have h := (hderiv (Zc δ) (Lf δ).toContinuousLinearMap (MM δ) sL m
      hZsmall hLopNorm ⟨le_rfl, hsLU⟩ hMmem x hx).2.2.2.1
    have hfun : (fun y => aP m (Zc δ, (Lf δ).toContinuousLinearMap, sL, MM δ) y) =
        fun y => M4.aFam (Zc δ) (Lf δ) (MM δ) m y := by
      funext y
      exact haP_fun m sL y
    rwa [hfun] at h
  have hA2b : ∀ m : Fin 49, ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ‖fderiv ℝ (fderiv ℝ (M4.aFam (Zc δ) (Lf δ) (MM δ) m)) x‖ ≤ A2 := by
    intro m x hx
    have h := (hderiv (Zc δ) (Lf δ).toContinuousLinearMap (MM δ) sL m
      hZsmall hLopNorm ⟨le_rfl, hsLU⟩ hMmem x hx).2.2.2.2.1
    have hfun : (fun y => aP m (Zc δ, (Lf δ).toContinuousLinearMap, sL, MM δ) y) =
        fun y => M4.aFam (Zc δ) (Lf δ) (MM δ) m y := by
      funext y
      exact haP_fun m sL y
    rwa [hfun] at h
  have hLAb : ∀ m : Fin 49, ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ∀ z ∈ Metric.closedBall (0 : Vec 11) r0,
        ‖fderiv ℝ (fderiv ℝ (M4.aFam (Zc δ) (Lf δ) (MM δ) m)) x -
          fderiv ℝ (fderiv ℝ (M4.aFam (Zc δ) (Lf δ) (MM δ) m)) z‖ ≤
            LA * ‖x - z‖ := by
    intro m x hx z hz
    have h := (hderiv (Zc δ) (Lf δ).toContinuousLinearMap (MM δ) sL m
      hZsmall hLopNorm ⟨le_rfl, hsLU⟩ hMmem x hx).2.2.2.2.2.2 z hz
    have hfun : (fun y => aP m (Zc δ, (Lf δ).toContinuousLinearMap, sL, MM δ) y) =
        fun y => M4.aFam (Zc δ) (Lf δ) (MM δ) m y := by
      funext y
      exact haP_fun m sL y
    rwa [hfun] at h
  -- assemble the controlled local data
  have hres :=
    center_localData_controlled (hM521 := hM521) (hM523 := hM523) (hM524 := hM524)
      (c := c) hc hδ hδMlt hs1pos hcL hCL hK hLinj hLrange hLlow hLup hLopNorm
      hZsmall hZc hZmax hfull hrow hactive hsurj RJI hRJI hRJInorm hpc hc0 hsecond
      hr0 hr0L hG2nn hLGnn hA1nn hA2nn hLAnn hlmin0 hlmax0 hlam_bounds
      hG2b hLGb hA1b hA2b hLAb
  dsimp only at hres
  obtain ⟨D, hrest⟩ := hres
  obtain ⟨hDK, hrest⟩ := hrest
  obtain ⟨hDg, hrest⟩ := hrest
  obtain ⟨hDa, hrest⟩ := hrest
  obtain ⟨hDc, hrest⟩ := hrest
  obtain ⟨hDr0, hrest⟩ := hrest
  obtain ⟨hDG2, hrest⟩ := hrest
  obtain ⟨hDLG, hrest⟩ := hrest
  obtain ⟨hDA1, hrest⟩ := hrest
  obtain ⟨hDA2, hrest⟩ := hrest
  obtain ⟨hDLA, hrest⟩ := hrest
  obtain ⟨hDlmin, hrest⟩ := hrest
  obtain ⟨hDlmax, hrest⟩ := hrest
  obtain ⟨hDc1, hDKcoer⟩ := hrest
  refine ⟨hLinj, hLrange, hLlow, hLup, ?_, ?_⟩
  · intro Y hY hdist
    exact hdecode Y hY hdist
  · refine ⟨D, hDK, hDg, hDa, hDc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hDr0]
    · simpa [hDG2]
    · simpa [hDLG]
    · simpa [hDA1]
    · simpa [hDA2]
    · simpa [hDLA]
    · simpa [hDlmin]
    · simpa [hDlmax]
    · -- `Cc1v * δ ≤ D.c1`
      dsimp [Cc1v]
      rw [hDc1]
      exact le_of_eq (by ring)
    · -- `D.Kcoer ≤ CKcoefv / δ`
      dsimp [CKcoefv, CAc, Cc1v]
      rw [hDKcoer]
      have hc1eq : c0 * δ * cL ^ 2 = (c0 * cL ^ 2) * δ := by ring
      set Cc : ℝ := c0 * cL ^ 2
      have hCcpos : 0 < Cc := by dsimp [Cc]; positivity
      set CA : ℝ := G2 + 49 * lmax0 * A2
      have hCA_nn : 0 ≤ CA := by
        dsimp [CA]
        have h49 : 0 ≤ 49 * lmax0 * A2 :=
          mul_nonneg (mul_nonneg (by norm_num) hlmax0.le) hA2nn
        linarith
      rw [hc1eq]
      have hδpos : 0 < δ := hδ
      have hδle1' : δ ≤ 1 := hδle1
      have hRJIle : ‖RJI‖ + 1 ≤ K + 1 := by linarith
      have hRJI0 : 0 ≤ ‖RJI‖ + 1 := by positivity
      have hsq : (‖RJI‖ + 1) ^ 2 ≤ (K + 1) ^ 2 :=
        pow_le_pow_left₀ hRJI0 hRJIle 2
      have hcoefδ : Cc * δ ^ 2 / 2 + (2 * CA ^ 2 / Cc + CA * δ) ≤
          Cc / 2 + (2 * CA ^ 2 / Cc + CA) := by
        have hδ2 : δ ^ 2 ≤ 1 := by nlinarith only [hδ.le, hδle1']
        have h1 : Cc * δ ^ 2 / 2 ≤ Cc / 2 := by
          have := mul_le_mul_of_nonneg_left hδ2 hCcpos.le
          nlinarith
        have h2 : CA * δ ≤ CA := by nlinarith only [hCA_nn, hδ.le, hδle1']
        linarith
      have hinner : Cc * δ / 2 + (2 * CA ^ 2 / (Cc * δ) + CA) ≤
          (Cc / 2 + (2 * CA ^ 2 / Cc + CA)) / δ := by
        rw [le_div_iff₀ hδpos]
        have hrew : (Cc * δ / 2 + (2 * CA ^ 2 / (Cc * δ) + CA)) * δ =
            Cc * δ ^ 2 / 2 + (2 * CA ^ 2 / Cc + CA * δ) := by
          field_simp [hδpos.ne', hCcpos.ne'] <;> ring
        rw [hrew]
        exact hcoefδ
      have hcoefnn : 0 ≤ Cc * δ / 2 + (2 * CA ^ 2 / (Cc * δ) + CA) := by
        have h1 : 0 ≤ Cc * δ / 2 := by positivity
        have h2 : 0 ≤ 2 * CA ^ 2 / (Cc * δ) := by positivity
        linarith only [h1, h2, hCA_nn]
      have hRHSnn : 0 ≤ (Cc / 2 + (2 * CA ^ 2 / Cc + CA)) / δ := by positivity
      calc (Cc * δ / 2 + (2 * CA ^ 2 / (Cc * δ) + CA)) * (‖RJI‖ + 1) ^ 2
          ≤ ((Cc / 2 + (2 * CA ^ 2 / Cc + CA)) / δ) * (K + 1) ^ 2 :=
            mul_le_mul hinner hsq (sq_nonneg _) hRHSnn
        _ = ((Cc / 2 + (2 * CA ^ 2 / Cc + CA)) * (K + 1) ^ 2) / δ := by
            field_simp [hδpos.ne']

end Sphere.Proofs.M528Work.M5CP
