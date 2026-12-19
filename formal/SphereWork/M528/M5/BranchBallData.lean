import SphereWork.M528.M5.CenterLocalData
import SphereWork.M528.M5.VertexLocalData
import SphereWork.M528.Finish.WindowPackage
import SphereWork.M528.M6.WindowSigns
import SphereWork.M528.M3Win.WindowGeometry
import SphereWork.M528.D1.GapConvert

/-!
# Ball-minimizer uniqueness data on the two branches

Combines the window positive-contact packages, the centre second-variation
bound, and the `D3.LocalData` construction to produce the uniform ball
minimizer uniqueness statement needed for the branch glue.
-/

set_option maxHeartbeats 12000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M5

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.M3P Sphere.Proofs.M528Work.M4
open Sphere.Proofs.M528Work.D3

local notation "Zc" δ => Sphere.Proofs.M526Work.center (codeM + δ)
local notation "Zv" δ => gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ))

/-- Unique ball minimizer on the centre branch, uniformly in the exponent
window. -/
theorem center_ball_unique
    (hM521 : M521) (hM523 : M523) (hM524 : M524) :
    ∃ δ0 > 0, ∀ δ, 0 < δ → δ < δ0 → ∀ c : ℝ, 0 < c →
      let ρ0 := sevenRho0 hM523 hM524
      let s1 := sevenThreshold + (ρ0 - 1) * δ
      let s2 := sevenThreshold + (ρ0 + 1) * δ
      ∃ (L : Vec 11 →ₗ[ℝ] Points 7) (r H0 : ℝ),
        Function.Injective L ∧ Set.range L = {v | normalSlice (Zc δ) v} ∧ 0 < r ∧
        ∀ H ≥ H0, ∀ s ∈ Set.Icc s1 s2,
          ∃ x0 : Vec 11, ‖x0‖ ≤ r ∧
            minimizesBall (Fpen (softExp s) (Zc δ) L (codeM + δ) c H) r x0 ∧
            ∀ z : Vec 11, minimizesBall (Fpen (softExp s) (Zc δ) L (codeM + δ) c H) r z →
              z = x0 := by
  classical
  let ρ0 := sevenRho0 hM523 hM524
  let ρL := ρ0 - 1
  let ρU := ρ0 + 1
  have hρle : ρL ≤ ρU := by dsimp [ρL, ρU]; linarith
  obtain ⟨δg, hδg, hgeom⟩ := M3Win.center_window_geometry
  obtain ⟨δp, hδp, hpcall⟩ := Finish.positiveContact7_center_window_win hM521 hM523 hM524
    (ρL := ρL) (ρU := ρU) (by dsimp [ρL]; linarith)
  have hposCoef : 0 < sevenK + ρL * sevenAs :=
    Finish.center_coeff_pos_window hM523 hM524
  obtain ⟨δs, hδs, c0, hc0, hsecond⟩ :=
    M3Win.center_secondVar_lower_window hM521 hM523 (ρL := ρL) (ρU := ρU) hposCoef
  -- threshold for positivity of the left endpoint
  have hs7pos : 0 < sevenThreshold := sevenThreshold_pos hM523
  let Rρ : ℝ := |ρL| + |ρU| + 1
  have hRρ : 0 < Rρ := by dsimp [Rρ]; positivity
  let δpos : ℝ := sevenThreshold / (2 * Rρ)
  have hδpos : 0 < δpos := by dsimp [δpos]; positivity
  let δq : ℝ := (1 / 4 - codeM) / 2
  have hδq : 0 < δq := by
    dsimp [δq]
    have := Sphere.Proofs.M526Work.codeM_quarter
    linarith
  let δ0 : ℝ := min (min (min (min δg δp) δs) δpos) δq
  have hδ0 : 0 < δ0 := by
    dsimp [δ0]
    exact lt_min (lt_min (lt_min (lt_min hδg hδp) hδs) hδpos) hδq
  refine ⟨δ0, hδ0, ?_⟩
  intro δ hδ hδlt c hc
  dsimp only
  have hδg' : δ < δg := lt_of_lt_of_le hδlt
    ((min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hδp' : δ < δp := lt_of_lt_of_le hδlt
    ((min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  have hδs' : δ < δs := lt_of_lt_of_le hδlt
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hδpos' : δ < δpos := lt_of_lt_of_le hδlt
    ((min_le_left _ _).trans (min_le_right _ _))
  have hδq' : δ < δq := lt_of_lt_of_le hδlt (min_le_right _ _)
  have hgeomδ := hgeom δ hδ hδg'
  obtain ⟨hcfg0, hmax0, hfull0, hrow0, htype0⟩ := hgeomδ
  -- rewrite center to centerZ
  have hcfg : Configuration (Sphere.Work.M529.centerZ δ) := by
    simpa [Sphere.Work.M529.centerZ, Sphere.Proofs.M526Work.center] using hcfg0
  have hmax : MaxLe (Sphere.Work.M529.centerZ δ) (codeM + δ) := by
    simpa [Sphere.Work.M529.centerZ, Sphere.Proofs.M526Work.center] using hmax0
  have hfull : FullRank (Sphere.Work.M529.centerZ δ) := by
    simpa [Sphere.Work.M529.centerZ, Sphere.Proofs.M526Work.center] using hfull0
  have hrow : RowFull (Sphere.Work.M529.centerZ δ) (codeM + δ) := by
    simpa [Sphere.Work.M529.centerZ, Sphere.Proofs.M526Work.center] using hrow0
  have hδM : codeM + δ < 1 / 4 := by
    dsimp [δq] at hδq'
    linarith [Sphere.Proofs.M526Work.codeM_quarter]
  have hZeq : Sphere.Proofs.M526Work.center (codeM + δ) = Sphere.Work.M529.centerZ δ := by
    unfold Sphere.Proofs.M526Work.center Sphere.Work.M529.centerZ
    rfl
  have hs1pos : 0 < sevenThreshold + ρL * δ := by
    have hρabs : |ρL| ≤ Rρ := by
      dsimp [Rρ]; have := le_abs_self ρU; have := abs_nonneg ρU; linarith
    have hδlt' : δ < sevenThreshold / (2 * Rρ) := hδpos'
    have hprod : |ρL| * δ < sevenThreshold / 2 := by
      have h1 : |ρL| * δ ≤ Rρ * δ := mul_le_mul_of_nonneg_right hρabs hδ.le
      have h2 : Rρ * δ < sevenThreshold / 2 := by
        have := (lt_div_iff₀ (by positivity : 0 < 2 * Rρ)).mp hδlt'
        nlinarith
      linarith
    have hlow : -(|ρL| * δ) ≤ ρL * δ := by
      calc -(|ρL| * δ) = -|ρL| * δ := by ring
        _ ≤ ρL * δ := mul_le_mul_of_nonneg_right (neg_abs_le ρL) hδ.le
    linarith
  have hpc : ∀ s ∈ Set.Icc (sevenThreshold + ρL * δ) (sevenThreshold + ρU * δ),
      positiveContact7 (Sphere.Work.M529.centerZ δ) (codeM + δ) (softExp s) := by
    intro s hs
    let ρ : ℝ := (s - sevenThreshold) / δ
    have hs_eq : s = sevenThreshold + ρ * δ := by
      dsimp [ρ]; field_simp [hδ.ne']; ring
    have hρmem : ρ ∈ Set.Icc ρL ρU := by
      dsimp [ρ]
      constructor
      · rw [le_div_iff₀ hδ]; linarith [hs.1]
      · rw [div_le_iff₀ hδ]; linarith [hs.2]
    have h := hpcall δ hδ hδp' ρ hρmem
    have h' : positiveContact7 (Zc δ) (codeM + δ) (softExp (sevenThreshold + ρ * δ)) := h
    rw [← hs_eq] at h'
    simpa [Sphere.Work.M529.centerZ, Sphere.Proofs.M526Work.center] using h'
  have hsecondδ : ∀ ρ ∈ Set.Icc ρL ρU,
      let s := sevenThreshold + ρ * δ
      ∀ v : Points 7, Tangent (Sphere.Work.M529.centerZ δ) v →
        normalSlice (Sphere.Work.M529.centerZ δ) v →
        (∀ i j : Fin 7, i < j → ⟪Sphere.Work.M529.centerZ δ i,
          Sphere.Work.M529.centerZ δ j⟫ = codeM + δ →
            edgeD (Sphere.Work.M529.centerZ δ) v i j = 0) →
        c0 * δ * ‖v‖ ^ 2 ≤
          secondVar (softExp s) (Sphere.Work.M529.centerZ δ) v +
            ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
              Sphere.Work.M529.centerW s δ i j *
                (2 * ⟪v i, v j⟫ - (codeM + δ) * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)) := by
    intro ρ hρ
    exact hsecond δ hδ hδs' ρ hρ
  obtain ⟨L, hLinj, hLrange, D, hDK, hDg, hDa, hDc⟩ :=
    center_localData hM521 hM523 hδ hδM hc hs1pos hρle hc0 hcfg hmax hfull hrow hpc hsecondδ
  have hKcomp : IsCompact D.K := by rw [hDK]; exact isCompact_Icc
  obtain ⟨r, hr0, h0, hh0pos, hball⟩ := D3.uniform_local_criterion D
  refine ⟨L, r, max (1 / h0) 1 + 1, hLinj, hLrange, hr0, ?_⟩
  intro H hH s hs
  have hHpos : 0 < H := by
    have : (1 : ℝ) ≤ H := by
      have := le_trans (le_max_right (1 / h0) 1) (by linarith : (max (1 / h0) 1) ≤ H)
      linarith
    linarith
  have hh0 : (1 / H) < h0 := by
    have h1 : 1 / h0 < H := by
      have hbase : max (1 / h0) 1 ≤ H := by linarith
      have hmax : 1 / h0 ≤ max (1 / h0) 1 := le_max_left _ _
      linarith
    rw [div_lt_iff₀ hHpos]
    have h2 := (div_lt_iff₀ hh0pos).mp h1
    simpa [mul_comm] using h2
  have hhpos : 0 < (1 / H) := by positivity
  have hsK : s ∈ D.K := by rw [hDK]; exact hs
  obtain ⟨x0, hx0r, hmin0, huniq0⟩ := hball s hsK (1 / H) ⟨hhpos, hh0⟩
  refine ⟨x0, hx0r, ?_, ?_⟩
  · have hone : (1 : ℝ) / (1 / H) = H := by field_simp [hHpos.ne']
    have hF_eq : Fpen (softExp s) (Zc δ) L (codeM + δ) c H =
        highPenalty (D.g s) D.a D.c H := by
      rw [hDg, hDa, hDc, Fpen, hZeq]
      rfl
    simpa [hF_eq, hone] using hmin0
  · intro z hz
    have hone : (1 : ℝ) / (1 / H) = H := by field_simp [hHpos.ne']
    have hF_eq : Fpen (softExp s) (Zc δ) L (codeM + δ) c H =
        highPenalty (D.g s) D.a D.c H := by
      rw [hDg, hDa, hDc, Fpen, hZeq]
      rfl
    have hz' : minimizesBall (highPenalty (D.g s) D.a D.c (1 / (1 / H))) r z := by
      simpa [hF_eq, hone] using hz
    exact huniq0 z hz'

/-- Unique ball minimizer on the mirror-vertex branch, uniformly in the
exponent window. -/
theorem vertex_ball_unique
    (hM521 : M521) (hM523 : M523) (hM524 : M524) :
    ∃ δ0 > 0, ∀ δ, 0 < δ → δ < δ0 → ∀ c : ℝ, 0 < c →
      let ρ0 := sevenRho0 hM523 hM524
      let s1 := sevenThreshold + (ρ0 - 1) * δ
      let s2 := sevenThreshold + (ρ0 + 1) * δ
      ∃ (L : Vec 11 →ₗ[ℝ] Points 7) (r H0 : ℝ),
        Function.Injective L ∧ Set.range L = {v | normalSlice (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ))) v} ∧ 0 < r ∧
        ∀ H ≥ H0, ∀ s ∈ Set.Icc s1 s2,
          ∃ x0 : Vec 11, ‖x0‖ ≤ r ∧
            minimizesBall (Fpen (softExp s) (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ))) L (codeM + δ) c H) r x0 ∧
            ∀ z : Vec 11, minimizesBall (Fpen (softExp s) (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ))) L (codeM + δ) c H) r z →
              z = x0 := by
  classical
  let ρ0 := sevenRho0 hM523 hM524
  let ρL := ρ0 - 1
  let ρU := ρ0 + 1
  have hρle : ρL ≤ ρU := by dsimp [ρL, ρU]; linarith
  obtain ⟨δg, hδg, hgeom⟩ := M3Win.vertex_window_geometry
  obtain ⟨δp, hδp, hpcall⟩ := M6.positiveContact7_vertex_window_proved hM521 hM523 hM524
  obtain ⟨δsurj, hδsurj, hsurj11all⟩ :=
    M3Win.eventually_nhdsGT_iff_exists.mp Sphere.Work.M529.vertexZ_rowMap11_surj
  obtain ⟨δact, hδact, hactall⟩ :=
    M3Win.eventually_nhdsGT_iff_exists.mp Sphere.Work.M529.vertexZ_active_eventually
  have hs7pos : 0 < sevenThreshold := sevenThreshold_pos hM523
  let Rρ : ℝ := |ρL| + |ρU| + 1
  have hRρ : 0 < Rρ := by dsimp [Rρ]; positivity
  let δpos : ℝ := sevenThreshold / (2 * Rρ)
  have hδpos : 0 < δpos := by dsimp [δpos]; positivity
  let δq : ℝ := (1 / 4 - codeM) / 2
  have hδq : 0 < δq := by
    dsimp [δq]
    have := Sphere.Proofs.M526Work.codeM_quarter
    linarith
  let δ0 : ℝ := min (min (min (min δg δp) (min δsurj δact)) δpos) δq
  have hδ0 : 0 < δ0 := by
    dsimp [δ0]
    refine lt_min (lt_min (lt_min (lt_min hδg hδp) (lt_min hδsurj hδact)) hδpos) hδq
  refine ⟨δ0, hδ0, ?_⟩
  intro δ hδ hδlt c hc
  dsimp only
  have hδg' : δ < δg := lt_of_lt_of_le hδlt
    ((min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hδp' : δ < δp := lt_of_lt_of_le hδlt
    ((min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  have hδs' : δ < δsurj := lt_of_lt_of_le hδlt
    ((min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hδa' : δ < δact := lt_of_lt_of_le hδlt
    ((min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hδpos' : δ < δpos := lt_of_lt_of_le hδlt
    ((min_le_left _ _).trans (min_le_right _ _))
  have hδq' : δ < δq := lt_of_lt_of_le hδlt (min_le_right _ _)
  obtain ⟨hcfg0, hmax0, hfull0, hrow0, htype0⟩ := hgeom δ hδ hδg'
  have hδM : codeM + δ < 1 / 4 := by
    dsimp [δq] at hδq'
    linarith [Sphere.Proofs.M526Work.codeM_quarter]
  have hZveq : gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)) = Sphere.Work.M529.vertexZ δ := by
    unfold Sphere.Work.M529.vertexZ
    have hw : Sphere.Proofs.M529Work.Geo.vertexWidth δ =
        Sphere.Proofs.M527Work.vertexWidth δ := rfl
    simp [Sphere.Proofs.M527Work.vertexWidth, hw]
  have hcfg : Configuration (Sphere.Work.M529.vertexZ δ) := by
    simpa [hZveq] using hcfg0
  have hmax : MaxLe (Sphere.Work.M529.vertexZ δ) (codeM + δ) := by
    simpa [hZveq] using hmax0
  have hfull : FullRank (Sphere.Work.M529.vertexZ δ) := by
    simpa [hZveq] using hfull0
  have hrow : RowFull (Sphere.Work.M529.vertexZ δ) (codeM + δ) := by
    simpa [hZveq] using hrow0
  have hs1pos : 0 < sevenThreshold + ρL * δ := by
    have hρabs : |ρL| ≤ Rρ := by
      dsimp [Rρ]; have := le_abs_self ρU; have := abs_nonneg ρU; linarith
    have hprod : |ρL| * δ < sevenThreshold / 2 := by
      have h1 : |ρL| * δ ≤ Rρ * δ := mul_le_mul_of_nonneg_right hρabs hδ.le
      have h2 : Rρ * δ < sevenThreshold / 2 := by
        have := (lt_div_iff₀ (by positivity : 0 < 2 * Rρ)).mp hδpos'
        nlinarith
      linarith
    have hlow : -(|ρL| * δ) ≤ ρL * δ := by
      calc -(|ρL| * δ) = -|ρL| * δ := by ring
        _ ≤ ρL * δ := mul_le_mul_of_nonneg_right (neg_abs_le ρL) hδ.le
    linarith
  have hpc : ∀ s ∈ Set.Icc (sevenThreshold + ρL * δ) (sevenThreshold + ρU * δ),
      positiveContact7 (Sphere.Work.M529.vertexZ δ) (codeM + δ) (softExp s) := by
    intro s hs
    let ρ : ℝ := (s - sevenThreshold) / δ
    have hs_eq : s = sevenThreshold + ρ * δ := by
      dsimp [ρ]; field_simp [hδ.ne']; ring
    have hρmem : ρ ∈ Set.Icc ρL ρU := by
      dsimp [ρ]
      constructor
      · rw [le_div_iff₀ hδ]; linarith [hs.1]
      · rw [div_le_iff₀ hδ]; linarith [hs.2]
    have h := hpcall δ hδ hδp' ρ hρmem
    have h' : positiveContact7 (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ))) (codeM + δ) (softExp (sevenThreshold + ρ * δ)) := h
    rw [← hs_eq] at h'
    simpa [hZveq] using h'
  have hsurj11 := hsurj11all δ hδ hδs'
  have hact := hactall δ hδ hδa'
  obtain ⟨L, hLinj, hLrange, D, hDK, hDg, hDa, hDc⟩ :=
    vertex_localData hδ hδM hc hs1pos hρle hcfg hmax hfull hrow hsurj11 hact hpc
  have hKcomp : IsCompact D.K := by rw [hDK]; exact isCompact_Icc
  obtain ⟨r, hr0, h0, hh0pos, hball⟩ := D3.uniform_local_criterion D
  refine ⟨L, r, max (1 / h0) 1 + 1, hLinj, hLrange, hr0, ?_⟩
  intro H hH s hs
  have hHpos : 0 < H := by
    have : (1 : ℝ) ≤ H := by
      have := le_trans (le_max_right (1 / h0) 1) (by linarith : (max (1 / h0) 1) ≤ H)
      linarith
    linarith
  have hh0 : (1 / H) < h0 := by
    have h1 : 1 / h0 < H := by
      have hbase : max (1 / h0) 1 ≤ H := by linarith
      have hmax : 1 / h0 ≤ max (1 / h0) 1 := le_max_left _ _
      linarith
    rw [div_lt_iff₀ hHpos]
    have h2 := (div_lt_iff₀ hh0pos).mp h1
    simpa [mul_comm] using h2
  have hhpos : 0 < (1 / H) := by positivity
  have hsK : s ∈ D.K := by rw [hDK]; exact hs
  obtain ⟨x0, hx0r, hmin0, huniq0⟩ := hball s hsK (1 / H) ⟨hhpos, hh0⟩
  refine ⟨x0, hx0r, ?_, ?_⟩
  · have hone : (1 : ℝ) / (1 / H) = H := by field_simp [hHpos.ne']
    have hF_eq : Fpen (softExp s) (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ))) L (codeM + δ) c H =
        highPenalty (D.g s) D.a D.c H := by
      rw [hDg, hDa, hDc, Fpen, hZveq]
      rfl
    simpa [hF_eq, hone] using hmin0
  · intro z hz
    have hone : (1 : ℝ) / (1 / H) = H := by field_simp [hHpos.ne']
    have hF_eq : Fpen (softExp s) (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ))) L (codeM + δ) c H =
        highPenalty (D.g s) D.a D.c H := by
      rw [hDg, hDa, hDc, Fpen, hZveq]
      rfl
    have hz' : minimizesBall (highPenalty (D.g s) D.a D.c (1 / (1 / H))) r z := by
      simpa [hF_eq, hone] using hz
    exact huniq0 z hz'

end Sphere.Proofs.M528Work.M5
