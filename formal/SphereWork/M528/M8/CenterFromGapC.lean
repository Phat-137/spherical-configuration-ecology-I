import SphereWork.M528.M8.FinalConditional
import SphereWork.M528.M8.BranchReduction

/-!
# Centre branch local type from the annulus gap `GapC`

Extracts the centre half of `M5.glue_branches_final`: the geometric package
(`M3Win.center_window_geometry`), the uniform ball-minimizer uniqueness
(`M5.center_ball_unique`) and uniform collision-freeness
(`M4Q.collision_free_window`) are combined with `GapC` alone to produce
`CenterLocalType`.  This lets the centre branch be closed independently of
the vertex branch.
-/

set_option maxHeartbeats 8000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M8

open Sphere Sphere.Tasks
open Sphere.Proofs.M528Work
open Sphere.Proofs.M528Work.M3P
open Sphere.Proofs.M528Work.D3
open Sphere.Proofs.M528Work.M5

/-- Centre-branch local type preservation from the annulus gap `GapC`. -/
theorem centerLocalType_of_gapC
    (hM501 : M501) (hM521 : M521) (hM523 : M523) (hM524 : M524)
    {c : ℝ} (hc : 0 < c) (hgap_c : GapC c hM523 hM524) :
    CenterLocalType c hM523 hM524 := by
  classical
  let ρ0 := sevenRho0 hM523 hM524
  let s1f : ℝ → ℝ := fun δ => sevenThreshold + (ρ0 - 1) * δ
  let s2f : ℝ → ℝ := fun δ => sevenThreshold + (ρ0 + 1) * δ
  let Zcf : ℝ → Points 7 := fun δ => Sphere.Proofs.M526Work.center (codeM + δ)
  have hcode : codeM < 1 / 4 := Sphere.Proofs.M526Work.codeM_quarter
  have hs7 : 0 < sevenThreshold := sevenThreshold_pos hM523
  -- geometry
  have hgeom_c : ∃ δ1 > 0, ∀ δ, 0 < δ → δ < δ1 →
      Configuration (Zcf δ) ∧ MaxLe (Zcf δ) (codeM + δ) ∧
        FullRank (Zcf δ) ∧ HasType (Zcf δ) C3v [1, 3, 3] := by
    obtain ⟨δ1, hδ1, h⟩ := M3Win.center_window_geometry
    refine ⟨δ1, hδ1, fun δ hδ hlt => ?_⟩
    obtain ⟨a, b, c', d, e⟩ := h δ hδ hlt
    exact ⟨a, b, c', e⟩
  -- ball uniqueness data
  have hdata_c : ∃ δ2 > 0, ∀ δ, 0 < δ → δ < δ2 →
      ∃ (L : Vec 11 →ₗ[ℝ] Points 7) (r H0 : ℝ),
        Function.Injective L ∧ Set.range L = {v | normalSlice (Zcf δ) v} ∧ 0 < r ∧
        ∀ H ≥ H0, ∀ s ∈ Set.Icc (s1f δ) (s2f δ),
          ∃ x0 : Vec 11, ‖x0‖ ≤ r ∧
            minimizesBall (Fpen (softExp s) (Zcf δ) L (codeM + δ) c H) r x0 ∧
            ∀ z, minimizesBall (Fpen (softExp s) (Zcf δ) L (codeM + δ) c H) r z → z = x0 := by
    obtain ⟨δ2, hδ2, h⟩ := center_ball_unique hM521 hM523 hM524
    refine ⟨δ2, hδ2, fun δ hδ hlt => ?_⟩
    exact h δ hδ hlt c hc
  -- collision freeness
  have hfree_c : ∃ δf > 0, ∀ δ, 0 < δ → δ < δf → ∀ᶠ H in atTop,
      ∀ s ∈ Set.Icc (s1f δ) (s2f δ), ∀ Y ∈ KP,
        EH (softExp s) (codeM + δ) c H Y ≤ EH (softExp s) (codeM + δ) c H (Zcf δ) →
          Function.Injective Y := by
    obtain ⟨δg, hδg, hgeomg⟩ := M3Win.center_window_geometry
    let δf : ℝ := min δg (min (sevenThreshold / (2 * (|ρ0 - 1| + 1))) (1 / 2))
    have hδf : 0 < δf := by
      refine lt_min hδg (lt_min (div_pos hs7 (by positivity)) (by norm_num))
    refine ⟨δf, hδf, fun δ hδ hlt => ?_⟩
    have hδg' : δ < δg := lt_of_lt_of_le hlt (min_le_left _ _)
    have hδ1 : δ < sevenThreshold / (2 * (|ρ0 - 1| + 1)) :=
      lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))
    have hδ2 : δ < 1 / 2 :=
      lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨hcfg, hmax, -, -, -⟩ := hgeomg δ hδ hδg'
    have hs1pos : 0 < s1f δ := seven_window_pos hs7 hδ hδ1
    have hs12 : s1f δ ≤ s2f δ := by
      dsimp [s1f, s2f]
      nlinarith [hδ.le]
    have hMlt : codeM + δ < 1 := by
      have := hcode; linarith
    obtain ⟨Bz, hBz⟩ := energy_softExp_le (Zcf δ) hcfg.2 hs1pos hs12
    obtain ⟨H0, hH0⟩ := M4Q.collision_free_window (s1 := s1f δ) (s2 := s2f δ)
      (M := codeM + δ) (c := c) hs1pos hs12 hc hMlt hmax ⟨Bz, hBz⟩
    exact eventually_atTop.mpr ⟨H0, hH0⟩
  -- extract the gap
  obtain ⟨κgc, hκgc, δ3c, hδ3c, hgapc⟩ := hgap_c
  obtain ⟨δ1c, hδ1c, hgc⟩ := hgeom_c
  obtain ⟨δ2c, hδ2c, hdc⟩ := hdata_c
  obtain ⟨δfc, hδfc, hfreec⟩ := hfree_c
  let δ0 : ℝ := min (min (min δ1c δ2c) (min δ3c δfc)) (1 / 2)
  have hδ0pos : 0 < δ0 := by
    dsimp [δ0]
    exact lt_min (lt_min (lt_min hδ1c hδ2c) (lt_min hδ3c hδfc)) (by norm_num)
  refine ⟨κgc, hκgc, δ0, hδ0pos, ?_⟩
  intro δ hδpos hδlt
  have hδ1c' : δ < δ1c := lt_of_lt_of_le hδlt
    (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hδ2c' : δ < δ2c := lt_of_lt_of_le hδlt
    (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hδ3c' : δ < δ3c := lt_of_lt_of_le hδlt
    (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hδfc' : δ < δfc := lt_of_lt_of_le hδlt
    (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hδ1' : δ < 1 / 2 := lt_of_lt_of_le hδlt (min_le_right _ _)
  have hMlt : codeM + δ < 1 := by linarith
  obtain ⟨hZc_cfg, hZc_cap, hZc_full, hZc_type⟩ := hgc δ hδpos hδ1c'
  obtain ⟨Lc, rc, H0bc, hLc_inj, hLc_range, hrc, hbc⟩ := hdc δ hδpos hδ2c'
  let K : Set ℝ := Set.Icc (s1f δ) (s2f δ)
  have hball_c : ∀ᶠ H in atTop, ∀ s ∈ K, ∃ x0 : Vec 11, ‖x0‖ ≤ rc ∧
      minimizesBall (Fpen (softExp s) (Zcf δ) Lc (codeM + δ) c H) rc x0 ∧
      ∀ z, minimizesBall (Fpen (softExp s) (Zcf δ) Lc (codeM + δ) c H) rc z → z = x0 := by
    filter_upwards [eventually_ge_atTop H0bc] with H hH s hs
    exact hbc H hH s hs
  obtain ⟨rNear_c, hrNear_c, Htype_c, htypec⟩ :=
    local_branch_type_uniform_family (hM501 := hM501) (M := codeM + δ) (c := c)
      (hM := hMlt) (hc := hc) hZc_cfg hZc_cap hZc_full hLc_inj hLc_range
      hZc_type (K := K) (r := rc) hrc (hfreec δ hδpos hδfc') hball_c
  let r0c : ℝ := min (rNear_c / 4) (κgc * δ / 2)
  have hr0c_pos : 0 < r0c := lt_min (by positivity) (by positivity)
  have hr0c_le : r0c ≤ κgc * δ := by
    have h1 : r0c ≤ κgc * δ / 2 := min_le_right _ _
    nlinarith [mul_pos hκgc hδpos]
  obtain ⟨Hgc, hgapcδ⟩ := hgapc δ hδpos hδ3c' r0c hr0c_pos hr0c_le
  refine ⟨max Htype_c Hgc, ?_⟩
  intro H hH s hs Y hY hdist
  have hYcfg : Configuration Y := hY.1
  have hEH_le_c : EH (softExp s) (codeM + δ) c H Y ≤ EH (softExp s) (codeM + δ) c H (Zcf δ) :=
    hY.2 (Zcf δ) hZc_cfg
  have hHc : Htype_c ≤ H := le_trans (le_max_left _ _) hH
  have hHgc : Hgc ≤ H := le_trans (le_max_right _ _) hH
  by_contra hty
  have hdist_lt : dist (shape Y) (shape (Zcf δ)) < r0c := by
    by_contra hge
    push_neg at hge
    have hdist_le : dist (shape Y) (shape (Zcf δ)) ≤ κgc * δ := le_of_lt hdist
    have hgap := hgapcδ H hHgc s hs Y hYcfg hge hdist_le
    linarith
  have hclose : ∃ Q : O, ∃ σ : Equiv.Perm (Fin 7),
      ∀ i, ‖Zcf δ i - Q (Y (σ i))‖ < rNear_c := by
    have hd : dist (shape (Zcf δ)) (shape Y) < rNear_c := by
      rw [dist_comm]
      exact lt_of_lt_of_le hdist_lt ((min_le_left _ _).trans (by linarith [hrNear_c]))
    obtain ⟨Q, σ, hQ⟩ :=
      (shape_dist_le_iff (Zcf δ) Y (r := dist (shape (Zcf δ)) (shape Y)) dist_nonneg).mp le_rfl
    exact ⟨Q, σ, fun i => lt_of_le_of_lt (hQ i) hd⟩
  exact hty (htypec H hHc s hs Y hY hclose)

end Sphere.Proofs.M528Work.M8
