import SphereWork.M528.M8.FinalConditional
import SphereWork.M528.M8.BranchReduction

/-!
# Vertex branch local type from the annulus gap `GapV`

Extracts the vertex half of `M5.glue_branches_final`: the geometric package
(`M3Win.vertex_window_geometry`), the uniform ball-minimizer uniqueness
(`M5.vertex_ball_unique`) and uniform collision-freeness
(`M4Q.collision_free_window`) are combined with `GapV` alone to produce
`VertexLocalType`.  This lets the vertex branch be closed independently of
the centre branch.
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

/-- Vertex-branch local type preservation from the annulus gap `GapV`. -/
theorem vertexLocalType_of_gapV
    (hM501 : M501) (hM521 : M521) (hM523 : M523) (hM524 : M524)
    {c : ℝ} (hc : 0 < c) (hgap_v : GapV c hM523 hM524) :
    VertexLocalType c hM523 hM524 := by
  classical
  let ρ0 := sevenRho0 hM523 hM524
  let s1f : ℝ → ℝ := fun δ => sevenThreshold + (ρ0 - 1) * δ
  let s2f : ℝ → ℝ := fun δ => sevenThreshold + (ρ0 + 1) * δ
  let Zvf : ℝ → Points 7 := fun δ =>
    gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ))
  have hcode : codeM < 1 / 4 := Sphere.Proofs.M526Work.codeM_quarter
  have hs7 : 0 < sevenThreshold := sevenThreshold_pos hM523
  -- geometry
  have hgeom_v : ∃ δ1 > 0, ∀ δ, 0 < δ → δ < δ1 →
      Configuration (Zvf δ) ∧ MaxLe (Zvf δ) (codeM + δ) ∧
        FullRank (Zvf δ) ∧ HasType (Zvf δ) Cs [1, 1, 1, 2, 2] := by
    obtain ⟨δ1, hδ1, h⟩ := M3Win.vertex_window_geometry
    refine ⟨δ1, hδ1, fun δ hδ hlt => ?_⟩
    obtain ⟨a, b, c', d, e⟩ := h δ hδ hlt
    exact ⟨a, b, c', e⟩
  -- ball uniqueness data
  have hdata_v : ∃ δ2 > 0, ∀ δ, 0 < δ → δ < δ2 →
      ∃ (L : Vec 11 →ₗ[ℝ] Points 7) (r H0 : ℝ),
        Function.Injective L ∧ Set.range L = {v | normalSlice (Zvf δ) v} ∧ 0 < r ∧
        ∀ H ≥ H0, ∀ s ∈ Set.Icc (s1f δ) (s2f δ),
          ∃ x0 : Vec 11, ‖x0‖ ≤ r ∧
            minimizesBall (Fpen (softExp s) (Zvf δ) L (codeM + δ) c H) r x0 ∧
            ∀ z, minimizesBall (Fpen (softExp s) (Zvf δ) L (codeM + δ) c H) r z → z = x0 := by
    obtain ⟨δ2, hδ2, h⟩ := vertex_ball_unique hM521 hM523 hM524
    refine ⟨δ2, hδ2, fun δ hδ hlt => ?_⟩
    exact h δ hδ hlt c hc
  -- collision freeness
  have hfree_v : ∃ δf > 0, ∀ δ, 0 < δ → δ < δf → ∀ᶠ H in atTop,
      ∀ s ∈ Set.Icc (s1f δ) (s2f δ), ∀ Y ∈ KP,
        EH (softExp s) (codeM + δ) c H Y ≤ EH (softExp s) (codeM + δ) c H (Zvf δ) →
          Function.Injective Y := by
    obtain ⟨δg, hδg, hgeomg⟩ := M3Win.vertex_window_geometry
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
    obtain ⟨Bz, hBz⟩ := energy_softExp_le (Zvf δ) hcfg.2 hs1pos hs12
    obtain ⟨H0, hH0⟩ := M4Q.collision_free_window (s1 := s1f δ) (s2 := s2f δ)
      (M := codeM + δ) (c := c) hs1pos hs12 hc hMlt hmax ⟨Bz, hBz⟩
    exact eventually_atTop.mpr ⟨H0, hH0⟩
  -- extract the gap
  obtain ⟨κgv, hκgv, δ3v, hδ3v, hgapv⟩ := hgap_v
  obtain ⟨δ1v, hδ1v, hgv⟩ := hgeom_v
  obtain ⟨δ2v, hδ2v, hdv⟩ := hdata_v
  obtain ⟨δfv, hδfv, hfreev⟩ := hfree_v
  let δ0 : ℝ := min (min (min δ1v δ2v) (min δ3v δfv)) (1 / 2)
  have hδ0pos : 0 < δ0 := by
    dsimp [δ0]
    exact lt_min (lt_min (lt_min hδ1v hδ2v) (lt_min hδ3v hδfv)) (by norm_num)
  refine ⟨κgv, hκgv, δ0, hδ0pos, ?_⟩
  intro δ hδpos hδlt
  have hδ1v' : δ < δ1v := lt_of_lt_of_le hδlt
    (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hδ2v' : δ < δ2v := lt_of_lt_of_le hδlt
    (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hδ3v' : δ < δ3v := lt_of_lt_of_le hδlt
    (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hδfv' : δ < δfv := lt_of_lt_of_le hδlt
    (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hδ1' : δ < 1 / 2 := lt_of_lt_of_le hδlt (min_le_right _ _)
  have hMlt : codeM + δ < 1 := by linarith
  obtain ⟨hZv_cfg, hZv_cap, hZv_full, hZv_type⟩ := hgv δ hδpos hδ1v'
  obtain ⟨Lv, rv, H0bv, hLv_inj, hLv_range, hrv, hbv⟩ := hdv δ hδpos hδ2v'
  let K : Set ℝ := Set.Icc (s1f δ) (s2f δ)
  have hball_v : ∀ᶠ H in atTop, ∀ s ∈ K, ∃ x0 : Vec 11, ‖x0‖ ≤ rv ∧
      minimizesBall (Fpen (softExp s) (Zvf δ) Lv (codeM + δ) c H) rv x0 ∧
      ∀ z, minimizesBall (Fpen (softExp s) (Zvf δ) Lv (codeM + δ) c H) rv z → z = x0 := by
    filter_upwards [eventually_ge_atTop H0bv] with H hH s hs
    exact hbv H hH s hs
  obtain ⟨rNear_v, hrNear_v, Htype_v, htypev⟩ :=
    local_branch_type_uniform_family (hM501 := hM501) (M := codeM + δ) (c := c)
      (hM := hMlt) (hc := hc) hZv_cfg hZv_cap hZv_full hLv_inj hLv_range
      hZv_type (K := K) (r := rv) hrv (hfreev δ hδpos hδfv') hball_v
  let r0v : ℝ := min (rNear_v / 4) (κgv * δ / 2)
  have hr0v_pos : 0 < r0v := lt_min (by positivity) (by positivity)
  have hr0v_le : r0v ≤ κgv * δ := by
    have h1 : r0v ≤ κgv * δ / 2 := min_le_right _ _
    nlinarith [mul_pos hκgv hδpos]
  obtain ⟨Hgv, hgapvδ⟩ := hgapv δ hδpos hδ3v' r0v hr0v_pos hr0v_le
  refine ⟨max Htype_v Hgv, ?_⟩
  intro H hH s hs Y hY hdist
  have hYcfg : Configuration Y := hY.1
  have hEH_le_v : EH (softExp s) (codeM + δ) c H Y ≤ EH (softExp s) (codeM + δ) c H (Zvf δ) :=
    hY.2 (Zvf δ) hZv_cfg
  have hHv : Htype_v ≤ H := le_trans (le_max_left _ _) hH
  have hHgv : Hgv ≤ H := le_trans (le_max_right _ _) hH
  by_contra hty
  have hdist_lt : dist (shape Y) (shape (Zvf δ)) < r0v := by
    by_contra hge
    push_neg at hge
    have hdist_le : dist (shape Y) (shape (Zvf δ)) ≤ κgv * δ := le_of_lt hdist
    have hgap := hgapvδ H hHgv s hs Y hYcfg hge hdist_le
    linarith
  have hclose : ∃ Q : O, ∃ σ : Equiv.Perm (Fin 7),
      ∀ i, ‖Zvf δ i - Q (Y (σ i))‖ < rNear_v := by
    have hd : dist (shape (Zvf δ)) (shape Y) < rNear_v := by
      rw [dist_comm]
      exact lt_of_lt_of_le hdist_lt ((min_le_left _ _).trans (by linarith [hrNear_v]))
    obtain ⟨Q, σ, hQ⟩ :=
      (shape_dist_le_iff (Zvf δ) Y (r := dist (shape (Zvf δ)) (shape Y)) dist_nonneg).mp le_rfl
    exact ⟨Q, σ, fun i => lt_of_le_of_lt (hQ i) hd⟩
  exact hty (htypev H hHv s hs Y hY hclose)

end Sphere.Proofs.M528Work.M8
