import SphereWork.M528.M8.VertexFromGapV
import SphereWork.M528.D1.UniformPenalty
import SphereWork.M528.M5.BranchBallData
import SphereWork.M528.M4Q.CollisionFree
import SphereWork.M528.M3Win.WindowGeometry

/-!
# Vertex local type from local rigidity of cap-minimizers

If on the critical window every cap-minimizer within a `κr * δ` shape-ball of
the mirror vertex `Zv δ` is congruent to `Zv δ`, then `VertexLocalType` holds.

The proof combines:

* `M2Final.vertex_branch_package` / `M5.vertex_ball_unique` /
  `M4Q.collision_free_window` and `local_branch_type_uniform_family` to get a
  radius `rNear` and threshold `Htype` such that every global capped minimizer
  whose shape is within `rNear` of `Zv` has type `Cs [1,1,1,2,2]`;
* `D1.uniform_eventuallyPenalty` applied to the predicate
  `P Y := dist(shape Y, Zv) < κ δ → dist(shape Y, Zv) < rNear`, which holds
  in a neighbourhood of every cap-minimizer by local rigidity (near `Zv`) or
  by separation of the other cap-minimizers (away from `Zv`).
-/

set_option maxHeartbeats 4000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.CPV

open Sphere Sphere.Tasks
open Sphere.Proofs.M528Work
open Sphere.Proofs.M528Work.M3P
open Sphere.Proofs.M528Work.M5
open Sphere.Proofs.M528Work.D1
open Sphere.Proofs.M528Work.M4Q
open Sphere.Proofs.M528Work.D3

/-- Vertex local type preservation from local rigidity of cap-minimizers on the
critical window. -/
theorem vertexLocalType_of_local_rigidity
    (hM501 : M501) (hM521 : M521) (hM523 : M523) (hM524 : M524)
    {c : ℝ} (hc : 0 < c)
    (hrigid : ∃ κr > 0, ∃ δr > 0, ∀ δ, 0 < δ → δ < δr →
      ∀ s ∈ Set.Icc (sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ)
          (sevenThreshold + (sevenRho0 hM523 hM524 + 1) * δ),
      ∀ X : Points 7, capMin (softExp s) (codeM + δ) X →
        dist (shape X) (shape (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)))) < κr * δ →
        shape X = shape (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)))) :
    Sphere.Proofs.M528Work.M8.VertexLocalType c hM523 hM524 := by
  classical
  obtain ⟨κr, hκr, δr, hδr, hrigid⟩ := hrigid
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
    obtain ⟨H0, hH0⟩ := collision_free_window (s1 := s1f δ) (s2 := s2f δ)
      (M := codeM + δ) (c := c) hs1pos hs12 hc hMlt hmax ⟨Bz, hBz⟩
    exact eventually_atTop.mpr ⟨H0, hH0⟩
  obtain ⟨δ1v, hδ1v, hgv⟩ := hgeom_v
  obtain ⟨δ2v, hδ2v, hdv⟩ := hdata_v
  obtain ⟨δfv, hδfv, hfreev⟩ := hfree_v
  let δwin : ℝ := sevenThreshold / (2 * (|ρ0 - 1| + 1))
  have hδwin : 0 < δwin := div_pos hs7 (by positivity)
  let κ : ℝ := κr / 2
  have hκpos : 0 < κ := by dsimp [κ]; linarith
  have hκlt : κ < κr := by dsimp [κ]; linarith
  let δ0 : ℝ := min (min (min (min δ1v δ2v) δr) (min δfv δwin)) (1 / 2)
  have hδ0pos : 0 < δ0 := by
    refine lt_min (lt_min (lt_min (lt_min hδ1v hδ2v) hδr)
      (lt_min hδfv hδwin)) (by norm_num)
  refine ⟨κ, hκpos, δ0, hδ0pos, ?_⟩
  intro δ hδpos hδlt
  have hδ1v' : δ < δ1v := lt_of_lt_of_le hδlt
    ((((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans
      (min_le_left _ _))
  have hδ2v' : δ < δ2v := lt_of_lt_of_le hδlt
    ((((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans
      (min_le_right _ _))
  have hδr' : δ < δr := lt_of_lt_of_le hδlt
    (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hδfv' : δ < δfv := lt_of_lt_of_le hδlt
    (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hδwin' : δ < δwin := lt_of_lt_of_le hδlt
    (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hδ1' : δ < 1 / 2 := lt_of_lt_of_le hδlt (min_le_right _ _)
  have hMlt : codeM + δ < 1 := by linarith
  obtain ⟨hZv_cfg, hZv_cap, hZv_full, hZv_type⟩ := hgv δ hδpos hδ1v'
  obtain ⟨Lv, rv, H0bv, hLv_inj, hLv_range, hrv, hbv⟩ := hdv δ hδpos hδ2v'
  let K : Set ℝ := Set.Icc (s1f δ) (s2f δ)
  have hs1pos : 0 < s1f δ := seven_window_pos hs7 hδpos hδwin'
  have hs12 : s1f δ ≤ s2f δ := by
    dsimp [s1f, s2f]
    nlinarith [hδpos.le]
  have hball_v : ∀ᶠ H in atTop, ∀ s ∈ K, ∃ x0 : Vec 11, ‖x0‖ ≤ rv ∧
      minimizesBall (Fpen (softExp s) (Zvf δ) Lv (codeM + δ) c H) rv x0 ∧
      ∀ z, minimizesBall (Fpen (softExp s) (Zvf δ) Lv (codeM + δ) c H) rv z → z = x0 := by
    filter_upwards [eventually_ge_atTop H0bv] with H hH s hs
    exact hbv H hH s hs
  obtain ⟨rNear_v, hrNear_v, Htype_v, htypev⟩ :=
    local_branch_type_uniform_family (hM501 := hM501) (M := codeM + δ) (c := c)
      (hM := hMlt) (hc := hc) hZv_cfg hZv_cap hZv_full hLv_inj hLv_range
      hZv_type (K := K) (r := rv) hrv (hfreev δ hδpos hδfv') hball_v
  -- eventual localization of capped minimizers within the `κ δ` ball
  let P : Points 7 → Prop := fun Y =>
    dist (shape Y) (shape (Zvf δ)) < κ * δ → dist (shape Y) (shape (Zvf δ)) < rNear_v
  have hP : ∀ s ∈ K, ∀ X : Points 7, capMin (softExp s) (codeM + δ) X →
      ∀ᶠ Y in 𝓝 X, P Y := by
    intro s hs X hXcap
    by_cases hclose : dist (shape X) (shape (Zvf δ)) < κr * δ
    · have hsh := hrigid δ hδpos hδr' s hs X hXcap hclose
      have hcont : Continuous (fun Y : Points 7 =>
          dist (shape Y) (shape (Zvf δ))) :=
        Sphere.Proofs.M528Work.M522.cont_shape_dist (Zvf δ)
      have hval : dist (shape X) (shape (Zvf δ)) < rNear_v := by
        rw [hsh]; simpa [Zvf] using hrNear_v
      filter_upwards [hcont.continuousAt.eventually (Iio_mem_nhds hval)] with Y hY
      intro _
      exact hY
    · have hfar : κr * δ ≤ dist (shape X) (shape (Zvf δ)) := le_of_not_gt hclose
      have hε : 0 < (κr - κ) * δ := mul_pos (by linarith) hδpos
      filter_upwards [Metric.ball_mem_nhds X hε] with Y hY hYclose
      have hdXY : dist (shape Y) (shape X) < (κr - κ) * δ := by
        calc dist (shape Y) (shape X) ≤ dist Y X :=
              Sphere.Proofs.M528Work.M522.dist_shape_le Y X
          _ < (κr - κ) * δ := by
              simpa [Metric.mem_ball, dist_comm] using hY
      have htri : dist (shape X) (shape (Zvf δ)) ≤
          dist (shape X) (shape Y) + dist (shape Y) (shape (Zvf δ)) :=
        dist_triangle _ _ _
      rw [dist_comm (shape X) (shape Y)] at htri
      have : κ * δ < dist (shape Y) (shape (Zvf δ)) := by
        have heq : κr * δ - (κr - κ) * δ = κ * δ := by ring
        linarith
      linarith
  have hevH := uniform_eventuallyPenalty hs1pos hs12 hc hMlt
    (Zvf δ) hZv_cfg hZv_cap P hP
  rw [Filter.eventually_atTop] at hevH
  obtain ⟨H0P, hH0P⟩ := hevH
  refine ⟨max H0P Htype_v, ?_⟩
  intro H hH s hs Y hYmin hYdist
  have hHP : H0P ≤ H := le_trans (le_max_left _ _) hH
  have hHtype : Htype_v ≤ H := le_trans (le_max_right _ _) hH
  have hYclose : dist (shape Y) (shape (Zvf δ)) < rNear_v :=
    hH0P H hHP s hs Y hYmin hYdist
  have hsup : ∃ (Q : O) (σ : Equiv.Perm (Fin 7)),
      ∀ i, ‖Zvf δ i - Q (Y (σ i))‖ < rNear_v := by
    have hd : dist (shape (Zvf δ)) (shape Y) < rNear_v := by
      rwa [dist_comm]
    obtain ⟨Q, σ, hQ⟩ := (shape_dist_le_iff (Zvf δ) Y dist_nonneg).mp le_rfl
    exact ⟨Q, σ, fun i => lt_of_le_of_lt (hQ i) hd⟩
  exact htypev H hHtype s hs Y hYmin hsup

end Sphere.Proofs.M528Work.CPV
