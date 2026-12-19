import SphereWork.M528.M5.GlueFinal
import SphereWork.M528.M5.BranchBallData
import SphereWork.M528.M3Win.WindowGeometry
import SphereWork.M528.M4Q.CollisionFree

/-!
# Final assembly of `D1.uniform_local_type_branches`

Geometry, uniform ball uniqueness and uniform collision-freeness are supplied
here and fed into `M5.glue_branches_final`; the two annulus energy-gap
hypotheses are parameters of the assembly theorem.
-/

set_option maxHeartbeats 8000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M5

open Sphere Sphere.Tasks
open Sphere.Proofs.M528Work Sphere.Proofs.M528Work.M3P

/-- Bound on the soft-exponential energy of any unit configuration on a compact
positive exponent window. -/
lemma energy_softExp_le (Z : Points 7) (hZ : ∀ i, ‖Z i‖ = 1)
    {s1 s2 : ℝ} (hs1 : 0 < s1) (hs12 : s1 ≤ s2) :
    ∃ Bz : ℝ, ∀ s ∈ Set.Icc s1 s2, Energy (dot (softExp s)) Z ≤ Bz := by
  refine ⟨49 * ((Real.exp s2 + 1) / s1), fun s hs => ?_⟩
  have hs0 : 0 < s := lt_of_lt_of_le hs1 hs.1
  have hmem : ∀ i j : Fin 7, |⟪Z i, Z j⟫| ≤ 1 := by
    intro i j
    have h1 := abs_real_inner_le_norm (Z i) (Z j)
    rw [hZ i, hZ j, mul_one] at h1
    exact h1
  have hbound : ∀ t : ℝ, |t| ≤ 1 → |softExp s t| ≤ (Real.exp s2 + 1) / s1 := by
    intro t ht
    have ht' := abs_le.mp ht
    have hsle : s ≤ s2 := hs.2
    have hst_le : s * t ≤ s2 := by nlinarith [hs0, ht'.2, hs1]
    have hexp_le : Real.exp (s * t) ≤ Real.exp s2 := Real.exp_le_exp.mpr hst_le
    have hexp_pos : 0 < Real.exp (s * t) := Real.exp_pos _
    have habs : |softExp s t| = |Real.exp (s * t) - 1| / s := by
      unfold softExp
      rw [abs_div, abs_of_pos hs0]
    rw [habs]
    have hnum : |Real.exp (s * t) - 1| ≤ Real.exp s2 + 1 := by
      rw [abs_le]
      constructor <;> linarith
    calc |Real.exp (s * t) - 1| / s
        ≤ (Real.exp s2 + 1) / s := by
          exact div_le_div_of_nonneg_right hnum hs0.le
      _ ≤ (Real.exp s2 + 1) / s1 := by
          rw [div_le_div_iff₀ hs0 hs1]
          exact mul_le_mul_of_nonneg_left hs.1 (by positivity)
  unfold Energy dot
  have hstep : (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
        softExp s ⟪Z i, Z j⟫)
      ≤ ∑ i : Fin 7, ∑ _j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
          ((Real.exp s2 + 1) / s1) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have h := hbound ⟪Z i, Z j⟫ (hmem i j)
    exact le_trans (le_abs_self _) h
  have hcard : ∀ i : Fin 7,
      (Finset.univ.filter (fun j : Fin 7 => i < j)).card ≤ 7 := by
    intro i
    calc _ ≤ Fintype.card (Fin 7) := Finset.card_le_univ _
      _ = 7 := by simp
  have hstep2 : (∑ i : Fin 7, ∑ _j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
        ((Real.exp s2 + 1) / s1))
      ≤ 49 * ((Real.exp s2 + 1) / s1) := by
    calc (∑ i : Fin 7, ∑ _j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
            ((Real.exp s2 + 1) / s1))
        ≤ ∑ _i : Fin 7, 7 * ((Real.exp s2 + 1) / s1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard i) (by positivity)
      _ = 49 * ((Real.exp s2 + 1) / s1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  exact le_trans hstep hstep2

/-- Threshold lemma: on a window `s7 + (ρ0-1)δ, s7 + (ρ0+1)δ` with `δ` small,
the left endpoint is positive. -/
lemma seven_window_pos {δ ρ0 : ℝ} (hs7 : 0 < sevenThreshold)
    (hδ : 0 < δ) (hδlt : δ < sevenThreshold / (2 * (|ρ0 - 1| + 1))) :
    0 < sevenThreshold + (ρ0 - 1) * δ := by
  have hρ : |ρ0 - 1| ≤ |ρ0 - 1| + 1 := by
    have := abs_nonneg (ρ0 - 1); linarith
  have hprod : |ρ0 - 1| * δ < sevenThreshold / 2 := by
    have h1 : |ρ0 - 1| * δ ≤ (|ρ0 - 1| + 1) * δ :=
      mul_le_mul_of_nonneg_right hρ hδ.le
    have h2 : (|ρ0 - 1| + 1) * δ < sevenThreshold / 2 := by
      have hden : 0 < 2 * (|ρ0 - 1| + 1) := by positivity
      have := (lt_div_iff₀ hden).mp hδlt
      nlinarith
    linarith
  have hlow : -(|ρ0 - 1| * δ) ≤ (ρ0 - 1) * δ := by
    calc -(|ρ0 - 1| * δ) = -|ρ0 - 1| * δ := by ring
      _ ≤ (ρ0 - 1) * δ := mul_le_mul_of_nonneg_right (neg_abs_le _) hδ.le
  linarith

/-- Assembly theorem: `D1.uniform_local_type_branches` from the two branch
annulus energy gaps. -/
theorem uniform_local_type_branches_proved
    (hM501 : M501) (hM509 : M509) (hM512 : M512)
    (hM518 : M518) (hM520 : M520) (hM521 : M521)
    (hM523 : M523) (hM524 : M524) (hM525 : M525)
    {c : ℝ} (hc : 0 < c)
    (hgap_c : ∃ κg > 0, ∃ δ3 > 0, ∀ δ, 0 < δ → δ < δ3 → ∀ r0 > 0, r0 ≤ κg * δ →
      ∃ H0 : ℝ, ∀ H ≥ H0,
        ∀ s ∈ Set.Icc (sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ)
          (sevenThreshold + (sevenRho0 hM523 hM524 + 1) * δ),
        ∀ Y : Points 7, Configuration Y →
        r0 ≤ dist (shape Y) (shape (Sphere.Proofs.M526Work.center (codeM + δ))) →
        dist (shape Y) (shape (Sphere.Proofs.M526Work.center (codeM + δ))) ≤ κg * δ →
        EH (softExp s) (codeM + δ) c H (Sphere.Proofs.M526Work.center (codeM + δ)) <
          EH (softExp s) (codeM + δ) c H Y)
    (hgap_v : ∃ κg > 0, ∃ δ3 > 0, ∀ δ, 0 < δ → δ < δ3 → ∀ r0 > 0, r0 ≤ κg * δ →
      ∃ H0 : ℝ, ∀ H ≥ H0,
        ∀ s ∈ Set.Icc (sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ)
          (sevenThreshold + (sevenRho0 hM523 hM524 + 1) * δ),
        ∀ Y : Points 7, Configuration Y →
        r0 ≤ dist (shape Y) (shape (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)))) →
        dist (shape Y) (shape (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)))) ≤ κg * δ →
        EH (softExp s) (codeM + δ) c H
            (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ))) <
          EH (softExp s) (codeM + δ) c H Y) :
    ∃ κ > 0, ∃ δ0 > 0, ∀ δ, 0 < δ → δ < δ0 →
      let ρ0 := sevenRho0 hM523 hM524
      let s1 := sevenThreshold + (ρ0 - 1) * δ
      let s2 := sevenThreshold + (ρ0 + 1) * δ
      let Zc := Sphere.Proofs.M526Work.center (codeM + δ)
      let Zv := gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ))
      ∃ H0 : ℝ, ∀ H ≥ H0, ∀ s ∈ Set.Icc s1 s2, ∀ Y : Points 7,
        Minimum (dot (cappedPot (softExp s) (codeM + δ) c H)) Y →
          (dist (shape Y) (shape Zc) < κ * δ → HasType Y C3v [1, 3, 3]) ∧
          (dist (shape Y) (shape Zv) < κ * δ → HasType Y Cs [1, 1, 1, 2, 2]) := by
  classical
  let ρ0 := sevenRho0 hM523 hM524
  let s1f : ℝ → ℝ := fun δ => sevenThreshold + (ρ0 - 1) * δ
  let s2f : ℝ → ℝ := fun δ => sevenThreshold + (ρ0 + 1) * δ
  let Zcf : ℝ → Points 7 := fun δ => Sphere.Proofs.M526Work.center (codeM + δ)
  let Zvf : ℝ → Points 7 := fun δ =>
    gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ))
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
  have hgeom_v : ∃ δ1 > 0, ∀ δ, 0 < δ → δ < δ1 →
      Configuration (Zvf δ) ∧ MaxLe (Zvf δ) (codeM + δ) ∧
        FullRank (Zvf δ) ∧ HasType (Zvf δ) Cs [1, 1, 1, 2, 2] := by
    obtain ⟨δ1, hδ1, h⟩ := M3Win.vertex_window_geometry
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
  -- invoke the glue
  have hgap_c' : ∃ κg > 0, ∃ δ3 > 0, ∀ δ, 0 < δ → δ < δ3 → ∀ r0 > 0, r0 ≤ κg * δ →
      ∃ H0 : ℝ, ∀ H ≥ H0, ∀ s ∈ Set.Icc (s1f δ) (s2f δ),
        ∀ Y : Points 7, Configuration Y →
        r0 ≤ dist (shape Y) (shape (Zcf δ)) →
        dist (shape Y) (shape (Zcf δ)) ≤ κg * δ →
        EH (softExp s) (codeM + δ) c H (Zcf δ) < EH (softExp s) (codeM + δ) c H Y := hgap_c
  have hgap_v' : ∃ κg > 0, ∃ δ3 > 0, ∀ δ, 0 < δ → δ < δ3 → ∀ r0 > 0, r0 ≤ κg * δ →
      ∃ H0 : ℝ, ∀ H ≥ H0, ∀ s ∈ Set.Icc (s1f δ) (s2f δ),
        ∀ Y : Points 7, Configuration Y →
        r0 ≤ dist (shape Y) (shape (Zvf δ)) →
        dist (shape Y) (shape (Zvf δ)) ≤ κg * δ →
        EH (softExp s) (codeM + δ) c H (Zvf δ) < EH (softExp s) (codeM + δ) c H Y := hgap_v
  exact glue_branches_final (hM501 := hM501) (hc := hc) (hcode := hcode)
    (Zc := Zcf) (Zv := Zvf) (s1 := s1f) (s2 := s2f)
    hgeom_c hgeom_v hdata_c hdata_v hfree_c hfree_v hgap_c' hgap_v'

end Sphere.Proofs.M528Work.M5
