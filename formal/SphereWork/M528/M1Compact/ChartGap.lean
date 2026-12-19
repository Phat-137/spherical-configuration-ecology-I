import SphereWork.M528.M1Compact.HighPenaltyAnnulus
import SphereWork.M528.M3P.Penalty
import SphereWork.M528.M4.ChartBounds

/-!
# From `LocalData` annulus gaps to `EH` gaps on a slice chart

This file wraps `highPenalty_annulus_gap_of_hess` with the explicit radius
coming from `hessAt_Lfun_lower_near`, and converts a penalty gap on a chart
ball into a strict gap for the capped energy `EH` on the corresponding
configuration `chartMap Z L x`.
-/

set_option maxHeartbeats 8000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M1Compact

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.D3
open Sphere.Proofs.M528Work.M5
open Sphere.Proofs.M528Work.M3P
open Sphere.Proofs.M528Work.M4

variable {d k : ℕ} (D : LocalData d k)

/-- There is an explicit positive annulus radius `Rmax` on which the origin is
strictly below every point of the annulus, uniformly in the parameter `s ∈ K`. -/
theorem exists_annulus_gap_localData :
    ∃ Rmax > 0, Rmax ≤ D.r0 ∧
      ∀ {r0 : ℝ}, 0 < r0 → r0 ≤ Rmax →
        ∃ H0 > 0, ∀ H ≥ H0, ∀ s ∈ D.K, ∀ x : Vec d,
          r0 ≤ ‖x‖ → ‖x‖ ≤ Rmax →
          highPenalty (D.g s) D.a D.c H 0 < highPenalty (D.g s) D.a D.c H x := by
  classical
  obtain ⟨Rh, hRhpos, hRhr0, hHlow⟩ := hessAt_Lfun_lower_near D D.hr0.le
  let Kco : ℝ := D.Kcoer + 1
  let Kath : ℝ := (k : ℝ) + 1
  let A2p : ℝ := D.A2 + 1
  let A1p : ℝ := D.A1 + 1
  have hKco : 0 < Kco := by dsimp [Kco]; linarith [D.hKcoer]
  have hKath : 0 < Kath := by
    dsimp [Kath]
    have hk : (0 : ℝ) < k := by exact_mod_cast D.hk
    linarith
  have hA2p : 0 < A2p := by dsimp [A2p]; linarith [D.hA2]
  have hA1p : 0 < A1p := by dsimp [A1p]; linarith [D.hA1]
  let Rsq : ℝ := Real.sqrt (D.c1 / (64 * Kco * Kath * A2p ^ 2))
  have hRsqpos : 0 < Rsq := by
    dsimp [Rsq]
    refine Real.sqrt_pos.mpr ?_
    exact div_pos D.hc1 (by positivity)
  let Rlip : ℝ := D.lmin / (16 * Kco * A1p)
  have hRlip_pos : 0 < Rlip := by
    dsimp [Rlip]
    exact div_pos D.hlmin (by positivity)
  let Rmax : ℝ := min (min (Rh / 2) (D.r0 / 2)) (min 1 (min Rsq Rlip))
  have hRmaxpos : 0 < Rmax := by
    dsimp [Rmax]
    refine lt_min (lt_min (div_pos hRhpos (by norm_num)) (div_pos D.hr0 (by norm_num)))
      (lt_min zero_lt_one (lt_min hRsqpos hRlip_pos))
  have hRmax_r0 : Rmax ≤ D.r0 := by
    dsimp [Rmax]
    have h1 : Rmax ≤ D.r0 / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith [D.hr0]
  have hRmax_Rh : Rmax ≤ Rh := by
    dsimp [Rmax]
    have h1 : Rmax ≤ Rh / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hRmax_sq : Rmax ≤ Rsq := by
    dsimp [Rmax]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRmax_lip : Rmax ≤ Rlip := by
    dsimp [Rmax]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨Rmax, hRmaxpos, hRmax_r0, ?_⟩
  intro r0 hr0pos hr0max
  have hHlowR : ∀ s ∈ D.K, ∀ ξ ∈ Metric.closedBall (0 : Vec d) Rmax, ∀ v : Vec d,
      (D.c1 / 8) * ‖v‖ ^ 2 -
          2 * D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 v) ^ 2) ≤
        hessAt (LfunD D s) ξ v := by
    intro s hs ξ hξ v
    exact hHlow s hs ξ (Metric.closedBall_subset_closedBall hRmax_Rh hξ) v
  have hRrec : 2 * D.Kcoer * (k : ℝ) * (D.A2 * Rmax) ^ 2 ≤ D.c1 / 32 := by
    have hsq : Rmax ^ 2 ≤ D.c1 / (64 * Kco * Kath * A2p ^ 2) := by
      have h1 := pow_le_pow_left₀ hRmaxpos.le hRmax_sq 2
      have h2 : Rsq ^ 2 = D.c1 / (64 * Kco * Kath * A2p ^ 2) := by
        dsimp [Rsq]
        exact Real.sq_sqrt (div_nonneg D.hc1.le (by positivity))
      linarith
    have hK := D.hKcoer
    have hA2 := D.hA2
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hden : 0 < 64 * Kco * Kath * A2p ^ 2 := by positivity
    have hcoef : 2 * D.Kcoer * (k : ℝ) * D.A2 ^ 2 ≤
        (1 / 32) * (64 * Kco * Kath * A2p ^ 2) := by
      dsimp [Kco, Kath, A2p]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ D.A2 by linarith) (by positivity : (0 : ℝ) ≤ D.A2 + 1),
        sq_nonneg (D.A2 + 1), hK, hk, hA2,
        mul_nonneg hK.le hk]
    have hstep : 2 * D.Kcoer * (k : ℝ) * (D.A2 * Rmax) ^ 2 =
        (2 * D.Kcoer * (k : ℝ) * D.A2 ^ 2) * Rmax ^ 2 := by ring
    rw [hstep]
    calc (2 * D.Kcoer * (k : ℝ) * D.A2 ^ 2) * Rmax ^ 2
        ≤ ((1 / 32) * (64 * Kco * Kath * A2p ^ 2)) *
            (D.c1 / (64 * Kco * Kath * A2p ^ 2)) := by
          exact mul_le_mul hcoef hsq (sq_nonneg _) (by positivity)
      _ = D.c1 / 32 := by
          field_simp [hden.ne']
  have hRlip : D.A1 * Rmax ≤ D.lmin / (8 * (D.Kcoer + 1)) := by
    have h1 : D.A1 * Rmax ≤ D.A1 * Rlip :=
      mul_le_mul_of_nonneg_left hRmax_lip D.hA1
    have h2 : D.A1 * Rlip ≤ D.lmin / (16 * (D.Kcoer + 1)) := by
      dsimp [Rlip]
      have hden : 0 < 16 * Kco * A1p := by positivity
      have hden2 : 0 < 16 * (D.Kcoer + 1) := by positivity
      have heq : D.A1 * (D.lmin / (16 * Kco * A1p)) =
          (D.A1 * D.lmin) / (16 * Kco * A1p) := by ring
      rw [heq]
      rw [div_le_div_iff₀ hden hden2]
      have hA1le : D.A1 ≤ A1p := by dsimp [A1p]; linarith
      have hKcoeq : Kco = D.Kcoer + 1 := rfl
      rw [hKcoeq]
      have h1 : D.A1 * D.lmin ≤ A1p * D.lmin :=
        mul_le_mul_of_nonneg_right hA1le D.hlmin.le
      nlinarith [D.hlmin, h1, D.hA1, D.hKcoer]
    have h3 : D.lmin / (16 * (D.Kcoer + 1)) ≤ D.lmin / (8 * (D.Kcoer + 1)) := by
      apply div_le_div_of_nonneg_left D.hlmin.le
      · positivity
      · linarith [D.hKcoer]
    linarith
  exact highPenalty_annulus_gap_of_hess D hRmaxpos hr0pos hr0max hRmax_r0
    hHlowR hRrec hRlip

/-- Strict `EH` gap on a slice chart ball, derived from `LocalData` and the
annulus gap for the exponential penalty. -/
theorem EH_annulus_gap_chart
    {Z : Points 7} {L : Vec 11 →ₗ[ℝ] Points 7} {M c : ℝ}
    (D : LocalData 11 49)
    (hDg : D.g = gFam Z L) (hDa : D.a = aFam Z L M) (hDc : D.c = c)
    {R r0 : ℝ} (hRpos : 0 < R) (hr0pos : 0 < r0) (hr0R : r0 ≤ R)
    (hRr0 : R ≤ D.r0)
    (hHlow : ∀ s ∈ D.K, ∀ ξ ∈ Metric.closedBall (0 : Vec 11) R, ∀ v : Vec 11,
      (D.c1 / 8) * ‖v‖ ^ 2 -
          2 * D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 v) ^ 2) ≤
        hessAt (LfunD D s) ξ v)
    (hRrec : 2 * D.Kcoer * (49 : ℝ) * (D.A2 * R) ^ 2 ≤ D.c1 / 32)
    (hRlip : D.A1 * R ≤ D.lmin / (8 * (D.Kcoer + 1))) :
    ∃ H0 > 0, ∀ H ≥ H0, ∀ s ∈ D.K, ∀ x : Vec 11,
      r0 ≤ ‖x‖ → ‖x‖ ≤ R →
      EH (softExp s) M c H Z < EH (softExp s) M c H (chartMap Z L x) := by
  obtain ⟨H0, hH0pos, hgap⟩ :=
    highPenalty_annulus_gap_of_hess D hRpos hr0pos hr0R hRr0 hHlow hRrec hRlip
  refine ⟨H0, hH0pos, ?_⟩
  intro H hH s hs x hr0x hxR
  have hx := hgap H hH s hs x hr0x hxR
  -- identify the two `highPenalty` values with `EH`
  have heq : ∀ y : Vec 11,
      highPenalty (D.g s) D.a D.c H y =
        EH (softExp s) M c H (chartMap Z L y) + c / H * offK H := by
    intro y
    rw [hDg, hDa, hDc]
    exact highPenalty_eq (chartMap Z L) (softExp s) M c H y
  rw [heq x, heq 0, chartMap_zero] at hx
  linarith [hx]

end Sphere.Proofs.M528Work.M1Compact
