import SphereWork.M528.M5.FeasibleGap

/-! Explicit-radius version of the Hessian lower bound for `LfunD`. -/

set_option maxHeartbeats 6000000
noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set
namespace Sphere.Proofs.M528Work.M1Compact
open Sphere Sphere.Tasks Sphere.Proofs.M528Work.D3
open Sphere.Proofs.M528Work.M5
variable {d k : ℕ} (D : LocalData d k)
/-- Hessian lower bound of the frozen Lagrangian near the base point. -/
lemma hessAt_Lfun_lower_explicit
    (hR : 0 ≤ D.r0) :
    let C1 : ℝ := D.LG + (k : ℝ) * D.lmax * D.LA
    let R : ℝ := min D.r0 (D.c1 / (8 * (C1 + 1)))
    0 < R ∧ R ≤ D.r0 ∧
      ∀ s ∈ D.K, ∀ ξ ∈ Metric.closedBall (0 : Vec d) R, ∀ v : Vec d,
        (D.c1 / 8) * ‖v‖ ^ 2 -
            2 * D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 v) ^ 2) ≤
          hessAt (LfunD D s) ξ v := by
  classical
  let C1 : ℝ := D.LG + (k : ℝ) * D.lmax * D.LA
  have hC1nn : 0 ≤ C1 := by
    dsimp [C1]
    have h1 : 0 ≤ (k : ℝ) * D.lmax * D.LA :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg k) D.hlmax.le) D.hLA
    linarith [D.hLG]
  have hC1pos : 0 < C1 + 1 := by linarith
  let R : ℝ := min D.r0 (D.c1 / (8 * (C1 + 1)))
  have hRpos : 0 < R := by
    dsimp [R]
    refine lt_min D.hr0 ?_
    exact div_pos D.hc1 (mul_pos (by norm_num) hC1pos)
  have hRle : R ≤ D.r0 := min_le_left _ _
  refine ⟨hRpos, hRle, ?_⟩
  intro s hs ξ hξ v
  have h0 : (0 : Vec d) ∈ Metric.closedBall (0 : Vec d) D.r0 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_zero]; exact D.hr0.le
  have hξr0 : ξ ∈ Metric.closedBall (0 : Vec d) D.r0 :=
    Metric.closedBall_subset_closedBall hRle hξ
  have hξR : ‖ξ‖ ≤ R := by
    rw [Metric.mem_closedBall, dist_zero_right] at hξ
    exact hξ
  -- Hessian of Lfun at 0 from hcoerc
  have hH0 : (D.c1 / 4) * ‖v‖ ^ 2 -
      2 * D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 v) ^ 2) ≤
      hessAt (LfunD D s) 0 v := by
    have hh := D.hcoerc s hs v
    have hL : hessAt (fun x => D.g s x +
        ∑ i ∈ D.I, (D.c * Real.exp (fderiv ℝ (D.a i) 0 (D.y s))) * D.a i x) 0 v =
        hessAt (LfunD D s) 0 v := rfl
    rw [hL] at hh
    linarith
  -- Lipschitz difference between Hessians at ξ and 0
  have hhess_xi : hessAt (LfunD D s) ξ v =
      hessAt (D.g s) ξ v + ∑ i ∈ D.I, LamD D s i * hessAt (D.a i) ξ v := by
    unfold LfunD
    exact D3.hessAt_add_sum_finset (D.g s) D.I (LamD D s) D.a
      (D.hgC2 s hs ξ hξr0) (fun i => D.haC2 i ξ hξr0) v
  have hhess_0 : hessAt (LfunD D s) 0 v =
      hessAt (D.g s) 0 v + ∑ i ∈ D.I, LamD D s i * hessAt (D.a i) 0 v := by
    unfold LfunD
    exact D3.hessAt_add_sum_finset (D.g s) D.I (LamD D s) D.a
      (D.hgC2 s hs 0 h0) (fun i => D.haC2 i 0 h0) v
  have hg_bound : |hessAt (D.g s) ξ v - hessAt (D.g s) 0 v| ≤
      D.LG * ‖ξ‖ * ‖v‖ ^ 2 := by
    have hL := D.hgLip s hs ξ hξr0 0 h0
    have hnorm : ‖ξ - 0‖ = ‖ξ‖ := by simp
    simpa [hnorm] using
      (D3.abs_hessAt_sub_le (G := D.g s) (x := ξ) (y := 0) (v := v) (L := D.LG) hL)
  have hsum_bound : |∑ i ∈ D.I, LamD D s i *
        (hessAt (D.a i) ξ v - hessAt (D.a i) 0 v)| ≤
      (k : ℝ) * D.lmax * D.LA * ‖ξ‖ * ‖v‖ ^ 2 := by
    calc |∑ i ∈ D.I, LamD D s i *
          (hessAt (D.a i) ξ v - hessAt (D.a i) 0 v)|
        ≤ ∑ i ∈ D.I, |LamD D s i *
            (hessAt (D.a i) ξ v - hessAt (D.a i) 0 v)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ D.I, D.lmax * (D.LA * ‖ξ‖ * ‖v‖ ^ 2) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hlampos : 0 ≤ LamD D s i := by
            unfold LamD
            exact mul_nonneg D.hc.le (Real.exp_pos _).le
          have hlamle : LamD D s i ≤ D.lmax := (D.hlam s hs i hi).2
          have hL := D.haLip i ξ hξr0 0 h0
          have hnorm : ‖ξ - 0‖ = ‖ξ‖ := by simp
          have hdiff : |hessAt (D.a i) ξ v - hessAt (D.a i) 0 v| ≤
              D.LA * ‖ξ‖ * ‖v‖ ^ 2 := by
            simpa [hnorm] using
              (D3.abs_hessAt_sub_le (G := D.a i) (x := ξ) (y := 0) (v := v) (L := D.LA) hL)
          rw [abs_mul, abs_of_nonneg hlampos]
          exact mul_le_mul hlamle hdiff (abs_nonneg _) (le_trans hlampos hlamle)
      _ = (D.I.card : ℝ) * (D.lmax * (D.LA * ‖ξ‖ * ‖v‖ ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * (D.lmax * (D.LA * ‖ξ‖ * ‖v‖ ^ 2)) := by
          have hcard : (D.I.card : ℝ) ≤ (k : ℝ) := by
            have hc := Finset.card_le_univ D.I
            simpa using (show (D.I.card : ℝ) ≤ (Fintype.card (Fin k) : ℝ) by exact_mod_cast hc)
          have hcoef : 0 ≤ D.lmax * (D.LA * ‖ξ‖ * ‖v‖ ^ 2) :=
            mul_nonneg D.hlmax.le
              (mul_nonneg (mul_nonneg D.hLA (norm_nonneg ξ)) (sq_nonneg ‖v‖))
          exact mul_le_mul_of_nonneg_right hcard hcoef
      _ = (k : ℝ) * D.lmax * D.LA * ‖ξ‖ * ‖v‖ ^ 2 := by ring
  have hdiff_eq : hessAt (LfunD D s) ξ v - hessAt (LfunD D s) 0 v =
      (hessAt (D.g s) ξ v - hessAt (D.g s) 0 v) +
        ∑ i ∈ D.I, LamD D s i *
          (hessAt (D.a i) ξ v - hessAt (D.a i) 0 v) := by
    rw [hhess_xi, hhess_0]
    have hsum : (∑ i ∈ D.I, LamD D s i * hessAt (D.a i) ξ v) -
        (∑ i ∈ D.I, LamD D s i * hessAt (D.a i) 0 v) =
        ∑ i ∈ D.I, LamD D s i *
          (hessAt (D.a i) ξ v - hessAt (D.a i) 0 v) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    linarith
  have hdiff_abs : |hessAt (LfunD D s) ξ v - hessAt (LfunD D s) 0 v| ≤
      C1 * R * ‖v‖ ^ 2 := by
    rw [hdiff_eq]
    calc |(hessAt (D.g s) ξ v - hessAt (D.g s) 0 v) +
            ∑ i ∈ D.I, LamD D s i *
              (hessAt (D.a i) ξ v - hessAt (D.a i) 0 v)|
        ≤ |hessAt (D.g s) ξ v - hessAt (D.g s) 0 v| +
            |∑ i ∈ D.I, LamD D s i *
              (hessAt (D.a i) ξ v - hessAt (D.a i) 0 v)| := abs_add_le _ _
      _ ≤ D.LG * R * ‖v‖ ^ 2 + (k : ℝ) * D.lmax * D.LA * R * ‖v‖ ^ 2 := by
          have h1 : D.LG * ‖ξ‖ * ‖v‖ ^ 2 ≤ D.LG * R * ‖v‖ ^ 2 := by
            have := mul_le_mul_of_nonneg_left hξR D.hLG
            have := mul_le_mul_of_nonneg_right this (sq_nonneg ‖v‖)
            nlinarith
          have h2 : (k : ℝ) * D.lmax * D.LA * ‖ξ‖ * ‖v‖ ^ 2 ≤
              (k : ℝ) * D.lmax * D.LA * R * ‖v‖ ^ 2 := by
            have hcoef : 0 ≤ (k : ℝ) * D.lmax * D.LA :=
              mul_nonneg (mul_nonneg (Nat.cast_nonneg k) D.hlmax.le) D.hLA
            have := mul_le_mul_of_nonneg_left hξR hcoef
            have := mul_le_mul_of_nonneg_right this (sq_nonneg ‖v‖)
            nlinarith
          linarith
      _ = C1 * R * ‖v‖ ^ 2 := by dsimp [C1]; ring
  have hCR : C1 * R ≤ D.c1 / 8 := by
    have hR2 : R ≤ D.c1 / (8 * (C1 + 1)) := min_le_right _ _
    have h1 : C1 * R ≤ C1 * (D.c1 / (8 * (C1 + 1))) :=
      mul_le_mul_of_nonneg_left hR2 hC1nn
    have h2 : C1 * (D.c1 / (8 * (C1 + 1))) ≤ D.c1 / 8 := by
      have hle : C1 / (C1 + 1) ≤ 1 := by
        rw [div_le_one hC1pos]; linarith
      have heq : C1 * (D.c1 / (8 * (C1 + 1))) =
          (C1 / (C1 + 1)) * (D.c1 / 8) := by
        field_simp [hC1pos.ne']
      rw [heq]
      calc (C1 / (C1 + 1)) * (D.c1 / 8) ≤ 1 * (D.c1 / 8) :=
            mul_le_mul_of_nonneg_right hle (div_nonneg D.hc1.le (by norm_num))
        _ = D.c1 / 8 := one_mul _
    linarith
  have hlow := (abs_le.mp hdiff_abs).1
  have hC : C1 * R * ‖v‖ ^ 2 ≤ (D.c1 / 8) * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hCR (sq_nonneg _)
  linarith


end Sphere.Proofs.M528Work.M1Compact
