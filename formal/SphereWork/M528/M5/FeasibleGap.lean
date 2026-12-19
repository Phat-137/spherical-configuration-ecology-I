import SphereTasks.Part5
import SphereSpace
import SphereWork.M528.D3.CriterionFinal
import SphereWork.M528.D3.TaylorBounds
import SphereWork.M528.D3.SumCalc

/-!
# Strict energy gap on the feasible chart ball

From the abstract `D3.LocalData` data we derive a linear-in-`c1` radius on
which the chart energy at a feasible point strictly exceeds its value at the
base point.
-/

set_option maxHeartbeats 6000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M5

open Sphere Sphere.Tasks
open Sphere.Proofs.M528Work.D3

variable {d k : ℕ} (D : LocalData d k)

/-- Frozen multipliers at the base point. -/
def LamD (s : ℝ) (i : Fin k) : ℝ :=
  D.c * Real.exp (fderiv ℝ (D.a i) 0 (D.y s))

/-- Frozen-weight chart Lagrangian. -/
def LfunD (s : ℝ) (x : Vec d) : ℝ :=
  D.g s x + ∑ i ∈ D.I, LamD D s i * D.a i x

lemma contDiffAt_LfunD {s : ℝ} (hs : s ∈ D.K) {x : Vec d}
    (hx : x ∈ Metric.closedBall (0 : Vec d) D.r0) :
    ContDiffAt ℝ 2 (LfunD D s) x := by
  classical
  unfold LfunD
  refine (D.hgC2 s hs x hx).add ?_
  let c' : Fin k → ℝ := fun i => if i ∈ D.I then LamD D s i else 0
  have hfun : (fun y => ∑ i ∈ D.I, LamD D s i * D.a i y) =
      fun y => ∑ i : Fin k, c' i * D.a i y := by
    funext y
    rw [← D3.sum_ite_mem_eq D.I (fun i => LamD D s i * D.a i y)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ D.I <;> simp [c', hi]
  rw [hfun]
  refine D3.contDiffAt_sum_fin fun i => ?_
  exact contDiffAt_const.mul (D.haC2 i x hx)

lemma fderiv_Lfun_apply {s : ℝ} (hs : s ∈ D.K) {x : Vec d}
    (hx : x ∈ Metric.closedBall (0 : Vec d) D.r0) (v : Vec d) :
    fderiv ℝ (LfunD D s) x v =
      fderiv ℝ (D.g s) x v +
        ∑ i ∈ D.I, LamD D s i * fderiv ℝ (D.a i) x v := by
  classical
  let c' : Fin k → ℝ := fun i => if i ∈ D.I then LamD D s i else 0
  have hfun : LfunD D s = fun y => D.g s y + ∑ i : Fin k, c' i * D.a i y := by
    funext y
    unfold LfunD
    congr 1
    rw [← D3.sum_ite_mem_eq D.I (fun i => LamD D s i * D.a i y)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ D.I <;> simp [c', hi]
  have hg : DifferentiableAt ℝ (D.g s) x := (D.hgC2 s hs x hx).differentiableAt (by norm_num)
  have ha : ∀ i : Fin k, DifferentiableAt ℝ (D.a i) x := fun i =>
    (D.haC2 i x hx).differentiableAt (by norm_num)
  have hsumd : DifferentiableAt ℝ (fun y => ∑ i : Fin k, c' i * D.a i y) x :=
    DifferentiableAt.fun_sum fun i _ => (ha i).const_mul (c' i)
  rw [hfun, fderiv_fun_add hg hsumd, ContinuousLinearMap.add_apply]
  congr 1
  rw [D3.fderiv_sum_fin (fun i => fun y => c' i * D.a i y) x
    (fun i => (ha i).const_mul (c' i))]
  have heval : ∀ (S : Finset (Fin k)) (L : Fin k → Vec d →L[ℝ] ℝ),
      (∑ i ∈ S, L i) v = ∑ i ∈ S, L i v := by
    intro S L
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih => simp [Finset.sum_insert hi, ih]
  rw [heval]
  trans (∑ i : Fin k, c' i * fderiv ℝ (D.a i) x v)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_const_mul (ha i) (c' i)]
    simp [ContinuousLinearMap.smul_apply, smul_eq_mul]
  · rw [← D3.sum_ite_mem_eq D.I
      (fun i => LamD D s i * fderiv ℝ (D.a i) x v)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ D.I <;> simp [c', hi]

lemma fderiv_Lfun_zero {s : ℝ} (hs : s ∈ D.K) :
    fderiv ℝ (LfunD D s) 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  have h0 : (0 : Vec d) ∈ Metric.closedBall (0 : Vec d) D.r0 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_zero]; exact D.hr0.le
  rw [fderiv_Lfun_apply D hs h0 v]
  have hstat := D.hstat s hs v
  have hlam : ∀ i ∈ D.I, LamD D s i =
      D.c * Real.exp (fderiv ℝ (D.a i) 0 (D.y s)) := fun i _ => rfl
  have hsum : (∑ i ∈ D.I, LamD D s i * fderiv ℝ (D.a i) 0 v) =
      ∑ i ∈ D.I, (D.c * Real.exp (fderiv ℝ (D.a i) 0 (D.y s))) *
        fderiv ℝ (D.a i) 0 v := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hlam i hi]
  rw [hsum]
  rw [hstat]
  simp

/-- Hessian lower bound of the frozen Lagrangian near the base point. -/
lemma hessAt_Lfun_lower_near
    (hR : 0 ≤ D.r0) :
    let C1 : ℝ := D.LG + (k : ℝ) * D.lmax * D.LA
    ∃ R > 0, R ≤ D.r0 ∧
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
  refine ⟨R, hRpos, hRle, ?_⟩
  intro s hs ξ hξ v
  have h0 : (0 : Vec d) ∈ Metric.closedBall (0 : Vec d) D.r0 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_zero]; exact D.hr0.le
  have hξr0 : ξ ∈ Metric.closedBall (0 : Vec d) D.r0 :=
    Metric.closedBall_subset_closedBall hRle hξ
  have hξR : ‖ξ‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hξ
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

/-- Strict energy gap on the feasible chart ball. -/
theorem feasible_gap_local :
    ∃ ρ > 0, ρ ≤ D.r0 ∧
      ∀ s ∈ D.K, ∀ x : Vec d, x ∈ Metric.closedBall (0 : Vec d) ρ →
        (∀ i ∈ D.I, D.a i x ≤ 0) → x ≠ 0 → D.g s 0 < D.g s x := by
  classical
  obtain ⟨R, hRpos, hRle, hHlow⟩ := hessAt_Lfun_lower_near D D.hr0.le
  let ρ1 : ℝ := D.lmin / (8 * (D.Kcoer + 1) * (D.A1 + 1))
  let ρ2 : ℝ := Real.sqrt (D.c1 /
    (64 * (D.Kcoer + 1) * ((k : ℝ) + 1) * (D.A2 + 1) ^ 2))
  have hKnn : 0 ≤ D.Kcoer := D.hKcoer.le
  have hA1nn : 0 ≤ D.A1 := D.hA1
  have hA2nn : 0 ≤ D.A2 := D.hA2
  have hρ1pos : 0 < ρ1 := by
    dsimp [ρ1]
    exact div_pos D.hlmin (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))
  have hρ2pos : 0 < ρ2 := by
    dsimp [ρ2]
    refine Real.sqrt_pos.mpr ?_
    exact div_pos D.hc1 (mul_pos (mul_pos (mul_pos (by norm_num) (by linarith))
      (by positivity)) (by positivity))
  let ρ : ℝ := min R (min ρ1 ρ2)
  have hρpos : 0 < ρ := lt_min hRpos (lt_min hρ1pos hρ2pos)
  have hρR : ρ ≤ R := min_le_left _ _
  have hρ1 : ρ ≤ ρ1 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ ρ2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ, hρpos, le_trans hρR hRle, ?_⟩
  intro s hs x hx hfeas hxne
  have hxρ : ‖x‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hxR : x ∈ Metric.closedBall (0 : Vec d) R := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact le_trans hxρ hρR
  have hxr0 : x ∈ Metric.closedBall (0 : Vec d) D.r0 :=
    Metric.closedBall_subset_closedBall hRle hxR
  have h0r0 : (0 : Vec d) ∈ Metric.closedBall (0 : Vec d) D.r0 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_zero]; exact D.hr0.le
  -- Taylor order 2 on the frozen Lagrangian
  let Lf : Vec d → ℝ := LfunD D s
  let m2 : ℝ := (D.c1 / 8) * ‖x‖ ^ 2 -
      2 * D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 x) ^ 2)
  have hcontL : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 Lf (0 + t • x) := by
    intro t ht
    refine contDiffAt_LfunD D hs ?_
    rw [Metric.mem_closedBall, dist_zero_right, zero_add]
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    calc ‖t • x‖ = |t| * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = t * ‖x‖ := by rw [abs_of_nonneg ht0]
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg x)
      _ = ‖x‖ := one_mul _
      _ ≤ ρ := hxρ
      _ ≤ R := hρR
      _ ≤ D.r0 := hRle
  have hHessSeg : ∀ t ∈ Set.Icc (0 : ℝ) 1, m2 ≤ hessAt Lf (0 + t • x) x := by
    intro t ht
    refine hHlow s hs (0 + t • x) ?_ x
    rw [Metric.mem_closedBall, dist_zero_right, zero_add]
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    calc ‖t • x‖ = |t| * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = t * ‖x‖ := by rw [abs_of_nonneg ht0]
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg x)
      _ = ‖x‖ := one_mul _
      _ ≤ ρ := hxρ
      _ ≤ R := hρR
  have htay := D3.taylor2_ge_line (G := Lf) (x := 0) (v := x) (m := m2) hcontL hHessSeg
  have hfd0 : fderiv ℝ Lf 0 x = 0 := by
    have h := fderiv_Lfun_zero D hs
    rw [h]; rfl
  have hL_sub : Lf x - Lf 0 = D.g s x - D.g s 0 +
      ∑ i ∈ D.I, LamD D s i * D.a i x := by
    have hsum0 : (∑ i ∈ D.I, LamD D s i * D.a i 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [(D.haI i).mpr hi, mul_zero]
    dsimp [Lf, LfunD]
    rw [hsum0]
    ring
  have hL_lower : m2 / 2 ≤ Lf x - Lf 0 := by
    have h := htay
    rw [zero_add, hfd0] at h
    linarith
  -- Taylor order 1 for the constraints
  have hsubr0 : Metric.closedBall (0 : Vec d) ‖x‖ ⊆ Metric.closedBall (0 : Vec d) D.r0 := by
    apply Metric.closedBall_subset_closedBall
    exact le_trans hxρ (le_trans hρR hRle)
  have ha_taylor : ∀ i ∈ D.I,
      |D.a i x - fderiv ℝ (D.a i) 0 x| ≤ D.A2 * ‖x‖ ^ 2 := by
    intro i hi
    have hG : ∀ z ∈ Metric.closedBall (0 : Vec d) ‖x‖, ContDiffAt ℝ 2 (D.a i) z :=
      fun z hz => D.haC2 i z (hsubr0 hz)
    have hH : ∀ z ∈ Metric.closedBall (0 : Vec d) ‖x‖,
        ‖fderiv ℝ (fderiv ℝ (D.a i)) z‖ ≤ D.A2 :=
      fun z hz => D.ha2 i z (hsubr0 hz)
    have hxmem : x ∈ Metric.closedBall (0 : Vec d) ‖x‖ := by
      rw [Metric.mem_closedBall, dist_zero_right]
    have h := D3.taylor1_bound (G := D.a i) (x0 := 0) (R := ‖x‖) (M := D.A2)
      hG hH D.hA2 hxmem
    have h0 : D.a i 0 = 0 := (D.haI i).mpr hi
    simpa [h0] using h
  have ha_lip : ∀ i ∈ D.I, |D.a i x| ≤ D.A1 * ‖x‖ := by
    intro i hi
    have h := D3.a_lipschitz D i hxr0 h0r0
    have h0 : D.a i 0 = 0 := (D.haI i).mpr hi
    simpa [h0] using h
  have ht_le : ∀ i ∈ D.I, -(D.a i x) ≤ D.lmin / (8 * D.Kcoer) := by
    intro i hi
    have hnonneg : 0 ≤ -(D.a i x) := by linarith [hfeas i hi]
    have habs : |D.a i x| = -(D.a i x) := by
      rw [abs_of_nonpos (hfeas i hi)]
    have htA1 : -(D.a i x) ≤ D.A1 * ‖x‖ := by
      have := ha_lip i hi
      rwa [habs] at this
    have hxle1 : ‖x‖ ≤ ρ1 := le_trans hxρ hρ1
    have hA1ρ1 : D.A1 * ρ1 ≤ D.lmin / (8 * (D.Kcoer + 1)) := by
      dsimp [ρ1]
      have hden : 0 < 8 * (D.Kcoer + 1) * (D.A1 + 1) := by
        have := D.hKcoer; have := D.hA1; positivity
      have hle : D.A1 / (D.A1 + 1) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      have heq : D.A1 * (D.lmin / (8 * (D.Kcoer + 1) * (D.A1 + 1))) =
          (D.A1 / (D.A1 + 1)) * (D.lmin / (8 * (D.Kcoer + 1))) := by
        field_simp [hden.ne', (by linarith : D.A1 + 1 ≠ 0)]
      rw [heq]
      calc (D.A1 / (D.A1 + 1)) * (D.lmin / (8 * (D.Kcoer + 1))) ≤
            1 * (D.lmin / (8 * (D.Kcoer + 1))) :=
            mul_le_mul_of_nonneg_right hle
              (div_nonneg D.hlmin.le (by positivity))
        _ = D.lmin / (8 * (D.Kcoer + 1)) := one_mul _
    have hA1x : D.A1 * ‖x‖ ≤ D.A1 * ρ1 :=
      mul_le_mul_of_nonneg_left hxle1 hA1nn
    have hleK : D.lmin / (8 * (D.Kcoer + 1)) ≤ D.lmin / (8 * D.Kcoer) := by
      have hKpos : 0 < D.Kcoer := D.hKcoer
      have hden1 : 0 < 8 * D.Kcoer := by linarith
      have hden2 : 0 < 8 * (D.Kcoer + 1) := by linarith
      rw [div_le_div_iff₀ hden2 hden1]
      nlinarith [D.hlmin]
    exact le_trans (le_trans (le_trans htA1 hA1x) hA1ρ1) hleK
  -- square estimate for active derivatives
  have hDa_sq : ∀ i ∈ D.I,
      (fderiv ℝ (D.a i) 0 x) ^ 2 ≤
        2 * (-(D.a i x)) ^ 2 + 2 * (D.A2 * ‖x‖ ^ 2) ^ 2 := by
    intro i hi
    have ht := ha_taylor i hi
    have hle := abs_le.mp ht
    have htri : |fderiv ℝ (D.a i) 0 x| ≤ -(D.a i x) + D.A2 * ‖x‖ ^ 2 := by
      have hnonpos := hfeas i hi
      rw [abs_le]
      constructor
      · linarith [hle.2]
      · linarith [hle.1]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) htri 2
    rw [sq_abs] at hsq
    have hnonneg : 0 ≤ -(D.a i x) + D.A2 * ‖x‖ ^ 2 := by
      have := (abs_nonneg (fderiv ℝ (D.a i) 0 x)); linarith
    nlinarith [sq_nonneg (-(D.a i x) - D.A2 * ‖x‖ ^ 2), sq_nonneg (D.A2 * ‖x‖ ^ 2)]
  have hsum_sq : (∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 x) ^ 2) ≤
      2 * (∑ i ∈ D.I, (-(D.a i x)) ^ 2) +
        2 * (k : ℝ) * (D.A2 * ‖x‖ ^ 2) ^ 2 := by
    calc (∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 x) ^ 2)
        ≤ ∑ i ∈ D.I, (2 * (-(D.a i x)) ^ 2 + 2 * (D.A2 * ‖x‖ ^ 2) ^ 2) :=
          Finset.sum_le_sum hDa_sq
      _ = 2 * (∑ i ∈ D.I, (-(D.a i x)) ^ 2) +
            ∑ _i ∈ D.I, 2 * (D.A2 * ‖x‖ ^ 2) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = 2 * (∑ i ∈ D.I, (-(D.a i x)) ^ 2) +
            (D.I.card : ℝ) * (2 * (D.A2 * ‖x‖ ^ 2) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (∑ i ∈ D.I, (-(D.a i x)) ^ 2) +
            (k : ℝ) * (2 * (D.A2 * ‖x‖ ^ 2) ^ 2) := by
          have hcard : (D.I.card : ℝ) ≤ (k : ℝ) := by
            have hc := Finset.card_le_univ D.I
            simpa using (show (D.I.card : ℝ) ≤ (Fintype.card (Fin k) : ℝ) by
              exact_mod_cast hc)
          have hnn2 : 0 ≤ 2 * (D.A2 * ‖x‖ ^ 2) ^ 2 := by positivity
          gcongr
      _ = 2 * (∑ i ∈ D.I, (-(D.a i x)) ^ 2) +
            2 * (k : ℝ) * (D.A2 * ‖x‖ ^ 2) ^ 2 := by ring
  -- absorption of the squared active derivatives
  have hLamSum : (∑ i ∈ D.I, D.lmin * (-(D.a i x))) ≤
      ∑ i ∈ D.I, LamD D s i * (-(D.a i x)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hpos : 0 ≤ -(D.a i x) := by linarith [hfeas i hi]
    exact mul_le_mul_of_nonneg_right (D.hlam s hs i hi).1 hpos
  have hsum_abs : (∑ i ∈ D.I, 2 * D.Kcoer * (-(D.a i x)) ^ 2) ≤
      ∑ i ∈ D.I, (D.lmin / 4) * (-(D.a i x)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have ht0 : 0 ≤ -(D.a i x) := by linarith [hfeas i hi]
    have htle := ht_le i hi
    have hmul := mul_le_mul_of_nonneg_right htle
      (by positivity : 0 ≤ 2 * D.Kcoer * (-(D.a i x)))
    have heq : (D.lmin / (8 * D.Kcoer)) * (2 * D.Kcoer * (-(D.a i x))) =
        (D.lmin / 4) * (-(D.a i x)) := by
      field_simp [D.hKcoer.ne']
      ring
    calc 2 * D.Kcoer * (-(D.a i x)) ^ 2
        = (-(D.a i x)) * (2 * D.Kcoer * (-(D.a i x))) := by ring
      _ ≤ (D.lmin / (8 * D.Kcoer)) * (2 * D.Kcoer * (-(D.a i x))) :=
          mul_le_mul_of_nonneg_right htle (by positivity)
      _ = (D.lmin / 4) * (-(D.a i x)) := heq
  have hsum_abs' : 2 * D.Kcoer * (∑ i ∈ D.I, (-(D.a i x)) ^ 2) ≤
      (D.lmin / 4) * ∑ i ∈ D.I, (-(D.a i x)) := by
    calc 2 * D.Kcoer * (∑ i ∈ D.I, (-(D.a i x)) ^ 2)
        = ∑ i ∈ D.I, 2 * D.Kcoer * (-(D.a i x)) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ D.I, (D.lmin / 4) * (-(D.a i x)) := hsum_abs
      _ = (D.lmin / 4) * ∑ i ∈ D.I, (-(D.a i x)) := by rw [Finset.mul_sum]
  have hleft_nonneg : 0 ≤ (∑ i ∈ D.I, LamD D s i * (-(D.a i x))) -
      2 * D.Kcoer * (∑ i ∈ D.I, (-(D.a i x)) ^ 2) := by
    have h1 : (D.lmin / 4) * (∑ i ∈ D.I, (-(D.a i x))) ≤
        ∑ i ∈ D.I, LamD D s i * (-(D.a i x)) := by
      have hsum0 : 0 ≤ ∑ i ∈ D.I, (-(D.a i x)) :=
        Finset.sum_nonneg fun i hi => by linarith [hfeas i hi]
      have hll : D.lmin * (∑ i ∈ D.I, (-(D.a i x))) ≤
          ∑ i ∈ D.I, LamD D s i * (-(D.a i x)) := by
        calc D.lmin * (∑ i ∈ D.I, (-(D.a i x)))
            = ∑ i ∈ D.I, D.lmin * (-(D.a i x)) := by rw [Finset.mul_sum]
          _ ≤ _ := hLamSum
      nlinarith [D.hlmin, hsum0]
    linarith
  -- bound by the square radius
  have hx2_le : ‖x‖ ^ 2 ≤ D.c1 /
      (64 * (D.Kcoer + 1) * ((k : ℝ) + 1) * (D.A2 + 1) ^ 2) := by
    have hrad : 0 ≤ D.c1 /
        (64 * (D.Kcoer + 1) * ((k : ℝ) + 1) * (D.A2 + 1) ^ 2) := by
      refine div_nonneg D.hc1.le ?_
      have hA2 : 0 ≤ D.A2 := D.hA2
      positivity
    have hsq := pow_le_pow_left₀ (norm_nonneg x) (le_trans hxρ hρ2) 2
    rwa [show ρ2 ^ 2 = D.c1 /
        (64 * (D.Kcoer + 1) * ((k : ℝ) + 1) * (D.A2 + 1) ^ 2) from
      Real.sq_sqrt hrad] at hsq
  have hrem : 2 * D.Kcoer * (k : ℝ) * (D.A2 * ‖x‖ ^ 2) ^ 2 ≤
      (D.c1 / 32) * ‖x‖ ^ 2 := by
    have hnormsq : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
    have h1 : 2 * D.Kcoer * (k : ℝ) * (D.A2 * ‖x‖ ^ 2) ^ 2 =
        (2 * D.Kcoer * (k : ℝ) * D.A2 ^ 2) * (‖x‖ ^ 2) ^ 2 := by ring
    rw [h1]
    have hcoef : 0 ≤ 2 * D.Kcoer * (k : ℝ) * D.A2 ^ 2 := by
      have hA2 := D.hA2
      positivity
    have h2 : 2 * D.Kcoer * (k : ℝ) * D.A2 ^ 2 * ‖x‖ ^ 2 ≤
        D.c1 / 32 := by
      have hx2' := mul_le_mul_of_nonneg_left hx2_le hcoef
      have hden : 0 < 64 * (D.Kcoer + 1) * ((k : ℝ) + 1) * (D.A2 + 1) ^ 2 := by
        have hA2 := D.hA2
        positivity
      have hle : (2 * D.Kcoer * (k : ℝ) * D.A2 ^ 2) ≤
          (1 / 32) * (64 * (D.Kcoer + 1) * ((k : ℝ) + 1) * (D.A2 + 1) ^ 2) := by
        have hK : 0 ≤ D.Kcoer := hKnn
        have hA2 := D.hA2
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith [sq_nonneg (D.A2 + 1), mul_nonneg hK hk0, mul_nonneg hK (sq_nonneg D.A2),
          mul_nonneg hk0 (sq_nonneg D.A2), mul_nonneg hK hA2, mul_nonneg hk0 hA2]
      calc (2 * D.Kcoer * (k : ℝ) * D.A2 ^ 2) * ‖x‖ ^ 2
          ≤ ((1 / 32) * (64 * (D.Kcoer + 1) * ((k : ℝ) + 1) * (D.A2 + 1) ^ 2)) *
              (D.c1 / (64 * (D.Kcoer + 1) * ((k : ℝ) + 1) * (D.A2 + 1) ^ 2)) := by
            exact mul_le_mul hle hx2_le hnormsq (by positivity)
        _ = D.c1 / 32 := by
            field_simp [hden.ne']
    calc (2 * D.Kcoer * (k : ℝ) * D.A2 ^ 2) * (‖x‖ ^ 2) ^ 2
        = ((2 * D.Kcoer * (k : ℝ) * D.A2 ^ 2) * ‖x‖ ^ 2) * ‖x‖ ^ 2 := by ring
      _ ≤ (D.c1 / 32) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right h2 hnormsq
  -- final combination
  have hKsum : D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 x) ^ 2) ≤
      2 * D.Kcoer * (∑ i ∈ D.I, (-(D.a i x)) ^ 2) +
        2 * D.Kcoer * (k : ℝ) * (D.A2 * ‖x‖ ^ 2) ^ 2 := by
    calc D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 x) ^ 2)
        ≤ D.Kcoer * (2 * (∑ i ∈ D.I, (-(D.a i x)) ^ 2) +
            2 * (k : ℝ) * (D.A2 * ‖x‖ ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_sq hKnn
      _ = 2 * D.Kcoer * (∑ i ∈ D.I, (-(D.a i x)) ^ 2) +
            2 * D.Kcoer * (k : ℝ) * (D.A2 * ‖x‖ ^ 2) ^ 2 := by ring
  have hgdiff : D.g s x - D.g s 0 =
      (Lf x - Lf 0) + ∑ i ∈ D.I, LamD D s i * (-(D.a i x)) := by
    have hsumzero : (∑ i ∈ D.I, LamD D s i * D.a i x) +
        (∑ i ∈ D.I, LamD D s i * (-(D.a i x))) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      ring
    rw [hL_sub]
    linarith
  have hm2 : m2 / 2 = (D.c1 / 16) * ‖x‖ ^ 2 -
      D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 x) ^ 2) := by
    dsimp [m2]; ring
  have hfinal : (D.c1 / 32) * ‖x‖ ^ 2 ≤ D.g s x - D.g s 0 := by
    rw [hgdiff]
    have hL := hL_lower
    rw [hm2] at hL
    nlinarith [hL, hKsum, hrem, hleft_nonneg]
  have hx2pos : 0 < ‖x‖ ^ 2 := by
    have : 0 < ‖x‖ := norm_pos_iff.mpr hxne
    positivity
  have hpos : 0 < D.g s x - D.g s 0 := by
    have : 0 < (D.c1 / 32) * ‖x‖ ^ 2 := mul_pos (div_pos D.hc1 (by norm_num)) hx2pos
    linarith
  linarith

end Sphere.Proofs.M528Work.M5
