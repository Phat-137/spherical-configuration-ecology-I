import SphereWork.M528.D3.Coercivity
import SphereWork.M528.D3.SumCalc
import SphereWork.M528.D3.TaylorBounds

/-!
# Uniform local criterion for exponential penalties

Parametric (uniform in a parameter `s ∈ K`) version of the local criterion of
Section 7.2 of the source paper.
-/

noncomputable section
open scoped BigOperators Topology
open Filter Set

namespace Sphere.Proofs.M528Work.D3
open Sphere Sphere.Tasks

set_option maxHeartbeats 12000000

lemma highPenalty_inv_eq {d k : ℕ} (g : Vec d → ℝ) (a : Fin k → Vec d → ℝ)
    (c h : ℝ) (hh : 0 < h) (x : Vec d) :
    highPenalty g a c (1 / h) x =
      g x + c * h * ∑ i : Fin k, Real.exp (a i x / h) := by
  unfold highPenalty
  have hhne : h ≠ 0 := hh.ne'
  have h1 : c / (1 / h) = c * h := by field_simp
  have h2 : ∀ i : Fin k, Real.exp ((1 / h) * a i x) = Real.exp (a i x / h) := by
    intro i
    congr 1
    field_simp
  rw [h1]
  have hsum : (∑ i : Fin k, Real.exp ((1 / h) * a i x)) =
      ∑ i : Fin k, Real.exp (a i x / h) :=
    Finset.sum_congr rfl fun i _ => h2 i
  rw [hsum]

/-- Uniform data for the local criterion. -/
structure LocalData (d k : ℕ) where
  K : Set ℝ
  hKne : K.Nonempty
  g : ℝ → Vec d → ℝ
  a : Fin k → Vec d → ℝ
  c : ℝ
  hc : 0 < c
  I : Finset (Fin k)
  hIne : I.Nonempty
  hk : 0 < k
  y : ℝ → Vec d
  r0 : ℝ
  G2 : ℝ
  LG : ℝ
  A1 : ℝ
  A2 : ℝ
  LA : ℝ
  η : ℝ
  Y0 : ℝ
  lmin : ℝ
  lmax : ℝ
  c1 : ℝ
  Kcoer : ℝ
  hr0 : 0 < r0
  hη : 0 < η
  hLG : 0 ≤ LG
  hLA : 0 ≤ LA
  hA1 : 0 ≤ A1
  hA2 : 0 ≤ A2
  hG2 : 0 ≤ G2
  hY0 : 0 ≤ Y0
  hlmin : 0 < lmin
  hlmax : 0 < lmax
  hc1 : 0 < c1
  hKcoer : 0 < Kcoer
  haI : ∀ i, a i 0 = 0 ↔ i ∈ I
  ha_neg : ∀ i ∉ I, a i 0 ≤ -η
  hgC2 : ∀ s ∈ K, ∀ x ∈ Metric.closedBall 0 r0, ContDiffAt ℝ 2 (g s) x
  hg2 : ∀ s ∈ K, ∀ x ∈ Metric.closedBall 0 r0,
    ‖fderiv ℝ (fderiv ℝ (g s)) x‖ ≤ G2
  hgLip : ∀ s ∈ K, ∀ x ∈ Metric.closedBall 0 r0, ∀ z ∈ Metric.closedBall 0 r0,
    ‖fderiv ℝ (fderiv ℝ (g s)) x - fderiv ℝ (fderiv ℝ (g s)) z‖ ≤ LG * ‖x - z‖
  haC2 : ∀ i, ∀ x ∈ Metric.closedBall 0 r0, ContDiffAt ℝ 2 (a i) x
  ha1 : ∀ i, ∀ x ∈ Metric.closedBall 0 r0, ‖fderiv ℝ (a i) x‖ ≤ A1
  ha2 : ∀ i, ∀ x ∈ Metric.closedBall 0 r0, ‖fderiv ℝ (fderiv ℝ (a i)) x‖ ≤ A2
  haLip : ∀ i, ∀ x ∈ Metric.closedBall 0 r0, ∀ z ∈ Metric.closedBall 0 r0,
    ‖fderiv ℝ (fderiv ℝ (a i)) x - fderiv ℝ (fderiv ℝ (a i)) z‖ ≤ LA * ‖x - z‖
  hy : ∀ s ∈ K, ‖y s‖ ≤ Y0
  hlam : ∀ s ∈ K, ∀ i ∈ I,
    lmin ≤ c * Real.exp (fderiv ℝ (a i) 0 (y s)) ∧
      c * Real.exp (fderiv ℝ (a i) 0 (y s)) ≤ lmax
  hstat : ∀ s ∈ K, ∀ v : Vec d,
    fderiv ℝ (g s) 0 v +
      ∑ i ∈ I, (c * Real.exp (fderiv ℝ (a i) 0 (y s))) * fderiv ℝ (a i) 0 v = 0
  hpos : ∀ s ∈ K, ∀ v : Vec d, (∀ i ∈ I, fderiv ℝ (a i) 0 v = 0) →
    c1 * ‖v‖ ^ 2 ≤ hessAt (fun x => g s x +
      ∑ i ∈ I, (c * Real.exp (fderiv ℝ (a i) 0 (y s))) * a i x) 0 v
  hcoerc : ∀ s ∈ K, ∀ v : Vec d,
    (c1 / 8) * ‖v‖ ^ 2 ≤
      (1 / 2) * hessAt (fun x => g s x +
        ∑ i ∈ I, (c * Real.exp (fderiv ℝ (a i) 0 (y s))) * a i x) 0 v +
      Kcoer * (∑ i ∈ I, (fderiv ℝ (a i) 0 v) ^ 2)


variable {d k : ℕ} (D : LocalData d k)

/-- Normalized comparison point `z* = h • y(s)`. -/
def zstar (s : ℝ) (h : ℝ) : Vec d := h • D.y s

/-- Active multiplier `λ_i(s) = c exp (D a_i(0) y(s))`. -/
def lam (s : ℝ) (i : Fin k) : ℝ := D.c * Real.exp (fderiv ℝ (D.a i) 0 (D.y s))

/-- Weight `w_i = c exp (a_i(z*)/h)` attached to `z*`. -/
def wgt (s : ℝ) (h : ℝ) (i : Fin k) : ℝ :=
  D.c * Real.exp (D.a i (zstar D s h) / h)

/-- The Lagrangian with weights frozen at `z*`. -/
def Lh (s : ℝ) (h : ℝ) (x : Vec d) : ℝ :=
  D.g s x + ∑ i : Fin k, wgt D s h i * D.a i x

lemma exp_remainder_nonneg (t : ℝ) : 0 ≤ Real.exp t - 1 - t := by
  have h := Real.add_one_le_exp t
  linarith

/-- Exact decomposition of energy differences around `z*`. -/
lemma highPenalty_split_identity {s : ℝ} {h : ℝ} (hh : 0 < h) (x : Vec d) :
    highPenalty (D.g s) D.a D.c (1 / h) x -
        highPenalty (D.g s) D.a D.c (1 / h) (zstar D s h) =
      Lh D s h x - Lh D s h (zstar D s h) +
        h * ∑ i : Fin k, wgt D s h i *
          (Real.exp ((D.a i x - D.a i (zstar D s h)) / h) - 1 -
            (D.a i x - D.a i (zstar D s h)) / h) := by
  rw [highPenalty_inv_eq (D.g s) D.a D.c h hh x,
    highPenalty_inv_eq (D.g s) D.a D.c h hh (zstar D s h)]
  unfold Lh wgt
  have hhne : h ≠ 0 := hh.ne'
  have hterm : ∀ i : Fin k,
      D.c * h * Real.exp (D.a i x / h) -
          D.c * h * Real.exp (D.a i (zstar D s h) / h) =
        (D.c * Real.exp (D.a i (zstar D s h) / h)) *
            (D.a i x - D.a i (zstar D s h)) +
          h * (D.c * Real.exp (D.a i (zstar D s h) / h)) *
            (Real.exp ((D.a i x - D.a i (zstar D s h)) / h) - 1 -
              (D.a i x - D.a i (zstar D s h)) / h) := by
    intro i
    have hsum : D.a i (zstar D s h) / h +
        (D.a i x - D.a i (zstar D s h)) / h = D.a i x / h := by
      field_simp [hhne]; ring
    have hexp2 : Real.exp (D.a i x / h) =
        Real.exp (D.a i (zstar D s h) / h) *
          Real.exp ((D.a i x - D.a i (zstar D s h)) / h) := by
      rw [← Real.exp_add, hsum]
    rw [hexp2]
    field_simp [hhne]
    ring
  have hsum2 : (∑ i : Fin k, (D.c * h * Real.exp (D.a i x / h) -
        D.c * h * Real.exp (D.a i (zstar D s h) / h))) =
      ∑ i : Fin k,
        ((D.c * Real.exp (D.a i (zstar D s h) / h)) *
            (D.a i x - D.a i (zstar D s h)) +
          h * ((D.c * Real.exp (D.a i (zstar D s h) / h)) *
            (Real.exp ((D.a i x - D.a i (zstar D s h)) / h) - 1 -
              (D.a i x - D.a i (zstar D s h)) / h))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hterm i
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, sub_eq_add_neg] using this
  have hmul1 : D.c * h * (∑ i : Fin k, Real.exp (D.a i x / h)) =
      ∑ i : Fin k, D.c * h * Real.exp (D.a i x / h) := by
    rw [Finset.mul_sum]
  have hmul2 : D.c * h * (∑ i : Fin k, Real.exp (D.a i (zstar D s h) / h)) =
      ∑ i : Fin k, D.c * h * Real.exp (D.a i (zstar D s h) / h) := by
    rw [Finset.mul_sum]
  have hmul3 : h * (∑ i : Fin k, D.c * Real.exp (D.a i (zstar D s h) / h) *
        (Real.exp ((D.a i x - D.a i (zstar D s h)) / h) - 1 -
          (D.a i x - D.a i (zstar D s h)) / h)) =
      ∑ i : Fin k, h * (D.c * Real.exp (D.a i (zstar D s h) / h) *
        (Real.exp ((D.a i x - D.a i (zstar D s h)) / h) - 1 -
          (D.a i x - D.a i (zstar D s h)) / h)) := by
    rw [Finset.mul_sum]
  rw [hmul1, hmul2, hmul3]
  have hsub : (∑ i : Fin k, D.c * h * Real.exp (D.a i x / h)) -
      (∑ i : Fin k, D.c * h * Real.exp (D.a i (zstar D s h) / h)) =
      ∑ i : Fin k, (D.c * h * Real.exp (D.a i x / h) -
        D.c * h * Real.exp (D.a i (zstar D s h) / h)) := by
    rw [Finset.sum_sub_distrib]
  have hsplit1 : (∑ i : Fin k, D.c * Real.exp (D.a i (zstar D s h) / h) * D.a i x) -
      (∑ i : Fin k, D.c * Real.exp (D.a i (zstar D s h) / h) * D.a i (zstar D s h)) =
      ∑ i : Fin k, (D.c * Real.exp (D.a i (zstar D s h) / h) * D.a i x -
        D.c * Real.exp (D.a i (zstar D s h) / h) * D.a i (zstar D s h)) := by
    rw [Finset.sum_sub_distrib]
  have hcast1 : D.g s x + (∑ i : Fin k, D.c * h * Real.exp (D.a i x / h)) -
      (D.g s (zstar D s h) + ∑ i : Fin k, D.c * h * Real.exp (D.a i (zstar D s h) / h)) =
      D.g s x - D.g s (zstar D s h) +
        ((∑ i : Fin k, D.c * h * Real.exp (D.a i x / h)) -
          (∑ i : Fin k, D.c * h * Real.exp (D.a i (zstar D s h) / h))) := by ring
  rw [hcast1, hsub, hsum2, Finset.sum_add_distrib]
  have hcast2 : D.g s x + (∑ i : Fin k, D.c * Real.exp (D.a i (zstar D s h) / h) * D.a i x) -
      (D.g s (zstar D s h) + ∑ i : Fin k, D.c * Real.exp (D.a i (zstar D s h) / h) *
        D.a i (zstar D s h)) + (∑ i : Fin k, h * (D.c * Real.exp (D.a i (zstar D s h) / h) *
          (Real.exp ((D.a i x - D.a i (zstar D s h)) / h) - 1 -
            (D.a i x - D.a i (zstar D s h)) / h))) =
      D.g s x - D.g s (zstar D s h) +
        ((∑ i : Fin k, D.c * Real.exp (D.a i (zstar D s h) / h) * D.a i x) -
          (∑ i : Fin k, D.c * Real.exp (D.a i (zstar D s h) / h) * D.a i (zstar D s h))) +
        ∑ i : Fin k, h * (D.c * Real.exp (D.a i (zstar D s h) / h) *
          (Real.exp ((D.a i x - D.a i (zstar D s h)) / h) - 1 -
            (D.a i x - D.a i (zstar D s h)) / h)) := by ring
  rw [hcast2, hsplit1]
  have hST : (∑ i : Fin k, D.c * Real.exp (D.a i (zstar D s h) / h) *
        (D.a i x - D.a i (zstar D s h))) =
      ∑ i : Fin k, (D.c * Real.exp (D.a i (zstar D s h) / h) * D.a i x -
        D.c * Real.exp (D.a i (zstar D s h) / h) * D.a i (zstar D s h)) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hST, Finset.sum_sub_distrib]
  abel

/-- Uniform bounds for the frozen weights `w_i(z*)`. -/
lemma weight_estimates (D : LocalData d k) :
    ∃ h1 > 0, ∀ s ∈ D.K, ∀ h ∈ Set.Ioo (0 : ℝ) h1, ∀ i ∈ D.I,
      D.lmin / 2 ≤ wgt D s h i ∧ wgt D s h i ≤ 2 * D.lmax ∧
      |wgt D s h i - lam D s i| ≤ (4 * D.lmax * (D.A2 * D.Y0 ^ 2)) * h := by
  let C : ℝ := D.A2 * D.Y0 ^ 2
  have hCnn : 0 ≤ C := mul_nonneg D.hA2 (sq_nonneg D.Y0)
  let h1 : ℝ := min (D.r0 / (2 * (D.Y0 + 1))) (min (1 / (2 * (C + 1))) (1 / 2))
  have hh1pos : 0 < h1 := by
    dsimp [h1]
    refine lt_min ?_ (lt_min ?_ (by norm_num))
    · exact div_pos D.hr0 (by linarith [D.hY0])
    · exact div_pos one_pos (by linarith [hCnn])
  refine ⟨h1, hh1pos, ?_⟩
  intro s hs h hh i hi
  obtain ⟨hhpos, hhh1⟩ := hh
  have hY := D.hy s hs
  have hzstar_norm : ‖zstar D s h‖ ≤ D.r0 := by
    rw [zstar, norm_smul, Real.norm_eq_abs, abs_of_pos hhpos]
    have hle_h : h ≤ D.r0 / (2 * (D.Y0 + 1)) := by
      have := hhh1
      simp only [h1, lt_min_iff] at this
      exact this.1.le
    have hY1 : 0 ≤ D.Y0 + 1 := by linarith [D.hY0]
    have hmul : h * (D.Y0 + 1) ≤ D.r0 / 2 := by
      have := (le_div_iff₀ (show 0 < 2 * (D.Y0 + 1) by linarith [D.hY0])).mp hle_h
      linarith
    have hnormh : h * ‖D.y s‖ ≤ h * D.Y0 := mul_le_mul_of_nonneg_left hY hhpos.le
    have hle1 : h * D.Y0 ≤ h * (D.Y0 + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hhpos.le
    have hcomb := hnormh.trans hle1
    nlinarith [hcomb, hmul, D.hr0]
  have hzmem : zstar D s h ∈ Metric.closedBall (0 : Vec d) D.r0 := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hzstar_norm
  have h0mem : (0 : Vec d) ∈ Metric.closedBall (0 : Vec d) D.r0 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_zero]; exact D.hr0.le
  have hle_hC : h ≤ 1 / 2 := by
    have := hhh1
    simp only [h1, lt_min_iff] at this
    exact le_of_lt (lt_of_lt_of_le this.2.2 (by norm_num))
  have hle_hC1 : h ≤ 1 / (2 * (C + 1)) := by
    have := hhh1
    simp only [h1, lt_min_iff] at this
    exact le_of_lt this.2.1
  have hhC : h * C ≤ 1 / 2 := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * (C + 1))).mp hle_hC1
    nlinarith [hCnn]
  -- Taylor bound for a_i at 0
  have htay := taylor1_bound (G := D.a i) (x0 := 0) (R := D.r0) (M := D.A2)
    (fun z hz => D.haC2 i z hz) (fun z hz => D.ha2 i z hz) D.hA2 hzmem
  have ha0 : D.a i 0 = 0 := (D.haI i).mpr hi
  have hzsub : zstar D s h - 0 = h • D.y s := by simp [zstar]
  have hlin : fderiv ℝ (D.a i) 0 (zstar D s h) =
      h * fderiv ℝ (D.a i) 0 (D.y s) := by
    rw [zstar, map_smul, smul_eq_mul]
  have herr : |D.a i (zstar D s h) / h - fderiv ℝ (D.a i) 0 (D.y s)| ≤ h * C := by
    have hbound : |D.a i (zstar D s h) - h * fderiv ℝ (D.a i) 0 (D.y s)| ≤
        D.A2 * (h * ‖D.y s‖) ^ 2 := by
      have h := htay
      rw [Real.norm_eq_abs, ha0, hzsub, map_smul, smul_eq_mul,
        norm_smul, Real.norm_eq_abs, abs_of_pos hhpos] at h
      simpa using h
    have hnorm : h * ‖D.y s‖ ≤ h * D.Y0 := mul_le_mul_of_nonneg_left hY hhpos.le
    have hsq : (h * ‖D.y s‖) ^ 2 ≤ h ^ 2 * D.Y0 ^ 2 := by
      have hnn : 0 ≤ h * ‖D.y s‖ := mul_nonneg hhpos.le (norm_nonneg _)
      have h1 := pow_le_pow_left₀ hnn hnorm 2
      have h2 : (h * D.Y0) ^ 2 = h ^ 2 * D.Y0 ^ 2 := by ring
      linarith
    have h2 : |D.a i (zstar D s h) / h - fderiv ℝ (D.a i) 0 (D.y s)| ≤
        (D.A2 * (h * ‖D.y s‖) ^ 2) / h := by
      have hdiv := div_le_div_of_nonneg_right hbound hhpos.le
      -- |a/h - J| = |a - hJ|/h
      have heq : D.a i (zstar D s h) / h - fderiv ℝ (D.a i) 0 (D.y s) =
          (D.a i (zstar D s h) - h * fderiv ℝ (D.a i) 0 (D.y s)) / h := by
        field_simp [hhpos.ne']
      rw [heq, abs_div, abs_of_pos hhpos]
      exact hdiv
    have h3 : (D.A2 * (h * ‖D.y s‖) ^ 2) / h = D.A2 * h * ‖D.y s‖ ^ 2 := by
      field_simp [hhpos.ne']
    have h4 : D.A2 * h * ‖D.y s‖ ^ 2 ≤ D.A2 * h * D.Y0 ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg (D.y s)) hY 2
      nlinarith [D.hA2, hhpos]
    have h5 : D.A2 * h * D.Y0 ^ 2 = h * C := by dsimp [C]; ring
    linarith
  -- relation between wgt and lam
  have hwgt_eq : wgt D s h i = lam D s i *
      Real.exp (D.a i (zstar D s h) / h - fderiv ℝ (D.a i) 0 (D.y s)) := by
    unfold wgt lam
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have herr_abs : |D.a i (zstar D s h) / h - fderiv ℝ (D.a i) 0 (D.y s)| ≤ 1 := by
    have := herr
    have := hhC
    linarith [hhpos]
  have hexp_le : |Real.exp (D.a i (zstar D s h) / h - fderiv ℝ (D.a i) 0 (D.y s)) - 1| ≤
      2 * |D.a i (zstar D s h) / h - fderiv ℝ (D.a i) 0 (D.y s)| :=
    Real.abs_exp_sub_one_le herr_abs
  have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (D.a i (zstar D s h) / h -
      fderiv ℝ (D.a i) 0 (D.y s)) := by
    have hexp0 := Real.add_one_le_exp (D.a i (zstar D s h) / h - fderiv ℝ (D.a i) 0 (D.y s))
    have hlow : -(1 / 2 : ℝ) ≤ D.a i (zstar D s h) / h - fderiv ℝ (D.a i) 0 (D.y s) := by
      have hl := (abs_le.mp herr).1
      linarith [hhC]
    linarith
  have hlam_lo := (D.hlam s hs i hi).1
  have hlam_hi := (D.hlam s hs i hi).2
  have hexp_le_sum : Real.exp (D.a i (zstar D s h) / h - fderiv ℝ (D.a i) 0 (D.y s)) ≤ 2 := by
    have := (abs_le.mp hexp_le).2
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hwgt_eq]
    have hpos : 0 ≤ lam D s i := le_trans D.hlmin.le hlam_lo
    calc D.lmin / 2 = D.lmin * (1 / 2) := by ring
      _ ≤ lam D s i * Real.exp (D.a i (zstar D s h) / h - fderiv ℝ (D.a i) 0 (D.y s)) :=
          mul_le_mul hlam_lo hexp_ge (by norm_num) hpos
  · rw [hwgt_eq]
    have hpos : 0 ≤ lam D s i := le_trans D.hlmin.le hlam_lo
    calc lam D s i * Real.exp (D.a i (zstar D s h) / h - fderiv ℝ (D.a i) 0 (D.y s))
        ≤ D.lmax * 2 := mul_le_mul hlam_hi hexp_le_sum (by positivity) D.hlmax.le
      _ = 2 * D.lmax := by ring
  · rw [hwgt_eq]
    have hpos : 0 < lam D s i := lt_of_lt_of_le D.hlmin hlam_lo
    calc |lam D s i * Real.exp (D.a i (zstar D s h) / h - fderiv ℝ (D.a i) 0 (D.y s)) -
          lam D s i|
        = lam D s i * |Real.exp (D.a i (zstar D s h) / h - fderiv ℝ (D.a i) 0 (D.y s)) - 1| := by
          have hmul : lam D s i * Real.exp (D.a i (zstar D s h) / h - fderiv ℝ (D.a i) 0 (D.y s)) -
              lam D s i = lam D s i * (Real.exp (D.a i (zstar D s h) / h - fderiv ℝ (D.a i) 0 (D.y s)) - 1) := by ring
          rw [hmul, abs_mul, abs_of_pos hpos]
      _ ≤ D.lmax * (2 * |D.a i (zstar D s h) / h - fderiv ℝ (D.a i) 0 (D.y s)|) :=
          mul_le_mul hlam_hi hexp_le (abs_nonneg _) D.hlmax.le
      _ ≤ D.lmax * (2 * (h * C)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left herr (by norm_num)) D.hlmax.le
      _ = (2 * D.lmax * C) * h := by ring
      _ ≤ (4 * D.lmax * (D.A2 * D.Y0 ^ 2)) * h := by
          have hC : C = D.A2 * D.Y0 ^ 2 := rfl
          rw [← hC]
          have hprod : 0 ≤ D.lmax * C * h :=
            mul_nonneg (mul_nonneg D.hlmax.le hCnn) hhpos.le
          nlinarith [hprod]

lemma zstar_mem_closedBall (D : LocalData d k) {s h : ℝ} (hs : s ∈ D.K) (hh : 0 < h)
    (hsmall : h ≤ D.r0 / (2 * (D.Y0 + 1))) :
    zstar D s h ∈ Metric.closedBall (0 : Vec d) D.r0 := by
  rw [Metric.mem_closedBall, dist_zero_right, zstar, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
  have hY := D.hy s hs
  have hmul : h * (D.Y0 + 1) ≤ D.r0 / 2 := by
    have := (le_div_iff₀ (show 0 < 2 * (D.Y0 + 1) by linarith [D.hY0])).mp hsmall
    linarith
  have hnormh : h * ‖D.y s‖ ≤ h * D.Y0 := mul_le_mul_of_nonneg_left hY hh.le
  have hle1 : h * D.Y0 ≤ h * (D.Y0 + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hh.le
  have hcomb := hnormh.trans hle1
  nlinarith [hcomb, hmul, D.hr0]

lemma a_lipschitz (D : LocalData d k) (i : Fin k) {x y : Vec d}
    (hx : x ∈ Metric.closedBall (0 : Vec d) D.r0)
    (hy : y ∈ Metric.closedBall (0 : Vec d) D.r0) :
    |D.a i x - D.a i y| ≤ D.A1 * ‖x - y‖ := by
  have hdiff : ∀ z ∈ Metric.closedBall (0 : Vec d) D.r0, DifferentiableAt ℝ (D.a i) z := by
    intro z hz
    exact (D.haC2 i z hz).differentiableAt (by norm_num)
  have h := norm_fderiv_sub_le_of_fderiv_bound (f := D.a i) (x0 := 0) (R := D.r0)
    (M := D.A1) hdiff (fun z hz => D.ha1 i z hz) hx hy
  rw [Real.norm_eq_abs] at h
  exact h

lemma grad_a_diff_bound (D : LocalData d k) (i : Fin k) {x : Vec d}
    (hx : x ∈ Metric.closedBall (0 : Vec d) D.r0) :
    ‖fderiv ℝ (D.a i) x - fderiv ℝ (D.a i) 0‖ ≤ D.A2 * ‖x‖ := by
  have h0 : (0 : Vec d) ∈ Metric.closedBall (0 : Vec d) D.r0 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_zero]; exact D.hr0.le
  have h := norm_fderiv_sub_le_of_hess_bound (G := D.a i) (x0 := 0) (R := D.r0)
    (M := D.A2) (fun z hz => D.haC2 i z hz) (fun z hz => D.ha2 i z hz) hx h0
  simpa [sub_zero] using h

lemma grad_g_diff_bound (D : LocalData d k) {s : ℝ} (hs : s ∈ D.K) {x : Vec d}
    (hx : x ∈ Metric.closedBall (0 : Vec d) D.r0) :
    ‖fderiv ℝ (D.g s) x - fderiv ℝ (D.g s) 0‖ ≤ D.G2 * ‖x‖ := by
  have h0 : (0 : Vec d) ∈ Metric.closedBall (0 : Vec d) D.r0 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_zero]; exact D.hr0.le
  have h := norm_fderiv_sub_le_of_hess_bound (G := D.g s) (x0 := 0) (R := D.r0)
    (M := D.G2) (fun z hz => D.hgC2 s hs z hz) (fun z hz => D.hg2 s hs z hz) hx h0
  simpa [sub_zero] using h

lemma contDiffAt2_g (D : LocalData d k) {s : ℝ} {x : Vec d} (hs : s ∈ D.K)
    (hx : x ∈ Metric.closedBall (0 : Vec d) D.r0) :
    ContDiffAt ℝ 2 (D.g s) x := D.hgC2 s hs x hx

lemma contDiffAt2_a (D : LocalData d k) (i : Fin k) {x : Vec d}
    (hx : x ∈ Metric.closedBall (0 : Vec d) D.r0) :
    ContDiffAt ℝ 2 (D.a i) x := D.haC2 i x hx

lemma fderiv_Lh_apply (D : LocalData d k) {s : ℝ} (hs : s ∈ D.K) {h : ℝ}
    {x : Vec d} (hx : x ∈ Metric.closedBall (0 : Vec d) D.r0) (v : Vec d) :
    fderiv ℝ (Lh D s h) x v =
      fderiv ℝ (D.g s) x v +
        ∑ i : Fin k, wgt D s h i * fderiv ℝ (D.a i) x v := by
  have hg : DifferentiableAt ℝ (D.g s) x := (D.hgC2 s hs x hx).differentiableAt (by norm_num)
  have ha : ∀ i : Fin k, DifferentiableAt ℝ (D.a i) x := fun i =>
    (D.haC2 i x hx).differentiableAt (by norm_num)
  have hsum : DifferentiableAt ℝ (fun y => ∑ i : Fin k, wgt D s h i * D.a i y) x :=
    DifferentiableAt.fun_sum fun i _ => (ha i).const_mul (wgt D s h i)
  have hder : fderiv ℝ (Lh D s h) x =
      fderiv ℝ (D.g s) x + fderiv ℝ (fun y => ∑ i : Fin k, wgt D s h i * D.a i y) x := by
    unfold Lh
    exact fderiv_fun_add hg hsum
  rw [hder, ContinuousLinearMap.add_apply]
  congr 1
  rw [fderiv_sum_fin (fun i => fun y => wgt D s h i * D.a i y) x
    (fun i => (ha i).const_mul (wgt D s h i))]
  have hsum_eval : ∀ (s' : Finset (Fin k)) (L : Fin k → Vec d →L[ℝ] ℝ),
      (∑ i ∈ s', L i) v = ∑ i ∈ s', L i v := by
    intro s' L
    classical
    induction s' using Finset.induction_on with
    | empty => simp
    | @insert i s' hi ih => simp [Finset.sum_insert hi, ih]
  rw [hsum_eval Finset.univ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_const_mul (ha i) (wgt D s h i)]
  rfl

lemma sum_ite_mem_eq {k : ℕ} (I : Finset (Fin k)) (f : Fin k → ℝ) :
    (∑ i : Fin k, if i ∈ I then f i else 0) = ∑ i ∈ I, f i := by
  classical
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp

end Sphere.Proofs.M528Work.D3
