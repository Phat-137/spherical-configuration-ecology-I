import SphereTasks.Part1B
import SphereTasks.Part3
import SphereTasks.Part4

noncomputable section
namespace Sphere.Proofs
open Sphere.Tasks
open Sphere
open scoped RealInnerProductSpace BigOperators

private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma inner_xyz (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪xyz x₁ y₁ z₁, xyz x₂ y₂ z₂⟫ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [inner_eq_sum_fin3]
  simp [xyz]

private noncomputable def c₁ (h : ℝ) : ℝ := h
private noncomputable def c₂ (h : ℝ) : ℝ := 2 * h - 1
private noncomputable def c₃ (h : ℝ) : ℝ := -h + (1 - h) * (Real.sqrt 2 / 2)
private noncomputable def c₄ (h : ℝ) : ℝ := -h - (1 - h) * (Real.sqrt 2 / 2)

private noncomputable def explicitAntiprism (h : ℝ) : Points 8 :=
  let r := Real.sqrt (1 - h)
  let d := r * (Real.sqrt 2 / 2)
  let z := Real.sqrt h
  ![xyz r 0 z, xyz 0 r z, xyz (-r) 0 z, xyz 0 (-r) z,
    xyz d d (-z), xyz (-d) d (-z), xyz (-d) (-d) (-z), xyz d (-d) (-z)]

private lemma antiprism_eq_explicit {h : ℝ} (hh0 : 0 ≤ h) :
    antiprism h = explicitAntiprism h := by
  have hs : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh0
  have hns : (-Real.sqrt h) ^ 2 = h := by rw [neg_sq, hs]
  have hp2 : Real.pi * (2 : ℝ)⁻¹ = Real.pi / 2 := by ring
  have hp3 : (3 : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi := by ring
  have h14 : Real.pi / 2 + Real.pi / 4 = Real.pi / 4 + Real.pi / 2 := by ring
  have h24 : (2 : ℝ) * (Real.pi / 2) + Real.pi / 4 = Real.pi / 4 + Real.pi := by ring
  have h34 : (3 : ℝ) * (Real.pi / 2) + Real.pi / 4 = (Real.pi / 4 + Real.pi / 2) + Real.pi := by ring
  funext i
  fin_cases i <;>
    simp only [antiprism, explicitAntiprism, polar]
  · norm_num [hs, hp2]
  · norm_num [hs, hp2, Real.cos_pi_div_two, Real.sin_pi_div_two]
  · norm_num [hs]
    rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.cos_pi, Real.sin_pi]
    simp
  · norm_num [hs]
    rw [hp3, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  · norm_num [hns, Real.cos_pi_div_four, Real.sin_pi_div_four]
  · norm_num [hns]
    rw [h14, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp
  · norm_num [hns]
    rw [h24, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp
  · norm_num [hns]
    rw [h34, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp

private lemma antiprism_unit {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (i : Fin 8) :
    ‖antiprism h i‖ = 1 := by
  rw [antiprism_eq_explicit hh0]
  have hh : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh0
  have hr : Real.sqrt (1 - h) ^ 2 = 1 - h := Real.sq_sqrt (sub_nonneg.mpr hh1)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : ‖explicitAntiprism h i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_sum_fin3]
    fin_cases i <;>
      simp [explicitAntiprism, xyz] <;>
      nlinarith [hh, hr, hs2]
  nlinarith [norm_nonneg (explicitAntiprism h i)]

private lemma sqrt2_bounds : 0 < Real.sqrt 2 / 2 ∧ Real.sqrt 2 / 2 < 1 := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_lt : Real.sqrt 2 < 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  exact ⟨by positivity, by linarith⟩

private lemma antiprism_pairs {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (f : ℝ → ℝ) :
    Energy (dot f) (antiprism h) =
      8 * f (c₁ h) + 4 * f (c₂ h) + 8 * f (c₃ h) + 8 * f (c₄ h) := by
  rw [antiprism_eq_explicit hh0]
  have hh : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh0
  have hr : Real.sqrt (1 - h) ^ 2 = 1 - h := Real.sq_sqrt (sub_nonneg.mpr hh1)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [Energy, dot, Finset.sum_filter, Fin.sum_univ_eight, Fin.lt_def]
  norm_num
  simp only [explicitAntiprism, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, inner_xyz]
  ring_nf
  simp only [hh, hr, hs2]
  have e2a : -(1 - h) + h = c₂ h := by unfold c₂; ring
  have e2b : (1 - h) * 2 * (-1 / 2) + h = c₂ h := by unfold c₂; ring
  have e3 : (1 - h) * Real.sqrt 2 * (1 / 2) - h = c₃ h := by unfold c₃; ring
  have e4 : (1 - h) * Real.sqrt 2 * (-1 / 2) - h = c₄ h := by unfold c₄; ring
  rw [e2a, e2b, e3, e4]
  unfold c₁
  ring

private lemma c_lt_one {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h < 1) :
    c₁ h < 1 ∧ c₂ h < 1 ∧ c₃ h < 1 ∧ c₄ h < 1 := by
  obtain ⟨hs2_pos, hs2_lt⟩ := sqrt2_bounds
  refine ⟨hh1, ?_, ?_, ?_⟩
  · unfold c₂; linarith
  · unfold c₃; nlinarith
  · unfold c₄; nlinarith

private lemma explicit_pair_lt_one {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    {i j : Fin 8} (hij : i < j) : ⟪explicitAntiprism h i, explicitAntiprism h j⟫ < 1 := by
  have hh : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh0.le
  have hr : Real.sqrt (1 - h) ^ 2 = 1 - h := Real.sq_sqrt (sub_nonneg.mpr hh1.le)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨hc1, hc2, hc3, hc4⟩ := c_lt_one hh0.le hh1
  have h1 : h < 1 := hc1
  have h2 : 2 * h - 1 < 1 := hc2
  have h3 : -h + (1 - h) * (Real.sqrt 2 / 2) < 1 := hc3
  have h4 : -h - (1 - h) * (Real.sqrt 2 / 2) < 1 := hc4
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd hij (by decide)
    | (simp [explicitAntiprism, inner_xyz];
       ring_nf;
       simp only [hh, hr, hs2];
       nlinarith [h1, h2, h3, h4])

private lemma antiprism_config {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    Configuration (antiprism h) := by
  have hunit := antiprism_unit hh0.le hh1.le
  refine ⟨?_, hunit⟩
  intro i j he
  by_contra hne
  have hlt : ⟪antiprism h i, antiprism h j⟫ < 1 := by
    rw [antiprism_eq_explicit hh0.le]
    rcases lt_trichotomy i j with hij | heq | hji
    · exact explicit_pair_lt_one hh0 hh1 hij
    · exact (hne heq).elim
    · rw [real_inner_comm]
      exact explicit_pair_lt_one hh0 hh1 hji
  rw [he, real_inner_self_eq_norm_sq, hunit j, one_pow] at hlt
  exact lt_irrefl (1 : ℝ) hlt



private lemma sum_pairs_one :
    ∑ i : Fin 8, ∑ _j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), (1 : ℝ) = 28 := by
  have h1nat : (∑ i : Fin 8, ((Finset.univ.filter (fun j : Fin 8 => i < j)).card)) = 28 := by
    decide
  have hc : ∀ i : Fin 8, (∑ _j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), (1:ℝ)) =
      ((Finset.univ.filter (fun j : Fin 8 => i < j)).card : ℝ) := by
    intro i; simp
  simp_rw [hc]
  exact_mod_cast h1nat

private lemma sum_pairs_const (a : ℝ) :
    (∑ i : Fin 8, ∑ _j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), a) = 28 * a := by
  calc
    (∑ i : Fin 8, ∑ _j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), a)
        = (∑ i : Fin 8, ∑ _j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), (1 : ℝ)) * a := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            simp
    _ = 28 * a := by rw [sum_pairs_one]

private lemma energy_poly_eq (a b c d e : ℝ) (X : Points 8) :
    Energy (dot (fun t => a + b * (1 + t) + c * (1 + t) ^ 2 + d * (1 + t) ^ 3 +
      e * (1 + t) ^ 4)) X =
      28 * a + b * shiftSum X 1 + c * shiftSum X 2 + d * shiftSum X 3 + e * shiftSum X 4 := by
  simp only [Energy, dot, shiftSum, Finset.sum_add_distrib]
  rw [sum_pairs_const a]
  simp_rw [← Finset.mul_sum]
  simp only [pow_one]

private lemma shiftSum_antiprism_one {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    shiftSum (antiprism h) 1 = 24 := by
  unfold shiftSum
  rw [antiprism_pairs hh0 hh1 (fun t => (1 + t) ^ 1)]
  simp only [c₁, c₂, c₃, c₄]
  ring

private lemma shiftSum_antiprism_two {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    shiftSum (antiprism h) 2 = 48 * h ^ 2 - 32 * h + 32 := by
  unfold shiftSum
  rw [antiprism_pairs hh0 hh1 (fun t => (1 + t) ^ 2)]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [c₁, c₂, c₃, c₄]
  ring_nf
  rw [hs2]
  ring

private lemma shiftSum_antiprism_three {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    shiftSum (antiprism h) 3 = 144 * h ^ 2 - 96 * h + 48 := by
  unfold shiftSum
  rw [antiprism_pairs hh0 hh1 (fun t => (1 + t) ^ 3)]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [c₁, c₂, c₃, c₄]
  ring_nf
  rw [hs2]
  ring

private lemma shiftSum_antiprism_four {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    shiftSum (antiprism h) 4 = 36 + fourthShift h := by
  unfold shiftSum
  rw [antiprism_pairs hh0 hh1 (fun t => (1 + t) ^ 4)]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs4 : Real.sqrt 2 ^ 4 = 4 := by
    rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, hs2]
    norm_num
  simp only [c₁, c₂, c₃, c₄]
  unfold fourthShift fourthRaw
  ring_nf
  rw [hs4, hs2]
  ring

private lemma energy_antiprism_eq (a b c d e h : ℝ) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    Energy (dot (fun t => a + b * (1 + t) + c * (1 + t) ^ 2 + d * (1 + t) ^ 3 +
      e * (1 + t) ^ 4)) (antiprism h) =
      (28 * a + 24 * b + (80 / 3) * c + 32 * d + 36 * e) +
        (48 * (c + 3 * d) * (1 / 3 - h) ^ 2 + e * fourthShift h) := by
  rw [energy_poly_eq]
  rw [shiftSum_antiprism_one hh0 hh1, shiftSum_antiprism_two hh0 hh1,
    shiftSum_antiprism_three hh0 hh1, shiftSum_antiprism_four hh0 hh1]
  ring

private lemma sqMin_lt_0325 : sqMin < 0.325 := by
  unfold sqMin
  have h2 : (1.4 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hden : 0 < 1 + 2 * Real.sqrt 2 := by positivity
  rw [div_lt_iff₀ hden]
  nlinarith

private lemma hStar_le_one_third (X : Points 8) : hStar X ≤ 1 / 3 := by
  unfold hStar
  have h := Real.sqrt_nonneg ((‖∑ i, X i‖ ^ 2 + frameError X) / 96)
  linarith

private noncomputable def Hpart (c d e h : ℝ) : ℝ :=
  48 * (c + 3 * d) * (1 / 3 - h) ^ 2 + e * fourthShift h

private lemma Hpart_sub_eq {c d e h r : ℝ}
    (hroot : e * fourthSlope h + 96 * (c + 3 * d) * (h - 1 / 3) = 0) :
    Hpart c d e r - Hpart c d e h =
      (r - h) ^ 2 *
        (48 * (c + 3 * d) +
          4 * e * (105 * h ^ 2 + 70 * h * r + 35 * r ^ 2 - 120 * h - 60 * r + 114)) := by
  have hpoly :
      Hpart c d e r - Hpart c d e h -
          (r - h) ^ 2 *
            (48 * (c + 3 * d) +
              4 * e * (105 * h ^ 2 + 70 * h * r + 35 * r ^ 2 - 120 * h - 60 * r + 114)) =
        (r - h) * (e * fourthSlope h + 96 * (c + 3 * d) * (h - 1 / 3)) := by
    unfold Hpart fourthShift fourthRaw fourthSlope
    ring
  rw [hroot, mul_zero] at hpoly
  linarith

private lemma Hpart_bracket_pos {c d e h r : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 < e) :
    0 < 48 * (c + 3 * d) +
          4 * e * (105 * h ^ 2 + 70 * h * r + 35 * r ^ 2 - 120 * h - 60 * r + 114) := by
  have hq : 0 ≤ c + 3 * d := by linarith
  have hP : 0 < 105 * h ^ 2 + 70 * h * r + 35 * r ^ 2 - 120 * h - 60 * r + 114 := by
    have hid : 105 * h ^ 2 + 70 * h * r + 35 * r ^ 2 - 120 * h - 60 * r + 114 =
        35 * (r + h - 6 / 7) ^ 2 + 70 * (h - 3 / 7) ^ 2 + 528 / 7 := by ring
    rw [hid]
    positivity
  nlinarith [mul_pos he hP]

private lemma Hpart_le {c d e h r : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 < e)
    (hroot : e * fourthSlope h + 96 * (c + 3 * d) * (h - 1 / 3) = 0) :
    Hpart c d e h ≤ Hpart c d e r := by
  have hdiff := Hpart_sub_eq (c := c) (d := d) (e := e) (h := h) (r := r) hroot
  have hbr := Hpart_bracket_pos (c := c) (d := d) (e := e) (h := h) (r := r) hc hd he
  have hnonneg : 0 ≤ (r - h) ^ 2 *
      (48 * (c + 3 * d) +
        4 * e * (105 * h ^ 2 + 70 * h * r + 35 * r ^ 2 - 120 * h - 60 * r + 114)) :=
    mul_nonneg (sq_nonneg _) hbr.le
  linarith

private lemma Hpart_lt_of_ne {c d e h r : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 < e)
    (hroot : e * fourthSlope h + 96 * (c + 3 * d) * (h - 1 / 3) = 0) (hne : r ≠ h) :
    Hpart c d e h < Hpart c d e r := by
  have hdiff := Hpart_sub_eq (c := c) (d := d) (e := e) (h := h) (r := r) hroot
  have hbr := Hpart_bracket_pos (c := c) (d := d) (e := e) (h := h) (r := r) hc hd he
  have hsq : 0 < (r - h) ^ 2 := by
    rw [sq]
    exact mul_self_pos.mpr (sub_ne_zero.mpr hne)
  have hpos : 0 < (r - h) ^ 2 *
      (48 * (c + 3 * d) +
        4 * e * (105 * h ^ 2 + 70 * h * r + 35 * r ^ 2 - 120 * h - 60 * r + 114)) :=
    mul_pos hsq hbr
  linarith

private noncomputable def eqnFun (c d e h : ℝ) : ℝ :=
  e * fourthSlope h + 96 * (c + 3 * d) * (h - 1 / 3)

private lemma eqnFun_continuous (c d e : ℝ) : Continuous (eqnFun c d e) := by
  unfold eqnFun fourthSlope
  fun_prop

private lemma eqnFun_strictMono (hM416 : M416) {c d e : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 < e) : StrictMono (eqnFun c d e) := by
  intro x y hxy
  unfold eqnFun
  have h1 : fourthSlope x < fourthSlope y := hM416.2.2.1 hxy
  have he1 : e * fourthSlope x < e * fourthSlope y := mul_lt_mul_of_pos_left h1 he
  have hq : 0 ≤ c + 3 * d := by linarith
  have hcoef : 0 ≤ 96 * (c + 3 * d) := by positivity
  have hlin : 96 * (c + 3 * d) * (x - 1 / 3) ≤ 96 * (c + 3 * d) * (y - 1 / 3) := by
    apply mul_le_mul_of_nonneg_left _ hcoef
    linarith
  linarith

private lemma eqnFun_at_h0_le (hM416 : M416) {c d e h0 : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hroot0 : fourthSlope h0 = 0) : eqnFun c d e h0 ≤ 0 := by
  have h0lt : h0 < 1 / 3 := by
    have := (hM416.2.1 h0 hroot0).2
    linarith
  unfold eqnFun
  rw [hroot0, mul_zero, zero_add]
  have hq : 0 ≤ c + 3 * d := by linarith
  have hcoef : 0 ≤ 96 * (c + 3 * d) := by positivity
  exact mul_nonpos_of_nonneg_of_nonpos hcoef (by linarith)

private lemma eqnFun_at_one_third_pos {c d e : ℝ} (he : 0 < e) :
    0 < eqnFun c d e (1 / 3) := by
  unfold eqnFun
  have hcalc : fourthSlope (1 / 3) = 128 / 27 := by norm_num [fourthSlope]
  rw [hcalc]
  have : (1 / 3 : ℝ) - 1 / 3 = 0 := by ring
  rw [this, mul_zero, add_zero]
  positivity

private lemma eqnFun_exists_unique (hM416 : M416) {c d e h0 : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 < e) (hroot0 : fourthSlope h0 = 0) :
    ∃ h ∈ Set.Ico h0 (1 / 3), eqnFun c d e h = 0 ∧
      ∀ r ∈ Set.Ico h0 (1 / 3), eqnFun c d e r = 0 → r = h := by
  have h0lt : h0 < 1 / 3 := by
    have := (hM416.2.1 h0 hroot0).2
    linarith
  have hcont : Continuous (eqnFun c d e) := eqnFun_continuous c d e
  have hle : eqnFun c d e h0 ≤ 0 := eqnFun_at_h0_le hM416 hc hd hroot0
  have hpos : 0 < eqnFun c d e (1 / 3) := eqnFun_at_one_third_pos (c := c) (d := d) he
  have hmem : (0 : ℝ) ∈ Set.Icc (eqnFun c d e h0) (eqnFun c d e (1 / 3)) := ⟨hle, hpos.le⟩
  have himg := intermediate_value_Icc (a := h0) (b := 1 / 3) (by linarith) hcont.continuousOn hmem
  obtain ⟨h, hhIcc, hhzero⟩ := himg
  have hhlt : h < 1 / 3 := by
    rcases lt_or_eq_of_le hhIcc.2 with hlt | heq
    · exact hlt
    · exfalso
      rw [heq] at hhzero
      linarith
  refine ⟨h, ⟨hhIcc.1, hhlt⟩, hhzero, ?_⟩
  intro r hr hrzero
  have hmono := eqnFun_strictMono hM416 hc hd he
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hmono hlt
    rw [hrzero, hhzero] at this
    exact lt_irrefl (0 : ℝ) this
  · have := hmono hgt
    rw [hhzero, hrzero] at this
    exact lt_irrefl (0 : ℝ) this

theorem verifiedM424 (hM416 : M416) (hM423 : M423) : M424 := by
  intro a b c d e h0 hb hc hd he hSlope
  dsimp only
  obtain ⟨h, hhIco, hhroot, huniq⟩ := eqnFun_exists_unique hM416 hc hd he hSlope
  have hhroot' : e * fourthSlope h + 96 * (c + 3 * d) * (h - 1 / 3) = 0 := by
    simpa [eqnFun] using hhroot
  have huniq' : ∀ r ∈ Set.Ico h0 (1 / 3),
      e * fourthSlope r + 96 * (c + 3 * d) * (r - 1 / 3) = 0 → r = h := by
    intro r hr hrz
    exact huniq r hr (by simpa [eqnFun] using hrz)
  have h0_bounds := hM416.2.1 h0 hSlope
  have h0_lo : 0.325 < h0 := h0_bounds.1
  have h0_hi : h0 < 0.326 := h0_bounds.2
  have h0_lt_13 : h0 < 1 / 3 := by linarith
  have h0_pos : 0 < h0 := by linarith
  have hsqMin_le_h0 : sqMin ≤ h0 := by
    have := sqMin_lt_0325
    linarith
  have h_ge_h0 : h0 ≤ h := hhIco.1
  have h_lt_13 : h < 1 / 3 := hhIco.2
  have h_pos : 0 < h := lt_of_lt_of_le h0_pos h_ge_h0
  have h_le_one : h ≤ 1 := by linarith
  have hconf_ant : Configuration (antiprism h) := antiprism_config h_pos (by linarith)
  let f : ℝ → ℝ := fun t => a + b * (1 + t) + c * (1 + t) ^ 2 + d * (1 + t) ^ 3 +
    e * (1 + t) ^ 4
  have hEanti_h : Energy (dot f) (antiprism h) =
      (28 * a + 24 * b + (80 / 3) * c + 32 * d + 36 * e) + Hpart c d e h := by
    have hh := energy_antiprism_eq a b c d e h h_pos.le h_le_one
    simpa [f, Hpart] using hh
  have hMinimum : Minimum (dot f) (antiprism h) := by
    refine ⟨hconf_ant, ?_⟩
    intro Y hYconf
    let hY := sharedH Y h0
    have hY_ge : h0 ≤ hY := le_max_left h0 (hStar Y)
    have hY_le13 : hY ≤ 1 / 3 := max_le h0_lt_13.le (hStar_le_one_third Y)
    have hY_nonneg : 0 ≤ hY := le_trans h0_pos.le hY_ge
    have hY_le_one : hY ≤ 1 := by linarith
    have h423Y := hM423 Y h0 h0 hYconf hSlope hsqMin_le_h0 (le_refl h0)
    have hS1Y : shiftSum (antiprism hY) 1 ≤ shiftSum Y 1 :=
      h423Y.1 1 (by norm_num) (by norm_num)
    have hS2Y : shiftSum (antiprism hY) 2 ≤ shiftSum Y 2 :=
      h423Y.1 2 (by norm_num) (by norm_num)
    have hS3Y : shiftSum (antiprism hY) 3 ≤ shiftSum Y 3 :=
      h423Y.1 3 (by norm_num) (by norm_num)
    have hS4Y : shiftSum (antiprism hY) 4 ≤ shiftSum Y 4 :=
      h423Y.1 4 (by norm_num) (by norm_num)
    have hAntiY_eq : Energy (dot f) (antiprism hY) =
        28 * a + b * shiftSum (antiprism hY) 1 + c * shiftSum (antiprism hY) 2 +
          d * shiftSum (antiprism hY) 3 + e * shiftSum (antiprism hY) 4 := by
      simpa [f] using energy_poly_eq a b c d e (antiprism hY)
    have hY_eq : Energy (dot f) Y =
        28 * a + b * shiftSum Y 1 + c * shiftSum Y 2 + d * shiftSum Y 3 +
          e * shiftSum Y 4 := by
      simpa [f] using energy_poly_eq a b c d e Y
    have hAntiY_le_Y : Energy (dot f) (antiprism hY) ≤ Energy (dot f) Y := by
      rw [hAntiY_eq, hY_eq]
      have hb1 : b * shiftSum (antiprism hY) 1 ≤ b * shiftSum Y 1 :=
        mul_le_mul_of_nonneg_left hS1Y hb
      have hc2 : c * shiftSum (antiprism hY) 2 ≤ c * shiftSum Y 2 :=
        mul_le_mul_of_nonneg_left hS2Y hc
      have hd3 : d * shiftSum (antiprism hY) 3 ≤ d * shiftSum Y 3 :=
        mul_le_mul_of_nonneg_left hS3Y hd
      have he4 : e * shiftSum (antiprism hY) 4 ≤ e * shiftSum Y 4 :=
        mul_le_mul_of_nonneg_left hS4Y he.le
      linarith
    have hAntiY_eq2 : Energy (dot f) (antiprism hY) =
        (28 * a + 24 * b + (80 / 3) * c + 32 * d + 36 * e) + Hpart c d e hY := by
      have hh := energy_antiprism_eq a b c d e hY hY_nonneg hY_le_one
      simpa [f, Hpart] using hh
    have hHpart_le : Hpart c d e h ≤ Hpart c d e hY :=
      Hpart_le (c := c) (d := d) (e := e) (h := h) (r := hY) hc hd he hhroot'
    have hAnti_le : Energy (dot f) (antiprism h) ≤ Energy (dot f) (antiprism hY) := by
      rw [hEanti_h, hAntiY_eq2]
      linarith
    exact le_trans hAnti_le hAntiY_le_Y
  have hUnique : ∀ Y : Points 8, Minimum (dot f) Y → shape Y = shape (antiprism h) := by
    intro Z hZmin
    have hZconf : Configuration Z := hZmin.1
    have hZle : Energy (dot f) Z ≤ Energy (dot f) (antiprism h) :=
      hZmin.2 (antiprism h) hconf_ant
    have hAntileZ : Energy (dot f) (antiprism h) ≤ Energy (dot f) Z := by
      -- repeat comparison with Z
      let hZ := sharedH Z h0
      have hZ_ge : h0 ≤ hZ := le_max_left h0 (hStar Z)
      have hZ_le13 : hZ ≤ 1 / 3 := max_le h0_lt_13.le (hStar_le_one_third Z)
      have hZ_nonneg : 0 ≤ hZ := le_trans h0_pos.le hZ_ge
      have hZ_le_one : hZ ≤ 1 := by linarith
      have h423Z := hM423 Z h0 h0 hZconf hSlope hsqMin_le_h0 (le_refl h0)
      have hS1Z : shiftSum (antiprism hZ) 1 ≤ shiftSum Z 1 :=
        h423Z.1 1 (by norm_num) (by norm_num)
      have hS2Z : shiftSum (antiprism hZ) 2 ≤ shiftSum Z 2 :=
        h423Z.1 2 (by norm_num) (by norm_num)
      have hS3Z : shiftSum (antiprism hZ) 3 ≤ shiftSum Z 3 :=
        h423Z.1 3 (by norm_num) (by norm_num)
      have hS4Z : shiftSum (antiprism hZ) 4 ≤ shiftSum Z 4 :=
        h423Z.1 4 (by norm_num) (by norm_num)
      have hAntiZ_eq : Energy (dot f) (antiprism hZ) =
          28 * a + b * shiftSum (antiprism hZ) 1 + c * shiftSum (antiprism hZ) 2 +
            d * shiftSum (antiprism hZ) 3 + e * shiftSum (antiprism hZ) 4 := by
        simpa [f] using energy_poly_eq a b c d e (antiprism hZ)
      have hZ_eq : Energy (dot f) Z =
          28 * a + b * shiftSum Z 1 + c * shiftSum Z 2 + d * shiftSum Z 3 +
            e * shiftSum Z 4 := by
        simpa [f] using energy_poly_eq a b c d e Z
      have hAntiZ_le_Z : Energy (dot f) (antiprism hZ) ≤ Energy (dot f) Z := by
        rw [hAntiZ_eq, hZ_eq]
        have hb1 : b * shiftSum (antiprism hZ) 1 ≤ b * shiftSum Z 1 :=
          mul_le_mul_of_nonneg_left hS1Z hb
        have hc2 : c * shiftSum (antiprism hZ) 2 ≤ c * shiftSum Z 2 :=
          mul_le_mul_of_nonneg_left hS2Z hc
        have hd3 : d * shiftSum (antiprism hZ) 3 ≤ d * shiftSum Z 3 :=
          mul_le_mul_of_nonneg_left hS3Z hd
        have he4 : e * shiftSum (antiprism hZ) 4 ≤ e * shiftSum Z 4 :=
          mul_le_mul_of_nonneg_left hS4Z he.le
        linarith
      have hAntiZ_eq2 : Energy (dot f) (antiprism hZ) =
          (28 * a + 24 * b + (80 / 3) * c + 32 * d + 36 * e) + Hpart c d e hZ := by
        have hh := energy_antiprism_eq a b c d e hZ hZ_nonneg hZ_le_one
        simpa [f, Hpart] using hh
      have hHpart_le : Hpart c d e h ≤ Hpart c d e hZ :=
        Hpart_le (c := c) (d := d) (e := e) (h := h) (r := hZ) hc hd he hhroot'
      have hAnti_le : Energy (dot f) (antiprism h) ≤ Energy (dot f) (antiprism hZ) := by
        rw [hEanti_h, hAntiZ_eq2]
        linarith
      exact le_trans hAnti_le hAntiZ_le_Z
    have hEZeq : Energy (dot f) Z = Energy (dot f) (antiprism h) := le_antisymm hZle hAntileZ
    let hZ := sharedH Z h0
    have hZ_ge : h0 ≤ hZ := le_max_left h0 (hStar Z)
    have hZ_le13 : hZ ≤ 1 / 3 := max_le h0_lt_13.le (hStar_le_one_third Z)
    have hZ_nonneg : 0 ≤ hZ := le_trans h0_pos.le hZ_ge
    have hZ_le_one : hZ ≤ 1 := by linarith
    have h423Z := hM423 Z h0 h0 hZconf hSlope hsqMin_le_h0 (le_refl h0)
    have hS1Z : shiftSum (antiprism hZ) 1 ≤ shiftSum Z 1 :=
      h423Z.1 1 (by norm_num) (by norm_num)
    have hS2Z : shiftSum (antiprism hZ) 2 ≤ shiftSum Z 2 :=
      h423Z.1 2 (by norm_num) (by norm_num)
    have hS3Z : shiftSum (antiprism hZ) 3 ≤ shiftSum Z 3 :=
      h423Z.1 3 (by norm_num) (by norm_num)
    have hS4Z : shiftSum (antiprism hZ) 4 ≤ shiftSum Z 4 :=
      h423Z.1 4 (by norm_num) (by norm_num)
    have hAntiZ_eq : Energy (dot f) (antiprism hZ) =
        28 * a + b * shiftSum (antiprism hZ) 1 + c * shiftSum (antiprism hZ) 2 +
          d * shiftSum (antiprism hZ) 3 + e * shiftSum (antiprism hZ) 4 := by
      simpa [f] using energy_poly_eq a b c d e (antiprism hZ)
    have hZ_eq : Energy (dot f) Z =
        28 * a + b * shiftSum Z 1 + c * shiftSum Z 2 + d * shiftSum Z 3 +
          e * shiftSum Z 4 := by
      simpa [f] using energy_poly_eq a b c d e Z
    have hAntiZ_le_Z : Energy (dot f) (antiprism hZ) ≤ Energy (dot f) Z := by
      rw [hAntiZ_eq, hZ_eq]
      have hb1 : b * shiftSum (antiprism hZ) 1 ≤ b * shiftSum Z 1 :=
        mul_le_mul_of_nonneg_left hS1Z hb
      have hc2 : c * shiftSum (antiprism hZ) 2 ≤ c * shiftSum Z 2 :=
        mul_le_mul_of_nonneg_left hS2Z hc
      have hd3 : d * shiftSum (antiprism hZ) 3 ≤ d * shiftSum Z 3 :=
        mul_le_mul_of_nonneg_left hS3Z hd
      have he4 : e * shiftSum (antiprism hZ) 4 ≤ e * shiftSum Z 4 :=
        mul_le_mul_of_nonneg_left hS4Z he.le
      linarith
    have hAntiZ_eq2 : Energy (dot f) (antiprism hZ) =
        (28 * a + 24 * b + (80 / 3) * c + 32 * d + 36 * e) + Hpart c d e hZ := by
      have hh := energy_antiprism_eq a b c d e hZ hZ_nonneg hZ_le_one
      simpa [f, Hpart] using hh
    have hHpart_le_Z : Hpart c d e h ≤ Hpart c d e hZ :=
      Hpart_le (c := c) (d := d) (e := e) (h := h) (r := hZ) hc hd he hhroot'
    have hAntiZ_le_h : Energy (dot f) (antiprism hZ) ≤ Energy (dot f) (antiprism h) := by
      rw [← hEZeq]; exact hAntiZ_le_Z
    have hHpart_Z_le_h : Hpart c d e hZ ≤ Hpart c d e h := by
      rw [hEanti_h, hAntiZ_eq2] at hAntiZ_le_h
      linarith
    have hHpart_eq : Hpart c d e h = Hpart c d e hZ :=
      le_antisymm hHpart_le_Z hHpart_Z_le_h
    have hZ_eq_h : hZ = h := by
      by_contra hne
      have hlt := Hpart_lt_of_ne (c := c) (d := d) (e := e) (h := h) (r := hZ)
        hc hd he hhroot' hne
      linarith
    have hEantiZ_eq_Z : Energy (dot f) (antiprism hZ) = Energy (dot f) Z := by
      have h1 : Energy (dot f) (antiprism hZ) = Energy (dot f) (antiprism h) := by
        rw [hAntiZ_eq2, hEanti_h, hHpart_eq]
      exact h1.trans hEZeq.symm
    have hsumzero : b * (shiftSum Z 1 - shiftSum (antiprism hZ) 1) +
        c * (shiftSum Z 2 - shiftSum (antiprism hZ) 2) +
        d * (shiftSum Z 3 - shiftSum (antiprism hZ) 3) +
        e * (shiftSum Z 4 - shiftSum (antiprism hZ) 4) = 0 := by
      have hEq := hEantiZ_eq_Z
      rw [hAntiZ_eq, hZ_eq] at hEq
      ring_nf at hEq ⊢
      linarith
    have hbD1 : 0 ≤ b * (shiftSum Z 1 - shiftSum (antiprism hZ) 1) :=
      mul_nonneg hb (sub_nonneg.mpr hS1Z)
    have hcD2 : 0 ≤ c * (shiftSum Z 2 - shiftSum (antiprism hZ) 2) :=
      mul_nonneg hc (sub_nonneg.mpr hS2Z)
    have hdD3 : 0 ≤ d * (shiftSum Z 3 - shiftSum (antiprism hZ) 3) :=
      mul_nonneg hd (sub_nonneg.mpr hS3Z)
    have heD4 : 0 ≤ e * (shiftSum Z 4 - shiftSum (antiprism hZ) 4) :=
      mul_nonneg he.le (sub_nonneg.mpr hS4Z)
    have heD4zero : e * (shiftSum Z 4 - shiftSum (antiprism hZ) 4) = 0 := by
      nlinarith
    have hD4zero : shiftSum Z 4 - shiftSum (antiprism hZ) 4 = 0 :=
      (mul_eq_zero.mp heD4zero).resolve_left he.ne'
    have hS4eq : shiftSum (antiprism hZ) 4 = shiftSum Z 4 := by linarith
    have hshapeZ : shape Z = shape (antiprism hZ) := h423Z.2.mp hS4eq
    simpa [hZ_eq_h] using hshapeZ
  exact ⟨h, hhIco, hhroot', huniq', hMinimum, hUnique⟩

end Sphere.Proofs
