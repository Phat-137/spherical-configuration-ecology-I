import SphereTasks.Part1B
import SphereTasks.Part3
import SphereTasks.Part4

noncomputable section
namespace Sphere.Proofs
open Sphere.Tasks
open Sphere
open scoped RealInnerProductSpace BigOperators

/-! ### Basic combinatorial and shape-invariance lemmas -/

private theorem antiprism_eq_squarePair (h : ℝ) : antiprism h = squarePair h (Real.pi / 4) := by
  funext i
  fin_cases i <;> simp [antiprism, squarePair] <;> congr 2 <;> ring

private lemma sum_all_pairs_eq {n : ℕ} (g : Fin n → Fin n → ℝ) (hsym : ∀ i j, g i j = g j i) :
    ∑ i : Fin n, ∑ j : Fin n, g i j =
      (∑ i : Fin n, g i i) + 2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), g i j := by
  have hrow (i : Fin n) :
      ∑ j : Fin n, g i j =
        g i i + (∑ j ∈ Finset.univ.filter (fun j => i < j), g i j) +
        (∑ j ∈ Finset.univ.filter (fun j => j < i), g i j) := by
    simp only [Finset.sum_filter]
    rw [add_assoc, ← Finset.sum_add_distrib]
    have hdiag : g i i = ∑ j : Fin n, if j = i then g i j else 0 := by simp
    rw [hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · simp [hlt.ne, hlt.not_gt, hlt]
    · simp
    · simp [hgt.ne', hgt, hgt.not_gt]
  simp_rw [hrow, Finset.sum_add_distrib]
  have hswap :
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => j < i), g i j =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), g i j := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [hsym i j]
  rw [hswap]
  ring

private lemma pairSum_perm {n : ℕ} (f : Fin n → Fin n → ℝ) (hsym : ∀ i j, f i j = f j i)
    (σ : Equiv.Perm (Fin n)) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), f (σ i) (σ j)) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), f i j := by
  have hdouble : ∑ i : Fin n, ∑ j : Fin n, f (σ i) (σ j) =
      ∑ i : Fin n, ∑ j : Fin n, f i j := by
    calc
      ∑ i : Fin n, ∑ j : Fin n, f (σ i) (σ j)
          = ∑ i : Fin n, ∑ j : Fin n, f (σ i) j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            exact Equiv.sum_comp σ (fun j => f (σ i) j)
      _ = ∑ j : Fin n, ∑ i : Fin n, f (σ i) j := Finset.sum_comm
      _ = ∑ j : Fin n, ∑ i : Fin n, f i j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            exact Equiv.sum_comp σ (fun i => f i j)
      _ = ∑ i : Fin n, ∑ j : Fin n, f i j := Finset.sum_comm
  have hdiag : ∑ i : Fin n, f (σ i) (σ i) = ∑ i : Fin n, f i i :=
    Equiv.sum_comp σ (fun i => f i i)
  have h1 := sum_all_pairs_eq (fun i j => f (σ i) (σ j)) (fun i j => hsym (σ i) (σ j))
  have h2 := sum_all_pairs_eq f hsym
  linarith

private lemma shiftSum_eq_of_shape_eq {n : ℕ} (X Y : Points n) (k : ℕ)
    (h : shape X = shape Y) : shiftSum X k = shiftSum Y k := by
  rw [Sphere.shape_eq_iff] at h
  obtain ⟨Q, σ, hQ⟩ := h
  unfold shiftSum Energy dot
  simp_rw [hQ, Q.inner_map_map]
  let f : Fin n → Fin n → ℝ := fun i j => (1 + ⟪Y i, Y j⟫) ^ k
  have hsym : ∀ i j, f i j = f j i := by
    intro i j; simp [f, real_inner_comm]
  exact pairSum_perm f hsym σ

private lemma angle_eq_pi_div_four_of_shiftSum_eq (hM422 : M422)
    {h θ : ℝ} (hh0 : 0 ≤ h) (hh1 : h < 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 4)
    (heq : shiftSum (squarePair h θ) 4 = shiftSum (antiprism h) 4) : θ = Real.pi / 4 := by
  have h422 := (hM422 h θ hh0 hh1.le).2
  have hzero : 4 * (1 - h) ^ 4 * Real.cos (2 * θ) ^ 2 = 0 := by
    rw [heq, sub_self] at h422
    exact h422.symm
  have h4 : (4 : ℝ) * (1 - h) ^ 4 ≠ 0 := by
    apply mul_ne_zero (by norm_num)
    apply pow_ne_zero
    linarith
  have hcos_sq : Real.cos (2 * θ) ^ 2 = 0 := (mul_eq_zero.mp hzero).resolve_left h4
  have hcos : Real.cos (2 * θ) = 0 := by
    have := sq_nonneg (Real.cos (2 * θ))
    nlinarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmem : 2 * θ ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have hmem1 : Real.pi / 2 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith⟩
  have h2eq : 2 * θ = Real.pi / 2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hs := Real.strictAntiOn_cos hmem hmem1 hlt
      rw [Real.cos_pi_div_two] at hs
      linarith
    · have hs := Real.strictAntiOn_cos hmem1 hmem hgt
      rw [Real.cos_pi_div_two] at hs
      linarith
  linarith

/-- Equality angle recovery: if a configuration is congruent to a two-layer square at angle θ
and its fourth shifted power sum equals that of the antiprism at the same height, then
θ = π/4 and the configuration is congruent to the antiprism. -/
private theorem equality_angle_recovery (hM422 : M422)
    {X : Points 8} {h θ : ℝ} (hh0 : 0 ≤ h) (hh1 : h < 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 4)
    (hshape : shape X = shape (squarePair h θ))
    (heq : shiftSum X 4 = shiftSum (antiprism h) 4) :
    θ = Real.pi / 4 ∧ shape X = shape (antiprism h) := by
  have hsum : shiftSum (squarePair h θ) 4 = shiftSum (antiprism h) 4 := by
    rw [← shiftSum_eq_of_shape_eq X (squarePair h θ) 4 hshape]
    exact heq
  have hθ := angle_eq_pi_div_four_of_shiftSum_eq hM422 hh0 hh1 hθ0 hθ1 hsum
  refine ⟨hθ, ?_⟩
  calc
    shape X = shape (squarePair h θ) := hshape
    _ = shape (squarePair h (Real.pi / 4)) := by rw [hθ]
    _ = shape (antiprism h) := by rw [antiprism_eq_squarePair]

/-! ### Expansions of shifted power sums -/

private lemma sum_pairs_one :
    ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), (1 : ℝ) = 28 := by
  have h1nat : (∑ i : Fin 8, ((Finset.univ.filter (fun j : Fin 8 => i < j)).card)) = 28 := by
    decide
  have hc : ∀ i : Fin 8, (∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), (1:ℝ)) =
      ((Finset.univ.filter (fun j : Fin 8 => i < j)).card : ℝ) := by
    intro i; simp
  simp_rw [hc]
  exact_mod_cast h1nat

private lemma shiftSum_one (X : Points 8) : shiftSum X 1 = 28 + moment X 1 := by
  unfold shiftSum moment Energy dot
  simp only [pow_one]
  simp_rw [Finset.sum_add_distrib]
  rw [sum_pairs_one]

private lemma shiftSum_two (X : Points 8) : shiftSum X 2 = 28 + 2 * moment X 1 + moment X 2 := by
  unfold shiftSum moment Energy dot
  simp_rw [show ∀ t : ℝ, (1 + t) ^ 2 = 1 + 2 * t + t ^ 2 by intro t; ring]
  simp_rw [Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]
  simp only [pow_one]
  rw [sum_pairs_one]

private lemma shiftSum_three (X : Points 8) :
    shiftSum X 3 = 28 + 3 * moment X 1 + 3 * moment X 2 + moment X 3 := by
  unfold shiftSum moment Energy dot
  simp_rw [show ∀ t : ℝ, (1 + t) ^ 3 = 1 + 3 * t + 3 * t ^ 2 + t ^ 3 by intro t; ring]
  simp_rw [Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]
  simp only [pow_one]
  rw [sum_pairs_one]

private lemma frameError_nonneg (X : Points 8) : 0 ≤ frameError X := by
  unfold frameError
  positivity

private lemma tensorSq_three_nonneg (X : Points 8) : 0 ≤ tensorSq X 3 := by
  unfold tensorSq
  positivity

private lemma tensorSq_three_eq_zero_of_thirdZero {X : Points 8} (h : thirdZero X) :
    tensorSq X 3 = 0 := by
  unfold tensorSq
  refine Finset.sum_eq_zero fun a _ => ?_
  simp [Fin.prod_univ_three, h (a 0) (a 1) (a 2)]

/-! ### Moments of arbitrary configurations and of antiprisms -/

private lemma shiftSum_X_one (hM122 : M122) (X : Points 8) (hU : UnitPoints X) :
    shiftSum X 1 = 24 + ‖∑ i, X i‖ ^ 2 / 2 := by
  rw [shiftSum_one]
  have h1 := (hM122 8 X hU).1
  norm_num at h1
  linarith

private lemma shiftSum_X_two (hM122 : M122) (X : Points 8) (hU : UnitPoints X) :
    shiftSum X 2 = 80 / 3 + ‖∑ i, X i‖ ^ 2 + frameError X / 2 := by
  rw [shiftSum_two]
  have h1 := (hM122 8 X hU).1
  have h2 := (hM122 8 X hU).2
  norm_num at h1 h2
  linarith

private lemma shiftSum_X_three (hM121 : M121) (hM122 : M122) (X : Points 8) (hU : UnitPoints X) :
    shiftSum X 3 = 32 + 3 / 2 * ‖∑ i, X i‖ ^ 2 + 3 / 2 * frameError X + tensorSq X 3 / 2 := by
  rw [shiftSum_three]
  have h1 := (hM122 8 X hU).1
  have h2 := (hM122 8 X hU).2
  have h3 := hM121 8 3 X hU
  norm_num at h1 h2 h3
  linarith

private lemma sqMin_pos : 0 < sqMin := by
  unfold sqMin
  positivity

private lemma sqMin_le_one_third : sqMin ≤ 1 / 3 := by
  unfold sqMin
  have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hden : 0 < 1 + 2 * Real.sqrt 2 := by positivity
  rw [div_le_div_iff₀ hden (by norm_num : (0:ℝ) < 3)]
  nlinarith

private lemma sqMin_lt_0325 : sqMin < 0.325 := by
  unfold sqMin
  have h2 : (1.4 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hden : 0 < 1 + 2 * Real.sqrt 2 := by positivity
  rw [div_lt_iff₀ hden]
  nlinarith

private lemma antiprism_unit (hM405 : M405) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    UnitPoints (antiprism h) := ((hM405.2.2.2.2 h hh0 hh1).1).2

private lemma shiftSum_antiprism_one (hM405 : M405) (hM416 : M416) (hM122 : M122)
    {h : ℝ} (hhsq : sqMin ≤ h) (hh13 : h ≤ 1 / 3) :
    shiftSum (antiprism h) 1 = 24 := by
  have hpos : 0 < h := lt_of_lt_of_le sqMin_pos hhsq
  have hlt1 : h < 1 := by linarith
  have hU := antiprism_unit hM405 hpos hlt1
  have hcent : Centered (antiprism h) := (hM416.2.2.2 h hhsq hh13).1
  have h1 := (hM122 8 (antiprism h) hU).1
  have hzero : ‖∑ i, antiprism h i‖ ^ 2 = 0 := by
    unfold Centered at hcent
    rw [hcent]
    simp
  rw [hzero] at h1
  norm_num at h1
  rw [shiftSum_one]
  linarith

private lemma shiftSum_antiprism_two (hM405 : M405) (hM416 : M416) (hM122 : M122)
    {h : ℝ} (hhsq : sqMin ≤ h) (hh13 : h ≤ 1 / 3) :
    shiftSum (antiprism h) 2 = 80 / 3 + 48 * (1 / 3 - h) ^ 2 := by
  have hpos : 0 < h := lt_of_lt_of_le sqMin_pos hhsq
  have hlt1 : h < 1 := by linarith
  have hU := antiprism_unit hM405 hpos hlt1
  have hcent : Centered (antiprism h) := (hM416.2.2.2 h hhsq hh13).1
  have hfe : frameError (antiprism h) = 96 * (1 / 3 - h) ^ 2 := (hM416.2.2.2 h hhsq hh13).2.2.1
  have h1 := (hM122 8 (antiprism h) hU).1
  have h2 := (hM122 8 (antiprism h) hU).2
  have hzero : ‖∑ i, antiprism h i‖ ^ 2 = 0 := by
    unfold Centered at hcent
    rw [hcent]
    simp
  rw [hzero] at h1
  rw [hfe] at h2
  norm_num at h1 h2
  rw [shiftSum_two]
  linarith

private lemma shiftSum_antiprism_three (hM405 : M405) (hM416 : M416) (hM121 : M121) (hM122 : M122)
    {h : ℝ} (hhsq : sqMin ≤ h) (hh13 : h ≤ 1 / 3) :
    shiftSum (antiprism h) 3 = 32 + 144 * (1 / 3 - h) ^ 2 := by
  have hpos : 0 < h := lt_of_lt_of_le sqMin_pos hhsq
  have hlt1 : h < 1 := by linarith
  have hU := antiprism_unit hM405 hpos hlt1
  have h416 := hM416.2.2.2 h hhsq hh13
  have hcent : Centered (antiprism h) := h416.1
  have hthird : thirdZero (antiprism h) := h416.2.1
  have hfe : frameError (antiprism h) = 96 * (1 / 3 - h) ^ 2 := h416.2.2.1
  have h1 := (hM122 8 (antiprism h) hU).1
  have h2 := (hM122 8 (antiprism h) hU).2
  have h3 := hM121 8 3 (antiprism h) hU
  have hzero : ‖∑ i, antiprism h i‖ ^ 2 = 0 := by
    unfold Centered at hcent
    rw [hcent]
    simp
  have hts : tensorSq (antiprism h) 3 = 0 := tensorSq_three_eq_zero_of_thirdZero hthird
  rw [hzero] at h1
  rw [hfe] at h2
  rw [hts] at h3
  norm_num at h1 h2 h3
  rw [shiftSum_three]
  linarith

/-! ### sharedH bounds and strict decrease of the quartic reference -/

private lemma hStar_le_one_third (X : Points 8) : hStar X ≤ 1 / 3 := by
  unfold hStar
  have h := Real.sqrt_nonneg ((‖∑ i, X i‖ ^ 2 + frameError X) / 96)
  linarith

private lemma sharedH_bound (X : Points 8) {l : ℝ} (hl3 : l ≤ 1 / 3) :
    48 * (1 / 3 - sharedH X l) ^ 2 ≤ (‖∑ i, X i‖ ^ 2 + frameError X) / 2 := by
  unfold sharedH hStar
  set A := (‖∑ i, X i‖ ^ 2 + frameError X) / 96 with hA
  set h := max l (1 / 3 - Real.sqrt A) with hh
  have hge : 1 / 3 - Real.sqrt A ≤ h := le_max_right _ _
  have hle13 : h ≤ 1 / 3 := max_le hl3 (by have := Real.sqrt_nonneg A; linarith)
  have hnonneg : 0 ≤ 1 / 3 - h := by linarith
  have hA0 : 0 ≤ A := by
    rw [hA]
    have h1 : 0 ≤ ‖∑ i, X i‖ ^ 2 := sq_nonneg _
    have h2 := frameError_nonneg X
    positivity
  have hsq : (1 / 3 - h) ^ 2 ≤ (Real.sqrt A) ^ 2 := by
    exact pow_le_pow_left₀ hnonneg (by linarith) 2
  rw [Real.sq_sqrt hA0] at hsq
  have hAeq : A = (‖∑ i, X i‖ ^ 2 + frameError X) / 96 := rfl
  rw [hAeq] at hsq
  linarith

private lemma fourthShift_sub_eq (x y : ℝ) :
    fourthShift y - fourthShift x =
      (y - x) * (fourthSlope ((x + y) / 2) - 10 * (x - y) ^ 2 * (6 - 7 * (x + y))) := by
  unfold fourthShift fourthRaw fourthSlope
  ring

private lemma fourthShift_strictAntiOn {h0 : ℝ} (hmono : StrictMono fourthSlope)
    (hroot : fourthSlope h0 = 0) (hh0 : h0 < 0.33) :
    StrictAntiOn fourthShift (Set.Icc sqMin h0) := by
  intro x hx y hy hxy
  have hsum : x + y < 6 / 7 := by
    have hx' : x < h0 := lt_of_lt_of_le hxy hy.2
    nlinarith [hx', hy.2, hh0]
  have hmid : (x + y) / 2 < h0 := by linarith [hxy, hy.2]
  have hdmid : fourthSlope ((x + y) / 2) < 0 := by
    have := hmono hmid
    rw [hroot] at this
    exact this
  have h6 : 0 < 6 - 7 * (x + y) := by linarith
  have hsq : 0 ≤ (x - y) ^ 2 := sq_nonneg _
  have hbracket : fourthSlope ((x + y) / 2) - 10 * (x - y) ^ 2 * (6 - 7 * (x + y)) < 0 := by
    have := mul_nonneg hsq h6.le
    nlinarith
  have hpos : 0 < y - x := sub_pos.mpr hxy
  have hneg : fourthShift y - fourthShift x < 0 := by
    rw [fourthShift_sub_eq]
    exact mul_neg_of_pos_of_neg hpos hbracket
  linarith

/-! ### Main theorem -/

theorem verifiedM423 (hM405 : M405) (hM416 : M416) (hM421 : M421)
    (hM422 : M422) (hM121 : M121) (hM122 : M122) : M423 := by
  intro X l h0 hConf hSlope hsqMin hle_h0
  dsimp only
  let h := sharedH X l
  let hmin := sharedH X sqMin
  have hU : UnitPoints X := hConf.2
  -- bounds on h0
  have hroot := hM416.2.1 h0 hSlope
  have h0_lo : 0.325 < h0 := hroot.1
  have h0_hi : h0 < 0.326 := hroot.2
  have h0_lt_13 : h0 < 1 / 3 := by linarith
  have hsqMin_lt_h0 : sqMin < h0 := lt_trans sqMin_lt_0325 h0_lo
  -- bounds on h and hmin
  have h_ge : sqMin ≤ h := le_trans hsqMin (le_max_left l (hStar X))
  have h_le_13 : h ≤ 1 / 3 := max_le (le_trans hle_h0 h0_lt_13.le) (hStar_le_one_third X)
  have hpos : 0 < h := lt_of_lt_of_le sqMin_pos h_ge
  have hlt1 : h < 1 := by linarith
  have hmin_ge : sqMin ≤ hmin := le_max_left sqMin (hStar X)
  have hmin_le_13 : hmin ≤ 1 / 3 := max_le sqMin_le_one_third (hStar_le_one_third X)
  have hmin_pos : 0 < hmin := lt_of_lt_of_le sqMin_pos hmin_ge
  have hmin_lt1 : hmin < 1 := by linarith
  have hmin_le_h : hmin ≤ h := max_le_max hsqMin (le_refl (hStar X))
  -- key bound from the definition of sharedH
  have hkey : 48 * (1 / 3 - h) ^ 2 ≤ (‖∑ i, X i‖ ^ 2 + frameError X) / 2 := by
    have := sharedH_bound X (l := l) (le_trans hle_h0 h0_lt_13.le)
    simpa [h] using this
  -- degree 1, 2, 3 comparisons
  have hk1 : shiftSum (antiprism h) 1 ≤ shiftSum X 1 := by
    rw [shiftSum_antiprism_one hM405 hM416 hM122 h_ge h_le_13,
      shiftSum_X_one hM122 X hU]
    have := sq_nonneg ‖∑ i, X i‖
    linarith
  have hk2 : shiftSum (antiprism h) 2 ≤ shiftSum X 2 := by
    rw [shiftSum_antiprism_two hM405 hM416 hM122 h_ge h_le_13,
      shiftSum_X_two hM122 X hU]
    have := sq_nonneg ‖∑ i, X i‖
    linarith
  have hk3 : shiftSum (antiprism h) 3 ≤ shiftSum X 3 := by
    rw [shiftSum_antiprism_three hM405 hM416 hM121 hM122 h_ge h_le_13,
      shiftSum_X_three hM121 hM122 X hU]
    have hts := tensorSq_three_nonneg X
    linarith
  -- M421 at the lowest lower bound
  have h421 := hM421 X hConf
  have hWmin_le : shiftSum (antiprism hmin) 4 ≤ shiftSum X 4 := h421.1
  rcases lt_or_ge hmin h with hcase | hcase
  · -- Case B: the actual height is strictly larger than hmin
    have hstar_lt : hStar X < h := lt_of_le_of_lt (le_max_right sqMin (hStar X)) hcase
    have hstar_le_l : hStar X ≤ l := by
      by_contra hlt
      push_neg at hlt
      have hmax : h = hStar X := by
        change max l (hStar X) = hStar X
        exact max_eq_right hlt.le
      linarith
    have h_eq_l : h = l := by
      change max l (hStar X) = l
      exact max_eq_left hstar_le_l
    have h_le_h0 : h ≤ h0 := by rw [h_eq_l]; exact hle_h0
    have hmin_le_h0 : hmin ≤ h0 := le_trans hmin_le_h h_le_h0
    have hlt4 : fourthShift h < fourthShift hmin := by
      exact fourthShift_strictAntiOn hM416.2.2.1 hSlope (by linarith)
        ⟨hmin_ge, hmin_le_h0⟩ ⟨h_ge, h_le_h0⟩ hcase
    have hW_strict : shiftSum (antiprism h) 4 < shiftSum (antiprism hmin) 4 := by
      rw [(hM416.2.2.2 h h_ge h_le_13).2.2.2.2,
        (hM416.2.2.2 hmin hmin_ge hmin_le_13).2.2.2.2]
      linarith
    have hW_lt : shiftSum (antiprism h) 4 < shiftSum X 4 := lt_of_lt_of_le hW_strict hWmin_le
    refine ⟨?_, ?_⟩
    · intro k hk1' hk4
      interval_cases k
      · exact hk1
      · exact hk2
      · exact hk3
      · exact hW_lt.le
    · constructor
      · intro heq
        linarith
      · intro hshape
        have heq := shiftSum_eq_of_shape_eq X (antiprism h) 4 hshape
        linarith
  · -- Case A: h = hmin
    have h_eq_hmin : h = hmin := le_antisymm hcase hmin_le_h
    have hW_le : shiftSum (antiprism h) 4 ≤ shiftSum X 4 := by
      rw [h_eq_hmin]; exact hWmin_le
    refine ⟨?_, ?_⟩
    · intro k hk1' hk4
      interval_cases k
      · exact hk1
      · exact hk2
      · exact hk3
      · exact hW_le
    · constructor
      · intro heq
        have heqmin : shiftSum (antiprism hmin) 4 = shiftSum X 4 := by
          rw [← h_eq_hmin]; exact heq
        obtain ⟨θ, hθ0, hθ1, hshape⟩ := h421.2 heqmin
        have hshape' : shape X = shape (squarePair h θ) := by
          simpa [hmin, h_eq_hmin] using hshape
        have heq' : shiftSum X 4 = shiftSum (antiprism h) 4 := heq.symm
        obtain ⟨hθ, hsh⟩ := equality_angle_recovery hM422 hpos.le hlt1 hθ0 hθ1 hshape' heq'
        exact hsh
      · intro hshape
        exact (shiftSum_eq_of_shape_eq X (antiprism h) 4 hshape).symm

end Sphere.Proofs
