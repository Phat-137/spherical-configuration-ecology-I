import SphereWork.M728.LowSideSlots
import SphereWork.M728.LowMomentBridge

namespace Sphere.Proofs.M728Work

open Sphere Sphere.Tasks
open scoped BigOperators RealInnerProductSpace

noncomputable section

private theorem unit_coord_sq {v : E} (hv : ‖v‖ = 1) :
    (v 0)^2 + (v 1)^2 + (v 2)^2 = 1 := by
  have h : ⟪v, v⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hv]
    norm_num
  rw [vectorInner, Fin.sum_univ_three] at h
  linarith [h]

private theorem sumAllEdges_symm (g : EdgeWeight) (hs : ∀ i j, g i j = g j i) :
    2 * sumAllEdges g + ∑ i : Fin 8, g i i = ∑ i : Fin 8, ∑ j : Fin 8, g i j := by
  unfold sumAllEdges
  simp only [Finset.sum_filter, Fin.sum_univ_eight]
  norm_num
  linarith [hs 0 1, hs 0 2, hs 0 3, hs 0 4, hs 0 5, hs 0 6, hs 0 7,
    hs 1 2, hs 1 3, hs 1 4, hs 1 5, hs 1 6, hs 1 7,
    hs 2 3, hs 2 4, hs 2 5, hs 2 6, hs 2 7,
    hs 3 4, hs 3 5, hs 3 6, hs 3 7,
    hs 4 5, hs 4 6, hs 4 7,
    hs 5 6, hs 5 7,
    hs 6 7]

private theorem gram_sum_eq (X : Points 8) :
    (∑ i : Fin 8, ∑ j : Fin 8, ⟪X i, X j⟫) =
      ∑ p : Fin 3, (∑ i : Fin 8, X i p)^2 := by
  have h1 : ∀ i j : Fin 8, ⟪X i, X j⟫ = X i 0 * X j 0 + X i 1 * X j 1 + X i 2 * X j 2 := fun i j => by
    rw [vectorInner, Fin.sum_univ_three]
  simp_rw [h1, Finset.sum_add_distrib]
  rw [Fin.sum_univ_three]
  have sq_eq (p : Fin 3) : (∑ i : Fin 8, ∑ j : Fin 8, X i p * X j p) = (∑ i : Fin 8, X i p)^2 := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  rw [sq_eq 0, sq_eq 1, sq_eq 2]

private theorem gram_sq_sum_eq (X : Points 8) :
    (∑ i : Fin 8, ∑ j : Fin 8, ⟪X i, X j⟫^2) =
      ∑ p : Fin 3, ∑ q : Fin 3, (∑ i : Fin 8, X i p * X i q)^2 := by
  have expand (i j : Fin 8) :
      ⟪X i, X j⟫^2 = ∑ p : Fin 3, ∑ q : Fin 3, (X i p * X i q) * (X j p * X j q) := by
    rw [vectorInner, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three]
    ring
  simp_rw [expand]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [sq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

private theorem gram_cube_sum_eq (X : Points 8) :
    (∑ i : Fin 8, ∑ j : Fin 8, ⟪X i, X j⟫^3) =
      ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
        (∑ i : Fin 8, X i p * X i q * X i r)^2 := by
  have expand (i j : Fin 8) :
      ⟪X i, X j⟫^3 = ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
        (X i p * X i q * X i r) * (X j p * X j q * X j r) := by
    rw [vectorInner, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three]
    ring
  simp_rw [expand]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [sq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

theorem moment1_lower {X : Points 8} (hX : UnitPoints X) {u : E} (hu : ‖u‖ = 1) :
    (∑ i : Fin 8, ⟪X i, u⟫)^2 / 2 - 4 ≤ sumAllEdges (fun i j => ⟪X i, X j⟫) := by
  have hsym := sumAllEdges_symm (fun i j => ⟪X i, X j⟫) (fun i j => real_inner_comm (X j) (X i))
  have hdiag : (∑ i : Fin 8, ⟪X i, X i⟫) = 8 := by
    have h1 : ∀ i : Fin 8, ⟪X i, X i⟫ = 1 := fun i => by
      rw [real_inner_self_eq_norm_sq, hX i]; norm_num
    simp_rw [h1]; norm_num
  have hsum : (∑ i : Fin 8, ⟪X i, u⟫) =
      (∑ i : Fin 8, X i 0) * u 0 + (∑ i : Fin 8, X i 1) * u 1 + (∑ i : Fin 8, X i 2) * u 2 := by
    simp_rw [vectorInner, Fin.sum_univ_three, Finset.sum_add_distrib, Finset.sum_mul]
  have hcs : (∑ i : Fin 8, ⟪X i, u⟫)^2 ≤
      ∑ p : Fin 3, (∑ i : Fin 8, X i p)^2 := by
    rw [hsum, Fin.sum_univ_three]
    have hu1 := unit_coord_sq hu
    let a := ∑ i : Fin 8, X i 0
    let b := ∑ i : Fin 8, X i 1
    let c := ∑ i : Fin 8, X i 2
    change (a * u 0 + b * u 1 + c * u 2)^2 ≤ a^2 + b^2 + c^2
    nlinarith [sq_nonneg (a * u 1 - b * u 0), sq_nonneg (a * u 2 - c * u 0),
      sq_nonneg (b * u 2 - c * u 1), hu1]
  rw [← gram_sum_eq X] at hcs
  linarith [hsym, hdiag, hcs]

theorem moment2_lower {X : Points 8} (hX : UnitPoints X) :
    (3/4 : ℝ) * ((∑ i : Fin 8, (X i 2)^2) - 8/3)^2 + 20/3 ≤
      sumAllEdges (fun i j => ⟪X i, X j⟫^2) := by
  have hsym := sumAllEdges_symm (fun i j => ⟪X i, X j⟫^2)
    (fun i j => by rw [real_inner_comm])
  have hdiag : (∑ i : Fin 8, ⟪X i, X i⟫^2) = 8 := by
    have h1 : ∀ i : Fin 8, ⟪X i, X i⟫^2 = 1 := fun i => by
      rw [real_inner_self_eq_norm_sq, hX i]; norm_num
    simp_rw [h1]; norm_num
  let S : Fin 3 → Fin 3 → ℝ := fun p q => ∑ i : Fin 8, X i p * X i q
  have htr : S 0 0 + S 1 1 + S 2 2 = 8 := by
    change (∑ i : Fin 8, X i 0 * X i 0) + (∑ i : Fin 8, X i 1 * X i 1) +
      (∑ i : Fin 8, X i 2 * X i 2) = 8
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have h1 : ∀ i : Fin 8, X i 0 * X i 0 + X i 1 * X i 1 + X i 2 * X i 2 = 1 := by
      intro i; have := unit_coord_sq (hX i); linarith
    simp [h1]
  have hoff : (S 0 0)^2 + (S 1 1)^2 + (S 2 2)^2 ≤ ∑ p : Fin 3, ∑ q : Fin 3, (S p q)^2 := by
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (S 0 1), sq_nonneg (S 0 2), sq_nonneg (S 1 0),
      sq_nonneg (S 1 2), sq_nonneg (S 2 0), sq_nonneg (S 2 1)]
  have hdiagBound : (3/2 : ℝ) * (S 2 2 - 8/3)^2 + 64/3 ≤
      (S 0 0)^2 + (S 1 1)^2 + (S 2 2)^2 := by
    have hc : S 2 2 = 8 - S 0 0 - S 1 1 := by linarith [htr]
    rw [hc]
    nlinarith [sq_nonneg (S 0 0 - S 1 1)]
  have hS22 : S 2 2 = ∑ i : Fin 8, (X i 2)^2 := by
    change (∑ i : Fin 8, X i 2 * X i 2) = _
    simp_rw [sq]
  rw [← hS22]
  have hgr := gram_sq_sum_eq X
  change (∑ i : Fin 8, ∑ j : Fin 8, ⟪X i, X j⟫^2) = ∑ p : Fin 3, ∑ q : Fin 3, (S p q)^2 at hgr
  linarith [hsym, hdiag, hgr, hoff, hdiagBound]

theorem moment3_lower {X : Points 8} (hX : UnitPoints X) :
    -4 ≤ sumAllEdges (fun i j => ⟪X i, X j⟫^3) := by
  have hsym := sumAllEdges_symm (fun i j => ⟪X i, X j⟫^3)
    (fun i j => by rw [real_inner_comm])
  have hdiag : (∑ i : Fin 8, ⟪X i, X i⟫^3) = 8 := by
    have h1 : ∀ i : Fin 8, ⟪X i, X i⟫^3 = 1 := fun i => by
      rw [real_inner_self_eq_norm_sq, hX i]; norm_num
    simp_rw [h1]; norm_num
  have hnn : 0 ≤ ∑ i : Fin 8, ∑ j : Fin 8, ⟪X i, X j⟫^3 := by
    rw [gram_cube_sum_eq]
    exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
      Finset.sum_nonneg fun r _ => sq_nonneg _
  linarith [hsym, hdiag, hnn]

theorem polar_zero_norm (a : ℝ) : ‖polar 0 a‖ = 1 := by
  have h : ⟪polar 0 a, polar 0 a⟫ = 1 := by
    rw [polar_inner]
    norm_num
  have hsq : ‖polar 0 a‖^2 = 1 := by rwa [← real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (polar 0 a), hsq]

theorem adjacent_centroid_sum (a : Fin 5 → ℝ) (z : Fin 3 → ℝ)
    (hz : ∀ k, z k ∈ Set.Icc (-1:ℝ) 1) :
    sideCentroid (leftPoint a z 0) (leftPoint a z 1) (leftPoint a z 2) (leftPoint a z 3) +
      sideCentroid (rightPoint a z 0) (rightPoint a z 1) (rightPoint a z 2) (rightPoint a z 3) =
      ∑ i : Fin 8, ⟪adjacentRep a z i, polar 0 (a 3)⟫ := by
  have e0 := (inclination_ground (hz 0)).2
  have e1 := (inclination_ground (hz 1)).2
  have e2 := (inclination_ground (hz 2)).2
  have lx : angularCos (leftX a + leftY a) = Real.cos (a 1 - a 3) := by
    unfold angularCos
    rw [(left_angles a).2.2, show a 1 - a 3 = -(a 3 - a 1) by ring, Real.cos_neg]
  have ly : angularCos (leftY a) = Real.cos (a 2 - a 3) := by
    unfold angularCos
    rw [(left_angles a).2.1, show a 2 - a 3 = -(a 3 - a 2) by ring, Real.cos_neg]
  have rx : angularCos (rightX a + rightY a) = Real.cos (a 0 - a 3) := by
    unfold angularCos
    rw [(right_angles a).2.2, show a 0 + 2 * Real.pi - a 3 = a 0 - a 3 + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  have ry : angularCos (rightY a) = Real.cos (a 4 - a 3) := by
    unfold angularCos
    rw [(right_angles a).2.1]
  rw [Fin.sum_univ_eight]
  simp only [leftPoint, rightPoint, adjacentRep, sideCentroid, Matrix.cons_val,
    polar_inner, e0, e1, e2, lx, ly, rx, ry, sub_self, Real.cos_zero, neg_sq]
  norm_num
  ring

theorem adjacent_axial_sum (a : Fin 5 → ℝ) (z : Fin 3 → ℝ)
    (hz : ∀ k, z k ∈ Set.Icc (-1:ℝ) 1) :
    sideAxialMoment (leftPoint a z 0) (leftPoint a z 1) +
      sideAxialMoment (rightPoint a z 0) (rightPoint a z 1) =
      (∑ i : Fin 8, (adjacentRep a z i 2)^2) - 8/3 := by
  have d0 : angularCos (2 * inclination (z 0)) = 1 - 2 * (z 0)^2 := by
    have h := ring_pair_dot (hz 0) 0
    rw [polar_inner] at h
    have hsq := Real.sq_sqrt (show 0 ≤ 1 - (z 0)^2 by nlinarith [(hz 0).1, (hz 0).2])
    simp only [neg_sq, sub_self, Real.cos_zero, mul_one] at h
    linarith [h, hsq]
  have d1 : angularCos (2 * inclination (z 1)) = 1 - 2 * (z 1)^2 := by
    have h := ring_pair_dot (hz 1) 0
    rw [polar_inner] at h
    have hsq := Real.sq_sqrt (show 0 ≤ 1 - (z 1)^2 by nlinarith [(hz 1).1, (hz 1).2])
    simp only [neg_sq, sub_self, Real.cos_zero, mul_one] at h
    linarith [h, hsq]
  have d2 : angularCos (2 * inclination (z 2)) = 1 - 2 * (z 2)^2 := by
    have h := ring_pair_dot (hz 2) 0
    rw [polar_inner] at h
    have hsq := Real.sq_sqrt (show 0 ≤ 1 - (z 2)^2 by nlinarith [(hz 2).1, (hz 2).2])
    simp only [neg_sq, sub_self, Real.cos_zero, mul_one] at h
    linarith [h, hsq]
  rw [Fin.sum_univ_eight]
  simp only [leftPoint, rightPoint, adjacentRep, sideAxialMoment, Matrix.cons_val,
    d0, d1, d2, polar, xyz]
  norm_num
  ring

theorem shiftSum_eq_scaled (X : Points 8) (n : ℕ) :
    shiftSum X n = (4/3 : ℝ)^n * sumAllEdges (fun a b => scaledDot ⟪X a, X b⟫ ^ n) := by
  unfold shiftSum Energy dot sumAllEdges scaledDot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_pow]
  ring

theorem shiftSum_ref_eq_scaled (n : ℕ) :
    shiftSum (antiprism (1/3)) n = (4/3 : ℝ)^n * normalizedJ n := by
  unfold normalizedJ qEight
  rw [← mul_assoc, ← mul_pow]
  norm_num

end
end Sphere.Proofs.M728Work
