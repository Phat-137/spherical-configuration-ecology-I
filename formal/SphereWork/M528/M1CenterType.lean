import SphereTasks.Part5
import SphereWork.M528.M526.Center
import SphereWork.M528.M1GroupOrder

noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace Sphere.Proofs
namespace M528Work
open Sphere Sphere.Tasks
open Sphere.Proofs.M526Work

lemma cen0 (m : ℝ) : center m 0 = xyz 0 0 1 := by simp [center, gapLine, gapPoints]
lemma cen1 (m : ℝ) : center m 1 = polar m 0 := by simp [center, gapLine, gapPoints]
lemma cen2 (m : ℝ) : center m 2 = polar (-depth m) (Real.pi / 3) := by
  simp [center, gapLine, gapPoints, depth]; ring_nf
lemma cen3 (m : ℝ) : center m 3 = polar m (2 * Real.pi / 3) := by
  simp [center, gapLine, gapPoints]
lemma cen4 (m : ℝ) : center m 4 = polar (-depth m) Real.pi := by
  simp [center, gapLine, gapPoints, depth]; ring_nf
lemma cen5 (m : ℝ) : center m 5 = polar m (4 * Real.pi / 3) := by
  simp [center, gapLine, gapPoints, depth]; ring_nf
lemma cen6 (m : ℝ) : center m 6 = polar (-depth m) (5 * Real.pi / 3) := by
  simp [center, gapLine, gapPoints, depth]; ring_nf

private lemma center_sum (m : ℝ) :
    (∑ i : Fin 7, center m i) = xyz 0 0 (1 + 3 * m - 3 * depth m) := by
  rw [Fin.sum_univ_seven, cen0, cen1, cen2, cen3, cen4, cen5, cen6]
  ext k
  fin_cases k
  · simp [polar, xyz]
    have h1 : Real.cos (Real.pi / 3) = 1/2 := Real.cos_pi_div_three
    have h2 : Real.cos Real.pi = -1 := Real.cos_pi
    have h3 : Real.cos (5*Real.pi/3) = 1/2 := by
      rw [show 5*Real.pi/3 = 2*Real.pi - Real.pi/3 by ring, Real.cos_two_pi_sub, h1]
    have h4 : Real.cos 0 = 1 := Real.cos_zero
    have h5 : Real.cos (2*Real.pi/3) = -(1/2) := by
      rw [show 2*Real.pi/3 = Real.pi - Real.pi/3 by ring, Real.cos_pi_sub, h1]
    have h6 : Real.cos (4*Real.pi/3) = -(1/2) := by
      rw [show 4*Real.pi/3 = 2*Real.pi - 2*Real.pi/3 by ring, Real.cos_two_pi_sub, h5]
    simp only [xyz, h1, h2, h3, h4, h5, h6]
    ring
  · simp [polar, xyz]
    have h1 : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
    have h2 : Real.sin Real.pi = 0 := Real.sin_pi
    have h3 : Real.sin (5*Real.pi/3) = -(Real.sqrt 3 / 2) := by
      rw [show 5*Real.pi/3 = 2*Real.pi - Real.pi/3 by ring, Real.sin_two_pi_sub, h1]
    have h4 : Real.sin 0 = 0 := Real.sin_zero
    have h5 : Real.sin (2*Real.pi/3) = Real.sqrt 3 / 2 := by
      rw [show 2*Real.pi/3 = Real.pi - Real.pi/3 by ring, Real.sin_pi_sub, h1]
    have h6 : Real.sin (4*Real.pi/3) = -(Real.sqrt 3 / 2) := by
      rw [show 4*Real.pi/3 = 2*Real.pi - 2*Real.pi/3 by ring, Real.sin_two_pi_sub, h5]
    simp only [xyz, h1, h2, h3, h4, h5, h6]
    ring
  · simp [polar, xyz]
    ring

private lemma turn_xyz' (a s x y z : ℝ) :
    turn a s 1 (xyz x y z) =
      xyz (Real.cos a * x - Real.sin a * (s * y))
          (Real.sin a * x + Real.cos a * (s * y)) z := by
  ext k; fin_cases k <;> simp [turn, xyz]

private lemma xyz_inj' {x y z u v w : ℝ} (h : xyz x y z = xyz u v w) : x = u ∧ y = v ∧ z = w := by
  exact ⟨by simpa [xyz] using congrArg (fun p : E => p 0) h,
    by simpa [xyz] using congrArg (fun p : E => p 1) h,
    by simpa [xyz] using congrArg (fun p : E => p 2) h⟩

private lemma turn_north' (a s : ℝ) : turn a s 1 (xyz 0 0 1) = xyz 0 0 1 := by
  rw [turn_xyz']; simp

private lemma turn_polar_pos' (a z φ : ℝ) : turn a 1 1 (polar z φ) = polar z (φ + a) := by
  ext k; fin_cases k <;> simp [turn, polar, xyz, Real.cos_add, Real.sin_add] <;> ring

private lemma turn_polar_neg' (a z φ : ℝ) : turn a (-1) 1 (polar z φ) = polar z (a - φ) := by
  ext k; fin_cases k <;> simp [turn, polar, xyz, Real.cos_sub, Real.sin_sub] <;> ring

private lemma polar_add_two_pi' (z φ : ℝ) : polar z (φ + 2 * Real.pi) = polar z φ := by
  simp [polar, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma polar_sub_two_pi' (z φ : ℝ) : polar z (φ - 2 * Real.pi) = polar z φ := by
  simp [polar, Real.cos_sub_two_pi, Real.sin_sub_two_pi]

private lemma turn_add_pos' (a b : ℝ) (p : E) :
    turn (a + b) 1 1 p = turn a 1 1 (turn b 1 1 p) := by
  ext k; fin_cases k <;> simp [turn, xyz, Real.cos_add, Real.sin_add] <;> ring

private lemma turn_neg_comp' (a : ℝ) (p : E) :
    turn a (-1) 1 p = turn a 1 1 (turn 0 (-1) 1 p) := by
  ext k; fin_cases k <;> simp [turn, xyz]

private lemma turn_zero_pos' (p : E) : turn 0 1 1 p = p := by
  ext k; fin_cases k <;> simp [turn, xyz]

private lemma fin7_cases' (i : Fin 7) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
  fin_cases i <;> simp

private lemma fin3_cases' (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private def rotPermC : Fin 7 → Fin 7 := ![0, 3, 4, 5, 6, 1, 2]
private def refPermC : Fin 7 → Fin 7 := ![0, 1, 6, 5, 4, 3, 2]

private lemma rot_center (m : ℝ) (i : Fin 7) :
    turn (2 * Real.pi / 3) 1 1 (center m i) = center m (rotPermC i) := by
  rcases fin7_cases' i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show turn (2 * Real.pi / 3) 1 1 (center m 0) = center m 0
    rw [cen0, turn_north']
  · rw [cen1, turn_polar_pos', zero_add, ← cen3]; simp [rotPermC]
  · rw [cen2, turn_polar_pos']; change polar (-depth m) (Real.pi/3 + 2*Real.pi/3) = center m (rotPermC 2)
    rw [show Real.pi/3 + 2*Real.pi/3 = Real.pi by ring, ← cen4]; simp [rotPermC]
  · rw [cen3, turn_polar_pos']; change polar m (2*Real.pi/3 + 2*Real.pi/3) = center m (rotPermC 3)
    rw [show 2*Real.pi/3 + 2*Real.pi/3 = 4*Real.pi/3 by ring, ← cen5]; simp [rotPermC]
  · rw [cen4, turn_polar_pos']; change polar (-depth m) (Real.pi + 2*Real.pi/3) = center m (rotPermC 4)
    rw [show Real.pi + 2*Real.pi/3 = 5*Real.pi/3 by ring, ← cen6]; simp [rotPermC]
  · rw [cen5, turn_polar_pos']; change polar m (4*Real.pi/3 + 2*Real.pi/3) = center m (rotPermC 5)
    rw [show 4*Real.pi/3 + 2*Real.pi/3 = 0 + 2*Real.pi by ring, polar_add_two_pi', ← cen1]; simp [rotPermC]
  · rw [cen6, turn_polar_pos']; change polar (-depth m) (5*Real.pi/3 + 2*Real.pi/3) = center m (rotPermC 6)
    rw [show 5*Real.pi/3 + 2*Real.pi/3 = Real.pi/3 + 2*Real.pi by ring, polar_add_two_pi', ← cen2]; simp [rotPermC]

private lemma ref_center (m : ℝ) (i : Fin 7) :
    turn 0 (-1) 1 (center m i) = center m (refPermC i) := by
  rcases fin7_cases' i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show turn 0 (-1) 1 (center m 0) = center m 0
    rw [cen0, turn_north']
  · rw [cen1, turn_polar_neg', sub_zero, ← cen1]; simp [refPermC]
  · rw [cen2, turn_polar_neg']; change polar (-depth m) (0 - Real.pi/3) = center m (refPermC 2)
    rw [show 0 - Real.pi/3 = 5*Real.pi/3 - 2*Real.pi by ring, polar_sub_two_pi', ← cen6]; simp [refPermC]
  · rw [cen3, turn_polar_neg']; change polar m (0 - 2*Real.pi/3) = center m (refPermC 3)
    rw [show 0 - 2*Real.pi/3 = 4*Real.pi/3 - 2*Real.pi by ring, polar_sub_two_pi', ← cen5]; simp [refPermC]
  · rw [cen4, turn_polar_neg']; change polar (-depth m) (0 - Real.pi) = center m (refPermC 4)
    rw [show 0 - Real.pi = Real.pi - 2*Real.pi by ring, polar_sub_two_pi', ← cen4]; simp [refPermC]
  · rw [cen5, turn_polar_neg']; change polar m (0 - 4*Real.pi/3) = center m (refPermC 5)
    rw [show 0 - 4*Real.pi/3 = 2*Real.pi/3 - 2*Real.pi by ring, polar_sub_two_pi', ← cen3]; simp [refPermC]
  · rw [cen6, turn_polar_neg']; change polar (-depth m) (0 - 5*Real.pi/3) = center m (refPermC 6)
    rw [show 0 - 5*Real.pi/3 = Real.pi/3 - 2*Real.pi by ring, polar_sub_two_pi', ← cen2]; simp [refPermC]

private lemma inner_xyz_c (x y z u v w : ℝ) :
    ⟪xyz x y z, xyz u v w⟫ = x * u + y * v + z * w := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  change u * x + v * y + w * z = _
  ring

private noncomputable def turnLM (a s : ℝ) : E →ₗ[ℝ] E where
  toFun := turn a s 1
  map_add' p q := by
    ext k; fin_cases k <;> simp [turn, xyz] <;> ring
  map_smul' r p := by
    ext k; fin_cases k <;> simp [turn, xyz] <;> ring

private lemma turn_norm (a s : ℝ) (hs : Sign s) (p : E) : ‖turn a s 1 p‖ = ‖p‖ := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsq : ‖turn a s 1 p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have hp : p = xyz (p 0) (p 1) (p 2) := by ext k; fin_cases k <;> rfl
    conv_rhs => rw [hp]
    dsimp [turn]
    rw [inner_xyz_c, inner_xyz_c]
    have hcs := Real.cos_sq_add_sin_sq a
    calc
      (Real.cos a * p 0 - Real.sin a * (s * p 1)) * (Real.cos a * p 0 - Real.sin a * (s * p 1)) +
          (Real.sin a * p 0 + Real.cos a * (s * p 1)) * (Real.sin a * p 0 + Real.cos a * (s * p 1)) +
          1 * p 2 * (1 * p 2) =
          (Real.cos a ^ 2 + Real.sin a ^ 2) * p 0 ^ 2 +
            (Real.cos a ^ 2 + Real.sin a ^ 2) * (s ^ 2 * p 1 ^ 2) + p 2 ^ 2 := by ring
      _ = p 0 * p 0 + p 1 * p 1 + p 2 * p 2 := by rw [hcs, hs2]; ring
  nlinarith [norm_nonneg (turn a s 1 p), norm_nonneg p]

private noncomputable def turnO (a s : ℝ) (hs : Sign s) : O :=
  (LinearIsometry.mk (turnLM a s) (turn_norm a s hs)).toLinearIsometryEquiv rfl

private def c3vPermC (j : Fin 3) (pos : Bool) : Fin 7 → Fin 7 :=
  let r := match j with
    | 0 => id
    | 1 => rotPermC
    | 2 => rotPermC ∘ rotPermC
  if pos then r else r ∘ refPermC

private lemma turn_C3v_posC (m : ℝ) (j : Fin 3) (i : Fin 7) :
    turn ((j.val : ℝ) * (2 * Real.pi / 3)) 1 1 (center m i) =
      center m (c3vPermC j true i) := by
  rcases fin3_cases' j with rfl | rfl | rfl
  · simp [c3vPermC, turn_zero_pos']
  · rw [show ((1 : Fin 3).val : ℝ) * (2 * Real.pi / 3) = 2 * Real.pi / 3 by norm_num]
    rw [rot_center]
    rfl
  · rw [show ((2 : Fin 3).val : ℝ) * (2 * Real.pi / 3) = 2 * Real.pi / 3 + 2 * Real.pi / 3 by norm_num; ring]
    rw [turn_add_pos', rot_center, rot_center]
    rfl

private lemma turn_C3v_negC (m : ℝ) (j : Fin 3) (i : Fin 7) :
    turn ((j.val : ℝ) * (2 * Real.pi / 3)) (-1) 1 (center m i) =
      center m (c3vPermC j false i) := by
  rw [turn_neg_comp', ref_center]
  rcases fin3_cases' j with rfl | rfl | rfl
  · simp [c3vPermC, turn_zero_pos']
  · rw [show ((1 : Fin 3).val : ℝ) * (2 * Real.pi / 3) = 2 * Real.pi / 3 by norm_num]
    rw [rot_center]
    rfl
  · rw [show ((2 : Fin 3).val : ℝ) * (2 * Real.pi / 3) = 2 * Real.pi / 3 + 2 * Real.pi / 3 by norm_num; ring]
    rw [turn_add_pos', rot_center, rot_center]
    rfl

private lemma center_preserves_C3v {m : ℝ} (j : Fin 3) (s : ℝ) (hs : Sign s) :
    Preserves (center m) (turn ((j.val : ℝ) * (2 * Real.pi / 3)) s 1) := by
  let U := turnO ((j.val : ℝ) * (2 * Real.pi / 3)) s hs
  have hU : (U : E → E) = turn ((j.val : ℝ) * (2 * Real.pi / 3)) s 1 := rfl
  rw [← hU]
  have hsub : (U : E → E) '' Set.range (center m) ⊆ Set.range (center m) := by
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [hU]
    rcases hs with rfl | rfl
    · rw [turn_C3v_posC]; exact ⟨_, rfl⟩
    · rw [turn_C3v_negC]; exact ⟨_, rfl⟩
  have hfin : (Set.range (center m)).Finite := Set.finite_range _
  have hge : (Set.range (center m)).ncard ≤
      ((U : E → E) '' Set.range (center m)).ncard := by
    rw [Set.ncard_image_of_injective _ U.injective]
  exact Set.eq_of_subset_of_ncard_le hsub hge hfin

lemma center_config {m : ℝ} (hm : codeM ≤ m) (hm' : m < 1/4) :
    Configuration (center m) := by
  have hm0 : 0 < m := codeM_pos.trans_le hm
  have hunit := center_units hm0 hm'
  have hcap := center_cap hm hm'
  refine ⟨?_, hunit⟩
  intro i j hij
  by_contra hne
  have hle : ⟪center m i, center m j⟫ ≤ m := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact hcap i j h
    · rw [real_inner_comm]; exact hcap j i h
  rw [hij, real_inner_self_eq_norm_sq, hunit j, one_pow] at hle
  linarith [codeM_pos, codeM_quarter, hm']

private lemma center_sum_z_neg {m : ℝ} (hm0 : 0 < m) (hm22 : m < 11 / 50) :
    1 + 3 * m - 3 * depth m < 0 := by
  rw [depth_formula]
  have hden : 0 < 1 + 3 * m ^ 2 := by positivity
  have hm2 : m ^ 2 < (11 / 50 : ℝ) ^ 2 := by
    nlinarith [hm0, hm22]
  have hm3 : m ^ 3 < (11 / 50 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hm22 hm0.le (by norm_num : (3 : ℕ) ≠ 0)
  have hnum : 9 * m ^ 3 + 18 * m ^ 2 + 3 * m - 2 < 0 := by
    norm_num at hm2 hm3 ⊢
    linarith
  have heq : 1 + 3 * m - 3 * ((1 - 5 * m ^ 2) / (1 + 3 * m ^ 2)) =
      (9 * m ^ 3 + 18 * m ^ 2 + 3 * m - 2) / (1 + 3 * m ^ 2) := by
    field_simp [hden.ne']
    ring
  rw [heq]
  exact div_neg_of_neg_of_pos hnum hden

private lemma exists_perm_of_preserves {n : ℕ} {X : Points n} (hX : Configuration X)
    {U : E → E} (hU : Function.Injective U) (hpres : Preserves X U) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, U (X i) = X (σ i) := by
  have hmem : ∀ i, U (X i) ∈ Set.range X := by
    intro i
    rw [← hpres]
    exact ⟨X i, ⟨i, rfl⟩, rfl⟩
  let σ : Fin n → Fin n := fun i => Classical.choose (hmem i)
  have hσ : ∀ i, U (X i) = X (σ i) := fun i => (Classical.choose_spec (hmem i)).symm
  have hinj : Function.Injective σ := by
    intro i j hij
    apply hX.1
    apply hU
    rw [hσ i, hσ j, hij]
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj), hσ⟩

private lemma center_z_at (m : ℝ) :
    (center m 0) 2 = 1 ∧ (center m 1) 2 = m ∧ (center m 2) 2 = -depth m ∧
    (center m 3) 2 = m ∧ (center m 4) 2 = -depth m ∧
    (center m 5) 2 = m ∧ (center m 6) 2 = -depth m := by
  simp [cen0, cen1, cen2, cen3, cen4, cen5, cen6, polar, xyz]

private lemma center_z_class {m : ℝ} (hm0 : 0 < m) (hm' : m < 1/4) {i : Fin 7}
    (h : (center m i) 2 = 1 ∨ (center m i) 2 = m ∨ (center m i) 2 = -depth m) :
    True := trivial

private lemma center_z_one {m : ℝ} (hm0 : 0 < m) (hm' : m < 1/4) {i : Fin 7}
    (h : (center m i) 2 = 1) : i = 0 := by
  have hd := depth_pos hm0 hm'
  rcases fin7_cases' i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [center_z_at, hm0.ne', hm'] at h ⊢
  · exact absurd h (by linarith)
  · exact absurd h (by linarith)
  · exact absurd h (by linarith)
  · exact absurd h (by linarith)
  · exact absurd h (by linarith)
  · exact absurd h (by linarith)

private lemma center_z_mem {m : ℝ} (hm0 : 0 < m) (hm' : m < 1/4) {i : Fin 7}
    (h : (center m i) 2 = m) : i = 1 ∨ i = 3 ∨ i = 5 := by
  have hd := depth_pos hm0 hm'
  rcases fin7_cases' i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [center_z_at] at h ⊢
  all_goals try (exfalso; linarith)
  all_goals simp

private lemma center_z_low {m : ℝ} (hm0 : 0 < m) (hm' : m < 1/4) {i : Fin 7}
    (h : (center m i) 2 = -depth m) : i = 2 ∨ i = 4 ∨ i = 6 := by
  have hd := depth_pos hm0 hm'
  rcases fin7_cases' i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [center_z_at] at h ⊢
  all_goals try (exfalso; linarith)
  all_goals simp

private lemma unit_perp_xy {c s x y : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hperp : x * c + y * s = 0) (hnorm : x ^ 2 + y ^ 2 = 1) :
    (x = s ∧ y = -c) ∨ (x = -s ∧ y = c) := by
  let r := x * s - y * c
  have hr2 : r ^ 2 = 1 := by
    dsimp [r]
    nlinarith [hcs, hperp, hnorm]
  have hr : r = 1 ∨ r = -1 := sq_eq_one_iff.mp hr2
  have hcalc1 : c * (x * c + y * s) + s * (x * s - y * c) = x := by
    calc c * (x * c + y * s) + s * (x * s - y * c)
        = x * (c ^ 2 + s ^ 2) := by ring
      _ = x := by rw [hcs]; ring
  have hcalc2 : s * (x * c + y * s) - c * (x * s - y * c) = y := by
    calc s * (x * c + y * s) - c * (x * s - y * c)
        = y * (s ^ 2 + c ^ 2) := by ring
      _ = y := by rw [show s ^ 2 + c ^ 2 = 1 by linarith]; ring
  rcases hr with hr | hr
  · left
    have hr' : x * s - y * c = 1 := by simpa [r] using hr
    rw [hperp, hr'] at hcalc1 hcalc2
    exact ⟨by linarith, by linarith⟩
  · right
    have hr' : x * s - y * c = -1 := by simpa [r] using hr
    rw [hperp, hr'] at hcalc1 hcalc2
    exact ⟨by linarith, by linarith⟩

private lemma eq_turn_of_basis (U : O) {θ σ : ℝ}
    (h1 : U (xyz 1 0 0) = xyz (Real.cos θ) (Real.sin θ) 0)
    (h2 : U (xyz 0 1 0) = xyz (-(σ * Real.sin θ)) (σ * Real.cos θ) 0)
    (h3 : U (xyz 0 0 1) = xyz 0 0 1) :
    (U : E → E) = turn θ σ 1 := by
  funext p
  have hp : p = p 0 • xyz 1 0 0 + p 1 • xyz 0 1 0 + p 2 • xyz 0 0 1 := by
    ext k; fin_cases k <;> simp [xyz]
  conv_lhs => rw [hp]
  simp only [map_add, map_smul, h1, h2, h3]
  ext k; fin_cases k <;> simp [turn, xyz] <;> ring

private lemma solve_dir {r m : ℝ} (hr : r ≠ 0) {θ : ℝ} {u : E}
    (h : r • u + m • xyz 0 0 1 =
      r • xyz (Real.cos θ) (Real.sin θ) 0 + m • xyz 0 0 1) :
    u = xyz (Real.cos θ) (Real.sin θ) 0 := by
  have h' : r • u = r • xyz (Real.cos θ) (Real.sin θ) 0 := add_right_cancel h
  ext k
  have hk := congrArg (fun p : E => p k) h'
  simp only [Pi.smul_apply, smul_eq_mul] at hk
  exact mul_left_cancel₀ hr hk

private lemma center1_decomp (m : ℝ) :
    center m 1 = Real.sqrt (1 - m ^ 2) • xyz 1 0 0 + m • xyz 0 0 1 := by
  rw [cen1]
  ext k; fin_cases k <;> simp [polar, xyz]

private lemma center3_decomp (m : ℝ) :
    center m 3 = Real.sqrt (1 - m ^ 2) •
        xyz (Real.cos (2 * Real.pi / 3)) (Real.sin (2 * Real.pi / 3)) 0 + m • xyz 0 0 1 := by
  rw [cen3]
  ext k; fin_cases k <;> simp [polar, xyz]

private lemma center5_decomp (m : ℝ) :
    center m 5 = Real.sqrt (1 - m ^ 2) •
        xyz (Real.cos (4 * Real.pi / 3)) (Real.sin (4 * Real.pi / 3)) 0 + m • xyz 0 0 1 := by
  rw [cen5]
  ext k; fin_cases k <;> simp [polar, xyz]

private lemma fullGroup_center_subset {m : ℝ} (hm : codeM ≤ m) (hm22 : m < 11 / 50) :
    FullGroup (center m) ⊆ C3v := by
  have hm0 : 0 < m := codeM_pos.trans_le hm
  have hm' : m < 1 / 4 := by linarith
  intro g hg
  obtain ⟨⟨U, hU⟩, hpres⟩ := hg
  have hpresU : Preserves (center m) (U : E → E) := by rw [hU]; exact hpres
  have hconf := center_config hm hm'
  obtain ⟨perm, hperm⟩ := exists_perm_of_preserves hconf U.injective hpresU
  have hsumU : U (∑ i : Fin 7, center m i) = ∑ i : Fin 7, center m i := by
    rw [map_sum]
    calc (∑ i : Fin 7, U (center m i)) = ∑ i : Fin 7, center m (perm i) := by
          exact Finset.sum_congr rfl fun i _ => hperm i
      _ = ∑ i : Fin 7, center m i := Equiv.sum_comp perm (center m)
  let c := 1 + 3 * m - 3 * depth m
  have hcneg : c < 0 := center_sum_z_neg hm0 hm22
  have hcne : c ≠ 0 := hcneg.ne
  have hUe3 : U (xyz 0 0 1) = xyz 0 0 1 := by
    rw [center_sum] at hsumU
    have hlin : U (xyz 0 0 c) = c • U (xyz 0 0 1) := by
      rw [show xyz 0 0 c = c • xyz 0 0 1 by ext k; fin_cases k <;> simp [xyz]]
      exact map_smul U c _
    have hlin2 : xyz 0 0 c = c • xyz 0 0 1 := by
      ext k; fin_cases k <;> simp [xyz]
    rw [hlin, hlin2] at hsumU
    ext k
    have hk := congrArg (fun p : E => p k) hsumU
    simp only [Pi.smul_apply, smul_eq_mul] at hk
    exact mul_left_cancel₀ hcne hk
  have hz (p : E) : (U p) 2 = p 2 := by
    have hi := U.inner_map_map p (xyz 0 0 1)
    rw [hUe3] at hi
    have hp : p = xyz (p 0) (p 1) (p 2) := by ext k; fin_cases k <;> rfl
    have hpU : U p = xyz ((U p) 0) ((U p) 1) ((U p) 2) := by ext k; fin_cases k <;> rfl
    calc (U p) 2 = ⟪U p, xyz 0 0 1⟫ := by rw [hpU, inner_xyz_c]; simp [xyz]
      _ = ⟪p, xyz 0 0 1⟫ := hi
      _ = p 2 := by rw [hp, inner_xyz_c]; simp [xyz]
  have hrpos : 0 < Real.sqrt (1 - m ^ 2) := by
    apply Real.sqrt_pos.mpr
    nlinarith [hm0, hm', sq_nonneg m]
  have hrne : Real.sqrt (1 - m ^ 2) ≠ 0 := hrpos.ne'
  have hU1mem : U (center m 1) ∈ Set.range (center m) := by
    rw [← hpresU]; exact ⟨center m 1, ⟨1, rfl⟩, rfl⟩
  obtain ⟨i1, hi1⟩ := hU1mem
  have hi1' : U (center m 1) = center m i1 := hi1.symm
  have hi1z : (center m i1) 2 = m := by
    rw [← hi1', hz, cen1]; simp [polar, xyz]
  have hi1c := center_z_mem hm0 hm' hi1z
  have hdir_and_angle :
      ∃ θ : ℝ, (θ = 0 ∨ θ = 2 * Real.pi / 3 ∨ θ = 4 * Real.pi / 3) ∧
        U (xyz 1 0 0) = xyz (Real.cos θ) (Real.sin θ) 0 := by
    rcases hi1c with rfl | rfl | rfl
    · refine ⟨0, Or.inl rfl, ?_⟩
      have hlin : Real.sqrt (1 - m ^ 2) • U (xyz 1 0 0) + m • xyz 0 0 1 =
          U (center m 1) := by
        rw [center1_decomp]
        simp [map_add, map_smul, hUe3]
      rw [hi1', center1_decomp] at hlin
      have hlin0 : Real.sqrt (1 - m ^ 2) • U (xyz 1 0 0) + m • xyz 0 0 1 =
          Real.sqrt (1 - m ^ 2) • xyz (Real.cos 0) (Real.sin 0) 0 + m • xyz 0 0 1 := by
        rw [Real.cos_zero, Real.sin_zero]; exact hlin
      exact solve_dir hrne (θ := 0) hlin0
    · refine ⟨2 * Real.pi / 3, Or.inr (Or.inl rfl), ?_⟩
      have hlin : Real.sqrt (1 - m ^ 2) • U (xyz 1 0 0) + m • xyz 0 0 1 =
          U (center m 1) := by
        rw [center1_decomp]
        simp [map_add, map_smul, hUe3]
      rw [hi1', center3_decomp] at hlin
      exact solve_dir hrne (θ := 2 * Real.pi / 3) hlin
    · refine ⟨4 * Real.pi / 3, Or.inr (Or.inr rfl), ?_⟩
      have hlin : Real.sqrt (1 - m ^ 2) • U (xyz 1 0 0) + m • xyz 0 0 1 =
          U (center m 1) := by
        rw [center1_decomp]
        simp [map_add, map_smul, hUe3]
      rw [hi1', center5_decomp] at hlin
      exact solve_dir hrne (θ := 4 * Real.pi / 3) hlin
  obtain ⟨θ, hθmem, hUe1⟩ := hdir_and_angle
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hcoord2 : U (xyz 0 1 0) =
      xyz ((U (xyz 0 1 0)) 0) ((U (xyz 0 1 0)) 1) ((U (xyz 0 1 0)) 2) := by
    ext k; fin_cases k <;> rfl
  have hUe2z : (U (xyz 0 1 0)) 2 = 0 := by
    rw [hz]; simp [xyz]
  have hUe2norm : (U (xyz 0 1 0)) 0 ^ 2 + (U (xyz 0 1 0)) 1 ^ 2 = 1 := by
    have hxyz : ‖xyz 0 1 0‖ = 1 := by
      have hsq : ‖xyz 0 1 0‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, inner_xyz_c]; norm_num [xyz]
      nlinarith [norm_nonneg (xyz 0 1 0)]
    have hn : ‖U (xyz 0 1 0)‖ = 1 := by
      rw [U.norm_map, hxyz]
    have hsq : ‖U (xyz 0 1 0)‖ ^ 2 = 1 := by rw [hn]; norm_num
    rw [← real_inner_self_eq_norm_sq, hcoord2, inner_xyz_c] at hsq
    rw [hUe2z] at hsq
    nlinarith [hsq]
  have hUe2perp : (U (xyz 0 1 0)) 0 * Real.cos θ + (U (xyz 0 1 0)) 1 * Real.sin θ = 0 := by
    have hi := U.inner_map_map (xyz 1 0 0) (xyz 0 1 0)
    rw [hUe1, hcoord2, inner_xyz_c, inner_xyz_c] at hi
    simp only [xyz] at hi ⊢
    ring_nf at hi ⊢
    linarith
  have hxy := unit_perp_xy hcs hUe2perp hUe2norm
  have hUturn : ∃ σ : ℝ, Sign σ ∧ (U : E → E) = turn θ σ 1 := by
    rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · refine ⟨-1, Or.inr rfl, ?_⟩
      apply eq_turn_of_basis U hUe1 ?_ hUe3
      rw [hcoord2]
      simp only [hx, hy, hUe2z]
      simp
    · refine ⟨1, Or.inl rfl, ?_⟩
      apply eq_turn_of_basis U hUe1 ?_ hUe3
      rw [hcoord2]
      simp only [hx, hy, hUe2z]
      simp
  obtain ⟨σ, hσsign, hUturnEq⟩ := hUturn
  rw [← hU]
  rcases hθmem with rfl | rfl | rfl
  · refine ⟨0, σ, hσsign, ?_⟩
    simpa using hUturnEq
  · refine ⟨1, σ, hσsign, ?_⟩
    rw [hUturnEq]
    simp
  · refine ⟨2, σ, hσsign, ?_⟩
    rw [hUturnEq]
    have hv : (((2 : Fin 3).val : ℝ) * (2 * Real.pi / 3)) = 4 * Real.pi / 3 := by norm_num; ring
    rw [hv]

lemma fullGroup_center {m : ℝ} (hm : codeM ≤ m) (hm22 : m < 11 / 50) :
    FullGroup (center m) = C3v := by
  ext g
  constructor
  · exact fun hg => fullGroup_center_subset hm hm22 hg
  · rintro ⟨j, s, hs, rfl⟩
    exact ⟨⟨turnO ((j.val : ℝ) * (2 * Real.pi / 3)) s hs, rfl⟩,
      center_preserves_C3v j s hs⟩

private lemma orbit_center_0 {m : ℝ} (hm : codeM ≤ m) (hm22 : m < 11 / 50) :
    orbit C3v (center m 0) = {center m 0} := by
  ext q
  constructor
  · rintro ⟨g, ⟨j, s, hs, rfl⟩, rfl⟩
    rw [cen0, turn_north']
    exact Set.mem_singleton _
  · rintro rfl
    exact ⟨turn ((0 : Fin 3).val * (2 * Real.pi / 3)) 1 1,
      ⟨0, 1, Or.inl rfl, rfl⟩, by simp [turn_zero_pos']⟩

private lemma orbit_center_1 {m : ℝ} (hm : codeM ≤ m) (hm22 : m < 11 / 50) :
    orbit C3v (center m 1) = ({center m 1, center m 3, center m 5} : Set E) := by
  ext q
  constructor
  · rintro ⟨g, ⟨j, s, hs, rfl⟩, rfl⟩
    rcases hs with rfl | rfl
    · rw [turn_C3v_posC]
      rcases fin3_cases' j with rfl | rfl | rfl <;>
        simp [c3vPermC, rotPermC, refPermC]
    · rw [turn_C3v_negC]
      rcases fin3_cases' j with rfl | rfl | rfl <;>
        simp [c3vPermC, rotPermC, refPermC]
  · rintro (rfl | rfl | rfl)
    · exact ⟨turn ((0 : Fin 3).val * (2 * Real.pi / 3)) 1 1, ⟨0, 1, Or.inl rfl, rfl⟩,
        by rw [turn_C3v_posC]; simp [c3vPermC]⟩
    · exact ⟨turn ((1 : Fin 3).val * (2 * Real.pi / 3)) 1 1, ⟨1, 1, Or.inl rfl, rfl⟩,
        by rw [turn_C3v_posC]; simp [c3vPermC, rotPermC]⟩
    · exact ⟨turn ((2 : Fin 3).val * (2 * Real.pi / 3)) 1 1, ⟨2, 1, Or.inl rfl, rfl⟩,
        by rw [turn_C3v_posC]; simp [c3vPermC, rotPermC]⟩

private lemma orbit_center_2 {m : ℝ} (hm : codeM ≤ m) (hm22 : m < 11 / 50) :
    orbit C3v (center m 2) = ({center m 2, center m 4, center m 6} : Set E) := by
  ext q
  constructor
  · rintro ⟨g, ⟨j, s, hs, rfl⟩, rfl⟩
    rcases hs with rfl | rfl
    · rw [turn_C3v_posC]
      rcases fin3_cases' j with rfl | rfl | rfl <;>
        simp [c3vPermC, rotPermC, refPermC]
    · rw [turn_C3v_negC]
      rcases fin3_cases' j with rfl | rfl | rfl <;>
        simp [c3vPermC, rotPermC, refPermC]
  · rintro (rfl | rfl | rfl)
    · exact ⟨turn ((0 : Fin 3).val * (2 * Real.pi / 3)) 1 1, ⟨0, 1, Or.inl rfl, rfl⟩,
        by rw [turn_C3v_posC]; simp [c3vPermC]⟩
    · exact ⟨turn ((1 : Fin 3).val * (2 * Real.pi / 3)) 1 1, ⟨1, 1, Or.inl rfl, rfl⟩,
        by rw [turn_C3v_posC]; simp [c3vPermC, rotPermC]⟩
    · exact ⟨turn ((2 : Fin 3).val * (2 * Real.pi / 3)) 1 1, ⟨2, 1, Or.inl rfl, rfl⟩,
        by rw [turn_C3v_posC]; simp [c3vPermC, rotPermC]⟩

theorem center_hasType {m : ℝ} (hm : codeM ≤ m) (hm22 : m < 11 / 50) :
    HasType (center m) C3v [1, 3, 3] := by
  have hconf := center_config hm (by linarith : m < 1 / 4)
  constructor
  · exact ⟨LinearIsometryEquiv.refl ℝ E, by simpa using fullGroup_center hm hm22⟩
  · rw [fullGroup_center hm hm22]
    let p : Fin 3 → E := ![center m 0, center m 1, center m 2]
    refine ⟨p, ?_, ?_⟩
    · intro i
      rcases fin3_cases' i with rfl | rfl | rfl
      · refine ⟨⟨0, rfl⟩, ?_⟩
        dsimp [p]
        rw [orbit_center_0 hm hm22, Set.ncard_singleton]
      · refine ⟨⟨1, rfl⟩, ?_⟩
        dsimp [p]
        rw [orbit_center_1 hm hm22]
        have hset : ({center m 1, center m 3, center m 5} : Set E) =
            ↑(({1, 3, 5} : Finset (Fin 7)).image (center m)) := by
          ext x; simp
        rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hconf.1]
        exact (by decide : ({1, 3, 5} : Finset (Fin 7)).card = ([1, 3, 3] : List ℕ).get 1)
      · refine ⟨⟨2, rfl⟩, ?_⟩
        dsimp [p]
        rw [orbit_center_2 hm hm22]
        have hset : ({center m 2, center m 4, center m 6} : Set E) =
            ↑(({2, 4, 6} : Finset (Fin 7)).image (center m)) := by
          ext x; simp
        rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hconf.1]
        exact (by decide : ({2, 4, 6} : Finset (Fin 7)).card = ([1, 3, 3] : List ℕ).get 2)
    · rintro x ⟨k, rfl⟩
      have horb_mem (k : Fin 7) (i : Fin 3) : center m k ∈ orbit C3v (p i) ↔
          (i = 0 ∧ k = 0) ∨ (i = 1 ∧ (k = 1 ∨ k = 3 ∨ k = 5)) ∨
          (i = 2 ∧ (k = 2 ∨ k = 4 ∨ k = 6)) := by
        rcases fin3_cases' i with rfl | rfl | rfl
        · dsimp [p]
          rw [orbit_center_0 hm hm22, Set.mem_singleton_iff]
          constructor
          · intro hk; exact Or.inl ⟨rfl, hconf.1 hk⟩
          · rintro (⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩)
            · rfl
            · exact absurd h (by decide)
            · exact absurd h (by decide)
        · dsimp [p]
          rw [orbit_center_1 hm hm22]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro (h | h | h)
            · exact Or.inr (Or.inl ⟨trivial, Or.inl (hconf.1 h)⟩)
            · exact Or.inr (Or.inl ⟨trivial, Or.inr (Or.inl (hconf.1 h))⟩)
            · exact Or.inr (Or.inl ⟨trivial, Or.inr (Or.inr (hconf.1 h))⟩)
          · rintro (⟨h, _⟩ | ⟨_, h | h | h⟩ | ⟨h, _⟩)
            · exact absurd h (by decide)
            · rw [h]; exact Or.inl rfl
            · rw [h]; exact Or.inr (Or.inl rfl)
            · rw [h]; exact Or.inr (Or.inr rfl)
            · exact absurd h (by decide)
        · dsimp [p]
          rw [orbit_center_2 hm hm22]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro (h | h | h)
            · exact Or.inr (Or.inr ⟨trivial, Or.inl (hconf.1 h)⟩)
            · exact Or.inr (Or.inr ⟨trivial, Or.inr (Or.inl (hconf.1 h))⟩)
            · exact Or.inr (Or.inr ⟨trivial, Or.inr (Or.inr (hconf.1 h))⟩)
          · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h | h | h⟩)
            · exact absurd h (by decide)
            · exact absurd h (by decide)
            · rw [h]; exact Or.inl rfl
            · rw [h]; exact Or.inr (Or.inl rfl)
            · rw [h]; exact Or.inr (Or.inr rfl)
      have huniq (k : Fin 7) (i₀ : Fin 3) (h₀ : center m k ∈ orbit C3v (p i₀))
          (hdec : ∀ j : Fin 3, ((j = 0 ∧ k = 0) ∨ (j = 1 ∧ (k = 1 ∨ k = 3 ∨ k = 5)) ∨
            (j = 2 ∧ (k = 2 ∨ k = 4 ∨ k = 6))) → j = i₀) :
          ∃! i : Fin 3, center m k ∈ orbit C3v (p i) :=
        ⟨i₀, h₀, fun j hj => hdec j ((horb_mem k j).mp hj)⟩
      rcases fin7_cases' k with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact huniq 0 0 ((horb_mem 0 0).mpr (by decide)) (by decide)
      · exact huniq 1 1 ((horb_mem 1 1).mpr (by decide)) (by decide)
      · exact huniq 2 2 ((horb_mem 2 2).mpr (by decide)) (by decide)
      · exact huniq 3 1 ((horb_mem 3 1).mpr (by decide)) (by decide)
      · exact huniq 4 2 ((horb_mem 4 2).mpr (by decide)) (by decide)
      · exact huniq 5 1 ((horb_mem 5 1).mpr (by decide)) (by decide)
      · exact huniq 6 2 ((horb_mem 6 2).mpr (by decide)) (by decide)

end M528Work
end Sphere.Proofs
