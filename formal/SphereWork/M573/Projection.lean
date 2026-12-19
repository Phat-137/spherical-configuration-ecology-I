import SphereWork.M573.Basic

/-! Orthogonality, variances, and normalized frame entries. -/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter
namespace Sphere.Work.M573
open Sphere.Tasks

def F (X : V) (a b : A) := (∑ i, X i a * X i b) / 8
def f (X : V) (a : A) := F X a a - 1/3
def lenSq (X : V) (b : B) := ∑ a, (M X b a)^2

lemma W_coord (X : V) (i : Fin 8) (a : A) : |W X i a| ≤ ‖W X‖ := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ _).trans (norm_le_pi_norm _ _)

lemma W_sum (X : V) (b : B) (a : A) :
    ∑ j, cubeSigns (idx b j) a * W X (idx b j) a = 0 := by
  have h := M_W X b a
  unfold M at h
  linarith

lemma PW_sum (X : V) (b : B) (a : A) :
    ∑ j, P X (idx b j) a * W X (idx b j) a = 0 := by
  simp_rw [P_idx, mul_right_comm _ (M X b a)]
  rw [← Finset.sum_mul, W_sum, zero_mul]

lemma P_norm_sq (X : V) (i : Fin 8) : ‖P X i‖^2 = lenSq X (block i) := by
  rw [norm_coords]
  unfold lenSq
  simp only [P_apply, mul_pow]
  simp only [sq, sign_sq, one_mul]

lemma PW_inner_sum (X : V) (b : B) :
    ∑ j, ⟪P X (idx b j), W X (idx b j)⟫ = 0 := by
  simp_rw [inner_coords]
  rw [Finset.sum_comm]
  simp [PW_sum]

lemma variance {X : V} (hX : UnitPoints X) (b : B) :
    1 - lenSq X b = (∑ j, ‖W X (idx b j)‖^2) / 4 := by
  have he (j : J) : (1:ℝ) = ‖W X (idx b j)‖^2 +
      2 * ⟪P X (idx b j), W X (idx b j)⟫ + lenSq X b := by
    have h := norm_add_sq_real (W X (idx b j)) (P X (idx b j))
    rw [W_add_P, hX, one_pow, P_norm_sq, block_idx, real_inner_comm] at h
    linarith
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => he j)
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, PW_inner_sum] at h
  linarith

lemma lenSq_bounds {X : V} (hX : UnitPoints X) (b : B) :
    0 ≤ 1 - lenSq X b ∧ 1 - lenSq X b ≤ ‖W X‖^2 := by
  rw [variance hX]
  constructor
  · positivity
  have h (j : J) : ‖W X (idx b j)‖ ^ 2 ≤ ‖W X‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ _) _
  have he := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  simp at he
  linarith

lemma m_sum (X : V) : ∑ a, m X a = (lenSq X 0 + lenSq X 1) / 2 := by
  unfold lenSq
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  rw [M_zero, M_one]
  unfold m
  ring

lemma u_sum (X : V) : ∑ a, u X a = (lenSq X 0 - lenSq X 1) / 4 := by
  unfold lenSq
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  rw [M_zero, M_one]
  unfold u
  ring

lemma u_sum_bound {X : V} (hX : UnitPoints X) :
    |∑ a, u X a| ≤ ‖W X‖^2 := by
  rw [u_sum, abs_le]
  obtain ⟨h0,h0'⟩ := lenSq_bounds hX 0
  obtain ⟨h1,h1'⟩ := lenSq_bounds hX 1
  constructor <;> linarith

lemma P_frame (X : V) (a b : A) : F (P X) a b = if a = b then m X a else 0 := by
  have he (k : B) :
      (∑ j, P X (idx k j) a * P X (idx k j) b) =
        (if a = b then 4 else 0) * (M X k a * M X k b) := by
    rw [← sign_pair, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [P_idx, P_idx]
    ring
  unfold F
  rw [sum_split]
  simp only [he, Fin.sum_univ_two]
  by_cases hab : a = b
  · subst b
    simp only [ite_true, M_zero, M_one, m]
    ring
  simp [hab]

lemma F_trace {X : V} (hX : UnitPoints X) : (∑ a, f X a) = 0 := by
  have he (i : Fin 8) : (∑ a, X i a * X i a) = 1 := by
    rw [← inner_coords, real_inner_self_eq_norm_sq, hX, one_pow]
  unfold f F
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_comm]
  simp [he]

lemma F_split (X : V) (a : A) : F X a a = m X a + F (W X) a a := by
  have he (i : Fin 8) :
      X i a * X i a = P X i a * P X i a + W X i a * W X i a + 2 * (P X i a * W X i a) := by
    simp only [W, Pi.sub_apply, PiLp.sub_apply]
    ring
  have hcross : (∑ i, P X i a * W X i a) = 0 := by
    rw [sum_split]
    simp [PW_sum]
  have hP : F (P X) a a = m X a := by simp [P_frame]
  rw [← hP]
  unfold F
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcross]
  ring

lemma f_bounds (X : V) (a : A) :
    0 ≤ f X a + 1/3 - m X a ∧ f X a + 1/3 - m X a ≤ ‖W X‖^2 := by
  unfold f
  rw [F_split, sub_add_cancel, add_sub_cancel_left]
  unfold F
  constructor
  · simp_rw [← sq]
    positivity
  have he (i : Fin 8) : W X i a * W X i a ≤ ‖W X‖^2 := by
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (W_coord X i a) _
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)
  simp at h
  linarith

end Sphere.Work.M573
