import SphereWork.M573.Intermediate

/-! Return to the normalized projection in the task statement. -/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter
namespace Sphere.Work.M573
open Sphere.Tasks

lemma Small.mean_pos {X : V} (hs : Small X) (b : B) (a : A) : 2/5 ≤ M X b a := by
  have h := abs_le.mp (hs.diff a)
  rcases (by decide : ∀ t : B, t = 0 ∨ t = 1) b with rfl | rfl
  · rw [M_zero]
    linarith [hs.lo a]
  · rw [M_one]
    linarith [hs.lo a]

lemma mean_sq_le (X : V) (b : B) (a : A) : (M X b a)^2 ≤ lenSq X b :=
  Finset.single_le_sum (s := Finset.univ) (f := fun i => (M X b i)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ a)

lemma Small.len_pos {X : V} (hs : Small X) (b : B) : 0 < lenSq X b := by
  have h : 0 < M X b 0 := by linarith [hs.mean_pos b 0]
  exact lt_of_lt_of_le (sq_pos_of_pos h) (mean_sq_le X b 0)

lemma parity_den (X : V) (b : B) :
    (∑ a, (∑ j : J, cubeSigns (idx b j) a * ringShift X b j a)^2) = 16*lenSq X b := by
  unfold lenSq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  unfold M
  change (∑ j : J, cubeSigns (idx b j) a * X (idx b j) a)^2 = _
  ring

lemma parity_formula (X : V) (b : B) (a : A) :
    paritySq X b a = (M X b a)^2 / lenSq X b := by
  change (∑ j, cubeSigns (idx b j) a * ringShift X b j a)^2 /
    (∑ t, (∑ j, cubeSigns (idx b j) t * ringShift X b j t)^2) = _
  rw [parity_den]
  have he : (∑ j, cubeSigns (idx b j) a * ringShift X b j a)^2 = 16*(M X b a)^2 := by
    unfold M
    change (∑ j, cubeSigns (idx b j) a * X (idx b j) a)^2 = _
    ring
  rw [he, mul_div_mul_left _ _ (by norm_num : (16:ℝ) ≠ 0)]

lemma normalize_sq {X : V} (hs : Small X) (hu : UnitPoints X) (b : B) (a : A) :
    0 ≤ paritySq X b a ∧ |paritySq X b a - (M X b a)^2| ≤ ‖W X‖^2 := by
  have hp := hs.len_pos b
  have he : paritySq X b a * lenSq X b = (M X b a)^2 := by
    rw [parity_formula, div_mul_cancel₀ _ hp.ne']
  have h0 : 0 ≤ paritySq X b a := by rw [parity_formula]; positivity
  have h1 : paritySq X b a ≤ 1 := by
    rw [parity_formula, div_le_iff₀ hp, one_mul]
    exact mean_sq_le X b a
  obtain ⟨hl,hu'⟩ := lenSq_bounds hu b
  refine ⟨h0, ?_⟩
  rw [← he, ← mul_one_sub, abs_of_nonneg (mul_nonneg h0 hl)]
  exact (mul_le_of_le_one_left hl h1).trans hu'

private lemma sqrt_error {x y δ : ℝ} (hx : 0 ≤ x) (hy : 2/5 ≤ y)
    (h : |x - y^2| ≤ δ) : |Real.sqrt x - y| ≤ 3*δ := by
  have he : |Real.sqrt x - y| * (Real.sqrt x + y) = |x-y^2| := by
    have hn : 0 ≤ Real.sqrt x + y := by linarith [Real.sqrt_nonneg x]
    have ht : (Real.sqrt x - y)*(Real.sqrt x + y) = x - y^2 := by
      nlinarith [Real.sq_sqrt hx]
    rw [← abs_of_nonneg hn, ← abs_mul, ht]
  have hm := mul_le_mul_of_nonneg_left
    (show 2/5 ≤ Real.sqrt x + y by linarith [Real.sqrt_nonneg x])
    (abs_nonneg (Real.sqrt x - y))
  linarith [abs_nonneg (Real.sqrt x - y)]

lemma cubeA_bound {X : V} {r : ℝ} (hs : Small X) (hu : UnitPoints X)
    (hr : 0 < r) (hc : cheap X (r^2)) (hw : ‖W X‖ ≤ r) (a : A) :
    |cubeA X a| ≤ 8*r^2 := by
  have h0 := abs_le.mp (normalize_sq hs hu 0 a).2
  have h1 := abs_le.mp (normalize_sq hs hu 1 a).2
  have hm : (M X 0 a)^2 + (M X 1 a)^2 = 2 * m X a := by
    rw [M_zero, M_one]
    unfold m
    ring
  have hf := abs_le.mp (cheap_diag (sq_pos_of_pos hr) hc a)
  have hs' := pow_le_pow_left₀ (norm_nonneg _) hw 2
  obtain ⟨hl,hh⟩ := f_bounds X a
  rw [cubeA, abs_le]
  constructor <;> linarith

lemma cubeD_bound {X : V} {r : ℝ} (hs : Small X) (hu : UnitPoints X)
    (hr : 0 < r) (hr1 : r ≤ 1) (hd : ∀ a, |d X a| ≤ 18*r) (hw : ‖W X‖ ≤ r)
    (a : A) : |cubeD X a| ≤ 74*r := by
  have h0 := abs_le.mp (normalize_sq hs hu 0 a).2
  have h1 := abs_le.mp (normalize_sq hs hu 1 a).2
  have hm : (M X 0 a)^2 - (M X 1 a)^2 = 4 * u X a := by
    rw [M_zero, M_one]
    unfold u
    ring
  have hdu : |u X a| ≤ 18*r := by
    rw [u, abs_mul, abs_of_nonneg (show 0 ≤ c X a by linarith [hs.lo a])]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hs.hi a])).trans (hd a)
  have hs' : ‖W X‖^2 ≤ r := by nlinarith [norm_nonneg (W X)]
  rw [cubeD, abs_le]
  constructor <;> linarith [abs_le.mp hdu]

lemma projection_apply (X : V) (i : Fin 8) (a : A) :
    parityProjection X i a = cubeSigns i a * Real.sqrt (paritySq X (block i) a) := by
  fin_cases a <;> simp [parityProjection, xyz, block]

private lemma dist_coords {X Y : V} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i a, |X i a - Y i a| ≤ t) : dist X Y ≤ 2*t := by
  apply (dist_pi_le_iff (by positivity : (0:ℝ) ≤ 2*t)).mpr
  intro i
  rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_coords]
  have hc (a : A) : ((X i - Y i) a)^2 ≤ t^2 := by
    rw [PiLp.sub_apply, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i a) 2
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hc a)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hu
  linarith [sq_nonneg t]

lemma projection_cost {X : V} (hs : Small X) (hu : UnitPoints X) :
    dist X (parityProjection X) ≤ ‖W X‖ + 6*‖W X‖^2 := by
  have h : dist (parityProjection X) (P X) ≤ 2*(3*‖W X‖^2) := by
    apply dist_coords (by positivity)
    intro i a
    rw [projection_apply, P_apply, ← mul_sub, abs_mul, sign_abs, one_mul]
    obtain ⟨h0,h1⟩ := normalize_sq hs hu (block i) a
    exact sqrt_error h0 (hs.mean_pos _ _) h1
  calc
    _ ≤ dist X (P X) + dist (P X) (parityProjection X) := dist_triangle _ _ _
    _ ≤ _ := by
      rw [dist_comm (P X), dist_eq_norm X]
      change ‖W X‖ + _ ≤ _
      linarith

lemma projection_cube {X : V} {r : ℝ} (hs : Small X) (hu : UnitPoints X)
    (hr : 0 < r) (hr1 : r ≤ 1)
    (ha : ∀ a, |cubeA X a| ≤ 8*r^2) (hd : ∀ a, |cubeD X a| ≤ 74*r) :
    dist (parityProjection X) cubeRep ≤ 246*r := by
  have h (b : B) (a : A) : |paritySq X b a - z^2| ≤ 41*r := by
    have h1 := abs_le.mp (ha a)
    have h2 := abs_le.mp (hd a)
    unfold cubeA at h1
    unfold cubeD at h2
    have hr' : r^2 ≤ r := by nlinarith
    rw [z_sq, abs_le]
    rcases (by decide : ∀ t : B, t = 0 ∨ t = 1) b with rfl | rfl <;> constructor <;> linarith
  have he : 246*r = 2*(3*(41*r)) := by ring
  rw [he]
  apply dist_coords (by positivity)
  intro i a
  rw [projection_apply, rep_apply, ← mul_sub, abs_mul, sign_abs, one_mul]
  exact sqrt_error (normalize_sq hs hu _ _).1 (by linarith [z_bounds.1]) (h _ _)

end Sphere.Work.M573
