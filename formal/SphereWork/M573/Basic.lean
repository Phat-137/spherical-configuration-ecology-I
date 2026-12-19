import SphereTasks.Part1B
import SphereTasks.Part5
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
For the two scales, it is useful to postpone normalization.  The linear
signed average is an orthogonal projection. Its squared length defect is a
variance, so replacing it by the normalized projection costs only second order.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter
namespace Sphere.Work.M573
open Sphere.Tasks

abbrev V := Points 8
abbrev A := Fin 3
abbrev B := Fin 2
abbrev J := Fin 4

def z : ℝ := 1 / Real.sqrt 3

lemma z_pos : 0 < z := by unfold z; positivity

lemma z_sq : z ^ 2 = 1/3 := by
  unfold z
  rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num

lemma z_bounds : 1/2 < z ∧ z < 3/5 := by
  constructor <;> nlinarith [z_pos, z_sq]

def idx (b : B) (j : J) : Fin 8 := ⟨4*b.val+j.val, by omega⟩
def block (i : Fin 8) : B := if i.val < 4 then 0 else 1

@[simp] lemma block_idx (b : B) (j : J) : block (idx b j) = b := by
  fin_cases b <;> simp [block, idx]

lemma sum_split {G : Type*} [AddCommMonoid G] (f : Fin 8 → G) :
    ∑ i, f i = ∑ b, ∑ j, f (idx b j) := by
  simp [Fin.sum_univ_succ, idx, add_assoc]

lemma sum_axes {G : Type*} [AddCommMonoid G] (f : A → G) {i j k : A}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ a, f a = f i + f j + f k := by
  have h : (Finset.univ : Finset A) = {i,j,k} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [hij, hik, hjk, A]
  rw [h]
  simp [hij, hik, hjk, add_assoc]

lemma inner_coords (x y : E) : ⟪x,y⟫ = ∑ a, x a * y a := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

lemma norm_coords (x : E) : ‖x‖^2 = ∑ a, (x a)^2 := by
  rw [← real_inner_self_eq_norm_sq, inner_coords]
  simp only [sq]

lemma sign_sq (i : Fin 8) (a : A) : cubeSigns i a * cubeSigns i a = 1 := by
  fin_cases i <;> fin_cases a <;> norm_num [cubeSigns]

lemma sign_abs (i : Fin 8) (a : A) : |cubeSigns i a| = 1 := by
  fin_cases i <;> fin_cases a <;> norm_num [cubeSigns]

lemma sign_sum (b : B) (a : A) : (∑ j, cubeSigns (idx b j) a) = 0 := by
  fin_cases b <;> fin_cases a <;> norm_num [Fin.sum_univ_four, idx, cubeSigns]

lemma sign_pair (b : B) (a d : A) :
    (∑ j, cubeSigns (idx b j) a * cubeSigns (idx b j) d) = if a = d then 4 else 0 := by
  fin_cases b <;> fin_cases a <;> fin_cases d <;>
    norm_num [Fin.sum_univ_four, idx, cubeSigns]

lemma rep_apply (i : Fin 8) (a : A) : cubeRep i a = cubeSigns i a * z := by
  fin_cases a <;> simp [cubeRep, xyz, PiLp.smul_apply, z, mul_comm]

def M (X : V) (b : B) (a : A) := (∑ j, cubeSigns (idx b j) a * X (idx b j) a) / 4
def P (X : V) : V := fun i => WithLp.toLp 2 (fun a => cubeSigns i a * M X (block i) a)
def W (X : V) : V := X - P X
def c (X : V) (a : A) := (M X 0 a + M X 1 a) / 2
def d (X : V) (a : A) := (M X 0 a - M X 1 a) / 2
def D (X : V) := ∑ a, (d X a)^2
def m (X : V) (a : A) := (c X a)^2 + (d X a)^2
def u (X : V) (a : A) := c X a * d X a

lemma P_apply (X : V) (i : Fin 8) (a : A) :
    P X i a = cubeSigns i a * M X (block i) a := rfl

lemma P_idx (X : V) (b : B) (j : J) (a : A) :
    P X (idx b j) a = cubeSigns (idx b j) a * M X b a := by
  rw [P_apply, block_idx]

lemma M_cubeRep (b : B) (a : A) : M cubeRep b a = z := by
  simp [M, rep_apply, ← mul_assoc, sign_sq]

lemma P_cubeRep : P cubeRep = cubeRep := by
  ext i a
  rw [P_apply, M_cubeRep, rep_apply]

lemma M_P (X : V) (b : B) (a : A) : M (P X) b a = M X b a := by
  unfold M
  simp only [P_idx, ← mul_assoc, sign_sq, one_mul]
  simp
  unfold M
  ring

lemma M_W (X : V) (b : B) (a : A) : M (W X) b a = 0 := by
  have he : M (W X) b a = M X b a - M (P X) b a := by
    simp [M, W, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_div]
  rw [he, M_P, sub_self]

lemma W_add_P (X : V) (i : Fin 8) : W X i + P X i = X i := sub_add_cancel _ _

lemma M_zero (X : V) (a : A) : M X 0 a = c X a + d X a := by unfold c d; ring
lemma M_one (X : V) (a : A) : M X 1 a = c X a - d X a := by unfold c d; ring

lemma P_centered (X : V) : Centered (P X) := by
  unfold Centered
  rw [sum_split]
  ext a
  simp [P_idx, ← Finset.sum_mul, sign_sum]

lemma P_section (X : V) : cubeSection (P X) := by
  intro a b
  by_cases h : a = b
  · subst b; rfl
  rw [sum_split, sum_split (fun i => cubeSigns i b * P X i a)]
  simp [P_idx, ← mul_assoc, ← Finset.sum_mul, sign_pair, h, Ne.symm h]

lemma W_centered {X : V} (hX : Centered X) : Centered (W X) := by
  simpa [Centered, W, Finset.sum_sub_distrib, show ∑ i, X i = 0 from hX]
    using congrArg Neg.neg (show ∑ i, P X i = 0 from P_centered X)

lemma W_section {X : V} (hX : cubeSection X) : cubeSection (W X) := by
  intro a b
  simp only [W, Pi.sub_apply, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [hX a b, P_section X a b]

end Sphere.Work.M573
