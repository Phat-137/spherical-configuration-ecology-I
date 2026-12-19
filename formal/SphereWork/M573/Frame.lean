import SphereWork.M573.Projection

/-!
The strict moment gap below the two-square reference controls both the
off-diagonal frame and the splitting of the two complementary diagonals.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter
namespace Sphere.Work.M573
open Sphere.Tasks

def off (X : V) := ∑ a, ∑ b, if a = b then 0 else (F X a b)^2
def cheap (X : V) (ε : ℝ) := (∑ a, (f X a)^2) + off X < 3/2 * ε^2

lemma off_nonneg (X : V) : 0 ≤ off X := by
  unfold off
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> positivity

lemma off_entry (X : V) {a b : A} (hab : a ≠ b) : (F X a b)^2 ≤ off X := by
  let G : A → A → ℝ := fun i j => if i = j then 0 else (F X i j)^2
  have hG (i j : A) : 0 ≤ G i j := by unfold G; split <;> positivity
  have h1 := Finset.single_le_sum (s := Finset.univ) (f := G a)
    (fun j _ => hG a j) (Finset.mem_univ b)
  have h2 := Finset.single_le_sum (s := Finset.univ) (f := fun i => ∑ j, G i j)
    (fun i _ => Finset.sum_nonneg (fun j _ => hG i j)) (Finset.mem_univ a)
  simpa [G, hab, off] using h1.trans h2

lemma frame_cost (X : V) :
    frameError X = 64 * ((∑ a, (f X a)^2) + off X) := by
  have he (a b : A) :
      ((∑ i, X i a * X i b) - (if a = b then (8:ℝ)/3 else 0))^2 =
        64 * ((if a = b then (f X a)^2 else 0) +
              (if a = b then 0 else (F X a b)^2)) := by
    by_cases hab : a = b
    · subst b; simp [f, F]; ring
    simp [hab, F]
    ring
  unfold frameError
  simp only [Nat.cast_ofNat, he, ← Finset.mul_sum, Finset.sum_add_distrib]
  simp [off]

lemma cheap_moment (h122 : M122) {X : V} {ε : ℝ} (hu : UnitPoints X)
    (h : moment X 2 < 20/3 + 48 * ε^2) : cheap X ε := by
  have he := (h122 8 X hu).2
  rw [frame_cost] at he
  norm_num at he
  unfold cheap
  linarith

lemma moment_lt {X : V} {ε : ℝ} (he : 0 < ε) (he' : ε < 1)
    (h : moment X 2 ≤ 20/3 + boundZ (1/3-ε) + 1*ε^3) :
    moment X 2 < 20/3 + 48 * ε^2 := by
  have hgap : 0 < ε^3*(143 - 108*ε) :=
    mul_pos (by positivity) (by linarith)
  unfold boundZ at h
  linarith

lemma cheap_diag {X : V} {ε : ℝ} (he : 0 < ε) (hx : cheap X ε) (a : A) :
    |f X a| ≤ 2*ε := by
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun b => (f X b)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  apply abs_le_of_sq_le_sq _ (by positivity)
  unfold cheap at hx
  linarith [off_nonneg X, sq_nonneg ε]

lemma cheap_split {X : V} {ε : ℝ} (he : 0 < ε)
    (hu : UnitPoints X) (hx : cheap X ε)
    {i j k : A} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    0 < ε + f X k ∧
    (f X i - f X j)^2 + 2*off X < 6*ε*(ε + f X k) := by
  have htr := F_trace hu
  rw [sum_axes _ hij hik hjk] at htr
  unfold cheap at hx
  rw [sum_axes _ hij hik hjk] at hx
  have heq : (f X i - f X j)^2 + 3*(f X k)^2 =
      2*((f X i)^2 + (f X j)^2 + (f X k)^2) := by
    linear_combination (f X k - f X i - f X j) * htr
  have hlt : (f X i - f X j)^2 + 2*off X < 6*ε*(ε + f X k) := by
    linarith only [hx, heq, sq_nonneg (ε + f X k)]
  refine ⟨?_, hlt⟩
  apply pos_of_mul_pos_right _ (by positivity : (0:ℝ) ≤ 6*ε)
  linarith [sq_nonneg (f X i - f X j), off_nonneg X]

end Sphere.Work.M573
