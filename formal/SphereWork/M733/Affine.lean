import SphereWork.M733.Cone

noncomputable section
namespace Sphere.M733Proof
open Sphere.M733.Batch

def plane (v : ℕ → ℤ) (i : ℕ) (x : ℕ → ℝ) : ℝ :=
  v i + x 1 * v (i+1) +
  x 2 * v (i+2) +
  x 3 * v (i+3) +
  x 4 * v (i+4) +
  x 5 * v (i+5) +
  x 6 * v (i+6) +
  x 7 * v (i+7)

lemma plane_min (v : ℕ → ℤ) (i : ℕ) {x : ℕ → ℝ}
    (hx : ∀ k, |x k| ≤ 1) : (margin v i : ℝ) ≤ plane v i x := by
  have lo (k : ℕ) : -|((v (i+k)):ℝ)| ≤ x k * v (i+k) := by
    have t := mul_le_mul_of_nonneg_right (hx k) (abs_nonneg (v (i+k) : ℝ))
    rw [one_mul, ← abs_mul] at t
    simpa using (abs_le.mp t).1
  unfold plane margin sum7
  push_cast
  linarith only [lo 1,lo 2,lo 3,lo 4,lo 5,lo 6,lo 7]

lemma plane_cons (t : Term) (ts : List Term) (j : ℕ) (x : ℕ → ℝ) :
    plane (affine (t::ts)) (8*j) x =
    t.weight * plane t.value (8*j) x - (t.weight.natAbs : ℝ) * t.error j +
    plane (affine ts) (8*j) x := by
  have e (k : ℕ) : affine (t::ts) k =
      t.weight*t.value k - (if k%8=0 then (t.weight.natAbs:ℤ)*t.error (k/8) else 0)
      + affine ts k := by simp [affine]
  simp only [plane,e, Nat.mul_mod_right,Nat.mul_add_mod, Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
  norm_num
  ring

/-- A common perturbation vector is used across all nine columns of the row. -/
theorem enclosed (ts : List Term) (j : ℕ) (x : ℕ → ℝ) (f : Term → ℝ)
    (herr : ∀ t ∈ ts, |f t - plane t.value (8*j) x| ≤ (t.error j : ℝ)) :
    plane (affine ts) (8*j) x ≤ (ts.map fun t => (t.weight : ℝ)*f t).sum := by
  induction ts with
  | nil => simp [plane,affine]
  | cons t ts ih =>
    rw [plane_cons,List.map_cons,List.sum_cons]
    apply add_le_add _ (ih fun u hu => herr u (by simp [hu]))
    have e := mul_le_mul_of_nonneg_left (herr t (by simp)) (abs_nonneg (t.weight:ℝ))
    rw [← abs_mul] at e
    have l := (abs_le.mp e).1
    have he : (t.weight.natAbs:ℝ) = |(t.weight:ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [he]
    linarith

set_option maxRecDepth 4096 in
theorem row_bound {n p m : ℕ} {ts : List Term}
    (hc : bounded (8*n) (ts.map Term.column))
    (h : mass (ts.map Term.column) < G) (hp : p < G) (hm : m < G)
    (ok : check (Sphere.M733.Batch.dot (8*n) (ts.map Term.column)) (mass (ts.map Term.column))
      p m (ones (8*n)) (mask (8*n)) = true)
    (j : ℕ) (hj : j < n) (x : ℕ → ℝ) (hx : ∀ k, |x k| ≤ 1) (f : Term → ℝ)
    (herr : ∀ t ∈ ts, |f t - plane t.value (8*j) x| ≤ (t.error j : ℝ)) :
    ((p : ℝ) - m) < (ts.map fun t => (t.weight : ℝ)*f t).sum := by
  have a := (check_affine_iff (n := n) (ts := ts) hc h hp hm).mp ok j hj
  exact lt_of_lt_of_le (by exact_mod_cast a : (p:ℝ) - m < (margin (affine ts) (8*j) : ℝ))
    ((plane_min _ _ hx).trans (enclosed ts j x f herr))

end Sphere.M733Proof
