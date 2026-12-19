import SphereTasks.Batch733

namespace Sphere.Numerics

/-- The centre and slope are lower bounds. The last two inputs are upper bounds
for the reference sum, all in units of 2^(-40). -/
def chord (s b n k u v : Int) : Bool :=
  decide (3 ≤ n ∧ n ≤ k ∧ u < n*s+b ∧ v < k*s+b)

/-- For a nonnegative slope the first comparison covers a decreasing tail. -/
def tail (s b n u : Int) : Bool :=
  decide (3 ≤ n ∧ 0 ≤ s ∧ u < n*s+b)

def eitherSide (a b : Int) : Bool := decide (0 ≤ a ∨ 0 ≤ b)
def lower (a b c d : Int) : Bool := decide (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d)
def strict (a b : Int) : Bool := decide (0 ≤ a ∧ 0 < a+b)
def cut (a b x y z w u v : Int) : Bool :=
  if b = 0 then decide (0 ≤ a ∧ x < 0 ∧ z < 0 ∧ u < 0)
  else decide (0 < a ∧ b < 0 ∧ a*y < b*x ∧ a*w < b*z ∧ a*v < b*u)

/-- Two affine pieces at a breakpoint of the twelve edge contributions.
The last entry in each triple is the left-hand knot. -/
def kink (right : Bool) (w c d : Int) (pairs : List (Int × Int × Int)) : Bool :=
  let base := if right then 0 else c * 68719476736 - w*d
  let eval := fun (q : Int × Int × Int) =>
    q.1 * (if right then max 0 (q.2.1-w) else max 0 (w-q.2.2))
  decide (0 ≤ base + (pairs.map eval).sum)

theorem tail_ge {s b n u : Int} (ok : tail s b n u = true)
    {i r : Int} (hi : n ≤ i) (hr : r ≤ u) : r < i*s+b := by
  simp only [tail, decide_eq_true_eq] at ok
  exact Int.lt_of_le_of_lt hr (Int.lt_of_lt_of_le ok.2.2
    (Int.add_le_add_right (Int.mul_le_mul_of_nonneg_right hi ok.2.1) _))

theorem chord_ge {s b n k u v : Int} (ok : chord s b n k u v = true)
    {i r : Int} (hi : n ≤ i) (hj : i ≤ k) (hne : n < k)
    (convex : (k-n)*r ≤ (k-i)*u+(i-n)*v) : r < i*s+b := by
  simp only [chord, decide_eq_true_eq] at ok
  have a := Int.mul_le_mul_of_nonneg_left (show u+1 ≤ n*s+b by omega)
    (show 0 ≤ k-i by omega)
  have d := Int.mul_le_mul_of_nonneg_left (show v+1 ≤ k*s+b by omega)
    (show 0 ≤ i-n by omega)
  have eq : (k-i)*(n*s+b)+(i-n)*(k*s+b) = (k-n)*(i*s+b) := by
    simp only [Int.sub_mul, Int.mul_add, ← Int.mul_assoc, Int.mul_comm i n,
      Int.mul_comm i k, Int.mul_comm k n]
    omega
  rw [Int.mul_add, Int.mul_one] at a d
  have h : (k-n)*r < (k-n)*(i*s+b) := by omega
  apply Int.lt_of_not_ge
  intro hh
  have hle := Int.mul_le_mul_of_nonneg_left hh (show 0 ≤ k-n by omega)
  omega

open Sphere.M733.Batch

theorem rows {n p m raw bias lanes marks : Nat} {ts : List Term}
    (ok : check raw bias p m lanes marks = true)
    (eq : raw = dot (8*n) (ts.map Term.column))
    (eb : bias = mass (ts.map Term.column))
    (el : lanes = ones (8*n)) (em : marks = mask (8*n))
    (hc : bounded (8*n) (ts.map Term.column))
    (h : bias < G) (hp : p < G) (hm : m < G) :
    ∀ j, j < n → (p : Int) - m < margin (affine ts) (8*j) := by
  subst raw bias lanes marks
  exact (check_affine_iff hc h hp hm).mp ok

end Sphere.Numerics
