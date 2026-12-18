import SphereWork.M729.Algebra
import SphereWork.M729.GridSound

namespace Sphere.Proofs.M729Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable section

/-! Real semantics of the integer affine forms. -/

structure UnitOffsets (z : Seven ℝ) : Prop where
  a : |z.a| ≤ 1
  l : |z.l| ≤ 1
  p : |z.p| ≤ 1
  q : |z.q| ≤ 1
  x : |z.x| ≤ 1
  y : |z.y| ≤ 1
  z : |z.z| ≤ 1

def Seven.linear (d : Seven ℕ) (b : ℝ) (z : Seven ℝ) : ℝ :=
  (d.a - b) * z.a +
    (d.l - b) * z.l +
    (d.p - b) * z.p +
    (d.q - b) * z.q +
    (d.x - b) * z.x +
    (d.y - b) * z.y +
    (d.z - b) * z.z

def Jet.raw (g : Jet) (m : ℕ) (z : Seven ℝ) : ℝ :=
  g.c + g.d.linear ((bias : ℝ)*m) z

def Jet.eval (g : Jet) (m : ℕ) (z : Seven ℝ) : ℝ :=
  (g.raw m z - (bias : ℝ)*m) / den

def Jet.value (g : Jet) (z : Seven ℝ) : ℝ := g.eval 1 z

lemma Jet.raw_eq (g : Jet) (m : ℕ) (z : Seven ℝ) :
    g.raw m z = g.eval m z * den + (bias:ℝ)*m := by
  rw [eval, div_mul_cancel₀ _ den_pos.ne', sub_add_cancel]

lemma Jet.plus_eval (f g : Jet) (m n : ℕ) (z : Seven ℝ) :
    (f.plus g).eval (m+n) z = f.eval m z + g.eval n z := by
  simp only [eval, raw, plus, Seven.linear, Seven.zip, Nat.add_eq, Nat.cast_add]
  ring

lemma Jet.times_eval (f : Jet) (m : ℕ) (z : Seven ℝ) :
    (f.times m).eval m z = (m:ℝ) * f.value z := by
  simp only [value, eval, raw, times, Seven.linear, Seven.map, Nat.mul_eq, Nat.cast_mul,
    Nat.cast_one]
  ring

lemma delta_cast (x y : ℕ) : (delta x y : ℝ) = |(x:ℝ)-y| := by
  simp only [delta, Nat.add_eq, Nat.sub_eq, Nat.cast_add]
  rcases le_total x y with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_add, Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h : (x:ℝ) ≤ y))]
    ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, add_zero, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h : (y:ℝ) ≤ x))]

private lemma component_bound {z : ℝ} (hz : |z| ≤ 1) (x : ℕ) :
    |((x:ℝ)-bias)*z| ≤ delta bias x := by
  rw [abs_mul, delta_cast, abs_sub_comm (bias:ℝ)]
  exact (mul_le_mul_of_nonneg_left hz (abs_nonneg _)).trans_eq (mul_one _)

lemma Jet.raw_bounds (g : Jet) {z : Seven ℝ} (hz : UnitOffsets z)
    (hg : g.spread ≤ g.c) :
    ((g.c-g.spread:ℕ):ℝ) ≤ g.raw 1 z ∧ g.raw 1 z ≤ ((g.c+g.spread:ℕ):ℝ) := by
  have ha := abs_le.mp (component_bound hz.a g.d.a)
  have hl := abs_le.mp (component_bound hz.l g.d.l)
  have hp := abs_le.mp (component_bound hz.p g.d.p)
  have hq := abs_le.mp (component_bound hz.q g.d.q)
  have hx := abs_le.mp (component_bound hz.x g.d.x)
  have hy := abs_le.mp (component_bound hz.y g.d.y)
  have hz := abs_le.mp (component_bound hz.z g.d.z)
  rw [Nat.cast_sub hg, Nat.cast_add]
  simp only [raw, Seven.linear, Nat.cast_one, mul_one, spread, Seven.map,
    Seven.total, Nat.add_eq, Nat.cast_add]
  constructor <;> linarith only [ha, hl, hp, hq, hx, hy, hz]

private lemma cost_lower {z : ℝ} (hz : |z| ≤ 1) (d b L U g h : ℕ) :
    -((gradientCost d b L U g h : ℕ):ℝ) ≤
      ((d:ℝ)*(g-(b:ℝ)) + (L-(U:ℝ))*(h-(bias:ℝ))) * z := by
  have he : (gradientCost d b L U g h : ℝ) =
      |(d:ℝ)*(g-(b:ℝ)) + (L-(U:ℝ))*(h-(bias:ℝ))| := by
    simp only [gradientCost, delta_cast, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul]
    congr 1
    ring
  rw [he]
  apply (abs_le.mp _).1
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left hz (abs_nonneg _)).trans_eq (mul_one _)

set_option maxHeartbeats 800000 in
lemma above_sound (t : Blend) (h : Jet) {z : Seven ℝ} (hz : UnitOffsets z)
    {D A B L U : ℕ} (hab : A ≤ B) (ok : above t h D A B L U = true) :
    ((B:ℝ)-h.raw 1 z)*L + (h.raw 1 z-A)*U ≤
      ((B:ℝ)-A)*D*t.jet.raw t.mass z := by
  let d := (B-A)*D
  let b := bias * t.mass
  let e := (Seven.zip (gradientCost d b L U) t.jet.d h.d).total
  have hc : (B:ℝ)*L+h.c*U+(e:ℝ) ≤
      (d:ℝ)*t.jet.c+h.c*L+(A:ℝ)*U := by
    rw [above, Nat.ble_eq] at ok
    exact_mod_cast ok
  have ha := cost_lower hz.a d b L U t.jet.d.a h.d.a
  have hl := cost_lower hz.l d b L U t.jet.d.l h.d.l
  have hp := cost_lower hz.p d b L U t.jet.d.p h.d.p
  have hq := cost_lower hz.q d b L U t.jet.d.q h.d.q
  have hx := cost_lower hz.x d b L U t.jet.d.x h.d.x
  have hy := cost_lower hz.y d b L U t.jet.d.y h.d.y
  have hz := cost_lower hz.z d b L U t.jet.d.z h.d.z
  have hd : ((B:ℝ)-A)*D = d := by rw [show d = (B-A)*D from rfl, Nat.cast_mul, Nat.cast_sub hab]
  rw [hd]
  simp only [Jet.raw, Seven.linear, Nat.cast_one, mul_one]
  simp only [e, Seven.total, Seven.zip, Nat.add_eq, Nat.cast_add] at hc
  have hb : (bias:ℝ)*t.mass = b := by rw [show b = bias*t.mass from rfl, Nat.cast_mul]
  rw [hb]
  linarith only [hc, ha, hl, hp, hq, hx, hy, hz]

end
end Sphere.Proofs.M729Work
