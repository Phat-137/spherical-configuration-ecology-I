import SphereWork.M729.Projection

namespace Sphere.Proofs.M729Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable section

/-! Count the four undoubled rows and the twelve pairs at their full multiplicity. -/

def Rows.emit {α : Type} (v : Rows α) : Fin 28 → α :=
  ![v.t0, v.t1, v.t2, v.t3, v.t4, v.t5, v.t6, v.t7, v.t8, v.t9, v.t10, v.t11, v.t12, v.t13, v.t14, v.t15, v.t4, v.t5, v.t6, v.t7, v.t8, v.t9, v.t10, v.t11, v.t12, v.t13, v.t14, v.t15]

set_option maxHeartbeats 1500000 in
lemma Rows.paired {α β : Type} (p : Rows α) (g : Rows β) (f : α → β → ℝ) :
    (∑ i, f (p.emit i) (g.emit i)) =
      f p.t0 g.t0 +
      f p.t1 g.t1 +
      f p.t2 g.t2 +
      f p.t3 g.t3 +
      f p.t4 g.t4 +
      f p.t5 g.t5 +
      f p.t6 g.t6 +
      f p.t7 g.t7 +
      f p.t8 g.t8 +
      f p.t9 g.t9 +
      f p.t10 g.t10 +
      f p.t11 g.t11 +
      f p.t12 g.t12 +
      f p.t13 g.t13 +
      f p.t14 g.t14 +
      f p.t15 g.t15 +
      f p.t4 g.t4 +
      f p.t5 g.t5 +
      f p.t6 g.t6 +
      f p.t7 g.t7 +
      f p.t8 g.t8 +
      f p.t9 g.t9 +
      f p.t10 g.t10 +
      f p.t11 g.t11 +
      f p.t12 g.t12 +
      f p.t13 g.t13 +
      f p.t14 g.t14 +
      f p.t15 g.t15 := by
  simp [emit, Fin.sum_univ_succ]
  ring

def Blend.combine (a : Nat) (p : Rows Nat) (g : Rows Jet) : Blend :=
  let r0 := part a p.t0 g.t0
  let r1 := part a p.t1 g.t1
  let r2 := part a p.t2 g.t2
  let r3 := part a p.t3 g.t3
  let r4 := part a p.t4 g.t4
  let r5 := part a p.t5 g.t5
  let r6 := part a p.t6 g.t6
  let r7 := part a p.t7 g.t7
  let r8 := part a p.t8 g.t8
  let r9 := part a p.t9 g.t9
  let r10 := part a p.t10 g.t10
  let r11 := part a p.t11 g.t11
  let r12 := part a p.t12 g.t12
  let r13 := part a p.t13 g.t13
  let r14 := part a p.t14 g.t14
  let r15 := part a p.t15 g.t15
  let s := (r0.plus r1).plus (r2.plus r3)
  let t := ((r4.plus r5).plus (r6.plus r7)).plus
    (((r8.plus r9).plus (r10.plus r11)).plus ((r12.plus r13).plus (r14.plus r15)))
  s.plus (t.plus t)


set_option maxHeartbeats 3000000 in
lemma Blend.make_eq (a : ℕ) (p : Rows ℕ) (g : Rows Jet) :
    make a p g = combine a p g := by
  simp only [make, combine, part, plus, Jet.plus, Jet.times, Seven.zip, Seven.map,
    Nat.add_eq, Nat.mul_eq]
  congr 1
  · ring
  · ring
  congr 1
  · ring
  congr 1 <;> ring

def Blend.score (z : Seven ℝ) (t : Blend) : ℝ := t.jet.eval t.mass z

lemma Blend.plus_score (z : Seven ℝ) (t u : Blend) :
    (t.plus u).score z = t.score z + u.score z :=
  Jet.plus_eval _ _ _ _ _

lemma Blend.part_score (z : Seven ℝ) (a p : ℕ) (g : Jet) :
    (part a p g).score z = (p:ℝ)^(a-1) * g.value z := by
  change (g.times (p^(a-1))).eval (p^(a-1)) z = _
  rw [Jet.times_eval, Nat.cast_pow]

lemma Blend.part_mass (a p : ℕ) (g : Jet) :
    ((part a p g).mass:ℝ) = (p:ℝ)^(a-1) := by
  exact Nat.cast_pow p (a-1)

lemma Blend.part_power {a : ℕ} (ha : 1 < a) (p : ℕ) (g : Jet) :
    ((part a p g).power:ℝ) = (p:ℝ)^a := by
  change ((p^(a-1)*p:ℕ):ℝ) = _
  rw [Nat.cast_mul, Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ a)]

lemma Blend.mass_sum {a : ℕ} (p : Rows ℕ) (g : Rows Jet) :
    (∑ i, (p.emit i:ℝ)^(a-1)) = ((make a p g).mass:ℝ) := by
  rw [make_eq, Rows.paired p g (fun x _ => (x:ℝ)^(a-1))]
  simp only [combine, plus, Nat.add_eq, Nat.cast_add, part_mass]
  ring

lemma Blend.power_sum {a : ℕ} (ha : 1 < a) (p : Rows ℕ) (g : Rows Jet) :
    (∑ i, (p.emit i:ℝ)^a) = ((make a p g).power:ℝ) := by
  rw [make_eq, Rows.paired p g (fun x _ => (x:ℝ)^a)]
  simp only [combine, plus, Nat.add_eq, Nat.cast_add, part_power ha]
  ring

lemma Blend.weighted_sum {a : ℕ} (p : Rows ℕ) (g : Rows Jet) (z : Seven ℝ) :
    (∑ i, (p.emit i:ℝ)^(a-1) * (g.emit i).value z) = (make a p g).score z := by
  rw [make_eq, Rows.paired p g (fun x y => (x:ℝ)^(a-1)*y.value z)]
  simp only [combine, plus_score, part_score]
  ring

end
end Sphere.Proofs.M729Work
