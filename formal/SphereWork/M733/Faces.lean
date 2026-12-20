import SphereWork.M733.Sectors

noncomputable section
namespace Sphere.M733Proof
open Sphere.Numerics

/-- Vertices of the directional subdivision have denominator 2^14.
The coefficient enclosures have denominator 2^32. -/
abbrev Grid := Fin 3 → ℤ
def vertex (v : Grid) : Vec3 := fun i => (v i : ℝ) / 16384

structure Bounds (x : ℝ) where
  lo : ℤ
  hi : ℤ
  lb : (lo : ℝ) ≤ 4294967296*x
  ub : 4294967296*x ≤ (hi : ℝ)

def Bounds.upper {x : ℝ} (b : Bounds x) (v : ℤ) :=
  (if 0 ≤ v then b.hi else b.lo)*v

lemma Bounds.sound {x : ℝ} (b : Bounds x) (v : ℤ) :
    4294967296*x*(v:ℝ) ≤ (b.upper v : ℝ) := by
  unfold Bounds.upper
  split
  · rename_i h
    rw [Int.cast_mul]
    exact mul_le_mul_of_nonneg_right b.ub (by exact_mod_cast h)
  · rename_i h
    rw [Int.cast_mul]
    exact mul_le_mul_of_nonpos_right b.lb (by exact_mod_cast (le_of_not_ge h))

inductive Face (b m : ℝ) where
  | axis (i : Fin 3) (sign : ℤ)
  | mixed (sign : ℤ) (B : Bounds b) (M : Bounds m)

variable {b m : ℝ}
def Face.eval (f : Face b m) (y : Vec3) : ℝ :=
  match f with
  | .axis i s => s*y i
  | .mixed s _ _ => s*(b*y 2 + m*y 1)

def Face.rhs (f : Face b m) (v : Grid) : ℤ :=
  match f with
  | .axis i s => 4294967296*(s*v i)
  | .mixed s B M => B.upper (s*v 2) + M.upper (s*v 1)

theorem Face.vertex_le (f : Face b m) (v : Grid) :
    4294967296*f.eval (vertex v) ≤ (f.rhs v : ℝ)/16384 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 16384)]
  cases f with
  | axis i s => simp [eval,rhs,vertex]; linarith
  | mixed s B M =>
    have h := add_le_add (B.sound (s*v 2)) (M.sound (s*v 1))
    simp only [eval,rhs,vertex,Int.cast_add]
    simp only [Int.cast_mul] at h
    linarith only [h]

theorem Face.combine (f : Face b m) {a c d : Grid} {y : Vec3}
    {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (he : ∀ i, y i = p*vertex a i+q*vertex c i+r*vertex d i)
    {l : ℤ} (hl : (l : ℝ) ≤ 4294967296*f.eval y) :
    (l:ℝ) ≤ lin (p/16384) (q/16384) (r/16384) (f.rhs a) (f.rhs c) (f.rhs d) := by
  have e : f.eval y = p*f.eval (vertex a)+q*f.eval (vertex c)+r*f.eval (vertex d) := by
    cases f <;> simp only [eval,he] <;> ring
  rw [e] at hl
  unfold lin
  linarith only [hl,mul_le_mul_of_nonneg_left (f.vertex_le a) hp,
    mul_le_mul_of_nonneg_left (f.vertex_le c) hq,mul_le_mul_of_nonneg_left (f.vertex_le d) hr]

theorem rejected {y : Vec3} {a c d : Grid} {P : Prop}
    (f g : Face b m) {l u : ℤ}
    (hl : (l:ℝ) ≤ 4294967296*f.eval y)
    (hu : u ≠ 0 → (u:ℝ) ≤ 4294967296*g.eval y)
    (ok : cut l u (f.rhs a) (if u = 0 then 0 else g.rhs a)
      (f.rhs c) (if u = 0 then 0 else g.rhs c)
      (f.rhs d) (if u = 0 then 0 else g.rhs d) = true) :
    Sector y (vertex a) (vertex c) (vertex d) P := by
  intro p q r hp hq hr ht he
  have t : 0 < p/16384+q/16384+r/16384 := by linarith
  exfalso
  apply cut_excludes ok (by positivity) (by positivity) (by positivity) t
    (f.combine hp hq hr he hl)
  intro h
  simp only [if_neg h]
  exact g.combine hp hq hr he (hu h)

end Sphere.M733Proof
