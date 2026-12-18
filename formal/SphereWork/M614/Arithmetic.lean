import SphereWork.M614.Roots
import SphereWork.M614.Taylor

/-!
Integral arithmetic for the certificate. Let r = √5 and e = 4 sin(2π/5).
Then e² = 10 + 2r. We evaluate a + br + (c + dr)e, without needing
linear independence of these four numbers. Denominators are shared
by all coefficients in one finite sequence.
-/
noncomputable section
open scoped RealInnerProductSpace Topology
open Filter
namespace Sphere.Proofs.M614Work
open Sphere.Tasks

open Loc

structure Z4 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

namespace Z4

def fromInt (a : ℤ) : Z4 := ⟨a,0,0,0⟩
def z := fromInt 0
def add (x y : Z4) : Z4 := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def sub (x y : Z4) : Z4 := ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩
def scale (x : Z4) (k : ℕ) : Z4 := ⟨x.a*k,x.b*k,x.c*k,x.d*k⟩
def empty (x : Z4) : Bool :=
  x.a == 0 && x.b == 0 && x.c == 0 && x.d == 0

def times (x y : Z4) : Z4 :=
  let u := x.c*y.c + 5*x.d*y.d
  let v := x.c*y.d + x.d*y.c
  ⟨x.a*y.a+5*x.b*y.b+10*(u+v),x.a*y.b+x.b*y.a+2*u+10*v,
    x.a*y.c+5*x.b*y.d+x.c*y.a+5*x.d*y.b,x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a⟩

def mul (x y : Z4) := if x.empty || y.empty then z else times x y

def acc (f : ℕ → Z4) : ℕ → Z4
  | 0 => z
  | n+1 => add (acc f n) (f n)

def val (x : Z4) : ℝ :=
  ((x.a : ℝ)+x.b*r5)+((x.c : ℝ)+x.d*r5)*(4*s1)

@[simp] theorem val_int (a : ℤ) : val (fromInt a) = (a : ℝ) := by
  simp [val,fromInt]

@[simp] theorem val_z : val z = 0 := by simp [z]

theorem val_empty {x : Z4} (h : x.empty = true) : x.val = 0 := by
  simp only [empty, Bool.and_eq_true, beq_iff_eq] at h
  simp [val,h.1.1.1,h.1.1.2,h.1.2,h.2]

@[simp] theorem val_add (x y : Z4) : (x.add y).val = x.val + y.val := by
  simp only [val,add,Int.cast_add]
  ring

@[simp] theorem val_sub (x y : Z4) : (x.sub y).val = x.val - y.val := by
  simp only [val,sub,Int.cast_sub]
  ring

@[simp] theorem val_scale (x : Z4) (k : ℕ) : (x.scale k).val = x.val * k := by
  simp only [val,scale,Int.cast_mul,Int.cast_natCast]
  ring

private theorem val_times (x y : Z4) : (x.times y).val = x.val * y.val := by
  unfold val times
  push_cast
  generalize (x.a:ℝ) = a
  generalize (x.b:ℝ) = b
  generalize (x.c:ℝ) = c
  generalize (x.d:ℝ) = d
  generalize (y.a:ℝ) = p
  generalize (y.b:ℝ) = q
  generalize (y.c:ℝ) = u
  generalize (y.d:ℝ) = v
  linear_combination -(b*q + (b*v+d*q)*(4*s1) + d*v*(4*s1)^2 + 2*(c*v+d*u))*r5_sq -
    16*((c*u+5*d*v)+(c*v+d*u)*r5)*s1_sq

@[simp] theorem val_mul (x y : Z4) : (x.mul y).val = x.val * y.val := by
  unfold mul
  split
  · rename_i h
    rcases Bool.or_eq_true_iff.mp h with h|h <;> simp [val_empty h]
  · exact val_times x y

theorem val_acc (f : ℕ → Z4) (n : ℕ) :
    (acc f n).val = ∑ i ∈ Finset.range n, (f i).val := by
  induction n with
  | zero => simp [acc]
  | succ n ih => rw [acc,val_add,ih,Finset.sum_range_succ]

end Z4

structure Seq4 where
  den : ℕ
  pos : 0 < den
  num : ℕ → Z4

namespace Seq4

def val (x : Seq4) (k : ℕ) : ℝ := (x.num k).val / x.den

def int (a : ℤ) : Seq4 := ⟨1,by decide,fun k => if k == 0 then .fromInt a else .z⟩
def z := int 0
def one := int 1
def two := int 2
def entries (d : ℕ) (p : 0 < d) (xs : List Z4) : Seq4 := ⟨d,p,fun k => xs.getD k .z⟩

def add (x y : Seq4) : Seq4 :=
  if x.den == y.den then ⟨x.den,x.pos,fun k => (x.num k).add (y.num k)⟩
  else ⟨x.den*y.den,Nat.mul_pos x.pos y.pos,
    fun k => ((x.num k).scale y.den).add ((y.num k).scale x.den)⟩

def sub (x y : Seq4) : Seq4 :=
  if x.den == y.den then ⟨x.den,x.pos,fun k => (x.num k).sub (y.num k)⟩
  else ⟨x.den*y.den,Nat.mul_pos x.pos y.pos,
    fun k => ((x.num k).scale y.den).sub ((y.num k).scale x.den)⟩

def mul (x y : Seq4) : Seq4 := ⟨x.den*y.den,Nat.mul_pos x.pos y.pos,
  fun k => Z4.acc (fun i => (x.num i).mul (y.num (k-i))) (k+1)⟩

def diff (x : Seq4) : Seq4 :=
  ⟨x.den,x.pos,fun k => (x.num (k+1)).scale (k+1)⟩

def check (n : ℕ) (x y : Seq4) : Bool :=
  (List.range (n+1)).all (fun k => ((x.sub y).num k).empty)

theorem pos' (x : Seq4) : 0 < (x.den:ℝ) := Nat.cast_pos.mpr x.pos

@[simp] theorem val_int (a : ℤ) (k : ℕ) :
    (int a).val k = if k = 0 then a else 0 := by
  by_cases h : k = 0 <;> simp [val,int,h]

@[simp] theorem val_z (k : ℕ) : z.val k = 0 := by simp [z]

theorem val_add (x y : Seq4) (k : ℕ) : (x.add y).val k = x.val k + y.val k := by
  unfold add val
  split
  · rename_i h
    simp [beq_iff_eq.mp h,add_div]
  · simp only [Z4.val_add,Z4.val_scale,Nat.cast_mul]
    field_simp [x.pos'.ne',y.pos'.ne']

theorem val_sub (x y : Seq4) (k : ℕ) : (x.sub y).val k = x.val k - y.val k := by
  unfold sub val
  split
  · rename_i h
    simp [beq_iff_eq.mp h,sub_div]
  · simp only [Z4.val_sub,Z4.val_scale,Nat.cast_mul]
    field_simp [x.pos'.ne',y.pos'.ne']

theorem val_mul (x y : Seq4) (k : ℕ) : (x.mul y).val k = cv x.val y.val k := by
  simp only [val,mul,Z4.val_acc, Z4.val_mul,Nat.cast_mul,Finset.sum_div,cv,div_mul_div_comm]

theorem val_diff (x : Seq4) (k : ℕ) : x.diff.val k = ((k:ℝ)+1)*x.val (k+1) := by
  simp only [diff,val,Z4.val_scale,Nat.cast_add,Nat.cast_one]
  ring

theorem checked {x y : Seq4} {n : ℕ} (h : check n x y = true) {k : ℕ} (hk : k ≤ n) :
    x.val k = y.val k := by
  have he := List.all_eq_true.mp h k (List.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hv : (x.sub y).val k = 0 := by rw [val,Z4.val_empty he,zero_div]
  exact sub_eq_zero.mp ((val_sub x y k).symm.trans hv)

end Seq4

end Sphere.Proofs.M614Work
