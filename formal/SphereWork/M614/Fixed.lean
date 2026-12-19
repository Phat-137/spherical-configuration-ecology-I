import SphereWork.M614.LogPositive
import SphereWork.M614.Triple

/-! Constant jets for points, rotations, and the two soft directions. -/
noncomputable section
open scoped RealInnerProductSpace Topology
open Filter
namespace Sphere.Proofs.M614Work
open Sphere.Tasks

open Loc

def Fixed (v : Triple) (p : E) := ∀ n, VectorData n (fun _ => p) v

private theorem right_const_mul {a : ℝ} {c : Seq4}
    (hc : ∀ n, Scalar n (fun _ => a) c) (x : Seq4) (k : ℕ) :
    (x.mul c).val k = x.val k * a := by
  rw [Seq4.val_mul,cv,Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))]
  · rw [Nat.sub_self,← Scalar.value0 (hc 0)]
  intro i hi hne
  have hik := Finset.mem_range.mp hi
  rw [← TaylorData.eq (hc k) _ (by omega),tc_const,ite_eq_right (by omega),mul_zero]

private theorem left_const_mul {a : ℝ} {c : Seq4}
    (hc : ∀ n, Scalar n (fun _ => a) c) (x : Seq4) (k : ℕ) :
    (c.mul x).val k = a * x.val k := by
  rw [Seq4.val_mul,cv,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · rw [Nat.sub_zero,← Scalar.value0 (hc 0)]
  intro i hi hne
  have hik := Finset.mem_range.mp hi
  rw [← TaylorData.eq (hc k) _ (by omega),tc_const,ite_eq_right hne,zero_mul]

theorem Fixed.ip {v : Triple} {p : E} (h : Fixed v p) (x : Triple) (k : ℕ) :
    (v.ip x).val k = ⟪p, x.val k⟫ := by
  simp only [Triple.ip,Seq4.val_add,Triple.val,Loc.ip,xyz_apply0,xyz_apply1,xyz_apply2]
  rw [left_const_mul (fun n => (h n).cx),left_const_mul (fun n => (h n).cy),
    left_const_mul (fun n => (h n).cz)]

theorem Fixed.scale {v : Triple} {p : E} (h : Fixed v p) (a : Seq4) (k : ℕ) :
    (v.scale a).val k = a.val k • p := by
  apply ext3 <;> simp only [Triple.val,Triple.scale,xyz_apply0,xyz_apply1,xyz_apply2,
    PiLp.smul_apply, smul_eq_mul]
  · exact right_const_mul (fun n => (h n).cx) a k
  · exact right_const_mul (fun n => (h n).cy) a k
  · exact right_const_mul (fun n => (h n).cz) a k

def qC₁ : Seq4 := .entries 4 (by decide) [⟨-1,1,0,0⟩]
def qC₂ : Seq4 := .entries 4 (by decide) [⟨-1,-1,0,0⟩]
def qS₁ : Seq4 := .entries 4 (by decide) [⟨0,0,1,0⟩]
def qS₂ : Seq4 := .entries 8 (by decide) [⟨0,0,-1,1⟩]

theorem constEntry (d : ℕ) (hd : 0 < d) (x : Z4) (a : ℝ) (h : a = x.val / d) (n : ℕ) :
    Scalar n (fun _ => a) (.entries d hd [x]) := by
  apply (TaylorData.const n a).rewrite
  rintro (_|k) _
  · exact h
  · simp [Seq4.val,Seq4.entries,List.getD]

theorem fixed_c1 (n : ℕ) : Scalar n (fun _ => c1) qC₁ := by
  apply constEntry
  norm_num [Z4.val, c1]
  ring

theorem fixed_c2 (n : ℕ) : Scalar n (fun _ => c2) qC₂ := by
  apply constEntry
  norm_num [Z4.val, c2]

theorem fixed_s1 (n : ℕ) : Scalar n (fun _ => s1) qS₁ := by
  apply constEntry
  norm_num [Z4.val]

theorem fixed_s2 (n : ℕ) : Scalar n (fun _ => s2) qS₂ := by
  apply constEntry
  norm_num [Z4.val, s2]
  ring

def baseX : Fin 7 → Triple :=
  ![⟨.z,.z,.one⟩,⟨.z,.z,.int (-1)⟩,⟨.one,.z,.z⟩,⟨qC₁,qS₁,.z⟩,⟨qC₂,qS₂,.z⟩,
    ⟨qC₂,Seq4.z.sub qS₂,.z⟩,⟨qC₁,Seq4.z.sub qS₁,.z⟩]

def softX : Fin 7 → Triple :=
  ![.zero,.zero,⟨.z,.z,.one⟩,⟨.z,.z,qC₂⟩,⟨.z,.z,qC₁⟩,⟨.z,.z,qC₁⟩,⟨.z,.z,qC₂⟩]
def softY : Fin 7 → Triple :=
  ![.zero,.zero,.zero,⟨.z,.z,qS₂⟩,⟨.z,.z,Seq4.z.sub qS₁⟩,
    ⟨.z,.z,qS₁⟩,⟨.z,.z,Seq4.z.sub qS₂⟩]

def spinX (i : Fin 7) : Triple := ⟨.z, Seq4.z.sub (baseX i).z,(baseX i).y⟩
def spinY (i : Fin 7) : Triple := ⟨(baseX i).z,.z,Seq4.z.sub (baseX i).x⟩
def spinZ (i : Fin 7) : Triple := ⟨Seq4.z.sub (baseX i).y,(baseX i).x,.z⟩

theorem fixed_base (i : Fin 7) : Fixed (baseX i) (bipyramid i) := by
  intro n
  rw [bip_eq]
  have hm : Scalar n (fun _ => -1) (.int (-1)) := by simpa using! Scalar.int n (-1)
  have hs1 := ((Scalar.zero n).sub (fixed_s1 n)).congr_fun (g := fun _ => -s1)
    fun _ => zero_sub _
  have hs2 := ((Scalar.zero n).sub (fixed_s2 n)).congr_fun (g := fun _ => -s2)
    fun _ => zero_sub _
  fin_cases i
  · exact ⟨Scalar.zero n,Scalar.zero n,Scalar.one n⟩
  · exact ⟨Scalar.zero n,Scalar.zero n,hm⟩
  · exact ⟨Scalar.one n,Scalar.zero n,Scalar.zero n⟩
  · exact ⟨fixed_c1 n,fixed_s1 n,Scalar.zero n⟩
  · exact ⟨fixed_c2 n,fixed_s2 n,Scalar.zero n⟩
  · exact ⟨fixed_c2 n,hs2,Scalar.zero n⟩
  · exact ⟨fixed_c1 n,hs1,Scalar.zero n⟩

theorem fixed_softX (i : Fin 7) : Fixed (softX i) (criticalMode (1,0) i) := by
  intro n
  rw [Loc.cm_eq]
  simp only [one_mul,zero_mul,add_zero]
  fin_cases i
  · exact VectorData.zero n
  · exact VectorData.zero n
  · exact ⟨Scalar.zero n,Scalar.zero n,Scalar.one n⟩
  · exact ⟨Scalar.zero n,Scalar.zero n,fixed_c2 n⟩
  · exact ⟨Scalar.zero n,Scalar.zero n,fixed_c1 n⟩
  · exact ⟨Scalar.zero n,Scalar.zero n,fixed_c1 n⟩
  · exact ⟨Scalar.zero n,Scalar.zero n,fixed_c2 n⟩

theorem fixed_softY (i : Fin 7) : Fixed (softY i) (criticalMode (0,1) i) := by
  intro n
  rw [Loc.cm_eq]
  simp only [one_mul,zero_mul,zero_add]
  fin_cases i
  · exact VectorData.zero n
  · exact VectorData.zero n
  · exact ⟨Scalar.zero n,Scalar.zero n,Scalar.zero n⟩
  · exact ⟨Scalar.zero n,Scalar.zero n,fixed_s2 n⟩
  · exact ⟨Scalar.zero n,Scalar.zero n,((Scalar.zero n).sub
      (fixed_s1 n)).congr_fun fun _ => zero_sub _⟩
  · exact ⟨Scalar.zero n,Scalar.zero n,fixed_s1 n⟩
  · exact ⟨Scalar.zero n,Scalar.zero n,((Scalar.zero n).sub
      (fixed_s2 n)).congr_fun fun _ => zero_sub _⟩

theorem fixed_spinX (i : Fin 7) : Fixed (spinX i) (Ax (bipyramid i)) := fun n =>
  ⟨Scalar.zero n, ((Scalar.zero n).sub (fixed_base i n).cz).congr_fun fun _ => zero_sub _,
    (fixed_base i n).cy⟩

theorem fixed_spinY (i : Fin 7) : Fixed (spinY i) (Ay (bipyramid i)) := fun n =>
  ⟨(fixed_base i n).cz,Scalar.zero n,
    ((Scalar.zero n).sub (fixed_base i n).cx).congr_fun fun _ => zero_sub _⟩

theorem fixed_spinZ (i : Fin 7) : Fixed (spinZ i) (Az (bipyramid i)) := fun n =>
  ⟨((Scalar.zero n).sub (fixed_base i n).cy).congr_fun fun _ => zero_sub _,(fixed_base i n).cx,
    Scalar.zero n⟩

end Sphere.Proofs.M614Work
