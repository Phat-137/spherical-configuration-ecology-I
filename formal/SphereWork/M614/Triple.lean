import SphereWork.M614.Scalar

/-! Three coordinate jets and their Euclidean interpretation. -/
noncomputable section
open scoped RealInnerProductSpace Topology
open Filter
namespace Sphere.Proofs.M614Work
open Sphere.Tasks

open Loc

structure Triple where
  x : Seq4
  y : Seq4
  z : Seq4

namespace Triple

def zero : Triple := ⟨.z,.z,.z⟩
def add (v w : Triple) : Triple := ⟨v.x.add w.x,v.y.add w.y,v.z.add w.z⟩
def sub (v w : Triple) : Triple := ⟨v.x.sub w.x,v.y.sub w.y,v.z.sub w.z⟩
def scale (v : Triple) (a : Seq4) : Triple := ⟨a.mul v.x,a.mul v.y,a.mul v.z⟩
def ip (v w : Triple) : Seq4 :=
  ((v.x.mul w.x).add (v.y.mul w.y)).add (v.z.mul w.z)
def total (f : Fin 7 → Triple) : Triple :=
  ⟨.sum fun i => (f i).x,.sum fun i => (f i).y,.sum fun i => (f i).z⟩

def check (n : ℕ) (v w : Triple) : Bool :=
  Seq4.check n v.x w.x && Seq4.check n v.y w.y && Seq4.check n v.z w.z
def val (v : Triple) (k : ℕ) := xyz (v.x.val k) (v.y.val k) (v.z.val k)

theorem checked {v w : Triple} {n : ℕ} (h : check n v w = true) {k : ℕ} (hk : k ≤ n) :
    v.val k = w.val k := by
  simp only [check,Bool.and_eq_true] at h
  unfold val
  rw [Seq4.checked h.1.1 hk,Seq4.checked h.1.2 hk,Seq4.checked h.2 hk]

theorem val_add (v w : Triple) (k : ℕ) : (v.add w).val k = v.val k + w.val k := by
  apply ext3 <;> simp [val,add,xyz_apply0,xyz_apply1,xyz_apply2,Seq4.val_add]

theorem val_sub (v w : Triple) (k : ℕ) : (v.sub w).val k = v.val k - w.val k := by
  apply ext3 <;> simp [val,sub,xyz_apply0,xyz_apply1,xyz_apply2,Seq4.val_sub]

end Triple

structure VectorData (n : ℕ) (f : ℝ → E) (v : Triple) : Prop where
  cx : Scalar n (fun t => f t 0) v.x
  cy : Scalar n (fun t => f t 1) v.y
  cz : Scalar n (fun t => f t 2) v.z

namespace VectorData

variable {n m : ℕ} {f g : ℝ → E} {x y : Triple}

theorem lower (hf : VectorData n f x) (h : m ≤ n) : VectorData m f x :=
  ⟨hf.cx.lower h, hf.cy.lower h, hf.cz.lower h⟩

theorem eq_of_check (hf : VectorData n f x) (h : Triple.check n x y = true) :
    VectorData n f y := by
  simp only [Triple.check, Bool.and_eq_true] at h
  exact ⟨hf.cx.eq_of_check h.1.1,hf.cy.eq_of_check h.1.2,hf.cz.eq_of_check h.2⟩

theorem congr_fun (hf : VectorData n f x) (he : ∀ t, f t = g t) : VectorData n g x := by
  rw [← funext he]
  exact hf

theorem zero (n : ℕ) : VectorData n (fun _ => 0) .zero :=
  ⟨Scalar.zero n,Scalar.zero n,Scalar.zero n⟩

theorem add (hf : VectorData n f x) (hg : VectorData n g y) :
    VectorData n (fun t => f t+g t) (x.add y) :=
  ⟨hf.cx.add hg.cx,hf.cy.add hg.cy,hf.cz.add hg.cz⟩

theorem sub (hf : VectorData n f x) (hg : VectorData n g y) :
    VectorData n (fun t => f t-g t) (x.sub y) :=
  ⟨hf.cx.sub hg.cx,hf.cy.sub hg.cy,hf.cz.sub hg.cz⟩

theorem scale {a : ℝ → ℝ} {q : Seq4} (hf : VectorData n f x) (ha : Scalar n a q) :
    VectorData n (fun t => a t • f t) (x.scale q) :=
  ⟨ha.mul hf.cx,ha.mul hf.cy,ha.mul hf.cz⟩

theorem ip (hf : VectorData n f x) (hg : VectorData n g y) :
    Scalar n (fun t => ⟪f t,g t⟫) (x.ip y) :=
  (((hf.cx.mul hg.cx).add (hf.cy.mul hg.cy)).add (hf.cz.mul hg.cz)).congr_fun
    fun _ => (Loc.ip _ _).symm

theorem norm_sq (hf : VectorData n f x) :
    Scalar n (fun t => ‖f t‖^2) (x.ip x) :=
  (hf.ip hf).congr_fun fun _ => real_inner_self_eq_norm_sq _

theorem total {F : Fin 7 → ℝ → E} {a : Fin 7 → Triple}
    (h : ∀ i, VectorData n (F i) (a i)) :
    VectorData n (fun t => ∑ i, F i t) (Triple.total a) := by
  have hc (j : Fin 3) (t : ℝ) : (∑ i, F i t) j = ∑ i, F i t j := by
    simp only [Fin.sum_univ_seven,PiLp.add_apply]
  constructor
  · exact (Scalar.sum (f := fun i t => F i t 0) (a := fun i => (a i).x)
      (fun i => (h i).cx)).congr_fun fun t => (hc 0 t).symm
  · exact (Scalar.sum (f := fun i t => F i t 1) (a := fun i => (a i).y)
      (fun i => (h i).cy)).congr_fun fun t => (hc 1 t).symm
  · exact (Scalar.sum (f := fun i t => F i t 2) (a := fun i => (a i).z)
      (fun i => (h i).cz)).congr_fun fun t => (hc 2 t).symm

theorem limit_inner (hf : VectorData n f x) {w : ℝ → E} (hw : ContinuousAt w 0) :
    Tendsto (fun t => (⟪w t, f t⟫ -
      ∑ k ∈ Finset.range (n+1), ⟪w t,x.val k⟫ * t^k) / t^n)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hc (j : Fin 3) : Tendsto (fun t => w t j) (𝓝[>] (0:ℝ)) (𝓝 (w 0 j)) :=
    (show ContinuousAt (fun t => w t j) 0 by fun_prop).continuousWithinAt
  have h := (((hc 0).mul (TaylorData.limit hf.cx)).add
    ((hc 1).mul (TaylorData.limit hf.cy))).add ((hc 2).mul (TaylorData.limit hf.cz))
  simp only [mul_zero,add_zero] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  simp only [Loc.ip,Triple.val,xyz_apply0,xyz_apply1,xyz_apply2,add_mul,Finset.sum_add_distrib,
    ← mul_div_assoc,mul_sub,Finset.mul_sum, mul_assoc]
  ring

end VectorData

end Sphere.Proofs.M614Work
