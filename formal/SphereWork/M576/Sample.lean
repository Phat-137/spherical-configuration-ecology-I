import SphereWork.M576.Box
import SphereWork.M576.Frame
import SphereWork.M576.Move

noncomputable section
namespace Sphere.Proofs.M576Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

def raySum (q : ℝ) (D : Vec 3) (u : ℝ) (i : Fin 3) :=
  Real.sqrt (4*q^2 + u * D i ^ 2)

/-- Intersect the positive ray in the plane of odd-even differences
with the contact curve. The parameter is the squared dilation. -/
theorem ray_exists {q : ℝ} {D : Vec 3} (hq : 0 < q) (hu : q ≤ 1/3)
    (hD : D 2 ≠ 0) : ∃ u : ℝ, 0 ≤ u ∧ ∑ i, raySum q D u i = 2 := by
  let f (u : ℝ) := ∑ i, raySum q D u i
  have hc : Continuous f := by unfold f raySum; fun_prop
  have lo : f 0 ≤ 2 := by
    have e : Real.sqrt (4*q^2) = 2*q := by
      apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
      ring
    simp only [f,raySum,zero_mul,add_zero,e,Fin.sum_univ_three]
    linarith
  let u := 4 / (D 2)^2
  have up : 0 ≤ u := by unfold u; positivity
  have hi : 2 ≤ f u := by
    have he : u * D 2^2 = 4 := div_mul_cancel₀ _ (pow_ne_zero 2 hD)
    have h : 2 ≤ raySum q D u 2 := by
      apply Real.le_sqrt_of_sq_le
      rw [he]
      nlinarith [sq_nonneg q]
    exact h.trans (Finset.single_le_sum (f := raySum q D u)
      (fun a _ => Real.sqrt_nonneg _) (Finset.mem_univ 2))
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc up hc.continuousOn (show 2 ∈ Icc (f 0) (f u) from ⟨lo,hi⟩)
  exact ⟨v,hv.1,he⟩

structure Sample where
  Y : Points 8
  e : ℝ
  s : ℝ
  u : ℝ

def axis : Vec 3 := ![-1,-1,2]
def core : Vec 3 := (2/Real.sqrt 3) • axis

namespace Sample

variable (x : Sample)

def q := 1/3 - x.e
def A := cubeA x.Y
def D := cubeD x.Y
def a := scaledA x.e x.Y
def d := scaledD x.e x.Y
def r (i : Fin 3) := mag x.Y 0 i * mag x.Y 1 i
def S := raySum x.q x.D x.u
def B (i : Fin 3) := x.S i - 2/3
def b (i : Fin 3) := x.B i / x.e

def delta (i : Fin 3) := Real.sqrt x.u * x.D i
def p : Amps := ![fun i => Real.sqrt ((x.S i + x.delta i)/2),
                  fun i => Real.sqrt ((x.S i - x.delta i)/2)]
def Z := box x.p

structure Good : Prop where
  ep : 0 < x.e
  qp : 0 < x.q
  up : 0 ≤ x.u
  ray : ∑ i, x.S i = 2
  reg : Regular x.Y
  sec : cubeSection x.Y
  minimal : centerCapMin x.s x.q x.Y
  bad : ¬ allCubeContacts x.Y x.q

variable {x}

lemma Good.unit (h : x.Good) : UnitPoints x.Y := h.minimal.1.1.2
lemma Good.maxle (h : x.Good) : MaxLe x.Y x.q := h.minimal.1.2.2
lemma Good.cent (h : x.Good) : Centered x.Y := h.minimal.1.2.1

lemma Good.Ssq (h : x.Good) (i) : x.S i ^ 2 = 4*x.q^2 + x.u*x.D i^2 :=
  Real.sq_sqrt (add_nonneg (by positivity) (mul_nonneg h.up (sq_nonneg _)))

lemma Good.lower (h : x.Good) (i) : 2*x.q ≤ x.S i := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [mul_nonneg h.up (sq_nonneg (x.D i))]

lemma Good.upper (h : x.Good) (i) : x.S i ≤ 2 - 4*x.q := by
  have hs := h.ray
  rw [Fin.sum_univ_three] at hs
  fin_cases i <;> simp <;> linarith [h.lower 0,h.lower 1,h.lower 2]

lemma Good.diff_sq (h : x.Good) (i) : x.delta i ^ 2 = x.u*x.D i^2 := by
  rw [delta,mul_pow,Real.sq_sqrt h.up]

lemma Good.delta_lt (h : x.Good) (i) : |x.delta i| < x.S i := by
  have hs := h.lower i
  have hp := h.qp
  apply (sq_lt_sq₀ (abs_nonneg _) (by linarith)).mp
  rw [sq_abs,h.Ssq,h.diff_sq]
  nlinarith [sq_pos_of_pos hp]

lemma Good.p0 (h : x.Good) (i) : x.p 0 i ^ 2 = (x.S i + x.delta i)/2 := by
  have t := (abs_lt.mp (h.delta_lt i)).1
  exact Real.sq_sqrt (by linarith)

lemma Good.p1 (h : x.Good) (i) : x.p 1 i ^ 2 = (x.S i - x.delta i)/2 := by
  have t := (abs_lt.mp (h.delta_lt i)).2
  exact Real.sq_sqrt (by linarith)

lemma Good.p_sum (h : x.Good) (i) : x.p 0 i ^2 + x.p 1 i ^2 = x.S i := by
  rw [h.p0,h.p1]
  ring

lemma Good.contact (h : x.Good) (i) : x.p 0 i * x.p 1 i = x.q := by
  apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) h.qp.le).mp
  change (x.p 0 i * x.p 1 i)^2 = x.q^2
  rw [mul_pow,h.p0,h.p1]
  linear_combination h.Ssq i / 4 - h.diff_sq i / 4

lemma Good.Zunit (h : x.Good) : UnitPoints x.Z := by
  have dz : ∑ i, x.delta i = 0 := by
    simp only [delta,D,← Finset.mul_sum,h.reg.sum_D,mul_zero]
  apply box_unit
  intro k
  fin_cases k
  · change ∑ i, x.p 0 i ^ 2 = 1
    simp only [h.p0,← Finset.sum_div,Finset.sum_add_distrib,h.ray,dz]
    norm_num
  · change ∑ i, x.p 1 i ^ 2 = 1
    simp only [h.p1,← Finset.sum_div,Finset.sum_sub_distrib,h.ray,dz]
    norm_num

end Sample

end Sphere.Proofs.M576Work
