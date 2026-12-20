import SphereWork.M714.Torque
import SphereWork.M714.Leaves
namespace Sphere.M714Work
open Sphere.Tasks Variation
set_option maxHeartbeats 1600000

def check5 (l u : Grid) (code : Nat) (_large : Bool) : Bool :=
  decide (code = 5 ∧ (∀ i, 0 ≤ l i) ∧ u 5 ≤ 33554432 ∧
    u 0*(33554432-l 5) ≤ l 5*l 1 ∧ u 1*u 4 ≤ l 2*(33554432-u 5) ∧
    2*(u 2*(33554432-l 5)-l 1*l 4) ≤ l 5*l 2-u 0*u 4)

theorem check5_sound {l u : Grid} {code : Nat} {large : Bool}
    (bal : M711) (ok : check5 l u code large = true) {x : Params} (hx : x ∈ domain l u) :
    Good (if large then capsB else capsA) x := by
  simp only [check5, decide_eq_true_eq] at ok
  obtain ⟨_,nn,one,p,q,z⟩ := ok
  have nn' : ∀ i, 0 ≤ decode l i := fun i => div_nonneg (by exact_mod_cast nn i) (by norm_num)
  have one' : decode u 5 ≤ 1 := by
    unfold decode
    rw [div_le_iff₀ (by norm_num),one_mul]
    exact_mod_cast one
  have p' : decode u 0*(1-decode l 5) ≤ decode l 5*decode l 1 := by
    have h : (u 0:ℝ)*(33554432-l 5) ≤ (l 5:ℝ)*l 1 := by exact_mod_cast p
    unfold decode;linarith only [h]
  have q' : decode u 1*decode u 4 ≤ decode l 2*(1-decode u 5) := by
    have h : (u 1:ℝ)*u 4 ≤ (l 2:ℝ)*(33554432-u 5) := by exact_mod_cast q
    unfold decode;linarith only [h]
  have z' : 2*(decode u 2*(1-decode l 5)-decode l 1*decode l 4) ≤
      decode l 5*decode l 2-decode u 0*decode u 4 := by
    have h : 2*((u 2:ℝ)*(33554432-l 5)-(l 1:ℝ)*l 4) ≤ (l 5:ℝ)*l 2-(u 0:ℝ)*u 4 := by exact_mod_cast z
    unfold decode;linarith only [h]
  obtain ⟨lo,hi⟩ := hx
  have xn := fun i => (nn' i).trans (lo i)
  have un := fun i => (xn i).trans (hi i)
  have bx := sub_nonneg.mpr ((hi 5).trans one')
  have P := (mul_le_mul (hi 0) (sub_le_sub_left (lo 5) 1) bx (un 0)).trans
    (p'.trans (mul_le_mul (lo 5) (lo 1) (nn' 1) (xn 5)))
  have Q := (mul_le_mul (hi 1) (hi 4) (xn 4) (un 1)).trans
    (q'.trans (mul_le_mul (lo 2) (sub_le_sub_left (hi 5) 1) (sub_nonneg.mpr one') (xn 2)))
  have Z : 2*(x 2*(1-x 5)-x 1*x 4) ≤ x 5*x 2-x 0*x 4 := by
    linarith only [z',mul_le_mul (hi 2) (sub_le_sub_left (lo 5) 1) bx (un 2),
      mul_le_mul (lo 1) (lo 4) (nn' 4) (xn 1),mul_le_mul (lo 5) (lo 2) (nn' 2) (xn 5),
      mul_le_mul (hi 0) (hi 4) (xn 4) (un 0)]
  by_cases hf : Feasible (if large then capsB else capsA) x
  · apply turnLeaf_sound bal
    refine ⟨P,Q,?_⟩
    let s := chart713 (x 0) (x 1) (x 2) (x 5*x 3) ((1-x 5)*x 3) (x 4*x 3)
    have hu : 1/2 ≤ s.u := by
      apply Real.le_sqrt_of_sq_le
      cases large <;> norm_num [Feasible,capsA,capsB,Bounds] at hf <;> linarith only [hf.1.2.2.2.2.2.2.2.1]
    have hv : 1/2 ≤ s.v := by
      apply Real.le_sqrt_of_sq_le
      rw [show -x 2-(1-x 5)*x 3 = -(x 2+(1-x 5)*x 3) by ring,neg_sq]
      cases large <;> norm_num [Feasible,capsA,capsB,Bounds] at hf <;> linarith only [hf.1.2.2.2.2.2.2.2.2.1]
    have hr : s.r ≤ 1 := by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨by norm_num,by nlinarith [sq_nonneg (-x 0),sq_nonneg (x 5*x 3)]⟩
    change 2*s.r*(x 2*(1-x 5)-x 1*x 4) ≤ (x 5*x 2-x 0*x 4)*(s.u+s.v)
    linarith only [Z,mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr Q),
      mul_le_mul_of_nonneg_left (show 1 ≤ s.u+s.v by linarith only [hu,hv])
        (show 0 ≤ x 5*x 2-x 0*x 4 by linarith only [Q,Z])]
  · exact geometric hf
end Sphere.M714Work
