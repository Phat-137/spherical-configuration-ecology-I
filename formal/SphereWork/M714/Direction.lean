import SphereWork.M715.Twelve
import SphereWork.M714.Reduction
namespace Sphere.M714Work
open Sphere.Tasks Sphere.SevenSlope
set_option maxHeartbeats 1600000

/-- The reader tests every positive individual jump. At a repeated abscissa
a positive total jump necessarily includes one such term. -/
theorem knots_of_terms {b t : Fin 12 → ℝ}
    (h : ∀ i, 0 < b i →
      0 ≤ truncPower b t 1 (t i) ∨
      0 ≤ (∑ j, b j*(t j-t i)) + truncPower b (-t) 1 (-t i)) :
    Breaks b t := by
  intro i _ pos
  by_contra bad
  apply pos.not_ge
  apply Finset.sum_nonpos
  intro j hj
  apply le_of_not_gt
  intro p
  have e := (Finset.mem_filter.mp hj).2
  apply bad
  simpa only [e] using h j p

theorem ready_good {x : Params} {large : Bool} (old : M404)
    (ok : M715.Ready (x 0) (x 1) (x 2) (x 5*x 3) ((1-x 5)*x 3) (x 4*x 3)) :
    Good (if large then capsB else capsA) x := by
  intro f a b m h k d cap eq hf hr _ _ hH _ _ _ _ crit
  subst x
  change M715.Ready a b m (h/(h+k)*(h+k)) ((1-h/(h+k))*(h+k)) (d/(h+k)*(h+k)) at ok
  rw [sub_mul,one_mul,div_mul_cancel₀ _ hH.ne',div_mul_cancel₀ _ hH.ne',add_sub_cancel_left] at ok
  obtain ⟨da,db,dm,dh,dk,dd,hm,hs,hb⟩ := ok
  have heights : 0 < 1-a^2-h^2 ∧ 0 < 1-(b+d)^2-(m-k)^2 ∧ 0 < 1-(b-d)^2-(m+k)^2 := by
    cases large <;> simp only [Bool.false_eq_true,ite_false,ite_true,capsA,capsB,Bounds] at cap <;>
      obtain ⟨_,_,_,_,_,_,r,u,v,_⟩ := cap <;> exact ⟨by linarith,by linarith,by linarith⟩
  have direction := M715.direction_of_twelve old hr.1 (M715.twins _ _ _ _ _ _)
    (M715.twinV _ _ _ _ _ _ da db dm dh dk dd)
    (M715.tangentV heights.1 heights.2.1 heights.2.2 _ _ _ _ _ _) hm hs hb
  obtain ⟨σ,hp,st⟩ := crit
  obtain ⟨γ,r,he,hg,hv,pos,der⟩ := M715.wins_of_direction hr.1 direction f hf σ hp
  exact pos.ne' (der.unique (st γ he hg hv))

/-- The gradient codes used by the reader for varying a,b,m. -/
noncomputable def gradient (code : Nat) : ℝ × ℝ × ℝ :=
  match code with
  | 10 => (0,0,-1)
  | 11 => (0,1,0)
  | 12 => (0,1,-1)
  | 13 => (1,0,0)
  | 14 => (2,1,0)
  | 15 => (2,1,-1)
  | _ => (0,0,0)

def jumps (X W : Points 7) : Prop :=
  let b := M715.weights X W
  let t := M715.knots X
  0 ≤ ∑ j, b j ∧ 0 < ∑ j, b j*(1+t j) ∧ ∀ i, 0 < b i →
      0 ≤ truncPower b t 1 (t i) ∨
      0 ≤ (∑ j, b j*(t j-t i)) + truncPower b (-t) 1 (-t i)

theorem gradient_good {x : Params} {large : Bool} {code : Nat} (old : M404)
    (ok : let h := x 5*x 3
          let k := (1-x 5)*x 3
          let d := x 4*x 3
          let v := gradient code
          jumps (oneFixed (x 0) (x 1) (x 2) h k d)
            (M715.velocity (x 0) (x 1) (x 2) h k d v.1 v.2.1 v.2.2 0 0 0)) :
    Good (if large then capsB else capsA) x := by
  apply ready_good old
  let v := gradient code
  exact ⟨v.1,v.2.1,v.2.2,0,0,0,ok.1,ok.2.1,knots_of_terms ok.2.2⟩
end Sphere.M714Work
