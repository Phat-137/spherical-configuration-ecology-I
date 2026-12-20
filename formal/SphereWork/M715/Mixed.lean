import SphereWork.M715.Mix
namespace Sphere.M715
open Sphere.Tasks

def mixedOK (p : Box36) (large : Bool) (α β μ : ℤ) (r : Raw) :=
  let z := initial p large
  let q := q4I p z
  let g := fun i => mix α β μ (z.basis q R.one zero zero i) (z.basis q zero R.one zero i)
    (z.basis q zero zero R.one i)
  let m := mix α β μ (momentI p z R.one zero zero) (momentI p z zero R.one zero)
    (momentI p z zero zero R.one)
  decide (0 < (R.two.mul z.ell).lo ∧ z.safe) &&
    below g z.t (massI z (RV α) (RV β)) m r

set_option maxHeartbeats 2000000 in
theorem mixedOK_sound {p : Box36} {large : Bool} {α β μ : ℤ} {r : Raw} {x : Params}
    (hp : holds p x) (hv : viable large x) (ok : mixedOK p large α β μ r = true) :
    AngularBounds x ⟨α,β,μ,0,0,0⟩ r := by
  simp only [mixedOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  have z := initial_ok hp hv ok.1.1
  have q := q4I_ok hp hv ok.1.1
  have four : (RV 4).Has 4 := by simpa using rv_ok 4
  let a := x 0
  let b := x 1
  let m := x 2
  let k := (1-x 4)*x 3
  let d := x 4*x 3
  let h := 2*x 5*k
  obtain ⟨pr,pu,pv⟩ := radii_ok hv
  obtain ⟨s,t⟩ := mass_moment a b m h k d α β μ 0 0 0 (by rw [neg_sq]; exact pr) pu
    (by rw [show (-m-k)^2=(m+k)^2 by ring]; exact pv)
  refine below_ok ?_ ?_ ?_ ?_ ok.2
  · intro i
    simp only [point,variation]
    rw [weights_vec a b m h k d α β μ pr pu pv]
    change R.Has _ (gV a b m h k d (F a h) (F (b+d) (m-k)) (F (b-d) (m+k)) α β μ i)
    rw [gV_lin]
    exact mix_ok (z.basis ok.1.2 q R.one_ok zero_ok zero_ok i)
      (z.basis ok.1.2 q zero_ok R.one_ok zero_ok i) (z.basis ok.1.2 q zero_ok zero_ok R.one_ok i)
  · intro i
    unfold point
    rw [knots_vec a b m h k d pr pu pv]
    exact z.t i
  · simp only [point,variation]
    rw [s]
    simp only [massF,mul_zero,sub_zero,add_zero]
    exact ((R.one_ok.sub (R.two_ok.mul z.ha)).add (four.mul z.hb)).mul
      ((four.mul (rv_ok β)).sub (R.two_ok.mul (rv_ok α)))
  · simp only [point,variation]
    rw [t,moment_lin]
    exact mix_ok (momentI_ok hp hv ok.1.1 R.one_ok zero_ok zero_ok)
      (momentI_ok hp hv ok.1.1 zero_ok R.one_ok zero_ok)
      (momentI_ok hp hv ok.1.1 zero_ok zero_ok R.one_ok)

end Sphere.M715
