import SphereWork.M712.Twelve
namespace Sphere.M712Bridge.Fx
open Sphere.Tasks Real

structure Polar where
  c : R
  s : R
  l : R
  v : R

def Polar.cart (q : Polar) : Coord := ⟨mul q.c q.l,mul q.c q.v,q.s⟩
def Polar.Good (q : Polar) (α β : ℝ) : Prop :=
  Fits q.c (cos α) ∧ Fits q.s (sin α) ∧ Fits q.l (cos β) ∧ Fits q.v (sin β)

theorem projected {q : Polar} {α β x y : ℝ} (h : q.Good α β)
    (hα : 0 ≤ sin α) (hx : x = cos α * cos β) (hy : y = cos α * sin β) :
    Projects q.cart x y := by
  rw [hx,hy]
  refine ⟨h.1.mul h.2.2.1,h.1.mul h.2.2.2,?_⟩
  have e : 1-(cos α*cos β)^2-(cos α*sin β)^2 = sin α^2 := by
    linarith only [sin_sq_add_cos_sq α,congrArg (fun z : ℝ => cos α^2*z) (sin_sq_add_cos_sq β)]
  rw [e,sqrt_sq hα]
  exact h.2.1

def polarRow (u v w : Polar) := twelve u.cart v.cart w.cart

theorem polar_valid {a b m h k d : ℝ} {p : Fin 6 → ℝ} {u v w : Polar}
    (hc : chart p a b m h k d) (hr : contains initial p)
    (hu : u.Good (angle p 0) (π-angle p 3))
    (hv : v.Good (angle p 1) (angle p 4))
    (hw : w.Good (angle p 2) (-angle p 5)) :
    Valid (polarRow u v w) a b m h k d := by
  have s (i : Fin 6) : 0 ≤ sin (angle p i) := by
    have hx : 0 ≤ p i ∧ p i ≤ unit := by
      have H := hr i
      fin_cases i <;> norm_num [initial,unit] at H ⊢ <;> constructor <;> linarith
    apply sin_nonneg_of_nonneg_of_le_pi
    · exact mul_nonneg pi_pos.le (div_nonneg hx.1 pos.le)
    · exact mul_le_of_le_one_right pi_pos.le ((div_le_one pos).mpr hx.2)
  obtain ⟨_,_,e0,e1,e2,e3,e4,e5⟩ := hc
  exact valid_twelve (projected hu (s 0) (by rw [cos_pi_sub,mul_neg,e0]) (by rw [sin_pi_sub,e1]))
    (projected hv (s 1) e2 e3) (projected hw (s 2) (by rw [cos_neg,e4]) (by rw [sin_neg,mul_neg,e5]))

def test (tag : ℕ) (u v w : Polar) : Bool :=
  let r := polarRow u v w
  match tag with
  | 3 => tag3 r
  | 4 => tag4 r
  | 5 => tag5 r
  | _ => false

theorem test_ok {a b m h k d : ℝ} {p : Fin 6 → ℝ} {u v w : Polar} {B : Box}
    (hc : chart p a b m h k d) (hr : contains initial p)
    (hu : u.Good (angle p 0) (π-angle p 3))
    (hv : v.Good (angle p 1) (angle p 4))
    (hw : w.Good (angle p 2) (-angle p 5))
    (tag : ℕ) (ok : test tag u v w = true) : Leaf a b m h k d B := by
  have h := polar_valid hc hr hu hv hw
  unfold test at ok
  dsimp only at ok
  split at ok
  · exact leaf3 h ok
  · exact leaf4 h ok
  · exact leaf5 h ok
  · contradiction
end Sphere.M712Bridge.Fx

