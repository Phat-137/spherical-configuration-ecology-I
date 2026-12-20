import SphereWork.M715.Basis
namespace Sphere.M715
open Sphere.Tasks

def mix (α β μ : ℤ) (X Y Z : R) :=
  (((RV α).mul X).add ((RV β).mul Y)).add ((RV μ).mul Z)

theorem mix_ok {α β μ : ℤ} {X Y Z : R} {x y z : ℝ}
    (hx : X.Has x) (hy : Y.Has y) (hz : Z.Has z) :
    (mix α β μ X Y Z).Has (α*x+β*y+μ*z) :=
  (((rv_ok α).mul hx).add ((rv_ok β).mul hy)).add ((rv_ok μ).mul hz)

noncomputable def gV (a b m h k d r u v da db dm : ℝ) :=
  Gvec a b m h k d r u v da db dm (-a*da/r) (-((b+d)*db+(m-k)*dm)/u)
    (-((b-d)*db+(m+k)*dm)/v)

set_option maxHeartbeats 1600000 in
theorem gV_lin (a b m h k d r u v da db dm : ℝ) (i : Fin 12) :
    gV a b m h k d r u v da db dm i =
    da*gV a b m h k d r u v 1 0 0 i + db*gV a b m h k d r u v 0 1 0 i +
    dm*gV a b m h k d r u v 0 0 1 i := by
  fin_cases i <;> simp [gV,Gvec,div_eq_mul_inv] <;> ring

theorem moment_lin (a b m h k d da db dm : ℝ) :
    momentF a b m h k d da db dm 0 0 0 =
    da*momentF a b m h k d 1 0 0 0 0 0 + db*momentF a b m h k d 0 1 0 0 0 0 +
      dm*momentF a b m h k d 0 0 1 0 0 0 := by
  unfold momentF
  ring

theorem momentI_ok {p : Box36} {large : Bool} {x : Params}
    (hp : holds p x) (hv : viable large x) (he : 0 < (R.two.mul (initial p large).ell).lo)
    {aI bI mI : R} {da db dm : ℝ} (A : aI.Has da) (B : bI.Has db) (M : mI.Has dm) :
    (momentI p (initial p large) aI bI mI).Has
      (momentF (x 0) (x 1) (x 2) (2*x 5*((1-x 4)*x 3)) ((1-x 4)*x 3) (x 4*x 3) da db dm 0 0 0) := by
  have z := initial_ok hp hv he
  have four : (RV 4).Has 4 := by simpa using rv_ok 4
  have seven : (RV 7).Has 7 := by simpa using rv_ok 7
  have xx := (R.one_ok.add (R.two_ok.mul z.ha.square)).add (four.mul (z.hb.square.add z.hd.square))
  have yy := (R.two_ok.mul z.hh.square).add (four.mul (z.hm.square.add z.hk.square))
  have zz := (seven.sub xx).sub yy
  have K := R.one_ok.sub (hp 4)
  have xy := ((((R.two_ok.mul z.hm).mul (hp 4)).sub (z.ha.mul ((R.two_ok.mul (hp 5)).mul K))).sub ((R.two_ok.mul z.hb).mul K)).pos
  rw [max_eq_right hv.1.le] at xy
  have dx := (R.two_ok.mul (xx.sub zz)).mul ((z.ha.mul A).add ((R.two_ok.mul z.hb).mul B))
  have dy := ((four.mul (yy.sub zz)).mul z.hm).mul M
  have dz := ((hp 3).mul (R.two_ok.mul xy)).mul ((four.mul ((z.hd.mul M).sub (z.hk.mul B))).sub ((R.two_ok.mul z.hh).mul A))
  refine (show ∀ {i : R} {u v : ℝ}, i.Has u → u = v → i.Has v from fun hi eq => eq ▸ hi)
    ((dx.add dy).add dz) ?_
  unfold momentF
  ring

end Sphere.M715
