import SphereWork.M714.Gather
namespace Sphere.M714Work.Moving
open Sphere.Tasks Sphere.M715
set_option maxHeartbeats 2600000

def B1I (p : Chart) (T U L η : Q) : Q :=
  let B := M715.R.one.sub L
  let x := ((p.a.mul L).add (M715.R.two.mul ((p.b.mul B).sub (p.m.mul U)))).pos
  (((RV 4).mul (M715.R.one.sub η)).mul x).mul ((p.a.add p.b).add ((p.d.mul T).div p.m))

noncomputable def B1 (a b m H G L η : ℝ) :=
  4*(1-η)*(a*L+2*(b*(1-L)-m*G))*(a+b+G*H*H/m)

theorem B1_ok {z : Chart} {T U L₀ E₀ : Q} {a b m H G L r u v η : ℝ}
    (hz : z.Has a b m (L*H) ((1-L)*H) (G*H) r u v)
    (ht : T.Has H) (hu : U.Has G) (hl : L₀.Has L) (he : E₀.Has η)
    (safe : 0 < z.m.lo) (hxy : 2*m*G ≤ a*L+2*b*(1-L)) :
    (B1I z T U L₀ E₀).Has (B1 a b m H G L η) := by
  have four : (RV 4).Has 4 := by simpa using rv_ok 4
  have x := ((hz.ha.mul hl).add (M715.R.two_ok.mul ((hz.hb.mul (M715.R.one_ok.sub hl)).sub (hz.hm.mul hu)))).pos
  rw [max_eq_right (by linarith only [hxy] : 0 ≤ a*L+2*(b*(1-L)-m*G))] at x
  exact ((four.mul (M715.R.one_ok.sub he)).mul x).mul ((hz.ha.add hz.hb).add ((hz.hd.mul ht).div hz.hm safe))

theorem exact_B1 (a b m H G L : ℝ) (n : Nat) (hn : n ≠ 16) (hm : 0 < m) :
    let v := move n a b m H G
    massF a b (L*H) ((1-L)*H) v.da v.db v.dh v.dk = 0 ∧
    momentF a b m (L*H) ((1-L)*H) (G*H) v.da v.db v.dm v.dh v.dk v.dd = H*B1 a b m H G L ((n:ℝ)/2) := by
  simp only [move,hn,ite_false,massF,momentF,B1]
  constructor
  · ring
  · field_simp;ring

theorem withH {x : Params} {c : Caps} (h : 0 < x 3 → Good c x) : Good c x := by
  intro f a b m i j d cap eq hf hr hd hk hp
  subst x
  exact h hp f a b m i j d cap rfl hf hr hd hk hp
end Sphere.M714Work.Moving
