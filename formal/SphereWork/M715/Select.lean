import SphereWork.M715.WallTerms
namespace Sphere.M715

inductive Speed where
| fast (e x t : ℤ)
| diag (e x n : ℤ)
| freeze

def Speed.isDiagonal : Speed → Bool
  | .diag .. => true
  | _ => false

def Speed.valid (v : Speed) (c : Chart) (H R0 w δ : R) : Bool :=
  match v with
  | .fast .. => true
  | .diag e x n => diagonalValid c H R0 w (RV e) (RV x) ((RV n).div (RV 10))
  | .freeze => decide (0 < (pencil c H R0 w δ).det.lo)

def Speed.move (v : Speed) (c : Chart) (H R0 w δ : R) : Move :=
  match v with
  | .fast e x t => plainT c H R0 w (RV e) (RV x) (RV t)
  | .diag e x n => diagonalI c H R0 w (RV e) (RV x) ((RV n).div (RV 10))
  | .freeze => frozenMove c H R0 w δ

def Speed.terms (v : Speed) (c : Chart) (H R0 w δ : R) (sy : Bool) : Terms R :=
  let t := v.move c H R0 w δ
  let cross := match v with
    | .freeze => frozenCross c H R0 w δ
    | _ => commonCross t c H R0 w δ
  match v with
  | .freeze => if 0 < c.r.lo then wallTerms t cross c H R0 w δ sy else termsI t cross c H R0 w δ sy
  | _ => termsI t cross c H R0 w δ sy

set_option maxHeartbeats 2300000 in
theorem Speed.sound {c : Chart} {I R1 W D : R} {a b m H R0 w δ r u v : ℝ}
    {sy : Bool} (s : Speed)
    (hc : c.Has a b m (2*w*(1-R0)*H) ((1-R0)*H) (R0*H) r u v)
    (hi : I.Has H) (hr : R1.Has R0) (hw : W.Has w) (hd : D.Has δ)
    (hxy : 0 < 2*m*R0-a*(2*w*(1-R0))-2*b*(1-R0)) (safe : safeTerms c)
    (pu : 0 < u) (pv : 0 < v) (hD : 2*(m*(1-R0)-b*R0)=2*((u+v)/2)*δ)
    (hq : H*δ=(u-v)/2) (hy : 0 ≤ signed sy (2*(2*(m*(1-R0)-b*R0))))
    (ok : s.valid c I R1 W D = true) :
    ∃ B L z x e, (s.terms c I R1 W D sy).Has (termsF a b m H R0 w r u v δ B L z x e) ∧
      (s.isDiagonal = true → 0 < B1F a b m H R0 w B L z x e) := by
  cases s with
  | fast e x t =>
    have h := plainT_ok hc hi hr hw (rv_ok e) (rv_ok x) (rv_ok t) hxy safe.1.1
    exact ⟨_,_,_,_,_,termsI_ok h hi hr hw hd hc safe pu pv hD hq hy
      (commonCross_ok h hi hr hw hd hc safe.1),by simp [isDiagonal]⟩
  | diag e x n =>
    obtain ⟨h,hpos⟩ := diagonalI_ok hc hi hr hw (rv_ok e) (rv_ok x)
      ((rv_ok n).div (rv_ok 10) (by decide)) hxy safe.1.1 ok
    exact ⟨_,_,_,_,_,termsI_ok h hi hr hw hd hc safe pu pv hD hq hy
      (commonCross_ok h hi hr hw hd hc safe.1),fun _ => hpos⟩
  | freeze =>
    have ok := of_decide_eq_true (p:=0 < (pencil c I R1 W D).det.lo) ok
    obtain ⟨L,x,h,g,eqs⟩ := frozen_ok hc hi hr hw hd hxy safe.1.1 ok pu pv hq
    refine ⟨0,L,0,x,1,?_,by simp [isDiagonal]⟩
    change Terms.Has (if 0 < c.r.lo then
      wallTerms (frozenMove c I R1 W D) (frozenCross c I R1 W D) c I R1 W D sy
      else termsI (frozenMove c I R1 W D) (frozenCross c I R1 W D) c I R1 W D sy) _
    split
    · rename_i sr
      exact wallTerms_ok h hi hr hw hd hc safe pu pv hD hq hy sr hxy (eqs (hc.hr.strict sr)) g
    · exact termsI_ok h hi hr hw hd hc safe pu pv hD hq hy g

end Sphere.M715
