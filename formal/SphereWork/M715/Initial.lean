import SphereWork.M715.Chart
namespace Sphere.M715

def liftMin (t : R) (q : ℤ) : R := ⟨max t.lo (q*R.S/1000),t.hi⟩
theorem liftMin_ok {t : R} {x : ℝ} (h : t.Has x) {q : ℤ} (hq : (q:ℝ)/1000 ≤ x) :
    (liftMin t q).Has x := by
  have e : ((q*R.S/1000 : ℤ):ℝ)*1000 ≤ (q:ℝ)*68719476736 := by
    unfold R.S; exact_mod_cast Int.ediv_mul_le (q*68719476736) (by decide : (1000:ℤ) ≠ 0)
  refine ⟨?_,h.2⟩
  simp only [liftMin,Int.cast_max]
  exact max_le h.1 (by linarith)

def initial (p : Box36) (large : Bool) : Chart :=
  let a := p 0
  let b := p 1
  let m := p 2
  let H := p 3
  let L := p 4
  let K := R.one.sub L
  let A := (R.two.mul (p 5)).mul K
  let k := K.mul H
  let d := L.mul H
  let h := A.mul H
  let r := (liftMin ((R.one.sub a.square).sub h.square) (if large then 240 else 350)).rootPos
  let u := (liftMin ((R.one.sub (b.add d).square).sub (m.sub k).square) (if large then 290 else 350)).rootPos
  let v := (liftMin ((R.one.sub (b.sub d).square).sub (m.add k).square) (if large then 290 else 350)).rootPos
  let ell := (u.add v).div R.two
  let C := R.two.mul ((m.mul K).sub (b.mul L))
  let delta := C.div (R.two.mul ell)
  let pc := ((m.mul A).sub (a.mul L)).add (r.mul delta)
  let nc := ((m.mul A).sub (a.mul L)).sub (r.mul delta)
  ⟨a,b,m,h,k,d,r,u,v,H.mul delta,ell,H.mul pc,H.mul nc⟩

def radii (x : Params) :=
  let k := (1-x 4)*x 3
  let d := x 4*x 3
  let h := 2*x 5*k
  0 < 1-(x 0)^2-h^2 ∧ 0 < 1-(x 1+d)^2-(x 2-k)^2 ∧ 0 < 1-(x 1-d)^2-(x 2+k)^2

theorem min2 {x : Params} {large : Bool} (hv : viable large x) :
    let k := (1-x 4)*x 3
    let d := x 4*x 3
    let h := 2*x 5*k
    ((if large then 240 else 350 : ℤ):ℝ)/1000 ≤ 1-(x 0)^2-h^2 ∧
    ((if large then 290 else 350 : ℤ):ℝ)/1000 ≤ 1-(x 1+d)^2-(x 2-k)^2 ∧
    ((if large then 290 else 350 : ℤ):ℝ)/1000 ≤ 1-(x 1-d)^2-(x 2+k)^2 := by
  cases large <;> simp only [viable,Bool.false_eq_true,ite_false,ite_true,Int.cast_ofNat] at hv ⊢ <;>
    obtain ⟨_,hf,_⟩ := hv <;>
    exact ⟨by linarith only [hf.2.1],by linarith only [hf.2.2.1],by linarith only [hf.2.2.2.1]⟩

theorem radii_ok {x : Params} {large : Bool} (hv : viable large x) : radii x := by
  obtain ⟨r,u,v⟩ := min2 hv
  cases large <;> norm_num [radii] at r u v ⊢ <;>
    exact ⟨by linarith,by linarith,by linarith⟩

set_option maxHeartbeats 2000000 in
theorem initial_ok {x : Params} {large : Bool} {p : Box36}
    (hp : holds p x) (hv : viable large x)
    (he : 0 < (R.two.mul (initial p large).ell).lo) :
    let k := (1-x 4)*x 3
    let d := x 4*x 3
    let h := 2*x 5*k
    (initial p large).Has (x 0) (x 1) (x 2) h k d
      (F (x 0) h) (F (x 1+d) (x 2-k)) (F (x 1-d) (x 2+k)) := by
  let k := (1-x 4)*x 3
  let d := x 4*x 3
  let h := 2*x 5*k
  let u := F (x 1+d) (x 2-k)
  let v := F (x 1-d) (x 2+k)
  let r := F (x 0) h
  have K := R.one_ok.sub (hp 4)
  have A := (R.two_ok.mul (hp 5)).mul K
  have hk := K.mul (hp 3)
  have hd := (hp 4).mul (hp 3)
  have hh := A.mul (hp 3)
  rw [mul_assoc (2*x 5) (1-x 4) (x 3)] at hh
  obtain ⟨mr,mu,mv⟩ := min2 hv
  have hr := (liftMin_ok ((R.one_ok.sub (hp 0).square).sub hh.square) mr).rootPos
  have hu := (liftMin_ok ((R.one_ok.sub ((hp 1).add hd).square).sub ((hp 2).sub hk).square) mu).rootPos
  have hz := (liftMin_ok ((R.one_ok.sub ((hp 1).sub hd).square).sub ((hp 2).add hk).square) mv).rootPos
  have ell := (hu.add hz).div R.two_ok (by decide)
  have C := R.two_ok.mul (((hp 2).mul K).sub ((hp 1).mul (hp 4)))
  have delta := C.div (R.two_ok.mul ell) he
  let y := 2*(x 2*(1-x 4)-x 1*x 4)/(2*((u+v)/2))
  have e : x 3*y = (u-v)/2 := by
    obtain ⟨_,pu,pv⟩ := radii_ok hv
    have pos : 0 < u+v := add_pos (Real.sqrt_pos.mpr pu) (Real.sqrt_pos.mpr pv)
    have su : u^2 = 1-(x 1+d)^2-(x 2-k)^2 := Real.sq_sqrt pu.le
    have sv : v^2 = 1-(x 1-d)^2-(x 2+k)^2 := Real.sq_sqrt pv.le
    unfold y
    rw [show 2*((u+v)/2) = u+v by ring,← mul_div_assoc,div_eq_iff pos.ne']
    unfold k d at su sv
    linarith only [su,sv]
  refine ⟨hp 0,hp 1,hp 2,hh,hk,hd,hr,hu,hz,?_,ell,?_,?_⟩
  · change R.Has _ ((u-v)/2)
    rw [← e]
    exact (hp 3).mul delta
  · change R.Has _ (h*x 2-x 0*d+r*((u-v)/2))
    rw [← e,show h*x 2-x 0*d+r*(x 3*y) = x 3*(x 2*(2*x 5*(1-x 4))-x 0*x 4+r*y) by unfold h k d; ring]
    exact (hp 3).mul ((((hp 2).mul A).sub ((hp 0).mul (hp 4))).add (hr.mul delta))
  · change R.Has _ (h*x 2-x 0*d-r*((u-v)/2))
    rw [← e,show h*x 2-x 0*d-r*(x 3*y) = x 3*(x 2*(2*x 5*(1-x 4))-x 0*x 4-r*y) by unfold h k d; ring]
    exact (hp 3).mul ((((hp 2).mul A).sub ((hp 0).mul (hp 4))).sub (hr.mul delta))

end Sphere.M715
