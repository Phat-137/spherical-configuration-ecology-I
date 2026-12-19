import SphereWork.M715.PackI
namespace Sphere.M715

set_option maxHeartbeats 900000 in
theorem adjustment (U J H C ell δ u v : ℝ)
    (hu : 0 < u) (hv : 0 < v) (he : 0 < ell) (hc : C = 2*ell*δ)
    (hr : u*v = ell^2-H^2*δ^2) :
    let s := 2*(ell*mean1 U J ell δ u v-δ*diff1 U J H ell δ u v)
    s = (U*(ell^2+H^2*δ^2)-J*C)/(u*v) ∧
    U-s = C*(J-U*H^2*C/(2*ell^2))/(u*v) := by
  subst C
  unfold mean1 diff1
  constructor
  · field_simp; ring
  · field_simp
    linear_combination U*hr

def adjI (U J H C ell δ u v : R) : R :=
  (C.mul (J.sub ((((U.mul H.square).mul C).div (R.two.mul ell.square))))).div (u.mul v)

def firstI (U J H C ell δ u v : R) : R :=
  ((U.mul (ell.square.add (H.square.mul δ.square))).sub (J.mul C)).div (u.mul v)

theorem adjI_ok {U J H C ell δ u v : R} {U' J' H' C' ell' δ' u' v' : ℝ}
    (hU : U.Has U') (hJ : J.Has J') (hH : H.Has H') (hC : C.Has C') (he : ell.Has ell')
    (hd : δ.Has δ') (hu : u.Has u') (hv : v.Has v') (pu : 0 < u') (pv : 0 < v')
    (pe : 0 < ell') (hc : C' = 2*ell'*δ') (hr : u'*v' = ell'^2-H'^2*δ'^2)
    (safe : 0 < (u.mul v).lo ∧ 0 < (R.two.mul ell.square).lo) :
    let s := 2*(ell'*mean1 U' J' ell' δ' u' v'-δ'*diff1 U' J' H' ell' δ' u' v')
    (firstI U J H C ell δ u v).Has s ∧ (adjI U J H C ell δ u v).Has (U'-s) := by
  obtain ⟨a,b⟩ := adjustment U' J' H' C' ell' δ' u' v' pu pv pe hc hr
  constructor
  · rw [a]
    exact ((hU.mul (he.square.add (hH.square.mul hd.square))).sub (hJ.mul hC)).div (hu.mul hv) safe.1
  · rw [b]
    exact (hC.mul (hJ.sub (((hU.mul hH.square).mul hC).div (R.two_ok.mul he.square) safe.2))).div (hu.mul hv) safe.1

end Sphere.M715
