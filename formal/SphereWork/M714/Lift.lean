import SphereWork.M714.Centre
import SphereWork.M714.Direction
import SphereWork.M715.Pure

namespace Sphere.M714Work
set_option maxHeartbeats 1500000

def R.lift (a : R) : M715.R := ⟨2048*a.lo,2048*a.hi⟩
theorem R.Has.lift {a : R} {x : ℝ} (h : a.Has x) : a.lift.Has x := by
  simp only [Has,M715.R.Has,R.lift,Int.cast_mul,Int.cast_ofNat] at *
  constructor <;> linarith

def toChart (c : Fin 6 → R) (e : Enclosure) : M715.Chart :=
  let q := (c 3).mul (delta c (mean c e))
  let w := (e.h.mul (c 2)).sub ((c 0).mul e.d)
  let y := e.r2.sqrt.mul q
  ⟨(c 0).lift,(c 1).lift,(c 2).lift,e.h.lift,e.k.lift,e.d.lift,
   e.r2.sqrt.lift,e.u2.sqrt.lift,e.v2.sqrt.lift,q.lift,(mean c e).lift,
   (w.add y).lift,(w.sub y).lift⟩

theorem toChart_ok {c : Fin 6 → R} {e : Enclosure} {x : Params} {r u v : ℝ}
    (d : Data c e x r u v) (p : 0 < (rough e).lo) (pm : 0 < (mean c e).lo) :
    (toChart c e).Has (x 0) (x 1) (x 2) (x 5*x 3) ((1-x 5)*x 3) (x 4*x 3) r u v := by
  have ht := d.mean_ok p
  have hq := (d.cx 3).mul (delta_ok d.cx d.hb pm ht)
  rw [(height_identities d.up d.vp d.usq d.vsq).1] at hq
  have w := (d.he.1.mul (d.cx 2)).sub ((d.cx 0).mul d.he.2.2.1)
  have y := d.rr.mul hq
  exact ⟨(d.cx 0).lift,(d.cx 1).lift,(d.cx 2).lift,d.he.1.lift,d.he.2.1.lift,d.he.2.2.1.lift,
    d.rr.lift,d.uu.lift,d.vv.lift,hq.lift,ht.lift,(w.add y).lift,(w.sub y).lift⟩
end Sphere.M714Work
