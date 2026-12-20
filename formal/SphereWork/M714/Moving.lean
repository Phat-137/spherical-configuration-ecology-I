import SphereWork.M714.Gradient
import SphereWork.M714.Principal

namespace Sphere.M714Work.Moving
open Sphere.Tasks Sphere.M715
set_option maxHeartbeats 2200000

def frame (p : Chart) (s : Speeds) : Frame :=
  ⟨⟨p.a.neg,p.h,s.da.neg,s.dh⟩,
   ⟨p.b.add p.d,p.m.sub p.k,s.db.add s.dd,s.dm.sub s.dk⟩,
   ⟨p.b.sub p.d,p.m.neg.sub p.k,s.db.sub s.dd,s.dm.neg.sub s.dk⟩⟩

variable {p : Chart} {s : Speeds} {a b m h k d r u w : ℝ} {v : Shift}

theorem frame_ok (hp : p.Has a b m h k d r u w) (hs : s.Has v) (ok : (frame p s).positive = true) :
    (∀ i, ((frame p s).points i).Has (oneFixed a b m h k d i)) ∧
    (∀ i, ((frame p s).speeds i).Has (velocity a b m h k d v.da v.db v.dm v.dh v.dk v.dd i)) := by
  simp only [Frame.positive,decide_eq_true_eq] at ok
  obtain ⟨aa,bb,mm,y,z,ww⟩ := hs
  have A := Jet.encloses (j := (frame p s).A) (x := -a) (y := h)
    (u := -v.da) (v := v.dh) ⟨hp.ha.neg,hp.hh,aa.neg,y⟩ ok.1
  have B := Jet.encloses (j := (frame p s).B) (x := b+d) (y := m-k)
    (u := v.db+v.dd) (v := v.dm-v.dk) ⟨hp.hb.add hp.hd,hp.hm.sub hp.hk,bb.add ww,mm.sub z⟩ ok.2.1
  have C := Jet.encloses (j := (frame p s).C) (x := b-d) (y := -m-k)
    (u := v.db-v.dd) (v := -v.dm-v.dk) ⟨hp.hb.sub hp.hd,hp.hm.neg.sub hp.hk,bb.sub ww,mm.neg.sub z⟩ ok.2.2
  constructor
  · intro i
    fin_cases i
    · exact Vec.xyz_ok M715.R.one_ok zero_ok zero_ok
    · exact A.1
    · exact A.2.1
    · exact B.1
    · exact B.2.1
    · exact C.1
    · exact C.2.1
  · intro i
    fin_cases i
    · exact Vec.xyz_ok zero_ok zero_ok zero_ok
    · exact A.2.2.1
    · exact A.2.2.2
    · exact B.2.2.1
    · exact B.2.2.2
    · exact C.2.2.1
    · exact C.2.2.2


theorem rows_ok (hp : p.Has a b m h k d r u w) (hs : s.Has v) (ok : (frame p s).positive = true) :
    ∀ i, ((frame p s).g i).Has (weights (oneFixed a b m h k d)
      (velocity a b m h k d v.da v.db v.dm v.dh v.dk v.dd) i) := by
  obtain ⟨q,y⟩ := frame_ok hp hs ok
  intro i
  have c : (factor i).Has (mult i) := by
    fin_cases i <;> first | exact M715.R.two_ok | exact M715.R.one_ok
  exact c.mul (((y _).ip (q _)).add ((q _).ip (y _)))

end Sphere.M714Work.Moving
