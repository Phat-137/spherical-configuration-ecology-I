import SphereWork.M715.Combine
import SphereWork.M715.Sides

namespace Sphere.M715
open Sphere.Tasks
open scoped RealInnerProductSpace

structure Vec where
  x : R
  y : R
  z : R

namespace Vec
def Has (q : Vec) (v : E) := q.x.Has (v 0) ∧ q.y.Has (v 1) ∧ q.z.Has (v 2)

theorem xyz_ok {a b c : R} {x y z : ℝ} (h : a.Has x) (i : b.Has y) (j : c.Has z) :
    Has ⟨a,b,c⟩ (xyz x y z) := ⟨h,i,j⟩

def ip (p q : Vec) := ((p.x.mul q.x).add (p.y.mul q.y)).add (p.z.mul q.z)

theorem Has.ip {p q : Vec} {x y : E} (a : p.Has x) (b : q.Has y) :
    (p.ip q).Has ⟪x,y⟫ := by
  have e : ⟪x,y⟫ = x 0*y 0+x 1*y 1+x 2*y 2 := by
    rw [PiLp.inner_apply,Fin.sum_univ_three]
    simp [RCLike.inner_apply,conj_trivial,mul_comm]
  rw [e]
  exact ((a.1.mul b.1).add (a.2.1.mul b.2.1)).add (a.2.2.mul b.2.2)
end Vec

def zero : R := ⟨0,0⟩
theorem zero_ok : zero.Has 0 := by simp [zero,R.Has]

structure Jet where
  x : R
  y : R
  dx : R
  dy : R

namespace Jet

def r (j : Jet) := ((R.one.sub j.x.square).sub j.y.square).rootPos
def dr (j : Jet) := ((j.x.mul j.dx).add (j.y.mul j.dy)).neg.div j.r
def up (j : Jet) : Vec := ⟨j.x,j.y,j.r⟩
def down (j : Jet) : Vec := ⟨j.x,j.y,j.r.neg⟩
def du (j : Jet) : Vec := ⟨j.dx,j.dy,j.dr⟩
def dd (j : Jet) : Vec := ⟨j.dx,j.dy,j.dr.neg⟩
def Has (j : Jet) (x y u v : ℝ) := j.x.Has x ∧ j.y.Has y ∧ j.dx.Has u ∧ j.dy.Has v

theorem encloses {j : Jet} {x y u v : ℝ} (h : j.Has x y u v) (hp : 0 < j.r.lo) :
    j.up.Has (pairPoint x y) ∧ j.down.Has (pairBack x y) ∧
      j.du.Has (upperV x y u v) ∧ j.dd.Has (lowerV x y u v) := by
  obtain ⟨a,b,c,d⟩ := h
  have hr := ((R.one_ok.sub a.square).sub b.square).rootPos
  have dr := ((a.mul c).add (b.mul d)).neg.div hr hp
  exact ⟨Vec.xyz_ok a b hr, Vec.xyz_ok a b hr.neg,Vec.xyz_ok c d dr,Vec.xyz_ok c d dr.neg⟩

end Jet

structure Speeds where
  da : R
  db : R
  dm : R
  dh : R
  dk : R
  dd : R

def Speeds.Has (s : Speeds) (v : Shift) : Prop :=
  s.da.Has v.da ∧ s.db.Has v.db ∧ s.dm.Has v.dm ∧
  s.dh.Has v.dh ∧ s.dk.Has v.dk ∧ s.dd.Has v.dd

structure Frame where
  A : Jet
  B : Jet
  C : Jet

def frame (p : Box36) (s : Speeds) : Frame :=
  let k := (R.one.sub (p 4)).mul (p 3)
  let d := (p 4).mul (p 3)
  let h := (R.two.mul (p 5)).mul k
  ⟨⟨(p 0).neg,h,s.da.neg,s.dh⟩,
   ⟨(p 1).add d,(p 2).sub k,s.db.add s.dd,s.dm.sub s.dk⟩,
   ⟨(p 1).sub d,(p 2).neg.sub k,s.db.sub s.dd,s.dm.neg.sub s.dk⟩⟩

def Frame.positive (f : Frame) := decide (0 < f.A.r.lo ∧ 0 < f.B.r.lo ∧ 0 < f.C.r.lo)
def Frame.points (f : Frame) : Fin 7 → Vec :=
  ![⟨R.one,zero,zero⟩,f.A.up,f.A.down,f.B.up,f.B.down,f.C.up,f.C.down]
def Frame.speeds (f : Frame) : Fin 7 → Vec :=
  ![⟨zero,zero,zero⟩,f.A.du,f.A.dd,f.B.du,f.B.dd,f.C.du,f.C.dd]

theorem frame_ok {p : Box36} {s : Speeds} {x : Params} {v : Shift}
    (hp : holds p x) (hs : s.Has v) (ok : (frame p s).positive = true) :
    (∀ i, ((frame p s).points i).Has (point x i)) ∧
    (∀ i, ((frame p s).speeds i).Has (variation x v i)) := by
  simp only [Frame.positive,decide_eq_true_eq] at ok
  obtain ⟨a,b,m,y,z,w⟩ := hs
  have k := (R.one_ok.sub (hp 4)).mul (hp 3)
  have d := (hp 4).mul (hp 3)
  have h := (R.two_ok.mul (hp 5)).mul k
  have A := Jet.encloses (j := (frame p s).A) (x := -(x 0)) (y := 2*x 5*((1-x 4)*x 3))
    (u := -v.da) (v := v.dh) ⟨(hp 0).neg,h,a.neg,y⟩ ok.1
  have B := Jet.encloses (j := (frame p s).B) (x := x 1+x 4*x 3) (y := x 2-(1-x 4)*x 3)
    (u := v.db+v.dd) (v := v.dm-v.dk) ⟨(hp 1).add d,(hp 2).sub k,b.add w,m.sub z⟩ ok.2.1
  have C := Jet.encloses (j := (frame p s).C) (x := x 1-x 4*x 3) (y := -(x 2)-(1-x 4)*x 3)
    (u := v.db-v.dd) (v := -v.dm-v.dk) ⟨(hp 1).sub d,(hp 2).neg.sub k,b.sub w,m.neg.sub z⟩ ok.2.2
  constructor
  · intro i
    fin_cases i
    · exact Vec.xyz_ok R.one_ok zero_ok zero_ok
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

def Frame.t (f : Frame) (i : Fin 12) :=
  (f.points (edges i).1).ip (f.points (edges i).2)
def factor : Fin 12 → R :=
  ![R.two,R.two,R.two,R.one,R.one,R.one,R.two,R.two,R.two,R.two,R.two,R.two]
def Frame.g (f : Frame) (i : Fin 12) :=
  (factor i).mul (((f.speeds (edges i).1).ip (f.points (edges i).2)).add
    ((f.points (edges i).1).ip (f.speeds (edges i).2)))

theorem rows_ok {p : Box36} {s : Speeds} {x : Params} {v : Shift}
    (hp : holds p x) (hs : s.Has v) (ok : (frame p s).positive = true) :
    (∀ i, ((frame p s).t i).Has (knots (point x) i)) ∧
    (∀ i, ((frame p s).g i).Has (weights (point x) (variation x v) i)) := by
  obtain ⟨q,r⟩ := frame_ok hp hs ok
  refine ⟨fun i => (q _).ip (q _),fun i => ?_⟩
  have a : (factor i).Has (mult i) := by
    fin_cases i <;> first | exact R.two_ok | exact R.one_ok
  exact a.mul (((r _).ip (q _)).add ((q _).ip (r _)))

end Sphere.M715

