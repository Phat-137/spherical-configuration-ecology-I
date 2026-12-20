import SphereWork.M733.Cover

noncomputable section
namespace Sphere.M733Proof.Mid
open Sphere.Tasks

structure Triple where
  x : ℝ
  y : ℝ
  z : ℝ

structure Row where
  hh : ℝ
  hk : ℝ
  kk : ℝ
  hd : ℝ
  kd : ℝ
  dd : ℝ
  B : ℝ
  C : ℝ
  M : ℝ

def Row.atPair (w : Row) (a b v : Triple) : ℝ :=
  w.hh*(a.x*b.x) + w.hk*(a.x*b.y+a.y*b.x) + w.kk*(a.y*b.y) +
  w.hd*(a.x*b.z+a.z*b.x) + w.kd*(a.y*b.z+a.z*b.y) + w.dd*(a.z*b.z) +
  w.B*v.x + w.C*v.y + w.M*v.z

structure Rates where
  aa : Triple
  bb : Triple
  cc : Triple
  ab : Triple
  bc : Triple
  ca : Triple

def Rates.atPoint (v : Rates) (p q r : ℝ) : Triple :=
  let f := fun (g : Triple → ℝ) =>
    p^2*g v.aa + q^2*g v.bb + r^2*g v.cc + 2*(p*q*g v.ab + q*r*g v.bc + r*p*g v.ca)
  ⟨f Triple.x,f Triple.y,f Triple.z⟩

def direction (a b c : Triple) (p q r : ℝ) : Triple :=
  ⟨p*a.x+q*b.x+r*c.x,p*a.y+q*b.y+r*c.y,p*a.z+q*b.z+r*c.z⟩

structure Certified (w : Row) (a b c : Triple) (v : Rates) (x y z : ℝ) : Prop where
  aa : x*x < w.atPair a a v.aa
  bb : y*y < w.atPair b b v.bb
  cc : z*z < w.atPair c c v.cc
  ab : -(x*y)/2 < w.atPair a b v.ab
  bc : -(y*z)/2 < w.atPair b c v.bc
  ca : -(z*x)/2 < w.atPair c a v.ca

set_option maxHeartbeats 1800000 in
lemma Certified.pos {w : Row} {a b c : Triple} {v : Rates} {x y z p q r : ℝ}
    (ok : Certified w a b c v x y z) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (ht : 0 < p+q+r) :
    0 < w.atPair (direction a b c p q r) (direction a b c p q r) (v.atPoint p q r) := by
  have e := triangle_pos hp hq hr ht ok.aa ok.bb ok.cc ok.ab ok.bc ok.ca
  convert e using 1
  simp only [Row.atPair,direction,Rates.atPoint]
  ring

def Triple.vec (a : Triple) : Vec3 := ![a.x,a.y,a.z]
def fits (p : Pose) (w : Row) (v : Triple) :=
  0 < w.atPair ⟨p.h,p.k,p.d⟩ ⟨p.h,p.k,p.d⟩ v

lemma velocity {p : Pose} {a b c : Triple} {v : Rates} {x y z : ℝ} {rows : List Row}
    (ok : ∀ w ∈ rows, Certified w a b c v x y z)
    (link : ∀ u : Triple, (∀ w ∈ rows, fits p w u) → Test ⟨p,u.x,u.y,u.z⟩ 23) :
    Sector ![p.h,p.k,p.d] a.vec b.vec c.vec (Pass p) := by
  intro i j k hi hj hk ht he
  have eq : direction a b c i j k = ⟨p.h,p.k,p.d⟩ := by
    have e0 := he 0
    have e1 := he 1
    have e2 := he 2
    simp [Triple.vec] at e0 e1 e2
    simp [direction,e0,e1,e2]
  let u := v.atPoint i j k
  refine ⟨u.x,u.y,u.z,23,link u ?_⟩
  intro w hw
  have h := (ok w hw).pos hi hj hk ht
  rw [eq] at h
  exact h

#print axioms velocity
end Sphere.M733Proof.Mid
