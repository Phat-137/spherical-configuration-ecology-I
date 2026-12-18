import SphereWork.M729.Boxes

namespace Sphere.Proofs.M729Work

/-!
One formula covers all 16 rows. A missing latitude is represented by
the zero axis. For a single latitude the phase is its double. The two
phase columns use opposite signs only in a difference of angles.
-/

def flip (b : Bool) (x : Nat) := if b then ng den x else x

def flat : Axis := ⟨0, 0, ⟨encode den, bias⟩, .nil⟩

structure Phase where
  turn : Spin
  x : Nat
  y : Nat
  sub : Bool

def phase (x y : Axis) (sub : Bool) : Phase :=
  ⟨x.rot.turn (if sub then y.rot.back else y.rot), x.rad, y.rad, sub⟩

def twice (x : Axis) : Phase := ⟨x.rot.turn x.rot, Nat.mul 2 x.rad, 0, false⟩

structure Slopes where
  t : Nat
  v : Nat
  w : Nat
  u : Nat
  hi : Nat
  lo : Nat

def slopes (s : Bool) (v w : Axis) (p : Phase) : Slopes :=
  let c := v.rot.c
  let d := w.rot.c
  let i := v.rot.s
  let j := w.rot.s
  let f := p.turn.c
  let g := p.turn.s
  let cc := ml den c d
  let sc := ml den i d
  let cs := ml den c j
  let ss := ml den i j
  let t0 := ml den cc f
  let t := ad den t0 (ml den (flip s i) j)
  let dv := ad den (ng den (ml den sc f)) (ml den (flip s c) j)
  let dw := ad den (ng den (ml den cs f)) (ml den (flip s i) d)
  let du := ng den (ml den cc g)
  let R := enc den v.rad
  let S := enc den w.rad
  let W := enc den (Nat.add p.x p.y)
  let a := ml den (ml den (ng den (ad den (ml den ss f) (ml den (flip s c) d))) R) S
  let b := ml den (ml den (ng den (ml den sc g)) R) W
  let e := ml den (ml den (ng den (ml den cs g)) S) W
  let cross := max (ad den a (ab den (ad den b e))) (ad den (ng den a) (ab den (sb den b e)))
  let diag1 := dn den 2 (ml den (ad den (ml den R R) (ml den S S)) (takePos den t))
  let diag2 := dn den 2 (ml den (ml den W W) (takePos den t0))
  let D := ad den (ad den R S) W
  let D2 := ml den D D
  let cubic := dn den 6 (ml den D2 D)
  let hi := dn den 2 D2
  let lo := ad den (ad den (ad den diag1 diag2) cross) cubic
  ⟨t, dv, dw, du, hi, min hi lo⟩

abbrev Pack := Nat → Nat → Nat → Nat → Seven Nat

structure Enclosure where
  low : Jet
  upper : Nat

def edgeSlack : Nat := 150000

def envelope (s : Bool) (v w : Axis) (p : Phase) (pack : Pack) : Enclosure :=
  let f := slopes s v w p
  let d := pack (ml den f.v (enc den v.rad)) (ml den f.w (enc den w.rad))
    (ml den f.u (enc den p.x)) (ml den (flip p.sub f.u) (enc den p.y))
  let low := Jet.mk (Nat.sub (Nat.add f.t bias) (Nat.add f.lo edgeSlack)) d
  ⟨low, Nat.add (Nat.add f.t f.hi) (Nat.add low.spread edgeSlack)⟩

end Sphere.Proofs.M729Work
