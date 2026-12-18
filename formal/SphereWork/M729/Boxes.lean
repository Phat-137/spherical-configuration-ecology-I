import SphereWork.M729.Rotations

namespace Sphere.Proofs.M729Work

/-!
The radius halves at each level. The ladder stores one certified rotation
per possible radius, common to every axis having the same initial width.
-/

inductive Ladder where
  | nil
  | row (v : Spin) (tail : Ladder)

def Ladder.verify : Ladder → Nat → Nat → Bool
  | .nil, _, _ => true
  | .row v tail, r, e =>
    let w := Nat.div r 2
    Nat.beq (Nat.mul 2 w) r && Nat.ble (Nat.mul e w) (Nat.mul 32 den) &&
      Nat.ble w (Nat.mul 6 den) && Nat.ble (Nat.add e 40) 1024 &&
      v.eq (trig w) && tail.verify w (Nat.add e 40)

structure Axis where
  mid : Nat
  rad : Nat
  rot : Spin
  ladder : Ladder

def Axis.check (a : Axis) : Bool :=
  Nat.ble a.rad a.mid && Nat.ble a.mid (Nat.mul 6 den) &&
    a.rot.eq (trig a.mid) && a.ladder.verify a.rad 2

def Axis.children (a : Axis) : Option (Axis × Axis) :=
  match a.ladder with
  | .nil => none
  | .row v tail =>
    let w := Nat.div a.rad 2
    some (⟨Nat.sub a.mid w, w, a.rot.turn v.back, tail⟩,
          ⟨Nat.add a.mid w, w, a.rot.turn v, tail⟩)

abbrev Box := Seven Axis

def Box.ready (b : Box) : Bool :=
  Nat.ble b.a.rad den && Nat.ble b.l.rad den && Nat.ble b.p.rad den &&
    Nat.ble b.q.rad den && Nat.ble b.x.rad den && Nat.ble b.y.rad den &&
    Nat.ble b.z.rad den

end Sphere.Proofs.M729Work
