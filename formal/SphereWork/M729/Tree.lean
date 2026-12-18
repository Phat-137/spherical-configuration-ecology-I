import SphereWork.M729.Decode

namespace Sphere.Proofs.M729Work

/-!
Each node has a four-bit tag, in preorder and least significant first.
Tags 0 through 6 select an axis. Tag 7 reads a height and successive
power intervals. Tags 8, 9 and 10 certify retention, an edge violation
and an ordering violation, respectively. In particular no terminal
tag can silently drop either child of a bisection.
-/

def children (b : Box) (i : Nat) : Box × Box :=
  (splitBox b i).getD (b,b)

def ltBox (b : Box) (i : Nat) := (children b i).1
def rtBox (b : Box) (i : Nat) := (children b i).2

def terminal (t : Index Band) (b : Box) (tag v : Nat) : Option Nat :=
  if Nat.beq tag 10 then
    if impossible b then some v else none
  else if b.ready then
    if Nat.beq tag 7 then readLeaf t b v
    else if Nat.beq tag 8 then
      if retain b && allBelow (faces b) then some v else none
    else if Nat.beq tag 9 && forbidden (faces b) then some v else none
  else none

def runTree (t : Index Band) : Nat → Box → Nat → Nat → Option (Nat × Nat)
  | 0, _, _, _ => none
  | fuel+1, b, tags, v =>
    let i := Nat.mod tags 16
    let rest := Nat.shiftRight tags 4
    if Nat.ble i 6 then
      match runTree t fuel (ltBox b i) rest v with
      | none => none
      | some p => runTree t fuel (rtBox b i) p.1 p.2
    else
      match terminal t b i v with
      | none => none
      | some w => some (rest, w)

def checkTree (t : Index Band) (b : Box) (tags v : Nat) : Bool :=
  match runTree t 80 b tags v with
  | none => false
  | some p => Nat.beq p.1 0 && Nat.beq p.2 0

/-- Large covers can be checked in bounded-size subtrees. The join
    constructor has one premise for each child produced by the split. -/
inductive Covered (t : Index Band) : Box → Prop where
  | chunk {b : Box} (tags v : Nat) : checkTree t b tags v = true → Covered t b
  | join {b : Box} (i : Nat) :
    Covered t (ltBox b i) → Covered t (rtBox b i) → Covered t b

end Sphere.Proofs.M729Work
