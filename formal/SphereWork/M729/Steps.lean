import SphereWork.M729.RootData

namespace Sphere.Proofs.M729Work

/-! Integer comparisons for discarded boxes and one covering bisection. -/

def Axis.lo (a : Axis) := Nat.sub a.mid a.rad
def Axis.hi (a : Axis) := Nat.add a.mid a.rad

def exceeds (a b : Nat) := Nat.ble (Nat.add b 1) a

def piTop : Nat := 10362682343424000

def impossible (b : Box) : Bool :=
  exceeds b.x.lo b.a.hi || exceeds (Nat.add b.x.lo b.a.lo) piTop ||
  exceeds b.a.lo b.y.hi || exceeds b.a.lo b.z.hi ||
  exceeds (Nat.mul 3141592 den) (Nat.mul 1000000 (Nat.add b.y.hi b.z.hi)) ||
  exceeds (Nat.add b.y.lo b.z.lo) (Nat.mul 2 piTop) ||
  exceeds b.y.lo (Nat.add piTop b.a.hi) || exceeds b.z.lo (Nat.add piTop b.a.hi)

def liftChildren (a : Axis) (f : Axis → Box) : Option (Box × Box) :=
  match a.children with
  | none => none
  | some (l,r) => some (f l, f r)

def splitBox (b : Box) (i : Nat) : Option (Box × Box) :=
  match b with
  | ⟨a,l,p,q,x,y,z⟩ =>
    if Nat.beq i 0 then liftChildren a (fun u => ⟨u, l, p, q, x, y, z⟩) else
    if Nat.beq i 1 then liftChildren l (fun u => ⟨a, u, p, q, x, y, z⟩) else
    if Nat.beq i 2 then liftChildren p (fun u => ⟨a, l, u, q, x, y, z⟩) else
    if Nat.beq i 3 then liftChildren q (fun u => ⟨a, l, p, u, x, y, z⟩) else
    if Nat.beq i 4 then liftChildren x (fun u => ⟨a, l, p, q, u, y, z⟩) else
    if Nat.beq i 5 then liftChildren y (fun u => ⟨a, l, p, q, x, u, z⟩) else
    liftChildren z (fun u => ⟨a, l, p, q, x, y, u⟩)

end Sphere.Proofs.M729Work
