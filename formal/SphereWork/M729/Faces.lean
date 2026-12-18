import SphereWork.M729.Planes

namespace Sphere.Proofs.M729Work

/-!
Rows 0–3 represent four singletons. Rows 4–9 use the two fixed points
and one reflected pair, and rows 10–15 join two pairs. In the x+z and
y+z phases the last two columns have the same sign. Destructuring a
box first also lets the kernel reuse all unchanged axes across a split.
-/

def faces (b : Box) : Rows Enclosure :=
  match b with
  | ⟨a,l,p,q,x,y,z⟩ =>
    ⟨envelope false flat flat (twice a) (fun _ _ k _ => ⟨k, bias, bias, bias, bias, bias, bias⟩),
      envelope false flat flat (twice l) (fun _ _ k _ => ⟨bias, k, bias, bias, bias, bias, bias⟩),
      envelope false flat flat (twice p) (fun _ _ k _ => ⟨bias, bias, k, bias, bias, bias, bias⟩),
      envelope false flat flat (twice q) (fun _ _ k _ => ⟨bias, bias, bias, k, bias, bias, bias⟩),
      envelope false l flat (phase x a true) (fun i _ k l => ⟨l, i, bias, bias, k, bias, bias⟩),
      envelope false l flat (phase x a false) (fun i _ k l => ⟨l, i, bias, bias, k, bias, bias⟩),
      envelope false p flat (phase y a true) (fun i _ k l => ⟨l, bias, i, bias, bias, k, bias⟩),
      envelope false p flat (phase y a false) (fun i _ k l => ⟨l, bias, i, bias, bias, k, bias⟩),
      envelope false q flat (phase z a true) (fun i _ k l => ⟨l, bias, bias, i, bias, bias, k⟩),
      envelope false q flat (phase z a false) (fun i _ k l => ⟨l, bias, bias, i, bias, bias, k⟩),
      envelope true l p (phase x y true) (fun i j k l => ⟨bias, i, j, bias, k, l, bias⟩),
      envelope false l p (phase x y true) (fun i j k l => ⟨bias, i, j, bias, k, l, bias⟩),
      envelope true l q (phase x z false) (fun i j k l => ⟨bias, i, bias, j, k, bias, l⟩),
      envelope false l q (phase x z false) (fun i j k l => ⟨bias, i, bias, j, k, bias, l⟩),
      envelope true p q (phase y z false) (fun i j k l => ⟨bias, bias, i, j, bias, k, l⟩),
      envelope false p q (phase y z false) (fun i j k l => ⟨bias, bias, i, j, bias, k, l⟩)⟩

def Rows.map {α β : Type} (f : α → β) (d : Rows α) : Rows β :=
  ⟨f d.t0, f d.t1, f d.t2, f d.t3, f d.t4, f d.t5, f d.t6, f d.t7, f d.t8, f d.t9, f d.t10, f d.t11, f d.t12, f d.t13, f d.t14, f d.t15⟩

def Enclosure.above (t : Nat) (g : Enclosure) : Bool :=
  Nat.ble (Nat.add (Nat.mul (Nat.add 64000 t) den) (Nat.mul 1000 g.low.spread))
    (Nat.mul 1000 g.low.c)

def forbidden (d : Rows Enclosure) : Bool :=
  d.t0.above 530 ||
  d.t1.above 530 ||
  d.t2.above 530 ||
  d.t3.above 530 ||
  d.t4.above 485 ||
  d.t5.above 485 ||
  d.t6.above 485 ||
  d.t7.above 485 ||
  d.t8.above 485 ||
  d.t9.above 485 ||
  d.t10.above 485 ||
  d.t11.above 485 ||
  d.t12.above 485 ||
  d.t13.above 485 ||
  d.t14.above 485 ||
  d.t15.above 485

def Enclosure.below (g : Enclosure) : Bool :=
  Nat.ble (Nat.add (Nat.mul 1000 g.upper) 1) (Nat.mul 128370 den)

def allBelow (d : Rows Enclosure) : Bool :=
  d.t0.below &&
  d.t1.below &&
  d.t2.below &&
  d.t3.below &&
  d.t4.below &&
  d.t5.below &&
  d.t6.below &&
  d.t7.below &&
  d.t8.below &&
  d.t9.below &&
  d.t10.below &&
  d.t11.below &&
  d.t12.below &&
  d.t13.below &&
  d.t14.below &&
  d.t15.below

end Sphere.Proofs.M729Work
