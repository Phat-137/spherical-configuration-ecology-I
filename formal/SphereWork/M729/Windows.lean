import SphereWork.M729.Lines

namespace Sphere.Proofs.M729Work

/-!
The retained boxes use signed endpoints represented as differences.
Keep b, d, m and k doubled until the final inequalities, including
the two squared comparisons with the square root.
-/

structure Window where
  l : Nat
  ln : Nat
  h : Nat
  hn : Nat

def window (g : Line) : Window :=
  let e := Nat.add (Nat.add (delta bias g.v) (delta bias g.u)) (Nat.add g.e 80000)
  ⟨g.t, e, Nat.add g.t e, Nat.mul 2 bias⟩

def Window.add (a b : Window) : Window :=
  ⟨Nat.add a.l b.l, Nat.add a.ln b.ln, Nat.add a.h b.h, Nat.add a.hn b.hn⟩

def Window.neg (a : Window) : Window := ⟨a.hn, a.h, a.ln, a.l⟩
def Window.sub (a b : Window) : Window := a.add b.neg

def milli (t : Nat) := Nat.mul t 3298534883328

def Window.gt (a : Window) (t : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.add a.ln (milli t)) 1) a.l

def Window.lt (a : Window) (t : Nat) : Bool :=
  Nat.ble (Nat.add a.h 1) (Nat.add a.hn (milli t))

def Window.absLt (a : Window) (t : Nat) : Bool := a.lt t && a.neg.lt t

def Window.lo (a : Window) := Nat.sub a.l a.ln
def Window.hi (a : Window) := Nat.sub a.h a.hn

def ellipse (x y : Nat) : Nat :=
  Nat.add (Nat.mul 2 (Nat.mul x x)) (Nat.mul y y)

def nearRoot (b m : Window) : Bool :=
  m.gt 70 &&
    Nat.ble (Nat.add (Nat.mul 4 (Nat.mul den den)) 1)
      (ellipse (Nat.add m.lo (milli 70)) b.lo) &&
    Nat.ble (Nat.add (ellipse (Nat.sub m.hi (milli 70)) b.hi) 1)
      (Nat.mul 4 (Nat.mul den den))

def retainTest (c a p q h y z : Window) : Bool :=
  let b := (p.add q).neg
  let m := y.add z
  b.gt 932 && b.lt 1228 && h.lt 30 && (p.sub q).absLt 60 &&
    (z.sub y).absLt 60 && (b.sub (c.add c)).absLt 160 &&
    (b.sub (a.add a)).absLt 160 && ((c.add a).sub b).absLt 50 &&
    nearRoot b m

def retain (b : Box) : Bool :=
  match b with
  | ⟨a,l,p,q,x,y,z⟩ =>
    retainTest (window (simple a))
      (window (firstLine false l x)) (window (firstLine false p y))
      (window (firstLine false q z)) (window (firstLine true l x))
      (window (firstLine true p y)) (window (firstLine true q z))

end Sphere.Proofs.M729Work
