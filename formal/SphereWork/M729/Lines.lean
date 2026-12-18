import SphereWork.M729.Planes

namespace Sphere.Proofs.M729Work

/-!
A line records a centre value, the two scaled first derivatives and
a bound for the absolute error. The directions on the last pair use
the negative longitude, hence the signs of exactly two moments change.
-/

structure Line where
  t : Nat
  v : Nat
  u : Nat
  e : Nat

def Line.add (a b : Line) : Line :=
  ⟨ad den a.t b.t, ad den a.v b.v, ad den a.u b.u, ad den a.e b.e⟩

def Line.scale (q : Nat) (a : Line) : Line :=
  ⟨ml den q a.t, ml den q a.v, ml den q a.u, ml den (ab den q) a.e⟩

def Spin.phase (b : Bool) (s : Spin) : Nat := if b then s.s else s.c
def Spin.slope (b : Bool) (s : Spin) : Nat := if b then s.c else ng den s.s

def simple (v : Axis) : Line :=
  let r := enc den v.rad
  ⟨v.rot.c, ml den (ng den v.rot.s) r, bias, dn den 2 (ml den r r)⟩

def doubled (v : Axis) : Line :=
  let r := enc den v.rad
  let rr := ml den r r
  let z := v.rot.turn v.rot
  ⟨z.c, ml den (ng den z.s) (ad den r r), bias, ad den rr rr⟩

def firstLine (b : Bool) (v u : Axis) : Line :=
  let z := u.rot.phase b
  let w := u.rot.slope b
  let r := enc den v.rad
  let s := enc den u.rad
  let a := ad den r s
  ⟨ml den v.rot.c z, ml den (ng den (ml den v.rot.s z)) r,
    ml den (ml den v.rot.c w) s, dn den 2 (ml den a a)⟩

def radial (v : Axis) : Line :=
  let r := enc den v.rad
  let z := v.rot.turn v.rot
  ⟨ml den v.rot.c v.rot.c, ml den (ng den z.s) r, bias, ml den r r⟩

def secondLine (b : Bool) (v u : Axis) : Line :=
  let z := u.rot.turn u.rot
  let w := v.rot.turn v.rot
  let c := ml den v.rot.c v.rot.c
  let r := enc den v.rad
  let s := enc den u.rad
  let a := ad den r s
  ⟨ml den c (z.phase b), ml den (ng den (ml den w.s (z.phase b))) r,
    ml den (ml den c (z.slope b)) (ad den s s), ad den (ml den a a) (ml den s s)⟩

structure Five (α : Type) where
  h : α
  k : α
  r : α
  j : α
  c : α

def gap2 (x : Nat) := let z := delta bias x; Nat.mul z z

def directionCheck (q : Five Nat) : Bool :=
  Nat.ble
    (Nat.add (Nat.add (Nat.mul 24 (Nat.add (gap2 q.h) (gap2 q.k)))
      (Nat.mul 16 (gap2 q.r))) (Nat.mul 48 (Nat.add (gap2 q.j) (gap2 q.c))))
    (Nat.mul den den)

def fixedLine (q : Five Nat) (v : Axis) : Line :=
  ((simple v).scale q.h).add ((doubled v).scale q.j)

def latLine (q : Five Nat) (b : Bool) (v u : Axis) : Line :=
  let first := ((firstLine false v u).scale q.h).add
    ((firstLine true v u).scale (flip b q.k))
  let second := ((secondLine false v u).scale q.j).add
    ((secondLine true v u).scale (flip b q.c))
  (first.add ((radial v).scale q.r)).add second

def lineSlack : Nat := 2000000

def adjust (q : Nat) := ml den q (enc den 5497558138880000)

def Line.both (g : Line) := Nat.add g.t g.e

def sumLines (r shift : Nat) (f l p q : Line) : Jet :=
  let sum := Nat.add (Nat.add f.both l.both) (Nat.add p.both q.both)
  let raw := Nat.add sum (Nat.add 1099511627776000 (Nat.add shift lineSlack))
  ⟨Nat.sub raw (Nat.add (Nat.mul 6 bias) (adjust r)), ⟨f.v, l.v, p.v, q.v, l.u, p.u, q.u⟩⟩

def upperHeight (b : Box) (w : Five Nat) (shift : Nat) : Jet :=
  match b with
  | ⟨a,l,p,q,x,y,z⟩ =>
    sumLines w.r shift (fixedLine w a)
      (latLine w false l x) (latLine w false p y) (latLine w true q z)

end Sphere.Proofs.M729Work
