import SphereWork.M729.Fixed

namespace Sphere.Proofs.M729Work

/-! Construction of the short rotation table. -/

structure Spin where
  c : Nat
  s : Nat

def Spin.back (z : Spin) : Spin := ⟨z.c, fixNeg z.s⟩

def Spin.turn (u v : Spin) (d : Nat := den) : Spin :=
  ⟨sb d (ml d u.c v.c) (ml d u.s v.s), ad d (ml d u.s v.c) (ml d u.c v.s)⟩

def Spin.double (d : Nat) (z : Spin) : Nat → Spin
  | 0 => z
  | i+1 => let w := double d z i; w.turn w d

def factor : Nat := 2^200
def big : Nat := den * factor

def seed (x : Nat) : Spin :=
  let y := enc big (x * 2^150)
  let t := ml big y y
  ⟨sb big (enc big big) (dn big 2 t), sb big y (dn big 6 (ml big t y))⟩

def trig (x : Nat) : Spin :=
  let w := (seed x).double big 50
  ⟨Nat.div w.c factor, Nat.div w.s factor⟩

def Spin.eq (u v : Spin) : Bool := Nat.beq u.c v.c && Nat.beq u.s v.s

end Sphere.Proofs.M729Work
