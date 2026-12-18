import SphereWork.M729.Algebra

namespace Sphere.Proofs.M729Work

/-!
Signed fixed-point operations. With scale d a coordinate w represents
(w - 64 d)/d. Saturation at the lower endpoint is safe whenever the
quantity being enclosed belongs to [-64,64].
-/

def base (d : Nat) : Nat := Nat.mul 64 d

def enc (d v : Nat) : Nat := Nat.add (base d) v

def ad (d x y : Nat) : Nat := Nat.sub (Nat.add x y) (base d)

def sb (d x y : Nat) : Nat := Nat.sub (Nat.add x (base d)) y

def ng (d x : Nat) : Nat := Nat.sub (Nat.mul 128 d) x

def ml (d x y : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.add (Nat.mul x y) (Nat.mul (base d) (Nat.mul 65 d)))
    (Nat.mul (base d) (Nat.add x y))) d

def ab (d x : Nat) : Nat := enc d (delta (base d) x)

def dn (d k x : Nat) : Nat :=
  Nat.div (Nat.add x (Nat.mul (Nat.sub k 1) (base d))) k

def takePos (d x : Nat) : Nat := max (base d) x

def fixAdd := ad den
def fixSub := sb den
def fixNeg := ng den
def fixMul := ml den
def fixAbs := ab den
def fixHalf := dn den 2
def fixSixth := dn den 6
def fixPos := takePos den
def encode := enc den

end Sphere.Proofs.M729Work
