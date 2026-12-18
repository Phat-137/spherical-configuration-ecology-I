import Init

namespace Sphere.Proofs.M729Work

/-!
All angular, height and energy data use a common denominator divisible
by 3000. Each reference value occupies one 54-bit entry, indexed by a
height in the grid 0.265 through 0.333 and the endpoint 1/3.
-/

def den : Nat := 3298534883328000

def tick : Nat := 1099511627776

def height (j : Nat) : Nat :=
  Nat.mul tick (if Nat.beq j 69 then 1000 else Nat.add 795 (Nat.mul 3 j))

def unscale (h : Nat) : Nat := Nat.add den h

def crossHi (h : Nat) : Nat := Nat.div (Nat.add (Nat.mul (Nat.sub den h) 1876983755770) 1099511627775) tick
def crossLo (h : Nat) : Nat := Nat.div (Nat.add (Nat.mul (Nat.sub den h) 322039499783) 1099511627775) tick

def refCount (h n : Nat) : Nat :=
  Nat.add (Nat.mul 8 (Nat.add (Nat.pow (unscale h) n)
      (Nat.add (Nat.pow (crossHi h) n) (Nat.pow (crossLo h) n))))
    (Nat.mul 4 (Nat.pow (Nat.mul 2 h) n))

def refCheck (a n h y : Nat) : Bool :=
  Nat.ble (refCount h n) (Nat.mul (Nat.pow y a) (Nat.pow (unscale h) (Nat.sub n a)))

def pick (data j : Nat) : Nat :=
  Nat.mod (Nat.shiftRight data (Nat.mul 54 j)) 18014398509481984

structure Band where
  a : Nat
  b : Nat
  first : Nat
  last : Nat

def Band.cell (w : Band) (i : Nat) : Bool :=
  let h := height i
  refCheck w.a w.a h (pick w.first i) &&
    (Nat.beq w.b 0 || refCheck w.a w.b h (pick w.last i))

def Band.all (w : Band) : Nat → Bool
  | 0 => true
  | i+1 => w.cell i && w.all i

def Band.good (w : Band) : Bool :=
  Nat.ble 5 w.a && (Nat.beq w.b 0 || Nat.ble w.a w.b) && w.all 70

inductive Index (α : Type) where
  | leaf (v : α)
  | node (l r : Index α)

def Index.get {α : Type} : Index α → Nat → α
  | .leaf v, _ => v
  | .node l r, i =>
    if Nat.beq (Nat.mod i 2) 0 then l.get (Nat.div i 2) else r.get (Nat.div i 2)

def Index.check {α : Type} (ok : α → Bool) : Index α → Bool
  | .leaf v => ok v
  | .node l r => l.check ok && r.check ok

theorem Index.checked {α : Type} {ok : α → Bool} {t : Index α}
    (h : t.check ok = true) (i : Nat) : ok (t.get i) = true := by
  induction t generalizing i with
  | leaf => exact h
  | node l r il ir =>
    simp only [check, Bool.and_eq_true] at h
    rw [get]
    split
    · exact il h.1 _
    · exact ir h.2 _

end Sphere.Proofs.M729Work
