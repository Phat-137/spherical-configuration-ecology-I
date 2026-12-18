import SphereWork.M729.Faces
import SphereWork.M729.Windows
import SphereWork.M729.Steps

namespace Sphere.Proofs.M729Work

/-!
The certificate is a stream of natural numbers read from the low end.
All the packed fields are only suggestions. Soundness depends solely on
passing the tests on their decoded values.
-/

def fieldAt (v lo m : Nat) := Nat.mod (Nat.shiftRight v lo) m

def explicitRow (v k : Nat) : Rows Nat :=
  let m := Nat.shiftLeft 1 k
  let slot i := fieldAt v (Nat.mul i k) m
  ⟨slot 0, slot 1, slot 2, slot 3, slot 4, slot 5, slot 6, slot 7, slot 8, slot 9, slot 10, slot 11, slot 12, slot 13, slot 14, slot 15⟩

def offsetRow (v k : Nat) : Seven Nat :=
  let m := Nat.shiftLeft 1 k
  let slot i := fieldAt v (Nat.mul i k) m
  ⟨slot 0, slot 1, slot 2, slot 3, slot 4, slot 5, slot 6⟩

def centerWeight (t : Nat) (g : Jet) : Nat :=
  Nat.sub (Nat.div (Nat.sub g.c 207807697649664000) 201326592000) t

/-- The sampled offset in column i is (sᵢ - r) / r. Subtract the bias
    from the jet and add one before quantizing to units of 2⁻¹⁴. -/
def offsetWeight (s : Seven Nat) (r t : Nat) (g : Jet) : Nat :=
  let top := Nat.add (Nat.mul r (Nat.add g.c 1269935930081280000))
    (Seven.zip Nat.mul s g.d).total
  let bot := Nat.add (Nat.mul r g.d.total) (Nat.mul bias s.total)
  Nat.sub (Nat.div (Nat.sub top bot) (Nat.mul r 201326592000)) t

def weights (g : Rows Jet) (v code : Nat) : Rows Nat :=
  if Nat.ble 4 code then explicitRow v code
  else
    let t := if Nat.beq code 0 then 0 else Nat.mod v 32768
    if Nat.ble code 1 then g.map (centerWeight t)
    else
      let wide := Nat.beq code 3
      let s := offsetRow (Nat.shiftRight v 15) (if wide then 4 else 2)
      g.map (offsetWeight s (if wide then 4 else 1) t)

def sizeOfWeights (code : Nat) : Nat :=
  if Nat.ble 4 code then Nat.mul 16 code
  else if Nat.beq code 0 then 0
  else if Nat.beq code 1 then 15
  else if Nat.beq code 2 then 29 else 43

structure Request where
  w : Band
  p : Rows Nat
  r : Nat
  rest : Nat

/-- Nine bits index a power interval, five describe the support vector,
    and one selects the precision of the integer root certificate. -/
def request (t : Index Band) (g : Rows Jet) (v : Nat) : Request :=
  let w := t.get (Nat.mod v 512)
  let code := fieldAt v 9 32
  let hard := Nat.beq (fieldAt v 14 2) 1
  let k := if Nat.ble 4 code then code else 15
  let r := Nat.shiftLeft (fieldAt v 15 (if hard then 2147483648 else 2097152))
    (if hard then k else Nat.add k 10)
  let offset := if hard then 46 else 36
  ⟨w, weights g (Nat.shiftRight v offset) code, r,
    Nat.shiftRight v (Nat.add offset (sizeOfWeights code))⟩

def readRows (t : Index Band) (g : Rows Jet) (c : Clip) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel+1, a, v =>
    let u := request t g v
    if Nat.beq u.w.a a && testBand u.w u.p u.r g c then
      if Nat.beq u.w.b 0 then some u.rest
      else readRows t g c fuel (Nat.add u.w.b 1) u.rest
    else none

def readDirection (v : Nat) : Five Nat :=
  let w lo := Nat.add 210281598812160000 (Nat.mul 196608000 (fieldAt v lo 8388608))
  ⟨w 32, w 55, w 78, w 101, w 124⟩

def readLeaf (t : Index Band) (b : Box) (v : Nat) : Option Nat :=
  let w := readDirection v
  let k := Nat.mul 786432000 (fieldAt v 13 524288)
  let c := Clip.mkRange (upperHeight b w k) (Nat.mod v 64) (fieldAt v 6 128)
  if directionCheck w && c.accept then
    readRows t ((faces b).map Enclosure.low) c 80 5 (Nat.shiftRight v 147)
  else none

end Sphere.Proofs.M729Work
