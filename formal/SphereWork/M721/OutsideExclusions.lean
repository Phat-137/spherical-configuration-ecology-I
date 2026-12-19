import SphereWork.M721.OutsideShape

/-! Split hints mark the leaves which are excluded by the radial bands.
Those marks are always checked again. A retained leaf has no numerical
validity assertion in this layer: its full matrices are a separate check. -/
namespace Sphere.Proofs.M721Work.TickForce

inductive HintedCover
  | retained
  | excluded
  | fork (axis : Fin 4) (left right : HintedCover)

namespace HintedCover

def decode : ℕ → List Char → Option (HintedCover × List Char)
  | 0,_ => none
  | _+1,[] => none
  | n+1,c::rest =>
    if c='p' then some (.retained,rest) else
    if c='e' then some (.excluded,rest) else
      let j := c.toNat-'1'.toNat
      if h : '1'≤c ∧ j<4 then do
        let (l,left) ← decode n rest
        let (r,right) ← decode n left
        return (.fork ⟨j,h.2⟩ l r,right)
      else none

def isExcluded (outer : Bool) (B : CubeBox) : Bool :=
  match outsideSeed B outer with
  | some .excluded => true
  | _ => false

def verifyExclusions (outer : Bool) : HintedCover → CubeBox → Bool
  | .retained,_ => true
  | .excluded,B => isExcluded outer B
  | .fork i l r,B =>
    verifyExclusions outer l (leftChild B i (splitCut B i)) &&
      verifyExclusions outer r (rightChild B i (splitCut B i))

def survives (x : CubePoint) : HintedCover → CubeBox → Prop
  | .retained,B => B.Contains x
  | .excluded,_ => False
  | .fork i l r,B =>
    survives x l (leftChild B i (splitCut B i)) ∨
      survives x r (rightChild B i (splitCut B i))

theorem checked_exclusion_cover {outer : Bool} {S : HintedCover} {B : CubeBox} {x : CubePoint}
    (excluded_sound : ∀ B, isExcluded outer B=true → B.Contains x → False)
    (hs : verifyExclusions outer S B=true) (hx : B.Contains x) : survives x S B := by
  induction S generalizing B with
  | retained => exact hx
  | excluded => exact excluded_sound B hs hx
  | fork i l r ihL ihR =>
    have h : verifyExclusions outer l (leftChild B i (splitCut B i))=true ∧
        verifyExclusions outer r (rightChild B i (splitCut B i))=true := by
      simpa only [verifyExclusions,Bool.and_eq_true] using hs
    rcases split_cover hx i (splitCut B i) with hl | hr
    · exact Or.inl (ihL h.1 hl)
    · exact Or.inr (ihR h.2 hr)

def checkMarks (outer : Bool) (B : CubeBox) (code : String) : Bool :=
  match decode 24 code.toList with
  | some (S,[]) => verifyExclusions outer S B
  | _ => false

end HintedCover
end Sphere.Proofs.M721Work.TickForce
