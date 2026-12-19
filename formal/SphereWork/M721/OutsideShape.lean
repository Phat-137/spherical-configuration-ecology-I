import SphereWork.M721.OutsideCoverTicks

/-! An externally discovered split shape is just a hint. Lean verifies
every leaf and proves coverage without evaluating unsuccessful parent
cells or trusting either the traversal order or the source of the shape. -/
namespace Sphere.Proofs.M721Work.TickForce

inductive OutsideShape
  | leaf
  | fork (axis : Fin 4) (left right : OutsideShape)

namespace OutsideShape

def eval (outer : Bool) : OutsideShape → CubeBox → Bool
  | .leaf,B => outsideLeafPass B outer
  | .fork i l r,B =>
    l.eval outer (leftChild B i (splitCut B i)) &&
      r.eval outer (rightChild B i (splitCut B i))

theorem sound {P : CubePoint → Prop} {outer : Bool}
    (hLeaf : ∀ B x, outsideLeafPass B outer=true → B.Contains x → P x)
    {S : OutsideShape} {B : CubeBox} {x : CubePoint}
    (hS : S.eval outer B=true) (hx : B.Contains x) : P x := by
  induction S generalizing B with
  | leaf => exact hLeaf B x hS hx
  | fork i l r ihL ihR =>
    have h : l.eval outer (leftChild B i (splitCut B i))=true ∧
        r.eval outer (rightChild B i (splitCut B i))=true := by
      simpa only [eval,Bool.and_eq_true] using hS
    rcases split_cover hx i (splitCut B i) with hl | hr
    · exact ihL h.1 hl
    · exact ihR h.2 hr

def decode : ℕ → List Nat → Option (OutsideShape × List Nat)
  | 0,_ => none
  | _+1,[] => none
  | n+1,c::rest =>
    if c=0 then some (.leaf,rest) else
      if h : c-1<4 then do
        let (l,left) ← decode n rest
        let (r,right) ← decode n left
        return (.fork ⟨c-1,h⟩ l r,right)
      else none

def checks (outer : Bool) (B : CubeBox) (code : List Nat) : Bool :=
  match decode 24 code with
  | some (S,[]) => S.eval outer B
  | _ => false

theorem checks_sound {P : CubePoint → Prop} {outer : Bool}
    (hLeaf : ∀ B x, outsideLeafPass B outer=true → B.Contains x → P x)
    {B : CubeBox} {x : CubePoint} {code : List Nat}
    (h : checks outer B code=true) (hx : B.Contains x) : P x := by
  unfold checks at h
  cases hd : decode 24 code with
  | none => simp only [hd,Bool.false_eq_true] at h
  | some p =>
    obtain ⟨S,rem⟩ := p
    cases rem with
    | nil =>
      simp only [hd] at h
      exact sound hLeaf h hx
    | cons a rem => simp only [hd,Bool.false_eq_true] at h

end OutsideShape
end Sphere.Proofs.M721Work.TickForce
