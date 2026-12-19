import SphereWork.M721.OutsideShape

/-! Explicit paths to retained leaf boxes from the paper's adaptive
cover. The path determines a box only; all its force data are checked
independently rather than trusted from the trace. -/
namespace Sphere.Proofs.M721Work.TickForce

def walkBox : CubeBox → List (Fin 4 × Bool) → CubeBox
  | B,[] => B
  | B,(i,goRight)::nodes =>
    walkBox (if goRight then rightChild B i (splitCut B i) else leftChild B i (splitCut B i)) nodes

def retainedBoxPass (outer : Bool) (B : CubeBox) : Bool :=
  match outsideSeed B outer with
  | some (.test S) => outsideSignedPass S true && outsideSignedPass S false
  | _ => false

end Sphere.Proofs.M721Work.TickForce
