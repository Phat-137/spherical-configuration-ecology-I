import SphereWork.M721.ForceDegreeTicks

/-! The adaptive split is chosen entirely using integer widths. Its
choice is untrusted: coverage follows from the two closed children
independently of which coordinate the score chooses. -/
namespace Sphere.Proofs.M721Work.TickForce

def splitScore (outer : Bool) (B : CubeBox) (i : Fin 4) : ℤ :=
  let w := (B i).hi-(B i).lo
  if outer || i=0 then 100*Dyadic.S^2*w
  else (max ((B 0).hi) 0)^2*w*(if i=1 then 85 else 100)

def splitAxis (outer : Bool) (B : CubeBox) : Fin 4 :=
  ([1,2,3] : List (Fin 4)).foldl
    (fun i j => if splitScore outer B i < splitScore outer B j then j else i) 0

def splitCut (B : CubeBox) (i : Fin 4) : ℤ :=
  ((B i).lo+(B i).hi).tdiv 2

def checkOutsideTree (outer : Bool) : ℕ → CubeBox → Bool
  | 0,B => outsideLeafPass B outer
  | n+1,B => if outsideLeafPass B outer then true else
    let i := splitAxis outer B
    let k := splitCut B i
    checkOutsideTree outer n (leftChild B i k) && checkOutsideTree outer n (rightChild B i k)

theorem checked_outside_tree_sound {P : CubePoint → Prop} {outer : Bool}
    (leafSound : ∀ B x, outsideLeafPass B outer=true → B.Contains x → P x)
    {n : ℕ} {B : CubeBox} {x : CubePoint} (h : checkOutsideTree outer n B=true)
    (hx : B.Contains x) : P x := by
  induction n generalizing B with
  | zero => exact leafSound B x h hx
  | succ n ih =>
    cases ht : outsideLeafPass B outer with
    | true => exact leafSound B x ht hx
    | false =>
      have hh : checkOutsideTree outer n (leftChild B (splitAxis outer B)
          (splitCut B (splitAxis outer B)))=true ∧
          checkOutsideTree outer n (rightChild B (splitAxis outer B)
          (splitCut B (splitAxis outer B)))=true := by
        simpa only [checkOutsideTree,ht,Bool.false_eq_true,if_false,Bool.and_eq_true] using h
      rcases split_cover hx (splitAxis outer B) (splitCut B (splitAxis outer B)) with hL | hR
      · exact ih hh.1 hL
      · exact ih hh.2 hR

def explicitSeedPass (outer : Bool) (B : CubeBox) : Bool :=
  match outsideSeed B outer with
  | some (.test S) =>
    decide (S.H.lo≤0 ∧ 0<S.H.hi) && outsideSignedPass S true && outsideSignedPass S false
  | _ => false

end Sphere.Proofs.M721Work.TickForce
