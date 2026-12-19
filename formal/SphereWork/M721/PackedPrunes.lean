import SphereWork.M721.OutsideExclusions
import Mathlib.Tactic.FinCases

/-! A strict four-field box representation for kernel replay. It avoids
a nested chain of functional updates for every component read deep in the
tree. Its correspondence with the earlier closed-cover checker is exact. -/
namespace Sphere.Proofs.M721Work.TickForce

structure PackedBox where
  aa : I
  bb : I
  uu : I
  vv : I

namespace PackedBox

def view (P : PackedBox) : CubeBox := ![P.aa,P.bb,P.uu,P.vv]

def pack (B : CubeBox) : PackedBox := ⟨B 0,B 1,B 2,B 3⟩

lemma pack_view (B : CubeBox) : (pack B).view=B := by
  funext i
  fin_cases i <;> rfl

def changeAt (B : PackedBox) (i : Fin 4) (new : I) : PackedBox :=
  match i.val with
  | 0 => {B with aa:=new}
  | 1 => {B with bb:=new}
  | 2 => {B with uu:=new}
  | _ => {B with vv:=new}

lemma view_changeAt (B : PackedBox) (i : Fin 4) (new : I) :
    (B.changeAt i new).view=Function.update B.view i new := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [changeAt,view,Function.update]

def left (B : PackedBox) (i : Fin 4) : PackedBox :=
  B.changeAt i ⟨(B.view i).lo,splitCut B.view i⟩

def right (B : PackedBox) (i : Fin 4) : PackedBox :=
  B.changeAt i ⟨splitCut B.view i,(B.view i).hi⟩

lemma view_left (B : PackedBox) (i : Fin 4) :
    (B.left i).view=leftChild B.view i (splitCut B.view i) :=
  view_changeAt B i _

lemma view_right (B : PackedBox) (i : Fin 4) :
    (B.right i).view=rightChild B.view i (splitCut B.view i) :=
  view_changeAt B i _

end PackedBox

namespace HintedCover

def verifyPacked (outer : Bool) : HintedCover → PackedBox → Bool
  | .retained,_ => true
  | .excluded,B => isExcluded outer B.view
  | .fork i l r,B => verifyPacked outer l (B.left i) && verifyPacked outer r (B.right i)

theorem verifyPacked_eq (outer : Bool) (S : HintedCover) (B : PackedBox) :
    verifyPacked outer S B=verifyExclusions outer S B.view := by
  induction S generalizing B with
  | retained => rfl
  | excluded => rfl
  | fork i l r ihL ihR =>
    simp only [verifyPacked,verifyExclusions,ihL,ihR,PackedBox.view_left,PackedBox.view_right]

def checkPacked (outer : Bool) (B : CubeBox) (code : String) : Bool :=
  match decode 24 code.toList with
  | some (S,[]) => verifyPacked outer S (PackedBox.pack B)
  | _ => false

theorem checkPacked_eq (outer : Bool) (B : CubeBox) (code : String) :
    checkPacked outer B code=checkMarks outer B code := by
  cases h : decode 24 code.toList with
  | none => simp only [checkPacked,checkMarks,h]
  | some r =>
    obtain ⟨S,left⟩ := r
    cases left <;> simp only [checkPacked,checkMarks,h,verifyPacked_eq,PackedBox.pack_view]

end HintedCover
end Sphere.Proofs.M721Work.TickForce
