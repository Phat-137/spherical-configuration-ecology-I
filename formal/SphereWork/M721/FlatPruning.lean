import SphereWork.M721.PackedPrunes

/-! Separate exact midpoint bookkeeping from the interval exclusions.
A downloaded list is never trusted: its literal endpoints must coincide
with the marked leaves obtained from the original closed-cover trace. -/
namespace Sphere.Proofs.M721Work.TickForce.HintedCover

abbrev LeafKey := I × I × I × I

def leafKey (B : PackedBox) : LeafKey := (B.aa,B.bb,B.uu,B.vv)

def leafBox (k : LeafKey) : PackedBox := ⟨k.1,k.2.1,k.2.2.1,k.2.2.2⟩

lemma leafBox_key (B : PackedBox) : leafBox (leafKey B)=B := by
  cases B
  rfl

def markKeys : HintedCover → PackedBox → List LeafKey
  | .retained,_ => []
  | .excluded,B => [leafKey B]
  | .fork i l r,B => markKeys l (B.left i) ++ markKeys r (B.right i)

def checkKey (outer : Bool) (k : LeafKey) : Bool :=
  isExcluded outer (leafBox k).view

theorem markKeys_checked (outer : Bool) (S : HintedCover) (B : PackedBox) :
    (markKeys S B).all (checkKey outer)=verifyPacked outer S B := by
  induction S generalizing B with
  | retained => rfl
  | excluded => simp only [markKeys,List.all_cons,List.all_nil,Bool.and_true,
      checkKey,leafBox_key,verifyPacked]
  | fork i l r ihL ihR => simp only [markKeys,List.all_append,ihL,ihR,verifyPacked]

def traceKeys (B : CubeBox) (code : String) : Option (List LeafKey) :=
  match decode 24 code.toList with
  | some (S,[]) => some (markKeys S (PackedBox.pack B))
  | _ => none

theorem checkMarks_of_keys {outer : Bool} {B : CubeBox} {code : String}
    {keys : List LeafKey} (he : traceKeys B code=some keys)
    (hn : keys.all (checkKey outer)=true) : checkMarks outer B code=true := by
  cases hd : decode 24 code.toList with
  | none => simp [traceKeys,hd] at he
  | some p =>
    obtain ⟨S,rem⟩ := p
    cases rem with
    | cons a tail => simp [traceKeys,hd] at he
    | nil =>
      have hk : markKeys S (PackedBox.pack B)=keys := by
        simpa only [traceKeys,hd,Option.some.injEq] using he
      rw [← hk,markKeys_checked,verifyPacked_eq,PackedBox.pack_view] at hn
      simpa only [checkMarks,hd] using hn

end Sphere.Proofs.M721Work.TickForce.HintedCover
