import SphereWork.M721.FlatPruning

/-! A kernel-checkable path certificate supplies the already flattened
endpoint tuple for every child. Checking local midpoint transitions
does not repeatedly normalize ten nested functional box updates. -/
namespace Sphere.Proofs.M721Work.TickForce.HintedCover

abbrev Move := Fin 4 × Bool
abbrev Transition := Move × LeafKey

def chooseChild (B : PackedBox) (m : Move) : PackedBox :=
  if m.2 then B.right m.1 else B.left m.1

def applyMoves : PackedBox → List Move → PackedBox
  | B,[] => B
  | B,m::rest => applyMoves (chooseChild B m) rest

def checkTransitions : LeafKey → List Transition → Bool
  | _,[] => true
  | k,(move,next)::rest =>
    decide (leafKey (chooseChild (leafBox k) move)=next) && checkTransitions next rest

def finalKey : LeafKey → List Transition → LeafKey
  | k,[] => k
  | _,(_,next)::rest => finalKey next rest

theorem transitions_correct {k : LeafKey} {cert : List Transition}
    (h : checkTransitions k cert=true) :
    applyMoves (leafBox k) (cert.map Prod.fst)=leafBox (finalKey k cert) := by
  induction cert generalizing k with
  | nil => rfl
  | cons p cert ih =>
    obtain ⟨move,next⟩ := p
    have hc : (leafKey (chooseChild (leafBox k) move)=next) ∧
        checkTransitions next cert=true := by
      simpa only [checkTransitions,Bool.and_eq_true,decide_eq_true_eq] using h
    have he : chooseChild (leafBox k) move=leafBox next := by
      simpa only [leafBox_key] using congrArg leafBox hc.1
    simp only [List.map_cons,applyMoves,he,finalKey]
    exact ih hc.2

end Sphere.Proofs.M721Work.TickForce.HintedCover
