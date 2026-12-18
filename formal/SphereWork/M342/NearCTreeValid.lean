import SphereWork.M342.GreedyCTreeData
import SphereWork.M342.Canon.Coverage

/-!
# M342 canonical near CTree validity

`GreedyCTreeData.lean` holds the four split trees of the greedy near
certificate translated from the old checker-independent tree data to the
canonical M341 `CTree` type (leaf codes `1,2,3` equal the leaf round counts,
so `.leaf t rr` maps to `.leaf rr`).

This module proves `CTreeValidAtPos` for the four canonical near roots
`rootBox 1 .. rootBox 4` by kernel reduction on a Bool checker mirroring
`CTreeValidAtPos`.  It contains no `chkOpt` evaluation and no geometric
preconditions.
-/

set_option maxRecDepth 1000000

namespace Sphere.Work.M342.NearCTree

open Sphere.Work.M341.Cert
open Sphere.Work.M341.Cover

/-- Boolean checker mirroring `CTreeValidAtPos`. -/
def validAtPosB (B : Box) : CTree → Bool
  | .leaf t => decide (1 ≤ t)
  | .node k m l r =>
      decide (k < 11) &&
      decide ((certCoord B (coordIdx k)).1 ≤ m ∧ m ≤ (certCoord B (coordIdx k)).2) &&
      validAtPosB (setCoordL B k m) l &&
      validAtPosB (setCoordR B k m) r

theorem validAtPosB_sound (B : Box) (T : CTree) (h : validAtPosB B T = true) :
    CTreeValidAtPos B T := by
  induction T generalizing B with
  | leaf t =>
      simp only [validAtPosB, decide_eq_true_eq] at h
      exact h
  | node k m l r ihl ihr =>
      simp only [validAtPosB, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hk, hm⟩, hl⟩, hr⟩ := h
      exact ⟨hk, hm.1, hm.2, ihl (setCoordL B k m) hl, ihr (setCoordR B k m) hr⟩

theorem greedyCTree0_valid : CTreeValidAtPos (rootBox 1) greedyCTree0 :=
  validAtPosB_sound _ _ (by decide +kernel)

theorem greedyCTree1_valid : CTreeValidAtPos (rootBox 2) greedyCTree1 :=
  validAtPosB_sound _ _ (by decide +kernel)

theorem greedyCTree2_valid : CTreeValidAtPos (rootBox 3) greedyCTree2 :=
  validAtPosB_sound _ _ (by decide +kernel)

theorem greedyCTree3_valid : CTreeValidAtPos (rootBox 4) greedyCTree3 :=
  validAtPosB_sound _ _ (by decide +kernel)

theorem greedyCTrees_valid :
    ∀ k : Fin 4, CTreeValidAtPos (rootBox ((k.val : Int) + 1)) (greedyCTrees k) := by
  intro k
  fin_cases k
  · exact greedyCTree0_valid
  · exact greedyCTree1_valid
  · exact greedyCTree2_valid
  · exact greedyCTree3_valid

end Sphere.Work.M342.NearCTree
