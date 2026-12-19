import SphereWork.M341.Core.Coverage
import SphereWork.M341.Rounds
import SphereWork.M341.Blocks

/-!
Lift the verified batches to the mathematical coverage theorem. Each split
uses the same closed point for the two children. Only eleven of the thirteen
coordinates may be selected, since each layer's f is reconstructed.
-/
namespace Sphere.Work.M341.Far.Fast

set_option maxHeartbeats 2000000

lemma decodeCoord (b : Box) (k : Nat) (hk : k < 11) :
    toI (getCoord b k) = Cover.certCoord (toBox b) (Cover.coordIdx k) := by
  interval_cases k <;> rfl

lemma decodeLeft (b : Box) (k : Nat) (hk : k < 11) (m : Z) :
    toBox (setCoordL b k m) = Cert.setCoordL (toBox b) k m.val := by
  interval_cases k <;> rfl

lemma decodeRight (b : Box) (k : Nat) (hk : k < 11) (m : Z) :
    toBox (setCoordR b k m) = Cert.setCoordR (toBox b) k m.val := by
  interval_cases k <;> rfl

theorem realize {b : Box} (h : Eliminated b) :
    ∃ t, Cover.CTreeValidAtPos (toBox b) t ∧ Cert.checkTree (toBox b) t = true := by
  obtain ⟨tree, ht⟩ := h
  induction tree generalizing b with
  | leaf t =>
    simp only [accepted, Bool.and_eq_true, decide_eq_true_eq] at ht
    refine ⟨.leaf t, ?_, ?_⟩
    · exact ht.1
    · rw [Cert.checkTree, ← transfer_chkOpt]
      simpa only [Option.isNone_map] using ht.2
  | node k m l r ihl ihr =>
    simp only [accepted, interior, Bool.and_eq_true, decide_eq_true_eq, bl_val] at ht
    rcases ht with ⟨⟨⟨⟨hk, hlo⟩, hhi⟩, hl⟩, hr⟩
    rw [lo_val, decodeCoord b k hk] at hlo
    rw [hi_val, decodeCoord b k hk] at hhi
    have ltree := ihl hl
    have rtree := ihr hr
    rw [decodeLeft b k hk m] at ltree
    rw [decodeRight b k hk m] at rtree
    obtain ⟨L, vL, cL⟩ := ltree
    obtain ⟨R, vR, cR⟩ := rtree
    refine ⟨.node k m.val L R, ?_, ?_⟩
    · rw [Cover.CTreeValidAtPos]
      exact ⟨hk, hlo, hhi, vL, vR⟩
    · rw [Cert.checkTree, cL, cR]
      rfl

lemma cast_val (n : Nat) : (n : Z).val = (n : Int) := by
  change (n : Int) - ↑(0 : Nat) = _
  simp

lemma decodeRoot (n : Nat) : toBox (rootBox n) = Cert.rootBox (n : Int) := by
  unfold rootBox Cert.rootBox
  simp only [toBox_mk, toI_mk, cast_val, Int.natCast_ediv, Int.natCast_add, Int.natCast_mul]
  rfl

end Sphere.Work.M341.Far.Fast
