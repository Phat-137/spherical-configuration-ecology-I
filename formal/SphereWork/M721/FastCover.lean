import SphereWork.M721.FastForceSound
import SphereWork.M721.ProofCoverSound

/-! Fast witness-checked coverage certificates for the M721 middle and outer
domains, avoiding kernel `Nat.sqrt` and `Array`. -/
namespace Sphere.Proofs.M721Work.TickForce.FastCover
open Sphere.Tasks Sphere.Proofs.M721Work.TickForce HintedCover

inductive Cover (outer : Bool) : PackedBox → Prop
  | exclOuter (B : PackedBox) : outer = true → outerExcludedW B.view = true → Cover outer B
  | exclMid (B : PackedBox) (w : MidExclWitness) : outer = false → middleExcludedW B.view w = true → Cover outer B
  | ret (B : PackedBox) (W : RetW) : fastRetainedPassW outer B.view W = true → Cover outer B
  | fork (B : PackedBox) (axis : Fin 4) {L R : PackedBox} :
      B.left axis = L → B.right axis = R → Cover outer L → Cover outer R → Cover outer B

theorem fork_checked {outer : Bool} {B L R : PackedBox} {i : Fin 4}
    (hL : leafKey (B.left i) = leafKey L) (hR : leafKey (B.right i) = leafKey R)
    (CL : Cover outer L) (CR : Cover outer R) : Cover outer B :=
  .fork B i (eq_of_leafKey hL) (eq_of_leafKey hR) CL CR

theorem outer_sound {B : PackedBox} {ra rb ru rv x y z : ℝ}
    (C : Cover true B) (hB : B.view.Contains (outerPoint ra rb ru rv))
    (hQ : Configuration (fourFixed ra rb ru rv x y z))
    (hreg : fourCriticalRegion ra rb ru rv x y z)
    (hL : fourLarge ra rb ru rv x y z)
    (hne : ¬ (x = 0 ∧ y = 0 ∧ z = 0)) :
    ∃ P N db : ℝ,
      let Q := fourFixed ra rb ru rv x y z
      let V := prescribedSpeed ra rb ru rv x y z P N db
      (∀ n, 0 ≤ edgePowerD Q V n) ∧ 0 < edgePowerD Q V 1 := by
  induction C with
  | exclOuter D _ he => exact (outerExcludedW_sound hB hL he).elim
  | exclMid _ _ hf _ => exact absurd hf (by decide)
  | ret D W hr => exact fastOuterRetainedPassW_sound hr hB hQ hreg hL hne
  | fork D i hL' hR' CL CR ihL ihR =>
    rcases split_cover hB i (splitCut D.view i) with hl | hr
    · have hx : (D.left i).view.Contains (outerPoint ra rb ru rv) := by rwa [PackedBox.view_left]
      rw [hL'] at hx; exact ihL hx
    · have hx : (D.right i).view.Contains (outerPoint ra rb ru rv) := by rwa [PackedBox.view_right]
      rw [hR'] at hx; exact ihR hx

theorem middle_sound {B : PackedBox} {ra rb ru rv x y z : ℝ}
    (C : Cover false B) (hB : B.view.Contains (middlePoint ra rb ru rv))
    (hQ : Configuration (fourFixed ra rb ru rv x y z))
    (hreg : fourCriticalRegion ra rb ru rv x y z)
    (hM : fourMiddle ra rb ru rv x y z)
    (hne : ¬ (x = 0 ∧ y = 0 ∧ z = 0)) :
    ∃ P N db : ℝ,
      let Q := fourFixed ra rb ru rv x y z
      let V := prescribedSpeed ra rb ru rv x y z P N db
      (∀ n, 0 ≤ edgePowerD Q V n) ∧ 0 < edgePowerD Q V 1 := by
  induction C with
  | exclOuter _ ht _ => exact absurd ht (by decide)
  | exclMid D w _ he =>
    exact (middleExcludedW_sound hB hreg.1 hreg.2.1 hM
      hreg.2.2.2.2.2.2.2.1 hreg.2.2.2.2.2.2.2.2.1 hreg.2.2.2.2.2.2.2.2.2.1 he).elim
  | ret D W hr => exact fastMiddleRetainedPassW_sound hr hB hQ hreg hM hne
  | fork D i hL' hR' CL CR ihL ihR =>
    rcases split_cover hB i (splitCut D.view i) with hl | hr
    · have hx : (D.left i).view.Contains (middlePoint ra rb ru rv) := by rwa [PackedBox.view_left]
      rw [hL'] at hx; exact ihL hx
    · have hx : (D.right i).view.Contains (middlePoint ra rb ru rv) := by rwa [PackedBox.view_right]
      rw [hR'] at hx; exact ihR hx

end Sphere.Proofs.M721Work.TickForce.FastCover
