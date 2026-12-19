import SphereWork.M721.PackedPathCertificate
import SphereWork.M721.RetainedTracePath

/-! Composable coverage certificates without evaluating the entire
adaptive trace at once. A fork proves equality of the two children
to exact midpoint halves and combines previously checked subtrees.
This permits independent kernels to verify small, literal leaf groups. -/
namespace Sphere.Proofs.M721Work.TickForce.HintedCover

inductive ProofCover (outer : Bool) : PackedBox → Prop
  | excluded (B) : isExcluded outer B.view=true → ProofCover outer B
  | retained (B) : retainedBoxPass outer B.view=true → ProofCover outer B
  | fork (B : PackedBox) (axis : Fin 4) {L R : PackedBox} :
    B.left axis=L → B.right axis=R →
    ProofCover outer L → ProofCover outer R → ProofCover outer B

theorem proofCover_sound {outer : Bool} {B : PackedBox} {x : CubePoint}
    (C : ProofCover outer B)
    (excluded_sound : ∀ D, isExcluded outer D=true → D.Contains x → False)
    (hB : B.view.Contains x) :
    ∃ D : CubeBox, D.Contains x ∧ retainedBoxPass outer D=true := by
  induction C with
  | excluded D h => exact (excluded_sound D.view h hB).elim
  | retained D h => exact ⟨D.view,hB,h⟩
  | fork D i hL hR CL CR ihL ihR =>
    rcases split_cover hB i (splitCut D.view i) with hl | hr
    · have hx : (D.left i).view.Contains x := by
        rwa [PackedBox.view_left]
      rw [hL] at hx
      exact ihL hx
    · have hx : (D.right i).view.Contains x := by
        rwa [PackedBox.view_right]
      rw [hR] at hx
      exact ihR hx

lemma eq_of_leafKey {L R : PackedBox} (h : leafKey L=leafKey R) : L=R := by
  simpa only [leafBox_key] using congrArg leafBox h

theorem proofCover_fork_checked {outer : Bool} {B L R : PackedBox} {i : Fin 4}
    (hL : leafKey (B.left i)=leafKey L) (hR : leafKey (B.right i)=leafKey R)
    (CL : ProofCover outer L) (CR : ProofCover outer R) : ProofCover outer B :=
  .fork B i (eq_of_leafKey hL) (eq_of_leafKey hR) CL CR

end Sphere.Proofs.M721Work.TickForce.HintedCover
