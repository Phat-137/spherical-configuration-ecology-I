import SphereWork.M528.M527.GapEdges
import SphereWork.M528.M527.SlackChart
import SphereWork.M528.M3Inv.SlackCoordinates

/-!
# Exact slack-coordinate / contact identities at the mirror vertex

The two non-`S9f` vertex contacts `(2,6)` and `(2,4)` are exactly the two
slack coordinates of the facet parametrization.  These identities identify
cap-feasibility of the two new contacts with the nonnegative slack quadrant
used in the facet energy gap.
-/

set_option maxHeartbeats 800000

noncomputable section
open scoped Topology BigOperators RealInnerProductSpace
open Filter Set

namespace Sphere.Proofs.M528Work.Cert

open Sphere Sphere.Tasks Sphere.Proofs.M527Work

/-- First slack coordinate equals `M - ⟪2,6⟫` on the facet. -/
lemma slackMap_snd_fst_eq_inner26 (p : Facet) :
    (slackMap p).2.1 =
      (codeM + p.1) -
        ⟪gapPoints (codeM + p.1) (facetPoint p.2.1 p.2.2) 2,
          gapPoints (codeM + p.1) (facetPoint p.2.1 p.2.2) 6⟫ := by
  change -movingLowerGap codeM 1 (facetLift p) = _
  rw [movingLowerGap, facetLift_apply]
  simp only
  rw [lowerChord_one (codeM + p.1) (facetPoint p.2.1 p.2.2) (facetPoint_sum _ _)]
  ring

/-- Second slack coordinate equals `M - ⟪2,4⟫` on the facet. -/
lemma slackMap_snd_snd_eq_inner24 (p : Facet) :
    (slackMap p).2.2 =
      (codeM + p.1) -
        ⟪gapPoints (codeM + p.1) (facetPoint p.2.1 p.2.2) 2,
          gapPoints (codeM + p.1) (facetPoint p.2.1 p.2.2) 4⟫ := by
  change -movingLowerGap codeM 2 (facetLift p) = _
  rw [movingLowerGap, facetLift_apply]
  simp only
  rw [lowerChord_two (codeM + p.1) (facetPoint p.2.1 p.2.2) (facetPoint_sum _ _)]
  ring

/-- Cap-feasibility of the two new vertex contacts is equivalent to
nonnegativity of the two slack coordinates. -/
lemma slackMap_nonneg_iff_new_contacts (p : Facet) :
    (0 ≤ (slackMap p).2.1 ∧ 0 ≤ (slackMap p).2.2) ↔
      (⟪gapPoints (codeM + p.1) (facetPoint p.2.1 p.2.2) 2,
          gapPoints (codeM + p.1) (facetPoint p.2.1 p.2.2) 6⟫ ≤ codeM + p.1 ∧
        ⟪gapPoints (codeM + p.1) (facetPoint p.2.1 p.2.2) 2,
          gapPoints (codeM + p.1) (facetPoint p.2.1 p.2.2) 4⟫ ≤ codeM + p.1) := by
  rw [slackMap_snd_fst_eq_inner26, slackMap_snd_snd_eq_inner24]
  constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- For a point whose slack map equals `(δ, q)`, the first slack component is
the `(2,6)`-contact gap. -/
lemma slackMap_eq_pair_inner26 {p : Facet} {δ : ℝ} {q : ℝ × ℝ}
    (hp : slackMap p = (δ, q)) :
    q.1 = (codeM + δ) -
      ⟪gapPoints (codeM + δ) (facetPoint p.2.1 p.2.2) 2,
        gapPoints (codeM + δ) (facetPoint p.2.1 p.2.2) 6⟫ := by
  have h1 : p.1 = δ := by
    have := congrArg Prod.fst hp
    simpa [slackMap] using this
  have h2 := slackMap_snd_fst_eq_inner26 p
  rw [h1] at h2
  have h3 : (slackMap p).2.1 = q.1 := by rw [hp]
  rw [← h3]
  exact h2

/-- For a point whose slack map equals `(δ, q)`, the second slack component is
the `(2,4)`-contact gap. -/
lemma slackMap_eq_pair_inner24 {p : Facet} {δ : ℝ} {q : ℝ × ℝ}
    (hp : slackMap p = (δ, q)) :
    q.2 = (codeM + δ) -
      ⟪gapPoints (codeM + δ) (facetPoint p.2.1 p.2.2) 2,
        gapPoints (codeM + δ) (facetPoint p.2.1 p.2.2) 4⟫ := by
  have h1 : p.1 = δ := by
    have := congrArg Prod.fst hp
    simpa [slackMap] using this
  have h2 := slackMap_snd_snd_eq_inner24 p
  rw [h1] at h2
  have h3 : (slackMap p).2.2 = q.2 := by rw [hp]
  rw [← h3]
  exact h2

end Sphere.Proofs.M528Work.Cert
