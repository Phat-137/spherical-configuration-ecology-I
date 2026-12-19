import SphereWork.M528.M8.FinalConditional

/-!
# Splitting the uniform local type theorem into its two branches

`D1.uniform_local_type_branches` is the conjunction of two statements, one
for the centre branch `Zc` and one for the mirror-vertex branch `Zv`.  This
file isolates them as `CenterLocalType` and `VertexLocalType` and shows that
their conjunction is exactly `LocalTypeInterface`; hence `M528` follows from
any pair of branch-local theorems (by any proof method), and likewise from the
two annulus energy gaps.
-/

set_option maxHeartbeats 800000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M8

open Sphere Sphere.Tasks
open Sphere.Proofs.M528Work

/-- Centre branch local type statement on the moving critical window. -/
def CenterLocalType (c : ℝ) (hM523 : M523) (hM524 : M524) : Prop :=
  ∃ κ > 0, ∃ δ0 > 0, ∀ δ, 0 < δ → δ < δ0 →
    ∃ H0 : ℝ, ∀ H ≥ H0,
      ∀ s ∈ Set.Icc (sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ)
        (sevenThreshold + (sevenRho0 hM523 hM524 + 1) * δ),
      ∀ Y : Points 7, Minimum (dot (cappedPot (softExp s) (codeM + δ) c H)) Y →
        dist (shape Y) (shape (Sphere.Proofs.M526Work.center (codeM + δ))) < κ * δ →
        HasType Y C3v [1, 3, 3]

/-- Vertex branch local type statement on the moving critical window. -/
def VertexLocalType (c : ℝ) (hM523 : M523) (hM524 : M524) : Prop :=
  ∃ κ > 0, ∃ δ0 > 0, ∀ δ, 0 < δ → δ < δ0 →
    ∃ H0 : ℝ, ∀ H ≥ H0,
      ∀ s ∈ Set.Icc (sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ)
        (sevenThreshold + (sevenRho0 hM523 hM524 + 1) * δ),
      ∀ Y : Points 7, Minimum (dot (cappedPot (softExp s) (codeM + δ) c H)) Y →
        dist (shape Y) (shape (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)))) < κ * δ →
        HasType Y Cs [1, 1, 1, 2, 2]

/-- The interface theorem `D1.uniform_local_type_branches` follows from the two
branch statements (uniformity constants combined by `min`/`max`). -/
theorem localTypeInterface_of_branches
    {c : ℝ} {hM523 : M523} {hM524 : M524}
    (hc : CenterLocalType c hM523 hM524) (hv : VertexLocalType c hM523 hM524) :
    LocalTypeInterface c hM523 hM524 := by
  obtain ⟨κc, hκc, δc, hδc, hCc⟩ := hc
  obtain ⟨κv, hκv, δv, hδv, hCv⟩ := hv
  refine ⟨min κc κv, lt_min hκc hκv, min δc δv, lt_min hδc hδv, ?_⟩
  intro δ hδ hδlt
  dsimp only
  have hδc' : δ < δc := lt_of_lt_of_le hδlt (min_le_left _ _)
  have hδv' : δ < δv := lt_of_lt_of_le hδlt (min_le_right _ _)
  obtain ⟨Hc, hHc⟩ := hCc δ hδ hδc'
  obtain ⟨Hv, hHv⟩ := hCv δ hδ hδv'
  refine ⟨max Hc Hv, ?_⟩
  intro H hH s hs Y hY
  have hHc' : H ≥ Hc := le_trans (le_max_left _ _) hH
  have hHv' : H ≥ Hv := le_trans (le_max_right _ _) hH
  constructor
  · intro hdist
    exact hHc H hHc' s hs Y hY (lt_of_lt_of_le hdist
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hδ.le))
  · intro hdist
    exact hHv H hHv' s hs Y hY (lt_of_lt_of_le hdist
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hδ.le))

/-- `M528` from the two branch statements and the eleven task hypotheses. -/
theorem verifiedM528_of_branches
    (hcenter : ∀ (hM523 : M523) (hM524 : M524) {c : ℝ}, 0 < c → CenterLocalType c hM523 hM524)
    (hvertex : ∀ (hM523 : M523) (hM524 : M524) {c : ℝ}, 0 < c → VertexLocalType c hM523 hM524)
    (hM507 : M507) (hM509 : M509) (hM512 : M512)
    (hM518 : M518) (hM520 : M520) (hM521 : M521)
    (hM523 : M523) (hM524 : M524) (hM525 : M525)
    (hM526 : M526) (hM527 : M527) : M528 :=
  verifiedM528_of_local
    (fun hM523 hM524 {c} hc =>
      localTypeInterface_of_branches (hcenter hM523 hM524 hc) (hvertex hM523 hM524 hc))
    hM507 hM509 hM512 hM518 hM520 hM521 hM523 hM524 hM525 hM526 hM527

end Sphere.Proofs.M528Work.M8
