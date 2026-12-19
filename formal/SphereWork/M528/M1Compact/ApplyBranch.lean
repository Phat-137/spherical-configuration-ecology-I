import SphereWork.M528.M1Compact.ShapeGap

/-!
# Conditional shape-annulus gap from a family of `LocalData`

Combines `EH_annulus_gap_chart` (chart-ball `EH` gap from `D3.LocalData`) with
`hgap_shape_of_chart_gap` (chart ball to shape annulus).  The remaining
hypotheses are exactly the explicit radius inequalities for the `LocalData`
constants on the moving window.
-/

set_option maxHeartbeats 4000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M1Compact

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.M3P
open Sphere.Proofs.M528Work.M4
open Sphere.Proofs.M528Work.D3

/-- Shape-annulus energy gap for a branch family, assuming a `LocalData`
package whose constants satisfy the explicit linear radius bounds on the
critical window. -/
theorem hgap_shape_of_localData_family
    {Z : ℝ → Points 7} {M : ℝ → ℝ} {Lf : ℝ → Vec 11 →ₗ[ℝ] Points 7}
    {c : ℝ} (hc : 0 < c) {s1 s2 : ℝ → ℝ}
    {ρ C CL : ℝ} (hρ : 0 < ρ) (hC : 0 < C) (hCL : 0 < CL)
    {δc : ℝ} (hδc : 0 < δc)
    (hZunit : ∀ δ, 0 < δ → δ < δc → ∀ i, ‖Z δ i‖ = 1)
    (hLup : ∀ δ, 0 < δ → δ < δc → ∀ x : Vec 11, ‖Lf δ x‖ ≤ CL * ‖x‖)
    (hchart : ∀ δ, 0 < δ → δ < δc → ∀ Y : Points 7, Configuration Y →
      dist (shape Y) (shape (Z δ)) < ρ →
      ∃ x : Vec 11, ‖x‖ ≤ C * dist (shape Y) (shape (Z δ)) ∧
        shape Y = shape (chartMap (Z δ) (Lf δ) x))
    {κ1 : ℝ} (hκ1 : 0 < κ1) {δg : ℝ} (hδg : 0 < δg)
    (hdata : ∀ δ, 0 < δ → δ < δg →
      ∃ D : LocalData 11 49,
        D.K = Set.Icc (s1 δ) (s2 δ) ∧
        D.g = gFam (Z δ) (Lf δ) ∧
        D.a = aFam (Z δ) (Lf δ) (M δ) ∧
        D.c = c ∧
        κ1 * δ ≤ D.r0 ∧
        (∀ s ∈ D.K, ∀ ξ ∈ Metric.closedBall (0 : Vec 11) (κ1 * δ), ∀ v : Vec 11,
          (D.c1 / 8) * ‖v‖ ^ 2 -
              2 * D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 v) ^ 2) ≤
            hessAt (Sphere.Proofs.M528Work.M5.LfunD D s) ξ v) ∧
        2 * D.Kcoer * (49 : ℝ) * (D.A2 * (κ1 * δ)) ^ 2 ≤ D.c1 / 32 ∧
        D.A1 * (κ1 * δ) ≤ D.lmin / (8 * (D.Kcoer + 1))) :
    ∃ κg > 0, ∃ δ3 > 0, ∀ δ, 0 < δ → δ < δ3 → ∀ r0 > 0, r0 ≤ κg * δ →
      ∃ H0 : ℝ, ∀ H ≥ H0, ∀ s ∈ Set.Icc (s1 δ) (s2 δ), ∀ Y : Points 7,
        Configuration Y →
        r0 ≤ dist (shape Y) (shape (Z δ)) →
        dist (shape Y) (shape (Z δ)) ≤ κg * δ →
        EH (softExp s) (M δ) c H (Z δ) < EH (softExp s) (M δ) c H Y := by
  refine hgap_shape_of_chart_gap (Z := Z) (M := M) (Lf := Lf) hc hρ hC hCL hδc
    hZunit hLup hchart hκ1 hδg ?_
  intro δ hδ hδlt r0 hr0pos hr0le
  obtain ⟨D, hDK, hDg, hDa, hDc, hRr0, hHlow, hRrec, hRlip⟩ := hdata δ hδ hδlt
  have hRpos : 0 < κ1 * δ := mul_pos hκ1 hδ
  obtain ⟨H0, hH0pos, hgap⟩ :=
    EH_annulus_gap_chart (Z := Z δ) (L := Lf δ) (M := M δ) (c := c)
      D hDg hDa hDc hRpos hr0pos hr0le hRr0 hHlow hRrec hRlip
  refine ⟨H0, ?_⟩
  intro H hH s hs x hxlo hxhi
  exact hgap H hH s (by rw [hDK]; exact hs) x hxlo hxhi

end Sphere.Proofs.M528Work.M1Compact
