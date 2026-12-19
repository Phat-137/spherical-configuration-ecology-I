import SphereTasks.Part5
import SphereWork.M528.M3P.Global
import SphereWork.M528.M4.ChartBounds
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.ContinuousOn
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Compactness and uniform-margin lemmas for the M528 annular gap

This file packages elementary but reusable facts:

* a positive continuous function on a compact product attains a positive
  minimum (hence a uniform margin);
* the quotient shape map is 1-Lipschitz;
* the energy of `softExp s` is jointly continuous on `(K × A)` for an exponent
  set `K` avoiding `0`;
* pointwise strict energy comparison on a compact family of configurations
  upgrades to a uniform additive margin, uniform in the exponent parameter.
-/

set_option maxHeartbeats 800000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M1Compact

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.M3P

/-- A continuous positive function on a nonempty compact product has a uniform
positive lower bound. -/
lemma compact_pos_margin {X : Type*} [TopologicalSpace X]
    {K : Set ℝ} {A : Set X} (hK : IsCompact K) (hA : IsCompact A)
    (hne : (K ×ˢ A).Nonempty) {g : ℝ × X → ℝ}
    (hg : ContinuousOn g (K ×ˢ A))
    (hpos : ∀ p ∈ K ×ˢ A, 0 < g p) :
    ∃ ε > 0, ∀ p ∈ K ×ˢ A, ε ≤ g p := by
  obtain ⟨p0, hp0, hmin⟩ := (hK.prod hA).exists_isMinOn hne hg
  exact ⟨g p0, hpos p0 hp0, fun p hp => hmin hp⟩

/-- The quotient shape map is 1-Lipschitz for the supremum norm on points. -/
lemma dist_shape_le_norm (Y Y' : Points 7) :
    dist (shape Y) (shape Y') ≤ ‖Y - Y'‖ := by
  refine (shape_dist_le_iff Y Y' (norm_nonneg _)).mpr ?_
  refine ⟨LinearIsometryEquiv.refl ℝ E, Equiv.refl _, fun i => ?_⟩
  simpa using norm_le_pi_norm (Y - Y') i

/-- The quotient shape map is continuous. -/
lemma continuous_shape : Continuous (fun Y : Points 7 => shape Y) := by
  rw [Metric.continuous_iff]
  intro Y ε hε
  refine ⟨ε, hε, fun Y' hY' => ?_⟩
  rw [dist_comm Y' Y] at hY'
  rw [dist_comm (shape Y') (shape Y)]
  calc dist (shape Y) (shape Y') ≤ ‖Y - Y'‖ := dist_shape_le_norm Y Y'
    _ = dist Y Y' := by rw [dist_eq_norm]
    _ < ε := hY'

/-- Distance to a fixed shape is continuous. -/
lemma continuous_shape_dist (Z : Points 7) :
    Continuous (fun Y : Points 7 => dist (shape Y) (shape Z)) :=
  continuous_shape.dist continuous_const

/-- Continuity of the scalar `softExp` kernel in the exponent, away from `0`. -/
lemma continuousAt_softExp_joint {s t : ℝ} (hs : s ≠ 0) :
    ContinuousAt (fun q : ℝ × ℝ => softExp q.1 q.2) (s, t) :=
  (Sphere.Proofs.M528Work.M4.softExp_joint_contDiffAt (n := 1) hs).continuousAt

/-- Joint continuity of the soft-exponential energy on `K × A`, where `0 ∉ K`. -/
lemma continuousOn_energy_softExp {K : Set ℝ} {A : Set (Points 7)}
    (hK0 : ∀ s ∈ K, s ≠ 0) :
    ContinuousOn (fun p : ℝ × Points 7 => Energy (dot (softExp p.1)) p.2)
      (K ×ˢ A) := by
  intro p hp
  have hs : p.1 ≠ 0 := hK0 p.1 hp.1
  have hterm : ∀ i j : Fin 7,
      ContinuousAt (fun q : ℝ × Points 7 => softExp q.1 ⟪q.2 i, q.2 j⟫) p := by
    intro i j
    unfold softExp
    have hi : Continuous (fun q : ℝ × Points 7 => q.2 i) :=
      (continuous_apply (A := fun _ : Fin 7 => E) i).comp continuous_snd
    have hj : Continuous (fun q : ℝ × Points 7 => q.2 j) :=
      (continuous_apply (A := fun _ : Fin 7 => E) j).comp continuous_snd
    have hinner : ContinuousAt (fun q : ℝ × Points 7 => ⟪q.2 i, q.2 j⟫) p :=
      (hi.inner hj).continuousAt
    have hprod : ContinuousAt (fun q : ℝ × Points 7 =>
        q.1 * ⟪q.2 i, q.2 j⟫) p := continuousAt_fst.mul hinner
    have hexp : ContinuousAt (fun q : ℝ × Points 7 =>
        Real.exp (q.1 * ⟪q.2 i, q.2 j⟫)) p :=
      Real.continuous_exp.continuousAt.comp hprod
    have hnum : ContinuousAt (fun q : ℝ × Points 7 =>
        Real.exp (q.1 * ⟪q.2 i, q.2 j⟫) - 1) p :=
      hexp.sub continuousAt_const
    exact hnum.div continuousAt_fst hs
  have hinner_sum : ∀ i : Fin 7,
      ContinuousAt (fun q : ℝ × Points 7 =>
        ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
          softExp q.1 ⟪q.2 i, q.2 j⟫) p := by
    intro i
    have hall : ∀ T : Finset (Fin 7),
        ContinuousAt (fun q : ℝ × Points 7 =>
          ∑ j ∈ T, softExp q.1 ⟪q.2 i, q.2 j⟫) p := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
          simpa using continuousAt_const (x := p) (y := (0 : ℝ))
      | insert j S hj ih =>
          have hsum := (hterm i j).add ih
          convert hsum using 1
          funext q
          rw [Finset.sum_insert hj]
          simp only [Pi.add_apply]
    exact hall _
  have houter : ContinuousAt (fun q : ℝ × Points 7 =>
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
        softExp q.1 ⟪q.2 i, q.2 j⟫) p := by
    have hall : ∀ T : Finset (Fin 7),
        ContinuousAt (fun q : ℝ × Points 7 =>
          ∑ i ∈ T, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
            softExp q.1 ⟪q.2 i, q.2 j⟫) p := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
          simpa using continuousAt_const (x := p) (y := (0 : ℝ))
      | insert i S hi ih =>
          have hsum := (hinner_sum i).add ih
          convert hsum using 1
          funext q
          rw [Finset.sum_insert hi]
          simp only [Pi.add_apply]
    exact hall _
  exact houter.continuousWithinAt

/-- Pointwise strict energy comparison on a compact family upgrades to a
uniform additive margin, uniform in the exponent parameter. -/
theorem energy_margin_compact {K : Set ℝ} (hK : IsCompact K) (hKne : K.Nonempty)
    (hK0 : ∀ s ∈ K, s ≠ 0) {Z : Points 7} {A : Set (Points 7)}
    (hA : IsCompact A) (hAne : A.Nonempty)
    (hpos : ∀ s ∈ K, ∀ Y ∈ A,
      Energy (dot (softExp s)) Z < Energy (dot (softExp s)) Y) :
    ∃ ε > 0, ∀ s ∈ K, ∀ Y ∈ A,
      Energy (dot (softExp s)) Z + ε ≤ Energy (dot (softExp s)) Y := by
  let g : ℝ × Points 7 → ℝ := fun p =>
    Energy (dot (softExp p.1)) p.2 - Energy (dot (softExp p.1)) Z
  have hcont : ContinuousOn g (K ×ˢ A) := by
    have h1 := continuousOn_energy_softExp (K := K) (A := A) hK0
    have h1Z := continuousOn_energy_softExp (K := K) (A := {Z}) hK0
    have h2 : ContinuousOn (fun p : ℝ × Points 7 => Energy (dot (softExp p.1)) Z)
        (K ×ˢ A) := by
      have hmap_cont : Continuous (fun p : ℝ × Points 7 => (p.1, Z)) :=
        continuous_fst.prodMk continuous_const
      have hmaps : Set.MapsTo (fun p : ℝ × Points 7 => (p.1, Z))
          (K ×ˢ A) (K ×ˢ ({Z} : Set (Points 7))) := by
        intro p hp
        exact ⟨hp.1, rfl⟩
      have hcomp := h1Z.comp hmap_cont.continuousOn hmaps
      simpa [Function.comp_def] using hcomp
    exact h1.sub h2
  have hne : (K ×ˢ A).Nonempty := by
    obtain ⟨s, hs⟩ := hKne
    obtain ⟨Y, hY⟩ := hAne
    exact ⟨(s, Y), hs, hY⟩
  have hgp : ∀ p ∈ K ×ˢ A, 0 < g p := by
    rintro ⟨s, Y⟩ ⟨hs, hY⟩
    dsimp [g]
    exact sub_pos.mpr (hpos s hs Y hY)
  obtain ⟨ε, hεpos, hε⟩ := compact_pos_margin hK hA hne hcont hgp
  refine ⟨ε, hεpos, fun s hs Y hY => ?_⟩
  have h := hε (s, Y) ⟨hs, hY⟩
  dsimp [g] at h
  linarith

end Sphere.Proofs.M528Work.M1Compact
