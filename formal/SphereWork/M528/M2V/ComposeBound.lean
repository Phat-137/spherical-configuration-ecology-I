import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Composition

/-!
# Iterated derivative bounds for affine compositions

If `g` is `C^4` on an open set `s` and `p0 + L u ∈ s`, then the fourth
iterated derivative of `u ↦ g (p0 + L u)` is bounded by the fourth derivative
of `g` at `p0 + L u` times `‖L‖⁴`.
-/

set_option maxHeartbeats 2000000

noncomputable section
open scoped Topology BigOperators Filter
open Filter Set

namespace Sphere.Proofs.M528Work.M2V

/-- Analyticity of an affine composition. -/
lemma analyticAt_comp_affine
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → ℝ} {p0 : F} {L : E →L[ℝ] F} {x : E}
    (hg : AnalyticAt ℝ g (p0 + L x)) :
    AnalyticAt ℝ (fun u : E => g (p0 + L u)) x := by
  have hlin : AnalyticAt ℝ (fun u : E => p0 + L u) x :=
    analyticAt_const.add (L.analyticAt x)
  have h := hg.comp_of_eq hlin (by simp)
  simpa [Function.comp_def] using h

/-- Fourth-derivative norm bound for an affine composition. -/
lemma norm_iteratedFDeriv_four_comp_affine_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → ℝ} {s : Set F} (hs : IsOpen s) (hg : ContDiffOn ℝ 4 g s)
    {p0 : F} {L : E →L[ℝ] F} {x : E} (hx : p0 + L x ∈ s) :
    ‖iteratedFDeriv ℝ 4 (fun u : E => g (p0 + L u)) x‖ ≤
      ‖iteratedFDeriv ℝ 4 g (p0 + L x)‖ * ‖L‖ ^ 4 := by
  let s1 : Set F := {q | p0 + q ∈ s}
  have hs1 : IsOpen s1 :=
    (continuous_const.add continuous_id).isOpen_preimage s hs
  let Φ : F → ℝ := fun q => g (p0 + q)
  have hΦ : ContDiffOn ℝ 4 Φ s1 := by
    refine hg.comp (contDiffOn_const.add contDiffOn_id) ?_
    intro q hq
    exact hq
  have hx1 : L x ∈ s1 := hx
  have hxpre : x ∈ L ⁻¹' s1 := hx1
  have hpre_open : IsOpen (L ⁻¹' s1) := hs1.preimage L.continuous
  have hcomp := ContinuousLinearMap.iteratedFDerivWithin_comp_right (𝕜 := ℝ)
    (f := Φ) (s := s1) L hΦ hs1.uniqueDiffOn hpre_open.uniqueDiffOn
    (x := x) hx1 (i := 4) (by norm_num)
  have hleft : iteratedFDerivWithin ℝ 4 (Φ ∘ L) (L ⁻¹' s1) x =
      iteratedFDeriv ℝ 4 (Φ ∘ L) x :=
    (iteratedFDerivWithin_of_isOpen 4 hpre_open) hxpre
  have hright : iteratedFDerivWithin ℝ 4 Φ s1 (L x) =
      iteratedFDeriv ℝ 4 Φ (L x) :=
    (iteratedFDerivWithin_of_isOpen 4 hs1) hx1
  have hshift : iteratedFDeriv ℝ 4 Φ (L x) =
      iteratedFDeriv ℝ 4 g (p0 + L x) := by
    have h := iteratedFDerivWithin_comp_add_left (𝕜 := ℝ) (f := g)
      (n := 4) (a := p0) (x := L x) (s := Set.univ)
    simpa [Φ, iteratedFDerivWithin_univ] using h
  have hformula : iteratedFDeriv ℝ 4 (fun u : E => g (p0 + L u)) x =
      (iteratedFDeriv ℝ 4 g (p0 + L x)).compContinuousLinearMap (fun _ : Fin 4 => L) := by
    have hfun : (fun u : E => g (p0 + L u)) = Φ ∘ L := rfl
    rw [hfun, ← hleft, hcomp, hright, hshift]
  rw [hformula]
  calc ‖(iteratedFDeriv ℝ 4 g (p0 + L x)).compContinuousLinearMap (fun _ : Fin 4 => L)‖
      ≤ ‖iteratedFDeriv ℝ 4 g (p0 + L x)‖ * ∏ _i : Fin 4, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ 4 g (p0 + L x)‖ * ‖L‖ ^ 4 := by simp [Finset.prod_const]

end Sphere.Proofs.M528Work.M2V
