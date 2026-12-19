import SphereWork.M528.M3P.Smooth
import SphereWork.M528.M3P.Slice
import SphereSpace

/-!
# Quantitative slice-chart representation at a fixed configuration

At any fixed configuration `X` with a controlled linear parametrization `L` of
`normalSlice X`, every configuration whose shape is sufficiently close to
`shape X` is, up to an orthogonal transformation and a permutation, of the form
`chartMap X L z` for some `z : Vec 11` whose norm is linearly controlled by the
shape distance.
-/

set_option maxHeartbeats 4000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.KKT

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.M3P

/-- Quantitative decoding: if `chart X L u = (Y, 0)` with `‖u‖ < 1`, then
`shape Y = shape (chartMap X L z)` for some `z` with `‖z‖ ≤ ‖u‖`. -/
lemma decode_quant {X : Points 7} {L : Vec 11 →ₗ[ℝ] Points 7}
    (hX : Configuration X)
    (hn : ∀ z, normalSlice X (L z))
    {Y : Points 7} (hY : Configuration Y) {u : Dom 7} (hu : ‖u‖ < 1)
    (he : chart X L u = (Y, 0)) :
    ∃ z : Vec 11, ‖z‖ ≤ ‖u‖ ∧ shape Y = shape (chartMap X L z) := by
  obtain ⟨R, hR⟩ := orthogonal (Q u) u.2.2.2 (congrArg Prod.snd he)
  have hu' : ‖u‖ < 1 := hu
  have hz_norm : ‖u.2.1‖ ≤ ‖u‖ := (norm_fst_le u.2).trans (norm_snd_le u)
  refine ⟨u.2.1, hz_norm, ?_⟩
  apply (shape_eq_iff Y (chartMap X L u.2.1)).mpr
  refine ⟨R, Equiv.refl _, fun i => ?_⟩
  have hi : Q u ((1+u.2.2.1 i) • point (X i) (L u.2.1 i)) = Y i :=
    congrFun (congrArg Prod.fst he) i
  have hRQ := hR ((1+u.2.2.1 i) • point (X i) (L u.2.1 i))
  rw [← hRQ] at hi
  have hpos : 0 < 1 + u.2.2.1 i := by
    have hmem : ‖u.2.2.1 i‖ < 1 := by
      rw [Prod.norm_def, Prod.norm_def, Prod.norm_def] at hu'
      simp only [max_lt_iff] at hu'
      exact (norm_le_pi_norm _ i).trans_lt (hu'.2.2.1.trans_le (le_refl 1))
    rw [Real.norm_eq_abs, abs_lt] at hmem
    linarith [hmem.1]
  have hlen := congrArg norm hi
  rw [R.norm_map, norm_smul, point_norm (hX.2 i) ((hn _).1 i), hY.2 i, mul_one,
    Real.norm_of_nonneg hpos.le] at hlen
  rw [hlen, one_smul] at hi
  simp only [chartMap, onSlice_eq, Equiv.refl_apply]
  exact hi.symm

/-- Quantitative local representation in a fixed slice chart. -/
theorem local_chart_quant {X : Points 7} {L : Vec 11 →ₗ[ℝ] Points 7}
    (hX : Configuration X) (hfull : FullRank X)
    (hL : Function.Injective L) (hn : ∀ z, normalSlice X (L z)) :
    ∃ δc > 0, ∃ C > 0, ∀ Y : Points 7, Configuration Y →
      dist (shape Y) (shape X) < δc →
      ∃ z : Vec 11, ‖z‖ ≤ C * dist (shape Y) (shape X) ∧
        shape Y = shape (chartMap X L z) := by
  obtain ⟨e, hF⟩ := inverse_chart (n := 7) hX hfull hL hn
  let g : Cod 7 → Dom 7 := hF.localInverse (chart X L) e 0
  have hg : HasStrictFDerivAt g ((e.symm : Cod 7 →L[ℝ] Dom 7)) (chart X L 0) := by
    have h := hF.to_localInverse
    simpa [g] using h
  have h0 : chart X L 0 = (X, 0) := chart_zero X L
  have hg0 : g (X, 0) = 0 := by
    have h := hF.localInverse_apply_image
    simpa [g, h0] using h
  have hsmall : ∀ᶠ y in 𝓝 (X, 0),
      ‖g y - g (X, 0) - (e.symm : Cod 7 →L[ℝ] Dom 7) (y - (X, 0))‖ ≤
        ‖y - (X, 0)‖ := by
    have hlit : (fun p : Cod 7 × Cod 7 =>
        g p.1 - g p.2 - (e.symm : Cod 7 →L[ℝ] Dom 7) (p.1 - p.2)) =o[𝓝 (chart X L 0, chart X L 0)]
        (fun p : Cod 7 × Cod 7 => p.1 - p.2) := hg.isLittleO
    rw [h0] at hlit
    have hiff := hlit.bound (by norm_num : (0:ℝ) < 1)
    let y0 : Cod 7 := (X, 0)
    have hcont : Tendsto (fun y : Cod 7 => (y, y0)) (𝓝 y0) (𝓝 (y0, y0)) :=
      (continuous_id.prodMk continuous_const).tendsto y0
    filter_upwards [hcont.eventually hiff] with y hy
    simpa [y0] using hy
  have hlipsch : ∀ᶠ y in 𝓝 (X, 0),
      ‖g y‖ ≤ (‖(e.symm : Cod 7 →L[ℝ] Dom 7)‖ + 1) * ‖y - (X, 0)‖ := by
    filter_upwards [hsmall] with y hy
    have h1 : g y = (g y - g (X, 0) - (e.symm) (y - (X, 0))) +
        (e.symm) (y - (X, 0)) := by rw [hg0]; abel
    calc ‖g y‖ = ‖(g y - g (X, 0) - (e.symm) (y - (X, 0))) +
          (e.symm) (y - (X, 0))‖ := congrArg norm h1
      _ ≤ ‖g y - g (X, 0) - (e.symm) (y - (X, 0))‖ + ‖(e.symm) (y - (X, 0))‖ :=
          norm_add_le _ _
      _ ≤ ‖y - (X, 0)‖ + ‖(e.symm : Cod 7 →L[ℝ] Dom 7)‖ * ‖y - (X, 0)‖ :=
          add_le_add hy (ContinuousLinearMap.le_opNorm _ _)
      _ = (‖(e.symm : Cod 7 →L[ℝ] Dom 7)‖ + 1) * ‖y - (X, 0)‖ := by ring
  have hright : ∀ᶠ y in 𝓝 (X, 0), chart X L (g y) = y := by
    have h := hF.eventually_right_inverse
    simpa [g, h0] using h
  obtain ⟨ε1, hε1pos, hε1⟩ := Metric.eventually_nhds_iff.mp hlipsch
  obtain ⟨ε2, hε2pos, hε2⟩ := Metric.eventually_nhds_iff.mp hright
  let C : ℝ := ‖(e.symm : Cod 7 →L[ℝ] Dom 7)‖ + 1
  have hCpos : 0 < C := by positivity
  let δc : ℝ := min (min ε1 ε2) (min 1 (1 / (2 * C)))
  have hδcpos : 0 < δc := by
    refine lt_min (lt_min hε1pos hε2pos) (lt_min zero_lt_one ?_)
    positivity
  refine ⟨δc, hδcpos, C, hCpos, ?_⟩
  intro Y hYc hdist
  have hdist' : dist (shape X) (shape Y) < δc := by rwa [dist_comm] at hdist
  obtain ⟨Q, σ, hQ⟩ := (shape_dist_le_iff X Y (r := dist (shape X) (shape Y)) dist_nonneg).mp le_rfl
  let Y' : Points 7 := fun i => Q (Y (σ i))
  have hY'c : Configuration Y' := by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · exact σ.injective (hYc.1 (Q.injective hij))
    · simp only [Y', LinearIsometryEquiv.norm_map]
      exact hYc.2 _
  have hY'close : ‖Y' - X‖ ≤ dist (shape Y) (shape X) := by
    have hle : ‖Y' - X‖ ≤ dist (shape X) (shape Y) := by
      refine (pi_norm_le_iff_of_nonneg dist_nonneg).mpr fun i => ?_
      rw [Pi.sub_apply]
      have hi : ‖Y' i - X i‖ = ‖X i - Q (Y (σ i))‖ := by
        simp [Y', norm_sub_rev]
      rw [hi]
      exact hQ i
    rwa [dist_comm (shape X) (shape Y)] at hle
  have hY'lt : ‖((Y', 0) : Cod 7) - ((X, 0) : Cod 7)‖ < δc := by
    have e1 : ((Y', 0) : Cod 7) - ((X, 0) : Cod 7) = (Y' - X, 0) := by ext <;> simp
    rw [e1, Prod.norm_def]
    simp only [norm_zero, max_eq_left (norm_nonneg _)]
    exact lt_of_le_of_lt hY'close hdist
  have hlt1 : ‖((Y', 0) : Cod 7) - ((X, 0) : Cod 7)‖ < ε1 :=
    lt_of_lt_of_le hY'lt ((min_le_left _ _).trans (min_le_left _ _))
  have hlt2 : ‖((Y', 0) : Cod 7) - ((X, 0) : Cod 7)‖ < ε2 :=
    lt_of_lt_of_le hY'lt ((min_le_left _ _).trans (min_le_right _ _))
  have hlt_one : ‖((Y', 0) : Cod 7) - ((X, 0) : Cod 7)‖ < 1 :=
    lt_of_lt_of_le hY'lt ((min_le_right _ _).trans (min_le_left _ _))
  have hlt_C : ‖((Y', 0) : Cod 7) - ((X, 0) : Cod 7)‖ < 1 / (2 * C) :=
    lt_of_lt_of_le hY'lt ((min_le_right _ _).trans (min_le_right _ _))
  let u : Dom 7 := g (Y', 0)
  have hu_bound : ‖u‖ ≤ C * dist (shape Y) (shape X) := by
    have h := hε1 hlt1
    have hnorm : ‖((Y', 0) : Cod 7) - ((X, 0) : Cod 7)‖ = ‖Y' - X‖ := by
      have e1 : ((Y', 0) : Cod 7) - ((X, 0) : Cod 7) = (Y' - X, 0) := by ext <;> simp
      rw [e1, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    rw [hnorm] at h
    exact h.trans (mul_le_mul_of_nonneg_left hY'close hCpos.le)
  have hu_lt_one : ‖u‖ < 1 := by
    have hd_lt : dist (shape Y) (shape X) < 1 / (2 * C) :=
      lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _))
    have hmul : C * dist (shape Y) (shape X) < C * (1 / (2 * C)) :=
      mul_lt_mul_of_pos_left hd_lt hCpos
    have hhalf : C * (1 / (2 * C)) = 1 / 2 := by field_simp [hCpos.ne']
    exact lt_of_le_of_lt hu_bound (by linarith)
  have hchart : chart X L u = (Y', 0) := by
    have h := hε2 hlt2
    simpa [u] using h
  obtain ⟨z, hz, hshape⟩ := decode_quant hX hn hY'c hu_lt_one hchart
  refine ⟨z, ?_, ?_⟩
  · exact hz.trans hu_bound
  · have hY'Y : shape Y' = shape Y := (shape_eq_iff Y' Y).mpr ⟨Q, σ, fun i => rfl⟩
    rw [← hY'Y]
    exact hshape

end Sphere.Proofs.M528Work.KKT
