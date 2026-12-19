import SphereWork.M614.Second
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! A trial point with stable gradient of order higher than five suffices.
On the segment from the trial point to the true minimizer we only need
curvature in the limiting direction of this particular segment. -/
noncomputable section
open scoped RealInnerProductSpace Topology
open Filter
namespace Sphere.Proofs.M614Work
open Sphere.Tasks

open Set

private theorem mono_criterion {g g' : ℝ → ℝ} {a : ℝ}
    (h : ∀ s ∈ Icc 0 a, HasDerivAt g (g' s) s)
    (hp : ∀ s ∈ Icc 0 a, 0 ≤ g' s) : MonotoneOn g (Icc 0 a) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun s hs => (h s hs).continuousAt.continuousWithinAt)
    (f' := g') (fun s hs => (h s (interior_subset hs)).hasDerivWithinAt) ?_
  exact fun s hs => hp s (interior_subset hs)

private theorem parabola {F G K : ℝ → ℝ} {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (hF : ∀ s ∈ Icc 0 a, HasDerivAt F (G s) s)
    (hG : ∀ s ∈ Icc 0 a, HasDerivAt G (K s) s)
    (hK : ∀ s ∈ Icc 0 a, c ≤ K s) :
    c * (F 0 - F a) ≤ (G 0)^2 := by
  have h0 : (0:ℝ) ∈ Icc 0 a := left_mem_Icc.mpr ha
  have h1 : a ∈ Icc 0 a := right_mem_Icc.mpr ha
  have hmono : MonotoneOn (fun s => G s - c*s) (Icc 0 a) := by
    apply mono_criterion (g' := fun s => K s - c)
    · intro s hs
      simpa only [mul_one] using! (hG s hs).sub ((hasDerivAt_id' s).const_mul c)
    · exact fun s hs => sub_nonneg.mpr (hK s hs)
  have hpar : MonotoneOn (fun s => F s - G 0*s - c/2*s^2) (Icc 0 a) := by
    apply mono_criterion (g' := fun s => G s - G 0 - c/2*(2*s))
    · intro s hs
      have h := hasDerivAt_id' s
      simpa using! ((hF s hs).sub (h.const_mul (G 0))).sub ((h.pow 2).const_mul (c/2))
    · intro s hs
      have := hmono h0 hs hs.1
      dsimp at this
      linarith
  have h := hpar h0 h1 ha
  dsimp at h
  nlinarith only [mul_le_mul_of_nonneg_left h hc.le, sq_nonneg (G 0 + c*a), sq_nonneg (G 0)]

def curvature (b : Bool) (p u : Points 7) := fderiv ℝ (fderiv ℝ (H b)) p u u

theorem segment_bound (b : Bool) (p u : Points 7) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (h : ∀ s ∈ Icc 0 a, ContDiffAt ℝ 2 (H b) (p + s • u) ∧ c ≤ curvature b (p + s • u) u) :
    c * (H b p - H b (p + a • u)) ≤ (fderiv ℝ (H b) p u)^2 := by
  let F (s : ℝ) := H b (p + s • u)
  let G (s : ℝ) := fderiv ℝ (H b) (p + s • u) u
  let K (s : ℝ) := curvature b (p + s • u) u
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ => p + r • u) u s := by
    simpa using! ((hasDerivAt_id' s).smul_const u).const_add p
  have hf (s : ℝ) (hs : s ∈ Icc 0 a) : HasDerivAt F (G s) s :=
    ((h s hs).1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
      (l := H b) (f := fun r : ℝ => p + r • u) s (hd s)
  have hg (s : ℝ) (hs : s ∈ Icc 0 a) : HasDerivAt G (K s) s := by
    have he := (((h s hs).1.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt
        (l := fderiv ℝ (H b)) (f := fun r : ℝ => p + r • u) s (hd s)
    simpa only [map_zero,add_zero] using! he.clm_apply (hasDerivAt_const s u)
  simpa only [F,G,zero_smul,add_zero] using! parabola ha hc hf hg (fun s hs => (h s hs).2)

theorem segment_near (b : Bool) {p u : ℝ → Points 7} (hp : ContinuousAt p 0)
    (hp0 : p 0 = 0) (hu : ContinuousAt u 0) (hpos : 0 < curvature b 0 (u 0))
    {m : ℕ} (hm : m ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝 (0:ℝ), ∀ s ∈ Icc 0 (t^m),
      ContDiffAt ℝ 2 (H b) (p t + s • u t) ∧ c ≤ curvature b (p t + s • u t) (u t) := by
  obtain ⟨c,hc,hlt⟩ := exists_between hpos
  refine ⟨c,hc,?_⟩
  let z : ℝ × ℝ := (0,0)
  let Q (x : ℝ × ℝ) := p x.1 + x.2 • u x.1
  have hU : ContinuousAt (fun x : ℝ × ℝ => u x.1) z := hu.comp (f := Prod.fst) continuousAt_fst
  have hQ : ContinuousAt Q z :=
    (hp.comp (f := Prod.fst) continuousAt_fst).add (continuousAt_snd.smul hU)
  have hQ0 : Q z = 0 := by simp [Q,z,hp0]
  have hQ' : Tendsto Q (𝓝 z) (𝓝 0) := by simpa only [hQ0] using hQ.tendsto
  have h2 := ((H_smooth b).fderiv_right (m := 1) (by norm_num)).fderiv_right
    (m := 0) (by norm_num)
  have hk : Tendsto (fun x : ℝ × ℝ => curvature b (Q x) (u x.1))
      (𝓝 z) (𝓝 (curvature b 0 (u 0))) := by
    have hk' : ContinuousAt (fun x => fderiv ℝ (fderiv ℝ (H b)) (Q x)) z := by
      rw [ContinuousAt, hQ0]
      exact h2.continuousAt.tendsto.comp hQ'
    have hk'' := ((hk'.clm_apply hU).clm_apply hU).tendsto
    rw [hQ0] at hk''
    exact hk''
  have he : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ 2 (H b) (Q x) ∧ c ≤ curvature b (Q x) (u x.1) := by
    filter_upwards [hQ'.eventually ((H_smooth b).eventually (by norm_num)),
      hk.eventually (lt_mem_nhds hlt)] with x h1 h2 using ⟨h1,le_of_lt h2⟩
  obtain ⟨ε,hε,he'⟩ := Metric.eventually_nhds_iff.mp he
  have ht : Tendsto (fun t : ℝ => t^m) (𝓝 0) (𝓝 0) := by
    simpa only [zero_pow hm] using (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).pow m
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hε, ht.eventually (gt_mem_nhds hε)]
    with t h1 h2 s hs
  apply he' (y := (t,s))
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨h1, by simpa [z,Real.dist_eq, abs_of_nonneg hs.1] using (lt_of_le_of_lt hs.2 h2)⟩

end Sphere.Proofs.M614Work
