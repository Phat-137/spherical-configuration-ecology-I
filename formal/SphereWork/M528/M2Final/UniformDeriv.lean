import SphereWork.M528.M4.ChartBounds
import SphereWork.M528.M4.ChartAlgebra
import SphereWork.M528.M4.SmoothN

/-!
# Uniform derivative bounds for the chart energy and constraints

For `Z`, `L`, `s`, `x` in a compact product set (with `s ≥ sL > 0` and
`‖L‖ * r0 < 1`) the derivatives in `x` of
`Energy (dot (softExp s)) (chartMap Z L x)` and of `aOf (chartMap Z L) M`
are uniformly bounded, independently of the particular `Z, L, M` in the
compact set.
-/

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M2Final

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.M3P

set_option maxHeartbeats 4000000

/-- Joint smoothness of `point` in `(x,v)` for `‖v‖ < 1`. -/
lemma point_joint_contDiffAt' {n : ℕ} (p : E × E) (hv : ‖p.2‖ < 1) :
    ContDiffAt ℝ n (fun q : E × E => point q.1 q.2) p := by
  have hfun : (fun q : E × E => point q.1 q.2) =
      fun q : E × E => cosR (‖q.2‖ ^ 2) • q.1 + sincR (‖q.2‖ ^ 2) • q.2 := by
    funext q; exact point_series q.1 q.2
  rw [hfun]
  have hn : |‖p.2‖ ^ 2| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [norm_nonneg p.2]
  have h1 : ContDiffAt ℝ n (fun q : E × E => ‖q.2‖ ^ 2) p := by
    have : (fun q : E × E => ‖q.2‖ ^ 2) = fun q : E × E => ⟪q.2, q.2⟫ := by
      funext q; rw [real_inner_self_eq_norm_sq]
    rw [this]
    exact (contDiff_snd.inner ℝ contDiff_snd).contDiffAt
  have hc : ContDiffAt ℝ n (fun q : E × E => cosR (‖q.2‖ ^ 2)) p :=
    (analyticAt_series cosC (fun k => coef_bound k) hn).contDiffAt.comp p h1
  have hs : ContDiffAt ℝ n (fun q : E × E => sincR (‖q.2‖ ^ 2)) p :=
    (analyticAt_series sincC (fun k => coef_bound k) hn).contDiffAt.comp p h1
  exact (hc.smul contDiffAt_fst).add (hs.smul contDiffAt_snd)

/-- Wrapper for joint smoothness of `point`. -/
def pointPair (q : E × E) : E := point q.1 q.2

lemma pointPair_contDiffAt {n : ℕ} {p : E × E} (hv : ‖p.2‖ < 1) :
    ContDiffAt ℝ n pointPair p := by
  change ContDiffAt ℝ n (fun q : E × E => point q.1 q.2) p
  exact point_joint_contDiffAt' (n := n) p hv

/-- Wrapper for `softExp` on a pair. -/
def softPair (p : ℝ × ℝ) : ℝ := softExp p.1 p.2

lemma softPair_contDiffAt {n : ℕ} {p : ℝ × ℝ} (hs : p.1 ≠ 0) :
    ContDiffAt ℝ n softPair p := by
  change ContDiffAt ℝ n (fun p : ℝ × ℝ => softExp p.1 p.2) p
  exact M4.softExp_joint_contDiffAt (n := n) (s := p.1) (t := p.2) hs

/-- Parameter space: configuration `Z`, linear chart `L`, exponent `s`,
and cap level `M`. -/
abbrev Params := Points 7 × (Vec 11 →L[ℝ] Points 7) × ℝ × ℝ

/-- The chart points as a function of all parameters and the slice coordinate. -/
def chartP (u : Params) (x : Vec 11) : Points 7 :=
  fun i => point (u.1 i) (u.2.1 x i)

/-- Chart energy as a function of all parameters and the slice coordinate. -/
def gP (u : Params) (x : Vec 11) : ℝ :=
  Energy (dot (softExp u.2.2.1)) (chartP u x)

/-- Chart constraint function as a function of all parameters and the slice coordinate. -/
def aP (m : Fin 49) (u : Params) (x : Vec 11) : ℝ :=
  if (pairIdx m).1 < (pairIdx m).2 then
    ⟪chartP u x (pairIdx m).1, chartP u x (pairIdx m).2⟫ - u.2.2.2
  else -1

/-- Joint smoothness of `chartP` on the region where all `‖L x i‖ < 1`. -/
lemma chartP_joint_contDiffAt {n : ℕ} {q : Params × Vec 11}
    (hx : ∀ i : Fin 7, ‖q.1.2.1 q.2 i‖ < 1) :
    ContDiffAt ℝ n (fun r : Params × Vec 11 => chartP r.1 r.2) q := by
  have hfun : (fun r : Params × Vec 11 => chartP r.1 r.2) =
      fun r : Params × Vec 11 => fun i : Fin 7 => pointPair (r.1.1 i, r.1.2.1 r.2 i) := by
    funext r i
    rfl
  rw [hfun]
  refine contDiffAt_pi.mpr fun i => ?_
  have hlin : ContDiff ℝ n (fun r : Params × Vec 11 =>
      (r.1.1 i, r.1.2.1 r.2 i)) := by
    have h1 : ContDiff ℝ n (fun r : Params × Vec 11 => r.1.1 i) := by
      fun_prop
    have h2 : ContDiff ℝ n (fun r : Params × Vec 11 => r.1.2.1 r.2 i) := by
      fun_prop
    exact h1.prodMk h2
  have hcomp := (pointPair_contDiffAt (n := n) (p := (q.1.1 i, q.1.2.1 q.2 i)) (hx i)).comp q hlin.contDiffAt
  simpa [Function.comp_def, pointPair] using hcomp

/-- Joint smoothness of the chart energy `gP`. -/
lemma gP_joint_contDiffAt {n : ℕ} {q : Params × Vec 11}
    (hs : q.1.2.2.1 ≠ 0) (hx : ∀ i : Fin 7, ‖q.1.2.1 q.2 i‖ < 1) :
    ContDiffAt ℝ n (fun r : Params × Vec 11 => gP r.1 r.2) q := by
  have hchart := chartP_joint_contDiffAt (n := n) hx
  unfold gP Energy dot
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  have hP : ∀ i : Fin 7, ContDiffAt ℝ n (fun r : Params × Vec 11 => chartP r.1 r.2 i) q := by
    intro i
    have h := hchart
    -- pi projection
    exact (contDiff_apply ℝ (fun _ : Fin 7 => E) i).contDiffAt.comp q h
  have hip : ContDiffAt ℝ n (fun r : Params × Vec 11 => ⟪chartP r.1 r.2 i, chartP r.1 r.2 j⟫) q :=
    (hP i).inner ℝ (hP j)
  have hsoft := softPair_contDiffAt (n := n) (p := (q.1.2.2.1, ⟪chartP q.1 q.2 i, chartP q.1 q.2 j⟫)) hs
  have hpair : ContDiffAt ℝ n (fun r : Params × Vec 11 =>
      (r.1.2.2.1, ⟪chartP r.1 r.2 i, chartP r.1 r.2 j⟫)) q :=
    (by fun_prop : ContDiffAt ℝ n (fun r : Params × Vec 11 => r.1.2.2.1) q).prodMk hip
  have hcomp := hsoft.comp q hpair
  simpa [Function.comp_def, softPair] using hcomp

/-- Joint smoothness of the chart constraint `aP m`. -/
lemma aP_joint_contDiffAt {n : ℕ} (m : Fin 49) {q : Params × Vec 11}
    (hx : ∀ i : Fin 7, ‖q.1.2.1 q.2 i‖ < 1) :
    ContDiffAt ℝ n (fun r : Params × Vec 11 => aP m r.1 r.2) q := by
  have hchart := chartP_joint_contDiffAt (n := n) hx
  unfold aP
  by_cases h : (pairIdx m).1 < (pairIdx m).2
  · simp only [h, ite_true]
    have hP : ∀ i : Fin 7, ContDiffAt ℝ n (fun r : Params × Vec 11 => chartP r.1 r.2 i) q := by
      intro i
      exact (contDiff_apply ℝ (fun _ : Fin 7 => E) i).contDiffAt.comp q hchart
    exact ((hP _).inner ℝ (hP _)).sub (by fun_prop : ContDiffAt ℝ n (fun r : Params × Vec 11 => r.1.2.2.2) q)
  · simp only [h, ite_false]
    exact contDiffAt_const

/-- General partial derivative smoothness in the `x` variable for a function on
an arbitrary parameter space `U × Vec 11`. -/
lemma contDiffAt_fderiv_x_gen_param {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {W : U × Vec 11 → F} {p : U × Vec 11}
    (hW : ContDiffAt ℝ (n + 1) W p) :
    ContDiffAt ℝ n (fun q : U × Vec 11 => fderiv ℝ (fun x => W (q.1, x)) q.2) p := by
  have hf : ContDiffAt ℝ (n + 1)
      (Function.uncurry fun (q : U × Vec 11) (x : Vec 11) => W (q.1, x)) (p, p.2) := by
    have hlin : ContDiff ℝ (n + 1) (fun z : (U × Vec 11) × Vec 11 => (z.1.1, z.2)) := by
      fun_prop
    have h := hW.comp (p, p.2) hlin.contDiffAt
    have heq : (Function.uncurry fun (q : U × Vec 11) (x : Vec 11) => W (q.1, x)) =
        W ∘ fun z : (U × Vec 11) × Vec 11 => (z.1.1, z.2) := by
      funext z; rfl
    rwa [heq]
  have hg : ContDiffAt ℝ n (fun q : U × Vec 11 => q.2) p :=
    (contDiff_snd (𝕜 := ℝ) (E := U) (F := Vec 11)).contDiffAt
  exact ContDiffAt.fderiv hf hg le_rfl

/-- Helper: a continuous function on a compact set has a nonnegative bound. -/
private lemma exists_nonneg_bound_of_compact
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {f : X → ℝ} (hf : ContinuousOn f K) :
    ∃ C ≥ 0, ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  exact ⟨max C 0, le_max_right _ _, fun x hx => (hC x hx).trans (le_max_left _ _)⟩

/-- Helper: continuous function into a normed space has a bound on a compact set. -/
private lemma exists_nonneg_bound_normed_of_compact
    {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set X} (hK : IsCompact K) {f : X → F} (hf : ContinuousOn f K) :
    ∃ C ≥ 0, ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  exact ⟨max C 0, le_max_right _ _, fun x hx => (hC x hx).trans (le_max_left _ _)⟩

/-- Uniform derivative bounds for `gFam` and `aFam` over parameters in a
compact box. -/
theorem uniform_chart_deriv_bounds
    {sL sU CL r0 : ℝ} (hsL : 0 < sL) (hsLU : sL ≤ sU) (hCL : 0 ≤ CL) (hr0 : 0 ≤ r0)
    (hCLr0 : CL * r0 < 1) :
    ∃ G2 G3 LG A1 A2 A3 LA : ℝ,
      0 ≤ G2 ∧ 0 ≤ G3 ∧ 0 ≤ LG ∧ 0 ≤ A1 ∧ 0 ≤ A2 ∧ 0 ≤ A3 ∧ 0 ≤ LA ∧
      ∀ (Z : Points 7) (L : Vec 11 →L[ℝ] Points 7) (M s : ℝ) (m : Fin 49),
        ‖Z - optSeven‖ ≤ 1 → ‖L‖ ≤ CL → s ∈ Set.Icc sL sU → M ∈ Set.Icc (0 : ℝ) 1 →
        ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
          ‖fderiv ℝ (fderiv ℝ (fun y => gP (Z, L, s, M) y)) x‖ ≤ G2 ∧
          ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => gP (Z, L, s, M) y))) x‖ ≤ G3 ∧
          (∀ z ∈ Metric.closedBall (0 : Vec 11) r0,
            ‖fderiv ℝ (fderiv ℝ (fun y => gP (Z, L, s, M) y)) x -
              fderiv ℝ (fderiv ℝ (fun y => gP (Z, L, s, M) y)) z‖ ≤ LG * ‖x - z‖) ∧
          ‖fderiv ℝ (fun y => aP m (Z, L, s, M) y) x‖ ≤ A1 ∧
          ‖fderiv ℝ (fderiv ℝ (fun y => aP m (Z, L, s, M) y)) x‖ ≤ A2 ∧
          ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => aP m (Z, L, s, M) y))) x‖ ≤ A3 ∧
          (∀ z ∈ Metric.closedBall (0 : Vec 11) r0,
            ‖fderiv ℝ (fderiv ℝ (fun y => aP m (Z, L, s, M) y)) x -
              fderiv ℝ (fderiv ℝ (fun y => aP m (Z, L, s, M) y)) z‖ ≤ LA * ‖x - z‖) := by
  classical
  let KZ : Set (Points 7) := Metric.closedBall optSeven 1
  let KL : Set (Vec 11 →L[ℝ] Points 7) := Metric.closedBall 0 CL
  let KS : Set ℝ := Set.Icc sL sU
  let KM : Set ℝ := Set.Icc (0 : ℝ) 1
  let KX : Set (Vec 11) := Metric.closedBall 0 r0
  let Box : Set (Params × Vec 11) := (KZ ×ˢ (KL ×ˢ (KS ×ˢ KM))) ×ˢ KX
  have hcompact : IsCompact Box := by
    have h1 : IsCompact KZ := isCompact_closedBall _ _
    have h2 : IsCompact KL := isCompact_closedBall _ _
    have h3 : IsCompact KS := isCompact_Icc
    have h4 : IsCompact KM := isCompact_Icc
    have h5 : IsCompact KX := isCompact_closedBall _ _
    exact (h1.prod (h2.prod (h3.prod h4))).prod h5
  have hmem : ∀ q ∈ Box,
      q.1.1 ∈ KZ ∧ q.1.2.1 ∈ KL ∧ q.1.2.2.1 ∈ KS ∧ q.1.2.2.2 ∈ KM ∧ q.2 ∈ KX := by
    intro q hq
    rcases hq with ⟨⟨hZ, hL, hs, hM⟩, hx⟩
    exact ⟨hZ, hL, hs, hM, hx⟩
  have hopen_mem : ∀ q ∈ Box, q.1.2.2.1 ≠ 0 ∧ ∀ i, ‖q.1.2.1 q.2 i‖ < 1 := by
    intro q hq
    obtain ⟨-, hLmem, hsmem, -, hxmem⟩ := hmem q hq
    refine ⟨?_, fun i => ?_⟩
    · exact ne_of_gt (lt_of_lt_of_le hsL hsmem.1)
    · have hL : ‖q.1.2.1‖ ≤ CL := by
        simpa [KL, Metric.mem_closedBall, dist_zero_right] using hLmem
      have hx : ‖q.2‖ ≤ r0 := by
        simpa [KX, Metric.mem_closedBall, dist_zero_right] using hxmem
      calc ‖q.1.2.1 q.2 i‖ ≤ ‖q.1.2.1 q.2‖ := norm_le_pi_norm _ i
        _ ≤ ‖q.1.2.1‖ * ‖q.2‖ := q.1.2.1.le_opNorm q.2
        _ ≤ CL * r0 := by gcongr
        _ < 1 := hCLr0
  -- partial derivative maps
  let dg1 : Params × Vec 11 → (Vec 11 →L[ℝ] ℝ) :=
    fun q => fderiv ℝ (fun x => gP q.1 x) q.2
  let dg2 : Params × Vec 11 → (Vec 11 →L[ℝ] (Vec 11 →L[ℝ] ℝ)) :=
    fun q => fderiv ℝ (fun x => dg1 (q.1, x)) q.2
  let dg3 : Params × Vec 11 → (Vec 11 →L[ℝ] (Vec 11 →L[ℝ] (Vec 11 →L[ℝ] ℝ))) :=
    fun q => fderiv ℝ (fun x => dg2 (q.1, x)) q.2
  let da1 : Fin 49 → Params × Vec 11 → (Vec 11 →L[ℝ] ℝ) :=
    fun m q => fderiv ℝ (fun x => aP m q.1 x) q.2
  let da2 : Fin 49 → Params × Vec 11 → (Vec 11 →L[ℝ] (Vec 11 →L[ℝ] ℝ)) :=
    fun m q => fderiv ℝ (fun x => da1 m (q.1, x)) q.2
  let da3 : Fin 49 → Params × Vec 11 → (Vec 11 →L[ℝ] (Vec 11 →L[ℝ] (Vec 11 →L[ℝ] ℝ))) :=
    fun m q => fderiv ℝ (fun x => da2 m (q.1, x)) q.2
  have hcont_g2 : ContinuousOn dg2 Box := by
    intro q hq
    obtain ⟨hs, hx⟩ := hopen_mem q hq
    have hW := gP_joint_contDiffAt (n := 3) (q := q) hs hx
    have h1 := contDiffAt_fderiv_x_gen_param (W := fun r : Params × Vec 11 => gP r.1 r.2) (n := 2) hW
    have h2 := contDiffAt_fderiv_x_gen_param (W := fun r : Params × Vec 11 =>
      fderiv ℝ (fun x => gP r.1 x) r.2) (n := 1) h1
    simpa [dg1, dg2] using h2.continuousAt.continuousWithinAt
  have hcont_g3 : ContinuousOn dg3 Box := by
    intro q hq
    obtain ⟨hs, hx⟩ := hopen_mem q hq
    have hW := gP_joint_contDiffAt (n := 4) (q := q) hs hx
    have h1 := contDiffAt_fderiv_x_gen_param (W := fun r : Params × Vec 11 => gP r.1 r.2) (n := 3) hW
    have h2 := contDiffAt_fderiv_x_gen_param (W := fun r : Params × Vec 11 =>
      fderiv ℝ (fun x => gP r.1 x) r.2) (n := 2) h1
    have h3 := contDiffAt_fderiv_x_gen_param (W := fun r : Params × Vec 11 =>
      fderiv ℝ (fun x => fderiv ℝ (fun y => gP r.1 y) x) r.2) (n := 1) h2
    simpa [dg1, dg2, dg3] using h3.continuousAt.continuousWithinAt
  have hcont_a1 : ∀ m, ContinuousOn (da1 m) Box := by
    intro m q hq
    obtain ⟨hs, hx⟩ := hopen_mem q hq
    have hW := aP_joint_contDiffAt (n := 1) m (q := q) hx
    have h1 := contDiffAt_fderiv_x_gen_param (W := fun r : Params × Vec 11 => aP m r.1 r.2) (n := 0) hW
    simpa [da1] using h1.continuousAt.continuousWithinAt
  have hcont_a2 : ∀ m, ContinuousOn (da2 m) Box := by
    intro m q hq
    obtain ⟨hs, hx⟩ := hopen_mem q hq
    have hW := aP_joint_contDiffAt (n := 2) m (q := q) hx
    have h1 := contDiffAt_fderiv_x_gen_param (W := fun r : Params × Vec 11 => aP m r.1 r.2) (n := 1) hW
    have h2 := contDiffAt_fderiv_x_gen_param (W := fun r : Params × Vec 11 =>
      fderiv ℝ (fun x => aP m r.1 x) r.2) (n := 0) h1
    simpa [da1, da2] using h2.continuousAt.continuousWithinAt
  have hcont_a3 : ∀ m, ContinuousOn (da3 m) Box := by
    intro m q hq
    obtain ⟨hs, hx⟩ := hopen_mem q hq
    have hW := aP_joint_contDiffAt (n := 3) m (q := q) hx
    have h1 := contDiffAt_fderiv_x_gen_param (W := fun r : Params × Vec 11 => aP m r.1 r.2) (n := 2) hW
    have h2 := contDiffAt_fderiv_x_gen_param (W := fun r : Params × Vec 11 =>
      fderiv ℝ (fun x => aP m r.1 x) r.2) (n := 1) h1
    have h3 := contDiffAt_fderiv_x_gen_param (W := fun r : Params × Vec 11 =>
      fderiv ℝ (fun x => fderiv ℝ (fun y => aP m r.1 y) x) r.2) (n := 0) h2
    simpa [da1, da2, da3] using h3.continuousAt.continuousWithinAt
  obtain ⟨G2, hG2nn, hG2b⟩ := exists_nonneg_bound_normed_of_compact hcompact hcont_g2
  obtain ⟨G3, hG3nn, hG3b⟩ := exists_nonneg_bound_normed_of_compact hcompact hcont_g3
  have hbound_each : ∀ m : Fin 49, ∃ C1 C2 C3 : ℝ,
      0 ≤ C1 ∧ 0 ≤ C2 ∧ 0 ≤ C3 ∧
      ∀ q ∈ Box, ‖da1 m q‖ ≤ C1 ∧ ‖da2 m q‖ ≤ C2 ∧ ‖da3 m q‖ ≤ C3 := by
    intro m
    obtain ⟨C1, h1nn, h1b⟩ := exists_nonneg_bound_normed_of_compact hcompact (hcont_a1 m)
    obtain ⟨C2, h2nn, h2b⟩ := exists_nonneg_bound_normed_of_compact hcompact (hcont_a2 m)
    obtain ⟨C3, h3nn, h3b⟩ := exists_nonneg_bound_normed_of_compact hcompact (hcont_a3 m)
    exact ⟨C1, C2, C3, h1nn, h2nn, h3nn, fun q hq => ⟨h1b q hq, h2b q hq, h3b q hq⟩⟩
  choose C1s C2s C3s hC1nn hC2nn hC3nn hCs using hbound_each
  let A1 : ℝ := ∑ m : Fin 49, C1s m
  let A2 : ℝ := ∑ m : Fin 49, C2s m
  let A3 : ℝ := ∑ m : Fin 49, C3s m
  have hA1nn : 0 ≤ A1 := Finset.sum_nonneg fun m _ => hC1nn m
  have hA2nn : 0 ≤ A2 := Finset.sum_nonneg fun m _ => hC2nn m
  have hA3nn : 0 ≤ A3 := Finset.sum_nonneg fun m _ => hC3nn m
  refine ⟨G2, G3, G3, A1, A2, A3, A3, hG2nn, hG3nn, hG3nn, hA1nn, hA2nn, hA3nn, hA3nn, ?_⟩
  intro Z L M s m hZ hL hsS hsM x hx
  have hxball : x ∈ KX := hx
  have hZmem : Z ∈ KZ := by
    simpa [KZ, Metric.mem_closedBall, dist_eq_norm] using hZ
  have hLmem : L ∈ KL := by
    simpa [KL, Metric.mem_closedBall, dist_zero_right] using hL
  have hsmem : s ∈ KS := hsS
  have hMmem : M ∈ KM := hsM
  have hqmem : ((Z, L, s, M), x) ∈ Box := ⟨⟨hZmem, hLmem, hsmem, hMmem⟩, hxball⟩
  have hG2x := hG2b ((Z, L, s, M), x) hqmem
  have hG3x := hG3b ((Z, L, s, M), x) hqmem
  have hCx := hCs m ((Z, L, s, M), x) hqmem
  -- Lipschitz bounds from derivative bounds on the convex ball
  have hLipG : ∀ z ∈ Metric.closedBall (0 : Vec 11) r0,
      ‖fderiv ℝ (fderiv ℝ (fun y => gP (Z, L, s, M) y)) x -
        fderiv ℝ (fderiv ℝ (fun y => gP (Z, L, s, M) y)) z‖ ≤ G3 * ‖x - z‖ := by
    intro z hz
    let u : Params := (Z, L, s, M)
    let F : Vec 11 → (Vec 11 →L[ℝ] (Vec 11 →L[ℝ] ℝ)) := fun y => dg2 (u, y)
    have hdiff : ∀ w ∈ Metric.closedBall (0 : Vec 11) r0, DifferentiableAt ℝ F w := by
      intro w hw
      have hq : (u, w) ∈ Box := ⟨⟨hZmem, hLmem, hsmem, hMmem⟩, hw⟩
      obtain ⟨hsw, hxw⟩ := hopen_mem (u, w) hq
      have hW := gP_joint_contDiffAt (n := 4) (q := (u, w)) hsw hxw
      have h1 := contDiffAt_fderiv_x_gen_param (W := fun r : Params × Vec 11 => gP r.1 r.2) (n := 3) hW
      have h2 := contDiffAt_fderiv_x_gen_param (W := fun r : Params × Vec 11 =>
        fderiv ℝ (fun x => gP r.1 x) r.2) (n := 2) h1
      have h2' : ContDiffAt ℝ 2 (fun q : Params × Vec 11 => dg2 q) (u, w) := by
        simpa [dg2, dg1] using h2
      have hcomp : ContDiffAt ℝ 2 (fun y : Vec 11 => dg2 (u, y)) w :=
        h2'.comp w (contDiffAt_const.prodMk contDiffAt_id)
      exact hcomp.differentiableAt (by norm_num)
    have hfd : ∀ w ∈ Metric.closedBall (0 : Vec 11) r0, ‖fderiv ℝ F w‖ ≤ G3 := by
      intro w hw
      have hq : (u, w) ∈ Box := ⟨⟨hZmem, hLmem, hsmem, hMmem⟩, hw⟩
      have h := hG3b (u, w) hq
      have hFeq : fderiv ℝ F w = dg3 (u, w) := rfl
      rw [hFeq]
      exact h
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := F) (s := Metric.closedBall (0 : Vec 11) r0) (C := G3)
      hdiff hfd (convex_closedBall 0 r0) hxball hz
    simpa [F, u, dg2, dg1, norm_sub_rev] using hmv
  have hLipA : ∀ z ∈ Metric.closedBall (0 : Vec 11) r0,
      ‖fderiv ℝ (fderiv ℝ (fun y => aP m (Z, L, s, M) y)) x -
        fderiv ℝ (fderiv ℝ (fun y => aP m (Z, L, s, M) y)) z‖ ≤ A3 * ‖x - z‖ := by
    intro z hz
    let u : Params := (Z, L, s, M)
    let F : Vec 11 → (Vec 11 →L[ℝ] (Vec 11 →L[ℝ] ℝ)) := fun y => da2 m (u, y)
    have hdiff : ∀ w ∈ Metric.closedBall (0 : Vec 11) r0, DifferentiableAt ℝ F w := by
      intro w hw
      have hq : (u, w) ∈ Box := ⟨⟨hZmem, hLmem, hsmem, hMmem⟩, hw⟩
      obtain ⟨hsw, hxw⟩ := hopen_mem (u, w) hq
      have hW := aP_joint_contDiffAt (n := 3) m (q := (u, w)) hxw
      have h1 := contDiffAt_fderiv_x_gen_param (W := fun r : Params × Vec 11 => aP m r.1 r.2) (n := 2) hW
      have h2 := contDiffAt_fderiv_x_gen_param (W := fun r : Params × Vec 11 =>
        fderiv ℝ (fun x => aP m r.1 x) r.2) (n := 1) h1
      have h2' : ContDiffAt ℝ 1 (fun q : Params × Vec 11 => da2 m q) (u, w) := by
        simpa [da2, da1] using h2
      have hcomp : ContDiffAt ℝ 1 (fun y : Vec 11 => da2 m (u, y)) w :=
        h2'.comp w (contDiffAt_const.prodMk contDiffAt_id)
      exact hcomp.differentiableAt (by norm_num)
    have hfd : ∀ w ∈ Metric.closedBall (0 : Vec 11) r0, ‖fderiv ℝ F w‖ ≤ A3 := by
      intro w hw
      have hq : (u, w) ∈ Box := ⟨⟨hZmem, hLmem, hsmem, hMmem⟩, hw⟩
      have h := hCs m (u, w) hq
      have hle : C3s m ≤ A3 := by
        dsimp [A3]
        exact Finset.single_le_sum (f := C3s) (fun j _ => hC3nn j) (Finset.mem_univ m)
      have h3 := h.2.2.trans hle
      have hFeq : fderiv ℝ F w = da3 m (u, w) := rfl
      rw [hFeq]
      exact h3
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := F) (s := Metric.closedBall (0 : Vec 11) r0) (C := A3)
      hdiff hfd (convex_closedBall 0 r0) hxball hz
    simpa [F, u, da2, da1, norm_sub_rev] using hmv
  have hA1le : C1s m ≤ A1 := by
    dsimp [A1]; exact Finset.single_le_sum (f := C1s) (fun j _ => hC1nn j) (Finset.mem_univ m)
  have hA2le : C2s m ≤ A2 := by
    dsimp [A2]; exact Finset.single_le_sum (f := C2s) (fun j _ => hC2nn j) (Finset.mem_univ m)
  have hA3le : C3s m ≤ A3 := by
    dsimp [A3]; exact Finset.single_le_sum (f := C3s) (fun j _ => hC3nn j) (Finset.mem_univ m)
  refine ⟨?_, ?_, hLipG, ?_, ?_, ?_, hLipA⟩
  · simpa [dg2, dg1] using hG2x
  · simpa [dg3, dg2, dg1] using hG3x
  · simpa [da1] using (hCx.1.trans hA1le)
  · simpa [da2, da1] using (hCx.2.1.trans hA2le)
  · simpa [da3, da2, da1] using (hCx.2.2.trans hA3le)

end Sphere.Proofs.M528Work.M2Final
