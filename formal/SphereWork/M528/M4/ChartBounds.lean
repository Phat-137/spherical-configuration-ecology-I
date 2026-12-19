import SphereWork.M528.M4.SmoothN
import SphereWork.M528.M3P.Penalty

/-!
# Joint smoothness and compact-window derivative bounds

For the chart energy `g s x = Energy (dot (softExp s)) (chartMap Z L x)` and
the constraints `aOf (chartMap Z L) M`, we prove joint smoothness in `(s, x)` and
extract uniform derivative bounds on `s ∈ K`, `x ∈ closedBall 0 r0`.
-/

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M4

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.M3P

/-- The chart energy as a function of the exponent parameter. -/
def gFam (Z : Points 7) (L : Vec 11 →ₗ[ℝ] Points 7) (s : ℝ) (x : Vec 11) : ℝ :=
  Energy (dot (softExp s)) (chartMap Z L x)

/-- The chart constraint functions. -/
def aFam (Z : Points 7) (L : Vec 11 →ₗ[ℝ] Points 7) (M : ℝ) (m : Fin 49) (x : Vec 11) : ℝ :=
  aOf (chartMap Z L) M m x

lemma softExp_joint_contDiffAt {n : ℕ} {s t : ℝ} (hs : s ≠ 0) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ => softExp p.1 p.2) (s, t) := by
  unfold softExp
  fun_prop

lemma chartMap_joint_contDiffAt {n : ℕ} (Z : Points 7) (L : Vec 11 →ₗ[ℝ] Points 7)
    {s : ℝ} {x : Vec 11} (hx : ∀ i, ‖L x i‖ < 1) :
    ContDiffAt ℝ n (fun p : ℝ × Vec 11 => chartMap Z L p.2) (s, x) := by
  have hfun : (fun p : ℝ × Vec 11 => chartMap Z L p.2) = fun p i => point (Z i) (L p.2 i) := by
    funext p i; exact chartMap_apply Z L p.2 i
  rw [hfun]
  refine contDiffAt_pi.mpr fun i => ?_
  change ContDiffAt ℝ n (fun p : ℝ × Vec 11 => point (Z i) (L p.2 i)) (s, x)
  let Li : Vec 11 →L[ℝ] E := (ContinuousLinearMap.proj i).comp L.toContinuousLinearMap
  have hL : ContDiffAt ℝ n (fun p : ℝ × Vec 11 => L p.2 i) (s, x) := by
    have hlin : ContDiff ℝ n (fun p : ℝ × Vec 11 => L p.2 i) :=
      Li.contDiff.comp contDiff_snd
    exact hlin.contDiffAt
  exact ContDiffAt.comp (f := fun p : ℝ × Vec 11 => L p.2 i) (g := point (Z i)) (s, x)
    (point_contDiffAt_n (n := n) (Z i) (hx i)) hL

lemma gFam_joint_contDiffAt {n : ℕ} (Z : Points 7) (L : Vec 11 →ₗ[ℝ] Points 7)
    {s : ℝ} {x : Vec 11} (hs : s ≠ 0) (hx : ∀ i, ‖L x i‖ < 1) :
    ContDiffAt ℝ n (fun p : ℝ × Vec 11 => gFam Z L p.1 p.2) (s, x) := by
  unfold gFam Energy dot
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  have hP : ∀ i : Fin 7, ContDiffAt ℝ n (fun p : ℝ × Vec 11 => chartMap Z L p.2 i) (s, x) := by
    intro i
    have h := chartMap_joint_contDiffAt (n := n) Z L (s := s) (x := x) hx
    exact (contDiff_apply ℝ (fun _ : Fin 7 => E) i).contDiffAt.comp (s, x) h
  have hip : ContDiffAt ℝ n (fun p : ℝ × Vec 11 =>
      ⟪chartMap Z L p.2 i, chartMap Z L p.2 j⟫) (s, x) :=
    (hP i).inner ℝ (hP j)
  have h := (softExp_joint_contDiffAt (n := n) hs).comp (s, x)
    (contDiffAt_fst.prodMk hip)
  simpa [Function.comp_def] using h

lemma aFam_joint_contDiffAt {n : ℕ} (Z : Points 7) (L : Vec 11 →ₗ[ℝ] Points 7) (M : ℝ)
    (m : Fin 49) {s : ℝ} {x : Vec 11} (hx : ∀ i, ‖L x i‖ < 1) :
    ContDiffAt ℝ n (fun p : ℝ × Vec 11 => aFam Z L M m p.2) (s, x) := by
  unfold aFam aOf
  by_cases h : (pairIdx m).1 < (pairIdx m).2
  · simp only [h, ite_true]
    have hP : ∀ i : Fin 7, ContDiffAt ℝ n (fun p : ℝ × Vec 11 =>
        chartMap Z L p.2 i) (s, x) := by
      intro i
      have hh := chartMap_joint_contDiffAt (n := n) Z L (s := s) (x := x) hx
      exact (contDiff_apply ℝ (fun _ : Fin 7 => E) i).contDiffAt.comp (s, x) hh
    exact ((hP _).inner ℝ (hP _)).sub contDiffAt_const
  · simp only [h, ite_false]
    exact contDiffAt_const

end Sphere.Proofs.M528Work.M4

noncomputable section

namespace Sphere.Proofs.M528Work.M4

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.M3P

/-- Missing normed-group instance for the triple continuous linear map space
(instance search does not unfold the iterated `→L`). -/
noncomputable instance instSemiCLM2 :
    SeminormedAddCommGroup (Vec 11 →L[ℝ] (Vec 11 →L[ℝ] ℝ)) :=
  @ContinuousLinearMap.toSeminormedAddCommGroup ℝ ℝ (Vec 11) (Vec 11 →L[ℝ] ℝ)
    _ _ _ _ _ _ (RingHom.id ℝ) _

noncomputable instance instNormedCLM2 :
    NormedAddCommGroup (Vec 11 →L[ℝ] (Vec 11 →L[ℝ] ℝ)) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (Vec 11) (Vec 11 →L[ℝ] ℝ)
    _ _ _ _ _ _ (RingHom.id ℝ) _

noncomputable instance instSpaceCLM2 :
    NormedSpace ℝ (Vec 11 →L[ℝ] (Vec 11 →L[ℝ] ℝ)) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (Vec 11) (Vec 11 →L[ℝ] ℝ)
    _ _ _ _ _ _ (RingHom.id ℝ) _ ℝ _ _ _

noncomputable instance instSemiCLM3 :
    SeminormedAddCommGroup (Vec 11 →L[ℝ] (Vec 11 →L[ℝ] (Vec 11 →L[ℝ] ℝ))) :=
  @ContinuousLinearMap.toSeminormedAddCommGroup ℝ ℝ (Vec 11) (Vec 11 →L[ℝ] (Vec 11 →L[ℝ] ℝ))
    _ _ _ _ _ _ (RingHom.id ℝ) _

noncomputable instance instNormedCLM3 :
    NormedAddCommGroup (Vec 11 →L[ℝ] (Vec 11 →L[ℝ] (Vec 11 →L[ℝ] ℝ))) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (Vec 11) (Vec 11 →L[ℝ] (Vec 11 →L[ℝ] ℝ))
    _ _ _ _ _ _ (RingHom.id ℝ) _

noncomputable instance instSpaceCLM3 :
    NormedSpace ℝ (Vec 11 →L[ℝ] (Vec 11 →L[ℝ] (Vec 11 →L[ℝ] ℝ))) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (Vec 11) (Vec 11 →L[ℝ] (Vec 11 →L[ℝ] ℝ))
    _ _ _ _ _ _ (RingHom.id ℝ) _ ℝ _ _ _

section DerivBounds

/-- First derivative in the `x` variable of a joint family `W : ℝ × Vec 11 → ℝ`. -/
def dx1 (W : ℝ × Vec 11 → ℝ) (p : ℝ × Vec 11) : Vec 11 →L[ℝ] ℝ :=
  fderiv ℝ (fun x => W (p.1, x)) p.2

/-- Second derivative in the `x` variable. -/
def dx2 (W : ℝ × Vec 11 → ℝ) (p : ℝ × Vec 11) : Vec 11 →L[ℝ] (Vec 11 →L[ℝ] ℝ) :=
  fderiv ℝ (fun x => dx1 W (p.1, x)) p.2

/-- Third derivative in the `x` variable. -/
def dx3 (W : ℝ × Vec 11 → ℝ) (p : ℝ × Vec 11) :
    Vec 11 →L[ℝ] (Vec 11 →L[ℝ] (Vec 11 →L[ℝ] ℝ)) :=
  fderiv ℝ (fun x => dx2 W (p.1, x)) p.2

/-- General partial derivative smoothness in the `x` variable. -/
lemma contDiffAt_fderiv_x_gen {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {W : ℝ × Vec 11 → F} {p : ℝ × Vec 11}
    (hW : ContDiffAt ℝ (n + 1) W p) :
    ContDiffAt ℝ n (fun q : ℝ × Vec 11 => fderiv ℝ (fun x => W (q.1, x)) q.2) p := by
  have hf : ContDiffAt ℝ (n + 1)
      (Function.uncurry fun (q : ℝ × Vec 11) (x : Vec 11) => W (q.1, x)) (p, p.2) := by
    have hlin : ContDiff ℝ (n + 1) (fun z : (ℝ × Vec 11) × Vec 11 => (z.1.1, z.2)) := by
      fun_prop
    have h := hW.comp (p, p.2) hlin.contDiffAt
    have heq : (Function.uncurry fun (q : ℝ × Vec 11) (x : Vec 11) => W (q.1, x)) =
        W ∘ fun z : (ℝ × Vec 11) × Vec 11 => (z.1.1, z.2) := by
      funext z; rfl
    rwa [heq]
  have hg : ContDiffAt ℝ n (fun q : ℝ × Vec 11 => q.2) p :=
    (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := Vec 11)).contDiffAt
  exact ContDiffAt.fderiv hf hg le_rfl

lemma contDiffAt_dx1 {n : ℕ} {W : ℝ × Vec 11 → ℝ} {p : ℝ × Vec 11}
    (hW : ContDiffAt ℝ (n + 1) W p) :
    ContDiffAt ℝ n (fun q : ℝ × Vec 11 => dx1 W q) p :=
  contDiffAt_fderiv_x_gen (F := ℝ) hW

lemma contDiffAt_dx2 {n : ℕ} {W : ℝ × Vec 11 → ℝ} {p : ℝ × Vec 11}
    (hW : ContDiffAt ℝ (n + 2) W p) :
    ContDiffAt ℝ n (fun q : ℝ × Vec 11 => dx2 W q) p := by
  have h1 : ContDiffAt ℝ (n + 1) (fun q : ℝ × Vec 11 => dx1 W q) p :=
    contDiffAt_fderiv_x_gen (F := ℝ) (n := n + 1) hW
  exact contDiffAt_fderiv_x_gen (F := Vec 11 →L[ℝ] ℝ) (n := n) h1

lemma contDiffAt_dx3 {n : ℕ} {W : ℝ × Vec 11 → ℝ} {p : ℝ × Vec 11}
    (hW : ContDiffAt ℝ (n + 3) W p) :
    ContDiffAt ℝ n (fun q : ℝ × Vec 11 => dx3 W q) p := by
  have h2 : ContDiffAt ℝ (n + 1) (fun q : ℝ × Vec 11 => dx2 W q) p :=
    contDiffAt_dx2 (n := n + 1) hW
  exact contDiffAt_fderiv_x_gen (F := Vec 11 →L[ℝ] (Vec 11 →L[ℝ] ℝ)) (n := n) h2

lemma L_apply_norm_lt {L : Vec 11 →ₗ[ℝ] Points 7} {r0 : ℝ}
    (hr : ‖L.toContinuousLinearMap‖ * r0 < 1) {x : Vec 11}
    (hx : x ∈ Metric.closedBall (0 : Vec 11) r0) (i : Fin 7) :
    ‖L x i‖ < 1 := by
  have hx' : ‖x‖ ≤ r0 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  calc ‖L x i‖ ≤ ‖L x‖ := norm_le_pi_norm (L x) i
    _ ≤ ‖L.toContinuousLinearMap‖ * ‖x‖ := L.toContinuousLinearMap.le_opNorm x
    _ ≤ ‖L.toContinuousLinearMap‖ * r0 := mul_le_mul_of_nonneg_left hx' (norm_nonneg _)
    _ < 1 := hr

lemma gFam_dx2_bound (Z : Points 7) (L : Vec 11 →ₗ[ℝ] Points 7) {K : Set ℝ}
    (hK : IsCompact K) (hK0 : ∀ s ∈ K, s ≠ 0) {r0 : ℝ}
    (hr : ‖L.toContinuousLinearMap‖ * r0 < 1) :
    ∃ G2 : ℝ, 0 ≤ G2 ∧ ∀ s ∈ K, ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ‖fderiv ℝ (fderiv ℝ (gFam Z L s)) x‖ ≤ G2 := by
  have hcont : ContinuousOn (fun p : ℝ × Vec 11 =>
      dx2 (fun q : ℝ × Vec 11 => gFam Z L q.1 q.2) p)
      (K ×ˢ Metric.closedBall (0 : Vec 11) r0) := by
    intro p hp
    have hs : p.1 ≠ 0 := hK0 p.1 hp.1
    have hx : ∀ i, ‖L p.2 i‖ < 1 := L_apply_norm_lt hr hp.2
    have h : ContDiffAt ℝ 2 (fun q : ℝ × Vec 11 => gFam Z L q.1 q.2) p :=
      gFam_joint_contDiffAt (n := 2) Z L hs hx
    exact (contDiffAt_dx2 (n := 0) h).continuousAt.continuousWithinAt
  obtain ⟨G2, hG2⟩ :=
    (hK.prod (isCompact_closedBall (0 : Vec 11) r0)).exists_bound_of_continuousOn hcont
  refine ⟨max G2 0, le_max_right _ _, fun s hs x hx => ?_⟩
  have hp : (s, x) ∈ K ×ˢ Metric.closedBall (0 : Vec 11) r0 := ⟨hs, hx⟩
  have h := hG2 _ hp
  have hd : dx2 (fun q : ℝ × Vec 11 => gFam Z L q.1 q.2) (s, x) =
      fderiv ℝ (fderiv ℝ (gFam Z L s)) x := rfl
  rw [hd] at h
  exact h.trans (le_max_left _ _)

lemma gFam_dx3_bound (Z : Points 7) (L : Vec 11 →ₗ[ℝ] Points 7) {K : Set ℝ}
    (hK : IsCompact K) (hK0 : ∀ s ∈ K, s ≠ 0) {r0 : ℝ}
    (hr : ‖L.toContinuousLinearMap‖ * r0 < 1) :
    ∃ G3 : ℝ, 0 ≤ G3 ∧ ∀ s ∈ K, ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (gFam Z L s))) x‖ ≤ G3 := by
  have hcont : ContinuousOn (fun p : ℝ × Vec 11 =>
      dx3 (fun q : ℝ × Vec 11 => gFam Z L q.1 q.2) p)
      (K ×ˢ Metric.closedBall (0 : Vec 11) r0) := by
    intro p hp
    have hs : p.1 ≠ 0 := hK0 p.1 hp.1
    have hx : ∀ i, ‖L p.2 i‖ < 1 := L_apply_norm_lt hr hp.2
    have h : ContDiffAt ℝ 3 (fun q : ℝ × Vec 11 => gFam Z L q.1 q.2) p :=
      gFam_joint_contDiffAt (n := 3) Z L hs hx
    exact (contDiffAt_dx3 (n := 0) h).continuousAt.continuousWithinAt
  obtain ⟨G3, hG3⟩ :=
    (hK.prod (isCompact_closedBall (0 : Vec 11) r0)).exists_bound_of_continuousOn hcont
  refine ⟨max G3 0, le_max_right _ _, fun s hs x hx => ?_⟩
  have hp : (s, x) ∈ K ×ˢ Metric.closedBall (0 : Vec 11) r0 := ⟨hs, hx⟩
  have h := hG3 _ hp
  have hd : dx3 (fun q : ℝ × Vec 11 => gFam Z L q.1 q.2) (s, x) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (gFam Z L s))) x := rfl
  rw [hd] at h
  exact h.trans (le_max_left _ _)

lemma gFam_dx2_lip (Z : Points 7) (L : Vec 11 →ₗ[ℝ] Points 7) {K : Set ℝ}
    (hK : IsCompact K) (hK0 : ∀ s ∈ K, s ≠ 0) {r0 : ℝ} (hr0 : 0 ≤ r0)
    (hr : ‖L.toContinuousLinearMap‖ * r0 < 1) :
    ∃ LG : ℝ, 0 ≤ LG ∧ ∀ s ∈ K, ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ∀ z ∈ Metric.closedBall (0 : Vec 11) r0,
        ‖fderiv ℝ (fderiv ℝ (gFam Z L s)) x - fderiv ℝ (fderiv ℝ (gFam Z L s)) z‖ ≤
          LG * ‖x - z‖ := by
  obtain ⟨G3, hG3pos, hG3⟩ := gFam_dx3_bound Z L hK hK0 hr
  refine ⟨G3, hG3pos, fun s hs x hx z hz => ?_⟩
  let W : ℝ × Vec 11 → ℝ := fun q => gFam Z L q.1 q.2
  let F : Vec 11 → (Vec 11 →L[ℝ] (Vec 11 →L[ℝ] ℝ)) := fun w => fderiv ℝ (fderiv ℝ (gFam Z L s)) w
  have hdiff : ∀ w ∈ Metric.closedBall (0 : Vec 11) r0, DifferentiableAt ℝ F w := by
    intro w hw
    have hsw : s ≠ 0 := hK0 s hs
    have hxw : ∀ i, ‖L w i‖ < 1 := L_apply_norm_lt hr hw
    have h1 : ContDiffAt ℝ 3 W (s, w) := gFam_joint_contDiffAt (n := 3) Z L hsw hxw
    have h2 : ContDiffAt ℝ 1 (fun q : ℝ × Vec 11 => dx2 W q) (s, w) :=
      contDiffAt_dx2 (n := 1) h1
    have hcomp : ContDiffAt ℝ 1 (fun w : Vec 11 => dx2 W (s, w)) w :=
      h2.comp w (contDiffAt_const.prodMk contDiffAt_id)
    have hF : F = fun w : Vec 11 => dx2 W (s, w) := rfl
    rw [hF]
    exact hcomp.differentiableAt (by norm_num)
  have hfd : ∀ w ∈ Metric.closedBall (0 : Vec 11) r0, ‖fderiv ℝ F w‖ ≤ G3 := by
    intro w hw
    have hd : fderiv ℝ F w = fderiv ℝ (fderiv ℝ (fderiv ℝ (gFam Z L s))) w := rfl
    rw [hd]
    exact hG3 s hs w hw
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := F) (s := Metric.closedBall (0 : Vec 11) r0) (C := G3)
    hdiff hfd (convex_closedBall 0 r0) hx hz
  simpa [F, norm_sub_rev] using hmv


lemma aFam_dx1_bound (Z : Points 7) (L : Vec 11 →ₗ[ℝ] Points 7) (M : ℝ) (m : Fin 49)
    {r0 : ℝ} (hr : ‖L.toContinuousLinearMap‖ * r0 < 1) :
    ∃ A1 : ℝ, 0 ≤ A1 ∧ ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ‖fderiv ℝ (aFam Z L M m) x‖ ≤ A1 := by
  have hcont : ContinuousOn (fun x : Vec 11 => fderiv ℝ (aFam Z L M m) x)
      (Metric.closedBall (0 : Vec 11) r0) := by
    intro x hx
    have hx' : ∀ i, ‖L x i‖ < 1 := L_apply_norm_lt hr hx
    have h : ContDiffAt ℝ 1 (fun q : ℝ × Vec 11 => aFam Z L M m q.2) (0, x) :=
      aFam_joint_contDiffAt (n := 1) Z L M m (s := 0) (x := x) hx'
    have h2 : ContinuousAt (fun q : ℝ × Vec 11 => dx1 (fun q : ℝ × Vec 11 => aFam Z L M m q.2) q)
        (0, x) :=
      (contDiffAt_dx1 (n := 0) h).continuousAt
    have h3 : ContinuousAt (fun x : Vec 11 =>
        dx1 (fun q : ℝ × Vec 11 => aFam Z L M m q.2) (0, x)) x :=
      h2.comp (continuous_const.prodMk continuous_id).continuousAt
    exact h3.continuousWithinAt
  obtain ⟨A1, hA1⟩ := (isCompact_closedBall (0 : Vec 11) r0).exists_bound_of_continuousOn hcont
  refine ⟨max A1 0, le_max_right _ _, fun x hx => ?_⟩
  have h := hA1 x hx
  exact h.trans (le_max_left _ _)

lemma aFam_dx2_bound (Z : Points 7) (L : Vec 11 →ₗ[ℝ] Points 7) (M : ℝ) (m : Fin 49)
    {r0 : ℝ} (hr : ‖L.toContinuousLinearMap‖ * r0 < 1) :
    ∃ A2 : ℝ, 0 ≤ A2 ∧ ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ‖fderiv ℝ (fderiv ℝ (aFam Z L M m)) x‖ ≤ A2 := by
  have hcont : ContinuousOn (fun x : Vec 11 => fderiv ℝ (fderiv ℝ (aFam Z L M m)) x)
      (Metric.closedBall (0 : Vec 11) r0) := by
    intro x hx
    have hx' : ∀ i, ‖L x i‖ < 1 := L_apply_norm_lt hr hx
    have h : ContDiffAt ℝ 2 (fun q : ℝ × Vec 11 => aFam Z L M m q.2) (0, x) :=
      aFam_joint_contDiffAt (n := 2) Z L M m (s := 0) (x := x) hx'
    have h2 : ContinuousAt (fun q : ℝ × Vec 11 => dx2 (fun q : ℝ × Vec 11 => aFam Z L M m q.2) q)
        (0, x) :=
      (contDiffAt_dx2 (n := 0) h).continuousAt
    have h3 : ContinuousAt (fun x : Vec 11 =>
        dx2 (fun q : ℝ × Vec 11 => aFam Z L M m q.2) (0, x)) x :=
      h2.comp (continuous_const.prodMk continuous_id).continuousAt
    exact h3.continuousWithinAt
  obtain ⟨A2, hA2⟩ := (isCompact_closedBall (0 : Vec 11) r0).exists_bound_of_continuousOn hcont
  refine ⟨max A2 0, le_max_right _ _, fun x hx => ?_⟩
  have h := hA2 x hx
  exact h.trans (le_max_left _ _)

lemma aFam_dx3_bound (Z : Points 7) (L : Vec 11 →ₗ[ℝ] Points 7) (M : ℝ) (m : Fin 49)
    {r0 : ℝ} (hr : ‖L.toContinuousLinearMap‖ * r0 < 1) :
    ∃ A3 : ℝ, 0 ≤ A3 ∧ ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (aFam Z L M m))) x‖ ≤ A3 := by
  have hcont : ContinuousOn (fun x : Vec 11 =>
      fderiv ℝ (fderiv ℝ (fderiv ℝ (aFam Z L M m))) x)
      (Metric.closedBall (0 : Vec 11) r0) := by
    intro x hx
    have hx' : ∀ i, ‖L x i‖ < 1 := L_apply_norm_lt hr hx
    have h : ContDiffAt ℝ 3 (fun q : ℝ × Vec 11 => aFam Z L M m q.2) (0, x) :=
      aFam_joint_contDiffAt (n := 3) Z L M m (s := 0) (x := x) hx'
    have h2 : ContinuousAt (fun q : ℝ × Vec 11 => dx3 (fun q : ℝ × Vec 11 => aFam Z L M m q.2) q)
        (0, x) :=
      (contDiffAt_dx3 (n := 0) h).continuousAt
    have h3 : ContinuousAt (fun x : Vec 11 =>
        dx3 (fun q : ℝ × Vec 11 => aFam Z L M m q.2) (0, x)) x :=
      h2.comp (continuous_const.prodMk continuous_id).continuousAt
    exact h3.continuousWithinAt
  obtain ⟨A3, hA3⟩ := (isCompact_closedBall (0 : Vec 11) r0).exists_bound_of_continuousOn hcont
  refine ⟨max A3 0, le_max_right _ _, fun x hx => ?_⟩
  have h := hA3 x hx
  exact h.trans (le_max_left _ _)

lemma aFam_dx2_lip (Z : Points 7) (L : Vec 11 →ₗ[ℝ] Points 7) (M : ℝ) (m : Fin 49)
    {r0 : ℝ} (hr : ‖L.toContinuousLinearMap‖ * r0 < 1) :
    ∃ LA : ℝ, 0 ≤ LA ∧ ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ∀ z ∈ Metric.closedBall (0 : Vec 11) r0,
        ‖fderiv ℝ (fderiv ℝ (aFam Z L M m)) x - fderiv ℝ (fderiv ℝ (aFam Z L M m)) z‖ ≤
          LA * ‖x - z‖ := by
  obtain ⟨A3, hA3pos, hA3⟩ := aFam_dx3_bound Z L M m hr
  refine ⟨A3, hA3pos, fun x hx z hz => ?_⟩
  let F : Vec 11 → (Vec 11 →L[ℝ] (Vec 11 →L[ℝ] ℝ)) :=
    fun w => fderiv ℝ (fderiv ℝ (aFam Z L M m)) w
  have hdiff : ∀ w ∈ Metric.closedBall (0 : Vec 11) r0, DifferentiableAt ℝ F w := by
    intro w hw
    have hxw : ∀ i, ‖L w i‖ < 1 := L_apply_norm_lt hr hw
    have h : ContDiffAt ℝ 3 (fun q : ℝ × Vec 11 => aFam Z L M m q.2) (0, w) :=
      aFam_joint_contDiffAt (n := 3) Z L M m (s := 0) (x := w) hxw
    have hV2 : ContDiffAt ℝ 1 (fun q : ℝ × Vec 11 =>
        dx2 (fun q : ℝ × Vec 11 => aFam Z L M m q.2) q) (0, w) :=
      contDiffAt_dx2 (n := 1) h
    have hcomp : ContDiffAt ℝ 1 (fun x : Vec 11 =>
        dx2 (fun q : ℝ × Vec 11 => aFam Z L M m q.2) (0, x)) w :=
      hV2.comp w (contDiffAt_const.prodMk contDiffAt_id)
    have hF : F = fun x : Vec 11 =>
        dx2 (fun q : ℝ × Vec 11 => aFam Z L M m q.2) (0, x) := rfl
    rw [hF]
    exact hcomp.differentiableAt (by norm_num)
  have hfd : ∀ w ∈ Metric.closedBall (0 : Vec 11) r0, ‖fderiv ℝ F w‖ ≤ A3 := by
    intro w hw
    have hd : fderiv ℝ F w = fderiv ℝ (fderiv ℝ (fderiv ℝ (aFam Z L M m))) w := rfl
    rw [hd]
    exact hA3 w hw
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := F) (s := Metric.closedBall (0 : Vec 11) r0) (C := A3)
    hdiff hfd (convex_closedBall 0 r0) hx hz
  simpa [F, norm_sub_rev] using hmv

end DerivBounds

end Sphere.Proofs.M528Work.M4
