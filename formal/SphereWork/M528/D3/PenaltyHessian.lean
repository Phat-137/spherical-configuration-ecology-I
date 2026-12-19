import SphereWork.M528.D3.Criterion

/-!
# Derivatives of the exponential penalty in the abstract local data
-/

noncomputable section
open scoped BigOperators Topology
open Filter Set

namespace Sphere.Proofs.M528Work.D3
open Sphere Sphere.Tasks

variable {d k : ℕ} (D : LocalData d k)

lemma D_contDiffOn_highPenalty {s : ℝ} (hs : s ∈ D.K) {h : ℝ} {r : ℝ} (hr : r ≤ D.r0) :
    ContDiffOn ℝ 2 (highPenalty (D.g s) D.a D.c (1 / h)) (Metric.ball 0 r) := by
  unfold highPenalty
  have hg : ContDiffOn ℝ 2 (D.g s) (Metric.ball 0 r) := by
    intro x hx
    exact (D.hgC2 s hs x (Metric.closedBall_subset_closedBall hr (Metric.ball_subset_closedBall hx))).contDiffWithinAt
  have ha : ∀ i, ContDiffOn ℝ 2 (D.a i) (Metric.ball 0 r) := by
    intro i x hx
    exact (D.haC2 i x (Metric.closedBall_subset_closedBall hr (Metric.ball_subset_closedBall hx))).contDiffWithinAt
  have hsum : ContDiffOn ℝ 2 (fun x => ∑ i : Fin k, Real.exp ((1 / h) * D.a i x)) (Metric.ball 0 r) := by
    refine contDiffOn_sum_fin fun i => ?_
    exact Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul (ha i))
  exact hg.add (contDiffOn_const.mul hsum)

lemma fderiv_highPenalty_eval {s : ℝ} (hs : s ∈ D.K) {h : ℝ} (hh : h ≠ 0)
    {q : Vec d} (hq : q ∈ Metric.closedBall 0 D.r0) (v : Vec d) :
    fderiv ℝ (highPenalty (D.g s) D.a D.c (1 / h)) q v =
      fderiv ℝ (D.g s) q v +
        ∑ i : Fin k, (D.c * Real.exp ((1 / h) * D.a i q)) * fderiv ℝ (D.a i) q v := by
  have hg : DifferentiableAt ℝ (D.g s) q := (D.hgC2 s hs q hq).differentiableAt (by norm_num)
  have ha : ∀ i, DifferentiableAt ℝ (D.a i) q := fun i =>
    (D.haC2 i q hq).differentiableAt (by norm_num)
  have hF : DifferentiableAt ℝ (highPenalty (D.g s) D.a D.c (1 / h)) q := by
    unfold highPenalty
    refine hg.add (DifferentiableAt.const_mul ?_ (D.c / (1 / h)))
    exact DifferentiableAt.fun_sum fun i _ => (((ha i).const_mul (1 / h)).exp)
  let γ : ℝ → Vec d := fun t => q + t • v
  have hγ : HasDerivAt γ v 0 := by
    have hs : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const v
    rw [one_smul] at hs
    exact hs.const_add q
  have hγ0 : γ 0 = q := by simp [γ]
  have hFder : HasDerivAt (fun t => highPenalty (D.g s) D.a D.c (1 / h) (γ t))
      (fderiv ℝ (highPenalty (D.g s) D.a D.c (1 / h)) q v) 0 := by
    have hFd : DifferentiableAt ℝ (highPenalty (D.g s) D.a D.c (1 / h)) (γ 0) := by rwa [hγ0]
    have hc := hFd.hasFDerivAt.comp_hasDerivAt 0 hγ
    rwa [hγ0] at hc
  have hgder : HasDerivAt (fun t => D.g s (γ t)) (fderiv ℝ (D.g s) q v) 0 := by
    have hgd : DifferentiableAt ℝ (D.g s) (γ 0) := by rwa [hγ0]
    have hc := hgd.hasFDerivAt.comp_hasDerivAt 0 hγ
    rwa [hγ0] at hc
  have hsumder : HasDerivAt
      (fun t => D.c / (1 / h) * ∑ i : Fin k, Real.exp ((1 / h) * D.a i (γ t)))
      (∑ i : Fin k, (D.c * Real.exp ((1 / h) * D.a i q)) * fderiv ℝ (D.a i) q v) 0 := by
    have hsum : HasDerivAt
        (fun t => ∑ i : Fin k, Real.exp ((1 / h) * D.a i (γ t)))
        (∑ i : Fin k, Real.exp ((1 / h) * D.a i q) * ((1 / h) * fderiv ℝ (D.a i) q v)) 0 := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      have hai0 : DifferentiableAt ℝ (D.a i) (γ 0) := by rw [hγ0]; exact ha i
      have hai : HasDerivAt (fun t => D.a i (γ t)) (fderiv ℝ (D.a i) q v) 0 := by
        have hc := hai0.hasFDerivAt.comp_hasDerivAt 0 hγ
        rwa [hγ0] at hc
      have hexp := (hai.const_mul (1 / h)).exp
      simpa [hγ0] using hexp
    have hmul := hsum.const_mul (D.c / (1 / h))
    convert hmul using 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [hh]
  have hfun : (fun t => highPenalty (D.g s) D.a D.c (1 / h) (γ t)) =
      fun t => D.g s (γ t) + D.c / (1 / h) * ∑ i : Fin k, Real.exp ((1 / h) * D.a i (γ t)) := by
    funext t; rfl
  rw [hfun] at hFder
  exact hFder.unique (hgder.add hsumder)

lemma hessAt_highPenalty_eval {s : ℝ} (hs : s ∈ D.K) {h : ℝ} (hh : h ≠ 0)
    {q : Vec d} (hq : q ∈ Metric.ball 0 D.r0) (v : Vec d) :
    hessAt (highPenalty (D.g s) D.a D.c (1 / h)) q v =
      (hessAt (D.g s) q v +
          ∑ i : Fin k, (D.c * Real.exp ((1 / h) * D.a i q)) * hessAt (D.a i) q v) +
        (1 / h) * ∑ i : Fin k,
          (D.c * Real.exp ((1 / h) * D.a i q)) * (fderiv ℝ (D.a i) q v) ^ 2 := by
  have hq_cl : q ∈ Metric.closedBall 0 D.r0 := Metric.ball_subset_closedBall hq
  have hg_diff : ∀ z ∈ Metric.ball (0 : Vec d) D.r0, DifferentiableAt ℝ (D.g s) z :=
    fun z hz => (D.hgC2 s hs z (Metric.ball_subset_closedBall hz)).differentiableAt (by norm_num)
  have ha_diff : ∀ i, ∀ z ∈ Metric.ball (0 : Vec d) D.r0, DifferentiableAt ℝ (D.a i) z :=
    fun i z hz => (D.haC2 i z (Metric.ball_subset_closedBall hz)).differentiableAt (by norm_num)
  have hF_cd := D_contDiffOn_highPenalty D hs (h := h) (r := D.r0) le_rfl
  have hf_diff (f : Vec d → ℝ) (hf : ContDiffOn ℝ 2 f (Metric.ball 0 D.r0)) :
      DifferentiableAt ℝ (fderiv ℝ f) q := by
    have hf1 : ContDiffOn ℝ 1 (fderiv ℝ f) (Metric.ball (0 : Vec d) D.r0) :=
      (hf.fderivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num)).congr
        fun z hz => (fderivWithin_of_isOpen Metric.isOpen_ball hz).symm
    exact (hf1.differentiableOn (by decide) q hq).differentiableAt (Metric.isOpen_ball.mem_nhds hq)
  let γ : ℝ → Vec d := fun t => q + t • v
  have hγ : HasDerivAt γ v 0 := by
    have hs : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const v
    rw [one_smul] at hs
    exact hs.const_add q
  have hγ0 : γ 0 = q := by simp [γ]
  have hγ_ball : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ Metric.ball (0 : Vec d) D.r0 := by
    have hc : ContinuousAt γ 0 := hγ.continuousAt
    rw [ContinuousAt, hγ0] at hc
    exact hc.eventually (Metric.isOpen_ball.mem_nhds hq)
  have hderiv_eval (f : Vec d → ℝ) (hfd : DifferentiableAt ℝ (fderiv ℝ f) q) :
      HasDerivAt (fun t => fderiv ℝ f (γ t) v) (hessAt f q v) 0 := by
    have hfd0 : DifferentiableAt ℝ (fderiv ℝ f) (γ 0) := by rwa [hγ0]
    have hc : HasDerivAt (fun t => fderiv ℝ f (γ t)) (fderiv ℝ (fderiv ℝ f) q v) 0 := by
      have hcomp := hfd0.hasFDerivAt.comp_hasDerivAt 0 hγ
      rwa [hγ0] at hcomp
    simpa [hessAt, hγ0] using hc.clm_apply (hasDerivAt_const 0 v)
  have hlhs := hderiv_eval _ (hf_diff _ hF_cd)
  have hrhs_ev : (fun t => fderiv ℝ (highPenalty (D.g s) D.a D.c (1 / h)) (γ t) v) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => fderiv ℝ (D.g s) (γ t) v +
        ∑ i : Fin k, (D.c * Real.exp ((1 / h) * D.a i (γ t))) * fderiv ℝ (D.a i) (γ t) v) := by
    filter_upwards [hγ_ball] with t ht
    exact fderiv_highPenalty_eval D hs hh (Metric.ball_subset_closedBall ht) v
  have hrhs_deriv : HasDerivAt
      (fun t => fderiv ℝ (D.g s) (γ t) v +
        ∑ i : Fin k, (D.c * Real.exp ((1 / h) * D.a i (γ t))) * fderiv ℝ (D.a i) (γ t) v)
      ((hessAt (D.g s) q v + ∑ i : Fin k,
        ((D.c * (Real.exp ((1 / h) * D.a i q) * ((1 / h) * fderiv ℝ (D.a i) q v))) *
            fderiv ℝ (D.a i) q v +
          (D.c * Real.exp ((1 / h) * D.a i q)) * hessAt (D.a i) q v))) 0 := by
    refine (hderiv_eval (D.g s) (hf_diff _ (fun z hz => (D.hgC2 s hs z (Metric.ball_subset_closedBall hz)).contDiffWithinAt))).add ?_
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hai0 : DifferentiableAt ℝ (D.a i) (γ 0) := by rw [hγ0]; exact ha_diff i q hq
    have hai_d : HasDerivAt (fun t => D.a i (γ t)) (fderiv ℝ (D.a i) q v) 0 := by
      have hc := hai0.hasFDerivAt.comp_hasDerivAt 0 hγ
      rwa [hγ0] at hc
    have hexp := ((hai_d.const_mul (1 / h)).exp).const_mul D.c
    have hexp' : HasDerivAt (fun t => D.c * Real.exp ((1 / h) * D.a i (γ t)))
        (D.c * (Real.exp ((1 / h) * D.a i q) * ((1 / h) * fderiv ℝ (D.a i) q v))) 0 := by
      simpa [hγ0] using hexp
    have hfd : DifferentiableAt ℝ (fderiv ℝ (D.a i)) q :=
      hf_diff _ (fun z hz => (D.haC2 i z (Metric.ball_subset_closedBall hz)).contDiffWithinAt)
    have hterm : HasDerivAt
        (fun t => D.c * Real.exp ((1 / h) * D.a i (γ t)) * fderiv ℝ (D.a i) (γ t) v)
        (D.c * (Real.exp ((1 / h) * D.a i q) * ((1 / h) * fderiv ℝ (D.a i) q v)) *
            fderiv ℝ (D.a i) q v +
          D.c * Real.exp ((1 / h) * D.a i q) * hessAt (D.a i) q v) 0 := by
      have hm := hexp'.mul (hderiv_eval (D.a i) hfd)
      rw [hγ0] at hm
      exact hm
    exact hterm
  have hder := hlhs.unique (hrhs_deriv.congr_of_eventuallyEq hrhs_ev)
  rw [hder, Finset.sum_add_distrib, Finset.mul_sum]
  have hswap : ∀ A B C : ℝ, A + (B + C) = (A + C) + B := fun A B C => by ring
  rw [hswap]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end Sphere.Proofs.M528Work.D3
