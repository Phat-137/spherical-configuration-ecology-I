import SphereTasks.Part6
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! One-dimensional estimates used for the lower boundary of the pentagonal invariant image. -/

namespace Sphere.M617
open Sphere.Tasks Filter Set
open scoped Topology ContDiff
noncomputable section

namespace Radial

private theorem line_deriv {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : A → ℝ → ℝ) {x : A × ℝ}
    (h : DifferentiableAt ℝ (fun t : A × ℝ => f t.1 t.2) x) :
    HasDerivAt (f x.1) (fderiv ℝ (fun t : A × ℝ => f t.1 t.2) x (0,1)) x.2 := by
  have hh := h.hasFDerivAt.comp_hasDerivAt x.2
    ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2))
  exact hh

/-- Joint smoothness of a partial derivative with a varying parameter. -/
private theorem partial_smooth {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : A → ℝ → ℝ) {x : A × ℝ} {n : ℕ∞ω} (hn : n + 1 ≠ ∞)
    (h : ContDiffAt ℝ (n+1) (fun t : A × ℝ => f t.1 t.2) x) :
    ContDiffAt ℝ n (fun t : A × ℝ => deriv (f t.1) t.2) x := by
  have hd : ContDiffAt ℝ n
      (fun y => fderiv ℝ (fun t : A × ℝ => f t.1 t.2) y (0,1)) x :=
    (h.fderiv_right le_rfl).clm_apply contDiffAt_const
  apply hd.congr_of_eventuallyEq
  filter_upwards [h.eventually hn] with y hy
  exact (line_deriv f (hy.differentiableAt (by simp))).deriv

private theorem jets {P : ℝ × ℝ → ℝ} (hP : ContDiffAt ℝ 2 P 0)
    (g d : ℝ → ℝ × ℝ) (hg : ∀ s, HasDerivAt g (d s) s)
    (hd : HasDerivAt d 0 0) (hg0 : g 0 = 0) (hd0 : d 0 = (1,0)) :
    deriv (P ∘ g) 0 = fderiv ℝ P 0 (1,0) ∧
    deriv (deriv (P ∘ g)) 0 = fderiv ℝ (fderiv ℝ P) 0 (1,0) (1,0) := by
  have h : deriv (P ∘ g) =ᶠ[𝓝 0] fun s => fderiv ℝ P (g s) (d s) := by
    have hu : Tendsto g (𝓝 0) (𝓝 0) := hg0 ▸ (hg 0).continuousAt.tendsto
    filter_upwards [hu.eventually (hP.eventually (by simp))] with s hs
    exact ((hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hg s)).deriv
  constructor
  · simpa [hg0,hd0] using h.eq_of_nhds
  · rw [h.deriv_eq]
    have hP' : DifferentiableAt ℝ (fderiv ℝ P) (g 0) := by
      rw [hg0]
      exact (hP.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hd' := (hP'.hasFDerivAt.comp_hasDerivAt 0 (hg 0)).clm_apply hd
    simpa [Function.comp_def,hg0,hd0] using hd'.deriv

def edge (P : ℝ × ℝ → ℝ) (s : ℝ) := P (s, -s^5)

/-- At the apex the lower boundary and the horizontal axis have identical two-jets. -/
theorem edge_jets {P : ℝ × ℝ → ℝ} (hP : ContDiffAt ℝ 2 P 0) :
    deriv (edge P) 0 = radialDer P 1 ∧
    deriv (deriv (edge P)) 0 = radialDer P 2 := by
  have hh := jets hP (fun s => (s,0)) (fun _ => (1,0))
    (fun s => (hasDerivAt_id' s).prodMk (hasDerivAt_const s (0:ℝ)))
    (hasDerivAt_const 0 ((1,0):ℝ × ℝ)) rfl rfl
  have he := jets hP (fun s => (s,-s^5)) (fun s => (1,-(5*s^4)))
    (fun s => (hasDerivAt_id' s).prodMk (by
      simpa using! ((hasDerivAt_id' s).fun_pow 5).neg))
    (by
      have hh' : HasDerivAt (fun s : ℝ => -(5*s^4)) 0 0 := by
        simpa using! (((hasDerivAt_id' (0:ℝ)).fun_pow 4).const_mul 5).neg
      exact (hasDerivAt_const 0 (1:ℝ)).prodMk hh')
    (by simp) (by simp)
  unfold radialDer
  rw [iteratedDeriv_one, show 2 = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
  exact ⟨he.1.trans hh.1.symm,he.2.trans hh.2.symm⟩

def phase (P : ℝ → ℝ × ℝ → ℝ) (x : ℝ × ℝ) (v : ℝ) := P x.1 (x.2,v)

theorem regularity {P : ℝ → ℝ × ℝ → ℝ}
    (ha : AnalyticAt ℝ (fun x : ℝ × (ℝ × ℝ) => P x.1 x.2) 0)
    (hv : 0 < phaseDer (P 0) 1) (hs : 0 < radialDer (P 0) 2)
    (h0 : radialDer (P 0) 1 = 0) :
    ∃ c : ℝ, 0 < c ∧ ContinuousAt (fun η => deriv (edge (P η)) 0) 0 ∧
      deriv (edge (P 0)) 0 = 0 ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ η s v : ℝ, |η| < ρ → |s| < ρ → |v| < ρ →
        deriv (edge (P η)) 0 = radialDer (P η) 1 ∧
        DifferentiableAt ℝ (edge (P η)) s ∧
        DifferentiableAt ℝ (deriv (edge (P η))) s ∧
        2*c ≤ deriv (deriv (edge (P η))) s ∧
        DifferentiableAt ℝ (phase P (η,s)) v ∧
        c ≤ deriv (phase P (η,s)) v := by
  have h : ContDiffAt ℝ 2 (fun x : ℝ × (ℝ × ℝ) => P x.1 x.2) 0 := ha.contDiffAt
  have hp : ContDiffAt ℝ 2 (fun t : (ℝ × ℝ) × ℝ => phase P t.1 t.2) 0 :=
    h.comp 0 (f := fun t : (ℝ × ℝ) × ℝ => (t.1.1,(t.1.2,t.2))) (by fun_prop)
  have he : ContDiffAt ℝ 2 (fun t : ℝ × ℝ => edge (P t.1) t.2) 0 := by
    have h' : ContDiffAt ℝ 2 (fun x : ℝ × (ℝ × ℝ) => P x.1 x.2)
        ((fun t : ℝ × ℝ => (t.1,(t.2,-t.2^5))) 0) := by simpa using! h
    exact h'.comp 0 (f := fun t : ℝ × ℝ => (t.1,(t.2,-t.2^5))) (by fun_prop)
  have he' := partial_smooth (fun η => edge (P η)) (n := 1) (by simp) he
  have he'' := partial_smooth (fun η => deriv (edge (P η))) (n := 0) (by simp) he'
  have hp' := partial_smooth (phase P) (n := 1) (by simp) hp
  have hP : ∀ᶠ η : ℝ in 𝓝 0, ContDiffAt ℝ 2 (P η) 0 := by
    have ht : Tendsto (fun η : ℝ => (η, (0 : ℝ × ℝ))) (𝓝 0) (𝓝 0) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually (h.eventually (by simp))] with η hη
    exact hη.comp 0 (f := fun t : ℝ × ℝ => (η,t)) (by fun_prop)
  have hj := edge_jets hP.self_of_nhds
  let c := min (phaseDer (P 0) 1 / 2) (radialDer (P 0) 2 / 4)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hcv : c < phaseDer (P 0) 1 :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hcs : 2*c < radialDer (P 0) 2 := by
    have : c ≤ radialDer (P 0) 2 / 4 := min_le_right _ _
    linarith
  refine ⟨c,hc,he'.continuousAt.comp (f := fun η : ℝ => (η, (0:ℝ))) (by fun_prop),
    hj.1.trans h0,?_⟩
  have hev : ∀ᶠ y : (ℝ × ℝ) × ℝ in 𝓝 0, c < deriv (phase P y.1) y.2 :=
    hp'.continuousAt.eventually (Ioi_mem_nhds (by
      rw [phaseDer,iteratedDeriv_one] at hcv
      exact hcv))
  have hes : ∀ᶠ y : ℝ × ℝ in 𝓝 0, 2*c < deriv (deriv (edge (P y.1))) y.2 :=
    he''.continuousAt.eventually (Ioi_mem_nhds (by rw [← hj.2] at hcs; exact hcs))
  have hbox : ∀ᶠ x : ℝ × (ℝ × ℝ) in 𝓝 0,
      deriv (edge (P x.1)) 0 = radialDer (P x.1) 1 ∧
      DifferentiableAt ℝ (edge (P x.1)) x.2.1 ∧
      DifferentiableAt ℝ (deriv (edge (P x.1))) x.2.1 ∧
      2*c ≤ deriv (deriv (edge (P x.1))) x.2.1 ∧
      DifferentiableAt ℝ (phase P (x.1,x.2.1)) x.2.2 ∧
      c ≤ deriv (phase P (x.1,x.2.1)) x.2.2 := by
    have t₁ : ContinuousAt (fun x : ℝ × (ℝ × ℝ) => (x.1,x.2.1)) 0 := by fun_prop
    have t₂ : ContinuousAt (fun x : ℝ × (ℝ × ℝ) => ((x.1,x.2.1),x.2.2)) 0 := by fun_prop
    filter_upwards [continuousAt_fst.eventually hP, t₁.eventually hes,
      t₁.eventually (he.eventually (by simp)), t₁.eventually (he'.eventually (by simp)),
      t₂.eventually (hp.eventually (by simp)), t₂.eventually hev] with x hx hs' h₁ h₂ h₃ hv'
    exact ⟨(edge_jets hx).1,
      (line_deriv (fun η => edge (P η)) (h₁.differentiableAt (by norm_num))).differentiableAt,
      (line_deriv (fun η => deriv (edge (P η))) (h₂.differentiableAt one_ne_zero)).differentiableAt,
      hs'.le, (line_deriv (phase P) (h₃.differentiableAt (by norm_num))).differentiableAt, hv'.le⟩
  obtain ⟨ρ,hρ,hball⟩ := Metric.eventually_nhds_iff.mp hbox
  refine ⟨ρ,hρ,fun η s v hη hs' hv' => hball (y := (η,(s,v))) ?_⟩
  simpa only [dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_lt_iff] using
    And.intro hη (And.intro hs' hv')

end Radial

end
end Sphere.M617
