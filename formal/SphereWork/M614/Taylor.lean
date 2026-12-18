import SphereWork.M614.Gap
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
Ordinary coefficients at zero. The coefficient convention follows M613,
qq290637843 (CC BY-NC 4.0), generalized here to all finite orders.
https://github.com/Phat-137/spherical-configuration-ecology-I/blob/d389081eed9ad4705a5922715df15eb6b9b11404/formal/SphereWork/M613/Coeff.lean
-/
noncomputable section
open scoped RealInnerProductSpace Topology
open Filter
namespace Sphere.Proofs.M614Work
open Sphere.Tasks

def tc (f : ℝ → ℝ) (k : ℕ) := iteratedDeriv k f 0 / (k.factorial : ℝ)

def cv (p q : ℕ → ℝ) (k : ℕ) := ∑ i ∈ Finset.range (k+1), p i * q (k-i)

structure TaylorData (n : ℕ) (f : ℝ → ℝ) (p : ℕ → ℝ) : Prop where
  smooth : ContDiffAt ℝ n f 0
  eq : ∀ k ≤ n, tc f k = p k

@[simp] theorem tc_zero (f : ℝ → ℝ) : tc f 0 = f 0 := by simp [tc]

theorem tc_congr {f g : ℝ → ℝ} (h : f =ᶠ[𝓝 0] g) (k : ℕ) : tc f k = tc g k := by
  unfold tc
  rw [h.iteratedDeriv_eq k]

theorem tc_mul {k : ℕ} {f g : ℝ → ℝ} (hf : ContDiffAt ℝ k f 0)
    (hg : ContDiffAt ℝ k g 0) : tc (fun t => f t*g t) k = cv (tc f) (tc g) k := by
  rw [tc,iteratedDeriv_fun_mul hf hg,Finset.sum_div,cv]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [Nat.cast_choose ℝ hik,tc,tc]
  field_simp

theorem tc_deriv (f : ℝ → ℝ) (k : ℕ) : tc (deriv f) k = ((k:ℝ)+1)*tc f (k+1) := by
  simp only [tc,iteratedDeriv_succ',Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,Nat.cast_one]
  field_simp

theorem tc_const (a : ℝ) (k : ℕ) : tc (fun _ => a) k = if k = 0 then a else 0 := by
  by_cases h : k = 0 <;> simp [tc, iteratedDeriv_const,h]

theorem tc_pow (m k : ℕ) : tc (fun t => t^m) k = if k = m then 1 else 0 := by
  unfold tc
  rw [iteratedDeriv_pow]
  rcases lt_trichotomy k m with h|rfl|h
  · simp [h.ne, zero_pow (Nat.ne_of_gt (Nat.sub_pos_of_lt h))]
  · simp [Nat.descFactorial_self,Nat.factorial_ne_zero]
  · simp [h.ne',Nat.descFactorial_eq_zero_iff_lt.mpr h]

namespace TaylorData
variable {n m : ℕ} {f g : ℝ → ℝ} {p q : ℕ → ℝ}

theorem at_zero (h : TaylorData n f p) : f 0 = p 0 := by simpa using h.eq 0 (Nat.zero_le n)

theorem of_le (hf : TaylorData n f p) (h : m ≤ n) : TaylorData m f p :=
  ⟨hf.smooth.of_le (by exact_mod_cast h),fun k hk => hf.eq k (hk.trans h)⟩

theorem rewrite (h : TaylorData n f p) (he : ∀ k ≤ n, p k = q k) : TaylorData n f q :=
  ⟨h.smooth,fun k hk => (h.eq k hk).trans (he k hk)⟩

theorem const (n : ℕ) (a : ℝ) :
    TaylorData n (fun _ => a) (fun k => if k = 0 then a else 0) :=
  ⟨contDiffAt_const,fun k _ => tc_const a k⟩

theorem add (hf : TaylorData n f p) (hg : TaylorData n g q) :
    TaylorData n (fun t => f t+g t) (fun k => p k+q k) := by
  refine ⟨hf.smooth.add hg.smooth,fun k hk => ?_⟩
  rw [← hf.eq k hk,← hg.eq k hk,tc,iteratedDeriv_fun_add (hf.of_le hk).smooth
    (hg.of_le hk).smooth,add_div]
  rfl

theorem sub (hf : TaylorData n f p) (hg : TaylorData n g q) :
    TaylorData n (fun t => f t-g t) (fun k => p k-q k) := by
  refine ⟨hf.smooth.sub hg.smooth,fun k hk => ?_⟩
  rw [← hf.eq k hk,← hg.eq k hk,tc,iteratedDeriv_fun_sub (hf.of_le hk).smooth
    (hg.of_le hk).smooth,sub_div]
  rfl

theorem mul (hf : TaylorData n f p) (hg : TaylorData n g q) :
    TaylorData n (fun t => f t*g t) (cv p q) := by
  refine ⟨hf.smooth.mul hg.smooth,fun k hk => ?_⟩
  rw [tc_mul (hf.of_le hk).smooth (hg.of_le hk).smooth,cv,cv]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [hf.eq i (hi'.trans hk),hg.eq (k-i) (by omega)]

theorem sum {ι : Type} {s : Finset ι} {F : ι → ℝ → ℝ} {P : ι → ℕ → ℝ}
    (h : ∀ i ∈ s, TaylorData n (F i) (P i)) :
    TaylorData n (fun t => ∑ i ∈ s, F i t) (fun k => ∑ i ∈ s, P i k) := by
  refine ⟨ContDiffAt.sum (f := F) (fun i hi => (h i hi).smooth),fun k hk => ?_⟩
  rw [tc, iteratedDeriv_fun_sum (f := F) (fun i hi => ((h i hi).of_le hk).smooth),
    Finset.sum_div]
  exact Finset.sum_congr rfl fun i hi => (h i hi).eq k hk

theorem derivData (hf : TaylorData (n+1) f p) :
    TaylorData n (deriv f) (fun k => ((k:ℝ)+1)*p (k+1)) := by
  refine ⟨hf.smooth.derivWithin (by simp),fun k hk => ?_⟩
  rw [tc_deriv,hf.eq _ (by omega)]

theorem inv (hf : TaylorData n f p)
    (h : ∀ k ≤ n, cv p q k = if k = 0 then 1 else 0) :
    TaylorData n (fun t => (f t)⁻¹) q := by
  have h0 : p 0 * q 0 = 1 := by simpa [cv] using h 0 (Nat.zero_le n)
  have hp : p 0 ≠ 0 := left_ne_zero_of_mul_eq_one h0
  have hf0 : f 0 ≠ 0 := hf.at_zero.symm ▸ hp
  let g := fun t => (f t)⁻¹
  have hg : TaylorData n g (tc g) := ⟨hf.smooth.inv hf0,fun _ _ => rfl⟩
  have he : (fun t => f t * g t) =ᶠ[𝓝 0] fun _ => 1 := by
    filter_upwards [hf.smooth.continuousAt.eventually_ne hf0] with t ht using mul_inv_cancel₀ ht
  refine ⟨hg.smooth,?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have hq := ((hf.mul hg).eq k hk).symm.trans
      ((tc_congr he k).trans ((tc_const 1 k).trans (h k hk).symm))
    unfold cv at hq
    rw [Finset.sum_range_succ',Finset.sum_range_succ'] at hq
    have ht : (∑ i ∈ Finset.range k, p (i+1) * tc g (k-(i+1))) =
        ∑ i ∈ Finset.range k, p (i+1) * q (k-(i+1)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [show tc g (k-(i+1)) = _ from ih _ (by omega) (by omega)]
    rw [ht] at hq
    exact mul_left_cancel₀ hp (add_left_cancel hq)

theorem limit (hf : TaylorData n f p) : Tendsto
    (fun t => (f t - ∑ k ∈ Finset.range (n+1), p k*t^k) / t^n)
    (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨s,hs,hf'⟩ := hf.smooth.contDiffOn (m := (n:WithTop ℕ∞)) le_rfl (by simp)
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hs
  let A := Metric.ball (0:ℝ) ε
  have h0 : (0:ℝ) ∈ A := Metric.mem_ball_self hε
  have he (k : ℕ) (hk : k ≤ n) (t : ℝ) : taylorWithinEval f k A 0 t =
      ∑ i ∈ Finset.range (k+1), p i * t^i := by
    induction k with
    | zero => simp [taylor_within_zero_eval,hf.at_zero]
    | succ k ih =>
      rw [taylorWithinEval_succ, ih (by omega), Finset.sum_range_succ _ (k+1),
        iteratedDerivWithin_of_isOpen Metric.isOpen_ball h0,← hf.eq (k+1) hk]
      simp only [smul_eq_mul, sub_zero, tc, Nat.factorial_succ, Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      ring
  have ht := Real.taylor_tendsto (convex_ball (0:ℝ) ε) h0 (hf'.mono hsub)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds (0:ℝ) hε)] at ht
  exact (ht.mono_left nhdsWithin_le_nhds).congr' (Eventually.of_forall fun t => by
    rw [he n le_rfl,sub_zero])

end TaylorData

end Sphere.Proofs.M614Work
