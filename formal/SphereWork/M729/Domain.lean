import SphereWork.M729.Steps
import SphereWork.M729.Coordinates
import Mathlib.Analysis.Real.Pi.Bounds

namespace Sphere.Proofs.M729Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable section

/-! Both children contain their common face. Only strict violations of
    the ordering can exclude a point. -/

lemma start_covers {ω : Seven ℝ} (h : Ordered ω) : start.Covers ω := by
  have hp := Real.pi_lt_d6
  obtain ⟨ha,hl,hp',hq,hx,hm,hy,hz,_,_,hb⟩ := h
  have h1 := (max_le_iff.mp hb).1
  have h2 := (max_le_iff.mp hb).2
  have h3 := (le_min_iff.mp hm).1
  have h4 := (le_min_iff.mp hm).2
  simp only [latitude, Set.mem_Icc] at ha hl hp' hq
  refine ⟨Axis.valid alphaAxis_ok ?_, Axis.valid latAxis_ok ?_, Axis.valid latAxis_ok ?_,
    Axis.valid latAxis_ok ?_, Axis.valid zeroAxis_ok ?_, Axis.valid sideAxis_ok ?_,
    Axis.valid sideAxis_ok ?_⟩
  all_goals
    dsimp only [start, alphaAxis, latAxis, zeroAxis, sideAxis, Axis.center, Axis.radius]
    norm_num [realOf, den]
    rw [abs_le]
    constructor <;> linarith

private lemma lifted {a : Axis} {ω : Seven ℝ} {x : ℝ} (ha : a.Valid x)
    {f : Axis → Box} (hf : ∀ w : Axis, w.Valid x → (f w).Covers ω)
    {l r : Box} (hc : liftChildren a f = some (l,r)) : l.Covers ω ∨ r.Covers ω := by
  unfold liftChildren at hc
  cases h : a.children with
  | none => rw [h] at hc; contradiction
  | some p =>
    obtain ⟨u,v⟩ := p
    rw [h] at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl,rfl⟩ := hc
    exact (Axis.children_ok ha h).imp (hf u) (hf v)

lemma split_covers {ω : Seven ℝ} {b l r : Box} {i : ℕ} (h : b.Covers ω)
    (hc : splitBox b i = some (l,r)) : l.Covers ω ∨ r.Covers ω := by
  cases b
  dsimp only [splitBox] at hc
  split at hc
  · refine lifted h.a ?_ hc
    intro a ha
    exact ⟨ha, h.l, h.p, h.q, h.x, h.y, h.z⟩
  split at hc
  · refine lifted h.l ?_ hc
    intro a ha
    exact ⟨h.a, ha, h.p, h.q, h.x, h.y, h.z⟩
  split at hc
  · refine lifted h.p ?_ hc
    intro a ha
    exact ⟨h.a, h.l, ha, h.q, h.x, h.y, h.z⟩
  split at hc
  · refine lifted h.q ?_ hc
    intro a ha
    exact ⟨h.a, h.l, h.p, ha, h.x, h.y, h.z⟩
  split at hc
  · refine lifted h.x ?_ hc
    intro a ha
    exact ⟨h.a, h.l, h.p, h.q, ha, h.y, h.z⟩
  split at hc
  · refine lifted h.y ?_ hc
    intro a ha
    exact ⟨h.a, h.l, h.p, h.q, h.x, ha, h.z⟩
  refine lifted h.z ?_ hc
  intro a ha
  exact ⟨h.a, h.l, h.p, h.q, h.x, h.y, ha⟩

lemma Axis.Valid.interval {a : Axis} {x : ℝ} (h : a.Valid x) :
    (a.lo:ℝ) ≤ x*den ∧ x*den ≤ a.hi := by
  have hm := abs_le.mp h.mem
  have h₁ := mul_le_mul_of_nonneg_right hm.1 den_pos.le
  have h₂ := mul_le_mul_of_nonneg_right hm.2 den_pos.le
  simp only [Axis.center, Axis.radius, sub_mul, neg_mul, realOf_mul] at h₁ h₂
  rw [Axis.lo, Axis.hi, Nat.sub_eq, Nat.cast_sub h.left, Nat.add_eq, Nat.cast_add]
  constructor <;> linarith

private lemma exceeds_true {a b : ℕ} (h : exceeds a b = true) : (b:ℝ) < a := by
  rw [exceeds, Nat.ble_eq, Nat.add_eq] at h
  exact_mod_cast (show b < a from h)

lemma not_impossible {ω : Seven ℝ} {b : Box} (ho : Ordered ω) (h : b.Covers ω)
    (hc : impossible b = true) : False := by
  have hu : Real.pi*den ≤ piTop := by
    norm_num [piTop, den]
    linarith [Real.pi_lt_d6]
  have hl : 3141592*(den:ℝ) ≤ 1000000*(Real.pi*den) := by
    norm_num [den]
    linarith [Real.pi_gt_d6]
  have hm {a b : ℝ} (he : a ≤ b) := mul_le_mul_of_nonneg_right he den_pos.le
  have ha := h.a.interval
  have hx := h.x.interval
  have hy := h.y.interval
  have hz := h.z.interval
  have h₁ := hm (le_min_iff.mp ho.xm).1
  have h₂ := hm (le_min_iff.mp ho.xm).2
  have h₃ := hm ho.y
  have h₄ := hm ho.z
  have h₅ := hm ho.lower
  have h₆ := hm ho.upper
  have h₇ := hm (max_le_iff.mp ho.bound).1
  have h₈ := hm (max_le_iff.mp ho.bound).2
  simp only [impossible, Bool.or_eq_true] at hc
  rcases hc with (((((((p|p)|p)|p)|p)|p)|p)|p)
  all_goals
    have ht := exceeds_true p
    try simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at ht
    linarith

end
end Sphere.Proofs.M729Work
