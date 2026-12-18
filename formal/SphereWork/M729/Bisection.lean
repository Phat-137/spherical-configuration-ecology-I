import SphereWork.M729.Boxes
import SphereWork.M729.TrigProof
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Sphere.Proofs.M729Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable section

/-!
The rotation error grows linearly because the multiplier of the sine
error is bounded using the actual radius at each bisection.
-/

lemma Spin.eq_of_check {u v : Spin} (h : u.eq v = true) : u = v := by
  cases u; cases v
  simp only [Spin.eq, Bool.and_eq_true, Nat.beq_eq] at h
  rw [h.1, h.2]

set_option maxHeartbeats 230000 in
private lemma small_mul {x y u v e} (h : Near den x u 1 e) (k : Near den y v 1 2)
    (he : e ≤ 1024) (hy : (e:ℝ) * |y| ≤ 32) :
    Near den (x*y) (ml den u v) 1 36 := by
  have hh : |x*y| ≤ ((1:ℕ):ℝ) := by
    simpa only [Nat.cast_one, mul_one, ← abs_mul] using
      mul_le_mul h.mag k.mag (abs_nonneg _) (Nat.cast_nonneg _)
  have h' : -64 ≤ x*y := by rw [Nat.cast_one] at hh; linarith [abs_le.mp hh]
  have he' : (e:ℝ) * |y| ≤ ((32:ℕ):ℝ) := by simpa only [Nat.cast_ofNat] using hy
  have he'' : e*2 ≤ 1*den := (Nat.mul_le_mul_right 2 he).trans (by decide)
  have hcl := h.err.mul_limited k.err h.mag he' h' (by decide) he''
  exact ⟨hh, hcl⟩

lemma Trig.small_turn {x y u v e} (h : Trig den x u e) (k : Trig den y v 2)
    (he : e ≤ 1024) (hy : (e:ℝ) * |y| ≤ 32) :
    Trig den (x+y) (u.turn v) (e+40) := by
  have hf : e*2 ≤ den := by unfold den; omega
  have hs : (e:ℝ) * |Real.sin y| ≤ 32 :=
    (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (Nat.cast_nonneg _)).trans hy
  have hcc := h.c.mul k.c (hf := hf)
  have hss := small_mul h.s k.s he hs
  have hsc := h.s.mul k.c (hf := hf)
  have hcs := small_mul h.c k.s he hs
  constructor
  · rw [Real.cos_add]
    have ht := (hcc.sub hss).err.weaken (f := e+40) (by omega)
    simp only [Spin.turn]
    exact ht
  · rw [Real.sin_add]
    have ht := (hsc.add hcs).err.weaken (f := e+40) (by omega)
    simp only [Spin.turn]
    exact ht

def Axis.center (a : Axis) := realOf a.mid
def Axis.radius (a : Axis) := realOf a.rad

structure Axis.Valid (a : Axis) (x : ℝ) : Prop where
  left : a.rad ≤ a.mid
  mem : |x - a.center| ≤ a.radius
  steps : ∃ e ≤ 1024, Trig den a.center a.rot e ∧ a.ladder.verify a.rad e = true

lemma Axis.Valid.trig {a : Axis} {x : ℝ} (h : a.Valid x) :
    Trig den a.center a.rot 1024 := by
  obtain ⟨e, he, ht, _⟩ := h.steps
  exact ht.weaken he

lemma Axis.valid {a : Axis} {x : ℝ} (h : a.check = true) (hm : |x-a.center| ≤ a.radius) :
    a.Valid x := by
  simp only [check, Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq] at h
  obtain ⟨⟨⟨hl, hr⟩,ht⟩,hk⟩ := h
  refine ⟨hl, hm, 2, by decide, ?_, hk⟩
  rw [Spin.eq_of_check ht]
  exact trig_ok hr

lemma realOf_add (a b : ℕ) : realOf (a+b) = realOf a + realOf b := by
  simp only [realOf, Nat.cast_add, add_div]

lemma realOf_sub {a b : ℕ} (h : b ≤ a) : realOf (a-b) = realOf a - realOf b := by
  simp only [realOf, Nat.cast_sub h, sub_div]

lemma realOf_nonneg (a : ℕ) : 0 ≤ realOf a :=
  div_nonneg (Nat.cast_nonneg _) den_pos.le

lemma Axis.children_ok {a l r : Axis} {x : ℝ} (h : a.Valid x)
    (hch : a.children = some (l,r)) : l.Valid x ∨ r.Valid x := by
  obtain ⟨hl,hm,e,he,ht,hs⟩ := h
  unfold children at hch
  cases hh : a.ladder with
  | nil => rw [hh] at hch; contradiction
  | row v tail =>
    rw [hh] at hch hs
    simp only [Option.some.injEq, Prod.mk.injEq, Nat.sub_eq, Nat.add_eq] at hch
    obtain ⟨rfl,rfl⟩ := hch
    simp only [Ladder.verify, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.mul_eq,
      Nat.add_eq] at hs
    let w := Nat.div a.rad 2
    obtain ⟨⟨⟨⟨⟨hw, hw'⟩, hu⟩, he'⟩, hv⟩, hnext⟩ := hs
    change 2 * w = a.rad at hw
    change e * w ≤ 32 * den at hw'
    have hwr : realOf a.rad = realOf w + realOf w := by
      have heq : a.rad = w + w := by omega
      exact (congrArg realOf heq).trans (realOf_add _ _)
    have hwr' : w ≤ a.mid := by omega
    have ht' : Trig den (realOf w) v 2 := by
      rw [Spin.eq_of_check hv]
      exact trig_ok hu
    have hs' : (e:ℝ) * |realOf w| ≤ 32 := by
      rw [abs_of_nonneg (realOf_nonneg _), realOf, ← mul_div_assoc, div_le_iff₀ den_pos]
      exact_mod_cast hw'
    unfold center radius at hm
    rw [hwr, abs_le] at hm
    unfold center at ht
    rcases le_total x (realOf a.mid) with hx | hx
    · left
      refine ⟨by change w ≤ a.mid-w; omega, ?_, e+40, he', ?_, hnext⟩
      · change |x - realOf (a.mid-w)| ≤ realOf w
        rw [realOf_sub hwr', abs_le]
        constructor <;> linarith
      · change Trig den (realOf (a.mid-w)) (a.rot.turn v.back) (e+40)
        rw [realOf_sub hwr', sub_eq_add_neg]
        exact ht.small_turn ht'.back he (by rwa [abs_neg])
    · right
      refine ⟨by change w ≤ a.mid+w; omega, ?_, e+40, he', ?_, hnext⟩
      · change |x - realOf (a.mid+w)| ≤ realOf w
        rw [realOf_add, abs_le]
        constructor <;> linarith
      · simp only [center, realOf_add]
        exact ht.small_turn ht' he hs'

end
end Sphere.Proofs.M729Work
