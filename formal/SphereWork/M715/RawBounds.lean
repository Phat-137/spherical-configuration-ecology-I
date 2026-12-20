import SphereWork.M715.Jets

namespace Sphere.M715
open Sphere.Tasks Sphere.Numerics

def total (f : Fin 12 → R) : R := ⟨∑ i, (f i).lo, ∑ i, (f i).hi⟩

theorem total_ok {f : Fin 12 → R} {g : Fin 12 → ℝ}
    (h : ∀ i, (f i).Has (g i)) : (total f).Has (∑ i, g i) := by
  simp only [total,R.Has,Int.cast_sum,Finset.sum_mul]
  exact ⟨Finset.sum_le_sum fun i _ => (h i).1,Finset.sum_le_sum fun i _ => (h i).2⟩

theorem lower_decode {r : R} {y : ℝ} {z : ℤ} (h : r.Has y) (hz : z ≤ r.lo) :
    decode z ≤ y := by
  unfold decode
  apply (div_le_iff₀ (by change (0:ℝ) < 68719476736; norm_num)).mpr
  exact (show (z:ℝ) ≤ r.lo by exact_mod_cast hz).trans h.1

theorem upper_decode {r : R} {y : ℝ} {z : ℤ} (h : r.Has y) (hz : r.hi ≤ z) :
    y ≤ decode z := by
  unfold decode
  apply (le_div_iff₀ (by change (0:ℝ) < 68719476736; norm_num)).mpr
  exact h.2.trans (show (r.hi:ℝ) ≤ z by exact_mod_cast hz)

def below (g t : Fin 12 → R) (mass moment : R) (r : Raw) : Bool :=
  decide (r.d ≤ mass.lo ∧ r.c ≤ moment.lo ∧
    ∀ i, r.g i ≤ (g i).lo ∧
      (if 0 ≤ r.g i then r.z i ≤ (t i).lo ∧ (t i).hi ≤ r.l i
       else (t i).hi ≤ r.z i ∧ r.l i ≤ (t i).lo))

theorem below_ok {g t : Fin 12 → R} {mass moment : R} {r : Raw}
    {x : Params} {v : Shift}
    (hg : ∀ i, (g i).Has (weights (point x) (variation x v) i))
    (ht : ∀ i, (t i).Has (knots (point x) i))
    (hm : mass.Has (∑ i, weights (point x) (variation x v) i))
    (hf : moment.Has (∑ i, weights (point x) (variation x v) i * knots (point x) i))
    (h : below g t mass moment r = true) : AngularBounds x v r := by
  simp only [below,decide_eq_true_eq] at h
  refine ⟨lower_decode hm h.1,lower_decode hf h.2.1,fun i => lower_decode (hg i) (h.2.2 i).1,?_,?_⟩
  · intro i
    have e := (h.2.2 i).2
    split <;> rename_i hi
    · rw [if_pos hi] at e
      exact lower_decode (ht i) e.1
    · rw [if_neg hi] at e
      exact upper_decode (ht i) e.1
  · intro i
    have e := (h.2.2 i).2
    split <;> rename_i hi
    · rw [if_pos hi] at e
      exact upper_decode (ht i) e.2
    · rw [if_neg hi] at e
      exact lower_decode (ht i) e.2

def pureBox (p : Box36) (s : Speeds) (r : Raw) : Bool :=
  let f := frame p s
  f.positive && below f.g f.t (total f.g) (total fun i => (f.g i).mul (f.t i)) r

theorem pureBox_ok {p : Box36} {s : Speeds} {r : Raw} {x : Params} {v : Shift}
    (hx : holds p x) (hv : s.Has v) (ok : pureBox p s r = true) :
    AngularBounds x v r := by
  simp only [pureBox,Bool.and_eq_true] at ok
  obtain ⟨t,g⟩ := rows_ok hx hv ok.1
  exact below_ok g t (total_ok g) (total_ok fun i => (g i).mul (t i)) ok.2

end Sphere.M715

