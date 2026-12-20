import SphereWork.M712.Edges
import ReplayCore

noncomputable section
namespace Sphere.M712Bridge
open Sphere.Tasks Sphere.Numerics

/-- Endpoint comparison against the real reference sequence in fixed-point units. -/
theorem bridgeChord {s b n k u v : ℤ} (ok : Sphere.Numerics.chord s b n k u v = true)
    {j : ℕ} (hj : n ≤ (j:ℤ)) (hk : (j:ℤ) ≤ k) {r : ℝ}
    (hu : n = k → r ≤ u)
    (conv : ((k:ℝ)-n)*r ≤ ((k:ℝ)-j)*u+((j:ℝ)-n)*v) :
    r < b+(j:ℝ)*s := by
  simp only [Sphere.Numerics.chord,decide_eq_true_eq] at ok
  have h1 : (u:ℝ) < n*(s:ℝ)+b := by exact_mod_cast ok.2.2.1
  have h2 : (v:ℝ) < k*(s:ℝ)+b := by exact_mod_cast ok.2.2.2
  have hn : (n:ℝ) ≤ j := by exact_mod_cast hj
  have hl : (j:ℝ) ≤ k := by exact_mod_cast hk
  rcases hn.eq_or_lt with e|e
  · rw [← e] at conv ⊢
    rcases ok.2.1.eq_or_lt with h|h
    · linarith [hu h]
    have hp : (n:ℝ) < k := by exact_mod_cast h
    have hle : r ≤ (u:ℝ) :=
      le_of_mul_le_mul_left (by linarith only [conv]) (sub_pos.mpr hp)
    linarith
  have h := mul_lt_mul_of_pos_left h2 (sub_pos.mpr e)
  have l := mul_le_mul_of_nonneg_left h1.le (sub_nonneg.mpr hl)
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr (e.le.trans hl))
  linarith only [conv,h,l]

theorem bridgeTail {s b n u : ℤ} (ok : tail s b n u = true)
    {j : ℕ} (hj : n ≤ (j:ℤ)) {r : ℝ} (hu : r ≤ u) :
    r < b+(j:ℝ)*s := by
  have a := tail_ge ok hj (le_refl u)
  rw [add_comm]
  exact lt_of_le_of_lt hu (by exact_mod_cast a)

variable (a b m h k d : ℝ)
local notation "Y" => oneFixed a b m h k d

theorem fixed_compare (j n : ℕ) (hj : n+1 ≤ j) (z : Fin 12 → ℝ)
    (hz : ∀ i, 0 ≤ z i) (scale S : ℝ) (hp : 0 < scale) (hS : 0 < S)
    (s c : ℤ) (hx : ∀ i, 0 ≤ scale * (1 + edges Y i))
    (hs : (s:ℝ) ≤ S * ∑ i, weight i * ((z i)^n * (scale*(1+edges Y i)-1)))
    (hb : (c:ℝ) ≤ S * ∑ i, weight i * ((z i)^n * (1 - n*(z i-1))))
    (ref : S * (scale^j * shiftSum reference7 j) < c+(j:ℝ)*s) :
    shiftSum reference7 j < shiftSum Y j := by
  have bound : scale^j * shiftSum reference7 j < (c:ℝ)/S + (j:ℝ)*((s:ℝ)/S) := by
    rw [← mul_div_assoc, ← add_div, lt_div_iff₀ hS, mul_comm]
    exact ref
  have step := compare_segment _ z hx hz n j hj _ _ _ ((div_le_iff₀ hS).mpr
    (by rw [mul_comm]; exact hs)) ((div_le_iff₀ hS).mpr (by rw [mul_comm]; exact hb)) bound
  rw [scaled] at step
  exact lt_of_mul_lt_mul_left step (pow_nonneg hp.le _)

end Sphere.M712Bridge
