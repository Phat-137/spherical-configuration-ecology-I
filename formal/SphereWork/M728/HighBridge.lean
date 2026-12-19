import SphereWork.M728.Reference

namespace Sphere.Work.M728
open Sphere.Tasks
open scoped BigOperators
noncomputable section

def normalizedEdge (t : ℝ) : ℝ := (3/4)*(1+t)

/-- One edge strictly above .46 suffices once the exponent is at least 24. -/
theorem high_single_edge (h427 : M427) {n : ℕ} (hn : 24 ≤ n) {t : ℝ}
    (ht : 0.46 < t) : normalizedJ n < normalizedEdge t ^ n := by
  have h0 : (0:ℝ) ≤ 1.095 := by norm_num
  have hn0 : n ≠ 0 := by omega
  have hh : (1.095:ℝ) < normalizedEdge t := by unfold normalizedEdge; linarith
  have hp : (1.095:ℝ)^n < normalizedEdge t ^ n :=
    pow_lt_pow_left₀ hh h0 hn0
  have hm : (1.095:ℝ)^24 ≤ (1.095:ℝ)^n :=
    pow_le_pow_right₀ (by norm_num) hn
  have hb : (41/5:ℝ) < (1.095:ℝ)^24 := by norm_num
  exact (h427.1 hn).trans_lt (normalizedJ24_lt.trans (hb.trans_le (hm.trans hp.le)))

/- The three source-backed finite anchors cover every exponent from 24 onward. -/
set_option maxRecDepth 4096 in
theorem high_anchors_extend (h427 : M427) (z : Fin 12 → ℝ) (hz : ∀ i, 0 ≤ z i)
    (h24 : (9.7:ℝ) < ∑ i, z i^24) (h40 : (10.4:ℝ) < ∑ i, z i^40)
    (h80 : (12.2:ℝ) < ∑ i, z i^80) {n : ℕ} (hn : 24 ≤ n) :
    normalizedJ n < ∑ i, z i^n := by
  have hJ := (h427.1 hn).trans_lt normalizedJ24_lt
  have hn0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have worker {p : ℕ} (hp0 : 0 < p) (hpn : p ≤ n) {C : ℝ}
      (h : C < ∑ i, z i^p) :
      12+(n:ℝ)/p*(C-12) < ∑ i, z i^n := by
    have hpR : (0:ℝ) < (p:ℝ) := by exact_mod_cast hp0
    have hp := h427.2.1 12 p n z hp0 hpn hz
    have hM := mul_lt_mul_of_pos_left (sub_lt_sub_right h (12:ℝ)) (div_pos hn0 hpR)
    exact (add_lt_add_right hM (12:ℝ)).trans_le (by norm_num only [Nat.cast_ofNat] at hp; exact hp)
  suffices hsum : (41/5:ℝ) ≤ ∑ i, z i^n by exact hJ.trans_le hsum
  by_cases h39 : n ≤ 39
  · have hpos := worker (by decide : 0 < 24) hn h24
    have hN : (n:ℝ) ≤ 39 := by exact_mod_cast h39
    norm_num only [Nat.cast_ofNat] at hpos
    linarith
  · have hN40 : 40 ≤ n := by omega
    by_cases h79 : n ≤ 79
    · have hpos := worker (by decide : 0 < 40) hN40 h40
      have hN : (n:ℝ) ≤ 79 := by exact_mod_cast h79
      norm_num only [Nat.cast_ofNat] at hpos
      linarith
    · have hN80 : 80 ≤ n := by omega
      have hpos := worker (by decide : 0 < 80) hN80 h80
      norm_num only [Nat.cast_ofNat] at hpos
      linarith

end
end Sphere.Work.M728
