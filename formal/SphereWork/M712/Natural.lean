import SphereWork.M712.Reference

namespace Sphere.M712Bridge.Fx
open Sphere.Tasks Real

def row (B : Box) :=
  polarRow ⟨cosine (B 0),sine (B 0),neg (cosine (B 3)),sine (B 3)⟩
    ⟨cosine (B 1),sine (B 1),cosine (B 4),sine (B 4)⟩
    ⟨cosine (B 2),sine (B 2),cosine (B 5),neg (sine (B 5))⟩

theorem row_ok {a b m h k d : ℝ} {p : Fin 6 → ℝ} {B : Box}
    (hc : chart p a b m h k d) (hm : contains B p) (hb : inside B = true) :
    Valid (row B) a b m h k d := by
  have hv (i : Fin 6) : 0 ≤ (B i).1 ∧ (B i).2 ≤ S := by
    unfold inside at hb
    obtain ⟨hl,hu⟩ := of_decide_eq_true hb i
    fin_cases i <;> norm_num [initial,S] at * <;> omega
  have fit (i : Fin 6) : Fits (B i) (p i/unit) := by
    unfold Fits; rw [mul_div_cancel₀ _ pos.ne']; exact hm i
  have co (i : Fin 6) : Fits (cosine (B i)) (cos (angle p i)) :=
    cosine_ok (fit i) (hv i).1 (hv i).2
  have si (i : Fin 6) : Fits (sine (B i)) (sin (angle p i)) :=
    sine_ok (fit i) (hv i).1 (hv i).2
  unfold row
  refine polar_valid hc (root_mem hm hb) ?_ ?_ ?_
  · rw [Polar.Good,cos_pi_sub,sin_pi_sub]
    exact ⟨co 0,si 0,(co 3).neg,si 3⟩
  · exact ⟨co 1,si 1,co 4,si 4⟩
  · rw [Polar.Good,cos_neg,sin_neg]
    exact ⟨co 2,si 2,co 5,(si 5).neg⟩

def slopeI (T : Fin 12 → R) (Z : Fin 12 → ℤ) (n : ℕ) :=
  weightedTotal (fun i => mul (power (point (Z i)) n) (sub (mul Iscale (add Ione (T i))) Ione))
def interceptI (Z : Fin 12 → ℤ) (n : ℕ) :=
  weightedTotal (fun i => mul (power (point (Z i)) n) (sub Ione (times (sub (point (Z i)) Ione) n)))

structure Witness where
  Z : Fin 12 → ℤ
  s : ℤ
  c : ℤ

def validLine (T : Fin 12 → R) (w : Witness) (n : ℕ) :=
  decide (∀ i, 0 ≤ w.Z i) && decide (w.s ≤ (slopeI T w.Z n).1) &&
    decide (w.c ≤ (interceptI w.Z n).1)

theorem point_ok (i : ℤ) : Fits (point i) ((i:ℝ)/unit) := by
  simp [Fits,point,mul_div_cancel₀ _ pos.ne']

def Minorant (Y : Points 7) (w : Witness) (n : ℕ) : Prop :=
  ∃ z : Fin 12 → ℝ, (∀ i, 0 ≤ z i) ∧
    (w.s:ℝ) ≤ unit * ∑ i, weight i * ((z i)^n * (scale*(1+edges Y i)-1)) ∧
    (w.c:ℝ) ≤ unit * ∑ i, weight i * ((z i)^n * (1 - n*(z i-1)))

theorem natural_ok {T : Fin 12 → R} {Y : Points 7} {w : Witness} {n : ℕ}
    (fit : ∀ i, Fits (T i) (edges Y i)) (ok : validLine T w n = true) : Minorant Y w n := by
  simp only [validLine,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hn,h1⟩,h2⟩ := ok
  have hp (i : Fin 12) := power_ok (point_ok (w.Z i)) n
  have hs := weighted_ok (fun i => (hp i).mul ((scale_ok.mul (one_ok.add (fit i))).sub one_ok))
  have hb := weighted_ok (fun i => (hp i).mul (one_ok.sub (times_ok ((point_ok (w.Z i)).sub one_ok) n)))
  refine ⟨fun i => (w.Z i : ℝ)/unit,fun i => div_nonneg (by exact_mod_cast hn i) pos.le,
    le_trans ?_ hs.1,le_trans ?_ hb.1⟩
  · exact_mod_cast h1
  · exact_mod_cast h2
end Sphere.M712Bridge.Fx

