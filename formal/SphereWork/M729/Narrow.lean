import SphereWork.M729.WindowBounds
import SphereWork.M729.Enumeration

namespace Sphere.Proofs.M729Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable section

/-! Recover the original labels, including the nonnegative endpoint h=0. -/

def Outcome (X : Points 8) : Prop :=
  compareFromFive X ∨ ∃ c a b m h k d : ℝ, X = twoFixed c a b m h k d ∧
    twoNarrow c a b m h k d

private lemma sqrt_close (x y : ℝ)
    (h : 70/1000 < y ∧ 4 < 2*(y+70/1000)^2+x^2 ∧ 2*(y-70/1000)^2+x^2 < 4) :
    |y/2 - Real.sqrt ((1-(x/2)^2)/2)| < 0.035 := by
  have hz : 0 ≤ (1-(x/2)^2)/2 := by nlinarith [h.2.2, sq_nonneg (y-70/1000)]
  have hs := Real.sq_sqrt hz
  have hr := Real.sqrt_nonneg ((1-(x/2)^2)/2)
  have h1 : Real.sqrt ((1-(x/2)^2)/2) < y/2 + 35/1000 :=
    lt_of_pow_lt_pow_left₀ 2 (by linarith [h.1]) (by linarith only [h.2.1,hs])
  have h2 : y/2 - 35/1000 < Real.sqrt ((1-(x/2)^2)/2) :=
    lt_of_pow_lt_pow_left₀ 2 hr (by linarith only [h.2.2,hs])
  rw [show (0.035:ℝ) = 35/1000 by norm_num, abs_lt]
  constructor <;> linarith

def Retained (ω : Seven ℝ) : Prop :=
  0.466 < coeffB ω ∧ coeffB ω < 0.614 ∧ coeffH ω < 0.03 ∧
    |coeffD ω| < 0.03 ∧ |coeffK ω| < 0.03 ∧
    |coeffB ω - coeffC ω| < 0.08 ∧ |coeffB ω - coeffA ω| < 0.08 ∧
    |coeffC ω + coeffA ω - 2*coeffB ω| < 0.05 ∧
    |coeffM ω - Real.sqrt ((1-coeffB ω^2)/2)| < 0.035

set_option maxHeartbeats 1200000 in
private lemma retained (ω : Seven ℝ) {c a p q h y z : Window}
    (hc : c.Contains (coeffC ω)) (ha : a.Contains (coeffA ω))
    (hp : p.Contains (px ω.p ω.y)) (hq : q.Contains (px ω.q ω.z))
    (hh : h.Contains (coeffH ω)) (hy : y.Contains (py ω.p ω.y)) (hz : z.Contains (py ω.q ω.z))
    (ok : retainTest c a p q h y z = true) : Retained ω := by
  simp only [retainTest, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩ := ok
  have hb := (hp.add hq).neg
  have r0 := hb.greater h0
  have r1 := hb.less h1
  have r2 := hh.less h2
  have r3 := (hp.sub hq).abs_lt h3
  have r4 := (hz.sub hy).abs_lt h4
  have r5 := (hb.sub (hc.add hc)).abs_lt h5
  have r6 := (hb.sub (ha.add ha)).abs_lt h6
  have r7 := ((hc.add ha).sub hb).abs_lt h7
  have r8 := sqrt_close _ _ (root_bounds hb (hy.add hz) h0 h8)
  simp only [abs_lt, Nat.cast_ofNat] at r3 r4 r5 r6 r7
  rw [Nat.cast_ofNat] at r0 r1 r2
  unfold Retained coeffB coeffD coeffK coeffM
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,r8⟩
  all_goals norm_num
  all_goals try rw [abs_lt]
  all_goals try constructor
  all_goals linarith

lemma retain_ok (hM432 : M432) {ω z : Seven ℝ} {b : Box} (hs : Samples b ω z)
    (ok : retain b = true) : Retained ω := by
  cases b
  exact retained ω
    (window_ok (simple_ok hM432 hs.a) hs.a.bound (by norm_num))
    (window_ok (first_ok hM432 false hs.l hs.x) hs.l.bound hs.x.bound)
    (window_ok (first_ok hM432 false hs.p hs.y) hs.p.bound hs.y.bound)
    (window_ok (first_ok hM432 false hs.q hs.z) hs.q.bound hs.z.bound)
    (window_ok (first_ok hM432 true hs.l hs.x) hs.l.bound hs.x.bound)
    (window_ok (first_ok hM432 true hs.p hs.y) hs.p.bound hs.y.bound)
    (window_ok (first_ok hM432 true hs.q hs.z) hs.q.bound hs.z.bound) ok

lemma retention {ω : Seven ℝ} (h : Ordered ω) (hr : Retained ω)
    (ht : MaxLt (chart ω) 0.370) : Outcome (chart ω) := by
  obtain ⟨h₀,h₁,hs⟩ := hr
  exact .inr ⟨_,_,_,_,_,_,_,recover h, (recover h) ▸ ht,h₀,h₁,h.coeffH_nonneg,hs⟩

end
end Sphere.Proofs.M729Work
