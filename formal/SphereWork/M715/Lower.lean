import SphereWork.M715.Orders
namespace Sphere.M715
open Sphere.Numerics

def pairOK (p c i j H w : R) (n : ℤ) : Bool :=
  let low := p.sub (H.mul c)
  let high := p.add (H.mul c)
  let v := R.two.mul ((i.mul (p.sub w)).add (j.mul c))
  let u := (H.mul i).add j
  let a := high.sub w
  decide (0 ≤ c.lo ∧ 0 ≤ u.lo ∧ (
    (w.hi ≤ low.lo ∧ n ≤ v.lo) ∨
    (high.hi ≤ w.lo ∧ n ≤ 0) ∨
    (0 ≤ a.lo ∧ 0 ≤ n ∧ H.hi*n ≤ a.lo*u.lo ∧ (low.hi ≤ w.lo ∨ n ≤ v.lo)) ∨
    (n ≤ 0 ∧ n ≤ v.lo) ∨ (n ≤ 0 ∧ 0 ≤ i.lo ∧ 0 ≤ j.lo)))

theorem nonpos_decode {n : ℤ} (h : n ≤ 0) : decode n ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr h) (by change (0:ℝ) ≤ 68719476736; norm_num)

private theorem product_bound {a u H : R} {x y z : ℝ} {n : ℤ}
    (ha : a.Has x) (hu : u.Has y) (hH : H.Has z) (hn : 0 ≤ n)
    (hx : 0 ≤ a.lo) (hy : 0 ≤ u.lo) (he : H.hi*n ≤ a.lo*u.lo) :
    z*decode n ≤ x*y := by
  have e : (H.hi : ℝ)*n ≤ (a.lo:ℝ)*u.lo := by exact_mod_cast he
  have l := mul_le_mul_of_nonneg_right hH.2 (Int.cast_nonneg hn)
  have r := mul_le_mul ha.1 hu.1 (Int.cast_nonneg hy)
    ((Int.cast_nonneg hx).trans ha.1)
  have g := l.trans (e.trans r)
  change z*((n:ℝ)/68719476736) ≤ x*y
  rw [← mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℝ) < 68719476736)]
  linarith only [g]

theorem pairOK_sound {p c i j H w : R} {P C I J T W : ℝ} {n : ℤ}
    (hp : p.Has P) (hc : c.Has C) (hi : i.Has I) (hj : j.Has J)
    (hH : H.Has T) (hw : w.Has W) (ht : 0 < T) (ok : pairOK p c i j H w n = true) :
    T*decode n ≤ edgePair P C I J T W := by
  have low := hp.sub (hH.mul hc)
  have high := hp.add (hH.mul hc)
  have val := R.two_ok.mul ((hi.mul (hp.sub hw)).add (hj.mul hc))
  have u := (hH.mul hi).add hj
  simp only [pairOK,decide_eq_true_eq] at ok
  obtain ⟨h1,h2,ok⟩ := ok
  have cp := hc.nonneg h1
  have up := u.nonneg h2
  rcases ok with ⟨l,r⟩|⟨l,r⟩|⟨a,b,d,e⟩|⟨l,r⟩|⟨l,r,s⟩
  · exact edgePair_lower ht cp up (.inl ⟨hw.le low l,lower_decode val r⟩)
  · exact edgePair_lower ht cp up (.inr (.inl ⟨high.le hw l,nonpos_decode r⟩))
  · exact edgePair_lower ht cp up (.inr (.inr (.inl
      ⟨product_bound (high.sub hw) u hH b a h2 d,e.imp (low.le hw) (lower_decode val)⟩)))
  · exact edgePair_lower ht cp up (.inr (.inr (.inr ⟨nonpos_decode l,lower_decode val r⟩)))
  · apply (mul_nonpos_of_nonneg_of_nonpos ht.le (nonpos_decode l)).trans
    unfold edgePair
    have d := max_le_max (le_refl (0:ℝ)) (show P-T*C-W ≤ P+T*C-W by linarith [mul_nonneg ht.le cp])
    have e := mul_le_mul_of_nonneg_left d (hj.nonneg s)
    have ti := mul_nonneg ht.le (hi.nonneg r)
    linarith only [e,mul_nonneg ti (le_max_left (0:ℝ) (P+T*C-W)),
      mul_nonneg ti (le_max_left (0:ℝ) (P-T*C-W))]

end Sphere.M715
