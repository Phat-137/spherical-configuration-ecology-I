import SphereWork.M729.AxisTaylor
import SphereWork.M729.LineBounds

namespace Sphere.Proofs.M729Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable section

/-! The fixed-point lines enclose the five moment components. -/

open Real

abbrev Atom (g : Line) (x a b : ℝ) := Fits g x a b 8 20000

lemma Trig.twice {u z} (h : Trig den u z 1024) :
    Trig den (2*u) (z.turn z) 4100 := by
  rw [two_mul]
  exact h.turn h

lemma Trig.phase {u z e} (h : Trig den u z e) (b : Bool) :
    Near den (wave b u) (z.phase b) 1 e := by cases b; exact h.c; exact h.s

lemma Trig.slope {u z e} (h : Trig den u z e) (b : Bool) :
    Near den (slopeWave b u) (z.slope b) 1 e := by cases b; exact h.s.neg; exact h.c

private lemma atom {x a b T V U E : ℝ} {t v u e : ℕ} {m₁ m₂ m₃ m₄ e₁ e₂ e₃ e₄ : ℕ}
    (ht : Near den T t m₁ e₁) (hv : Near den V v m₂ e₂) (hu : Near den U u m₃ e₃)
    (he : Near den E e m₄ e₄) (hx : |x - (T + V*a + U*b)| ≤ E)
    (hm : m₁ ≤ 8 ∧ m₂ ≤ 8 ∧ m₃ ≤ 8 ∧ m₄ ≤ 8 := by decide)
    (hf : e₁ ≤ 20000 ∧ e₂ ≤ 20000 ∧ e₃ ≤ 20000 ∧ e₄ ≤ 20000 := by decide) :
    Atom ⟨t,v,u,e⟩ x a b :=
  ⟨T,V,U,E,ht.widen hm.1 hf.1,hv.widen hm.2.1 hf.2.1,hu.widen hm.2.2.1 hf.2.2.1,
    he.widen hm.2.2.2 hf.2.2.2,hx⟩

variable {v u : Axis} {x y a b : ℝ}

lemma simple_ok (hM432 : M432) (hv : Sample v x a) :
    Atom (simple v) (cos x) a 0 := by
  have hr := hv.good.radius
  have hc := hv.good.trig.c
  have hs := hv.good.trig.s
  have he := (hr.mul hr).div 2
  rw [Nat.cast_ofNat] at he
  unfold simple
  apply atom hc (hs.neg.mul hr) fixed_zero he
  rw [hv.eq, mul_zero, add_zero, mul_assoc, ← sq]
  exact cos_step hM432 _ hv.offset

lemma doubled_ok (hM432 : M432) (hv : Sample v x a) :
    Atom (doubled v) (cos (2*x)) a 0 := by
  have hr := hv.good.radius
  have ht := hv.good.trig.twice
  have rr := hr.mul hr
  unfold doubled
  apply atom ht.c (ht.s.neg.mul (hr.add hr)) fixed_zero (rr.add rr)
  rw [hv.eq, mul_zero, add_zero, mul_assoc, ← two_mul, mul_assoc, ← two_mul, ← sq]
  exact cos_double_step hM432 _ hv.offset

lemma first_ok (hM432 : M432) (s : Bool) (hv : Sample v x a) (hu : Sample u y b) :
    Atom (firstLine s v u) (cos x * wave s y) a b := by
  have hr := hv.good.radius
  have hs := hu.good.radius
  have ht := hv.good.trig
  have hw := hu.good.trig.phase s
  have hd := hu.good.trig.slope s
  have h := hr.add hs
  have he := (h.mul h).div 2
  rw [Nat.cast_ofNat] at he
  unfold firstLine
  apply atom (ht.c.mul hw) ((ht.s.mul hw).neg.mul hr) ((ht.c.mul hd).mul hs) he
  have hx := wave_step hM432 s v.center u.center hv.offset hu.offset
  rw [hv.eq, hu.eq, ← sq]
  simpa only [mul_assoc] using hx

lemma radial_ok (hM432 : M432) (hv : Sample v x a) (b : ℝ) :
    Atom (radial v) (cos x ^ 2) a b := by
  have hr := hv.good.radius
  have hc := hv.good.trig.c
  have hs := hv.good.trig.twice.s
  unfold radial
  apply atom (hc.mul hc) (hs.neg.mul hr) fixed_zero (hr.mul hr)
  rw [hv.eq, zero_mul, add_zero, mul_assoc, ← sq, ← sq]
  exact cos_square_step hM432 _ hv.offset

lemma second_ok (hM432 : M432) (s : Bool) (hv : Sample v x a) (hu : Sample u y b) :
    Atom (secondLine s v u) (cos x^2 * wave s (2*y)) a b := by
  have hr := hv.good.radius
  have hs := hu.good.radius
  have ht := hv.good.trig
  have hw := hu.good.trig.twice.phase s
  have hd := hu.good.trig.twice.slope s
  have c := ht.c.mul ht.c
  have h := hr.add hs
  unfold secondLine
  apply atom (c.mul hw) ((ht.twice.s.mul hw).neg.mul hr) ((c.mul hd).mul (hs.add hs))
    ((h.mul h).add (hs.mul hs))
  have hx := square_wave_step hM432 s v.center u.center hv.offset hu.offset
  rw [hv.eq, hu.eq]
  convert hx using 1
  · congr 1
    ring
  · ring

end
end Sphere.Proofs.M729Work
