import SphereWork.M729.Support

namespace Sphere.Proofs.M729Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable section

/-!
At a fixed reciprocal power the two grid bounds may be joined by a secant.
To extend it to the clipped part of the height interval, move its lower
endpoint to the left for an increasing secant, and its upper endpoint to
the right for a decreasing one. The resulting inequality is affine in the
seven original offsets. The slope can differ between the two powers.
-/

private lemma between {f : ℝ → ℝ} {s : Set ℝ} (hf : ConvexOn ℝ s f)
    {l u x D P Q : ℝ} (hl : l ∈ s) (hu : u ∈ s) (hxl : l ≤ x) (hxu : x ≤ u)
    (hd : 0 ≤ D) (hfl : D * f l ≤ P + Q*l) (hfu : D * f u ≤ P + Q*u) :
    D * f x ≤ P + Q*x := by
  rcases eq_or_lt_of_le (hxl.trans hxu) with he | h
  · rwa [show x = l by linarith]
  let a := (u-x)/(u-l)
  let b := (x-l)/(u-l)
  have hpos : 0 < u - l := sub_pos.mpr h
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hxu) hpos.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hxl) hpos.le
  have hab : a + b = 1 := by
    dsimp [a, b]
    field_simp
    ring
  have hh : a*l + b*u = x := by
    dsimp [a, b]
    field_simp
    ring
  have hc := hf.2 hl hu ha hb hab
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hh] at hc
  calc
    _ ≤ D * (a * f l + b * f u) := mul_le_mul_of_nonneg_left hc hd
    _ = a * (D * f l) + b * (D * f u) := by ring
    _ ≤ a * (P + Q*l) + b * (P + Q*u) :=
      add_le_add (mul_le_mul_of_nonneg_left hfl ha) (mul_le_mul_of_nonneg_left hfu hb)
    _ = (a+b) * P + Q * (a*l+b*u) := by ring
    _ = _ := by rw [hab, hh, one_mul]

def Secant (x lo hi l u L U T : ℝ) : Prop :=
  if l = u then L ≤ T else
    let A := if L ≤ U then min l lo else l
    let B := if L ≤ U then u else max u hi
    (B-x)*L + (x-A)*U ≤ (B-A)*T

theorem Secant.sound {f : ℝ → ℝ} {s : Set ℝ} (hf : ConvexOn ℝ s f)
    {x lo hi l u L U T : ℝ} (hl : l ∈ s) (hu : u ∈ s) (hlu : l ≤ u)
    (hx : x ∈ Set.Icc lo hi) (hfl : f l ≤ L) (hfu : f u ≤ U)
    (h : Secant x lo hi l u L U T) :
    f (max l (min u x)) ≤ T := by
  unfold Secant at h
  rcases eq_or_lt_of_le hlu with he | hlt
  · rw [ite_eq_left he] at h
    rw [← he, max_eq_left (min_le_left _ _)]
    exact hfl.trans h
  rw [ite_eq_right (ne_of_lt hlt)] at h
  let A := if L ≤ U then min l lo else l
  let B := if L ≤ U then u else max u hi
  change (B-x)*L + (x-A)*U ≤ (B-A)*T at h
  have hA : A ≤ l := by dsimp [A]; split <;> simp
  have hB : u ≤ B := by dsimp [B]; split <;> simp
  have hd : 0 < B-A := by linarith
  have hl' (z : ℝ) (hz : min l lo ≤ z) (hz' : z ≤ l) :
      (B-A)*f l ≤ B*L - A*U + (U-L)*z := by
    apply (mul_le_mul_of_nonneg_left hfl hd.le).trans
    have hp : 0 ≤ (z-A)*(U-L) := by
      dsimp [A]
      split
      · exact mul_nonneg (by linarith) (by linarith)
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    linarith only [hp]
  have hu' (z : ℝ) (hz : u ≤ z) (hz' : z ≤ max u hi) :
      (B-A)*f u ≤ B*L - A*U + (U-L)*z := by
    apply (mul_le_mul_of_nonneg_left hfu hd.le).trans
    have hp : 0 ≤ (z-B)*(U-L) := by
      dsimp [B]
      split
      · exact mul_nonneg (by linarith) (by linarith)
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    linarith only [hp]
  apply le_of_mul_le_mul_left _ hd
  refine le_trans ?_ h
  rw [show (B-x)*L + (x-A)*U = B*L - A*U + (U-L)*x by ring]
  rcases le_total x l with hxl | hxl
  · rw [max_eq_left ((min_le_right _ _).trans hxl)]
    exact hl' x ((min_le_right _ _).trans hx.1) hxl
  rcases le_total u x with hxu | hxu
  · rw [min_eq_left hxu, max_eq_right hlu]
    exact hu' x hxu (hx.2.trans (le_max_right _ _))
  rw [min_eq_right hxu, max_eq_right hxl]
  exact between hf hl hu hxl hxu hd.le
    (hl' l (min_le_left _ _) le_rfl) (hu' u le_rfl (le_max_left _ _))

def atEnd (a : ℕ) (r S β x lo hi l u T : ℝ) : Prop :=
  ∃ L U, supportPower a S β l r ≤ L ∧ supportPower a S β u r ≤ U ∧
    Secant x lo hi l u L U T

theorem support_band (hM431 : M431) {a : ℕ} {r S β x lo hi l u T q : ℝ}
    (ha : 1 < a) (hb : 0 ≤ β) (hx : x ∈ Set.Icc lo hi)
    (hl : (0.265 : ℝ) ≤ l) (hu : u ≤ (1 : ℝ)/3) (hlu : l ≤ u)
    (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q ≤ 1)
    (h₁ : atEnd a 1 S β x lo hi l u T) (h₂ : atEnd a r S β x lo hi l u T) :
    supportPower a S β (max l (min u x)) q ≤ T := by
  have hv : max l (min u x) ∈ Set.Icc (0.265 : ℝ) (1/3) :=
    ⟨hl.trans (le_max_left _ _), max_le (hlu.trans hu) ((min_le_left _ _).trans hu)⟩
  have hc := hM431 a S β ha hb
  have he (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (h : atEnd a p S β x lo hi l u T) :
      supportPower a S β (max l (min u x)) p ≤ T := by
    obtain ⟨L, U, hL, hU, hS⟩ := h
    exact hS.sound (hc.1 p hp) ⟨hl, hlu.trans hu⟩ ⟨hl.trans hlu, hu⟩ hlu hx hL hU
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr, hrq.trans hq⟩
  have ho : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  simpa using between (D := 1) (P := T) (Q := 0) (hc.2 _ hv) hr' ho hrq hq
    zero_le_one (by simpa using he r hr' h₂) (by simpa using he 1 ho h₁)

end
end Sphere.Proofs.M729Work
