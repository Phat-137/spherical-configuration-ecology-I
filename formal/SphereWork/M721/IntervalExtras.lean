import SphereWork.M721.Dyadic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Operations specific to the numerical M721 checker. Unlike multiplication
by itself, interval squaring keeps a zero lower endpoint on sign-crossing
intervals. Square roots are still verified explicitly before use. -/
namespace Sphere.Proofs.M721Work.Dyadic

def magnitude (I : Dyadic) : ℤ := max (-I.lo) I.hi
def symmetric (I : Dyadic) : Dyadic := ⟨-I.magnitude,I.magnitude⟩
def nonnegativePart (I : Dyadic) : Dyadic := ⟨max 0 I.lo,I.hi⟩

def lowSquareTick (I : Dyadic) : ℤ :=
  if I.lo≤0 ∧ 0≤I.hi then 0 else min (I.lo^2) (I.hi^2)

def highSquareTick (I : Dyadic) : ℤ :=
  max (I.lo^2) (I.hi^2)

def squareInterval (I : Dyadic) : Dyadic :=
  ⟨floorTick (lowSquareTick I) S,ceilTick (highSquareTick I) S⟩

def sqrtInterval (I : Dyadic) : Dyadic :=
  ⟨Int.ofNat (Nat.sqrt (I.lo*S).toNat),Int.ofNat (Nat.sqrt (I.hi*S).toNat)+1⟩

lemma sqrtInterval_sound {I : Dyadic} {x : ℝ} (check : sqrtCheck I I.sqrtInterval)
    (hx : I.encloses x) (h0 : 0≤x) : I.sqrtInterval.encloses (Real.sqrt x) :=
  sqrt_sound check hx h0

lemma symmetric_sound {I : Dyadic} {x : ℝ} (hx : I.encloses x) :
    I.symmetric.encloses x := by
  have hlo : -(I.magnitude:ℝ) ≤ (I.lo:ℝ) := by
    have h : -I.lo≤I.magnitude := le_max_left _ _
    have hn : -I.magnitude ≤ I.lo := by simpa only [neg_neg] using neg_le_neg h
    exact_mod_cast hn
  have hhi : (I.hi:ℝ) ≤ (I.magnitude:ℝ) := by
    exact_mod_cast (le_max_right (-I.lo) I.hi : I.hi ≤ I.magnitude)
  exact ⟨by simpa only [symmetric,Int.cast_neg] using hlo.trans hx.1,hx.2.trans hhi⟩

lemma nonnegativePart_sound {I : Dyadic} {x : ℝ} (hx : I.encloses x) (hn : 0≤x) :
    I.nonnegativePart.encloses x := by
  have hl : (max (0:ℝ) (I.lo:ℝ)) ≤ scale*x :=
    max_le (mul_nonneg scale_pos.le hn) hx.1
  exact ⟨by simpa only [nonnegativePart,Int.cast_max,Int.cast_zero] using hl,hx.2⟩

lemma disjoint_intervals {I J : Dyadic} (h : I.hi<J.lo ∨ J.hi<I.lo) :
    ∀ x, I.encloses x → J.encloses x → False := by
  intro x hi hj
  rcases h with h|h
  · have hs : (I.hi:ℝ)<(J.lo:ℝ) := by exact_mod_cast h
    exact (not_le_of_gt hs) (hj.1.trans hi.2)
  · have hs : (J.hi:ℝ)<(I.lo:ℝ) := by exact_mod_cast h
    exact (not_le_of_gt hs) (hi.1.trans hj.2)

lemma squareInterval_sound {I : Dyadic} {x : ℝ} (hx : I.encloses x) :
    I.squareInterval.encloses (x^2) := by
  have lower : (lowSquareTick I : ℝ) ≤ (scale*x)^2 := by
    unfold lowSquareTick
    split
    · simpa only [Int.cast_zero] using sq_nonneg (scale*x)
    · next hs =>
        by_cases hl : 0≤I.lo
        · have hl' : 0≤(I.lo:ℝ) := by exact_mod_cast hl
          have ht := (sq_le_sq₀ hl' (hl'.trans hx.1)).mpr hx.1
          have hmin : (min (I.lo^2) (I.hi^2):ℤ) ≤ I.lo^2 := min_le_left _ _
          exact (by exact_mod_cast hmin : ((min (I.lo^2) (I.hi^2):ℤ):ℝ)≤(I.lo:ℝ)^2).trans ht
        · have hu : I.hi≤0 := by
            by_contra! hh
            exact hs ⟨(lt_of_not_ge hl).le,hh.le⟩
          have hu' : (I.hi:ℝ)≤0 := by exact_mod_cast hu
          have ht : (I.hi:ℝ)^2≤(scale*x)^2 := by
            have hh := (sq_le_sq₀ (neg_nonneg.mpr hu') (neg_nonneg.mpr (hx.2.trans hu'))).mpr
              (neg_le_neg hx.2)
            simpa only [neg_sq] using hh
          have hmin : (min (I.lo^2) (I.hi^2):ℤ) ≤ I.hi^2 := min_le_right _ _
          exact (by exact_mod_cast hmin : ((min (I.lo^2) (I.hi^2):ℤ):ℝ)≤(I.hi:ℝ)^2).trans ht
  have upper : (scale*x)^2 ≤ (highSquareTick I:ℝ) := by
    unfold highSquareTick
    rcases le_total 0 (scale*x) with h | h
    · have ht := (sq_le_sq₀ h (h.trans hx.2)).mpr hx.2
      have he : I.hi^(2:ℕ) ≤ max (I.lo^(2:ℕ)) (I.hi^(2:ℕ)) := le_max_right _ _
      exact ht.trans (by exact_mod_cast he)
    · have ht : (scale*x)^2 ≤ (I.lo:ℝ)^2 := by
        have hh := (sq_le_sq₀ (neg_nonneg.mpr h) (neg_nonneg.mpr (hx.1.trans h))).mpr
          (neg_le_neg hx.1)
        simpa only [neg_sq] using hh
      have he : I.lo^(2:ℕ) ≤ max (I.lo^(2:ℕ)) (I.hi^(2:ℕ)) := le_max_left _ _
      exact ht.trans (by exact_mod_cast he)
  have h₁ : ((floorTick (lowSquareTick I) S : ℤ):ℝ)*scale ≤ (lowSquareTick I:ℝ) := by
    unfold floorTick scale
    exact_mod_cast (Int.ediv_mul_le (lowSquareTick I) int_scale_pos.ne')
  have h₂ : (highSquareTick I:ℝ) ≤ ((ceilTick (highSquareTick I) S : ℤ):ℝ)*scale := by
    unfold ceilTick scale
    have eq := Int.ediv_mul_le (-(highSquareTick I)) int_scale_pos.ne'
    exact_mod_cast (by simpa only [neg_mul,neg_neg] using neg_le_neg eq :
      highSquareTick I ≤ -((-highSquareTick I)/S)*S)
  have hs : (scale*x)^2 = scale*x^2*scale := by ring
  refine ⟨cancelRight scale_pos ?_,cancelRight scale_pos ?_⟩
  · rw [← hs]
    exact h₁.trans lower
  · rw [← hs]
    exact upper.trans h₂

end Sphere.Proofs.M721Work.Dyadic
