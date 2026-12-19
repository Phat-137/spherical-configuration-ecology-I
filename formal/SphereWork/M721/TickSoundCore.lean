import SphereWork.M721.OutsideTicks
import SphereWork.M721.PrincipalAngles
import SphereWork.M721.CheckedBounds
import Mathlib.Tactic.Linarith

/-! Sound scalar operations for the middle and outer dyadic replay.
The one-sided H estimates enclose a cosine deficit, not the cosine at
the endpoint itself; both signs include the common zero boundary. -/
noncomputable section
namespace Sphere.Proofs.M721Work.TickForce

lemma posDiv_sound {a b k : I} {x y : ℝ} (h : posDiv a b=some k)
    (ha : a.encloses x) (hb : b.encloses y) : k.encloses (x/y) := by
  unfold posDiv at h
  split at h
  · next hp =>
    have he := Option.some.inj h
    subst k
    exact Dyadic.div_sound hp ha hb
  · contradiction

lemma root_sound {a k : I} {x : ℝ} (h : root a=some k)
    (hx : a.encloses x) (hx0 : 0≤x) : k.encloses (Real.sqrt x) := by
  unfold root at h
  split at h
  · next hp =>
    have he := Option.some.inj h
    subst k
    exact Dyadic.sqrtInterval_sound hp.2 hx hx0
  · contradiction

lemma interval_exclusion {A B : I} {x : ℝ} (h : disjoint A B=true)
    (hA : A.encloses x) (hB : B.encloses x) : False := by
  have ht : min A.hi B.hi < max A.lo B.lo := of_decide_eq_true h
  have hl : max (A.lo:ℝ) (B.lo:ℝ) ≤ Dyadic.scale*x := max_le hA.1 hB.1
  have hu : Dyadic.scale*x ≤ min (A.hi:ℝ) (B.hi:ℝ) := le_min hA.2 hB.2
  have hh : min (A.hi:ℝ) (B.hi:ℝ) < max (A.lo:ℝ) (B.lo:ℝ) := by
    exact_mod_cast ht
  exact (not_le_of_gt hh) (hl.trans hu)

lemma rel_sound {A : I} {x y : ℝ} (h : A.encloses x) (hy : 0≤y) (hxy : y≤x) :
    (rel A).encloses y := by
  constructor
  · simpa only [rel,Int.cast_zero] using mul_nonneg Dyadic.scale_pos.le hy
  · exact (mul_le_mul_of_nonneg_left hxy Dyadic.scale_pos.le).trans h.2

lemma sym_bound_sound {A : I} {a s : ℝ} (h : A.encloses a) (hs : |s|≤a) :
    (sym A).encloses s := by
  have hu : Dyadic.scale*a≤(A.magnitude:ℝ) := h.2.trans
    (by exact_mod_cast (le_max_right (-A.lo) A.hi : A.hi≤A.magnitude))
  have hl : -(A.magnitude:ℝ)≤Dyadic.scale*s := by
    calc
      -(A.magnitude:ℝ) ≤ -(Dyadic.scale*a) := neg_le_neg hu
      _ ≤ Dyadic.scale*s := by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (abs_le.mp hs).1 Dyadic.scale_pos.le
  refine ⟨?_,?_⟩
  · simpa only [sym,Dyadic.symmetric,Int.cast_neg] using hl
  · exact (mul_le_mul_of_nonneg_left (abs_le.mp hs).2 Dyadic.scale_pos.le).trans hu

lemma cosB_sound {A B : I} {a : ℝ} (h : cosB A=some B) (hA : A.encloses a)
    (ha : a^2≤1) : B.encloses (Real.sqrt (1-a^2)) := by
  apply root_sound h (Dyadic.sub_sound (Dyadic.exact_sound 1) (Dyadic.squareInterval_sound hA))
  exact sub_nonneg.mpr ha

lemma cosine_deficit_sound {A B : I} {a x : ℝ} (h : cosB A=some B)
    (hA : A.encloses a) (ha : a≤1) (hb : |Real.sin x|≤a)
    (hx : 0≤Real.cos x) : (rel ((1:I)-B)).encloses (1-Real.cos x) := by
  have ha0 := (abs_nonneg _).trans hb
  have hsq : a^2≤1 := by simpa only [one_pow] using
    (sq_le_sq₀ ha0 (show (0:ℝ)≤1 by norm_num)).mpr ha
  have hb2 : Real.sin x^2≤a^2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) ha0).mpr hb
  have hs : Real.sqrt (1-a^2)≤Real.cos x := by
    rw [cosine_as_sqrt hx]
    exact Real.sqrt_le_sqrt (sub_le_sub_left hb2 _)
  apply rel_sound
    (Dyadic.sub_sound (Dyadic.exact_sound 1) (cosB_sound h hA hsq))
    (sub_nonneg.mpr (Real.cos_le_one x))
  exact sub_le_sub_left hs _

lemma clip_nonnegative_sound {A : I} {x : ℝ} (hA : A.encloses x) (hx : 0≤x) :
    (⟨max A.lo 0,A.hi⟩ : I).encloses x := by
  simpa only [Dyadic.nonnegativePart,max_comm] using Dyadic.nonnegativePart_sound hA hx

lemma clip_nonpositive_sound {A : I} {x : ℝ} (hA : A.encloses x) (hx : x≤0) :
    (⟨A.lo,min A.hi 0⟩ : I).encloses x := by
  have h := mul_nonpos_of_nonneg_of_nonpos Dyadic.scale_pos.le hx
  refine ⟨hA.1,?_⟩
  simpa only [Int.cast_min,Int.cast_zero] using le_min hA.2 h

end Sphere.Proofs.M721Work.TickForce
