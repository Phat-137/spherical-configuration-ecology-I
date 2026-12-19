import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Interval arithmetic for the real semantics of the 40-bit fixed-point
certificates in Appendix 10.3.2.  Negative endpoint products use Euclidean
floor; upper products use the negative of the floor of the negative. -/
namespace Sphere.Proofs.M721Work

structure Dyadic where
  lo : ℤ
  hi : ℤ
deriving DecidableEq, Repr

namespace Dyadic

def S : ℤ := 1099511627776

def scale : ℝ := (S : ℝ)

lemma int_scale_pos : (0:ℤ) < S := by decide

lemma scale_pos : (0:ℝ) < scale := by
  unfold scale
  exact_mod_cast int_scale_pos

lemma cancelRight {a b c : ℝ} (hc : 0<c) (h : a*c≤b*c) : a≤b := by
  by_contra! hn
  exact (not_lt_of_ge h) (mul_lt_mul_of_pos_right hn hc)

def encloses (I : Dyadic) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ scale*x ∧ scale*x ≤ (I.hi : ℝ)

def point (n : ℤ) : Dyadic := ⟨S*n,S*n⟩

def add (I J : Dyadic) : Dyadic := ⟨I.lo+J.lo,I.hi+J.hi⟩

def neg (I : Dyadic) : Dyadic := ⟨-I.hi,-I.lo⟩

def sub (I J : Dyadic) : Dyadic := add I (neg J)

def join (I J : Dyadic) : Dyadic := ⟨min I.lo J.lo,max I.hi J.hi⟩

def meet (I J : Dyadic) : Dyadic := ⟨max I.lo J.lo,min I.hi J.hi⟩

def bisect (I : Dyadic) (cut : ℤ) : Dyadic × Dyadic := (⟨I.lo,cut⟩,⟨cut,I.hi⟩)

def floorTick (n q : ℤ) : ℤ := n/q

def ceilTick (n q : ℤ) : ℤ := -((-n)/q)

def mul (I J : Dyadic) : Dyadic :=
  let a := I.lo*J.lo
  let b := I.lo*J.hi
  let c := I.hi*J.lo
  let d := I.hi*J.hi
  ⟨floorTick (min (min a b) (min c d)) S,ceilTick (max (max a b) (max c d)) S⟩

def inverse (I : Dyadic) : Dyadic :=
  ⟨floorTick (S*S) I.hi,ceilTick (S*S) I.lo⟩

def div (I J : Dyadic) : Dyadic := mul I (inverse J)

def sqrtCheck (I J : Dyadic) : Prop :=
  0≤J.lo ∧ 0≤J.hi ∧ J.lo^2 ≤ max I.lo 0*S ∧ I.hi*S ≤ J.hi^2

instance (I J : Dyadic) : Decidable (sqrtCheck I J) := by
  unfold sqrtCheck
  infer_instance

lemma exact_sound (n : ℤ) : encloses (point n) (n : ℝ) := by
  simp [point,encloses,scale]

lemma add_sound {I J : Dyadic} {x y : ℝ} (hx : encloses I x) (hy : encloses J y) :
    encloses (add I J) (x+y) := by
  unfold encloses add at *
  push_cast
  rw [mul_add]
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

lemma neg_sound {I : Dyadic} {x : ℝ} (hx : encloses I x) : encloses (neg I) (-x) := by
  unfold encloses neg at *
  push_cast
  rw [mul_neg]
  exact ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩

lemma sub_sound {I J : Dyadic} {x y : ℝ} (hx : encloses I x) (hy : encloses J y) :
    encloses (sub I J) (x-y) := by
  simpa only [sub,sub_eq_add_neg] using add_sound hx (neg_sound hy)

lemma meet_sound {I J : Dyadic} {x : ℝ} (hx : encloses I x) (hy : encloses J x) :
    encloses (meet I J) x := by
  unfold encloses meet at *
  push_cast
  exact ⟨max_le hx.1 hy.1,le_min hx.2 hy.2⟩

lemma bisect_covers {I : Dyadic} {x : ℝ} (hx : encloses I x) (cut : ℤ) :
    encloses (bisect I cut).1 x ∨ encloses (bisect I cut).2 x := by
  rcases le_total (scale*x) (cut : ℝ) with h | h
  · exact Or.inl ⟨hx.1,h⟩
  · exact Or.inr ⟨h,hx.2⟩

private lemma floor_le {n q : ℤ} (hq : 0<q) :
    ((floorTick n q : ℤ) : ℝ)*(q : ℝ) ≤ (n : ℝ) := by
  unfold floorTick
  exact_mod_cast (Int.ediv_mul_le n hq.ne' : n/q*q ≤ n)

private lemma le_ceil {n q : ℤ} (hq : 0<q) :
    (n : ℝ) ≤ ((ceilTick n q : ℤ) : ℝ)*(q : ℝ) := by
  have h := neg_le_neg (floor_le (n := -n) hq)
  simpa only [floorTick,ceilTick,Int.cast_neg,neg_neg,neg_mul] using h

private lemma product_range {a b c d L U x y : ℝ}
    (hx : a≤x ∧ x≤b) (hy : c≤y ∧ y≤d)
    (hac : L≤a*c ∧ a*c≤U) (had : L≤a*d ∧ a*d≤U)
    (hbc : L≤b*c ∧ b*c≤U) (hbd : L≤b*d ∧ b*d≤U) :
    L ≤ x*y ∧ x*y ≤ U := by
  have column (t : ℝ) (ha : L≤a*t ∧ a*t≤U) (hb : L≤b*t ∧ b*t≤U) :
      L≤x*t ∧ x*t≤U := by
    rcases le_total 0 t with ht | ht
    · exact ⟨ha.1.trans (mul_le_mul_of_nonneg_right hx.1 ht),
        (mul_le_mul_of_nonneg_right hx.2 ht).trans hb.2⟩
    · exact ⟨hb.1.trans (mul_le_mul_of_nonpos_right hx.2 ht),
        (mul_le_mul_of_nonpos_right hx.1 ht).trans ha.2⟩
  have hc := column c hac hbc
  have hd := column d had hbd
  rcases le_total 0 x with h | h
  · exact ⟨hc.1.trans (mul_le_mul_of_nonneg_left hy.1 h),
      (mul_le_mul_of_nonneg_left hy.2 h).trans hd.2⟩
  · exact ⟨hd.1.trans (mul_le_mul_of_nonpos_left hy.2 h),
      (mul_le_mul_of_nonpos_left hy.1 h).trans hc.2⟩

lemma mul_sound {I J : Dyadic} {x y : ℝ} (hx : encloses I x) (hy : encloses J y) :
    encloses (mul I J) (x*y) := by
  let a := I.lo*J.lo
  let b := I.lo*J.hi
  let c := I.hi*J.lo
  let d := I.hi*J.hi
  let L := min (min a b) (min c d)
  let U := max (max a b) (max c d)
  have ha : (L:ℝ)≤((a:ℤ):ℝ) ∧ (a:ℝ)≤(U:ℝ) := by
    exact ⟨by exact_mod_cast (le_trans (min_le_left _ _) (min_le_left _ _) : L≤a),
      by exact_mod_cast (le_trans (le_max_left _ _) (le_max_left _ _) : a≤U)⟩
  have hb : (L:ℝ)≤((b:ℤ):ℝ) ∧ (b:ℝ)≤(U:ℝ) := by
    exact ⟨by exact_mod_cast (le_trans (min_le_left _ _) (min_le_right _ _) : L≤b),
      by exact_mod_cast (le_trans (le_max_right _ _) (le_max_left _ _) : b≤U)⟩
  have hc : (L:ℝ)≤((c:ℤ):ℝ) ∧ (c:ℝ)≤(U:ℝ) := by
    exact ⟨by exact_mod_cast (le_trans (min_le_right _ _) (min_le_left _ _) : L≤c),
      by exact_mod_cast (le_trans (le_max_left _ _) (le_max_right _ _) : c≤U)⟩
  have hd : (L:ℝ)≤((d:ℤ):ℝ) ∧ (d:ℝ)≤(U:ℝ) := by
    exact ⟨by exact_mod_cast (le_trans (min_le_right _ _) (min_le_right _ _) : L≤d),
      by exact_mod_cast (le_trans (le_max_right _ _) (le_max_right _ _) : d≤U)⟩
  have h := product_range hx hy
    (by simpa only [a,Int.cast_mul] using ha)
    (by simpa only [b,Int.cast_mul] using hb)
    (by simpa only [c,Int.cast_mul] using hc)
    (by simpa only [d,Int.cast_mul] using hd)
  have hlo := (floor_le (n := L) int_scale_pos).trans h.1
  have hhi := h.2.trans (le_ceil (n := U) int_scale_pos)
  change ((floorTick L S : ℤ):ℝ) ≤ scale*(x*y) ∧ scale*(x*y) ≤ ((ceilTick U S : ℤ):ℝ)
  have he : scale*(x*y)*scale=scale*x*(scale*y) := by ring
  constructor <;> apply cancelRight scale_pos <;> rw [he]
  · exact hlo
  · exact hhi

lemma inverse_sound {I : Dyadic} {x : ℝ} (hI : 0<I.lo) (hx : encloses I x) :
    encloses (inverse I) x⁻¹ := by
  have hL : (0:ℝ) < (I.lo:ℝ) := by exact_mod_cast hI
  have hx0 : 0 < x := pos_of_mul_pos_right (hL.trans_le hx.1) scale_pos.le
  have hH : 0 < I.hi := by exact_mod_cast (hL.trans_le (hx.1.trans hx.2))
  have cancel (v : ℝ) : (scale*x⁻¹*v)*x = scale*v := by
    field_simp [hx0.ne'] <;> ring
  have h : scale^2/(I.hi:ℝ) ≤ scale*x⁻¹ := by
    apply (div_le_iff₀ (show (0:ℝ)<(I.hi:ℝ) by exact_mod_cast hH)).mpr
    apply cancelRight hx0
    calc
      scale^2*x = scale*(scale*x) := by ring
      _ ≤ scale*(I.hi:ℝ) := mul_le_mul_of_nonneg_left hx.2 scale_pos.le
      _ = (scale*x⁻¹*(I.hi:ℝ))*x := (cancel _).symm
  have hk : scale*x⁻¹ ≤ scale^2/(I.lo:ℝ) := by
    apply (le_div_iff₀ hL).mpr
    apply cancelRight hx0
    calc
      (scale*x⁻¹*(I.lo:ℝ))*x = scale*(I.lo:ℝ) := cancel _
      _ ≤ scale*(scale*x) := mul_le_mul_of_nonneg_left hx.1 scale_pos.le
      _ = scale^2*x := by ring
  have hlow : ((floorTick (S*S) I.hi:ℤ):ℝ) ≤ scale^2/(I.hi:ℝ) := by
    apply (le_div_iff₀ (show (0:ℝ)<(I.hi:ℝ) by exact_mod_cast hH)).mpr
    simpa only [sq,scale,Int.cast_mul] using floor_le (n := S*S) hH
  have hhigh : scale^2/(I.lo:ℝ) ≤ ((ceilTick (S*S) I.lo:ℤ):ℝ) := by
    apply (div_le_iff₀ hL).mpr
    simpa only [sq,scale,Int.cast_mul] using le_ceil (n := S*S) hI
  exact ⟨hlow.trans h,hk.trans hhigh⟩

lemma div_sound {I J : Dyadic} {x y : ℝ} (hp : 0<J.lo)
    (hx : encloses I x) (hy : encloses J y) : encloses (div I J) (x/y) := by
  simpa only [div,div_eq_mul_inv] using mul_sound hx (inverse_sound hp hy)

lemma sqrt_sound {I J : Dyadic} {x : ℝ} (h : sqrtCheck I J)
    (hx : encloses I x) (h0 : 0≤x) : encloses J (Real.sqrt x) := by
  have hp : 0 ≤ scale*Real.sqrt x := mul_nonneg scale_pos.le (Real.sqrt_nonneg x)
  have hs : (scale*Real.sqrt x)^2 = scale*(scale*x) := by
    rw [mul_pow,Real.sq_sqrt h0]
    ring
  have hL : ((J.lo:ℤ):ℝ)^2 ≤ scale*(scale*x) := by
    have hyp : ((J.lo:ℤ):ℝ)^2 ≤ max (I.lo:ℝ) 0*scale := by
      unfold scale
      exact_mod_cast h.2.2.1
    have := mul_le_mul_of_nonneg_right
      (max_le hx.1 (mul_nonneg scale_pos.le h0)) scale_pos.le
    calc
      _ ≤ _ := hyp
      _ ≤ scale*x*scale := this
      _ = _ := by ring
  have hH : scale*(scale*x) ≤ ((J.hi:ℤ):ℝ)^2 := by
    have hyp : (I.hi:ℝ)*scale ≤ ((J.hi:ℤ):ℝ)^2 := by
      unfold scale
      exact_mod_cast h.2.2.2
    calc
      scale*(scale*x) = scale*x*scale := by ring
      _ ≤ (I.hi:ℝ)*scale := mul_le_mul_of_nonneg_right hx.2 scale_pos.le
      _ ≤ _ := hyp
  have h0L : (0:ℝ) ≤ (J.lo:ℝ) := by exact_mod_cast h.1
  have h0H : (0:ℝ) ≤ (J.hi:ℝ) := by exact_mod_cast h.2.1
  refine ⟨(sq_le_sq₀ h0L hp).mp ?_,(sq_le_sq₀ hp h0H).mp ?_⟩
  · rw [hs]
    exact hL
  · rw [hs]
    exact hH

end Dyadic
end Sphere.Proofs.M721Work
