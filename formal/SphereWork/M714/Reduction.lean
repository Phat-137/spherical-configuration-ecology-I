import SphereTasks.Part7
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

noncomputable section
set_option maxHeartbeats 1200000
namespace Sphere.M714Work
open Sphere.Tasks
open scoped RealInnerProductSpace

private theorem inner3 (x y : E) : ⟪x,y⟫ = x 0*y 0+x 1*y 1+x 2*y 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp [RCLike.inner_apply,conj_trivial,mul_comm]

private theorem radial {x y t : ℝ} (hu : ‖pairPoint x y‖ = 1)
    (ht : ⟪pairPoint x y,pairBack x y⟫ ≤ t) : 2*(x^2+y^2) ≤ 1+t := by
  have he := inner3 (pairPoint x y) (pairPoint x y)
  rw [real_inner_self_eq_norm_sq,hu] at he
  rw [inner3] at ht
  let z := Real.sqrt (1-x^2-y^2)
  change 1^2 = x*x+y*y+z*z at he
  change x*x+y*y+z*(-z) ≤ t at ht
  nlinarith

def regionA (a b m H G : ℝ) :=
  a ∈ Set.Icc 0.62 0.807 ∧ b ∈ Set.Icc 0 0.30 ∧ m ∈ Set.Icc 0.55 0.807 ∧
  H ∈ Set.Icc 0 0.46 ∧ G ∈ Set.Icc 0 0.68

def regionB (a b m H G : ℝ) :=
  a ∈ Set.Icc 0.70 0.87 ∧ b ∈ Set.Icc 0.07 0.28 ∧ m ∈ Set.Icc 0.62 0.80 ∧
  H ∈ Set.Icc 0 0.28 ∧ G ∈ Set.Icc 0 0.62

theorem slope {a b m h k d : ℝ} (ha : 2*b ≤ a) (hab : 0 ≤ a+b)
    (hm : 0 ≤ m) (_hh : 0 ≤ h) (hk : 0 ≤ k) (hH : 0 < h+k)
    (mix : 2*m*d-a*h-2*b*k ≤ 0)
    (sec : 0 < d → 2*k ≤ h → m*d ≤ k*(a+b)) :
    m*(d/(h+k)) ≤ (a+b)/3 ∧
    m*(d/(h+k)) ≤ (a+b)*(1-h/(h+k)) ∧
    2*m*(d/(h+k)) ≤ a*(h/(h+k))+2*b*(1-h/(h+k)) := by
  have hb : 1-h/(h+k) = k/(h+k) := by
    rw [← div_self hH.ne', ← sub_div, add_sub_cancel_left]
  rw [hb, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc,
    ← mul_div_assoc, ← add_div, div_le_iff₀ hH, div_le_div_iff_of_pos_right hH,
    div_le_div_iff_of_pos_right hH]
  refine ⟨?_, ?_, by linarith⟩
  · rcases le_total h (2*k) with h₁ | h₁
    · nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h₁)]
    · by_cases hd : 0 < d
      · nlinarith [sec hd h₁, mul_nonneg hab (sub_nonneg.mpr h₁)]
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hm (not_lt.mp hd),mul_nonneg hab hH.le]
  · rcases le_total h (2*k) with h₁ | h₁
    · have : 0 ≤ a := by linarith
      nlinarith [mul_nonneg this (sub_nonneg.mpr h₁)]
    · by_cases hd : 0 < d
      · nlinarith [sec hd h₁]
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hm (not_lt.mp hd),mul_nonneg hab hk]

def Bounds (q w hc kc wide a b m h k d : ℝ) : Prop :=
  h ≤ hc ∧ k ≤ kc ∧ d ≤ kc ∧ b+d ≤ q ∧ -a ≤ b-d ∧ m+k ≤ wide ∧
  w ≤ 1-a^2-h^2 ∧ (1-q)/2 ≤ 1-(b+d)^2-(m-k)^2 ∧
  (1-q)/2 ≤ 1-(b-d)^2-(m+k)^2 ∧
  let r := Real.sqrt (1-a^2-h^2)
  let u := Real.sqrt (1-(b+d)^2-(m-k)^2)
  let v := Real.sqrt (1-(b-d)^2-(m+k)^2)
  b^2-d^2-m^2+k^2+u*v ≤ q ∧ -a*(b+d)+h*(m-k)+r*u ≤ q ∧
    -a*(b-d)-h*(m+k)+r*v ≤ q

private theorem bounds {a b m h k d q w hc kc wide : ℝ}
    (conf : Configuration (oneFixed a b m h k d))
    (z : ⟪oneFixed a b m h k d 1,oneFixed a b m h k d 2⟫ ≤ 1-2*w)
    (he : sevenOtherEdges (oneFixed a b m h k d) q)
    (hh : h ≤ hc) (hk : k ≤ kc) (hd : d ≤ kc) (ho : -a ≤ b-d)
    (hw : (1+q)/2 < wide^2) (hp : 0 < wide) :
    Bounds q w hc kc wide a b m h k d := by
  have r := radial (x := -a) (y := h) (conf.2 1) z
  have u := radial (x := b+d) (y := m-k) (conf.2 3) (he 3 4 (by decide) (by decide))
  have v := radial (x := b-d) (y := -m-k) (conf.2 5) (he 5 6 (by decide) (by decide))
  have x := he 0 3 (by decide) (by decide)
  have i := he 1 3 (by decide) (by decide)
  have j := he 1 5 (by decide) (by decide)
  have l := he 3 5 (by decide) (by decide)
  rw [inner3] at x i j l
  have e : -m-k = -(m+k) := by ring
  simp [oneFixed,pairPoint,xyz,e] at x i j l
  rw [show (-k + -m)^2 = (m+k)^2 by ring] at l j
  refine ⟨hh,hk,hd,x,ho,?_,?_,?_,?_,?_,?_,?_⟩
  · nlinarith [sq_nonneg (b-d)]
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith only [l]
  · nlinarith only [i]
  · nlinarith only [j]

abbrev Caps := ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop
def capsA : Caps := Bounds 0.30 0.35 0.26 0.20 0.807
def capsB : Caps := Bounds 0.42 0.24 0.16 0.12 0.843

theorem initial {f : ℝ → ℝ} {a b m h k d : ℝ}
    (bal : M711) (hf : ShiftSeries f) (hr : sevenRegion a b m h k d 0.28)
    (hd : 0 ≤ d) (hk : 0 ≤ k) (hH : 0 < h+k) (mix : 2*m*d-a*h-2*b*k ≤ 0)
    (crit : pairedCritical f (oneFixed a b m h k d)) :
    let H := h+k
    let G := d/H
    let L := h/H
    ((regionA a b m H G ∧ capsA a b m h k d) ∨ (regionB a b m H G ∧ capsB a b m h k d)) ∧
      (L ∈ Set.Icc 0 (2/3) ∨ L ∈ Set.Icc (2/3) 1) ∧
      m*G ≤ (a+b)/3 ∧ m*G ≤ (a+b)*(1-L) ∧
      2*m*G ≤ a*L+2*b*(1-L) := by
  dsimp only
  obtain ⟨hc,hr⟩ := hr
  have sec := (bal f a b m h k d hf hc crit).2.1
  have g := div_nonneg hd hH.le
  have ranges : 0 ≤ h ∧ 0 ≤ m ∧ 2*b ≤ a ∧ 0 ≤ a+b ∧ -a ≤ b-d := by
    rcases hr with ⟨_,he,ha,hb,hm,hh,_,dd⟩ | ⟨_,_,ha,hb,hm,hh,_,dd⟩
    · have dx := (abs_le.mp dd).2
      have hb' := he 0 3 (by decide) (by decide)
      rw [inner3] at hb'
      simp [oneFixed,xyz,pairPoint] at hb'
      exact ⟨hh.1,by linarith,by linarith,by linarith,by linarith⟩
    · exact ⟨hh.1,by linarith [hm.1],by linarith [ha.1,hb.2],
        by linarith [ha.1,hb.1],by linarith [ha.1,hb.1,(abs_le.mp dd).2]⟩
  obtain ⟨hh,hm,ha,hab,hord⟩ := ranges
  have sl := slope ha hab hm hh hk hH mix (fun dp h₂ => sec dp hk h₂ hord)
  refine ⟨?_,?_,sl⟩
  · have md := sl.1
    rcases hr with ⟨he₀,he,al,bl,ml,hl,kl,dd⟩ | ⟨he₀,he,al,bl,ml,hl,kl,dd⟩
    · left
      refine ⟨?_, bounds hc (by linarith only [he₀]) he hl.2 (abs_le.mp kl).2
        (abs_le.mp dd).2 hord (by norm_num) (by norm_num)⟩
      have r := radial (x := -a) (y := h) (hc.2 1) he₀
      have u := radial (x := b-d) (y := -m-k) (hc.2 5) (he 5 6 (by decide) (by decide))
      have au : a ≤ 0.807 := by nlinarith [sq_nonneg h]
      have mu : m ≤ 0.807 := by nlinarith [sq_nonneg (b-d), mul_nonneg hm hk,sq_nonneg k]
      have bu := he 0 3 (by decide) (by decide)
      rw [inner3] at bu
      simp [oneFixed,xyz,pairPoint] at bu
      have bb : b ≤ 0.30 := by linarith
      exact ⟨⟨al,au⟩,⟨bl,bb⟩,⟨ml,mu⟩,⟨hH.le,by linarith [hl.2,(abs_le.mp kl).2]⟩,
        g,by nlinarith [mul_nonneg (sub_nonneg.mpr ml) g]⟩
    · right
      refine ⟨?_, bounds hc (by linarith only [he₀]) he hl.2 (abs_le.mp kl).2
        (abs_le.mp dd).2 hord (by norm_num) (by norm_num)⟩
      exact ⟨al,bl,ml,⟨hH.le,by linarith [hl.2,(abs_le.mp kl).2]⟩,g,
        by linarith [al.2,bl.2,mul_nonneg (sub_nonneg.mpr ml.1) g]⟩
  · rcases le_total (h/(h+k)) (2/3) with hl|hl
    · exact Or.inl ⟨div_nonneg hh hH.le,hl⟩
    · exact Or.inr ⟨hl,(div_le_iff₀ hH).mpr (by linarith)⟩


/-- Local exclusion on one of the four closed domains. -/
def Exclude (caps : Caps) (region : ℝ → ℝ → ℝ → ℝ → ℝ → Prop) (left right : ℝ) : Prop :=
  ∀ (f : ℝ → ℝ) (a b m h k d : ℝ), ShiftSeries f → sevenRegion a b m h k d 0.28 →
    0 ≤ d → 0 ≤ k → 0 < h+k → 2*m*d-a*h-2*b*k ≤ 0 →
    let H := h+k
    let G := d/H
    let L := h/H
    caps a b m h k d → region a b m H G → L ∈ Set.Icc left right →
    m*G ≤ (a+b)/3 → m*G ≤ (a+b)*(1-L) →
    2*m*G ≤ a*L+2*b*(1-L) → ¬ pairedCritical f (oneFixed a b m h k d)

theorem assemble (bal : M711)
    (al : Exclude capsA regionA 0 (2/3)) (au : Exclude capsA regionA (2/3) 1)
    (bl : Exclude capsB regionB 0 (2/3)) (bu : Exclude capsB regionB (2/3) 1) : M714 := by
  intro f a b m h k d hf hr hd hk hH mix crit
  obtain ⟨region,level,u,v,w⟩ := initial bal hf hr hd hk hH mix crit
  rcases region with a₀ | b₀ <;> rcases level with lo | hi
  · exact al f a b m h k d hf hr hd hk hH mix a₀.2 a₀.1 lo u v w crit
  · exact au f a b m h k d hf hr hd hk hH mix a₀.2 a₀.1 hi u v w crit
  · exact bl f a b m h k d hf hr hd hk hH mix b₀.2 b₀.1 lo u v w crit
  · exact bu f a b m h k d hf hr hd hk hH mix b₀.2 b₀.1 hi u v w crit


abbrev Params := Fin 6 → ℝ

inductive Tree
  | leaf (code : Fin 16)
  | split (axis : Fin 6) (mid : Nat) (upper lower : Tree)

/-- The two children include the common grid face. -/
def certify (leaf : Set Params → Nat → Prop) (s : Set Params) : Tree → Prop
  | .leaf c => leaf s (c.val + 1)
  | .split i n u l =>
      certify leaf {x ∈ s | (n:ℝ)/33554432 ≤ x i} u ∧
      certify leaf {x ∈ s | x i ≤ (n:ℝ)/33554432} l

def Good (caps : Caps) (x : Params) : Prop :=
  ∀ (f : ℝ → ℝ) (a b m h k d : ℝ),
    caps a b m h k d → x = ![a,b,m,h+k,d/(h+k),h/(h+k)] →
    ShiftSeries f → sevenRegion a b m h k d 0.28 →
    0 ≤ d → 0 ≤ k → 0 < h+k → 2*m*d-a*h-2*b*k ≤ 0 →
    m*x 4 ≤ (a+b)/3 → m*x 4 ≤ (a+b)*(1-x 5) →
    2*m*x 4 ≤ a*x 5+2*b*(1-x 5) → ¬ pairedCritical f (oneFixed a b m h k d)

theorem certify_sound {caps : Caps} {leaf : Set Params → Nat → Prop}
    (valid : ∀ s code, leaf s code → ∀ x ∈ s, Good caps x)
    {s : Set Params} {tree : Tree} (ok : certify leaf s tree) :
    ∀ x ∈ s, Good caps x := by
  induction tree generalizing s with
  | leaf c => exact valid s (c.val+1) ok
  | split i n u l hu hl =>
    rw [certify] at ok
    intro x hx
    rcases le_total ((n : ℝ)/33554432) (x i) with hs|hs
    · exact hu ok.1 x ⟨hx,hs⟩
    · exact hl ok.2 x ⟨hx,hs⟩

theorem exclude_of_certify {caps : Caps} {leaf : Set Params → Nat → Prop}
    (valid : ∀ s code, leaf s code → ∀ x ∈ s, Good caps x)
    {region : ℝ → ℝ → ℝ → ℝ → ℝ → Prop} {left right : ℝ} {tree : Tree}
    (ok : certify leaf {x | region (x 0) (x 1) (x 2) (x 3) (x 4) ∧
        x 5 ∈ Set.Icc left right} tree) : Exclude caps region left right := by
  intro f a b m h k d hf hr hd hk hH mix H G L cap box side u v w
  exact certify_sound valid ok ![a,b,m,h+k,d/(h+k),h/(h+k)] ⟨box,side⟩
    f a b m h k d cap rfl hf hr hd hk hH mix u v w

/-- The numerical coordinates determine the original signed heights exactly. -/
def Feasible (caps : Caps) (x : Params) : Prop :=
  let a := x 0
  let b := x 1
  let m := x 2
  let H := x 3
  let G := x 4
  let L := x 5
  caps a b m (L*H) ((1-L)*H) (G*H) ∧
    m*G ≤ (a+b)/3 ∧ m*G ≤ (a+b)*(1-L) ∧ 2*m*G ≤ a*L+2*b*(1-L)

theorem geometric {caps : Caps} {x : Params} (impossible : ¬ Feasible caps x) :
    Good caps x := by
  intro f a b m h k d cap eq _ _ _ _ hp _ u v w _
  subst x
  apply impossible
  refine ⟨?_, u, v, w⟩
  change caps a b m (h/(h+k)*(h+k)) ((1-h/(h+k))*(h+k)) (d/(h+k)*(h+k))
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hp.ne',
      add_sub_cancel_left]
  exact cap

/-- Algebraic identities behind the second enclosure for the mean and product
of the two heights. The denominator is positive even as H tends to zero. -/
theorem height_identities {b m H G L u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (usq : u^2 = 1-(b+G*H)^2-(m-(1-L)*H)^2)
    (vsq : v^2 = 1-(b-G*H)^2-(m+(1-L)*H)^2) :
    let ell := (u+v)/2
    let delta := 2*(m*(1-L)-b*G)/(2*ell)
    H*delta = (u-v)/2 ∧
    ell^2 = 1-b^2-(G*H)^2-m^2-((1-L)*H)^2-(H*delta)^2 ∧
    u*v = ell^2-(H*delta)^2 := by
  intro ell delta
  have p : 0 < 2*ell := by unfold ell; linarith
  have e : H*delta = (u-v)/2 := by
    unfold delta
    rw [← mul_div_assoc, div_eq_iff p.ne']
    unfold ell
    linear_combination (1/2)*vsq - (1/2)*usq
  refine ⟨e,?_,?_⟩ <;> rw [e] <;> unfold ell
  · linear_combination (1/2)*usq + (1/2)*vsq
  · ring

end Sphere.M714Work
