import SphereTasks.Part7
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

-- Adapted from M732 Pose, Realize, Velocity and Coordinates for the 0.370 cap.
noncomputable section
namespace Sphere.M733Proof.Mid
open Sphere.Tasks
open scoped RealInnerProductSpace

structure Pose where
  c : ℝ
  a : ℝ
  b : ℝ
  m : ℝ
  h : ℝ
  k : ℝ
  d : ℝ
  s : ℝ
  r : ℝ
  u : ℝ
  e : ℝ
  mid : twoMid c a b m h k d
  hs : 0 ≤ s
  hr : 0 ≤ r
  s2 : s^2 = 1-c^2
  r2 : r^2 = 1-a^2-h^2
  u2 : u^2 = 1-b^2-m^2-d^2-k^2-e^2
  ue : u*e = b*d+m*k
  plus : 1/2 ≤ u+e
  minus : 1/2 ≤ u-e
  cap0 : c*a + |s*h| ≤ 37/100
  cap2 : 1-2*(m^2+d^2+e^2) ≤ 37/100
  cap3 : -b*c+m*s+|c*d-s*k| ≤ 37/100
  cap4 : -a*b-h*k+r*u+|a*d+m*h+r*e| ≤ 37/100


structure Trial extends Pose where
  B : ℝ
  C : ℝ
  M : ℝ

namespace Trial

variable (t : Trial)

def A := t.B*2-t.C
def G := t.b*t.B+t.m*t.M+t.d^2+t.k^2
def T := t.d*t.B+t.k*t.M
def iv := 1/(t.u*t.u-t.e^2)
def S := -(t.c*(1/t.s))*t.C
def R := -(1/t.r)*(t.a*t.A+t.h^2)
def U := -t.iv*(t.u*(t.G+t.e^2)+t.e*t.T)
def V := t.iv*(t.e*(t.G+t.e^2)+t.u*t.T)

lemma ps : 0 < t.s := by
  have hc : |t.c| < 0.8 := by
    have h := t.mid
    unfold twoMid at h
    dsimp only at h
    rcases h with h|h <;> rw [abs_lt] <;> constructor <;>
      linarith only [h.1.1,h.1.2,(abs_le.mp h.2.1).1,(abs_le.mp h.2.1).2,
        (abs_le.mp h.2.2.1).1,(abs_le.mp h.2.2.1).2]
  have hc' := abs_lt.mp hc
  nlinarith [t.hs,t.s2]

lemma pr : 0 < t.r := by
  have ha : |t.a| < 0.8 ∧ |t.h| < 0.1 := by
    have h := t.mid
    unfold twoMid at h
    dsimp only at h
    rcases h with h|h <;> constructor <;> rw [abs_lt] <;> constructor <;>
      linarith only [h.1.1,h.1.2,(abs_le.mp h.2.1).1,(abs_le.mp h.2.1).2,
        (abs_le.mp h.2.2.1).1,(abs_le.mp h.2.2.1).2,
        (abs_le.mp h.2.2.2.2.1).1,(abs_le.mp h.2.2.2.2.1).2]
  have ha' := abs_lt.mp ha.1
  have hh := abs_lt.mp ha.2
  nlinarith [t.hr,t.r2,mul_pos (sub_pos.mpr ha'.2) (sub_pos.mpr ha'.1),
    mul_pos (sub_pos.mpr hh.2) (sub_pos.mpr hh.1)]

lemma pdet : 0 < t.u^2-t.e^2 := by
  nlinarith [mul_pos (show 0 < t.u+t.e by linarith [t.plus])
    (show 0 < t.u-t.e by linarith [t.minus])]

lemma sS : t.s*t.S = -(t.c*t.C) := by
  unfold S
  field_simp [t.ps.ne']

lemma rR : t.r*t.R = -(t.a*t.A+t.h^2) := by
  unfold R
  field_simp [t.pr.ne']

lemma detpos : 0 < t.u*t.u-t.e^2 := by rw [← sq];exact t.pdet

lemma uv : t.u*t.U+t.e*t.V = -(t.G+t.e^2) := by
  unfold U V iv
  field_simp [t.detpos.ne', t.pdet.ne']
  ring

lemma ev : t.e*t.U+t.u*t.V = t.T := by
  unfold U V iv
  field_simp [t.detpos.ne', t.pdet.ne']
  ring


end Trial

def chart (c a b m h k d s r u e : ℝ) : Points 8 :=
  ![xyz c s 0,xyz c (-s) 0,xyz a h r,xyz a h (-r),
    xyz (-b+d) (m-k) (u+e),xyz (-b+d) (m-k) (-(u+e)),
    xyz (-b-d) (-m-k) (u-e),xyz (-b-d) (-m-k) (-(u-e))]

def Pose.cloud (p : Pose) : Points 8 :=
  chart p.c p.a p.b p.m p.h p.k p.d p.s p.r p.u p.e

def Trial.velocity (t : Trial) : Points 8 :=
  chart t.C t.A t.B t.M t.h t.k t.d t.S t.R t.U (t.e+t.V)

lemma inner3 (a b c x y z : ℝ) :
    ⟪xyz a b c,xyz x y z⟫ = a*x+b*y+c*z := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three,xyz]
  ring

lemma reflect3 (a b c : ℝ) :
    reflection mirrorNormal (xyz a b c) = xyz a b (-c) := by
  rw [reflection,mirrorNormal,inner3]
  ext i
  fin_cases i <;> simp [xyz]
  ring

def swap (i : Fin 8) : Fin 8 := ![0,1,3,2,5,4,7,6] i

lemma chart_reflect (c a b m h k d s r u e : ℝ) (i : Fin 8) :
    reflection mirrorNormal (chart c a b m h k d s r u e i) =
      chart c a b m h k d s r u e (swap i) := by
  fin_cases i <;> simp [swap,chart,reflect3]

namespace Trial

variable (t : Trial)

lemma paired (hc : Configuration t.cloud) (i j : Fin 8)
    (h : reflection mirrorNormal (t.cloud i) = t.cloud j) :
    reflection mirrorNormal (t.velocity i) = t.velocity j := by
  rw [Pose.cloud,chart_reflect] at h
  have he : swap i = j := hc.1 h
  rw [← he,velocity,chart_reflect]

lemma tangent : Tangent t.cloud t.velocity := by
  have hu := t.uv
  have hv := t.ev
  unfold G at hu
  unfold T at hv
  intro i
  fin_cases i <;> simp [Pose.cloud,velocity,chart,inner3] <;>
    linarith only [t.sS,t.rR,t.ue,hu,hv]

end Trial

private lemma height_base {x : ℝ} (hx : 0 ≤ x) (h : (1/2)^2 ≤ x^2) : 1/2 ≤ x :=
  le_of_sq_le_sq h hx

set_option maxHeartbeats 1000000 in
lemma realize_chart {c a b m h k d s r u e : ℝ}
    (hc : Configuration (chart c a b m h k d s r u e))
    (hl : twoMid c a b m h k d) (hm : MaxLe (chart c a b m h k d s r u e) 0.370)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hx : 0 ≤ u+e) (hy : 0 ≤ u-e) :
    ∃ p : Pose, p.cloud = chart c a b m h k d s r u e ∧
      p.h = h ∧ p.k = k ∧ p.d = d := by
  have unit (x y z : ℝ) (hw : ‖xyz x y z‖=1) : x*x+y*y+z*z=1 := by
    rw [← inner3,real_inner_self_eq_norm_sq,hw,one_pow]
  have h₀ := unit c s 0 (hc.2 0)
  have h₂ := unit a h r (hc.2 2)
  have h₄ := unit (-b+d) (m-k) (u+e) (hc.2 4)
  have h₆ := unit (-b-d) (-m-k) (u-e) (hc.2 6)
  have h₀₂ := hm 0 2 (by decide)
  have h₁₂ := hm 1 2 (by decide)
  have h₄₅ := hm 4 5 (by decide)
  have h₆₇ := hm 6 7 (by decide)
  have h₄₆ := hm 4 6 (by decide)
  have h₀₄ := hm 0 4 (by decide)
  have h₁₆ := hm 1 6 (by decide)
  have h₂₄ := hm 2 4 (by decide)
  have h₂₆ := hm 2 6 (by decide)
  norm_num [chart,inner3] at h₀₂ h₁₂ h₄₅ h₆₇ h₄₆ h₀₄ h₁₆ h₂₄ h₂₆
  have hu : u^2 = 1-b^2-m^2-d^2-k^2-e^2 := by linarith only [h₄,h₆]
  refine ⟨⟨c,a,b,m,h,k,d,s,r,u,e,hl,hs,hr,?_,?_,hu,?_,?_,?_,?_,?_,?_,?_⟩,rfl,rfl,rfl,rfl⟩
  · linarith only [h₀]
  · linarith only [h₂]
  · linarith only [h₄,h₆]
  · exact height_base hx (by linarith only [h₄,h₄₅])
  · exact height_base hy (by linarith only [h₆,h₆₇])
  · rw [← le_sub_iff_add_le',abs_le]
    constructor <;> linarith only [h₀₂,h₁₂]
  · linarith only [hu,h₄₆]
  · rw [← le_sub_iff_add_le',abs_le]
    constructor <;> linarith only [h₀₄,h₁₆]
  · rw [← le_sub_iff_add_le',abs_le]
    constructor <;> linarith only [h₂₄,h₂₆]

lemma realize {c a b m h k d : ℝ}
    (hc : Configuration (twoFixed c a b m h k d))
    (hl : twoMid c a b m h k d) (hm : MaxLe (twoFixed c a b m h k d) 0.370) :
    ∃ p : Pose, p.cloud = twoFixed c a b m h k d ∧ p.h = h ∧ p.k = k ∧ p.d = d := by
  let s := Real.sqrt (1-c^2)
  let r := Real.sqrt (1-a^2-h^2)
  let x := Real.sqrt (1-(-b+d)^2-(m-k)^2)
  let y := Real.sqrt (1-(-b-d)^2-(-m-k)^2)
  let u := (x+y)/2
  let e := (x-y)/2
  have hx : u+e=x := by unfold u e;ring
  have hy : u-e=y := by unfold u e;ring
  have he : twoFixed c a b m h k d = chart c a b m h k d s r u e := by
    unfold chart
    rw [hx,hy]
    rfl
  rw [he] at hc hm ⊢
  refine realize_chart hc hl hm (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_ ?_
  · rw [hx];exact Real.sqrt_nonneg _
  · rw [hy];exact Real.sqrt_nonneg _


end Sphere.M733Proof.Mid
