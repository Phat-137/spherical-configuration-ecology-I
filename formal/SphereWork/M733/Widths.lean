import SphereWork.M733.Differential
noncomputable section
namespace Sphere.M733Proof.Mid.Trial
open Row
variable (t : Trial)
lemma e_linear : t.m*(1/t.u)*t.k + t.b*(1/t.u)*t.d = t.e := by
  have hu : 0 < t.u := by linarith only [t.plus,t.minus]
  field_simp
  linarith only [t.ue]
def W0 := Row.sq t.s 0 0
lemma W0_eval : t.eval t.W0 = t.p0.w^2 := by
  rw [eval,W0,sq_eval]
  simp only [p0]
  apply congrArg (· ^ 2)
  
  ring
def W1 := Row.sq 0 (4*t.m) (4*t.b)
lemma W1_eval : t.eval t.W1 = t.p1.w^2 := by
  rw [eval,W1,sq_eval]
  simp only [p1,P]
  apply congrArg (· ^ 2)
  
  ring
def W2 (_ : Trial) := Row.sq 0 0 0
lemma W2_eval : t.eval t.W2 = t.p2.w^2 := by
  rw [eval,W2,sq_eval]
  simp only [p2]
  apply congrArg (· ^ 2)
  
  ring
def W3 := Row.sq 0 (-t.s) t.c
lemma W3_eval : t.eval t.W3 = t.p3.w^2 := by
  rw [eval,W3,sq_eval]
  simp only [p3]
  apply congrArg (· ^ 2)
  
  ring
def W4 := Row.sq t.m (t.r*(t.m*(1/t.u))) (t.a+t.r*(t.b*(1/t.u)))
lemma W4_eval : t.eval t.W4 = t.p4.w^2 := by
  rw [eval,W4,sq_eval]
  simp only [p4]
  apply congrArg (· ^ 2)
  rw [← t.e_linear]
  ring
def W5 (_ : Trial) := Row.sq 0 0 0
lemma W5_eval : t.eval t.W5 = t.p5.w^2 := by
  rw [eval,W5,sq_eval]
  simp only [p5]
  apply congrArg (· ^ 2)
  
  ring
def W6 (_ : Trial) := Row.sq 0 0 0
lemma W6_eval : t.eval t.W6 = t.p6.w^2 := by
  rw [eval,W6,sq_eval]
  simp only [p6]
  apply congrArg (· ^ 2)
  
  ring
def W7 (_ : Trial) := Row.sq 0 0 0
lemma W7_eval : t.eval t.W7 = t.p7.w^2 := by
  rw [eval,W7,sq_eval]
  simp only [p7]
  apply congrArg (· ^ 2)
  
  ring
def W8 := Row.sq 0 t.s t.c
lemma W8_eval : t.eval t.W8 = t.p8.w^2 := by
  rw [eval,W8,sq_eval]
  simp only [p8]
  apply congrArg (· ^ 2)
  
  ring
def W9 := Row.sq t.m (-t.r*(t.m*(1/t.u))) (t.a-t.r*(t.b*(1/t.u)))
lemma W9_eval : t.eval t.W9 = t.p9.w^2 := by
  rw [eval,W9,sq_eval]
  simp only [p9]
  apply congrArg (· ^ 2)
  rw [← t.e_linear]
  ring
def H1 :=
  (((((Row.sq 1 (-2) 0).plus (Row.sq t.a (2*t.b) (2*t.m))).plus
    ((((baseC.times (t.c-t.a)).plus (baseB.times (2*(t.a+t.b)))).plus
    (basedd.times 2)).times t.gramG)).plus
    (((((baseM.times (2*t.m)).plus (baseC.times (-t.c))).plus basehh).plus
    (basekk.times 2)).times t.gramZ)).plus
    ((((t.alpha.times t.h).plus (baseB.times (2*t.k))).plus (baseM.times (2*t.d))).times t.gramJ))
lemma H1_eval : t.eval t.H1 = t.first := by
  simp only [eval,H1,plus_eval,times_eval,sq_eval,alpha,baseB_eval,baseC_eval,baseM_eval,
    basehh_eval,basekk_eval,basedd_eval,first,A,gramJ]
  ring
#print axioms H1_eval
end Sphere.M733Proof.Mid.Trial
