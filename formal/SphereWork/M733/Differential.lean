import SphereWork.M733.Forms
noncomputable section
namespace Sphere.M733Proof.Mid.Trial
open Row
set_option linter.unusedSimpArgs false
variable (t : Trial)
def eval (w : Row) := w.atPair ⟨t.h,t.k,t.d⟩ ⟨t.h,t.k,t.d⟩ ⟨t.B,t.C,t.M⟩
def eps2 := Row.sq 0 (t.m*(1/t.u)) (t.b*(1/t.u))
lemma eps2_eval : t.eval t.eps2 = t.e^2 := by
  have hu : 0 < t.u := by linarith only [t.plus,t.minus]
  rw [eval,eps2,sq_eval]
  apply congrArg (· ^ 2)
  dsimp
  field_simp
  linarith only [t.ue]
def alpha (_ : Trial) := ((baseB.times (2)).plus (baseC.times (-1)))
lemma alpha_eval : t.eval t.alpha = t.A := by
  simp only [eval,alpha,plus_eval,times_eval,baseB_eval,baseC_eval,baseM_eval,basehh_eval,basekk_eval,basedd_eval,basehk_eval,A]
  
  all_goals (try simp only [A,S]) <;> ring
def gamma := ((((baseB.times (t.b)).plus (baseM.times (t.m))).plus (basedd.times (1))).plus (basekk.times (1)))
lemma gamma_eval : t.eval t.gamma = t.G := by
  simp only [eval,gamma,plus_eval,times_eval,baseB_eval,baseC_eval,baseM_eval,basehh_eval,basekk_eval,basedd_eval,basehk_eval,G]
  
  all_goals (try simp only [A,S]) <;> ring
def tau := ((baseB.times (t.d)).plus (baseM.times (t.k)))
lemma tau_eval : t.eval t.tau = t.T := by
  simp only [eval,tau,plus_eval,times_eval,baseB_eval,baseC_eval,baseM_eval,basehh_eval,basekk_eval,basedd_eval,basehk_eval,T]
  
  all_goals (try simp only [A,S]) <;> ring
def sig := (baseC.times (-(t.c*(1/t.s))))
lemma sig_eval : t.eval t.sig = t.S := by
  simp only [eval,sig,plus_eval,times_eval,baseB_eval,baseC_eval,baseM_eval,basehh_eval,basekk_eval,basedd_eval,basehk_eval,S]
  
  all_goals (try simp only [A,S]) <;> ring
def rho := ((t.alpha.times (-(t.a*(1/t.r)))).plus (basehh.times (-(1/t.r))))
lemma rho_eval : t.eval t.rho = t.R := by
  simp only [eval,rho,plus_eval,times_eval,baseB_eval,baseC_eval,baseM_eval,basehh_eval,basekk_eval,basedd_eval,basehk_eval,R]
  have halpha := t.alpha_eval
  unfold eval at halpha
  rw [halpha]
  all_goals (try simp only [A,S]) <;> ring
def uu := (((t.gamma.times (-(t.iv*t.u))).plus (t.eps2.times (-(t.iv*t.u)))).plus (t.tau.times (-(t.iv*t.e))))
lemma uu_eval : t.eval t.uu = t.U := by
  simp only [eval,uu,plus_eval,times_eval,baseB_eval,baseC_eval,baseM_eval,basehh_eval,basekk_eval,basedd_eval,basehk_eval,U]
  have hgamma := t.gamma_eval
  unfold eval at hgamma
  rw [hgamma]
  have heps2 := t.eps2_eval
  unfold eval at heps2
  rw [heps2]
  have htau := t.tau_eval
  unfold eval at htau
  rw [htau]
  all_goals (try simp only [A,S]) <;> ring
def vv := (((t.gamma.times (t.iv*t.e)).plus (t.eps2.times (t.iv*t.e))).plus (t.tau.times (t.iv*t.u)))
lemma vv_eval : t.eval t.vv = t.V := by
  simp only [eval,vv,plus_eval,times_eval,baseB_eval,baseC_eval,baseM_eval,basehh_eval,basekk_eval,basedd_eval,basehk_eval,V]
  have hgamma := t.gamma_eval
  unfold eval at hgamma
  rw [hgamma]
  have heps2 := t.eps2_eval
  unfold eval at heps2
  rw [heps2]
  have htau := t.tau_eval
  unfold eval at htau
  rw [htau]
  all_goals (try simp only [A,S]) <;> ring
def L0 := ((t.alpha.times (t.c)).plus (baseC.times (t.a)))
lemma L0_eval : t.eval t.L0 = t.p0.L := by
  simp only [eval,L0,plus_eval,times_eval,baseB_eval,baseC_eval,baseM_eval,basehh_eval,basekk_eval,basedd_eval,basehk_eval,p0]
  have halpha := t.alpha_eval
  unfold eval at halpha
  rw [halpha]
  all_goals (try simp only [A,S]) <;> ring
def D0 := (t.sig.times (t.h))
lemma D0_eval : t.eval t.D0 = t.p0.D := by
  simp only [eval,D0,plus_eval,times_eval,baseB_eval,baseC_eval,baseM_eval,basehh_eval,basekk_eval,basedd_eval,basehk_eval,p0]
  have hsig := t.sig_eval
  unfold eval at hsig
  rw [hsig]
  all_goals (try simp only [A,S]) <;> ring
def L1 := (t.gamma.times (4))
lemma L1_eval : t.eval t.L1 = t.p1.L := by
  simp only [eval,L1,plus_eval,times_eval,baseB_eval,baseC_eval,baseM_eval,basehh_eval,basekk_eval,basedd_eval,basehk_eval,p1]
  have hgamma := t.gamma_eval
  unfold eval at hgamma
  rw [hgamma]
  all_goals (try simp only [A,S]) <;> ring
def D1 := (t.tau.times (4))
lemma D1_eval : t.eval t.D1 = t.p1.D := by
  simp only [eval,D1,plus_eval,times_eval,baseB_eval,baseC_eval,baseM_eval,basehh_eval,basekk_eval,basedd_eval,basehk_eval,p1]
  have htau := t.tau_eval
  unfold eval at htau
  rw [htau]
  all_goals (try simp only [A,S]) <;> ring
def L2 := ((((baseM.times (-4*t.m)).plus (basedd.times (-4))).plus (t.eps2.times (-4))).plus (t.vv.times (-4*t.e)))
lemma L2_eval : t.eval t.L2 = t.p2.L := by
  simp only [eval,L2,plus_eval,times_eval,baseB_eval,baseC_eval,baseM_eval,basehh_eval,basekk_eval,basedd_eval,basehk_eval,p2]
  have heps2 := t.eps2_eval
  unfold eval at heps2
  rw [heps2]
  have hvv := t.vv_eval
  unfold eval at hvv
  rw [hvv]
  all_goals (try simp only [A,S]) <;> ring
def L3 := ((((baseC.times (-t.b)).plus (baseB.times (-t.c))).plus (t.sig.times (t.m))).plus (baseM.times (t.s)))
lemma L3_eval : t.eval t.L3 = t.p3.L := by
  simp only [eval,L3,plus_eval,times_eval,baseB_eval,baseC_eval,baseM_eval,basehh_eval,basekk_eval,basedd_eval,basehk_eval,p3]
  have hsig := t.sig_eval
  unfold eval at hsig
  rw [hsig]
  all_goals (try simp only [A,S]) <;> ring
def D3 := ((baseC.times (t.d)).plus (t.sig.times (-t.k)))
lemma D3_eval : t.eval t.D3 = t.p3.D := by
  simp only [eval,D3,plus_eval,times_eval,baseB_eval,baseC_eval,baseM_eval,basehh_eval,basekk_eval,basedd_eval,basehk_eval,p3]
  have hsig := t.sig_eval
  unfold eval at hsig
  rw [hsig]
  all_goals (try simp only [A,S]) <;> ring
def L4 := (((((t.alpha.times (-t.b)).plus (baseB.times (-t.a))).plus (basehk.times (-1))).plus (t.uu.times (t.r))).plus (t.rho.times (t.u)))
lemma L4_eval : t.eval t.L4 = t.p4.L := by
  simp only [eval,L4,plus_eval,times_eval,baseB_eval,baseC_eval,baseM_eval,basehh_eval,basekk_eval,basedd_eval,basehk_eval,p4]
  have halpha := t.alpha_eval
  unfold eval at halpha
  rw [halpha]
  have huu := t.uu_eval
  unfold eval at huu
  rw [huu]
  have hrho := t.rho_eval
  unfold eval at hrho
  rw [hrho]
  all_goals (try simp only [A,S]) <;> ring
def D4 := ((((t.alpha.times (t.d)).plus (baseM.times (t.h))).plus (t.vv.times (t.r))).plus (t.rho.times (t.e)))
lemma D4_eval : t.eval t.D4 = t.p4.D := by
  simp only [eval,D4,plus_eval,times_eval,baseB_eval,baseC_eval,baseM_eval,basehh_eval,basekk_eval,basedd_eval,basehk_eval,p4]
  have halpha := t.alpha_eval
  unfold eval at halpha
  rw [halpha]
  have hvv := t.vv_eval
  unfold eval at hvv
  rw [hvv]
  have hrho := t.rho_eval
  unfold eval at hrho
  rw [hrho]
  all_goals (try simp only [A,S]) <;> ring
def L5 := (baseC.times (4*t.c))
lemma L5_eval : t.eval t.L5 = t.p5.L := by
  simp only [eval,L5,plus_eval,times_eval,baseB_eval,baseC_eval,baseM_eval,basehh_eval,basekk_eval,basedd_eval,basehk_eval,p5]
  
  all_goals (try simp only [A,S]) <;> ring
def L6 := ((t.alpha.times (4*t.a)).plus (basehh.times (4)))
lemma L6_eval : t.eval t.L6 = t.p6.L := by
  simp only [eval,L6,plus_eval,times_eval,baseB_eval,baseC_eval,baseM_eval,basehh_eval,basekk_eval,basedd_eval,basehk_eval,p6]
  have halpha := t.alpha_eval
  unfold eval at halpha
  rw [halpha]
  all_goals (try simp only [A,S]) <;> ring
def L7 := ((((baseB.times (4*t.b)).plus (basekk.times (4))).plus (t.eps2.times (4))).plus (t.vv.times (4*t.e)))
lemma L7_eval : t.eval t.L7 = t.p7.L := by
  simp only [eval,L7,plus_eval,times_eval,baseB_eval,baseC_eval,baseM_eval,basehh_eval,basekk_eval,basedd_eval,basehk_eval,p7]
  have heps2 := t.eps2_eval
  unfold eval at heps2
  rw [heps2]
  have hvv := t.vv_eval
  unfold eval at hvv
  rw [hvv]
  all_goals (try simp only [A,S]) <;> ring
def L8 := ((((baseC.times (-t.b)).plus (baseB.times (-t.c))).plus (t.sig.times (-t.m))).plus (baseM.times (-t.s)))
lemma L8_eval : t.eval t.L8 = t.p8.L := by
  simp only [eval,L8,plus_eval,times_eval,baseB_eval,baseC_eval,baseM_eval,basehh_eval,basekk_eval,basedd_eval,basehk_eval,p8]
  have hsig := t.sig_eval
  unfold eval at hsig
  rw [hsig]
  all_goals (try simp only [A,S]) <;> ring
def D8 := ((baseC.times (t.d)).plus (t.sig.times (t.k)))
lemma D8_eval : t.eval t.D8 = t.p8.D := by
  simp only [eval,D8,plus_eval,times_eval,baseB_eval,baseC_eval,baseM_eval,basehh_eval,basekk_eval,basedd_eval,basehk_eval,p8]
  have hsig := t.sig_eval
  unfold eval at hsig
  rw [hsig]
  all_goals (try simp only [A,S]) <;> ring
def L9 := (((((t.alpha.times (-t.b)).plus (baseB.times (-t.a))).plus (basehk.times (-1))).plus (t.uu.times (-t.r))).plus (t.rho.times (-t.u)))
lemma L9_eval : t.eval t.L9 = t.p9.L := by
  simp only [eval,L9,plus_eval,times_eval,baseB_eval,baseC_eval,baseM_eval,basehh_eval,basekk_eval,basedd_eval,basehk_eval,p9]
  have halpha := t.alpha_eval
  unfold eval at halpha
  rw [halpha]
  have huu := t.uu_eval
  unfold eval at huu
  rw [huu]
  have hrho := t.rho_eval
  unfold eval at hrho
  rw [hrho]
  all_goals (try simp only [A,S]) <;> ring
def D9 := ((((t.alpha.times (t.d)).plus (baseM.times (t.h))).plus (t.vv.times (-t.r))).plus (t.rho.times (-t.e)))
lemma D9_eval : t.eval t.D9 = t.p9.D := by
  simp only [eval,D9,plus_eval,times_eval,baseB_eval,baseC_eval,baseM_eval,basehh_eval,basekk_eval,basedd_eval,basehk_eval,p9]
  have halpha := t.alpha_eval
  unfold eval at halpha
  rw [halpha]
  have hvv := t.vv_eval
  unfold eval at hvv
  rw [hvv]
  have hrho := t.rho_eval
  unfold eval at hrho
  rw [hrho]
  all_goals (try simp only [A,S]) <;> ring
end Sphere.M733Proof.Mid.Trial
