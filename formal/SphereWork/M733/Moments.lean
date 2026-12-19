import SphereWork.M733.Mid
import SphereWork.M732.Powers
import SphereTasks.Part4
-- Adapted from M732 Trial, Velocity, Links and Pairing. No low-region hypotheses.
noncomputable section
namespace Sphere.M733Proof.Mid
open Sphere.Tasks Filter Set
open Sphere.Proofs.M732Work
open scoped RealInnerProductSpace Topology ContDiff
namespace Trial
variable (t : Trial)
def P := t.b*t.d+t.m*t.k
def Z := 1-t.b*t.b-t.m*t.m-t.d^2-t.k^2

def gramG := t.c*t.c+t.a*t.a*2+t.b*t.b*4+t.m*t.m*2-3+t.h^2+t.d^2*4+t.k^2*2
def gramZ := t.a*t.a-t.c*t.c+t.b*t.b*2+t.m*t.m*4-2+t.h^2*2+t.d^2*2+t.k^2*4
def gramJ := t.a*t.h+t.b*t.k*2+t.m*t.d*2

def first :=
  (t.h-2*t.k)^2+t.gramJ^2+
  t.gramG*((t.c-t.a)*t.C+(t.a+t.b)*2*t.B+t.d^2*2)+
  t.gramZ*(t.m*2*t.M-t.c*t.C+t.h^2+t.k^2*2)+
  t.gramJ*(t.h*t.A+t.k*2*t.B+t.d*2*t.M)

def p0 : Pulse :=
  ⟨1+t.c*t.a,t.s*t.h,t.c*2*t.B+(t.a-t.c)*t.C,t.h*t.S⟩

def p1 : Pulse :=
  ⟨2-t.Z*2,t.P*4,t.G*4,t.T*4⟩

def p2 : Pulse :=
  ⟨2-(t.m*t.m+t.d^2+t.e^2)*2,0,(t.m*t.M+t.d^2+t.e^2+t.e*t.V)*(-4),0⟩

def p3 : Pulse :=
  ⟨1-t.b*t.c+t.m*t.s,t.c*t.d-t.s*t.k,
   -(t.b+t.m*t.c*(1/t.s))*t.C-t.c*t.B+t.s*t.M,t.d*t.C-t.k*t.S⟩

def p4 : Pulse :=
  ⟨1-t.a*t.b-t.h*t.k+t.r*t.u,t.a*t.d+t.m*t.h+t.r*t.e,
   -t.b*t.A-t.a*t.B-2*t.h*t.k+t.r*t.U+t.u*t.R,
   t.d*t.A+t.h*t.M+t.r*t.V+t.e*t.R⟩

def p5 : Pulse :=
  ⟨t.c*t.c*2,0,t.c*4*t.C,0⟩

def p6 : Pulse :=
  ⟨(t.a*t.a+t.h^2)*2,0,(t.a*t.A+t.h^2)*4,0⟩

def p7 : Pulse :=
  ⟨(t.b*t.b+t.k^2+t.e^2)*2,0,(t.b*t.B+t.k^2+t.e^2+t.e*t.V)*4,0⟩

def p8 : Pulse :=
  ⟨1-t.b*t.c-t.m*t.s,t.c*t.d+t.s*t.k,
   -t.b*t.C-t.c*t.B-t.m*t.S-t.s*t.M,t.d*t.C+t.k*t.S⟩

def p9 : Pulse :=
  ⟨1-t.a*t.b-t.h*t.k-t.r*t.u,t.a*t.d+t.m*t.h-t.r*t.e,
   -t.b*t.A-t.a*t.B-2*t.h*t.k-t.r*t.U-t.u*t.R,
   t.d*t.A+t.h*t.M-t.r*t.V-t.e*t.R⟩

def moment (n : ℕ) :=
  t.p0.total n*4 + t.p1.total n*2 + t.p2.total n*2 +
  t.p3.total n*4 + t.p4.total n*4 + t.p5.total n + t.p6.total n +
  t.p7.total n*2 + t.p8.total n*4 + t.p9.total n*4

lemma eV : (t.u*t.u-t.e^2)*t.V = t.e*(t.G+t.e^2)+t.u*t.T := by
  unfold V iv
  field_simp [t.detpos.ne', t.pdet.ne']

lemma z_eq : t.Z = t.u^2+t.e^2 := by
  unfold Z
  linarith only [t.u2]

lemma p_eq : t.P = t.u*t.e := t.ue.symm

lemma p3_L : t.p3.L = -t.b*t.C-t.c*t.B+t.m*t.S+t.s*t.M := by
  simp only [p3,S]
  ring

lemma moment_zero : t.moment 0 = 4*(t.h-2*t.k)^2 := by
  simp only [moment,Pulse.total_zero,p3_L,p0,p1,p2,p4,p5,p6,p7,p8,p9,G,A]
  ring

lemma m0 : t.p0.total 1 =
    (1+t.c*t.a)*(t.c*2*t.B+(t.a-t.c)*t.C)-t.h^2*(t.c*t.C)+(1-t.c^2)*t.h^2 := by
  simp only [Pulse.total_one,p0]
  linear_combination t.h^2*t.sS + t.h^2*t.s2

lemma m38 : t.p3.total 1 + t.p8.total 1 =
    -2*(1-t.b*t.c)*(t.b*t.C+t.c*t.B)-2*(t.m^2+t.k^2)*(t.c*t.C)+
    2*(1-t.c^2)*(t.m*t.M+t.k^2)+2*t.c*t.d^2*t.C+2*t.c^2*t.d^2 := by
  rw [Pulse.total_one,Pulse.total_one,p3_L]
  simp only [p3,p8]
  linear_combination 2*(t.m^2+t.k^2)*t.sS + 2*(t.m*t.M+t.k^2)*t.s2

lemma m49 : t.p4.total 1 + t.p9.total 1 =
    2*(1-t.a*t.b-t.h*t.k)*(-t.b*t.A-t.a*t.B-2*t.h*t.k)+
    2*(t.a*t.d+t.m*t.h)*(t.d*t.A+t.h*t.M+(t.a*t.d+t.m*t.h))-
    2*(1-t.a^2-t.h^2)*t.G-2*(t.a*t.A+t.h^2)*t.Z := by
  simp only [Pulse.total_one,p4,p9]
  linear_combination 2*t.r^2*t.uv + 2*(t.u^2+t.e^2)*t.rR - 2*t.G*t.r2 +
    2*(t.a*t.A+t.h^2)*t.z_eq

lemma m127 : t.p1.total 1 + t.p2.total 1 + t.p7.total 1 =
    4*(2-t.Z*2)*t.G+8*t.P*(t.P+t.T)-
    8*(1-t.m^2-t.d^2)*(t.m*t.M+t.d^2)+8*(t.b^2+t.k^2)*(t.b*t.B+t.k^2) := by
  simp only [Pulse.total_one,p1,p2,p7]
  have g : t.G = t.m*t.M+t.d^2+(t.b*t.B+t.k^2) := by unfold G; ring
  have p := t.p_eq
  rw [p]
  linear_combination -8*t.e*t.eV + 8*(t.e^2+t.e*t.V)*t.u2 - 8*t.e^2*g

end Trial

namespace Trial

set_option maxHeartbeats 3000000 in
lemma moment_one (t : Trial) : t.moment 1 = 4*t.first := by
  have hm : t.moment 1 = t.p0.total 1*4 +
      (t.p1.total 1+t.p2.total 1+t.p7.total 1)*2+
      (t.p3.total 1+t.p8.total 1)*4+(t.p4.total 1+t.p9.total 1)*4+
      t.p5.total 1+t.p6.total 1 := by unfold moment;ring
  rw [hm,t.m0,t.m127,t.m38,t.m49,Pulse.total_one,Pulse.total_one]
  simp only [p5,p6,first,gramG,gramZ,gramJ,G,P,T,Z,A]
  ring

end Trial

namespace Trial

structure Link (t : Trial) (i j : Fin 8) (p : Pulse) (upper : Bool) : Prop where
  arg : 1+⟪t.cloud i,t.cloud j⟫ = if upper then p.v+p.w else p.v-p.w
  val : edgeD t.cloud t.velocity i j = if upper then p.L+(p.w+p.D) else p.L-(p.w+p.D)

variable (t : Trial)

lemma edge02 : t.Link 0 2 t.p0 true := by
  constructor
  · simp [Pose.cloud,chart,inner3,p0]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p0,A]
    ring

lemma edge03 : t.Link 0 3 t.p0 true := by
  constructor
  · simp [Pose.cloud,chart,inner3,p0]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p0,A]
    ring

lemma edge12 : t.Link 1 2 t.p0 false := by
  constructor
  · simp [Pose.cloud,chart,inner3,p0]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p0,A]
    ring

lemma edge13 : t.Link 1 3 t.p0 false := by
  constructor
  · simp [Pose.cloud,chart,inner3,p0]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p0,A]
    ring

lemma edge67 : t.Link 6 7 t.p1 true := by
  have hu := t.uv
  unfold G at hu
  have hv := t.ev
  unfold T at hv
  constructor
  · simp [Pose.cloud,chart,inner3,p1,Z,P]
    linarith only [t.u2,t.ue]
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p1,G,T,P]
    linarith only [hu,hv,t.ue]

lemma edge45 : t.Link 4 5 t.p1 false := by
  have hu := t.uv
  unfold G at hu
  have hv := t.ev
  unfold T at hv
  constructor
  · simp [Pose.cloud,chart,inner3,p1,Z,P]
    linarith only [t.u2,t.ue]
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p1,G,T,P]
    linarith only [hu,hv,t.ue]

lemma edge46 : t.Link 4 6 t.p2 true := by
  have hu := t.uv
  unfold G at hu
  constructor
  · simp [Pose.cloud,chart,inner3,p2]
    linarith only [t.u2]
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p2]
    linarith only [hu]

lemma edge57 : t.Link 5 7 t.p2 true := by
  have hu := t.uv
  unfold G at hu
  constructor
  · simp [Pose.cloud,chart,inner3,p2]
    linarith only [t.u2]
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p2]
    linarith only [hu]

lemma edge04 : t.Link 0 4 t.p3 true := by
  constructor
  · simp [Pose.cloud,chart,inner3,p3]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p3,S]
    ring

lemma edge05 : t.Link 0 5 t.p3 true := by
  constructor
  · simp [Pose.cloud,chart,inner3,p3]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p3,S]
    ring

lemma edge16 : t.Link 1 6 t.p3 false := by
  constructor
  · simp [Pose.cloud,chart,inner3,p3]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p3,S]
    ring

lemma edge17 : t.Link 1 7 t.p3 false := by
  constructor
  · simp [Pose.cloud,chart,inner3,p3]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p3,S]
    ring

lemma edge24 : t.Link 2 4 t.p4 true := by
  constructor
  · simp [Pose.cloud,chart,inner3,p4]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p4,A]
    ring

lemma edge35 : t.Link 3 5 t.p4 true := by
  constructor
  · simp [Pose.cloud,chart,inner3,p4]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p4,A]
    ring

lemma edge26 : t.Link 2 6 t.p4 false := by
  constructor
  · simp [Pose.cloud,chart,inner3,p4]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p4,A]
    ring

lemma edge37 : t.Link 3 7 t.p4 false := by
  constructor
  · simp [Pose.cloud,chart,inner3,p4]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p4,A]
    ring

lemma edge01 : t.Link 0 1 t.p5 true := by
  constructor
  · simp [Pose.cloud,chart,inner3,p5]
    linarith only [t.s2]
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p5]
    linarith only [t.sS]

lemma edge23 : t.Link 2 3 t.p6 true := by
  constructor
  · simp [Pose.cloud,chart,inner3,p6]
    linarith only [t.r2]
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p6]
    linarith only [t.rR]

lemma edge47 : t.Link 4 7 t.p7 true := by
  have hu := t.uv
  unfold G at hu
  constructor
  · simp [Pose.cloud,chart,inner3,p7]
    linarith only [t.u2]
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p7]
    linarith only [hu]

lemma edge56 : t.Link 5 6 t.p7 true := by
  have hu := t.uv
  unfold G at hu
  constructor
  · simp [Pose.cloud,chart,inner3,p7]
    linarith only [t.u2]
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p7]
    linarith only [hu]

lemma edge14 : t.Link 1 4 t.p8 true := by
  constructor
  · simp [Pose.cloud,chart,inner3,p8]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p8]
    ring

lemma edge15 : t.Link 1 5 t.p8 true := by
  constructor
  · simp [Pose.cloud,chart,inner3,p8]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p8]
    ring

lemma edge06 : t.Link 0 6 t.p8 false := by
  constructor
  · simp [Pose.cloud,chart,inner3,p8]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p8]
    ring

lemma edge07 : t.Link 0 7 t.p8 false := by
  constructor
  · simp [Pose.cloud,chart,inner3,p8]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p8]
    ring

lemma edge25 : t.Link 2 5 t.p9 true := by
  constructor
  · simp [Pose.cloud,chart,inner3,p9]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p9,A]
    ring

lemma edge34 : t.Link 3 4 t.p9 true := by
  constructor
  · simp [Pose.cloud,chart,inner3,p9]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p9,A]
    ring

lemma edge27 : t.Link 2 7 t.p9 false := by
  constructor
  · simp [Pose.cloud,chart,inner3,p9]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p9,A]
    ring

lemma edge36 : t.Link 3 6 t.p9 false := by
  constructor
  · simp [Pose.cloud,chart,inner3,p9]
    ring
  · simp [edgeD,Pose.cloud,velocity,chart,inner3,p9,A]
    ring

end Trial

namespace Trial
variable {t : Trial}
def term (t : Trial) (n : ℕ) (i j : Fin 8) :=
  (1+⟪t.cloud i,t.cloud j⟫)^n * edgeD t.cloud t.velocity i j

lemma Link.term_eq {i j : Fin 8} {p : Pulse} {s : Bool} (h : t.Link i j p s) (n : ℕ) :
    t.term n i j = (if s then p.v+p.w else p.v-p.w)^n *
      (if s then p.L+(p.w+p.D) else p.L-(p.w+p.D)) := by rw [term,h.arg,h.val]

private lemma enumerate (f : Fin 8 → Fin 8 → ℝ) :
    (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j), f i j) =
      f 0 1 + f 0 2 + f 0 3 + f 0 4 + f 0 5 + f 0 6 + f 0 7 +
      f 1 2 + f 1 3 + f 1 4 + f 1 5 + f 1 6 + f 1 7 + f 2 3 +
      f 2 4 + f 2 5 + f 2 6 + f 2 7 + f 3 4 + f 3 5 + f 3 6 +
      f 3 7 + f 4 5 + f 4 6 + f 4 7 + f 5 6 + f 5 7 + f 6 7 := by
  simp only [Finset.sum_filter,Fin.sum_univ_eight]
  norm_num
  ring

set_option maxHeartbeats 2000000 in
lemma powerD (t : Trial) (n : ℕ) : edgePowerD t.cloud t.velocity n = t.moment n := by
  change (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j), t.term n i j) = _
  rw [enumerate]
  rw [t.edge01.term_eq,t.edge02.term_eq,t.edge03.term_eq,t.edge04.term_eq,
    t.edge05.term_eq,t.edge06.term_eq,t.edge07.term_eq,t.edge12.term_eq,
    t.edge13.term_eq,t.edge14.term_eq,t.edge15.term_eq,t.edge16.term_eq,
    t.edge17.term_eq,t.edge23.term_eq,t.edge24.term_eq,t.edge25.term_eq,
    t.edge26.term_eq,t.edge27.term_eq,t.edge34.term_eq,t.edge35.term_eq,
    t.edge36.term_eq,t.edge37.term_eq,t.edge45.term_eq,t.edge46.term_eq,
    t.edge47.term_eq,t.edge56.term_eq,t.edge57.term_eq,t.edge67.term_eq]
  simp only [moment,Pulse.total_eq,ite_true,Bool.false_eq_true,ite_false,
    show t.p2.w = 0 from rfl,show t.p2.D = 0 from rfl,
    show t.p5.w = 0 from rfl,show t.p5.D = 0 from rfl,
    show t.p6.w = 0 from rfl,show t.p6.D = 0 from rfl,
    show t.p7.w = 0 from rfl,show t.p7.D = 0 from rfl]
  ring

end Trial

end Sphere.M733Proof.Mid
