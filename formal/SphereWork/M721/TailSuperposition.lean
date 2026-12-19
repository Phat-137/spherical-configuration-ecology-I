import SphereWork.M721.ForceMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The higher-degree force is linear in the independent packet data.
The C1 correction in h is retained even when its favorable angular
square is omitted; therefore the tail uses h as a separate coordinate. -/
noncomputable section
namespace Sphere.Proofs.M721Work

structure RealForcePacket where
  S : Fin 11 → ℝ
  C : Fin 6 → ℝ
  J : Fin 6 → ℝ
  h : ℝ
  l2 : ℝ
  l3 : ℝ

namespace RealForcePacket

def add (A B : RealForcePacket) : RealForcePacket :=
  ⟨(fun i => A.S i+B.S i),(fun i => A.C i+B.C i),(fun i => A.J i+B.J i),
    A.h+B.h,A.l2+B.l2,A.l3+B.l3⟩

def scale (c : ℝ) (A : RealForcePacket) : RealForcePacket :=
  ⟨(fun i => c*A.S i),(fun i => c*A.C i),(fun i => c*A.J i),c*A.h,c*A.l2,c*A.l3⟩

def actual (T : ForceTerms) : RealForcePacket :=
  ⟨T.S,T.C,T.J,2*(T.C 0*T.sx+T.C 1*T.sy)/T.a,T.lat2,T.lat3⟩

def hFull (F : RealForcePacket) (T : ForceTerms) : ℝ :=
  F.h+T.b*T.sz*(F.S 6+F.S 7)

def dP (T : ForceTerms) (F : RealForcePacket) : ℝ :=
  (2*T.u*F.S 8+2*T.a*F.J 0-2*T.b*F.J 2+(-T.v+T.u*T.V/T.U)*F.J 5+F.hFull T*T.sx)/T.cx

def dN (T : ForceTerms) (F : RealForcePacket) : ℝ :=
  (2*T.v*F.S 9-2*T.a*F.J 1+2*T.b*F.J 3+(-T.u+T.v*T.U/T.V)*F.J 5-F.hFull T*T.sy)/T.cy

def dB (T : ForceTerms) (F : RealForcePacket) : ℝ :=
  2*T.b*(F.S 10+F.l2+F.l3)+2*T.v*F.J 3-2*T.u*F.J 2-
    T.a*T.cz*(F.S 6+F.S 7)-T.b*(T.A/T.B)*(F.S 6-F.S 7)-F.hFull T*T.sz

def value (T : ForceTerms) (F : RealForcePacket) (X W D P N db zWeight : ℝ) : ℝ :=
  2*F.C 0*T.cx*X^2+2*F.C 1*T.cy*(X-D)^2+2*F.C 2*T.cx*T.cz*(W+D)^2+
    2*F.C 3*T.cy*T.cz*W^2+(F.C 4+F.C 5)*T.cx*T.cy*D^2+
    zWeight*T.a*T.b*T.cz*(F.S 6+F.S 7)*(X-W-D)^2+
    (dP T F-((T.v+T.u*T.V/T.U)/T.cx)*F.J 4)*P+
    (dN T F-((T.u+T.v*T.U/T.V)/T.cy)*F.J 4)*N+dB T F*db

lemma value_add (T : ForceTerms) (A B : RealForcePacket) (X W D P N db zWeight : ℝ) :
    value T (A.add B) X W D P N db zWeight =
      value T A X W D P N db zWeight + value T B X W D P N db zWeight := by
  simp only [value,add,dP,dN,dB,hFull]
  ring

lemma value_scale (T : ForceTerms) (A : RealForcePacket) (r X W D P N db zWeight : ℝ) :
    value T (A.scale r) X W D P N db zWeight =
      r*value T A X W D P N db zWeight := by
  simp only [value,scale,dP,dN,dB,hFull]
  ring

theorem actual_value (T : ForceTerms) (P N B : Mat6) (X W D : ℝ) :
    value T (actual T) X W D (P.eval X W D) (N.eval X W D) (B.eval X W D) 1 =
      (T.fullForceMat P N B).eval X W D := by
  rw [ForceTerms.full_force_matrix_exact]
  simp only [value,actual,dP,dN,dB,hFull,ForceTerms.radialP,ForceTerms.radialN,
    ForceTerms.radialB,ForceTerms.angularH]
  ring

def zeroPart (F : RealForcePacket) (outside : Bool) : RealForcePacket :=
  { F with
    C:=fun j => if j=1 ∨ j=2 ∨ j=5 then 0 else F.C j
    S:=fun j => if outside && j=9 then 0 else F.S j }

theorem omit_positive_tail_components (T : ForceTerms) (F : RealForcePacket)
    (X W D P N db : ℝ) (outside : Bool)
    (h1 : 0≤2*F.C 1*T.cy) (h2 : 0≤2*F.C 2*T.cx*T.cz)
    (h5 : 0≤F.C 5*T.cx*T.cy) (h9 : 0≤(2*T.v*F.S 9/T.cy)*N)
    (hz : 0≤T.a*T.b*T.cz*(F.S 6+F.S 7)) :
    value T (zeroPart F outside) X W D P N db (if outside then 0 else 1) ≤
      value T F X W D P N db 1 := by
  have a := mul_nonneg h1 (sq_nonneg (X-D))
  have b := mul_nonneg h2 (sq_nonneg (W+D))
  have c := mul_nonneg h5 (sq_nonneg D)
  have d := mul_nonneg hz (sq_nonneg (X-W-D))
  cases outside
  · simp [zeroPart,value,dP,dN,dB,hFull]
    ring_nf at a b c ⊢
    linarith only [a,b,c]
  · simp [zeroPart,value,dP,dN,dB,hFull]
    ring_nf at a b c d h9 ⊢
    linarith only [a,b,c,d,h9]

end RealForcePacket
end Sphere.Proofs.M721Work
