import SphereWork.M721.PreparedSound
import SphereWork.M721.MiddleRadialSound
import SphereWork.M721.ShiftedRowsGeometry
import SphereWork.M721.ForceDegreeTicks

/-! Sound dyadic input rows for the program's pair recurrence. These
are polynomial enclosures using the already prepared real geometry. -/
noncomputable section
namespace Sphere.Proofs.M721Work.TickForce
open Sphere.Tasks

def baseTicks (O : Prepared) : Six :=
  let s := O.S
  ![s.u*s.a,-s.v*s.a,-s.u*s.b,s.v*s.b,O.U*O.V-s.u*s.v,-O.U*O.V-s.u*s.v]

def ampTicks (O : Prepared) : Six :=
  let s := O.S
  ![O.U*s.a,O.V*s.a,O.U*s.b,O.V*s.b,s.u*O.V+s.v*O.U,s.v*O.U-s.u*O.V]

def cosTicks (O : Prepared) : Six := ![O.cx,O.cy,O.ct,O.cw,O.cd,O.cd]

def sinTicks (O : Prepared) : Six := ![O.sx,O.sy,O.st,O.sw,O.sd,O.sd]

lemma baseTicks_sound {O : Prepared} {a b u v x y z : ℝ}
    (h : PreparedContains O a b u v x y z) (i : Fin 6) :
    (baseTicks O i).encloses (tableBase a b u v i) := by
  fin_cases i
  · exact Dyadic.mul_sound h.hu h.ha
  · exact Dyadic.mul_sound (Dyadic.neg_sound h.hv) h.ha
  · exact Dyadic.mul_sound (Dyadic.neg_sound h.hu) h.hb
  · exact Dyadic.mul_sound h.hv h.hb
  · exact Dyadic.sub_sound (Dyadic.mul_sound h.hU h.hV) (Dyadic.mul_sound h.hu h.hv)
  · exact Dyadic.sub_sound (Dyadic.mul_sound (Dyadic.neg_sound h.hU) h.hV)
      (Dyadic.mul_sound h.hu h.hv)

lemma ampTicks_sound {O : Prepared} {a b u v x y z : ℝ}
    (h : PreparedContains O a b u v x y z) (i : Fin 6) :
    (ampTicks O i).encloses (tableAmp a b u v i) := by
  fin_cases i
  · exact Dyadic.mul_sound h.hU h.ha
  · exact Dyadic.mul_sound h.hV h.ha
  · exact Dyadic.mul_sound h.hU h.hb
  · exact Dyadic.mul_sound h.hV h.hb
  · exact Dyadic.add_sound (Dyadic.mul_sound h.hu h.hV) (Dyadic.mul_sound h.hv h.hU)
  · exact Dyadic.sub_sound (Dyadic.mul_sound h.hv h.hU) (Dyadic.mul_sound h.hu h.hV)

lemma cosTicks_sound {O : Prepared} {a b u v x y z : ℝ}
    (h : PreparedContains O a b u v x y z) (i : Fin 6) :
    (cosTicks O i).encloses (Real.cos (tableAngle x y z i)) := by
  fin_cases i
  · exact h.hCx
  · exact h.hCy
  · exact h.hCt
  · exact h.hCw
  · exact h.hCd
  · exact h.hCd

lemma sinTicks_sound {O : Prepared} {a b u v x y z : ℝ}
    (h : PreparedContains O a b u v x y z) (i : Fin 6) :
    (sinTicks O i).encloses (Real.sin (tableAngle x y z i)) := by
  fin_cases i
  · exact h.hSx
  · exact h.hSy
  · exact h.hSt
  · exact h.hSw
  · exact h.hSd
  · exact h.hSd

def explicitTableBase (O : Prepared) (i : Fin 6) : I :=
  ((Dyadic.point 1).add ((baseTicks O i).mul (cosTicks O i))).nonnegativePart

lemma explicitTableBase_sound {O : Prepared} {a b u v x y z : ℝ}
    (h : PreparedContains O a b u v x y z)
    (hQ : Configuration (fourFixed a b u v x y z)) (i : Fin 6) :
    (explicitTableBase O i).encloses (1+tableBase a b u v i*Real.cos (tableAngle x y z i)) :=
  Dyadic.nonnegativePart_sound
    (Dyadic.add_sound (Dyadic.exact_sound 1) (Dyadic.mul_sound (baseTicks_sound h i)
      (cosTicks_sound h i)))
    (shifted_table_mean_nonnegative a b u v x y z hQ i)

lemma actual_weighted_amp_interval {O : Prepared} {a b u v x y z : ℝ}
    (h : PreparedContains O a b u v x y z) (i : Fin 6) :
    (sq (ampTicks O i*sinTicks O i)).encloses
      ((tableAmp a b u v i*Real.sin (tableAngle x y z i))^2) :=
  Dyadic.squareInterval_sound (Dyadic.mul_sound (ampTicks_sound h i) (sinTicks_sound h i))

theorem table_numeric_finite_state_sound {O : Prepared} {a b u v x y z : ℝ}
    (h : PreparedContains O a b u v x y z)
    (hQ : Configuration (fourFixed a b u v x y z)) (i : Fin 6) (n : ℕ) :
    let F := forcePairTicks (c 1400) (explicitTableBase O i) (sq (ampTicks O i*sinTicks O i)) n
    let t := 1+tableBase a b u v i*Real.cos (tableAngle x y z i)
    let w := tableAmp a b u v i*Real.sin (tableAngle x y z i)
    F.S.encloses (pairS t w n/((7:ℝ)/5)^n) ∧
    F.L.encloses (pairL t w n/((7:ℝ)/5)^n) := by
  have hG : (c 1400).encloses ((7:ℝ)/5) := by
    convert decimal_sound 1400 using 1 <;> norm_num
  have hF := forcePairTicks_sound hG (by decide) (explicitTableBase_sound h hQ i)
    (actual_weighted_amp_interval h i) n
  dsimp only at hF ⊢
  rw [scaledPair_exact (by norm_num : (7:ℝ)/5≠0)] at hF
  exact hF

end Sphere.Proofs.M721Work.TickForce
