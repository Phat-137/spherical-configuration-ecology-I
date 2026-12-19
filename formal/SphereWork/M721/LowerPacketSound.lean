import SphereWork.M721.RadialPacketSound
import SphereWork.M721.DegreeTransfer

/-! The lower angular packet modifies complete squared terms.  The
diagonal correction associated with row 4 is consumed exactly once:
its D² part is in E, and its other five coefficients remain in the
common radial packet. -/
noncomputable section
namespace Sphere.Proofs.M721Work

def Mat6.eraseDD (M : Mat6) : Mat6 := {M with dd := 0}

lemma Mat6.eval_eraseDD (M : Mat6) (X W D : ℝ) :
    M.eraseDD.eval X W D=M.eval X W D-M.dd*D^2 := by
  unfold Mat6.eraseDD Mat6.eval quad3
  dsimp only
  ring

def lowerAnglePacket (T : ForceTerms) (Y Z V E : ℝ) : Mat6 :=
  ⟨2*T.C 0*T.cx+Y+Z,2*T.C 3*T.cy*T.cz+Z+V,
    T.C 5*T.cx*T.cy+E+Y+Z+V,-Z,-Y-Z,Z+V⟩

def lowerCompletePacket (T : ForceTerms) (P N B : Mat6) (Y Z V E : ℝ) : Mat6 :=
  ((lowerAnglePacket T Y Z V E).add
    (((P.scale T.radialP).add (N.scale T.radialN)).add (B.scale T.radialB))).add
    ((T.j4Correction P N).eraseDD.scale (-T.J 4))

lemma lowerAnglePacket_sound (T : ForceTerms) (R : Mat6) (X W D : ℝ) {Y Z V E : ℝ}
    (hY : Y≤2*T.C 1*T.cy) (hZ : Z≤T.a*T.b*T.cz*(T.S 6+T.S 7))
    (hV : V≤2*T.C 2*T.cx*T.cz)
    (hE : E≤T.C 4*T.cx*T.cy-R.dd*T.J 4) :
    (lowerAnglePacket T Y Z V E).eval X W D ≤ T.angleOnlyMat.eval X W D-R.dd*T.J 4*D^2 := by
  have h := selected_force_lower X W D
    (a:=2*T.C 0*T.cx) (b:=2*T.C 3*T.cy*T.cz) (d:=T.C 5*T.cx*T.cy)
    hY hZ hV hE (le_refl _)
  change (lowerAnglePacket T Y Z V E).eval X W D≤_ at h
  refine h.trans (le_of_eq ?_)
  unfold ForceTerms.angleOnlyMat Mat6.eval quad3
  dsimp only
  ring

theorem lowerCompletePacket_sound (T : ForceTerms) (P N B : Mat6) (X W D : ℝ)
    {Y Z V E : ℝ}
    (hY : Y≤2*T.C 1*T.cy) (hZ : Z≤T.a*T.b*T.cz*(T.S 6+T.S 7))
    (hV : V≤2*T.C 2*T.cx*T.cz)
    (hE : E≤T.C 4*T.cx*T.cy-(T.j4Correction P N).dd*T.J 4) :
    (lowerCompletePacket T P N B Y Z V E).eval X W D ≤
      (T.fullForceMat P N B).eval X W D := by
  have h := lowerAnglePacket_sound T (T.j4Correction P N) X W D hY hZ hV hE
  simp only [lowerCompletePacket,ForceTerms.fullForceMat,Mat6.eval_add,Mat6.eval_scale,
    Mat6.eval_eraseDD]
  linarith only [h]

end Sphere.Proofs.M721Work
