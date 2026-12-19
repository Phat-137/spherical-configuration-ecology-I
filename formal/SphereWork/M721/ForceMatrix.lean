import SphereWork.M721.PositiveMatrix
import Mathlib.Tactic.Ring

/-! Exact assembly of equation (6) into the six entries checked by the
M721 interval certificate. Coefficients are ordered (11,22,33,12,13,23);
off-diagonals are matrix entries rather than monomial coefficients. -/
noncomputable section
namespace Sphere.Proofs.M721Work

structure Mat6 where
  xx : ℝ
  ww : ℝ
  dd : ℝ
  xw : ℝ
  xd : ℝ
  wd : ℝ

namespace Mat6

def eval (M : Mat6) (X W D : ℝ) : ℝ :=
  quad3 M.xx M.ww M.dd M.xw M.xd M.wd X W D

def add (M N : Mat6) : Mat6 :=
  ⟨M.xx+N.xx,M.ww+N.ww,M.dd+N.dd,M.xw+N.xw,M.xd+N.xd,M.wd+N.wd⟩

def scale (c : ℝ) (M : Mat6) : Mat6 :=
  ⟨c*M.xx,c*M.ww,c*M.dd,c*M.xw,c*M.xd,c*M.wd⟩

lemma eval_add (M N : Mat6) (X W D : ℝ) :
    (M.add N).eval X W D=M.eval X W D+N.eval X W D := by
  unfold eval add quad3
  dsimp
  ring

lemma eval_scale (c : ℝ) (M : Mat6) (X W D : ℝ) :
    (M.scale c).eval X W D=c*M.eval X W D := by
  unfold eval scale quad3
  dsimp
  ring

def outer (A B C : ℝ) : Mat6 :=
  ⟨A^2,B^2,C^2,A*B,A*C,B*C⟩

lemma eval_outer (A B C X W D : ℝ) :
    (outer A B C).eval X W D=(A*X+B*W+C*D)^2 := by
  unfold eval outer quad3
  dsimp
  ring

end Mat6

structure ForceTerms where
  sx : ℝ
  sy : ℝ
  sz : ℝ
  cx : ℝ
  cy : ℝ
  cz : ℝ
  a : ℝ
  b : ℝ
  u : ℝ
  v : ℝ
  A : ℝ
  B : ℝ
  U : ℝ
  V : ℝ
  S : Fin 11 → ℝ
  C : Fin 6 → ℝ
  J : Fin 6 → ℝ
  lat2 : ℝ
  lat3 : ℝ

namespace ForceTerms

def angularH (T : ForceTerms) : ℝ :=
  2*(T.C 0*T.sx+T.C 1*T.sy)/T.a+T.b*T.sz*(T.S 6+T.S 7)

def radialP (T : ForceTerms) : ℝ :=
  (2*T.u*T.S 8 + 2*T.a*T.J 0 - 2*T.b*T.J 2 +
    (-T.v+T.u*T.V/T.U)*T.J 5 + T.angularH*T.sx)/T.cx

def radialN (T : ForceTerms) : ℝ :=
  (2*T.v*T.S 9 - 2*T.a*T.J 1 + 2*T.b*T.J 3 +
    (-T.u+T.v*T.U/T.V)*T.J 5 - T.angularH*T.sy)/T.cy

def radialB (T : ForceTerms) : ℝ :=
  2*T.b*(T.S 10+T.lat2+T.lat3)+2*T.v*T.J 3-2*T.u*T.J 2-
    T.a*T.cz*(T.S 6+T.S 7)-T.b*(T.A/T.B)*(T.S 6-T.S 7)-T.angularH*T.sz

def j4Correction (T : ForceTerms) (P N : Mat6) : Mat6 :=
  (P.scale ((T.v+T.u*T.V/T.U)/T.cx)).add
    (N.scale ((T.u+T.v*T.U/T.V)/T.cy))

def angleOnlyMat (T : ForceTerms) : Mat6 :=
  let Y := 2*T.C 1*T.cy
  let Z := T.a*T.b*T.cz*(T.S 6+T.S 7)
  let V := 2*T.C 2*T.cx*T.cz
  ⟨2*T.C 0*T.cx+Y+Z,2*T.C 3*T.cy*T.cz+Z+V,
    (T.C 4+T.C 5)*T.cx*T.cy+Y+Z+V,-Z,-Y-Z,Z+V⟩

def fullForceMat (T : ForceTerms) (P N B : Mat6) : Mat6 :=
  T.angleOnlyMat.add
    (((P.scale T.radialP).add (N.scale T.radialN)).add
      ((B.scale T.radialB).add ((T.j4Correction P N).scale (-T.J 4))))

theorem full_force_matrix_exact (T : ForceTerms) (P N B : Mat6) (X W D : ℝ) :
    let Y := X-D
    let Z := X-W-D
    let p := P.eval X W D
    let ν := N.eval X W D
    let b := B.eval X W D
    (T.fullForceMat P N B).eval X W D =
      2*T.C 0*T.cx*X^2+2*T.C 1*T.cy*Y^2+
      2*T.C 2*T.cx*T.cz*(X-Z)^2+2*T.C 3*T.cy*T.cz*W^2+
      (T.C 4+T.C 5)*T.cx*T.cy*D^2+
      T.a*T.b*T.cz*(T.S 6+T.S 7)*Z^2+
      (T.radialP-((T.v+T.u*T.V/T.U)/T.cx)*T.J 4)*p+
      (T.radialN-((T.u+T.v*T.U/T.V)/T.cy)*T.J 4)*ν +
      T.radialB*b := by
  dsimp only
  simp only [fullForceMat,j4Correction,Mat6.eval_add,Mat6.eval_scale]
  have ha : T.angleOnlyMat.eval X W D =
      2*T.C 0*T.cx*X^2+2*T.C 1*T.cy*(X-D)^2+
      2*T.C 2*T.cx*T.cz*(X-(X-W-D))^2+
      2*T.C 3*T.cy*T.cz*W^2+(T.C 4+T.C 5)*T.cx*T.cy*D^2+
      T.a*T.b*T.cz*(T.S 6+T.S 7)*(X-W-D)^2 := by
    unfold angleOnlyMat Mat6.eval quad3
    dsimp
    ring
  rw [ha]
  ring

end ForceTerms
end Sphere.Proofs.M721Work
