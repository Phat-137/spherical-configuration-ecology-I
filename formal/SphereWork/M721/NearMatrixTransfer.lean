import SphereWork.M721.ForceMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact coordinate rebase of the near-region first-force matrix. Written
with named intermediate rows to preserve the sign and factor-two convention
used by the six signed integer endpoint intervals. -/
noncomputable section
namespace Sphere.Proofs.M721Work

namespace Mat6

def cross (A B C D E F : ℝ) : Mat6 :=
  ⟨2*A*D,2*B*E,2*C*F,A*E+B*D,A*F+C*D,B*F+C*E⟩

lemma eval_cross (A B C D E F X Y Z : ℝ) :
    (cross A B C D E F).eval X Y Z = 2*(A*X+B*Y+C*Z)*(D*X+E*Y+F*Z) := by
  unfold cross eval quad3
  dsimp
  ring

def rebaseTwo (M : Mat6) (A B C D E F : ℝ) : Mat6 :=
  (((outer A B C).scale M.xx).add ((outer D E F).scale M.ww)).add
    (((outer 0 0 1).scale M.dd).add
     (((cross A B C D E F).scale M.xw).add
      (((cross A B C 0 0 1).scale M.xd).add ((cross D E F 0 0 1).scale M.wd))))

lemma eval_rebaseTwo (M : Mat6) (A B C D E F K J R : ℝ) :
    (M.rebaseTwo A B C D E F).eval K J R =
      M.eval (A*K+B*J+C*R) (D*K+E*J+F*R) R := by
  simp only [rebaseTwo,eval_add,eval_scale,eval_outer,eval_cross,zero_mul,zero_add,one_mul]
  unfold eval quad3
  ring

def nearKJMatrix (M : Mat6) (A B C D E F G : ℝ) : Mat6 :=
  (M.rebaseTwo A B C D E F).add ⟨G⁻¹,G⁻¹,0,0,0,0⟩

lemma eval_nearKJMatrix (M : Mat6) (A B C D E F G K J R : ℝ) :
    (M.nearKJMatrix A B C D E F G).eval K J R =
      M.eval (A*K+B*J+C*R) (D*K+E*J+F*R) R + (K^2+J^2)/G := by
  rw [nearKJMatrix,eval_add,eval_rebaseTwo]
  unfold eval quad3
  simp only [zero_mul,mul_zero,add_zero,div_eq_mul_inv]
  ring

lemma nonzero_KJR_of_rebase {A B C D E F K J R : ℝ}
    (h : (A*K+B*J+C*R)≠0 ∨ (D*K+E*J+F*R)≠0 ∨ R≠0) :
    K≠0 ∨ J≠0 ∨ R≠0 := by
  by_contra! hzero
  exact (by simpa only [hzero.1,hzero.2.1,hzero.2.2,mul_zero,add_zero,ne_self_iff_false,or_false] using h)

end Mat6

/-- Formula (5) uses the first symmetric state's exact linear solve.
No inverse is taken at a zero pivot; interval leaves must bound both
rho and h away from zero before using this identity. -/
lemma nearLinearSolve {p q ρ I J X W D : ℝ}
    (hρ : ρ≠0) (hp : I+J-ρ*(p-q)≠0) :
    let h := I+J-ρ*(p-q)
    let k := (q+ρ-p)/ρ
    let l := (q+ρ)/ρ
    let K := p*X-q*(X-D)-ρ*(X-D-W)
    let M := -I*X-J*(X-D)+ρ^2*(X-D-W)
    X=(-ρ*K-M+(J+ρ*q)*D)/h ∧ W=k*X-l*D+K/ρ := by
  dsimp only
  constructor
  · field_simp [hp] <;> ring
  · field_simp [hρ] <;> ring

end Sphere.Proofs.M721Work
