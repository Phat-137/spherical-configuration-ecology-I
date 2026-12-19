import SphereWork.M721.ForceAlgebra

/-! Exact cancellation of the near-region constant-force terms.  The two
positive parts of H are kept separate until the algebra establishes their
difference; the interval program is allowed to enclose both independently. -/
noncomputable section
namespace Sphere.Proofs.M721Work

private lemma positive_parts_gap (H : ℝ) : max H 0-max (-H) 0=H := by
  rcases le_total 0 H with hh | hh
  · rw [max_eq_left hh, max_eq_right (neg_nonpos.mpr hh),sub_zero]
  · rw [max_eq_right hh,max_eq_left (neg_nonneg.mpr hh),zero_sub,neg_neg]

lemma near_moment_elimination {p q r X Y Z : ℝ} (hqr : q+r≠0) :
    let K := p*X-q*Y-r*Z
    p*X^2-q*Y^2-r*Z^2=
      p*(1-p/(q+r))*X^2-(q*r/(q+r))*(Y-Z)^2+(2*p*X*K-K^2)/(q+r) := by
  dsimp only
  field_simp [hqr] <;> ring

theorem near_compensation_exact {p q r X W D H φ db cz : ℝ} (hr : r≠0) (hqr : q+r≠0) :
    let Y := X-D
    let Z := X-W-D
    let K := p*X-q*Y-r*Z
    let k := (q+r-p)/r
    let l := (q+r)/r
    let m1 := p*(1-p/(q+r))
    let m2 := q*r/(q+r)
    let m := m2+15/100
    let A1 := 2*m*k/r-2*p/(q+r)
    let A2 := -m*l/r
    let A3 := m/r^2+1/(q+r)
    let shared := (35:ℝ)/1000*(X^2+W^2)+(23:ℝ)/100*D^2
    let P := (m1-m*k^2)*X^2+m*k*l*X*D+shared+max H 0*φ*(X^2+D^2)
    let N := -(15:ℝ)/100*W^2-m*l*W*D+shared+max (-H) 0*φ*(X^2+D^2)-db*cz
    P-N-db*cz-p*X^2+q*Y^2+r*Z^2 = K*(A1*X+A2*D+A3*K)+H*φ*(X^2+D^2) := by
  dsimp only
  have hp := positive_parts_gap H
  -- Part of the cancellation is linear in the two positive parts.
  have hneg : max (-H) 0 = max H 0-H := by linarith only [hp]
  rw [hneg]
  field_simp [hr,hqr] <;> ring

end Sphere.Proofs.M721Work
