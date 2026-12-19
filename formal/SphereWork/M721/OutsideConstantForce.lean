import SphereWork.M721.ForceAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Middle and outer Q0: direct square completion for each sign of H.
The hypotheses are scalar interval obligations, distinct from the checked
degree-one matrix and the higher-degree streaming certificates. -/
noncomputable section
namespace Sphere.Proofs.M721Work

lemma outside_positive_square {p q X D : ℝ} (hz : 0<q-p) :
    p*X^2-q*(X-D)^2 ≤ p*q/(q-p)*D^2 := by
  have h : p*q/(q-p)*D^2-(p*X^2-q*(X-D)^2)=
      ((q-p)*X-q*D)^2/(q-p) := by
    field_simp [hz.ne'] <;> ring
  have hp := div_nonneg (sq_nonneg ((q-p)*X-q*D)) hz.le
  linarith only [h,hp]

theorem outside_Q0_nonneg_of_pos {p q r X D Z H P N db cz : ℝ}
    (hz : 0<q-p) (hH : 0≤H) (hr : 0≤r)
    (hcomp : p*q/(q-p)*D^2 ≤ P-N-db*cz) :
    0≤2*((p*X-q*(X-D)-r*Z)^2+
      H*(P-N-db*cz-p*X^2+q*(X-D)^2+r*Z^2)) := by
  have hdiff : 0≤P-N-db*cz-p*X^2+q*(X-D)^2+r*Z^2 := by
    linarith only [outside_positive_square (X:=X) (D:=D) hz,hcomp,mul_nonneg hr (sq_nonneg Z)]
  exact mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (mul_nonneg hH hdiff))

lemma outside_negative_square {r e A Z : ℝ} (hw : 0<r-e) (hr : 0≤r) :
    -e*A^2/(r-e) ≤ (A-r*Z)^2-e*r*Z^2 := by
  have h : (A-r*Z)^2-e*r*Z^2-(-e*A^2/(r-e))=
      r*((r-e)*Z-A)^2/(r-e) := by
    field_simp [hw.ne'] <;> ring
  have hp := div_nonneg (mul_nonneg hr (sq_nonneg ((r-e)*Z-A))) hw.le
  linarith only [h,hp]

lemma outside_negative_upper {p q r e X D eta : ℝ}
    (hw : 0<r-e) (hz : 0≤q-p) (hq : 0≤q) (heta : 0<eta) :
    q*(X-D)^2-p*X^2+(p*X-q*(X-D))^2/(r-e) ≤
      (q-p+(q-p)^2/(r-e)+eta*(q+q*(q-p)/(r-e)))*X^2+
        (q+q^2/(r-e)+(q+q*(q-p)/(r-e))/eta)*D^2 := by
  let B : ℝ := q+q*(q-p)/(r-e)
  have hb : 0≤B := add_nonneg hq (div_nonneg (mul_nonneg hq hz) hw.le)
  have hs : -2*X*D≤eta*X^2+D^2/eta := by
    have h : eta*X^2+D^2/eta-(-2*X*D)=(eta*X+D)^2/eta := by
      field_simp [heta.ne'] <;> ring
    linarith only [h,div_nonneg (sq_nonneg (eta*X+D)) heta.le]
  have he :
      q*(X-D)^2-p*X^2+(p*X-q*(X-D))^2/(r-e) =
        (q-p+(q-p)^2/(r-e))*X^2+(q+q^2/(r-e))*D^2+B*(-2*X*D) := by
    dsimp only [B]
    field_simp [hw.ne'] <;> ring
  rw [he]
  have h := mul_le_mul_of_nonneg_left hs hb
  change B*(-2*X*D)≤B*(eta*X^2+D^2/eta) at h
  calc
    _ ≤ (q-p+(q-p)^2/(r-e))*X^2+(q+q^2/(r-e))*D^2+
        B*(eta*X^2+D^2/eta) := add_le_add_right h _
    _ = _ := by dsimp only [B]; ring

theorem outside_Q0_nonneg_of_neg {p q r X D Z e P N db cz : ℝ}
    (hw : 0<r-e) (hr : 0≤r) (he : 0≤e)
    (hcomp : q*(X-D)^2-p*X^2+(p*X-q*(X-D))^2/(r-e) ≤ -P+N+db*cz) :
    0≤2*((p*X-q*(X-D)-r*Z)^2+
      (-e)*(P-N-db*cz-p*X^2+q*(X-D)^2+r*Z^2)) := by
  let A := p*X-q*(X-D)
  have hA : A^2/(r-e) ≤ -P+N+db*cz+p*X^2-q*(X-D)^2 := by
    dsimp only [A]
    linarith only [hcomp]
  have hnon : 0≤(A-r*Z)^2-e*r*Z^2+e*A^2/(r-e) := by
    have h := outside_negative_square (A:=A) (Z:=Z) hw hr
    rw [neg_mul,neg_div] at h
    linarith only [h]
  have hm := mul_le_mul_of_nonneg_left hA he
  have h := add_nonneg hnon (sub_nonneg.mpr hm)
  have hEq : 2*((A-r*Z)^2+(-e)*(P-N-db*cz-p*X^2+q*(X-D)^2+r*Z^2)) =
      2*(((A-r*Z)^2-e*r*Z^2+e*A^2/(r-e))+
        (e*(-P+N+db*cz+p*X^2-q*(X-D)^2)-e*(A^2/(r-e)))) := by ring
  change 0≤2*((A-r*Z)^2+(-e)*(P-N-db*cz-p*X^2+q*(X-D)^2+r*Z^2))
  rw [hEq]
  exact mul_nonneg (by norm_num) h

end Sphere.Proofs.M721Work
