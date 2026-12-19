import SphereWork.M721.Dyadic
import SphereWork.M721.PositiveMatrix
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Decidable integer witnesses for the interval Sylvester check.
No floating-point positive-definiteness test enters the proof. -/
namespace Sphere.Proofs.M721Work

structure IntervalSymmetric3 where
  a : Dyadic
  b : Dyadic
  c : Dyadic
  w : Dyadic
  f : Dyadic
  g : Dyadic

def intDet3 (a b c w f g : ℤ) : ℤ :=
  (a*b-w^2)*c + 2*w*f*g - a*g^2 - b*f^2

private def cornerVal (I : Dyadic) (i : Fin 2) : ℤ :=
  if i=0 then I.lo else I.hi

def integerPosCert (M : IntervalSymmetric3) : Prop :=
  0 < M.a.lo ∧ 0 < M.b.lo ∧ 0 < M.c.lo ∧
  (∀ i : Fin 2, 0 < M.a.lo*M.b.lo-(cornerVal M.w i)^2) ∧
  (∀ i j k : Fin 2, 0 < intDet3 M.a.lo M.b.lo M.c.lo
     (cornerVal M.w i) (cornerVal M.f j) (cornerVal M.g k))

instance (M : IntervalSymmetric3) : Decidable (integerPosCert M) := by
  unfold integerPosCert
  infer_instance

private lemma real_corner_covered (I : Dyadic) {x : ℝ}
    (h : x=(I.lo:ℝ) ∨ x=(I.hi:ℝ)) : ∃ i : Fin 2, x=(cornerVal I i:ℝ) := by
  rcases h with h | h
  · exact ⟨0,by simpa [cornerVal] using h⟩
  · exact ⟨1,by simpa [cornerVal] using h⟩

theorem integerPosCert_sound {M : IntervalSymmetric3} (h : integerPosCert M)
    {a b c w f g : ℝ}
    (ha : M.a.encloses a) (hb : M.b.encloses b) (hc : M.c.encloses c)
    (hw : M.w.encloses w) (hf : M.f.encloses f) (hg : M.g.encloses g)
    {x y z : ℝ} (hxyz : x≠0 ∨ y≠0 ∨ z≠0) :
    0 < quad3 a b c w f g x y z := by
  have pa : (0:ℝ) < (M.a.lo:ℝ) := by exact_mod_cast h.1
  have pb : (0:ℝ) < (M.b.lo:ℝ) := by exact_mod_cast h.2.1
  have pc : (0:ℝ) < (M.c.lo:ℝ) := by exact_mod_cast h.2.2.1
  have hminor (W : ℝ) (hW : W=(M.w.lo:ℝ) ∨ W=(M.w.hi:ℝ)) :
      0 < (M.a.lo:ℝ)*(M.b.lo:ℝ)-W^2 := by
    obtain ⟨i,rfl⟩ := real_corner_covered M.w hW
    exact_mod_cast h.2.2.2.1 i
  have hdet (W F G : ℝ)
      (hW : W=(M.w.lo:ℝ) ∨ W=(M.w.hi:ℝ))
      (hF : F=(M.f.lo:ℝ) ∨ F=(M.f.hi:ℝ))
      (hG : G=(M.g.lo:ℝ) ∨ G=(M.g.hi:ℝ)) :
      0 < det3 (M.a.lo:ℝ) (M.b.lo:ℝ) (M.c.lo:ℝ) W F G := by
    obtain ⟨i,rfl⟩ := real_corner_covered M.w hW
    obtain ⟨j,rfl⟩ := real_corner_covered M.f hF
    obtain ⟨k,rfl⟩ := real_corner_covered M.g hG
    unfold det3
    exact_mod_cast (by simpa only [intDet3] using h.2.2.2.2 i j k :
      0 < (M.a.lo*M.b.lo-(cornerVal M.w i)^2)*M.c.lo+
        2*cornerVal M.w i*cornerVal M.f j*cornerVal M.g k -
        M.a.lo*(cornerVal M.g k)^2-M.b.lo*(cornerVal M.f j)^2)
  have hp := quad3_positive_from_corners pa pb pc ha.1 hb.1 hc.1
    hw.1 hw.2 hf.1 hf.2 hg.1 hg.2 hminor hdet x y z hxyz
  have hh :
      quad3 (Dyadic.scale*a) (Dyadic.scale*b) (Dyadic.scale*c)
        (Dyadic.scale*w) (Dyadic.scale*f) (Dyadic.scale*g) x y z =
      Dyadic.scale*quad3 a b c w f g x y z := by
    unfold quad3
    ring
  rw [hh] at hp
  exact pos_of_mul_pos_right hp Dyadic.scale_pos.le

end Sphere.Proofs.M721Work
