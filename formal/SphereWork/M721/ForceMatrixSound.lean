import SphereWork.M721.TickSoundCore
import SphereWork.M721.NearRealization
import SphereWork.M721.TailAssembly

/-! Compositional real semantics for the six signed matrix coefficients.
The alternate finite and tail lower bounds are not substituted for the
actual coefficient; their relation is checked before tightening. -/
noncomputable section
namespace Sphere.Proofs.M721Work.TickForce

lemma lower_point_sound (D : I) : (lo D).encloses (Dyadic.tickValue D.lo) :=
  Dyadic.exactTick_sound _

lemma upper_point_sound (D : I) : (hi D).encloses (Dyadic.tickValue D.hi) :=
  Dyadic.exactTick_sound _

lemma tightenLower_sound {X Y Z : I} {x y : ℝ} (hx : X.encloses x) (hy : Y.encloses y)
    (hle : y≤x) (h : tightenLower X Y=some Z) : Z.encloses x := by
  dsimp only [tightenLower] at h
  split at h
  · next _ =>
    have he := Option.some.inj h
    subst Z
    have ht : (Y.lo:ℝ)≤Dyadic.scale*x := hy.1.trans (mul_le_mul_of_nonneg_left hle Dyadic.scale_pos.le)
    refine ⟨?_,hx.2⟩
    simpa only [Int.cast_max] using max_le hx.1 ht
  · contradiction

lemma matrix_add_sound {F G : Six} {A B : Mat6} (hA : A.EnclosedBy (asMat F))
    (hB : B.EnclosedBy (asMat G)) : (A.add B).EnclosedBy (asMat (fun i => F i+G i)) := by
  obtain ⟨a0,a1,a2,a3,a4,a5⟩ := hA
  obtain ⟨b0,b1,b2,b3,b4,b5⟩ := hB
  exact ⟨Dyadic.add_sound a0 b0,Dyadic.add_sound a1 b1,Dyadic.add_sound a2 b2,
    Dyadic.add_sound a3 b3,Dyadic.add_sound a4 b4,Dyadic.add_sound a5 b5⟩

lemma matrix_scale_sound {F : Six} {A : Mat6} {s : I} {c : ℝ}
    (hA : A.EnclosedBy (asMat F)) (hc : s.encloses c) :
    (A.scale c).EnclosedBy (asMat (fun i => s*F i)) := by
  obtain ⟨a0,a1,a2,a3,a4,a5⟩ := hA
  exact ⟨Dyadic.mul_sound hc a0,Dyadic.mul_sound hc a1,Dyadic.mul_sound hc a2,
    Dyadic.mul_sound hc a3,Dyadic.mul_sound hc a4,Dyadic.mul_sound hc a5⟩

lemma outer_matrix_sound {F : Three} {a b c : ℝ}
    (ha : (F 0).encloses a) (hb : (F 1).encloses b) (hc : (F 2).encloses c) :
    (Mat6.outer a b c).EnclosedBy (asMat (absSquared F)) := by
  exact ⟨Dyadic.squareInterval_sound ha,Dyadic.squareInterval_sound hb,Dyadic.squareInterval_sound hc,
    Dyadic.mul_sound ha hb,Dyadic.mul_sound ha hc,Dyadic.mul_sound hb hc⟩

theorem strict_matrix_sound {F : Six} {M : Mat6}
    (h : strictlyPos F=true) (hM : M.EnclosedBy (asMat F))
    {x y z : ℝ} (hxyz : x≠0 ∨ y≠0 ∨ z≠0) : 0<M.eval x y z :=
  Mat6.checked_pos hM (of_decide_eq_true h) hxyz

theorem diagonal_matrix_sound {F : Six} {M : Mat6}
    (h : diagNonneg F=true) (hM : M.EnclosedBy (asMat F)) (x y z : ℝ) :
    0≤M.eval x y z := by
  have ht : 0≤(F 0).lo ∧ 0≤(F 1).lo ∧ 0≤(F 2).lo ∧ F 3=0 ∧ F 4=0 ∧ F 5=0 :=
    of_decide_eq_true h
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := ht
  obtain ⟨a0,a1,a2,a3,a4,a5⟩ := hM
  exact diagonal_ticks_nonnegative (M:=asMat F) h0 h1 h2
    (by rw [show (asMat F).w=F 3 from rfl,h3]; decide)
    (by rw [show (asMat F).f=F 4 from rfl,h4]; decide)
    (by rw [show (asMat F).g=F 5 from rfl,h5]; decide)
    a0 a1 a2 a3 a4 a5 x y z

end Sphere.Proofs.M721Work.TickForce
