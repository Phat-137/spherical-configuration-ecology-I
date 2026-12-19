import SphereTasks.Part5
noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace Sphere.Proofs
namespace M528Work
open Sphere Sphere.Tasks

private lemma range_conj (Q : O) {X Y : Points n} (hXY : ∀ i, X i = Q (Y i)) :
    Set.range X = (Q : E → E) '' Set.range Y := by
  rw [show X = (Q : E → E) ∘ Y by funext i; exact hXY i, Set.range_comp]

private lemma preserves_conj_iff (Q : O) {X Y : Points n}
    (hXY : ∀ i, X i = Q (Y i)) (g : E → E) :
    Preserves X g ↔ Preserves Y ((Q.symm : E → E) ∘ g ∘ (Q : E → E)) := by
  have hr := range_conj Q hXY
  have hrs : (Q.symm : E → E) '' Set.range X = Set.range Y := by
    rw [hr]
    ext z
    simp
  have hcomp : ((Q.symm : E → E) ∘ g ∘ (Q : E → E)) '' Set.range Y =
      (Q.symm : E → E) '' (g '' Set.range X) := by
    rw [hr]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨g (Q y), ⟨Q y, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨v, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      exact ⟨y, hy, rfl⟩
  unfold Preserves
  rw [hcomp]
  constructor
  · intro h
    rw [h, hrs]
  · intro h
    have h2 := congrArg (fun s => (Q : E → E) '' s) h
    rw [← hr] at h2
    simpa [hr, Set.image_image, Function.comp_def] using h2

private lemma ncard_fullGroup_eq_of_pointwise (Q : O) {X Y : Points n}
    (hXY : ∀ i, X i = Q (Y i)) :
    (FullGroup X).ncard = (FullGroup Y).ncard := by
  let f : (E → E) → (E → E) := fun g => ((Q.symm : E → E) ∘ g ∘ (Q : E → E))
  have hfmem : ∀ g, g ∈ FullGroup X → f g ∈ FullGroup Y := by
    intro g hg
    obtain ⟨⟨U, hU⟩, hp⟩ := hg
    refine ⟨?_, (preserves_conj_iff Q hXY g).mp hp⟩
    refine ⟨Q.trans (U.trans Q.symm), ?_⟩
    ext x
    simp [f, hU, Function.comp_def]
  have hinv : ∀ h, h ∈ FullGroup Y →
      (fun x => Q (h ((Q.symm : E → E) x))) ∈ FullGroup X := by
    intro h hh
    obtain ⟨⟨V, hV⟩, hp⟩ := hh
    refine ⟨?_, ?_⟩
    · refine ⟨Q.symm.trans (V.trans Q), ?_⟩
      ext x
      simp [hV, LinearIsometryEquiv.coe_trans]
    · have hp' : Preserves X (Q ∘ h ∘ (Q.symm : E → E)) := by
        refine (preserves_conj_iff Q hXY (Q ∘ h ∘ (Q.symm : E → E))).mpr ?_
        simpa [Function.comp_def] using hp
      simpa [Function.comp_def] using hp'
  have hinj : ∀ a b, a ∈ FullGroup X → b ∈ FullGroup X → f a = f b → a = b := by
    intro g g' hg hg' heq
    funext y
    have h1 := congrFun heq ((Q.symm : E → E) y)
    have h1' : (Q.symm : E → E) (g y) = (Q.symm : E → E) (g' y) := by
      simpa [f, Function.comp_def] using h1
    exact Q.symm.injective h1'
  have hsurj : ∀ h ∈ FullGroup Y, ∃ g, ∃ _ : g ∈ FullGroup X, f g = h := by
    intro h hh
    let g : E → E := fun x => Q (h ((Q.symm : E → E) x))
    have hg : g ∈ FullGroup X := hinv h hh
    refine ⟨g, hg, ?_⟩
    funext x
    simp [f, g, Function.comp_def]
  exact Set.ncard_congr (fun g _ => f g) hfmem hinj hsurj

private lemma ncard_fullGroup_eq_of_perm (σ : Equiv.Perm (Fin n)) (X : Points n) :
    (FullGroup (fun i => X (σ i))).ncard = (FullGroup X).ncard := by
  have hrange : Set.range (fun i => X (σ i)) = Set.range X := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact ⟨σ i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨σ.symm i, by simp⟩
  have h : FullGroup (fun i => X (σ i)) = FullGroup X := by
    ext g; simp only [FullGroup, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hO, hp⟩; exact ⟨hO, by unfold Preserves at hp ⊢; rwa [hrange] at hp⟩
    · rintro ⟨hO, hp⟩; exact ⟨hO, by unfold Preserves at hp ⊢; rwa [hrange]⟩
  rw [h]

lemma ncard_fullGroup_eq_of_shape {n : ℕ} {X Y : Points n}
    (h : shape X = shape Y) :
    (FullGroup X).ncard = (FullGroup Y).ncard := by
  obtain ⟨Q, σ, hQ⟩ := (shape_eq_iff X Y).mp h
  let Y' : Points n := fun i => Y (σ i)
  have hY' : ∀ i, X i = Q (Y' i) := fun i => hQ i
  calc (FullGroup X).ncard = (FullGroup Y').ncard := ncard_fullGroup_eq_of_pointwise Q hY'
    _ = (FullGroup Y).ncard := ncard_fullGroup_eq_of_perm σ Y

end M528Work
end Sphere.Proofs

namespace Sphere.Proofs
namespace M528Work
open Sphere Sphere.Tasks

private lemma turn_xyz (a s x y z : ℝ) :
    turn a s 1 (xyz x y z) =
      xyz (Real.cos a * x - Real.sin a * (s * y))
          (Real.sin a * x + Real.cos a * (s * y)) z := by
  ext k
  fin_cases k <;> simp [turn, xyz]

private lemma xyz_inj {x y z u v w : ℝ} (h : xyz x y z = xyz u v w) : x = u ∧ y = v ∧ z = w := by
  have hc : x = u := by simpa [xyz] using congrArg (fun p : E => p 0) h
  have hd : y = v := by simpa [xyz] using congrArg (fun p : E => p 1) h
  have he : z = w := by simpa [xyz] using congrArg (fun p : E => p 2) h
  exact ⟨hc, hd, he⟩

private lemma turn_e1 (a s : ℝ) :
    turn a s 1 (xyz 1 0 0) = xyz (Real.cos a) (Real.sin a) 0 := by
  rw [turn_xyz]; simp

private lemma turn_e2 (a s : ℝ) :
    turn a s 1 (xyz 0 1 0) = xyz (-(s * Real.sin a)) (s * Real.cos a) 0 := by
  rw [turn_xyz]
  ext k
  fin_cases k <;> simp [xyz] <;> ring

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.sin_pi_sub, Real.sin_pi_div_three]

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
  rw [show 4 * Real.pi / 3 = 2 * Real.pi - 2 * Real.pi / 3 by ring,
    Real.cos_two_pi_sub, cos_two_pi_div_three]

private lemma sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  rw [show 4 * Real.pi / 3 = 2 * Real.pi - 2 * Real.pi / 3 by ring,
    Real.sin_two_pi_sub, sin_two_pi_div_three]

private def ang (j : Fin 3) : ℝ := (j.val : ℝ) * (2 * Real.pi / 3)

private lemma cos_ang (j : Fin 3) :
    Real.cos (ang j) = if j = 0 then 1 else -(1/2) := by
  fin_cases j <;> simp [ang]
  · simpa [one_div] using cos_two_pi_div_three
  · rw [show (2 : ℝ) * (2 * Real.pi / 3) = 4 * Real.pi / 3 by ring, cos_four_pi_div_three]
    norm_num

private lemma sin_ang (j : Fin 3) :
    Real.sin (ang j) = if j = 0 then 0 else if j = 1 then Real.sqrt 3 / 2 else -(Real.sqrt 3 / 2) := by
  fin_cases j <;> simp [ang]
  · exact sin_two_pi_div_three
  · rw [show (2 : ℝ) * (2 * Real.pi / 3) = 4 * Real.pi / 3 by ring, sin_four_pi_div_three]

private def c3vIndex (p : Fin 3 × Fin 2) : E → E :=
  turn (ang p.1) (if p.2.val = 0 then (1:ℝ) else -1) 1

private lemma c3v_eq_range : C3v = Set.range c3vIndex := by
  ext g
  constructor
  · rintro ⟨j, s, hs, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin 2, (if b.val = 0 then (1:ℝ) else -1) = s := by
      rcases hs with hs | hs
      · exact ⟨0, by simp [hs]⟩
      · exact ⟨1, by simp [hs]⟩
    refine ⟨(j, b), ?_⟩
    simp only [c3vIndex, ang]
    rw [hb]
  · rintro ⟨⟨j,b⟩, rfl⟩
    refine ⟨j, if b.val = 0 then (1:ℝ) else -1, ?_, ?_⟩
    · fin_cases b <;> simp [Sign]
    · simp [c3vIndex, ang]

private lemma c3vIndex_injective : Function.Injective c3vIndex := by
  rintro ⟨j,b⟩ ⟨j',b'⟩ h
  have h1 := congrArg (fun f : E → E => f (xyz 1 0 0)) h
  simp only [c3vIndex, turn_e1] at h1
  obtain ⟨hcx, hsy, _⟩ := xyz_inj h1
  simp only [cos_ang, sin_ang] at hcx hsy
  have hj : j = j' := by
    fin_cases j <;> fin_cases j' <;> simp at hcx hsy ⊢
    all_goals try contradiction
    all_goals
      have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      linarith
  subst hj
  have h2 := congrArg (fun f : E → E => f (xyz 0 1 0)) h
  simp only [c3vIndex, turn_e2] at h2
  obtain ⟨_, h2y, _⟩ := xyz_inj h2
  have hcos : Real.cos (ang j) ≠ 0 := by
    rw [cos_ang]; split_ifs <;> norm_num
  have hb : (if b.val = 0 then (1:ℝ) else -1) = (if b'.val = 0 then (1:ℝ) else -1) :=
    mul_right_cancel₀ hcos h2y
  fin_cases b <;> fin_cases b' <;> simp at hb ⊢
  all_goals try contradiction
  all_goals norm_num at hb

private lemma ncard_C3v : C3v.ncard = 6 := by
  rw [c3v_eq_range, Set.ncard_range_of_injective c3vIndex_injective]
  simp [Nat.card_eq_fintype_card]

private def csIndex (b : Fin 2) : E → E :=
  turn 0 (if b.val = 0 then (1:ℝ) else -1) 1

private lemma cs_eq_range : Cs = Set.range csIndex := by
  ext g
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin 2, (if b.val = 0 then (1:ℝ) else -1) = s := by
      rcases hs with hs | hs
      · exact ⟨0, by simp [hs]⟩
      · exact ⟨1, by simp [hs]⟩
    refine ⟨b, ?_⟩
    simp only [csIndex]
    rw [hb]
  · rintro ⟨b, rfl⟩
    refine ⟨if b.val = 0 then (1:ℝ) else -1, ?_, rfl⟩
    fin_cases b <;> simp [Sign]

private lemma csIndex_injective : Function.Injective csIndex := by
  intro b b' h
  have h2 := congrArg (fun f : E → E => f (xyz 0 1 0)) h
  simp only [csIndex, turn_e2] at h2
  obtain ⟨_, h2y, _⟩ := xyz_inj h2
  simp only [Real.sin_zero, mul_zero, neg_zero, Real.cos_zero, mul_one] at h2y
  fin_cases b <;> fin_cases b' <;> simp at h2y ⊢
  · norm_num at h2y
  · norm_num at h2y

private lemma ncard_Cs : Cs.ncard = 2 := by
  rw [cs_eq_range, Set.ncard_range_of_injective csIndex_injective]
  simp [Nat.card_eq_fintype_card]

theorem shape_ne_of_hasType_C3v_Cs {n : ℕ} {X Y : Points n}
    (hX : HasType X C3v [1, 3, 3]) (hY : HasType Y Cs [1, 1, 1, 2, 2]) :
    shape X ≠ shape Y := by
  intro hshape
  have hcardX : (FullGroup X).ncard = 6 := by
    obtain ⟨Q, hQ⟩ := hX.1
    have hshapeQ : shape (fun i => Q (X i)) = shape X := by
      apply (shape_eq_iff _ _).mpr
      refine ⟨Q, Equiv.refl _, fun i => rfl⟩
    calc (FullGroup X).ncard = (FullGroup (fun i => Q (X i))).ncard :=
          (ncard_fullGroup_eq_of_shape hshapeQ).symm
      _ = C3v.ncard := by rw [hQ]
      _ = 6 := ncard_C3v
  have hcardY : (FullGroup Y).ncard = 2 := by
    obtain ⟨Q, hQ⟩ := hY.1
    have hshapeQ : shape (fun i => Q (Y i)) = shape Y := by
      apply (shape_eq_iff _ _).mpr
      refine ⟨Q, Equiv.refl _, fun i => rfl⟩
    calc (FullGroup Y).ncard = (FullGroup (fun i => Q (Y i))).ncard :=
          (ncard_fullGroup_eq_of_shape hshapeQ).symm
      _ = Cs.ncard := by rw [hQ]
      _ = 2 := ncard_Cs
  have hcard := ncard_fullGroup_eq_of_shape hshape
  rw [hcardX, hcardY] at hcard
  norm_num at hcard

end M528Work
end Sphere.Proofs
