import SphereTasks.Part5

noncomputable section
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Proofs
namespace M528Work
open Sphere Sphere.Tasks

private lemma turn_xyz (a s x y z : ℝ) :
    turn a s 1 (xyz x y z) =
      xyz (Real.cos a * x - Real.sin a * (s * y))
          (Real.sin a * x + Real.cos a * (s * y)) z := by
  ext k
  fin_cases k <;> simp [turn, xyz] <;> ring

private lemma xyz_inj {x y z u v w : ℝ} (h : xyz x y z = xyz u v w) : x = u ∧ y = v ∧ z = w := by
  have hc : x = u := by
    have := congrArg (fun p : E => p 0) h
    simpa [xyz] using this
  have hd : y = v := by
    have := congrArg (fun p : E => p 1) h
    simpa [xyz] using this
  have he : z = w := by
    have := congrArg (fun p : E => p 2) h
    simpa [xyz] using this
  exact ⟨hc, hd, he⟩

private lemma turn_e1 (a s : ℝ) :
    turn a s 1 (xyz 1 0 0) = xyz (Real.cos a) (Real.sin a) 0 := by
  rw [turn_xyz]
  simp

private lemma turn_e2 (a s : ℝ) :
    turn a s 1 (xyz 0 1 0) = xyz (-(Real.sin a * s)) (Real.cos a * s) 0 := by
  rw [turn_xyz]
  simp [mul_comm, mul_left_comm, mul_assoc]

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

private def ang : Fin 3 → ℝ
  | 0 => 0
  | 1 => 2 * Real.pi / 3
  | 2 => 4 * Real.pi / 3

private lemma ang_val (j : Fin 3) : ang j = (j.val : ℝ) * (2 * Real.pi / 3) := by
  fin_cases j <;> simp [ang] <;> ring

private lemma cos_ang (j : Fin 3) :
    Real.cos (ang j) = if j = 0 then 1 else -(1/2) := by
  fin_cases j <;> simp [ang, cos_two_pi_div_three, cos_four_pi_div_three]

private lemma sin_ang (j : Fin 3) :
    Real.sin (ang j) = if j = 0 then 0 else if j = 1 then Real.sqrt 3 / 2 else -(Real.sqrt 3 / 2) := by
  fin_cases j <;> simp [ang, sin_two_pi_div_three, sin_four_pi_div_three]

private def c3vIndex (j : Fin 3) (b : Fin 2) : E → E :=
  turn (ang j) (if b.val = 0 then 1 else -1) 1

private lemma c3v_eq_range : C3v = Set.range (fun p : Fin 3 × Fin 2 => c3vIndex p.1 p.2) := by
  ext g
  constructor
  · rintro ⟨j, s, hs, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin 2, (if b.val = 0 then (1:ℝ) else -1) = s := by
      rcases hs with hs | hs
      · exact ⟨0, by simp [hs]⟩
      · exact ⟨1, by simp [hs]⟩
    refine ⟨(j,b), ?_⟩
    simp only [c3vIndex]
    rw [← ang_val j, show (if b.val = 0 then (1:ℝ) else -1) = s from hb]
  · rintro ⟨⟨j,b⟩, rfl⟩
    refine ⟨j, if b.val = 0 then 1 else -1, ?_, by simp [c3vIndex, ang_val]⟩
    fin_cases b <;> simp [Sign]

private lemma c3vIndex_injective : Function.Injective (fun p : Fin 3 × Fin 2 => c3vIndex p.1 p.2) := by
  rintro ⟨j,b⟩ ⟨j',b'⟩ h
  have h1 := congrArg (fun f : E → E => f (xyz 1 0 0)) h
  have h2 := congrArg (fun f : E → E => f (xyz 0 1 0)) h
  simp only [c3vIndex, turn_e1] at h1
  simp only [c3vIndex, turn_e2] at h2
  obtain ⟨h1x,h1y,_⟩ := xyz_inj h1
  obtain ⟨_,h2y,_⟩ := xyz_inj h2
  have hj : j = j' := by
    have hcx : (if j = 0 then (1:ℝ) else -(1/2)) =
        (if j' = 0 then (1:ℝ) else -(1/2)) := by
      simpa [cos_ang] using h1x
    have hsy : (if j = 0 then (0:ℝ) else if j = 1 then Real.sqrt 3 / 2 else -(Real.sqrt 3 / 2)) =
        (if j' = 0 then (0:ℝ) else if j' = 1 then Real.sqrt 3 / 2 else -(Real.sqrt 3 / 2)) := by
      simpa [sin_ang] using h1y
    have hsq : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
    fin_cases j <;> fin_cases j' <;> simp at hcx hsy ⊢
    all_goals try contradiction
    all_goals try (exfalso; norm_num at hcx)
    all_goals try (exfalso; nlinarith [Real.sqrt_nonneg 3])
  subst hj
  have hb : b = b' := by
    have hs : (if b.val = 0 then (1:ℝ) else -1) = (if b'.val = 0 then (1:ℝ) else -1) := by
      have hcos : Real.cos (ang j) * (if b.val = 0 then (1:ℝ) else -1) =
          Real.cos (ang j) * (if b'.val = 0 then (1:ℝ) else -1) := by
        simpa [c3vIndex, turn_e2] using h2y
      have hc0 : Real.cos (ang j) ≠ 0 := by
        rw [cos_ang]; split_ifs <;> norm_num
      exact mul_left_cancel₀ hc0 hcos
    fin_cases b <;> fin_cases b' <;> simp at hs ⊢ <;> norm_num at hs
  exact Prod.ext rfl hb

private lemma ncard_C3v : C3v.ncard = 6 := by
  rw [c3v_eq_range, Set.ncard_range_of_injective c3vIndex_injective]
  simp

private def csIndex (b : Fin 2) : E → E := turn 0 (if b.val = 0 then 1 else -1) 1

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
    rw [show (if b.val = 0 then (1:ℝ) else -1) = s from hb]
  · rintro ⟨b, rfl⟩
    refine ⟨if b.val = 0 then 1 else -1, ?_, rfl⟩
    fin_cases b <;> simp [Sign]

private lemma csIndex_injective : Function.Injective csIndex := by
  intro b b' h
  have h2 := congrArg (fun f : E → E => f (xyz 0 1 0)) h
  simp only [csIndex, turn_e2] at h2
  obtain ⟨_,h2y,_⟩ := xyz_inj h2
  simp only [Real.sin_zero, mul_zero, neg_zero, Real.cos_zero, mul_one] at h2y
  fin_cases b <;> fin_cases b' <;> simp at h2y ⊢ <;> norm_num at h2y

private lemma ncard_Cs : Cs.ncard = 2 := by
  rw [cs_eq_range, Set.ncard_range_of_injective csIndex_injective]
  simp

lemma preserves_conj_iff (Q : O) {n : ℕ} {Y : Points n} (g : E → E) :
    Preserves Y ((Q.symm : E → E) ∘ g ∘ (Q : E → E)) ↔
      Preserves (fun i => Q (Y i)) g := by
  have hL : ((Q.symm : E → E) ∘ g ∘ (Q : E → E)) '' Set.range Y =
      (Q.symm : E → E) '' (g '' Set.range (fun i => Q (Y i))) := by
    ext z; constructor
    · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
      exact ⟨g (Q (Y i)), ⟨Q (Y i), ⟨i, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨v, ⟨i, rfl⟩, rfl⟩, rfl⟩
      exact ⟨Y i, ⟨i, rfl⟩, rfl⟩
  have hRY : Set.range Y = (Q.symm : E → E) '' Set.range (fun i => Q (Y i)) := by
    ext z; constructor
    · rintro ⟨i, rfl⟩
      exact ⟨Q (Y i), ⟨i, rfl⟩, by simp⟩
    · rintro ⟨w, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, by simp⟩
  have himgeq : ∀ A B : Set E,
      (Q.symm : E → E) '' A = (Q.symm : E → E) '' B → A = B := by
    intro A B h
    ext x; constructor
    · intro hx
      have hmem : (Q.symm : E → E) x ∈ (Q.symm : E → E) '' B := by
        rw [← h]; exact Set.mem_image_of_mem _ hx
      obtain ⟨y, hy, hyx⟩ := hmem
      have hyx' : y = x := Q.symm.injective hyx
      subst hyx'
      exact hy
    · intro hx
      have hmem : (Q.symm : E → E) x ∈ (Q.symm : E → E) '' B :=
        Set.mem_image_of_mem _ hx
      rw [← h] at hmem
      obtain ⟨y, hy, hyx⟩ := hmem
      have hyx' : y = x := Q.symm.injective hyx
      subst hyx'
      exact hy
  unfold Preserves
  rw [hL, hRY]
  constructor
  · intro h
    exact himgeq _ _ h
  · intro h
    exact congrArg (fun S : Set E => (Q.symm : E → E) '' S) h

/-- Cardinality of the full group is invariant under shape equality. -/
lemma m3_ncard_fullGroup_eq_of_shape {n : ℕ} {X Y : Points n}
    (h : shape X = shape Y) :
    (FullGroup X).ncard = (FullGroup Y).ncard := by
  obtain ⟨Q, σ, hQ⟩ := (shape_eq_iff X Y).mp h
  let Z : Points n := fun i => Q (Y (σ i))
  have hXZ : ∀ i, X i = Z i := fun i => hQ i
  let Φ : (E → E) → (E → E) := fun g x => Q.symm (g (Q x))
  let Ψ : (E → E) → (E → E) := fun g x => Q (g (Q.symm x))
  have hrangeXZ : Set.range X = Set.range Z := by
    ext z; constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, (hXZ i).symm⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, hXZ i⟩
  have hrangeZY : Set.range Z = Set.range (fun i => Q (Y i)) := by
    ext z; constructor
    · rintro ⟨i, rfl⟩; exact ⟨σ i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨σ.symm i, by simp [Z]⟩
  have hpres : ∀ g : E → E, Preserves X g ↔ Preserves Y (Φ g) := by
    intro g
    have h1 : Preserves X g ↔ Preserves Z g := by
      unfold Preserves; rw [hrangeXZ]
    have h2 : Preserves Z g ↔ Preserves (fun i => Q (Y i)) g := by
      unfold Preserves; rw [hrangeZY]
    have h3 : Preserves (fun i => Q (Y i)) g ↔ Preserves Y (Φ g) :=
      (preserves_conj_iff Q (Y := Y) g).symm
    exact h1.trans (h2.trans h3)
  have hmem : ∀ g : E → E, g ∈ FullGroup X ↔ Φ g ∈ FullGroup Y := by
    intro g
    constructor
    · rintro ⟨⟨U, hU⟩, hp⟩
      refine ⟨?_, (hpres g).mp hp⟩
      refine ⟨Q.trans (U.trans Q.symm), ?_⟩
      funext x
      change (U.trans Q.symm) (Q x) = Φ g x
      change Q.symm (U (Q x)) = Q.symm (g (Q x))
      rw [hU]
    · rintro ⟨⟨V, hV⟩, hp⟩
      refine ⟨?_, (hpres g).mpr hp⟩
      refine ⟨Q.symm.trans (V.trans Q), ?_⟩
      funext x
      change Q (V (Q.symm x)) = g x
      have hx := congrFun hV (Q.symm x)
      simp only [Φ] at hx
      rw [hx]
      simp
  have hΦΨ : ∀ g x, Φ (Ψ g) x = g x := by
    intro g x
    simp [Φ, Ψ]
  have hΨΦ : ∀ g x, Ψ (Φ g) x = g x := by
    intro g x
    simp [Φ, Ψ]
  have hinjΦ : Function.Injective Φ := by
    intro g g' h
    funext y
    have hx := congrFun h (Q.symm y)
    simp only [Φ] at hx
    have h2 := congrArg (fun z : E => Q z) hx
    simpa using h2
  have hsurj : ∀ g : E → E, ∃ f : E → E, Φ f = g := fun g =>
    ⟨Ψ g, funext (hΦΨ g)⟩
  refine Set.ncard_congr (fun g _ => Φ g) (fun g hg => (hmem g).mp hg)
    (fun g g' _ _ h => hinjΦ h) ?_
  intro g hg
  obtain ⟨f, hf⟩ := hsurj g
  exact ⟨f, (hmem f).mpr (by rw [hf]; exact hg), hf⟩

private lemma shape_orth_act {n : ℕ} (Q : O) (X : Points n) :
    shape (fun i => Q (X i)) = shape X := by
  have h := (shape_eq_iff X (fun i => Q (X i))).mpr
    ⟨Q.symm, Equiv.refl _, fun i => (Q.symm_apply_apply (X i)).symm⟩
  exact h.symm

theorem m3_shape_ne_of_hasType_C3v_Cs {n : ℕ} {X Y : Points n}
    (hX : HasType X C3v [1, 3, 3]) (hY : HasType Y Cs [1, 1, 1, 2, 2]) :
    shape X ≠ shape Y := by
  intro hshape
  have h1 : (FullGroup X).ncard = C3v.ncard := by
    obtain ⟨Q, hQ⟩ := hX.1
    have hshapeQ : shape (fun i => Q (X i)) = shape X := shape_orth_act Q X
    calc (FullGroup X).ncard = (FullGroup (fun i => Q (X i))).ncard :=
          (m3_ncard_fullGroup_eq_of_shape hshapeQ).symm
      _ = C3v.ncard := by rw [hQ]
  have h2 : (FullGroup Y).ncard = Cs.ncard := by
    obtain ⟨Q, hQ⟩ := hY.1
    have hshapeQ : shape (fun i => Q (Y i)) = shape Y := shape_orth_act Q Y
    calc (FullGroup Y).ncard = (FullGroup (fun i => Q (Y i))).ncard :=
          (m3_ncard_fullGroup_eq_of_shape hshapeQ).symm
      _ = Cs.ncard := by rw [hQ]
  have hcard := m3_ncard_fullGroup_eq_of_shape hshape
  rw [h1, h2, ncard_C3v, ncard_Cs] at hcard
  norm_num at hcard

end M528Work
end Sphere.Proofs
