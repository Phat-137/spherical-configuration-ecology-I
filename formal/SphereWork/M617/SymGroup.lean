import SphereTasks.Part6
import Mathlib.Tactic.FinCases

/-!
Rigidity for a labelled two-fold orbit.  A unique unordered polar edge restricts
the image of point zero to two possibilities.  Once its image is chosen, the
seven distinct inner products with that point determine the action everywhere.
-/

noncomputable section
namespace Sphere.M617.Sym
open Sphere.Tasks
open scoped RealInnerProductSpace

def swapIndex : Fin 7 → Fin 7 := ![1,0,2,6,5,4,3]

private def flipLinear : E →ₗ[ℝ] E where
  toFun := turn 0 (-1) (-1)
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [turn,xyz,add_comm]
  map_smul' r x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [turn,xyz]

private def flip : O :=
  let A : E →ₗᵢ[ℝ] E := ⟨flipLinear, by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, flipLinear, turn, xyz]⟩
  A.toLinearIsometryEquiv rfl

private def frameLinear : E →ₗ[ℝ] E where
  toFun x := xyz (x 2) (x 1) (x 0)
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [xyz]
  map_smul' r x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [xyz]

private def frame : O :=
  let A : E →ₗᵢ[ℝ] E := ⟨frameLinear, by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, frameLinear, xyz]
    ring⟩
  A.toLinearIsometryEquiv rfl

private lemma flip_invol (x : E) : flip (flip x) = x := by
  change turn 0 (-1) (-1) (turn 0 (-1) (-1) x) = x
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [turn,xyz]

private lemma frame_flip (x : E) :
    frame (flip x) = turn Real.pi 1 1 (frame x) := by
  change frameLinear (turn 0 (-1) (-1) x) = turn Real.pi 1 1 (frameLinear x)
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [frameLinear, turn, xyz]

def Polar (X : Points 7) : Prop :=
  ∀ i j, ⟪X i,X j⟫ = ⟪X 0,X 1⟫ → i = 0 ∨ i = 1

def Distinct (X : Points 7) : Prop :=
  Function.Injective (fun i => ⟪X 0, X i⟫)

def Rigid (X : Points 7) : Prop :=
  ∀ x y : E, (∀ i, ⟪x,X i⟫ = ⟪y,X i⟫) → x = y

private lemma determined {X : Points 7} (hd : Distinct X) (hr : Rigid X)
    (U : O) (hm : ∀ i, ∃ j, U (X i) = X j) (h0 : U (X 0) = X 0) :
    ∀ x, U x = x := by
  have hfix (i) : U (X i) = X i := by
    obtain ⟨j,hj⟩ := hm i
    have eq : j = i := by
      apply hd
      change ⟪X 0,X j⟫ = ⟪X 0,X i⟫
      rw [← hj]
      exact (by rw [h0] : ⟪X 0,U (X i)⟫ = ⟪U (X 0),U (X i)⟫).trans (U.inner_map_map _ _)
    exact hj.trans (congrArg X eq)
  intro x
  apply hr
  intro i
  calc
    ⟪U x,X i⟫ = ⟪U x,U (X i)⟫ := by rw [hfix]
    _ = ⟪x,X i⟫ := U.inner_map_map _ _

private lemma classify {X : Points 7} (hp : Polar X) (hd : Distinct X)
    (hr : Rigid X) (ha : ∀ i, flip (X i) = X (swapIndex i))
    (U : O) (hm : ∀ i, ∃ j, U (X i) = X j) :
    (∀ x, U x = x) ∨ (∀ x, U x = flip x) := by
  obtain ⟨i,hi⟩ := hm 0
  obtain ⟨j,hj⟩ := hm 1
  rcases hp i j (by rw [← hi,← hj,U.inner_map_map]) with e|e
  · exact Or.inl (determined hd hr U hm (by rw [hi,e]))
  · have hf := determined hd hr (U.trans flip) (fun k => by
      obtain ⟨l,hl⟩ := hm k
      exact ⟨swapIndex l, by change flip (U (X k)) = _; rw [hl,ha]⟩)
      (by change flip (U (X 0)) = X 0; rw [hi,e,ha]; rfl)
    right
    intro x
    have h : flip (U x) = x := hf x
    exact (flip_invol _).symm.trans (congrArg flip h)

private lemma flip_preserves {X : Points 7}
    (ha : ∀ i, flip (X i) = X (swapIndex i)) (Q : O) :
    Preserves (fun i => Q (X i)) (fun x => Q (flip (Q.symm x))) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨swapIndex i, by simp [ha]⟩
  · rintro _ ⟨i,rfl⟩
    refine ⟨_,⟨swapIndex i,rfl⟩,?_⟩
    simp only [Q.symm_apply_apply, ← ha i, flip_invol]

set_option maxHeartbeats 600000 in
private lemma fullGroup_frame {X : Points 7} (hp : Polar X) (hd : Distinct X)
    (hr : Rigid X) (ha : ∀ i, flip (X i) = X (swapIndex i)) :
    FullGroup (fun i => frame (X i)) = C2 := by
  ext g
  constructor
  · rintro ⟨⟨U,rfl⟩,h⟩
    let A := frame.trans (U.trans frame.symm)
    have hm (i) : ∃ j, A (X i) = X j := by
      have hy : U (frame (X i)) ∈ Set.range (fun j => frame (X j)) := by
        rw [← h]
        exact ⟨_,⟨i,rfl⟩,rfl⟩
      obtain ⟨j,hj⟩ := hy
      exact ⟨j,frame.symm_apply_eq.mpr hj.symm⟩
    rcases classify hp hd hr ha A hm with hi|hf
    · refine ⟨0,?_⟩
      funext x
      obtain ⟨y,rfl⟩ := frame.surjective x
      have e : U (frame y) = frame y := frame.symm_apply_eq.mp (hi y)
      rw [e]
      apply PiLp.ext
      intro i
      fin_cases i <;> norm_num [turn,xyz]
    · refine ⟨1,?_⟩
      funext x
      obtain ⟨y,rfl⟩ := frame.surjective x
      have e : U (frame y) = frame (flip y) := frame.symm_apply_eq.mp (hf y)
      rw [e,frame_flip]
      norm_num
  · rintro ⟨j,rfl⟩
    have e : j = 0 ∨ j = 1 := by omega
    rcases e with rfl|rfl
    · have e : turn (↑(0 : Fin 2).val * Real.pi) 1 1 = id := by
        funext x
        apply PiLp.ext
        intro i
        fin_cases i <;> norm_num [turn,xyz]
      rw [e]
      exact ⟨⟨LinearIsometryEquiv.refl ℝ E,rfl⟩, Set.image_id _⟩
    · have e : turn (↑(1 : Fin 2).val * Real.pi) 1 1 =
          (fun x => frame (flip (frame.symm x))) := by
        funext x
        rw [frame_flip,frame.apply_symm_apply]
        norm_num
      rw [e]
      exact ⟨⟨frame.symm.trans (flip.trans frame), rfl⟩, flip_preserves ha frame⟩

private lemma both {X : Points 7} (hp : Polar X) (hd : Distinct X) (hr : Rigid X)
    (ha : ∀ i, flip (X i) = X (swapIndex i)) (i : Fin 7) :
    orbit (FullGroup X) (X i) = {X i, X (swapIndex i)} := by
  ext y
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨_,⟨⟨U,rfl⟩,h⟩,rfl⟩
    have hm (j) : ∃ k, U (X j) = X k := by
      have hy : U (X j) ∈ Set.range X := by
        rw [← h]
        exact ⟨_,⟨j,rfl⟩,rfl⟩
      obtain ⟨k,hk⟩ := hy
      exact ⟨k,hk.symm⟩
    rcases classify hp hd hr ha U hm with h1|h2
    · exact Or.inl (h1 _)
    · exact Or.inr ((h2 _).trans (ha _))
  · rintro (rfl|rfl)
    · exact ⟨id,⟨⟨LinearIsometryEquiv.refl ℝ E,rfl⟩,Set.image_id _⟩,rfl⟩
    · exact ⟨_,⟨⟨flip,rfl⟩,flip_preserves ha (LinearIsometryEquiv.refl ℝ E)⟩,ha i⟩

private def reps : Fin 4 → Fin 7 := ![2,0,3,4]

theorem byPolar {X : Points 7} (hc : Configuration X) (hp : Polar X)
    (hd : Distinct X) (hr : Rigid X)
    (ha : ∀ i, turn 0 (-1) (-1) (X i) = X (swapIndex i)) :
    HasType X C2 [1,2,2,2] := by
  refine ⟨⟨frame,fullGroup_frame hp hd hr ha⟩,fun i => X (reps i),?_,?_⟩
  · intro i
    refine ⟨⟨_,rfl⟩,?_⟩
    rw [both hp hd hr ha]
    change Fin 4 at i
    fin_cases i
    · change ({X 2,X 2} : Set E).ncard = 1
      simp
    · exact Set.ncard_pair (hc.1.ne (show (0 : Fin 7) ≠ 1 by decide))
    · exact Set.ncard_pair (hc.1.ne (show (3 : Fin 7) ≠ 6 by decide))
    · exact Set.ncard_pair (hc.1.ne (show (4 : Fin 7) ≠ 5 by decide))
  · rintro _ ⟨k,rfl⟩
    have enum : ∀ l : Fin 7, ∃ i : Fin 4,
        (l = reps i ∨ l = swapIndex (reps i)) ∧
        ∀ j : Fin 4, (l = reps j ∨ l = swapIndex (reps j)) → j = i := by decide
    obtain ⟨i,hi,hunique⟩ := enum k
    have em (j : Fin 4) : X k ∈ orbit (FullGroup X) (X (reps j)) ↔
        k = reps j ∨ k = swapIndex (reps j) := by
      rw [both hp hd hr ha,Set.mem_insert_iff,Set.mem_singleton_iff,
        hc.1.eq_iff,hc.1.eq_iff]
    refine ⟨i,(em i).mpr hi,?_⟩
    exact fun j hj => hunique j ((em j).mp hj)

end Sphere.M617.Sym
