import SphereWork.M734.Chart

noncomputable section
namespace Sphere.Proofs.M734Work
open Sphere.Tasks Set
open scoped RealInnerProductSpace BigOperators

/-!
The absence of a second mirror concerns the given mirror plane.
Identify its fixed points for the original labelling, including all
boundary cases, using only the injectivity in Configuration.
-/

namespace Chart
variable (g : Chart)

private def flip : Fin 8 → Fin 8 := ![0,1,3,2,5,4,7,6]

private theorem flip_twice (i : Fin 8) : flip (flip i) = i := by
  fin_cases i <;> rfl

private theorem flip_fixed (i : Fin 8) (hi : flip i = i) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp [flip] at hi ⊢

private theorem reflected (x y z : ℝ) :
    reflection mirrorNormal (xyz x y z) = xyz x y (-z) := by
  rw [reflection, mirrorNormal, inner_xyz]
  ext i
  fin_cases i <;> simp [xyz]
  ring

private theorem permutes (i : Fin 8) :
    reflection mirrorNormal (g.pts i) = g.pts (flip i) := by
  fin_cases i <;> simp [pts,flip,reflected]

private theorem mirror : Mirror g.pts mirrorNormal := by
  refine ⟨?_,?_⟩
  · have h := real_inner_self_eq_norm_sq mirrorNormal
    have hn := norm_nonneg mirrorNormal
    rw [mirrorNormal,inner_xyz] at h
    unfold mirrorNormal at hn ⊢
    nlinarith
  · apply Set.Subset.antisymm
    · rintro x ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨flip i,(g.permutes i).symm⟩
    · rintro x ⟨i,rfl⟩
      refine ⟨g.pts (flip i),⟨flip i,rfl⟩,?_⟩
      rw [permutes,flip_twice]

private theorem fixed_pair (hc : Configuration g.pts) :
    fixed g.pts mirrorNormal = {g.pts 0,g.pts 1} := by
  ext x
  constructor
  · rintro ⟨⟨i,rfl⟩,hi⟩
    rw [g.permutes] at hi
    rcases flip_fixed i (hc.1 hi) with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl|h)
    · exact ⟨⟨0,rfl⟩,g.permutes 0⟩
    · change x = g.pts 1 at h
      subst x
      exact ⟨⟨1,rfl⟩,g.permutes 1⟩

theorem no_partner (hc : Configuration g.pts) (ho : ¬ otherTwo g.pts mirrorNormal) :
    badFixed8 g.pts mirrorNormal := by
  refine ⟨g.mirror,.inr ⟨?_,ho⟩⟩
  rw [g.fixed_pair hc,Set.ncard_pair (hc.1.ne (by decide : (0:Fin 8) ≠ 1))]

end Chart

private theorem min_small : sqMin < 0.304 := by
  have hs : 1.4 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  rw [sqMin,div_lt_iff₀ (by positivity)]
  linarith

/-- Transfer the high powers to the same height as the four low
moments, and use the equality criterion to obtain strictness. -/
theorem combine (hM416 : M416) (hM423 : M423) (hM426 : M426)
    {g : Chart} (hc : Configuration g.pts) (ho : ¬ otherTwo g.pts mirrorNormal)
    {l : ℝ} (hl : 0.304 ≤ l) (hu : l ≤ 0.325)
    (hp : ∀ n : ℕ, 5 ≤ n →
      shiftSum (antiprism (sharedH g.pts l)) n ≤ shiftSum g.pts n) :
    ∃ v : ℝ, 0 < v ∧ v < 1 ∧
      (∀ n : ℕ, 1 ≤ n → shiftSum (antiprism v) n ≤ shiftSum g.pts n) ∧
      shiftSum (antiprism v) 4 < shiftSum g.pts 4 := by
  obtain ⟨h₀,hr,_⟩ := hM416.1
  have hbound := hM416.2.1 _ hr
  have hs := min_small.trans_le hl
  have hle : l ≤ h₀ := hu.trans hbound.1.le
  have hlow := hM423 g.pts l h₀ hc hr hs.le hle
  have hg : l ≤ sharedH g.pts l := le_max_left _ _
  have hv : sharedH g.pts l < 1 := by
    unfold sharedH hStar
    have hroot := Real.sqrt_nonneg ((‖∑ i, g.pts i‖^2 + frameError g.pts)/96)
    exact max_lt (by linarith) (by linarith)
  refine ⟨sharedH g.pts l,lt_of_lt_of_le (by linarith) hg,hv,?_,?_⟩
  · intro n hn
    rcases le_or_gt n 4 with h|h
    · exact hlow.1 n hn h
    · exact hp n h
  · have hne := (hM426 g.pts mirrorNormal hc (g.no_partner hc ho)).1
      _ (hs.trans_le hg) hv
    exact lt_of_le_of_ne (hlow.1 4 (by decide) le_rfl) (fun e => hne (hlow.2.mp e))

end Sphere.Proofs.M734Work
