import SphereWork.M576.Group

noncomputable section
namespace Sphere.Proofs.M576Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

abbrev Amps := Fin 2 → Vec 3

def side (i : Fin 8) : Fin 2 := if i.val < 4 then 0 else 1

def box (p : Amps) : Points 8 := fun i =>
  let v := fun a => cubeSigns i a * p (side i) a
  xyz (v 0) (v 1) (v 2)

lemma box_coord (p : Amps) (i a) : box p i a = cubeSigns i a * p (side i) a := by
  fin_cases a <;> rfl

lemma side_idx (k j) : side (idx k j) = k := by
  fin_cases k <;> simp [side,idx]

lemma projection (Y : Points 8) : parityProjection Y = box (mag Y) := rfl

lemma box_unit {p : Amps} (hp : ∀ k, ∑ a, p k a ^ 2 = 1) : UnitPoints (box p) := by
  intro i
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,box_coord,
    mul_pow,sign_sq,one_mul,one_pow,hp]

lemma proj_unit {Y : Points 8} (h : Regular Y) : UnitPoints (parityProjection Y) := by
  rw [projection]
  apply box_unit
  simp only [mag_sq,h.parity_sum,implies_true]

lemma box_center (p : Amps) : Centered (box p) := by
  unfold Centered
  ext a
  fin_cases a <;> simp [Fin.sum_univ_eight,PiLp.add_apply,box_coord,side,cubeSigns]

lemma box_section (p : Amps) : cubeSection (box p) := by
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_eight,box_coord,side,cubeSigns]

lemma box_frame (p : Amps) (a b : Fin 3) :
    (∑ i, box p i a * box p i b) =
      if a = b then 4 * (p 0 a ^ 2 + p 1 a ^ 2) else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_eight,box_coord,side,cubeSigns] <;> ring

def signSum (i j : Fin 8) := ∑ a, cubeSigns j a * cubeSigns i a

lemma cube_coord (i : Fin 8) (a : Fin 3) :
    cubeRep i a = 1 / Real.sqrt 3 * cubeSigns i a := by
  fin_cases a <;> rfl

lemma cube_inner (i j : Fin 8) : ⟪cubeRep i,cubeRep j⟫ = signSum i j / 3 := by
  rw [PiLp.inner_apply,signSum,Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [RCLike.inner_apply,conj_trivial,cube_coord]
  rw [mul_mul_mul_comm,← sq,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

lemma cross (i j : Fin 8) (h : ⟪cubeRep i,cubeRep j⟫ = 1/3) :
    side i ≠ side j ∧ signSum i j = 1 := by
  rw [cube_inner] at h
  have hs : signSum i j = 1 := by linarith
  refine ⟨?_,hs⟩
  fin_cases i <;> fin_cases j <;> norm_num [side] <;>
    norm_num [signSum,Fin.sum_univ_three,cubeSigns] at hs

lemma cross_inner {p : Amps} {q : ℝ} (hp : ∀ a, p 0 a * p 1 a = q)
    (i j : Fin 8) (h : ⟪cubeRep i,cubeRep j⟫ = 1/3) : ⟪box p i,box p j⟫ = q := by
  obtain ⟨hn,hs⟩ := cross i j h
  have he (a : Fin 3) : p (side j) a * p (side i) a = q := by
    generalize side i = s at *
    generalize side j = t at *
    fin_cases s <;> fin_cases t <;> first | exact (hn rfl).elim | exact hp a | exact (mul_comm _ _).trans (hp a)
  calc
    _ = signSum i j * q := by
      rw [PiLp.inner_apply,signSum,Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [RCLike.inner_apply,conj_trivial,box_coord]
      rw [mul_mul_mul_comm,he]
    _ = q := by rw [hs,one_mul]

end Sphere.Proofs.M576Work
