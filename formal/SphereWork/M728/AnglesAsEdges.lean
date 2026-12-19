import SphereWork.M728.AngleGaps
import SphereWork.M728.LowDirect
import SphereWork.M728.ReplayTree

namespace Sphere.Proofs.M728Work

open Sphere Sphere.Tasks
open scoped BigOperators RealInnerProductSpace

noncomputable section

def leftPoint (a : Fin 5 → ℝ) (z : Fin 3 → ℝ) : AngularPoint :=
  ![inclination (z 0),inclination (z 1),leftX a,leftY a]

def rightPoint (a : Fin 5 → ℝ) (z : Fin 3 → ℝ) : AngularPoint :=
  ![inclination (z 2),inclination (z 1),rightX a,rightY a]

theorem ring_pair_dot {z : ℝ} (hz : z ∈ Set.Icc (-1:ℝ) 1) (a : ℝ) :
    ⟪polar z a,polar (-z) a⟫ = angularCos (2*inclination z) := by
  have h₀ := (inclination_ground hz).2
  have h₁ : 0 ≤ 1-z^2 := by
    have hz1 : 0 ≤ 1 - z := by linarith [hz.2]
    have hz2 : 0 ≤ 1 + z := by linarith [hz.1]
    nlinarith [mul_nonneg hz1 hz2]
  have hsq := Real.sq_sqrt h₁
  rw [polar_inner]
  simp only [neg_sq,sub_self,Real.cos_zero,mul_one]
  have htwo : angularCos (2*inclination z) = 2*(angularCos (inclination z))^2-1 := by
    unfold angularCos
    rw [show Real.pi*(2*inclination z) = 2*(Real.pi*inclination z) by ring,Real.cos_two_mul]
  rw [htwo,h₀]
  nlinarith only [hsq]

private theorem cos_left_x (a : Fin 5 → ℝ) :
    Real.cos (a 1-a 2) = angularCos (leftX a) := by
  unfold angularCos
  rw [(left_angles a).1,show a 1-a 2= -(a 2-a 1) by ring,Real.cos_neg]

private theorem cos_left_y (a : Fin 5 → ℝ) :
    Real.cos (a 2-a 3) = angularCos (leftY a) := by
  unfold angularCos
  rw [(left_angles a).2.1,show a 2-a 3= -(a 3-a 2) by ring,Real.cos_neg]

private theorem cos_left_sum (a : Fin 5 → ℝ) :
    Real.cos (a 1-a 3) = angularCos (leftX a+leftY a) := by
  unfold angularCos
  rw [(left_angles a).2.2,show a 1-a 3= -(a 3-a 1) by ring,Real.cos_neg]

private theorem cos_right_x (a : Fin 5 → ℝ) :
    Real.cos (a 0-a 4) = angularCos (rightX a) := by
  unfold angularCos
  rw [(right_angles a).1,show a 0+2*Real.pi-a 4=a 0-a 4+2*Real.pi by ring,Real.cos_add_two_pi]

private theorem cos_right_y (a : Fin 5 → ℝ) :
    Real.cos (a 3-a 4) = angularCos (rightY a) := by
  unfold angularCos
  rw [(right_angles a).2.1,show a 3-a 4= -(a 4-a 3) by ring,Real.cos_neg]

private theorem cos_right_sum (a : Fin 5 → ℝ) :
    Real.cos (a 0-a 3) = angularCos (rightX a+rightY a) := by
  unfold angularCos
  rw [(right_angles a).2.2,show a 0+2*Real.pi-a 3=a 0-a 3+2*Real.pi by ring,Real.cos_add_two_pi]

def leftRepresentativeEdge : Fin 6 → (Fin 8 × Fin 8) :=
  ![(2,3),(4,5),(1,2),(2,4),(2,5),(1,4)]

def rightRepresentativeEdge : Fin 6 → (Fin 8 × Fin 8) :=
  ![(6,7),(4,5),(0,6),(4,6),(4,7),(0,4)]

def leftOtherEdge : Fin 6 → (Fin 8 × Fin 8) :=
  ![(2,3),(4,5),(1,3),(3,5),(3,4),(1,5)]

def rightOtherEdge : Fin 6 → (Fin 8 × Fin 8) :=
  ![(6,7),(4,5),(0,7),(5,7),(5,6),(0,5)]

def edgeDot (X : Points 8) (p : Fin 8 × Fin 8) : ℝ := ⟪X p.1,X p.2⟫

theorem left_representative_dot (a : Fin 5 → ℝ) (z : Fin 3 → ℝ)
    (hz : ∀ j, z j ∈ Set.Icc (-1:ℝ) 1) (k : Fin 6) :
    edgeDot (adjacentRep a z) (leftRepresentativeEdge k) =
      sideAux (leftPoint a z) (edgeCast k) := by
  rw [show sideAux (leftPoint a z) (edgeCast k) =
    sideDot (inclination (z 0)) (inclination (z 1)) (leftX a) (leftY a) k from sideAux_edge _ _]
  have e0 := inclination_ground (hz 0)
  have e1 := inclination_ground (hz 1)
  fin_cases k
  · simpa [edgeDot,adjacentRep,leftRepresentativeEdge,sideDot] using ring_pair_dot (hz 0) (a 2)
  · simpa [edgeDot,adjacentRep,leftRepresentativeEdge,sideDot] using ring_pair_dot (hz 1) (a 3)
  all_goals
    norm_num [edgeDot,adjacentRep,leftRepresentativeEdge,sideDot,polar_inner,cos_left_x,cos_left_y,
      cos_left_sum,e0.1,e0.2,e1.1,e1.2,neg_sq] <;> ring

theorem right_representative_dot (a : Fin 5 → ℝ) (z : Fin 3 → ℝ)
    (hz : ∀ j, z j ∈ Set.Icc (-1:ℝ) 1) (k : Fin 6) :
    edgeDot (adjacentRep a z) (rightRepresentativeEdge k) =
      sideAux (rightPoint a z) (edgeCast k) := by
  rw [show sideAux (rightPoint a z) (edgeCast k) =
    sideDot (inclination (z 2)) (inclination (z 1)) (rightX a) (rightY a) k from sideAux_edge _ _]
  have e2 := inclination_ground (hz 2)
  have e1 := inclination_ground (hz 1)
  fin_cases k
  · simpa [edgeDot,adjacentRep,rightRepresentativeEdge,sideDot] using ring_pair_dot (hz 2) (a 4)
  · simpa [edgeDot,adjacentRep,rightRepresentativeEdge,sideDot] using ring_pair_dot (hz 1) (a 3)
  all_goals
    norm_num [edgeDot,adjacentRep,rightRepresentativeEdge,sideDot,polar_inner,cos_right_x,cos_right_y,
      cos_right_sum,e2.1,e2.2,e1.1,e1.2,neg_sq] <;> ring

theorem left_other_dot (a : Fin 5 → ℝ) (z : Fin 3 → ℝ) (k : Fin 6) :
    edgeDot (adjacentRep a z) (leftOtherEdge k) = edgeDot (adjacentRep a z) (leftRepresentativeEdge k) := by
  fin_cases k <;> norm_num [edgeDot,adjacentRep,leftOtherEdge,leftRepresentativeEdge,polar_inner,neg_sq] <;> ring

theorem right_other_dot (a : Fin 5 → ℝ) (z : Fin 3 → ℝ) (k : Fin 6) :
    edgeDot (adjacentRep a z) (rightOtherEdge k) = edgeDot (adjacentRep a z) (rightRepresentativeEdge k) := by
  fin_cases k <;> norm_num [edgeDot,adjacentRep,rightOtherEdge,rightRepresentativeEdge,polar_inner,neg_sq] <;> ring


theorem left_rep_sorted (i : Fin 6) :
    (leftRepresentativeEdge i).1 < (leftRepresentativeEdge i).2 := by
  fin_cases i <;> decide

theorem right_rep_sorted (i : Fin 6) :
    (rightRepresentativeEdge i).1 < (rightRepresentativeEdge i).2 := by
  fin_cases i <;> decide

theorem physical_edge_lower {X : Points 8} (hX : Configuration X) (p : Fin 8 × Fin 8) :
    -1 ≤ edgeDot X p := by
  have h := abs_real_inner_le_norm (X p.1) (X p.2)
  rw [hX.2 p.1,hX.2 p.2,mul_one] at h
  exact (abs_le.mp h).1

theorem physical_low_domain (a : Fin 5 → ℝ) (z : Fin 3 → ℝ)
    (hz : ∀ j, z j ∈ Set.Icc (-1:ℝ) 1)
    (hX : Configuration (adjacentRep a z)) (hcap : MaxLe (adjacentRep a z) (121/200)) :
    lowDomain (leftPoint a z) ∧ lowDomain (rightPoint a z) := by
  constructor
  · intro j
    rw [← left_representative_dot a z hz j]
    exact ⟨physical_edge_lower hX _,hcap _ _ (left_rep_sorted j)⟩
  · intro j
    rw [← right_representative_dot a z hz j]
    exact ⟨physical_edge_lower hX _,hcap _ _ (right_rep_sorted j)⟩

theorem sideRoot_covers (short : Bool) (p : AngularPoint)
    (ha : (14/100 : ℝ) ≤ p 0)
    (ha' : p 0 ≤ (if short then (35/100 : ℝ) else 1/2))
    (hb : (14/100 : ℝ) ≤ p 1) (hb' : p 1 ≤ 1/2)
    (hx : p 2 ∈ Set.Icc 0 1) (hy : p 3 ∈ Set.Icc 0 1) :
    inBox (sideRoot short) p := by
  have h0 := DInterval.contains_ofRat 14 100 (by decide)
  have h1 : Contains (if short then DInterval.ofRat 35 100 else DInterval.ofRat 1 2)
      (if short then (35/100 : ℝ) else 1/2) := by
    cases short <;> simp only [Bool.false_eq_true,if_false,if_true]
    · exact DInterval.contains_ofRat 1 2 (by decide)
    · exact DInterval.contains_ofRat 35 100 (by decide)
  have h2 := DInterval.contains_ofRat 1 2 (by decide)
  intro i
  fin_cases i
  · exact ⟨h0.1.trans (mul_le_mul_of_nonneg_left ha cast_grid_pos.le),
      (mul_le_mul_of_nonneg_left ha' cast_grid_pos.le).trans h1.2⟩
  · exact ⟨h0.1.trans (mul_le_mul_of_nonneg_left hb cast_grid_pos.le),
      (mul_le_mul_of_nonneg_left hb' cast_grid_pos.le).trans h2.2⟩
  · change ((0 : Int) : ℝ) ≤ (grid : ℝ) * p 2 ∧ (grid : ℝ) * p 2 ≤ (grid : ℝ)
    exact ⟨by simpa only [Int.cast_zero] using mul_nonneg cast_grid_pos.le hx.1,
      by simpa only [mul_one] using mul_le_mul_of_nonneg_left hx.2 cast_grid_pos.le⟩
  · change ((0 : Int) : ℝ) ≤ (grid : ℝ) * p 3 ∧ (grid : ℝ) * p 3 ≤ (grid : ℝ)
    exact ⟨by simpa only [Int.cast_zero] using mul_nonneg cast_grid_pos.le hy.1,
      by simpa only [mul_one] using mul_le_mul_of_nonneg_left hy.2 cast_grid_pos.le⟩

end
end Sphere.Proofs.M728Work
