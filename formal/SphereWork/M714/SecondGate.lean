import SphereWork.M714.Higher
import SphereWork.M714.SecondAscent

namespace Sphere.M714Work.Moving
open Sphere.Tasks Sphere.SevenSlope Sphere.M715 SecondAscent
open scoped RealInnerProductSpace
set_option maxHeartbeats 1800000

def gate2 (g t : Fin 12 → Q) : Bool :=
  decide (0 < (g 7).lo ∧ (t 7).hi + 1 < M715.R.S ∧
     ∀ i, (0 ≤ (g i).lo ∨ (t 7).hi + 1 ≤ (t i).lo) ∧
       ((g i).hi ≤ 0 ∨ 0 ≤ (hinge g t i).lo ∨ 0 ≤ (hinge g (fun j => (t j).neg) i).lo))

theorem test2 {g t : Fin 12 → Q} {b z : Fin 12 → ℝ}
    (hg : ∀ i, (g i).Has (b i)) (ht : ∀ i, (t i).Has (z i))
    (hs : ∑ i, b i = 0) (hm : ∑ i, b i*z i = 0)
    (ok : gate2 g t = true) (old : M404) (hz : ∀ i, z i ∈ Set.Icc (-1:ℝ) 1) :
    (∀ n : ℕ, 0 ≤ ∑ i, b i*(1+z i)^n) ∧ 0 < ∑ i, b i*(1+z i)^2 := by
  simp only [gate2,decide_eq_true_eq] at ok
  have nn {u : Q} {x : ℝ} (h : u.Has x) (p : 0 ≤ u.lo) : 0 ≤ x := by
    have e : (0:ℝ) ≤ u.lo := by exact_mod_cast p
    linarith only [e,h.1]
  have first : 0 ≤ ∑ i, b i*(1+z i) := by
    simp only [mul_add,mul_one,Finset.sum_add_distrib,hs,hm,zero_add,le_refl]
  have breaks : Breaks b z := by
    apply knots_of_terms
    intro i pos
    rcases (ok.2.2 i).2 with n|r|l
    · have e : ((g i).hi : ℝ) ≤ 0 := by exact_mod_cast n
      exfalso
      linarith only [e,(hg i).2,pos]
    · exact Or.inl (nn (hinge_ok hg ht i) r)
    · right
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hs,hm,zero_mul,sub_zero,zero_add]
      exact nn (hinge_ok (z := -z) hg (fun j => (ht j).neg) i) l
  let w := ((t 7).hi + 1 : ℝ)/68719476736
  have hi : 0 < b 7 := by
    have p : (0:ℝ) < (g 7).lo := by exact_mod_cast ok.1
    linarith only [p,(hg 7).1]
  have gap : z 7 < w := by unfold w; linarith only [(ht 7).2]
  have hw : w ∈ Set.Ioo (-1:ℝ) 1 := by
    refine ⟨(hz 7).1.trans_lt gap,?_⟩
    have e : ((t 7).hi : ℝ) + 1 < 68719476736 := by exact_mod_cast ok.2.1
    unfold w; linarith only [e]
  refine higher old hz hs.ge first breaks hi hw gap ?_ hs
  intro j hn
  rcases (ok.2.2 j).1 with h|h
  · exact False.elim (hn.not_ge (nn (hg j) h))
  have e : ((t 7).hi : ℝ) + 1 ≤ (t j).lo := by exact_mod_cast h
  unfold w; linarith only [e,(ht j).1]

theorem second_direction {X W : Points 7}
    (hc : Configuration X) (hX : Twin X) (hW : Twin W) (ht : ∀ i, ⟪X i,W i⟫ = 0)
    (check : (∀ i, knots X i ∈ Set.Icc (-1:ℝ) 1) →
      (∀ n : ℕ, 0 ≤ ∑ i, weights X W i*(1+knots X i)^n) ∧ 0 < ∑ i, weights X W i*(1+knots X i)^2) :
    SecondDirection X := by
  have hz (i : Fin 12) : knots X i ∈ Set.Icc (-1:ℝ) 1 := by
    have h := abs_real_inner_le_norm (X (edges i).1) (X (edges i).2)
    rw [hc.2,hc.2,mul_one] at h
    exact abs_le.mp h
  refine ⟨W,?_,fun n => ?_,?_⟩
  · intro σ paired i
    have e := hc.1 ((paired i).symm.trans (mates hX i))
    rw [e]
    exact mates hW i
  · rw [twelve hX hW ht]; exact (check hz).1 n
  · rw [twelve hX hW ht]; exact (check hz).2
end Sphere.M714Work.Moving
