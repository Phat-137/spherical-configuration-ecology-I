import SphereWork.M573.Frame
import SphereWork.M573.Polarization

/-!
Write r = √ε. If the two contacts complementary to k have small total
slack, the frame gap controls the off-diagonal error on the finer scale
r (|dₖ| + ‖W‖). M572 then also controls ‖W‖ on this scale up to a quadratic
term. Here d is the half-difference of the *unsquared* signed means.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter
namespace Sphere.Work.M573
open Sphere.Tasks

def scale (X : V) (k : A) := |d X k| + ‖W X‖

lemma scale_nonneg (X : V) (k : A) : 0 ≤ scale X k := by unfold scale; positivity

lemma scale_sq (X : V) (k : A) : (d X k)^2 + ‖W X‖^2 ≤ (scale X k)^2 := by
  unfold scale
  nlinarith [sq_abs (d X k), mul_nonneg (abs_nonneg (d X k)) (norm_nonneg (W X))]

def rankAt (β : ℝ) (X : V) := ∀ (k : A) (U : V) (t : ℝ),
    0 ≤ t → test k (mid X) U t → β * ‖U‖ ≤ t

private lemma gap_pair {X : V} {r : ℝ} (hX : centerCap (1/3-r^2) X)
    {i j k : A} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    g X (r^2) i + g X (r^2) j ≤
      -2*(r^2 + f X k) + 4*(d X k)^2 + 4*‖W X‖^2 ∧
    2*((d X i)^2 - (d X j)^2) ≤
      -(r^2 + f X k) + (f X i - f X j) + 2*(d X k)^2 + 2*‖W X‖^2 := by
  have htr := F_trace hX.1.2
  rw [sum_axes _ hij hik hjk] at htr
  have hi := g_upper (ε := r^2) hX.1.2 i
  have hj := g_upper (ε := r^2) hX.1.2 j
  unfold D at hi hj
  rw [sum_axes _ hij hik hjk] at hi hj
  constructor <;> linarith only [htr, hi, hj, g_nonneg hX.2.2 i]

private lemma frame_pair {X : V} {r : ℝ} (hr : 0 < r)
    {i j k : A}
    (h : (f X i - f X j)^2 + 2*off X < 6*r^2*(r^2 + f X k))
    (hk : r^2 + f X k ≤ 2*(scale X k)^2) :
    |f X i - f X j| ≤ 4*r*scale X k ∧
    ∀ a b, a ≠ b → |F X a b| ≤ 4*r*scale X k := by
  have hn := scale_nonneg X k
  have hlt : (f X i - f X j)^2 + 2*off X < (4*r*scale X k)^2 := by
    have hm := mul_le_mul_of_nonneg_left hk (sq_nonneg r)
    linarith only [hm, h, sq_nonneg (r * scale X k)]
  refine ⟨abs_le_of_sq_le_sq ?_ (by positivity), fun a b hab =>
    abs_le_of_sq_le_sq ?_ (by positivity)⟩
  · linarith only [off_nonneg X, hlt]
  · linarith only [off_entry X hab, off_nonneg X, hlt, sq_nonneg (f X i - f X j)]

lemma boundary {X : V} {r β : ℝ} (hr : 0 < r) (hX : centerCap (1/3-r^2) X)
    (hs : cubeSection X) (hc : cheap X (r^2)) (hb : rankAt β X)
    {i j k : A} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    0 < scale X k ∧
    β * ‖W X‖ ≤ 16*(scale X k)^2 + 4*r*scale X k ∧
    |f X i - f X j| ≤ 4*r*scale X k ∧
    (d X i)^2 - (d X j)^2 ≤ (d X k)^2 + ‖W X‖^2 + 2*r*scale X k := by
  obtain ⟨hp,hf⟩ := cheap_split (sq_pos_of_pos hr) hX.1.2 hc hij hik hjk
  obtain ⟨hg,hd⟩ := gap_pair hX hij hik hjk
  have hgi := g_nonneg hX.2.2 i
  have hgj := g_nonneg hX.2.2 j
  have hsc := scale_sq X k
  have hk : r^2 + f X k ≤ 2*(scale X k)^2 := by linarith
  have hn := scale_nonneg X k
  obtain ⟨hij',hoff⟩ := frame_pair hr hf hk
  refine ⟨?_,?_,hij',?_⟩
  · by_contra! h
    have he := le_antisymm h hn
    rw [he] at hk
    linarith
  · have hnn : 0 ≤ 4*r*scale X k := by positivity
    apply hb k _ _ (by positivity)
    apply transverse_test hX hs
    · linarith only [hsc, sq_nonneg (d X k), sq_nonneg (scale X k), hnn]
    · intro a b hab
      exact (hoff a b hab).trans (le_add_of_nonneg_left (by positivity))
    · intro a ha
      have hmem : a = i ∨ a = j := by
        have hh : ({i,j,k} : Finset A) = Finset.univ := by
          apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          simp [hij, hik, hjk, A]
        have h : a ∈ ({i,j,k} : Finset A) := hh.symm ▸ Finset.mem_univ _
        simpa [ha] using h
      rcases hmem with rfl | rfl <;> linarith only [hgi, hgj, hp, hg, hsc, hnn]
  · linarith only [hd, hp, (abs_le.mp hij').2]

lemma absorb {X : V} {r β : ℝ} {k : A}
    (hβ : 0 < β) (hr : r ≤ β/5000) (hk : scale X k ≤ β/5000)
    (hp : 0 < scale X k)
    (hb : β * ‖W X‖ ≤ 16*(scale X k)^2 + 4*r*scale X k) :
    0 < |d X k| ∧ 100*‖W X‖ ≤ |d X k| ∧ scale X k ≤ 2*|d X k| := by
  have he : 250*‖W X‖ ≤ scale X k := by
    apply le_of_mul_le_mul_left _ hβ
    linarith only [hb, mul_le_mul_of_nonneg_right hr hp.le, mul_le_mul_of_nonneg_right hk hp.le]
  unfold scale at *
  have h0 := norm_nonneg (W X)
  refine ⟨?_,?_,?_⟩ <;> linarith

end Sphere.Work.M573
