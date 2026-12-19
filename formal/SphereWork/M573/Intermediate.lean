import SphereWork.M573.Boundary

/-!
Eliminating the intermediate scale without a second change of frame.

Take j,k with uⱼ and uₖ of the same sign, ordered by |uⱼ| ≥ |uₖ|, where
uₐ = cₐ dₐ. The two block norms give ∑ uₐ = O(‖W‖²). Thus uᵢ² - uⱼ²
contains the positive cross term 2 |uⱼ uₖ|. On the other hand the i-th
contact and the strict frame gap bound it by a small multiple of dₖ² plus
O(r (|dₖ| + ‖W‖) + ‖W‖²). The transverse estimate absorbs ‖W‖. Crucially
|dₖ| cannot vanish, since that would lose the strict frame gap.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter
namespace Sphere.Work.M573
open Sphere.Tasks

structure Small (X : V) : Prop where
  lo (a : A) : 1/2 ≤ c X a
  hi (a : A) : c X a ≤ 3/5
  diff (a : A) : |d X a| ≤ 1/10

lemma Small.u_range {X : V} (h : Small X) (a : A) :
    |d X a|/2 ≤ |u X a| ∧ |u X a| ≤ 1/10 := by
  have h0 : 0 ≤ c X a := by linarith [h.lo a]
  rw [u, abs_mul, abs_of_nonneg h0]
  constructor
  · linarith [mul_le_mul_of_nonneg_right (h.lo a) (abs_nonneg (d X a))]
  · linarith [mul_le_mul (h.hi a) (h.diff a) (abs_nonneg _) (by norm_num)]

private lemma choose_axes (X : V) :
    ∃ i j k : A, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      |u X j + u X k| = |u X j| + |u X k| ∧ |u X k| ≤ |u X j| := by
  have hp : ∃ i j k : A, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ 0 ≤ u X j * u X k := by
    by_cases h : 0 ≤ u X 1 * u X 2
    · exact ⟨0,1,2,by decide,by decide,by decide,h⟩
    by_cases h' : 0 ≤ u X 0 * u X 2
    · exact ⟨1,0,2,by decide,by decide,by decide,h'⟩
    refine ⟨2,0,1,by decide,by decide,by decide,?_⟩
    have hmul := mul_pos_of_neg_of_neg (lt_of_not_ge h) (lt_of_not_ge h')
    have he : 0 < (u X 0 * u X 1) * (u X 2)^2 := by linarith only [hmul]
    exact (pos_of_mul_pos_left he (sq_nonneg _)).le
  obtain ⟨i,j,k,hij,hik,hjk,hp⟩ := hp
  have he : |u X j + u X k| = |u X j| + |u X k| := by
    have he' : |u X j| * |u X k| = u X j * u X k := by
      rw [← abs_mul, abs_of_nonneg hp]
    have hs : |u X j + u X k|^2 = (|u X j| + |u X k|)^2 := by
      rw [sq_abs]
      linarith only [sq_abs (u X j), sq_abs (u X k), he']
    nlinarith [abs_nonneg (u X j + u X k), abs_nonneg (u X j), abs_nonneg (u X k)]
  rcases le_total |u X k| |u X j| with ht | ht
  · exact ⟨i,j,k,hij,hik,hjk,he,ht⟩
  exact ⟨i,k,j,hik,hij,hjk.symm,by rw [add_comm, he, add_comm],ht⟩

private lemma u_upper {X : V} (hs : Small X) {r : ℝ} (hr : 0 < r)
    {i j k : A} (hf : |f X i - f X j| ≤ 4*r*scale X k)
    (hd : (d X i)^2 - (d X j)^2 ≤ (d X k)^2 + ‖W X‖^2 + 2*r*scale X k) :
    (u X i)^2 - (u X j)^2 ≤ 2/5*(d X k)^2 + ‖W X‖^2 + r*scale X k := by
  have hsc := scale_nonneg X k
  have hm : m X i - m X j ≤ 4*r*scale X k + ‖W X‖^2 := by
    linarith only [(abs_le.mp hf).2, (f_bounds X i).1, (f_bounds X j).2]
  have hc : 1/4 ≤ (c X i)^2 := by nlinarith [hs.lo i]
  have hc' : (c X i)^2 ≤ 2/5 := by nlinarith [hs.lo i, hs.hi i]
  have hj : (d X j)^2 ≤ 1/100 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hs.diff j) 2
    rw [sq_abs] at h
    linarith
  have he : (u X i)^2 - (u X j)^2 =
      ((d X i)^2 - (d X j)^2) * ((c X i)^2 - (d X j)^2) +
      (m X i - m X j)*(d X j)^2 := by
    unfold u m
    ring
  have hd' := mul_le_mul hd (show (c X i)^2 - (d X j)^2 ≤ 2/5 by
      linarith [sq_nonneg (d X j)]) (by linarith) (by positivity)
  have hm' := mul_le_mul hm hj (sq_nonneg _) (by positivity)
  linarith only [he, hd', hm', sq_nonneg ‖W X‖, mul_nonneg hr.le hsc]

private lemma u_lower {X : V} (hs : Small X) (hx : UnitPoints X)
    {i j k : A} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hadd : |u X j + u X k| = |u X j| + |u X k|) :
    (|u X j| + |u X k|)^2 - 2*‖W X‖^2 ≤ (u X i)^2 := by
  have ht := u_sum_bound hx
  rw [sum_axes _ hij hik hjk] at ht
  have hjk' : |u X j + u X k| ≤ 1 := by
    rw [hadd]
    linarith [(hs.u_range j).2, (hs.u_range k).2]
  have hm := mul_le_mul ht hjk' (abs_nonneg _) (sq_nonneg _)
  rw [← abs_mul, mul_one] at hm
  rw [← hadd, sq_abs]
  linarith only [sq_nonneg (u X i + u X j + u X k), (abs_le.mp hm).2]

private lemma cross_bound {X : V} (hs : Small X) {r : ℝ} (hr : 0 < r)
    {i j k : A} (hord : |u X k| ≤ |u X j|)
    (hl : (|u X j| + |u X k|)^2 - 2*‖W X‖^2 ≤ (u X i)^2)
    (hu : (u X i)^2 - (u X j)^2 ≤ 2/5*(d X k)^2 + ‖W X‖^2 + r*scale X k)
    (hp : 0 < |d X k|) (hy : 100*‖W X‖ ≤ |d X k|) (ht : scale X k ≤ 2*|d X k|) :
    |u X j| ≤ 4*r := by
  have h1 := mul_le_mul_of_nonneg_left (hs.u_range k).1 (abs_nonneg (u X j))
  have h2 := mul_le_mul_of_nonneg_right hord (abs_nonneg (u X k))
  have h3 := pow_le_pow_left₀ (by positivity) (hs.u_range k).1 2
  have h4 := pow_le_pow_left₀ (by positivity) hy 2
  have h5 := mul_le_mul_of_nonneg_left ht hr.le
  apply le_of_mul_le_mul_right _ hp
  linarith only [hl, hu, h1, h2, h3, h4, h5,
    sq_abs (u X j), sq_abs (u X k), sq_abs (d X k), sq_nonneg (d X k)]

lemma two_scales {X : V} {r β : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hβ : 0 < β) (hrβ : r ≤ β/5000)
    (hx : centerCap (1/3-r^2) X) (hs : cubeSection X) (hc : cheap X (r^2))
    (hb : rankAt β X) (hsml : Small X) (hscale : ∀ a, scale X a ≤ β/5000) :
    (∀ a, |d X a| ≤ 18*r) ∧ ‖W X‖ ≤ r ∧ ‖W X‖ ≤ (5000/β)*r^2 := by
  obtain ⟨i,j,k,hij,hik,hjk,hadd,hord⟩ := choose_axes X
  obtain ⟨hp,hw,hf,hd⟩ := boundary hr hx hs hc hb hij hik hjk
  obtain ⟨hk,hy,ht⟩ := absorb hβ hrβ (hscale k) hp hw
  have hlu := u_lower hsml hx.1.2 hij hik hjk hadd
  have huu := u_upper hsml hr hf hd
  have hj := cross_bound hsml hr hord hlu huu hk hy ht
  have hdk : |d X k| ≤ 8*r := by linarith [(hsml.u_range k).1]
  have hy' : ‖W X‖ ≤ r := by linarith
  have hws : ‖W X‖^2 ≤ r := by nlinarith [norm_nonneg (W X)]
  have hsum := u_sum_bound hx.1.2
  rw [sum_axes _ hij hik hjk, abs_le] at hsum
  have hi : |u X i| ≤ 9*r := by
    rw [abs_le]
    constructor <;> linarith only [hsum.1, hsum.2, hws, hj, hord,
      (le_abs_self (u X j)), (neg_le_abs (u X j)), le_abs_self (u X k), neg_le_abs (u X k)]
  refine ⟨?_, hy', ?_⟩
  · intro a
    have hh : ({i,j,k} : Finset A) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      simp [hij, hik, hjk, A]
    have h : a ∈ ({i,j,k} : Finset A) := hh.symm ▸ Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;>
      linarith only [(hsml.u_range a).1, hi, hj, hord, hr]
  · have he : scale X k ≤ 16*r := by linarith
    have he2 := pow_le_pow_left₀ hp.le he 2
    have he1 := mul_le_mul_of_nonneg_left he hr.le
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ]
    linarith only [hw, he2, he1, sq_nonneg r]

end Sphere.Work.M573
