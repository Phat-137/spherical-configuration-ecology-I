import SphereWork.M715.Twelve

noncomputable section
namespace Sphere.M715
open Sphere.Tasks Sphere.SevenSlope

variable {m : ℕ} {g b t z : Fin m → ℝ} {a c s : ℝ}

def line (g z : Fin m → ℝ) (a c x : ℝ) := a*x+c+truncPower g z 1 x

/-- The affine term on the complementary side is represented by two knots
    outside the test interval. Thus M404 applies to either side without a new
    convexity argument. -/
theorem extend_knots (old : M404) (ha : 0 ≤ a) (hc : 0 ≤ a+c)
    (base : 0 ≤ line g z a c s)
    (jumps : ∀ i, 0 < g i → s ≤ z i → 0 ≤ line g z a c (z i))
    (x : ℝ) (hx : s ≤ x) : 0 ≤ line g z a c x := by
  obtain ⟨u,hu⟩ := (Set.finite_range z).bddAbove
  let v := max (max x 1) u
  have upper : ∀ i, z i ≤ v := fun i => (hu (Set.mem_range_self i)).trans (le_max_right _ _)
  have vx : x ≤ v := (le_max_left _ _).trans (le_max_left _ _)
  have v1 : 1 ≤ v := (le_max_right _ _).trans (le_max_left _ _)
  let r := a*v+c
  let G : Fin (m+2) → ℝ := Fin.cons r (Fin.cons (-a-r) g)
  let Z : Fin (m+2) → ℝ := Fin.cons (v+1) (Fin.cons v z)
  have eq (w) (hw : w ≤ v) : truncPower G Z 1 w = line g z a c w := by
    unfold line truncPower G Z
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ (n := m)]
    simp only [Fin.cons_zero,Fin.cons_succ,pow_one,max_eq_right (show 0 ≤ v+1-w by linarith),
      max_eq_right (sub_nonneg.mpr hw)]
    unfold r
    ring
  rw [← eq x vx]
  apply (old _ G Z).2.2 s v (hx.trans vx) _ _ _ x ⟨hx,vx⟩
  · rw [eq _ (hx.trans vx)]
    exact base
  · rw [eq v le_rfl]
    have hn : truncPower g z 1 v = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [max_eq_left (sub_nonpos.mpr (upper i)),pow_one,mul_zero]
    unfold line
    rw [hn]
    nlinarith
  · intro i hi hp
    obtain ⟨j,hj,gj⟩ : ∃ j, Z j = Z i ∧ 0 < G j := by
      by_contra! h
      exact hp.not_ge (Finset.sum_nonpos fun j hj => h j (Finset.mem_filter.mp hj).2)
    rw [← hj] at hi ⊢
    clear hp hj
    rw [eq _ hi.2.le]
    refine Fin.cases ?_ (fun j => ?_) j gj hi
    · simp [Z]
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp [Z]
      · simp only [G,Z,Fin.cons_succ]
        intro hG hZ
        exact jumps _ hG hZ.1.le

theorem minor {g b t z : Fin m → ℝ} (hg : ∀ i, g i ≤ b i)
    (hz : ∀ i, if 0 ≤ g i then z i ≤ t i else t i ≤ z i) (x : ℝ) :
    truncPower g z 1 x ≤ truncPower b t 1 x := by
  apply Finset.sum_le_sum
  intro i _
  simp only [pow_one]
  apply le_trans _ (mul_le_mul_of_nonneg_right (hg i) (le_max_left _ _))
  have h := hz i
  split at h
  · exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_right h _)) (by assumption)
  · exact mul_le_mul_of_nonpos_left (max_le_max le_rfl (sub_le_sub_right h _)) (le_of_not_ge (by assumption))

/-- Two-sided angular comparison from the six-coordinate witness reader.
    On the left of the negative split we use the lower bound on the total mass. -/
theorem split_breaks (old : M404) {l : Fin m → ℝ} (hs : s ≤ 0)
    (ha : 0 ≤ a) (hc : 0 ≤ a+c)
    (mass : a ≤ ∑ i, b i) (moment : c ≤ ∑ i, b i*t i)
    (hg : ∀ i, g i ≤ b i)
    (hz : ∀ i, if 0 ≤ g i then z i ≤ t i else t i ≤ z i)
    (hl : ∀ i, if 0 ≤ g i then -l i ≤ -t i else -t i ≤ -l i)
    (right : 0 ≤ line g z 0 0 s)
    (left : 0 ≤ line g (-l) a c (-s))
    (rk : ∀ i, 0 < g i → s ≤ z i → 0 ≤ line g z 0 0 (z i))
    (lk : ∀ i, 0 < g i → l i ≤ s → 0 ≤ line g (-l) a c (-l i)) :
    Breaks b t := by
  intro i _ _
  rcases le_total s (t i) with h|h
  · left
    have e := extend_knots old le_rfl (by norm_num) right rk _ h
    simp [line] at e
    exact e.trans (minor hg hz _)
  · right
    have e := extend_knots old ha hc left (fun j hj h' => lk j hj (neg_le_neg_iff.mp h')) _ (neg_le_neg h)
    apply e.trans
    apply add_le_add _ (minor (z := -l) (t := -t) hg hl _)
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    linarith only [moment,mul_le_mul_of_nonneg_right mass (neg_nonneg.mpr (h.trans hs))]

end Sphere.M715

