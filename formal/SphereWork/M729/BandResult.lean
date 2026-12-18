import SphereWork.M729.Composition

namespace Sphere.Proofs.M729Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable section

/-! The soundness of one row of the certificate, including the infinite tail. -/

def Clip.v (c : Clip) (z : Seven ℝ) : ℝ :=
  max (realOf (height c.i)) (min (1/3) (c.h.value z))

structure Clip.Valid (c : Clip) (z : Seven ℝ) : Prop where
  il : c.i < 70
  iu : c.j < 70
  ordered : height c.i ≤ height c.j
  lower : realOf (height c.i) ∈ Set.Icc (0.265 : ℝ) 0.325
  bounds : c.h.value z ∈ Set.Icc (liftCoord c.lo) (liftCoord c.hi)
  eq : c.v z = max (realOf (height c.i)) (min (realOf (height c.j)) (c.h.value z))

lemma Clip.valid {g : Jet} {i j : ℕ} {z : Seven ℝ} (hz : UnitOffsets z)
    (hc : (mkRange g i j).accept = true) : (mkRange g i j).Valid z := by
  simp only [accept, mkRange, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq,
    Nat.beq_eq, Nat.add_eq, Nat.sub_eq] at hc
  obtain ⟨⟨⟨⟨h0, hi⟩, hj⟩, ho⟩, hu⟩ := hc
  have h0' := g.raw_bounds hz h0
  have hlim : g.value z ∈ Set.Icc (liftCoord (g.c-g.spread)) (liftCoord (g.c+g.spread)) := by
    simp only [Jet.value, Jet.eval, liftCoord, Nat.cast_one, mul_one, Set.mem_Icc,
      div_le_div_iff_of_pos_right den_pos, sub_le_sub_iff_right]
    exact h0'
  refine ⟨by change i < 70; omega, by change j < 70; omega, ho, ⟨(height_ok (by
    change i < 70; omega)).1, ?_⟩, hlim, ?_⟩
  · change realOf (height i) ≤ 0.325
    have h : height i ≤ 975 * tick := by
      simp only [height, Nat.beq_eq, ite_eq_right (by omega : i ≠ 69), Nat.mul_eq, Nat.add_eq,
        tick]
      omega
    apply (realOf_le.2 h).trans
    norm_num [realOf, tick, den]
  · change max (realOf (height i)) (min ((1:ℝ)/3) (g.value z)) =
      max (realOf (height i)) (min (realOf (height j)) (g.value z))
    rcases hu with rfl | hu
    · rw [show realOf (height 69) = 1 / 3 by norm_num [realOf, height, tick, den, Nat.beq_eq]]
    · have hx : g.value z ≤ realOf (height j) := by
        rw [← liftCoord_add]
        exact hlim.2.trans (liftCoord_le.2 hu)
      have hx' := hx.trans (height_ok (by omega : j < 70)).2
      rw [min_eq_right hx', min_eq_right hx]

lemma Clip.Valid.mem {c : Clip} {z : Seven ℝ} (hc : c.Valid z) :
    c.v z ∈ Set.Icc (0.265 : ℝ) (1/3) :=
  ⟨hc.lower.1.trans (le_max_left _ _), max_le (height_ok hc.il).2 (min_le_left _ _)⟩

lemma Blend.root_bound (t : Blend) {a r : ℕ} (h : t.root a r = true) :
    0 < r ∧ scaleRoot r ^ a ≤ t.power := by
  simp only [root, Bool.and_eq_true, Nat.ble_eq, Nat.pow_eq, Nat.mul_eq] at h
  refine ⟨h.1, ?_⟩
  have hs : 0 < (rootScale:ℝ) := by norm_num [rootScale]
  rw [scaleRoot, div_pow, div_le_iff₀ (pow_pos hs a)]
  exact_mod_cast h.2

private lemma endpoint (t : Blend) {a k m n r data : ℕ} (ha : 1 < a) (hr : 0 < r)
    {c : Clip} {z : Seven ℝ} (hq : (m:ℝ)/n = (a:ℝ)/k)
    (hl : RatioBound a k (realOf (height c.i)) (realOf (pick data c.i)))
    (hu : RatioBound a k (realOf (height c.j)) (realOf (pick data c.j)))
    (hc : projected t c r m n data z) :
    atEnd a ((m:ℝ)/n) t.mass (t.power / scaleRoot r) (c.h.value z)
      (liftCoord c.lo) (liftCoord c.hi) (realOf (height c.i)) (realOf (height c.j))
      (t.score z) := by
  have hb := div_nonneg (Nat.cast_nonneg (α := ℝ) t.power) (scaleRoot_pos hr).le
  refine ⟨_, _, ?_, ?_, hc⟩
  · unfold estimate
    rw [hq]
    exact hl.support ha _ _ hb
  · unfold estimate
    rw [hq]
    exact hu.support ha _ _ hb

def Minorants (g : Rows Jet) (z : Seven ℝ) (t : Fin 28 → ℝ) : Prop :=
  ∀ i, (g.emit i).value z ≤ t i

set_option maxHeartbeats 1200000 in
theorem test_band_sound (hM430 : M430) (hM431 : M431) {w : Band} (hw : w.good = true)
    {X : Points 8} {t : Fin 28 → ℝ} (ht : matching X t)
    {z : Seven ℝ} (hz : UnitOffsets z) {g : Rows Jet} (hg : Minorants g z t)
    {c : Clip} (hc : c.Valid z) {p : Rows ℕ} {r : ℕ} (h : testBand w p r g c = true)
    (k : ℕ) (hak : w.a ≤ k) (hkb : w.b = 0 ∨ k ≤ w.b) :
    shiftSum (antiprism (c.v z)) k ≤ shiftSum X k := by
  let e := Blend.make w.a p g
  obtain ⟨ha, hl₁, hl₂⟩ := Band.row hw hc.il
  obtain ⟨_, hu₁, hu₂⟩ := Band.row hw hc.iu
  have ha' : 1 < w.a := by omega
  have ha0 : (0:ℝ) < w.a := by exact_mod_cast (by omega : 0 < w.a)
  have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have haq : (w.a:ℝ)/k ≤ 1 := by
    rw [div_le_iff₀ hk0, one_mul]
    exact_mod_cast hak
  simp only [testBand, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨hr, hp⟩, hq⟩ := h
  obtain ⟨hr', hrb⟩ := Blend.root_bound e hr
  have hs := scaleRoot_pos hr'
  have hb := div_nonneg (Nat.cast_nonneg (α := ℝ) e.power) hs.le
  have h₁ : atEnd w.a 1 e.mass (e.power / scaleRoot r) (c.h.value z)
      (liftCoord c.lo) (liftCoord c.hi) (realOf (height c.i)) (realOf (height c.j))
      (e.score z) := by
    simpa only [Nat.cast_one, div_one] using
      endpoint e ha' hr' (m := 1) (n := 1) (by simp [ha0.ne']) hl₁ hu₁
        (project_sound e c hz hr' (by decide) le_rfl hc.ordered hp)
  have h₂ : atEnd w.a ((w.a:ℝ)/w.b) e.mass (e.power / scaleRoot r) (c.h.value z)
      (liftCoord c.lo) (liftCoord c.hi) (realOf (height c.i)) (realOf (height c.j))
      (e.score z) := by
    rcases hq with he | he
    · rwa [← he, div_self ha0.ne']
    by_cases hz' : w.b = 0
    · rw [ite_eq_left hz'] at he
      have hh := endpoint e ha' hr' (m := 0) (n := 1) (data := 0)
        (by simp [hz']) (Or.inl hz') (Or.inl hz')
        (project_sound e c hz hr' (by decide) (by decide) hc.ordered he)
      simpa only [hz', Nat.cast_zero, Nat.cast_one, zero_div, div_zero] using hh
    · rw [ite_eq_right hz'] at he
      have hab : w.a ≤ w.b := hak.trans (hkb.resolve_left hz')
      exact endpoint e ha' hr' rfl hl₂ hu₂
        (project_sound e c hz hr' (by omega) hab hc.ordered he)
  have hrk : (w.a:ℝ)/w.b ≤ (w.a:ℝ)/k := by
    rcases hkb with hz' | hkb
    · rw [hz', Nat.cast_zero, div_zero]
      positivity
    exact div_le_div_of_nonneg_left ha0.le hk0 (by exact_mod_cast hkb)
  refine power_comparison hM430 ht ha' hak hc.mem (fun i => (p.emit i:ℝ))
    (fun i => Nat.cast_nonneg _) hs hrb (Blend.power_sum ha' p g)
    (Blend.mass_sum p g) ?_
  have hsup := support_band hM431 ha' hb hc.bounds hc.lower.1 (height_ok hc.iu).2
    (realOf_le.2 hc.ordered) (by positivity) hrk haq h₁ h₂
  rw [hc.eq]
  apply hsup.trans
  unfold e
  rw [← Blend.weighted_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg i) (by positivity)

end
end Sphere.Proofs.M729Work
