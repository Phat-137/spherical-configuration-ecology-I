import SphereTasks.Part7
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace Sphere.M712Bridge
open Sphere.Tasks
open Filter
open scoped RealInnerProductSpace BigOperators Topology

-- Analytic derivative lemmas from SphereProofs/M711, kept independent of submissions.
namespace Angular

private abbrev valid (x : ℝ) := -1 ≤ x ∧ x < 1
private abbrev positiveTail (c : ℕ → ℝ) := ∀ n, 0 < n → 0 ≤ c n
private abbrev expands (c : ℕ → ℝ) (f : ℝ → ℝ) :=
  ∀ x : ℝ, -1 ≤ x → x < 1 → HasSum (fun n => c n * (1+x)^n) (f x)

private noncomputable def term (c : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  (c n * n) * (1+x)^(n-1)

private lemma coefficient {c : ℕ → ℝ} (hc : positiveTail c) (n : ℕ) :
    0 ≤ c n * n := by
  by_cases h : n = 0
  · simp [h]
  · exact mul_nonneg (hc n (Nat.pos_of_ne_zero h)) (Nat.cast_nonneg _)

private lemma term_pos {c : ℕ → ℝ} (hc : positiveTail c) (n : ℕ) {x : ℝ} (hx : -1 ≤ x) :
    0 ≤ term c n x := mul_nonneg (coefficient hc _) (pow_nonneg (by linarith) _)

private lemma monomial_slope {c : ℕ → ℝ} (hc : positiveTail c) (n : ℕ)
    {x y : ℝ} (hx : -1 ≤ x) (hxy : x < y) :
    term c n x * (y-x) ≤ c n * (1+y)^n - c n * (1+x)^n ∧
    c n * (1+y)^n - c n * (1+x)^n ≤ term c n y * (y-x) := by
  by_cases hn : n = 0
  · simp [term, hn]
  have hcn := hc n (Nat.pos_of_ne_zero hn)
  have hx' : 1+x ∈ Set.Ici (0 : ℝ) := by change 0 ≤ 1+x; linarith
  have hy' : 1+y ∈ Set.Ici (0 : ℝ) := by change 0 ≤ 1+y; linarith
  have hl := (convexOn_pow n).le_slope_of_hasDerivAt hx' hy' (by linarith)
    (hasDerivAt_pow _ _)
  have hr := (convexOn_pow n).slope_le_of_hasDerivAt hx' hy' (by linarith)
    (hasDerivAt_pow _ _)
  rw [slope_def_field, add_sub_add_left_eq_sub] at hl hr
  have hl' := mul_le_mul_of_nonneg_left ((le_div_iff₀ (sub_pos.mpr hxy)).mp hl) hcn
  have hr' := mul_le_mul_of_nonneg_left ((div_le_iff₀ (sub_pos.mpr hxy)).mp hr) hcn
  unfold term
  constructor <;> linarith only [hl',hr']

-- A secant ending at R bounds the differentiated series uniformly below r < R.
private lemma uniform_bound {c : ℕ → ℝ} {f : ℝ → ℝ} (hc : positiveTail c) (hs : expands c f)
    {r : ℝ} (hr : valid r) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n x, x ∈ Set.Icc (-1 : ℝ) r → ‖term c n x‖ ≤ u n := by
  obtain ⟨R,hR,hR'⟩ := exists_between hr.2
  have hsR := hs R (hr.1.trans hR.le) hR'
  refine ⟨_, hsR.summable.abs.div_const (R-r), ?_⟩
  intro n x hx
  rw [Real.norm_of_nonneg (term_pos hc n hx.1)]
  apply (le_div_iff₀ (sub_pos.mpr hR)).2
  by_cases hn : n = 0
  · simp [hn, term]
  · have hp := hc n (Nat.pos_of_ne_zero hn)
    calc
      _ ≤ term c n x * (R-x) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hx.2 _) (term_pos hc _ hx.1)
      _ ≤ c n * (1+R)^n - c n * (1+x)^n := (monomial_slope hc n hx.1 (hx.2.trans_lt hR)).1
      _ ≤ c n * (1+R)^n := sub_le_self _ (mul_nonneg hp (pow_nonneg (by linarith [hx.1]) _))
      _ ≤ _ := le_abs_self _

private noncomputable def series (c : ℕ → ℝ) (x : ℝ) := ∑' n, term c n x

private lemma series_sum {c : ℕ → ℝ} {f : ℝ → ℝ} (hc : positiveTail c) (hs : expands c f)
    {x : ℝ} (hx : valid x) : HasSum (fun n => term c n x) (series c x) := by
  obtain ⟨_,hu,hb⟩ := uniform_bound hc hs hx
  exact (Summable.of_norm_bounded hu fun n => hb n x ⟨hx.1,le_rfl⟩).hasSum

private lemma series_slope {c : ℕ → ℝ} {f : ℝ → ℝ} (hc : positiveTail c) (hs : expands c f)
    {x y : ℝ} (hx : valid x) (hy : valid y) (hxy : x < y) :
    series c x ≤ slope f x y ∧ slope f x y ≤ series c y := by
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy), div_le_iff₀ (sub_pos.mpr hxy)]
  have hsub := (hs y hy.1 hy.2).sub (hs x hx.1 hx.2)
  exact ⟨hasSum_le (fun n => (monomial_slope hc n hx.1 hxy).1)
      ((series_sum hc hs hx).mul_right (y-x)) hsub,
    hasSum_le (fun n => (monomial_slope hc n hx.1 hxy).2)
      hsub ((series_sum hc hs hy).mul_right (y-x))⟩

private lemma right_derivative {c : ℕ → ℝ} {f : ℝ → ℝ}
    (hc : positiveTail c) (hs : expands c f) {x : ℝ} (hx : valid x) :
    HasDerivWithinAt f (series c x) (Set.Ici (-1)) x := by
  obtain ⟨r,hxr,hr⟩ := exists_between hx.2
  obtain ⟨_,hu,hb⟩ := uniform_bound hc hs ⟨hx.1.trans hxr.le,hr⟩
  have hcont : ContinuousOn (series c) (Set.Icc (-1) r) := by
    apply continuousOn_tsum _ hu hb
    intro n
    exact (continuous_const.mul ((continuous_const.add continuous_id).pow _)).continuousOn
  let L := 𝓝[Set.Ici (-1) \ {x}] x
  have hint : ∀ᶠ y in L, y ∈ Set.Icc (-1 : ℝ) r ∧ y ≠ x := by
    unfold L
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hxr)] with y hy hy'
    exact ⟨⟨hy.1, le_of_lt hy'⟩,hy.2⟩
  have ht : Tendsto (series c) L (𝓝 (series c x)) :=
    (hcont x ⟨hx.1,hxr.le⟩).mono_left (nhdsWithin_le_of_mem (hint.mono fun _ h => h.1))
  have hslope : ∀ᶠ y in L, min (series c y) (series c x) ≤ slope f x y ∧
      slope f x y ≤ max (series c y) (series c x) := by
    filter_upwards [hint] with y h
    have hy : valid y := ⟨h.1.1,h.1.2.trans_lt hr⟩
    rcases h.2.lt_or_gt with hl | hg
    · have hh := series_slope hc hs hy hx hl
      rw [slope_comm]
      exact ⟨min_le_of_left_le hh.1, le_max_of_le_right hh.2⟩
    · have hh := series_slope hc hs hx hy hg
      exact ⟨min_le_of_right_le hh.1, le_max_of_le_left hh.2⟩
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  have hmin := ht.min (tendsto_const_nhds (x := series c x))
  have hmax := ht.max (tendsto_const_nhds (x := series c x))
  rw [min_self] at hmin
  rw [max_self] at hmax
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax
    (hslope.mono fun _ h => h.1) (hslope.mono fun _ h => h.2)

private noncomputable def force (f : ℝ → ℝ) := derivWithin f (Set.Ici (-1))

private lemma force_data {f : ℝ → ℝ} (hf : ShiftSeries f) :
    (∀ x, valid x → HasDerivWithinAt f (force f x) (Set.Ici (-1)) x) ∧
    (∀ x, valid x → 0 < force f x) ∧
    (∀ x y, valid x → valid y → x < y → force f x < force f y) ∧
    ∀ x y z, valid x → valid y → valid z → x ≤ y → y < z →
      (force f y - force f x)*(z-y) ≤ (force f z - force f y)*(y-x) := by
  obtain ⟨c,h1,h2,h3,h4,hs⟩ := hf
  have hc : positiveTail c := by
    intro n hn
    by_cases h : 4 ≤ n
    · exact h4 _ h
    · interval_cases n
      · exact h1.le
      · exact h2.le
      · exact h3.le
  have he (x : ℝ) (hx : valid x) : force f x = series c x :=
    (right_derivative hc hs hx).derivWithin (uniqueDiffOn_Ici _ _ hx.1)
  have hsum (x : ℝ) (hx : valid x) : HasSum (fun n => term c n x) (force f x) := by
    rw [he x hx]
    exact series_sum hc hs hx
  refine ⟨fun x hx => by rw [he x hx]; exact right_derivative hc hs hx, ?_, ?_, ?_⟩
  · intro x hx
    rw [he x hx]
    exact (series_sum hc hs hx).summable.tsum_pos (fun n => term_pos hc n hx.1) 1
      (by simpa [term] using h1)
  · intro x y hx hy hxy
    refine hasSum_lt (i := 2) ?_ ?_ (hsum x hx) (hsum y hy)
    · intro n
      unfold term
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [hx.1]) (by linarith) _) (coefficient hc _)
    · norm_num [term]
      exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  · intro x y z hx hy hz hxy hyz
    rcases hxy.eq_or_lt with heq | hlt
    · subst y
      simp
    apply hasSum_le _ (((hsum y hy).sub (hsum x hx)).mul_right (z-y))
      (((hsum z hz).sub (hsum y hy)).mul_right (y-x))
    intro n
    have hs' := (convexOn_pow (n-1)).slope_mono_adjacent
      (show 1+x ∈ Set.Ici (0:ℝ) from by change 0 ≤ 1+x; linarith [hx.1])
      (show 1+z ∈ Set.Ici (0:ℝ) from by change 0 ≤ 1+z; linarith [hz.1])
      (show 1+x < 1+y by linarith) (by linarith)
    rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub] at hs'
    have hh := mul_le_mul_of_nonneg_left
      ((div_le_div_iff₀ (sub_pos.mpr hlt) (sub_pos.mpr hyz)).mp hs') (coefficient hc n)
    unfold term
    linarith only [hh]

private noncomputable def equator (t : ℝ) := xyz (Real.cos t) (Real.sin t) 0
private lemma equator_inner (x : E) (t : ℝ) :
    ⟪equator t,x⟫ = Real.cos t * x 0 + Real.sin t * x 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, equator, xyz]
  ring

private lemma valid_proj {X : Points 7} (hc : Configuration X) (hx : X 0 = xyz 1 0 0)
    {i : Fin 7} (hi : i ≠ 0) : valid (X i 0) := by
  have he : ⟪X 0, X i⟫ = X i 0 := by
    rw [hx]
    simpa [equator] using equator_inner (X i) 0
  have h := abs_real_inner_le_norm (X 0) (X i)
  rw [hc.2, hc.2, one_mul, he] at h
  have hn : X i 0 ≠ 1 := by
    rw [← he]
    exact fun hh => hi (hc.1 ((inner_eq_one_iff_of_norm_eq_one (hc.2 0) (hc.2 i)).mp hh)).symm
  exact ⟨(abs_le.mp h).1, lt_of_le_of_ne (abs_le.mp h).2 hn⟩


theorem exclude_five {f : ℝ → ℝ} {a b m h k d : ℝ}
    (bal : M711) (hf : ShiftSeries f) (hs : sortedSeven a b m h k d)
    (hp : pairedCritical f (oneFixed a b m h k d))
    (bad : (-a ≤ b-d ∧ b+d ≤ b-d ∧ h < 2*k) ∨
      (b-d < b+d ∧ k < 0) ∨
      (0 < d ∧ 2*k < h ∧ k*(a+b) < m*d ∧ -a ≤ b-d)) : False := by
  let X := oneFixed a b m h k d
  have hx : X 0 = xyz 1 0 0 := rfl
  have ha : valid (-a) := valid_proj hs.1 hx (by decide : (1 : Fin 7) ≠ 0)
  have hb : valid (b+d) := valid_proj hs.1 hx (by decide : (3 : Fin 7) ≠ 0)
  have hd : valid (b-d) := valid_proj hs.1 hx (by decide : (5 : Fin 7) ≠ 0)
  have he : h*force f (-a) + (m-k)*force f (b+d) - (m+k)*force f (b-d) = 0 :=
    (bal f a b m h k d hf hs.1 hp).1
  obtain ⟨_,pos,strict,_⟩ := force_data hf
  have mono (x y : ℝ) (hx : valid x) (hy : valid y) (h : x ≤ y) :
      force f x ≤ force f y := by
    rcases h.eq_or_lt with rfl|h
    · exact le_rfl
    · exact (strict x y hx hy h).le
  have hk (hdb : b-d < b+d) : 0 ≤ k := by
    by_contra! hn
    have h1 := mul_nonneg hs.2.1 (pos _ ha).le
    have h2 := mul_le_mul_of_nonneg_left (strict _ _ hd hb hdb).le hs.2.2.1
    have h3 := mul_lt_mul_of_pos_right (show m+k < m-k by linarith) (pos _ hd)
    linarith only [he,h1,h2,h3]
  rcases bad with ⟨hu,hv,hw⟩|⟨hdb,hn⟩|⟨hpos,h2,h3,h4⟩
  · have h1 := mul_le_mul_of_nonneg_left (mono _ _ ha hd hu) hs.2.1
    have h2 := mul_le_mul_of_nonneg_left (mono _ _ hb hd hv) hs.2.2.1
    have h3 := mul_lt_mul_of_pos_right hw (pos _ hd)
    linarith only [he,h1,h2,h3]
  · exact (not_lt.mpr (hk hdb)) hn
  · exact (not_lt.mpr ((bal f a b m h k d hf hs.1 hp).2.1 hpos (hk (by linarith)) h2.le h4)) h3

end Angular
end Sphere.M712Bridge
