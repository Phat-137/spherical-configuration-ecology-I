import SphereWork.M715.Root
import Mathlib.Topology.Algebra.InfiniteSum.Order
-- Adapted from the local normalized variation and endpoint derivative of SphereProofs.M713.
import SphereTasks.Part7
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace Sphere.M715
open Sphere.Tasks
open Filter
open scoped RealInnerProductSpace Topology

set_option maxHeartbeats 1600000

private lemma inner3 (x y : E) : ⟪x,y⟫ = x 0*y 0+x 1*y 1+x 2*y 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp [RCLike.inner_apply,conj_trivial,mul_comm]

private lemma dotN (p : E) : ⟪p,mirrorNormal⟫ = p 2 := by
  rw [inner3]
  change p 0*0+p 1*0+p 2*1=p 2
  ring

private lemma normN : ‖mirrorNormal‖ = 1 := by
  have h := dotN mirrorNormal
  rw [real_inner_self_eq_norm_sq] at h
  change ‖mirrorNormal‖^2=1 at h
  nlinarith [norm_nonneg mirrorNormal]

private noncomputable def flipZ := reflection mirrorNormal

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

private noncomputable def chord (X W : Points 7) (t : ℝ) (i : Fin 7) :=
  X i + t • W i
private noncomputable def path (X W : Points 7) (t : ℝ) (i : Fin 7) :=
  ‖chord X W t i‖⁻¹ • chord X W t i
noncomputable def speed (X W : Points 7) (i : Fin 7) :=
  W i - ⟪X i,W i⟫ • X i

private lemma startPath {X : Points 7} (hc : Configuration X) (W : Points 7) :
    path X W 0 = X := by
  funext i
  simp [path,chord,hc.2]

private lemma chordDeriv (X W : Points 7) (i : Fin 7) :
    HasDerivAt (fun t => chord X W t i) (W i) 0 := by
  simpa [chord,Pi.smul_def] using
    (((hasDerivAt_id' (0:ℝ)).fun_smul (hasDerivAt_const _ (W i))).const_add (X i))

private lemma pathDeriv {X : Points 7} (hc : Configuration X) (W : Points 7) (i : Fin 7) :
    HasDerivAt (fun t => path X W t i) (speed X W i) 0 := by
  have hd := chordDeriv X W i
  have hnorm : HasDerivAt (fun t => ‖chord X W t i‖) ⟪X i,W i⟫ 0 := by
    have hs := hd.norm_sq.sqrt (by simp [chord,hc.2])
    simpa [Real.sqrt_sq (norm_nonneg _),chord, hc.2] using hs
  have hi : HasDerivAt (fun t => ‖chord X W t i‖⁻¹) (-⟪X i,W i⟫) 0 := by
    apply (hnorm.inv (by simp [chord,hc.2])).congr_deriv
    simp [chord,hc.2]
  simpa [chord,path,speed,sub_eq_add_neg,hc.2] using hi.fun_smul hd

private lemma flipNorm (p : E) : ‖flipZ p‖=‖p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  unfold flipZ reflection
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,normN,mul_one,Real.norm_eq_abs,sq_abs]
  ring

private lemma admissible {X W : Points 7} {σ : Equiv.Perm (Fin 7)}
    (hc : Configuration X) (hp : Paired X mirrorNormal σ) (hw : Paired W mirrorNormal σ) :
    ∀ᶠ t in 𝓝 (0:ℝ), Configuration (path X W t) ∧ Paired (path X W t) mirrorNormal σ := by
  have hsep : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i j : Fin 7, i ≠ j → path X W t i ≠ path X W t j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i=j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have hd := (pathDeriv hc W i).continuousAt.sub (pathDeriv hc W j).continuousAt
    have hn : path X W 0 i - path X W 0 j ≠ 0 := by
      rw [startPath hc]
      exact sub_ne_zero.mpr (hc.1.ne hij)
    exact (hd.eventually_ne hn).mono fun t h _ => sub_ne_zero.mp h
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, chord X W t i ≠ 0 := by
    apply eventually_all.mpr
    intro i
    apply (chordDeriv X W i).continuousAt.eventually_ne
    simpa [chord] using (norm_pos_iff.mp (show 0 < ‖X i‖ by rw [hc.2]; norm_num))
  filter_upwards [hsep,hn] with t hs hn
  refine ⟨⟨fun i j e => by_contra fun hne => hs i j hne e,?_⟩,?_⟩
  · intro i
    unfold path
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hn i))]
  · intro i
    have he : flipZ (chord X W t i) = chord X W t (σ i) := by
      unfold chord flipZ
      rw [← hp, ← hw]
      unfold reflection
      rw [inner_add_left,real_inner_smul_left]
      module
    unfold path
    rw [← he,flipNorm]
    unfold flipZ reflection
    rw [real_inner_smul_left]
    module

private lemma edgeValid {X : Points 7} (hc : Configuration X)
    {i j : Fin 7} (h : i < j) : valid ⟪X i,X j⟫ := by
  have he := abs_real_inner_le_norm (X i) (X j)
  rw [hc.2 i,hc.2 j,one_mul] at he
  have hn : ⟪X i,X j⟫ ≠ 1 := fun e =>
    h.ne (hc.1 ((inner_eq_one_iff_of_norm_eq_one (hc.2 i) (hc.2 j)).mp e))
  exact ⟨(abs_le.mp he).1,lt_of_le_of_ne (abs_le.mp he).2 hn⟩

private noncomputable def rowForce (f : ℝ → ℝ) (X W : Points 7) (i j : Fin 7) :=
  force f ⟪X i,X j⟫ * edgeD X (speed X W) i j

private lemma pathEnergy {X W : Points 7} {σ : Equiv.Perm (Fin 7)}
    {f : ℝ → ℝ} (hf : ShiftSeries f)
    (hc : Configuration X) (hp : Paired X mirrorNormal σ) (hw : Paired W mirrorNormal σ) :
    HasDerivAt (fun t => Energy (dot f) (path X W t))
      (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), rowForce f X W i j) 0 := by
  apply HasDerivAt.fun_sum (A := fun i t =>
    ∑ j ∈ Finset.univ.filter (fun j => i < j), f ⟪path X W t i, path X W t j⟫)
  intro i _
  apply HasDerivAt.fun_sum (A := fun j t => f ⟪path X W t i, path X W t j⟫)
  intro j hj
  let g (t : ℝ) := ⟪path X W t i,path X W t j⟫
  have hg : HasDerivAt g (edgeD X (speed X W) i j) 0 := by
    apply ((pathDeriv hc W i).inner ℝ (pathDeriv hc W j)).congr_deriv
    rw [startPath hc]
    exact add_comm _ _
  have h0 : g 0 = ⟪X i,X j⟫ := by unfold g; rw [startPath hc]
  have hd : HasDerivWithinAt f (force f ⟪X i,X j⟫) (Set.Ici (-1)) (g 0) := by
    rw [h0]
    obtain ⟨c,h1,h2,h3,h4,hs⟩ := hf
    have hpos : positiveTail c := by
      intro n hn
      by_cases h : 4 ≤ n
      · exact h4 _ h
      · interval_cases n
        · exact h1.le
        · exact h2.le
        · exact h3.le
    have hx := edgeValid hc (Finset.mem_filter.mp hj).2
    have de := right_derivative hpos hs hx
    unfold force
    rw [de.derivWithin (uniqueDiffOn_Ici _ _ hx.1)]
    exact de
  have hr : ∀ᶠ t in 𝓝 (0:ℝ), g t ∈ Set.Ici (-1) := by
    filter_upwards [admissible hc hp hw] with t ht
    have h := abs_real_inner_le_norm (path X W t i) (path X W t j)
    rw [ht.1.2 i,ht.1.2 j,one_mul] at h
    exact (abs_le.mp h).1
  exact hd.comp_hasDerivAt 0 hg hr


noncomputable def testPower (X W : Points 7) (n : ℕ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
    (1+⟪X i,X j⟫)^n * edgeD X (speed X W) i j

def Direction (X : Points 7) : Prop :=
  ∃ W : Points 7, (∀ σ, Paired X mirrorNormal σ → Paired W mirrorNormal σ) ∧
    (∀ n, 0 ≤ testPower X W n) ∧ 0 < testPower X W 1

theorem wins_of_direction {a b m h k d : ℝ}
    (hcX : Configuration (oneFixed a b m h k d))
    (hd : Direction (oneFixed a b m h k d)) : Wins a b m h k d := by
  intro f hf X σ hp

  obtain ⟨W,hw,hge,hgt⟩ := hd
  have hpW := hw σ hp
  have e := pathEnergy hf hcX hp hpW
  refine ⟨path X W,_,startPath hcX W,differentiableAt_pi.mpr
    (fun i => (pathDeriv hcX W i).differentiableAt),admissible hcX hp hpW,?_,e⟩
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

  have hh : HasSum (fun n : ℕ => (c n * n) * testPower X W (n-1))
      (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), rowForce f X W i j) := by
    simp_rw [testPower,Finset.mul_sum,← mul_assoc]
    apply hasSum_sum
    intro i _
    apply hasSum_sum
    intro j hj
    exact (hsum _ (edgeValid hcX (Finset.mem_filter.mp hj).2)).mul_right _
  rw [← hh.tsum_eq]
  exact hh.summable.tsum_pos (fun n => mul_nonneg (coefficient hc n) (hge _)) 2
    (mul_pos (mul_pos h2 (by norm_num)) hgt)


def Admissible (a b m H R w : ℝ) : Prop :=
  let k := (1-R)*H
  sevenRegion a b m (2*w*k) k (R*H) 0.30 ∧
    0 < H ∧ 0 < R ∧ R < 1 ∧ w < 1 ∧ (a*w+b)*(1-R) < m*R

def LeafDirection (x : Params) : Prop :=
  let k := (1-x 4)*x 3
  Admissible (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) →
    Direction (oneFixed (x 0) (x 1) (x 2) (2*x 5*k) k (x 4*x 3))

theorem assemble_directions {leaf : Set Params → Nat → Prop}
    (validLeaf : ∀ s v, leaf s v → ∀ x ∈ s, LeafDirection x)
    {small large : Tree} (hs : certify leaf (rootSet false) small)
    (hl : certify leaf (rootSet true) large) : Sphere.Tasks.M715 := by
  have sound : ∀ s v, leaf s v → ∀ x ∈ s, Good x := by
    intro s v hv x hx hr hH hR hR' hw hm
    exact wins_of_direction hr.1 (validLeaf s v hv x hx ⟨hr,hH,hR,hR',hw,hm⟩)
  exact assemble (rootGoal_of_certify sound hs) (rootGoal_of_certify sound hl)

end Sphere.M715
