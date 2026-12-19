-- Analysis from SphereProofs/M713.lean by Runnel Zhang, adapted to the M714 namespace.
import SphereTasks.Part7
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace Sphere.M714Work
open Sphere.Tasks
open Filter
open scoped RealInnerProductSpace Topology

set_option maxHeartbeats 1600000

namespace Variation

lemma inner3 (x y : E) : ⟪x,y⟫ = x 0*y 0+x 1*y 1+x 2*y 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp [RCLike.inner_apply,conj_trivial,mul_comm]

lemma xyz_eta (p : E) : xyz (p 0) (p 1) (p 2) = p := by
  ext i
  fin_cases i <;> rfl

lemma dotN (p : E) : ⟪p,mirrorNormal⟫ = p 2 := by
  rw [inner3]
  change p 0*0+p 1*0+p 2*1=p 2
  ring

lemma normN : ‖mirrorNormal‖ = 1 := by
  have h := dotN mirrorNormal
  rw [real_inner_self_eq_norm_sq] at h
  change ‖mirrorNormal‖^2=1 at h
  nlinarith [norm_nonneg mirrorNormal]

lemma normalize (u : E) (hu : ‖u‖=1) : ∃ Q : O, Q u = mirrorNormal :=
  ⟨(ℝ ∙ (u-mirrorNormal))ᗮ.reflection, Submodule.reflection_sub (hu.trans normN.symm)⟩

noncomputable def flipZ := reflection mirrorNormal

lemma flipXYZ (x y z : ℝ) : flipZ (xyz x y z) = xyz x y (-z) := by
  unfold flipZ reflection
  rw [dotN]
  ext i
  fin_cases i <;> simp [mirrorNormal,xyz]; ring

lemma flipTwice (x : E) : flipZ (flipZ x) = x := by
  rw [← xyz_eta x,flipXYZ,flipXYZ,neg_neg]

lemma flip3 (x : E) : flipZ x 2 = -x 2 := by
  rw [← xyz_eta x,flipXYZ]
  rfl

lemma flipFix (x : E) : flipZ x = x ↔ x 2 = 0 := by
  constructor
  · intro h
    have he := flip3 x
    rw [h] at he
    linarith
  · intro h
    rw [← xyz_eta x,flipXYZ,h,neg_zero]

abbrev valid (x : ℝ) := -1 ≤ x ∧ x < 1
abbrev positiveTail (c : ℕ → ℝ) := ∀ n, 0 < n → 0 ≤ c n
abbrev expands (c : ℕ → ℝ) (f : ℝ → ℝ) :=
  ∀ x : ℝ, -1 ≤ x → x < 1 → HasSum (fun n => c n * (1+x)^n) (f x)

noncomputable def term (c : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  (c n * n) * (1+x)^(n-1)

lemma coefficient {c : ℕ → ℝ} (hc : positiveTail c) (n : ℕ) :
    0 ≤ c n * n := by
  by_cases h : n = 0
  · simp [h]
  · exact mul_nonneg (hc n (Nat.pos_of_ne_zero h)) (Nat.cast_nonneg _)

lemma term_pos {c : ℕ → ℝ} (hc : positiveTail c) (n : ℕ) {x : ℝ} (hx : -1 ≤ x) :
    0 ≤ term c n x := mul_nonneg (coefficient hc _) (pow_nonneg (by linarith) _)

lemma monomial_slope {c : ℕ → ℝ} (hc : positiveTail c) (n : ℕ)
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
lemma uniform_bound {c : ℕ → ℝ} {f : ℝ → ℝ} (hc : positiveTail c) (hs : expands c f)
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

noncomputable def series (c : ℕ → ℝ) (x : ℝ) := ∑' n, term c n x

lemma series_sum {c : ℕ → ℝ} {f : ℝ → ℝ} (hc : positiveTail c) (hs : expands c f)
    {x : ℝ} (hx : valid x) : HasSum (fun n => term c n x) (series c x) := by
  obtain ⟨_,hu,hb⟩ := uniform_bound hc hs hx
  exact (Summable.of_norm_bounded hu fun n => hb n x ⟨hx.1,le_rfl⟩).hasSum

lemma series_slope {c : ℕ → ℝ} {f : ℝ → ℝ} (hc : positiveTail c) (hs : expands c f)
    {x y : ℝ} (hx : valid x) (hy : valid y) (hxy : x < y) :
    series c x ≤ slope f x y ∧ slope f x y ≤ series c y := by
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy), div_le_iff₀ (sub_pos.mpr hxy)]
  have hsub := (hs y hy.1 hy.2).sub (hs x hx.1 hx.2)
  exact ⟨hasSum_le (fun n => (monomial_slope hc n hx.1 hxy).1)
      ((series_sum hc hs hx).mul_right (y-x)) hsub,
    hasSum_le (fun n => (monomial_slope hc n hx.1 hxy).2)
      hsub ((series_sum hc hs hy).mul_right (y-x))⟩

lemma right_derivative {c : ℕ → ℝ} {f : ℝ → ℝ}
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

noncomputable def force (f : ℝ → ℝ) := derivWithin f (Set.Ici (-1))

lemma force_data {f : ℝ → ℝ} (hf : ShiftSeries f) :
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

noncomputable def chord (X W : Points 7) (t : ℝ) (i : Fin 7) :=
  X i + t • W i
noncomputable def path (X W : Points 7) (t : ℝ) (i : Fin 7) :=
  ‖chord X W t i‖⁻¹ • chord X W t i
noncomputable def speed (X W : Points 7) (i : Fin 7) :=
  W i - ⟪X i,W i⟫ • X i

lemma startPath {X : Points 7} (hc : Configuration X) (W : Points 7) :
    path X W 0 = X := by
  funext i
  simp [path,chord,hc.2]

lemma chordDeriv (X W : Points 7) (i : Fin 7) :
    HasDerivAt (fun t => chord X W t i) (W i) 0 := by
  simpa [chord,Pi.smul_def] using
    (((hasDerivAt_id' (0:ℝ)).fun_smul (hasDerivAt_const _ (W i))).const_add (X i))

lemma pathDeriv {X : Points 7} (hc : Configuration X) (W : Points 7) (i : Fin 7) :
    HasDerivAt (fun t => path X W t i) (speed X W i) 0 := by
  have hd := chordDeriv X W i
  have hnorm : HasDerivAt (fun t => ‖chord X W t i‖) ⟪X i,W i⟫ 0 := by
    have hs := hd.norm_sq.sqrt (by simp [chord,hc.2])
    simpa [Real.sqrt_sq (norm_nonneg _),chord, hc.2] using hs
  have hi : HasDerivAt (fun t => ‖chord X W t i‖⁻¹) (-⟪X i,W i⟫) 0 := by
    apply (hnorm.inv (by simp [chord,hc.2])).congr_deriv
    simp [chord,hc.2]
  simpa [chord,path,speed,sub_eq_add_neg,hc.2] using hi.fun_smul hd

lemma flipNorm (p : E) : ‖flipZ p‖=‖p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  unfold flipZ reflection
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,normN,mul_one,Real.norm_eq_abs,sq_abs]
  ring

lemma admissible {X W : Points 7} {σ : Equiv.Perm (Fin 7)}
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

lemma edgeValid {X : Points 7} (hc : Configuration X)
    {i j : Fin 7} (h : i < j) : valid ⟪X i,X j⟫ := by
  have he := abs_real_inner_le_norm (X i) (X j)
  rw [hc.2 i,hc.2 j,one_mul] at he
  have hn : ⟪X i,X j⟫ ≠ 1 := fun e =>
    h.ne (hc.1 ((inner_eq_one_iff_of_norm_eq_one (hc.2 i) (hc.2 j)).mp e))
  exact ⟨(abs_le.mp he).1,lt_of_le_of_ne (abs_le.mp he).2 hn⟩

noncomputable def rowForce (f : ℝ → ℝ) (X W : Points 7) (i j : Fin 7) :=
  force f ⟪X i,X j⟫ * edgeD X (speed X W) i j

lemma pathEnergy {X W : Points 7} {σ : Equiv.Perm (Fin 7)}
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
    exact (force_data hf).1 _ (edgeValid hc (Finset.mem_filter.mp hj).2)
  have hr : ∀ᶠ t in 𝓝 (0:ℝ), g t ∈ Set.Ici (-1) := by
    filter_upwards [admissible hc hp hw] with t ht
    have h := abs_real_inner_le_norm (path X W t i) (path X W t j)
    rw [ht.1.2 i,ht.1.2 j,one_mul] at h
    exact (abs_le.mp h).1
  exact hd.comp_hasDerivAt 0 hg hr

lemma criticalVariation {f : ℝ → ℝ} {X W : Points 7}
    (hf : ShiftSeries f) (hc : Configuration X) (hp : pairedCritical f X)
    (hw : ∀ σ, Paired X mirrorNormal σ → Paired W mirrorNormal σ) :
    (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), rowForce f X W i j) = 0 := by
  obtain ⟨σ,he,hs⟩ := hp
  have hd : DifferentiableAt ℝ (path X W) 0 :=
    differentiableAt_pi.mpr fun i => (pathDeriv hc W i).differentiableAt
  exact (pathEnergy hf hc he (hw σ he)).unique
    (hs (path X W) (startPath hc W) hd (admissible hc he (hw σ he)))

-- Upper representatives of the three pairs are (-a,h,r), (x,y,u), (w,-z,v).
structure Frame where
  a : ℝ
  h : ℝ
  x : ℝ
  y : ℝ
  w : ℝ
  z : ℝ
  r : ℝ
  u : ℝ
  v : ℝ

noncomputable def Frame.pts (s : Frame) : Points 7 :=
  ![xyz 1 0 0, xyz (-s.a) s.h s.r,xyz (-s.a) s.h (-s.r),
    xyz s.x s.y s.u,xyz s.x s.y (-s.u), xyz s.w (-s.z) s.v,xyz s.w (-s.z) (-s.v)]

noncomputable def Frame.Ym (s : Frame) := 1-2*s.u^2
noncomputable def Frame.Yp (s : Frame) := 1-2*s.v^2
noncomputable def Frame.Z (s : Frame) := s.x*s.w-s.y*s.z+s.u*s.v
noncomputable def Frame.D (s : Frame) := s.x*s.w-s.y*s.z-s.u*s.v
noncomputable def Frame.Pp (s : Frame) := -s.a*s.x+s.h*s.y+s.r*s.u
noncomputable def Frame.Np (s : Frame) := -s.a*s.x+s.h*s.y-s.r*s.u
noncomputable def Frame.Pm (s : Frame) := -s.a*s.w-s.h*s.z+s.r*s.v
noncomputable def Frame.Nm (s : Frame) := -s.a*s.w-s.h*s.z-s.r*s.v

noncomputable def Frame.Up (s : Frame) (g : ℝ → ℝ) := g s.Pp + g s.Np
noncomputable def Frame.Um (s : Frame) (g : ℝ → ℝ) := g s.Pm + g s.Nm
noncomputable def Frame.U0 (s : Frame) (g : ℝ → ℝ) := g s.Z + g s.D
noncomputable def Frame.Vp (s : Frame) (g : ℝ → ℝ) := g s.Pp - g s.Np
noncomputable def Frame.Vm (s : Frame) (g : ℝ → ℝ) := g s.Pm - g s.Nm
noncomputable def Frame.V0 (s : Frame) (g : ℝ → ℝ) := g s.Z - g s.D

structure Unit (s : Frame) : Prop where
  r2 : s.a^2+s.h^2+s.r^2=1
  u2 : s.x^2+s.y^2+s.u^2=1
  v2 : s.w^2+s.z^2+s.v^2=1

structure Law (g : ℝ → ℝ) : Prop where
  pos : ∀ x, valid x → 0 < g x
  mono : ∀ x y, valid x → valid y → x < y → g x < g y
  sec : ∀ x y z, valid x → valid y → valid z → x ≤ y → y < z →
      (g y - g x)*(z-y) ≤ (g z - g y)*(y-x)

structure Valid (s : Frame) : Prop where
  a : valid (-s.a)
  x : valid s.x
  w : valid s.w
  Ym : valid s.Ym
  Yp : valid s.Yp
  Z : valid s.Z
  D : valid s.D
  Pp : valid s.Pp
  Np : valid s.Np
  Pm : valid s.Pm
  Nm : valid s.Nm

noncomputable def raw (dx dy du dw dz dv : ℝ) : Points 7 :=
  ![xyz 0 0 0,xyz 0 0 0,xyz 0 0 0,
    xyz dx dy du,xyz dx dy (-du),xyz dw (-dz) dv,xyz dw (-dz) (-dv)]

noncomputable def Frame.total (s : Frame) (g : ℝ → ℝ) (dx dy du dw dz dv : ℝ) :=
  g s.x * dx + g s.w * dw + (-s.a*dx+s.h*dy)*s.Up g + s.r*du*s.Vp g +
    (-s.a*dw-s.h*dz)*s.Um g + s.r*dv*s.Vm g +
    (s.w*dx+s.x*dw-s.z*dy-s.y*dz)*s.U0 g + (s.v*du+s.u*dv)*s.V0 g -
    2*(s.u*du*g s.Ym + s.v*dv*g s.Yp)

def Stationary (s : Frame) (g : ℝ → ℝ) : Prop :=
  ∀ dx dy du dw dz dv : ℝ, s.x*dx+s.y*dy+s.u*du=0 → s.w*dw+s.z*dz+s.v*dv=0 →
    s.total g dx dy du dw dz dv = 0

lemma xyzDot (a b c x y z : ℝ) :
    ⟪xyz a b c,xyz x y z⟫ = a*x+b*y+c*z := inner3 _ _

lemma unitOf {s : Frame} (hc : Configuration s.pts) : Unit s := by
  have h (i : Fin 7) : ⟪s.pts i,s.pts i⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq,hc.2 i,one_pow]
  have hr := h 1
  have hu := h 3
  have hv := h 5
  change ⟪xyz (-s.a) s.h s.r,xyz (-s.a) s.h s.r⟫ = 1 at hr
  change ⟪xyz s.x s.y s.u,xyz s.x s.y s.u⟫ = 1 at hu
  change ⟪xyz s.w (-s.z) s.v,xyz s.w (-s.z) s.v⟫ = 1 at hv
  rw [xyzDot] at hr hu hv
  constructor <;> linarith

lemma pairedRaw {s : Frame} (hc : Configuration s.pts)
    {σ : Equiv.Perm (Fin 7)} (hp : Paired s.pts mirrorNormal σ)
    (dx dy du dw dz dv : ℝ) : Paired (raw dx dy du dw dz dv) mirrorNormal σ := by
  let e : Fin 7 → Fin 7 := ![0,2,1,4,3,6,5]
  have he (i : Fin 7) : σ i = e i := by
    apply hc.1
    rw [← hp]
    change flipZ (s.pts i) = _
    fin_cases i <;> simp [e,Frame.pts,flipXYZ]
  intro i
  rw [he]
  change flipZ _=_
  fin_cases i <;> simp [e,raw,flipXYZ]

lemma rawSpeed {s : Frame} {dx dy du dw dz dv : ℝ}
    (h1 : s.x*dx+s.y*dy+s.u*du=0) (h2 : s.w*dw+s.z*dz+s.v*dv=0) :
    speed s.pts (raw dx dy du dw dz dv) = raw dx dy du dw dz dv := by
  funext i
  have hz : ⟪s.pts i,raw dx dy du dw dz dv i⟫=0 := by
    fin_cases i <;> simp [Frame.pts,raw,xyzDot] <;> linarith
  rw [speed,hz,zero_smul,sub_zero]

structure Table (s : Frame) : Prop where
  h01 : ⟪s.pts 0,s.pts 1⟫=-s.a
  h02 : ⟪s.pts 0,s.pts 2⟫=-s.a
  h03 : ⟪s.pts 0,s.pts 3⟫=s.x
  h04 : ⟪s.pts 0,s.pts 4⟫=s.x
  h05 : ⟪s.pts 0,s.pts 5⟫=s.w
  h06 : ⟪s.pts 0,s.pts 6⟫=s.w
  h12 : ⟪s.pts 1,s.pts 2⟫=1-2*s.r^2
  h34 : ⟪s.pts 3,s.pts 4⟫=s.Ym
  h56 : ⟪s.pts 5,s.pts 6⟫=s.Yp
  h13 : ⟪s.pts 1,s.pts 3⟫=s.Pp
  h24 : ⟪s.pts 2,s.pts 4⟫=s.Pp
  h14 : ⟪s.pts 1,s.pts 4⟫=s.Np
  h23 : ⟪s.pts 2,s.pts 3⟫=s.Np
  h15 : ⟪s.pts 1,s.pts 5⟫=s.Pm
  h26 : ⟪s.pts 2,s.pts 6⟫=s.Pm
  h16 : ⟪s.pts 1,s.pts 6⟫=s.Nm
  h25 : ⟪s.pts 2,s.pts 5⟫=s.Nm
  h35 : ⟪s.pts 3,s.pts 5⟫=s.Z
  h46 : ⟪s.pts 4,s.pts 6⟫=s.Z
  h36 : ⟪s.pts 3,s.pts 6⟫=s.D
  h45 : ⟪s.pts 4,s.pts 5⟫=s.D

lemma makeTable {s : Frame} (h : Unit s) : Table s := by
  obtain ⟨hr,hu,hv⟩ := h
  constructor <;> simp [Frame.pts,xyzDot,Frame.Pp,Frame.Pm,Frame.Np,Frame.Nm,
    Frame.Ym,Frame.Yp,Frame.Z,Frame.D] <;> linarith

lemma makeValid {s : Frame} (hc : Configuration s.pts) (T : Table s) : Valid s := by
  constructor
  · rw [← T.h01]; exact edgeValid hc (by decide)
  · rw [← T.h03]; exact edgeValid hc (by decide)
  · rw [← T.h05]; exact edgeValid hc (by decide)
  · rw [← T.h34]; exact edgeValid hc (by decide)
  · rw [← T.h56]; exact edgeValid hc (by decide)
  · rw [← T.h35]; exact edgeValid hc (by decide)
  · rw [← T.h36]; exact edgeValid hc (by decide)
  · rw [← T.h13]; exact edgeValid hc (by decide)
  · rw [← T.h14]; exact edgeValid hc (by decide)
  · rw [← T.h15]; exact edgeValid hc (by decide)
  · rw [← T.h16]; exact edgeValid hc (by decide)

lemma pairedSum {s : Frame} {f : ℝ → ℝ} {dx dy du dw dz dv : ℝ}
    (T : Table s) (h1 : s.x*dx+s.y*dy+s.u*du=0) (h2 : s.w*dw+s.z*dz+s.v*dv=0) :
    (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      rowForce f s.pts (raw dx dy du dw dz dv) i j) =
      2 * s.total (force f) dx dy du dw dz dv := by
  norm_num [Finset.sum_filter, Fin.sum_univ_succ, Fin.succ]
  simp only [rowForce,rawSpeed h1 h2,
    T.h01, T.h02, T.h03, T.h04, T.h05, T.h06, T.h12,
    T.h34, T.h56, T.h13, T.h24, T.h14, T.h23, T.h15,
    T.h26, T.h16, T.h25, T.h35, T.h46, T.h36, T.h45]
  simp [edgeD,raw,Frame.pts,xyzDot,Frame.total,Frame.Up,Frame.Um,Frame.U0,Frame.Vp,
    Frame.Vm,Frame.V0]
  linear_combination 2 * force f s.Ym * h1 + 2 * force f s.Yp * h2

lemma stationary {s : Frame} {f : ℝ → ℝ} (hf : ShiftSeries f)
    (hc : Configuration s.pts) (hp : pairedCritical f s.pts) :
    Stationary s (force f) := by
  intro dx dy du dw dz dv h1 h2
  have t := makeTable (unitOf hc)
  have he := criticalVariation hf hc hp (W := raw dx dy du dw dz dv)
    (fun _ h => pairedRaw hc h _ _ _ _ _ _)
  rw [pairedSum t h1 h2] at he
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

lemma Law.weak {g : ℝ → ℝ} (L : Law g) {x y : ℝ}
    (hx : valid x) (hy : valid y) (h : x ≤ y) : g x ≤ g y := by
  rcases h.eq_or_lt with rfl|h'
  · exact le_rfl
  · exact (L.mono _ _ hx hy h').le
structure Balance (s : Frame) (g : ℝ → ℝ) : Prop where
  root : s.h*g (-s.a)+s.y*g s.x-s.z*g s.w=0
  var : Stationary s g

lemma Balance.ang {s : Frame} {g : ℝ → ℝ} (H : Balance s g) :
    s.y * g s.x = (s.a*s.y+s.h*s.x)*s.Up g-(s.y*s.w+s.z*s.x)*s.U0 g ∧
    s.z * g s.w = (s.a*s.z-s.h*s.w)*s.Um g-(s.y*s.w+s.z*s.x)*s.U0 g := by
  have h := H.var (-s.y) s.x 0 0 0 0 (by ring) (by ring)
  have k := H.var 0 0 0 s.z (-s.w) 0 (by ring) (by ring)
  unfold Frame.total at h k
  constructor <;> linarith

noncomputable def chart713 (a b m h k d : ℝ) : Frame :=
  ⟨a,h,b+d,m-k,b-d,m+k,Real.sqrt (1-(-a)^2-h^2),
    Real.sqrt (1-(b+d)^2-(m-k)^2),Real.sqrt (1-(b-d)^2-(-m-k)^2)⟩

lemma shapePts (a b m h k d : ℝ) :
    (chart713 a b m h k d).pts = oneFixed a b m h k d := by
  unfold Frame.pts chart713 oneFixed pairPoint pairBack
  dsimp only
  rw [show -(m+k) = -m-k by ring]
end Variation
end Sphere.M714Work
