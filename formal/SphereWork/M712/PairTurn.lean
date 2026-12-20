import SphereWork.M712.Angular
import SphereWork.M712.Edges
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

namespace Sphere.M712Bridge
open Sphere.Tasks
open Filter
open scoped RealInnerProductSpace Topology

set_option maxHeartbeats 1600000

namespace PairTurn
open Angular
-- Normalized variation and energy derivative adapted from SphereProofs/M713.

private lemma inner3 (x y : E) : ⟪x,y⟫ = x 0*y 0+x 1*y 1+x 2*y 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp [RCLike.inner_apply,conj_trivial,mul_comm]

private lemma xyz_eta (p : E) : xyz (p 0) (p 1) (p 2) = p := by
  ext i
  fin_cases i <;> rfl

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

private lemma flipXYZ (x y z : ℝ) : flipZ (xyz x y z) = xyz x y (-z) := by
  unfold flipZ reflection
  rw [dotN]
  ext i
  fin_cases i <;> simp [mirrorNormal,xyz]; ring

private noncomputable def chord (X W : Points 7) (t : ℝ) (i : Fin 7) :=
  X i + t • W i
private noncomputable def path (X W : Points 7) (t : ℝ) (i : Fin 7) :=
  ‖chord X W t i‖⁻¹ • chord X W t i
private noncomputable def speed (X W : Points 7) (i : Fin 7) :=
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
    exact (force_data hf).1 _ (edgeValid hc (Finset.mem_filter.mp hj).2)
  have hr : ∀ᶠ t in 𝓝 (0:ℝ), g t ∈ Set.Ici (-1) := by
    filter_upwards [admissible hc hp hw] with t ht
    have h := abs_real_inner_le_norm (path X W t i) (path X W t j)
    rw [ht.1.2 i,ht.1.2 j,one_mul] at h
    exact (abs_le.mp h).1
  exact hd.comp_hasDerivAt 0 hg hr

private lemma criticalVariation {f : ℝ → ℝ} {X W : Points 7}
    (hf : ShiftSeries f) (hc : Configuration X) (hp : pairedCritical f X)
    (hw : ∀ σ, Paired X mirrorNormal σ → Paired W mirrorNormal σ) :
    (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), rowForce f X W i j) = 0 := by
  obtain ⟨σ,he,hs⟩ := hp
  have hd : DifferentiableAt ℝ (path X W) 0 :=
    differentiableAt_pi.mpr fun i => (pathDeriv hc W i).differentiableAt
  exact (pathEnergy hf hc he (hw σ he)).unique
    (hs (path X W) (startPath hc W) hd (admissible hc he (hw σ he)))

private lemma xyzDot (a b c x y z : ℝ) :
    ⟪xyz a b c,xyz x y z⟫ = a*x+b*y+c*z := inner3 _ _

private noncomputable def turnPair (a h : ℝ) : Points 7 :=
  ![xyz 0 0 0, xyz h a 0, xyz h a 0, xyz 0 0 0, xyz 0 0 0, xyz 0 0 0, xyz 0 0 0]

variable (a b m h k d : ℝ)
local notation "Y" => oneFixed a b m h k d

private theorem turnPaired (hc : Configuration Y) {σ : Equiv.Perm (Fin 7)}
    (hp : Paired Y mirrorNormal σ) : Paired (turnPair a h) mirrorNormal σ := by
  let e : Fin 7 → Fin 7 := ![0,2,1,4,3,6,5]
  have he (i : Fin 7) : σ i = e i := by
    apply hc.1
    rw [← hp]
    change flipZ (Y i) = _
    fin_cases i <;> simp [e,oneFixed,pairPoint,pairBack,flipXYZ]
  intro i
  rw [he]
  change flipZ _=_
  fin_cases i <;> simp [e,turnPair,flipXYZ]

private theorem speedTurn : speed Y (turnPair a h) = turnPair a h := by
  funext i
  have hz : ⟪Y i,turnPair a h i⟫ = 0 := by
    fin_cases i <;> simp [oneFixed,pairPoint,pairBack,turnPair,xyzDot] <;> ring
  rw [speed,hz,zero_smul,sub_zero]

theorem balance {f : ℝ → ℝ} (hf : ShiftSeries f) (hc : Configuration Y)
    (hp : pairedCritical f Y) :
    h * force f (-a) +
    (h*b-a*k)*(force f (edges Y 6)+force f (edges Y 9)+force f (edges Y 7)+force f (edges Y 10)) +
    (a*m+h*d)*(force f (edges Y 6)-force f (edges Y 7)+ (force f (edges Y 9)-force f (edges Y 10))) = 0 := by
  have H := criticalVariation hf hc hp (W := turnPair a h) (fun _ => turnPaired a b m h k d hc)
  norm_num [Finset.sum_filter,Fin.sum_univ_succ,Fin.succ] at H
  simp only [rowForce,speedTurn] at H
  simp [edgeD,oneFixed,pairPoint,pairBack,turnPair,xyzDot,edges] at H ⊢
  linear_combination H/2

theorem exclude_last {f : ℝ → ℝ} (hf : ShiftSeries f) (hs : sortedSeven a b m h k d)
    (hp : pairedCritical f Y) (hu : 0 < h*b-a*k) (hv : 0 < a*m+h*d)
    (hP : edges Y 7 < edges Y 6) (hN : edges Y 10 < edges Y 9) : False := by
  obtain ⟨_,pos,mono,_⟩ := force_data hf
  have ha : valid (-a) := by
    have hh := edgeValid hs.1 (by decide : (0 : Fin 7) < 1)
    simpa [oneFixed,pairPoint,xyzDot] using hh
  have p : valid (edges Y 6) := edgeValid hs.1 (by decide : (1 : Fin 7) < 3)
  have q : valid (edges Y 7) := edgeValid hs.1 (by decide : (1 : Fin 7) < 5)
  have r : valid (edges Y 9) := edgeValid hs.1 (by decide : (1 : Fin 7) < 4)
  have t : valid (edges Y 10) := edgeValid hs.1 (by decide : (1 : Fin 7) < 6)
  have eq := balance a b m h k d hf hs.1 hp
  exact (ne_of_gt (add_pos (add_pos_of_nonneg_of_pos (mul_nonneg hs.2.1 (pos _ ha).le)
    (mul_pos hu (add_pos (add_pos (add_pos (pos _ p) (pos _ r)) (pos _ q)) (pos _ t))))
    (mul_pos hv (add_pos (sub_pos.mpr (mono _ _ q p hP)) (sub_pos.mpr (mono _ _ t r hN)))))) eq

end PairTurn
end Sphere.M712Bridge
