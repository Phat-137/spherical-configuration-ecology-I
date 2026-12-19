import SphereWork.M573.Edges

/-!
Uniform transverse control from the two-row conclusion of M572.

All constraints below are linear in U. Compactness on the unit sphere
makes injectivity quantitative, simultaneously for the three omitted
directions and for all base points Z near the cube. We will use the
midpoint between X and P X for Z, making polarization exact.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter
namespace Sphere.Work.M573
open Sphere.Tasks

def row (Z U : V) (a : A) (j : J) := edgeD Z U (L j) (R a j)
def frameRow (Z U : V) (a b : A) :=
  (∑ i, (Z i a * U i b + U i a * Z i b)) / 8

def test (k : A) (Z U : V) (t : ℝ) : Prop :=
  Centered U ∧ cubeSection U ∧
  (∀ b a, M U b a = 0) ∧
  (∀ i, |⟪Z i,U i⟫| ≤ t) ∧
  (∀ a b, a ≠ b → |frameRow Z U a b| ≤ t) ∧
  (∀ a, a ≠ k → ∀ j, |row Z U a j - row Z U a 0| ≤ t)

private lemma test_closed (k : A) :
    IsClosed {p : (V × ℝ) × V | test k p.1.1 p.2 p.1.2} := by
  simp only [test, Centered, cubeSection, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (isClosed_eq ?_ continuous_const) ?_
  · fun_prop
  refine IsClosed.inter (isClosed_iInter (fun a => isClosed_iInter (fun b =>
    isClosed_eq ?_ ?_))) ?_
  · fun_prop
  · fun_prop
  refine IsClosed.inter (isClosed_iInter (fun b => isClosed_iInter (fun a =>
    isClosed_eq ?_ continuous_const))) ?_
  · unfold M
    fun_prop
  refine IsClosed.inter (isClosed_iInter (fun i => isClosed_le ?_ ?_)) ?_
  · fun_prop
  · fun_prop
  apply IsClosed.inter
  · refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => ?_
    unfold frameRow
    apply isClosed_le <;> fun_prop
  · refine isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_iInter fun j => ?_
    unfold row edgeD
    apply isClosed_le <;> fun_prop

private lemma kernel_zero (h572 : M572) {k : A} {U : V} (h : test k cubeRep U 0) :
    U = 0 := by
  obtain ⟨hu,hs,hm,ht,hf,hr⟩ := h
  have ht' : Tangent cubeRep U := fun i => abs_nonpos_iff.mp (ht i)
  have hf' (a b : A) (hab : a ≠ b) :
      (∑ i, (cubeRep i a * U i b + U i a * cubeRep i b)) = 0 := by
    have hh := abs_nonpos_iff.mp (hf a b hab)
    unfold frameRow at hh
    linarith
  have hr' (a : A) (ha : a ≠ k) (j : J) :
      cubeRow a U j = cubeRow a U 0 := by
    have hh : row cubeRep U a j = row cubeRep U a 0 :=
      sub_eq_zero.mp (abs_nonpos_iff.mp (hr a ha j))
    simpa [cubeRow, row, L, R, idx, flip] using hh
  have hp := h572.2 U k ⟨ht',hu,hs⟩ hr' hf'
  ext i a
  have he (j : J) : cubeSigns (idx (block i) j) a * U (idx (block i) j) a =
      cubeSigns i a * U i a := by
    apply hp
    by_cases hi : i.val < 4
    · simp [idx, block, hi]
    · simp [idx, block, hi]
  have hm' := hm (block i) a
  unfold M at hm'
  simp_rw [he] at hm'
  simp at hm'
  have hsg : cubeSigns i a ≠ 0 := by
    exact fun e => by simpa [e] using sign_sq i a
  simpa [hsg] using hm'

private lemma test_scale {k : A} {Z U : V} {t r : ℝ} (hr : 0 ≤ r) (h : test k Z U t) :
    test k Z (r • U) (r*t) := by
  obtain ⟨hu,hs,hm,ht,hf,he⟩ := h
  have hM (b : B) (a : A) : M (r • U) b a = r * M U b a := by
    unfold M
    simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_left_comm _ r,
      ← Finset.mul_sum]
    ring
  have hF (a b : A) : frameRow Z (r • U) a b = r * frameRow Z U a b := by
    unfold frameRow
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hR (a : A) (j : J) : row Z (r • U) a j = r * row Z U a j := by
    simp only [row, edgeD, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right, mul_add]
  refine ⟨?_,?_,fun b a => by rw [hM, hm, mul_zero],?_,?_,?_⟩
  · unfold Centered
    simp only [Pi.smul_apply, ← Finset.smul_sum, show ∑ i, U i = 0 from hu, smul_zero]
  · intro a b
    simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_left_comm _ r,
      ← Finset.mul_sum]
    rw [hs a b]
  · intro i
    rw [Pi.smul_apply, real_inner_smul_right, abs_mul, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (ht i) hr
  · intro a b hab
    rw [hF, abs_mul, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (hf a b hab) hr
  · intro a ha j
    rw [hR, hR, ← mul_sub, abs_mul, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (he a ha j) hr

def mid (X : V) : V := (1/2:ℝ) • (X + P X)

lemma continuous_M (b : B) (a : A) : Continuous (fun X => M X b a) := by
  unfold M
  fun_prop

lemma continuous_P : Continuous P := by
  apply continuous_pi
  intro i
  exact (PiLp.continuous_toLp 2 (fun _ : A => ℝ)).comp
    (continuous_pi fun a => (continuous_const (y := cubeSigns i a)).mul (continuous_M (block i) a))

lemma continuous_mid : Continuous mid := by
  unfold mid
  exact (continuous_const (y := (1/2:ℝ))).smul (continuous_id.add continuous_P)

lemma mid_cube : mid cubeRep = cubeRep := by
  unfold mid
  rw [P_cubeRep, ← two_smul ℝ, smul_smul]
  norm_num

lemma rank_bound (h572 : M572) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ X in 𝓝 cubeRep, ∀ (k : A) (U : V) (t : ℝ),
      0 ≤ t → test k (mid X) U t → β * ‖U‖ ≤ t := by
  let N := ⋂ k : A, {p : (V × ℝ) × V | test k p.1.1 p.2 p.1.2}ᶜ
  have ho : IsOpen N := isOpen_iInter_of_finite (fun k => (test_closed k).isOpen_compl)
  have hi : ({(cubeRep, (0:ℝ))} : Set (V × ℝ)) ×ˢ Metric.sphere (0:V) 1 ⊆ N := by
    rintro ⟨z,U⟩ ⟨hz,hU⟩
    change z = _ at hz
    subst z
    apply Set.mem_iInter.mpr
    intro k he
    have hu : U = 0 := kernel_zero h572 he
    simp [hu] at hU
  obtain ⟨S,T,hS,_,hs,ht,hst⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere (0:V) 1) ho hi
  have hm : (cubeRep, (0:ℝ)) ∈ S := hs (Set.mem_singleton _)
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hS _ hm
  refine ⟨δ, hδ, ?_⟩
  have hn : ∀ᶠ X in 𝓝 cubeRep, dist (mid X) cubeRep < δ := by
    exact ((continuous_mid.dist (continuous_const (y := cubeRep))).continuousAt
      (x := cubeRep)).eventually (gt_mem_nhds (by simp [mid_cube, hδ]))
  filter_upwards [hn] with X hx
  intro k U t ht0 hu
  by_contra! he
  have hp : 0 < ‖U‖ := pos_of_mul_pos_right (lt_of_le_of_lt ht0 he) hδ.le
  have hu' : ‖U‖⁻¹ • U ∈ T := by
    apply ht
    simp [norm_smul, hp.ne']
  have hs' : (mid X, ‖U‖⁻¹ * t) ∈ S := by
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero,
      abs_of_nonneg (by positivity)]
    exact ⟨hx, by rw [inv_mul_eq_div]; exact (div_lt_iff₀ hp).mpr he⟩
  exact Set.mem_iInter.mp (hst (Set.mk_mem_prod hs' hu')) k
    (test_scale (inv_nonneg.mpr hp.le) hu)

end Sphere.Work.M573
