import SphereTasks.Part5

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter

namespace Sphere.Proofs
namespace M528Work
namespace PenaltyCompact
open Sphere Sphere.Tasks

-- The elementary exponential lower bound is adapted from SphereProofs/M507.lean
-- (revision 780a844, CC BY-NC 4.0).
lemma exp_ge_sq_div_four (t : ℝ) (ht : 0 ≤ t) : t ^ 2 / 4 ≤ Real.exp t := by
  have h1 : (1 : ℝ) + t / 2 ≤ Real.exp (t / 2) := by
    linarith [Real.add_one_le_exp (t / 2)]
  have h2 := sq_le_sq' (by linarith [Real.exp_pos (t/2)]) h1
  have hsq : (Real.exp (t / 2)) ^ 2 = Real.exp t := by
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [hsq] at h2
  nlinarith [sq_nonneg (t / 2)]

noncomputable def countPairs (n : ℕ) : ℝ :=
  ∑ i : Fin n, ∑ _ ∈ Finset.univ.filter (fun j => i<j), (1:ℝ)

noncomputable def expMass {n : ℕ} (M H : ℝ) (X : Points n) :=
  ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i<j), Real.exp (H*(⟪X i,X j⟫-M))

lemma capSum {n : ℕ} (f : ℝ → ℝ) (M c H : ℝ) (X : Points n) :
    Energy (dot (cappedPot f M c H)) X = Energy (dot f) X + c/H * expMass M H X := by
  simp only [Energy,dot,cappedPot,Finset.sum_add_distrib,expMass,Finset.mul_sum]

lemma massHi {n : ℕ} {M H : ℝ} {X : Points n} (hx : MaxLe X M) (hH : 0 < H) :
    expMass M H X ≤ countPairs n := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hH.le
    (sub_nonpos.mpr (hx _ _ (Finset.mem_filter.mp hj).2)))

set_option maxHeartbeats 150000 in
lemma massLo {n : ℕ} {M H : ℝ} {X : Points n} {i j : Fin n} (hij : i < j) :
    Real.exp (H*(⟪X i,X j⟫-M)) ≤ expMass M H X := by
  calc
    _ ≤ ∑ l ∈ Finset.univ.filter (fun l => i < l), Real.exp (H*(⟪X i,X l⟫-M)) :=
      Finset.single_le_sum (f := fun l => Real.exp (H*(⟪X i,X l⟫-M)))
        (fun l _ => (Real.exp_pos _).le) (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hij⟩)
    _ ≤ _ := Finset.single_le_sum (f := fun a : Fin n =>
        ∑ l ∈ Finset.univ.filter (fun l => a < l), Real.exp (H*(⟪X a,X l⟫-M))) (fun a _ =>
      Finset.sum_nonneg fun l _ => (Real.exp_pos _).le) (Finset.mem_univ i)

lemma contE {n : ℕ} {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun X : Points n => Energy (dot f) X) := by
  unfold Energy dot
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    hf.comp ((continuous_apply i).inner (continuous_apply j))

lemma capLimit {n : ℕ} {f : ℝ → ℝ} {M c : ℝ} {H : ℕ → ℝ} {X : ℕ → Points n}
    {x W : Points n} (hf : Continuous f) (hc : 0 < c) (hM : M < 1) (hW : Configuration W)
    (hw : MaxLe W M) (hH : Tendsto H atTop atTop)
    (hX : ∀ i, Minimum (dot (cappedPot f M c (H i))) (X i))
    (hx : Tendsto X atTop (𝓝 x)) : capMin f M x := by
  let E₀ : Points n → ℝ := fun Y => Energy (dot f) Y
  have hE : Tendsto (fun i => E₀ (X i)) atTop (𝓝 (E₀ x)) := ((contE hf).tendsto x).comp hx
  have hlow : ∀ᶠ i in atTop, E₀ x - 1 < E₀ (X i) :=
    hE.eventually (isOpen_Ioi.mem_nhds (by linarith : E₀ x - 1 < E₀ x))
  have hu (Y : Points n) (hy : Configuration Y) (hm : MaxLe Y M) (i : ℕ)
      (hi : 0 < H i) :
      E₀ (X i) + c/H i * expMass M (H i) (X i) ≤ E₀ Y + c/H i * countPairs n := by
    have h := (hX i).2 Y hy
    rw [capSum,capSum] at h
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (massHi hm hi)
      (div_nonneg hc.le hi.le)))
  have hsmall : Tendsto (fun i => c/H i * countPairs n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := c) |>.div_atTop hH).mul_const (countPairs n)
  have hunit (i : Fin n) : ‖x i‖=1 := by
    have ht := ((continuous_apply i).tendsto x).comp hx
    exact tendsto_nhds_unique ht.norm (by
      simpa only [Function.comp_def,fun j => (hX j).1.2 i] using
        (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ))))
  have hfeas : MaxLe x M := by
    intro i j hij
    by_contra! h
    let δ := (⟪x i,x j⟫-M)/2
    have hδ : 0 < δ := by unfold δ; linarith
    have ht : Tendsto (fun k => ⟪X k i,X k j⟫) atTop (𝓝 ⟪x i,x j⟫) :=
      (show Continuous (fun Y : Points n => ⟪Y i,Y j⟫) from
        (continuous_apply i).inner (continuous_apply j)).continuousAt.tendsto.comp hx
    have h₁ : ∀ᶠ k in atTop, M+δ < ⟪X k i,X k j⟫ :=
      ht.eventually (isOpen_Ioi.mem_nhds (by change M+δ < ⟪x i,x j⟫; unfold δ;linarith))
    have h₂ : ∀ᶠ k in atTop, c/H k * countPairs n < 1 :=
      hsmall.eventually (isOpen_Iio.mem_nhds zero_lt_one)
    have hp : 0 < c*δ^2/4 := by positivity
    have h₃ := hH.eventually (eventually_gt_atTop ((E₀ W-E₀ x+2)/(c*δ^2/4)))
    obtain ⟨k,hk,hk',hk'',hk''',hk₀⟩ := (h₁.and (h₂.and (h₃.and
      (hlow.and (hH.eventually (eventually_gt_atTop 0)))))).exists
    have h₄ := exp_ge_sq_div_four (H k*δ) (mul_pos hk₀ hδ).le
    have h₅ := (h₄.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by linarith only [hk] : δ ≤ ⟪X k i,X k j⟫-M) hk₀.le))).trans
        (massLo hij)
    have h₆ := mul_le_mul_of_nonneg_left h₅ (div_pos hc hk₀).le
    rw [show c/H k*((H k*δ)^2/4)=(c*δ^2/4)*H k by field_simp] at h₆
    linarith only [h₆,hk',hk''',(div_lt_iff₀ hp).mp hk'',hu W hW hw k hk₀]
  have hi : Function.Injective x := by
    intro i j h
    by_contra hn
    have hb : ⟪x i,x j⟫ ≤ M := by
      rcases lt_or_gt_of_ne hn with h'|h'
      · exact hfeas _ _ h'
      · rw [real_inner_comm]; exact hfeas _ _ h'
    rw [h,real_inner_self_eq_norm_sq,hunit,one_pow] at hb
    exact hM.not_ge hb
  refine ⟨⟨hi,hunit⟩,hfeas,?_⟩
  intro Y hy hm
  have hh : Tendsto (fun i => E₀ Y + c/H i * countPairs n) atTop (𝓝 (E₀ Y)) := by
    simpa using hsmall.const_add (E₀ Y)
  apply le_of_tendsto_of_tendsto hE hh
  filter_upwards [hH.eventually (eventually_gt_atTop 0)] with i hi
  have hm' : 0 ≤ expMass M (H i) (X i) := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  exact (le_add_of_nonneg_right (mul_nonneg (div_pos hc hi).le hm')).trans (hu Y hy hm i hi)

lemma eventuallyPenalty {n : ℕ} {f : ℝ → ℝ} {M c : ℝ} {W : Points n}
    (hf : Continuous f) (hc : 0 < c) (hM : M < 1) (hW : Configuration W) (hw : MaxLe W M)
    (P : Points n → Prop) (h : ∀ X, capMin f M X → ∀ᶠ Y in 𝓝 X, P Y) :
    ∀ᶠ H in atTop, ∀ X, Minimum (dot (cappedPot f M c H)) X → P X := by
  by_contra hn
  have bad (k : ℕ) : ∃ H : ℝ, ∃ X : Points n, k ≤ H ∧
      Minimum (dot (cappedPot f M c H)) X ∧ ¬ P X := by
    by_contra! hh
    apply hn
    filter_upwards [eventually_ge_atTop (k:ℝ)] with H hH X hX
    exact hh H X hH hX
  choose H X hX using bad
  have hH : Tendsto H atTop atTop :=
    tendsto_atTop_mono (fun k => (hX k).1) tendsto_natCast_atTop_atTop
  have hK (j : ℕ) : X j ∈ Metric.closedBall (0 : Points n) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => ((hX j).2.1.1.2 i).le
  obtain ⟨x,_,φ,hφ,hx⟩ := (isCompact_closedBall (0 : Points n) 1).tendsto_subseq hK
  have hh := capLimit hf hc hM hW hw (hH.comp hφ.tendsto_atTop)
    (fun j => (hX (φ j)).2.1) hx
  obtain ⟨j,hj⟩ := (hx.eventually (h _ hh)).exists
  exact (hX (φ j)).2.2 hj


end PenaltyCompact
end M528Work
end Sphere.Proofs
