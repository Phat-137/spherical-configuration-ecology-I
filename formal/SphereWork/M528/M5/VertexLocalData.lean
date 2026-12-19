import SphereWork.M528.M5.ChartLocalData
import SphereWork.M528.M5.CoercivityAssembly
import SphereWork.M528.M5.ChartHessianBound
import SphereWork.M528.M3Win.WindowVertexContact
import SphereWork.M528.M529reuse.Contact.VertexSupport

/-!
# Local criterion data on the mirror-vertex branch
-/

set_option maxHeartbeats 8000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M5

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.M3P Sphere.Proofs.M528Work.M4
open Sphere.Proofs.M528Work.D3

/-- Local criterion data for the vertex branch.  The active kernel is trivial
because the eleven contact rows have rotation-only kernel. -/
theorem vertex_localData
    {δ ρL ρU c : ℝ} (hδ : 0 < δ) (hδM : codeM + δ < 1 / 4) (hc : 0 < c)
    (hs1pos : 0 < sevenThreshold + ρL * δ)
    (hρle : ρL ≤ ρU)
    (hcfg : Configuration (Sphere.Work.M529.vertexZ δ))
    (hmax : MaxLe (Sphere.Work.M529.vertexZ δ) (codeM + δ))
    (hfull : FullRank (Sphere.Work.M529.vertexZ δ))
    (hrow : RowFull (Sphere.Work.M529.vertexZ δ) (codeM + δ))
    (hsurj11 : Function.Surjective
      (Sphere.Work.M529.rowMap11 (Sphere.Work.M529.vertexZ δ)))
    (hact : ∀ i j : Fin 7, i < j →
      (⟪Sphere.Work.M529.vertexZ δ i, Sphere.Work.M529.vertexZ δ j⟫ = codeM + δ ↔
        (i, j) ∈ Sphere.Work.M529.S11f))
    (hpc : ∀ s ∈ Set.Icc (sevenThreshold + ρL * δ) (sevenThreshold + ρU * δ),
      positiveContact7 (Sphere.Work.M529.vertexZ δ) (codeM + δ) (softExp s)) :
    ∃ (L : Vec 11 →ₗ[ℝ] Points 7), Function.Injective L ∧
      Set.range L = {v | normalSlice (Sphere.Work.M529.vertexZ δ) v} ∧
      ∃ D : LocalData 11 49,
        D.K = Set.Icc (sevenThreshold + ρL * δ) (sevenThreshold + ρU * δ) ∧
        D.g = gFam (Sphere.Work.M529.vertexZ δ) L ∧
        D.a = aFam (Sphere.Work.M529.vertexZ δ) L (codeM + δ) ∧
        D.c = c := by
  classical
  let Z := Sphere.Work.M529.vertexZ δ
  let M := codeM + δ
  let K := Set.Icc (sevenThreshold + ρL * δ) (sevenThreshold + ρU * δ)
  obtain ⟨L, hLinj, hLrange⟩ := shape_coordinates (n := 7) hcfg hfull
  have hsurj : Function.Surjective (JI Z L M) :=
    JI_surjective hcfg hfull hLrange hrow
  have hposlam : ∀ s ∈ K, ∀ i : IF Z M, 0 < M4.lam hsurj s i := by
    intro s hs i
    have hs0 : 0 < s := lt_of_lt_of_le hs1pos hs.1
    exact lam_eq_witness_pos hcfg hfull hLrange hrow hsurj hs0.ne' (hpc s hs) i
  obtain ⟨lmin, lmax, hlminpos, hlmaxpos, hlam_bounds⟩ :=
    lam_uniform_bounds (M := M) hcfg.2 hsurj isCompact_Icc
      ⟨sevenThreshold + ρL * δ, by
        constructor
        · exact le_rfl
        · have := mul_le_mul_of_nonneg_right hρle hδ.le; linarith⟩
      (fun s hs => by linarith [hs1pos, hs.1]) hposlam
  let r0 : ℝ := 1 / (2 * (‖L.toContinuousLinearMap‖ + 1))
  have hr0 : 0 ≤ r0 := by dsimp [r0]; positivity
  have hrL : ‖L.toContinuousLinearMap‖ * r0 < 1 := by
    dsimp [r0]
    have hnn : 0 ≤ ‖L.toContinuousLinearMap‖ := norm_nonneg _
    have hden : 0 < 2 * (‖L.toContinuousLinearMap‖ + 1) := by positivity
    rw [mul_one_div, div_lt_iff₀ hden]
    nlinarith
  obtain ⟨G2, hG2nn, hG2b⟩ := gFam_dx2_bound (Z := Z) (L := L) (K := K) isCompact_Icc
    (fun s hs => by linarith [hs1pos, hs.1]) (r0 := r0) hrL
  have hA2ex : ∀ m : Fin 49, ∃ A2 : ℝ, 0 ≤ A2 ∧
      ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
        ‖fderiv ℝ (fderiv ℝ (aFam Z L M m)) x‖ ≤ A2 :=
    fun m => aFam_dx2_bound Z L M m (r0 := r0) hrL
  choose a2 ha2nn ha2b using hA2ex
  let A2 : ℝ := ∑ m : Fin 49, a2 m
  have hA2nn : 0 ≤ A2 := Finset.sum_nonneg fun m _ => ha2nn m
  have hA2b : ∀ m : Fin 49, ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ‖fderiv ℝ (fderiv ℝ (aFam Z L M m)) x‖ ≤ A2 := by
    intro m x hx
    have hs : a2 m ≤ A2 :=
      Finset.single_le_sum (f := a2) (fun i _ => ha2nn i) (Finset.mem_univ m)
    exact (ha2b m x hx).trans hs
  have hA_bound := chart_hessian_op_bound (Z := Z) (L := L) (M := M) (K := K)
    (wt := fun s i => M4.lam hsurj s i) (r0 := r0) (G2 := G2) (A2 := A2) (lmax := lmax)
    hr0 hrL (fun s hs => by linarith [hs1pos, hs.1]) hG2b hA2b hG2nn hA2nn hlmaxpos.le
    (fun s hs i => (hposlam s hs i).le)
    (fun s hs i => (hlam_bounds s hs i).2)
  -- trivial active kernel
  have hJI_inj : Function.Injective (JI Z L M) := by
    intro u v huv
    have hsub : JI Z L M (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hzero : u - v = 0 := by
      have hnorm := normal_of_range hLrange (u - v)
      have hK11 : (⟨L (u - v), hnorm.1⟩ : Sphere.Work.M529.tanSub Z) ∈
          Sphere.Work.M529.K11 Z := by
        rw [Sphere.Work.M529.K11, LinearMap.mem_ker]
        funext p
        change edgeD Z (L (u - v)) p.1.1 p.1.2 = 0
        have hpS : p.1 ∈ Sphere.Work.M529.S11f := p.2
        have hpact : p.1.1 < p.1.2 := Sphere.Work.M529.S11f_lt p.1 hpS
        have hinner : ⟪Z p.1.1, Z p.1.2⟫ = M := (hact p.1.1 p.1.2 hpact).mpr hpS
        let iIF : IF Z M := ⟨pairIdx.symm p.1, by
          rw [mem_IF_iff (Z := Z) (M := M)]
          simp [actF, Equiv.apply_symm_apply, hpact, hinner]⟩
        have hJI0 : JI Z L M (u - v) iIF = 0 := by rw [hsub]; rfl
        rw [JI_apply_edgeD hcfg.2] at hJI0
        have hpair : pairIdx iIF.1 = p.1 := Equiv.apply_symm_apply pairIdx p.1
        simpa [iIF, hpair] using hJI0
      rw [Sphere.Work.M529.K11_eq_rotSub hcfg hfull hsurj11, LinearMap.mem_range] at hK11
      obtain ⟨a, ha⟩ := hK11
      have hrot : Rotational Z (L (u - v)) := by
        refine ⟨Sphere.Work.M529.spin a, Sphere.Work.M529.skew_spin a, fun i => ?_⟩
        have h := congrArg (fun w : Sphere.Work.M529.tanSub Z => w.1 i) ha
        simpa [Sphere.Work.M529.rotSub, Sphere.Work.M529.rot] using h.symm
      have hL0 : L (u - v) = 0 := normal_rot_zero hnorm hrot
      exact hLinj (by rw [hL0, map_zero])
    exact sub_eq_zero.mp hzero
  have hpos : ∀ s ∈ K, ∀ v : Vec 11,
      (∀ i : IF Z M, fderiv ℝ (aFam Z L M i.1) 0 v = 0) →
        1 * ‖v‖ ^ 2 ≤ hessAt (fun x => gFam Z L s x +
          ∑ i : IF Z M, M4.lam hsurj s i * aFam Z L M i.1 x) 0 v := by
    intro s hs v hvker
    have hJI0 : JI Z L M v = 0 := by
      funext i
      rw [JI_apply]
      exact hvker i
    have hv0 : v = 0 := hJI_inj (by rw [hJI0, map_zero])
    subst hv0
    simp [hessAt]
  obtain ⟨Kcoer, hKcoerpos, hcoerc⟩ :=
    coercivity_of_hpos (CA := G2 + (Fintype.card (IF Z M) : ℝ) * lmax * A2)
      hsurj one_pos (by positivity) (fun s x => gFam Z L s x +
        ∑ i : IF Z M, M4.lam hsurj s i * aFam Z L M i.1 x)
      (fun s => rfl) hpos hA_bound
  obtain ⟨D, hDK, hDg, hDa, hDc⟩ := exists_localData isCompact_Icc
    ⟨sevenThreshold + ρL * δ, by
      constructor
      · exact le_rfl
      · have := mul_le_mul_of_nonneg_right hρle hδ.le; linarith⟩
    (fun s hs => by linarith [hs1pos, hs.1])
    hcfg hmax hfull hLinj hLrange hrow hsurj hpc
    (by
      have h01mem : (0, 1) ∈ Sphere.Work.M529.S11f := by decide
      refine ⟨pairIdx.symm (0, 1), ?_⟩
      rw [mem_IF_iff (Z := Z) (M := M)]
      have h01 : ⟪Z 0, Z 1⟫ = M := (hact 0 1 (by norm_num)).mpr h01mem
      simp [actF, Equiv.apply_symm_apply, h01])
    hc one_pos hKcoerpos hpos hcoerc
  refine ⟨L, hLinj, hLrange, D, ?_, ?_, ?_, ?_⟩
  · simpa [K] using hDK
  · simpa [Z, M] using hDg
  · simpa [Z, M] using hDa
  · exact hDc

end Sphere.Proofs.M528Work.M5
