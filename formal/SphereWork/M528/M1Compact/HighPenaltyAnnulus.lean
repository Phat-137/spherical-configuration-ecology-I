import SphereWork.M528.M1Compact.CompactUniform
import SphereWork.M528.M1Compact.Bracket
import SphereWork.M528.M5.FeasibleGap
import SphereWork.M528.D3.TaylorBounds
import SphereWork.M528.D3.Helpers

/-!
# Annular strict gap for the exponential penalty from `D3.LocalData`

Let `D : D3.LocalData d k` be a uniform local criterion package on a compact
set `K` of parameters.  On a ball of radius `R` around the origin, the frozen
Lagrangian `LfunD D s` has a quadratic lower bound, and the difference between
the exponential penalty at `x` and at `0` is bounded below by
`c1 * ‖x‖² / 32` up to an `O(1/H)` term.  Consequently, for every fixed
inner radius `r0 > 0` and every `H ≥ H0`, the origin is strictly below every
point of the annulus `r0 ≤ ‖x‖ ≤ R`, uniformly in `s ∈ K`.
-/

set_option maxHeartbeats 8000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M1Compact

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.D3
open Sphere.Proofs.M528Work.M5

variable {d k : ℕ} (D : LocalData d k)

/-- Annular strict gap for the exponential penalty on a `LocalData` ball. -/
theorem highPenalty_annulus_gap_of_hess
    {R r0 : ℝ} (hRpos : 0 < R) (hr0pos : 0 < r0) (hr0R : r0 ≤ R)
    (hRr0 : R ≤ D.r0)
    (hHlow : ∀ s ∈ D.K, ∀ ξ ∈ Metric.closedBall (0 : Vec d) R, ∀ v : Vec d,
      (D.c1 / 8) * ‖v‖ ^ 2 -
          2 * D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 v) ^ 2) ≤
        hessAt (LfunD D s) ξ v)
    (hRrec : 2 * D.Kcoer * (k : ℝ) * (D.A2 * R) ^ 2 ≤ D.c1 / 32)
    (hRlip : D.A1 * R ≤ D.lmin / (8 * (D.Kcoer + 1))) :
    ∃ H0 > 0, ∀ H ≥ H0, ∀ s ∈ D.K, ∀ x : Vec d,
      r0 ≤ ‖x‖ → ‖x‖ ≤ R →
      highPenalty (D.g s) D.a D.c H 0 < highPenalty (D.g s) D.a D.c H x := by
  classical
  let Cχ : ℝ := max D.c (D.lmax ^ 2 / D.c)
  have hCχpos : 0 < Cχ := lt_of_lt_of_le D.hc (le_max_left _ _)
  let C0 : ℝ := (k : ℝ) * (Cχ + D.c)
  have hC0pos : 0 < C0 := by
    dsimp [C0]
    have hk : (0 : ℝ) < k := by exact_mod_cast D.hk
    exact mul_pos hk (add_pos hCχpos D.hc)
  let H0 : ℝ := max 1 (max (8 * D.Kcoer / D.c) (128 * C0 / (D.c1 * r0 ^ 2)))
  have hH0pos : 0 < H0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨H0, hH0pos, ?_⟩
  intro H hH s hs x hr0x hxR
  have hHpos : 0 < H := lt_of_lt_of_le hH0pos hH
  have hHbig : 8 * D.Kcoer ≤ D.c * H := by
    have h1 : 8 * D.Kcoer / D.c ≤ H :=
      le_trans ((le_max_left _ _).trans (le_max_right _ _)) hH
    rw [div_le_iff₀ D.hc] at h1
    simpa [mul_comm] using h1
  have hxr0 : x ∈ Metric.closedBall (0 : Vec d) D.r0 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_trans hxR hRr0
  have h0r0 : (0 : Vec d) ∈ Metric.closedBall (0 : Vec d) D.r0 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_zero]
    exact D.hr0.le
  -- ## Taylor expansion of the frozen Lagrangian
  let Lf : Vec d → ℝ := LfunD D s
  let m2 : ℝ := (D.c1 / 8) * ‖x‖ ^ 2 -
      2 * D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 x) ^ 2)
  have hcontL : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 Lf (0 + t • x) := by
    intro t ht
    refine contDiffAt_LfunD D hs ?_
    rw [Metric.mem_closedBall, dist_zero_right, zero_add]
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    calc ‖t • x‖ = |t| * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = t * ‖x‖ := by rw [abs_of_nonneg ht0]
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg x)
      _ = ‖x‖ := one_mul _
      _ ≤ R := hxR
      _ ≤ D.r0 := hRr0
  have hHessSeg : ∀ t ∈ Set.Icc (0 : ℝ) 1, m2 ≤ hessAt Lf (0 + t • x) x := by
    intro t ht
    have hmem : (0 + t • x) ∈ Metric.closedBall (0 : Vec d) R := by
      rw [Metric.mem_closedBall, dist_zero_right, zero_add]
      have ht0 : 0 ≤ t := ht.1
      have ht1 : t ≤ 1 := ht.2
      calc ‖t • x‖ = |t| * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = t * ‖x‖ := by rw [abs_of_nonneg ht0]
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg x)
        _ = ‖x‖ := one_mul _
        _ ≤ R := hxR
    simpa [Lf, m2] using hHlow s hs (0 + t • x) hmem x
  have htay := taylor2_ge_line (G := Lf) (x := 0) (v := x) (m := m2) hcontL hHessSeg
  have hfd0 : fderiv ℝ Lf 0 x = 0 := by
    have h := fderiv_Lfun_zero D hs
    rw [h]; rfl
  have hL_lower : m2 / 2 ≤ Lf x - Lf 0 := by
    rw [zero_add, hfd0] at htay
    linarith
  -- ## First-order Taylor for the constraints
  have hsubr0 : Metric.closedBall (0 : Vec d) ‖x‖ ⊆ Metric.closedBall (0 : Vec d) D.r0 := by
    apply Metric.closedBall_subset_closedBall
    exact le_trans hxR hRr0
  have ha_taylor : ∀ i ∈ D.I,
      |D.a i x - fderiv ℝ (D.a i) 0 x| ≤ D.A2 * ‖x‖ ^ 2 := by
    intro i hi
    have hG : ∀ z ∈ Metric.closedBall (0 : Vec d) ‖x‖, ContDiffAt ℝ 2 (D.a i) z :=
      fun z hz => D.haC2 i z (hsubr0 hz)
    have hH : ∀ z ∈ Metric.closedBall (0 : Vec d) ‖x‖,
        ‖fderiv ℝ (fderiv ℝ (D.a i)) z‖ ≤ D.A2 :=
      fun z hz => D.ha2 i z (hsubr0 hz)
    have hxmem : x ∈ Metric.closedBall (0 : Vec d) ‖x‖ := by
      rw [Metric.mem_closedBall, dist_zero_right]
    have h := taylor1_bound (G := D.a i) (x0 := 0) (R := ‖x‖) (M := D.A2)
      hG hH D.hA2 hxmem
    have h0 : D.a i 0 = 0 := (D.haI i).mpr hi
    simpa [h0, sub_eq_add_neg] using h
  have hDa_sq : ∀ i ∈ D.I,
      (fderiv ℝ (D.a i) 0 x) ^ 2 ≤
        2 * (D.a i x) ^ 2 + 2 * (D.A2 * ‖x‖ ^ 2) ^ 2 := by
    intro i hi
    have ht := ha_taylor i hi
    have htri : |fderiv ℝ (D.a i) 0 x| ≤ |D.a i x| + D.A2 * ‖x‖ ^ 2 := by
      have h := abs_le.mp ht
      have hrew : fderiv ℝ (D.a i) 0 x =
          D.a i x - (D.a i x - fderiv ℝ (D.a i) 0 x) := by ring
      rw [hrew]
      calc |D.a i x - (D.a i x - fderiv ℝ (D.a i) 0 x)|
          ≤ |D.a i x| + |D.a i x - fderiv ℝ (D.a i) 0 x| := abs_sub _ _
        _ ≤ |D.a i x| + D.A2 * ‖x‖ ^ 2 := by linarith
    have hsq := pow_le_pow_left₀ (abs_nonneg _) htri 2
    rw [sq_abs] at hsq
    have hcomp : (|D.a i x| + D.A2 * ‖x‖ ^ 2) ^ 2 =
        (D.a i x) ^ 2 + 2 * |D.a i x| * (D.A2 * ‖x‖ ^ 2) +
          (D.A2 * ‖x‖ ^ 2) ^ 2 := by
      rw [← sq_abs (D.a i x)]
      ring
    nlinarith [sq_nonneg (|D.a i x| - D.A2 * ‖x‖ ^ 2), hsq, hcomp]
  have hsum_sq : (∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 x) ^ 2) ≤
      2 * (∑ i ∈ D.I, (D.a i x) ^ 2) +
        2 * (k : ℝ) * (D.A2 * ‖x‖ ^ 2) ^ 2 := by
    calc (∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 x) ^ 2)
        ≤ ∑ i ∈ D.I, (2 * (D.a i x) ^ 2 + 2 * (D.A2 * ‖x‖ ^ 2) ^ 2) :=
          Finset.sum_le_sum hDa_sq
      _ = 2 * (∑ i ∈ D.I, (D.a i x) ^ 2) +
            (D.I.card : ℝ) * (2 * (D.A2 * ‖x‖ ^ 2) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (∑ i ∈ D.I, (D.a i x) ^ 2) +
            2 * (k : ℝ) * (D.A2 * ‖x‖ ^ 2) ^ 2 := by
          have hcard : (D.I.card : ℝ) ≤ (k : ℝ) := by
            have h := Finset.card_le_univ D.I
            simpa using (show D.I.card ≤ k by simpa using h)
          have hnn : 0 ≤ 2 * (D.A2 * ‖x‖ ^ 2) ^ 2 := by positivity
          have := mul_le_mul_of_nonneg_right hcard hnn
          linarith
  -- ## Absorb the quartic remainder
  have hquartic : 2 * D.Kcoer * (k : ℝ) * (D.A2 * ‖x‖ ^ 2) ^ 2 ≤
      (D.c1 / 32) * ‖x‖ ^ 2 := by
    have hx2R : ‖x‖ ^ 2 ≤ R ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg x) hxR 2
      simpa [sq] using this
    have hnn : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
    have hcoef : 0 ≤ 2 * D.Kcoer * (k : ℝ) * D.A2 ^ 2 := by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have := D.hKcoer; have := D.hA2; positivity
    have hstep1 : 2 * D.Kcoer * (k : ℝ) * (D.A2 * ‖x‖ ^ 2) ^ 2 =
        (2 * D.Kcoer * (k : ℝ) * D.A2 ^ 2) * (‖x‖ ^ 2) ^ 2 := by ring
    rw [hstep1]
    have hsq : (‖x‖ ^ 2) ^ 2 ≤ R ^ 2 * ‖x‖ ^ 2 := by
      rw [pow_two (‖x‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right hx2R hnn
    have hrec' : 2 * D.Kcoer * (k : ℝ) * D.A2 ^ 2 * R ^ 2 ≤ D.c1 / 32 := by
      have h := hRrec
      have hsqR : (D.A2 * R) ^ 2 = D.A2 ^ 2 * R ^ 2 := by ring
      rw [hsqR] at h
      linarith
    have h1 := mul_le_mul_of_nonneg_left hsq hcoef
    have h2 : (2 * D.Kcoer * (k : ℝ) * D.A2 ^ 2) * (R ^ 2 * ‖x‖ ^ 2) ≤
        (D.c1 / 32) * ‖x‖ ^ 2 := by
      have h3 := mul_le_mul_of_nonneg_right hrec' hnn
      calc (2 * D.Kcoer * (k : ℝ) * D.A2 ^ 2) * (R ^ 2 * ‖x‖ ^ 2)
          = (2 * D.Kcoer * (k : ℝ) * D.A2 ^ 2 * R ^ 2) * ‖x‖ ^ 2 := by ring
        _ ≤ (D.c1 / 32) * ‖x‖ ^ 2 := h3
    exact le_trans h1 h2
  have hL_lower' : (D.c1 / 32) * ‖x‖ ^ 2 -
      2 * D.Kcoer * (∑ i ∈ D.I, (D.a i x) ^ 2) ≤ Lf x - Lf 0 := by
    have hsumK : D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 x) ^ 2) ≤
        D.Kcoer * (2 * (∑ i ∈ D.I, (D.a i x) ^ 2) +
          2 * (k : ℝ) * (D.A2 * ‖x‖ ^ 2) ^ 2) :=
      mul_le_mul_of_nonneg_left hsum_sq D.hKcoer.le
    have hKq : D.Kcoer * (2 * (k : ℝ) * (D.A2 * ‖x‖ ^ 2) ^ 2) ≤
        (D.c1 / 32) * ‖x‖ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hquartic D.hKcoer.le
      nlinarith [D.hKcoer]
    have hm2 : m2 / 2 = (D.c1 / 16) * ‖x‖ ^ 2 -
        D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 x) ^ 2) := by
      dsimp [m2]; ring
    rw [hm2] at hL_lower
    have hrew : D.Kcoer * (2 * (∑ i ∈ D.I, (D.a i x) ^ 2) +
        2 * (k : ℝ) * (D.A2 * ‖x‖ ^ 2) ^ 2) =
        2 * D.Kcoer * (∑ i ∈ D.I, (D.a i x) ^ 2) +
        D.Kcoer * (2 * (k : ℝ) * (D.A2 * ‖x‖ ^ 2) ^ 2) := by ring
    rw [hrew] at hsumK
    linarith
  -- ## Penalty comparison
  have ha0_I : ∀ i ∈ D.I, D.a i 0 = 0 := fun i hi => (D.haI i).mpr hi
  have hI_card_V : (∑ i ∈ D.I, Real.exp (H * D.a i 0)) = (D.I.card : ℝ) := by
    calc (∑ i ∈ D.I, Real.exp (H * D.a i 0)) = ∑ _i ∈ D.I, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [ha0_I i hi]
          simp
      _ = (D.I.card : ℝ) := by simp
  have hcomp_le : (∑ i ∈ D.Iᶜ, Real.exp (H * D.a i 0)) ≤ (k : ℝ) := by
    calc (∑ i ∈ D.Iᶜ, Real.exp (H * D.a i 0)) ≤ ∑ _i ∈ D.Iᶜ, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hle : D.a i 0 ≤ 0 := by
            have h := D.ha_neg i (Finset.mem_compl.mp hi)
            linarith [D.hη]
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hHpos.le hle)
      _ = (D.Iᶜ.card : ℝ) := by simp
      _ ≤ (k : ℝ) := by
          have hcard := Finset.card_le_univ D.Iᶜ
          simpa using (show D.Iᶜ.card ≤ k by simpa using hcard)
  have hcomp_nonneg : 0 ≤ ∑ i ∈ D.Iᶜ, Real.exp (H * D.a i x) :=
    Finset.sum_nonneg fun i _ => (Real.exp_pos _).le
  -- exact expansion of `highPenalty` difference
  have hhp_eq : highPenalty (D.g s) D.a D.c H x - highPenalty (D.g s) D.a D.c H 0 =
      (D.g s x - D.g s 0) +
        (D.c / H) * ((∑ i ∈ D.I, Real.exp (H * D.a i x)) + (D.I.card : ℝ) * (-1) +
          (∑ i ∈ D.Iᶜ, Real.exp (H * D.a i x)) -
          (∑ i ∈ D.Iᶜ, Real.exp (H * D.a i 0))) := by
    unfold highPenalty
    have hsumx := Finset.sum_add_sum_compl D.I (fun i => Real.exp (H * D.a i x))
    have hsum0 := Finset.sum_add_sum_compl D.I (fun i => Real.exp (H * D.a i 0))
    rw [hI_card_V] at hsum0
    rw [← hsumx, ← hsum0]
    ring
  have hgdiff : D.g s x - D.g s 0 =
      (Lf x - Lf 0) - ∑ i ∈ D.I, LamD D s i * D.a i x := by
    dsimp [Lf, LfunD]
    have hsum0 : (∑ i ∈ D.I, LamD D s i * D.a i 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [ha0_I i hi, mul_zero]
    rw [hsum0]
    ring
  -- bound the active sum by brackets
  have hbracket : ∀ i ∈ D.I,
      -(Cχ / H) ≤
        (D.c / H) * (Real.exp (H * D.a i x) - 1) - LamD D s i * D.a i x -
          2 * D.Kcoer * (D.a i x) ^ 2 := by
    intro i hi
    have hlam := D.hlam s hs i hi
    have hlam_eq : LamD D s i = D.c * Real.exp (fderiv ℝ (D.a i) 0 (D.y s)) := rfl
    have hlamp : 0 < LamD D s i := lt_of_lt_of_le D.hlmin hlam.1
    have hlamle : LamD D s i ≤ D.lmax := hlam.2
    have hliple : |D.a i x| ≤ D.A1 * R := by
      have h0 : D.a i 0 = 0 := ha0_I i hi
      have h := a_lipschitz D i hxr0 h0r0
      have h' : |D.a i x| ≤ D.A1 * ‖x‖ := by simpa [h0] using h
      exact le_trans h' (mul_le_mul_of_nonneg_left hxR D.hA1)
    have habs : 2 * D.Kcoer * |D.a i x| ≤ LamD D s i / 2 := by
      have h1 : 2 * D.Kcoer * |D.a i x| ≤
          2 * D.Kcoer * (D.lmin / (8 * (D.Kcoer + 1))) :=
        mul_le_mul_of_nonneg_left (le_trans hliple hRlip)
          (mul_nonneg (by norm_num) D.hKcoer.le)
      have h2 : 2 * D.Kcoer * (D.lmin / (8 * (D.Kcoer + 1))) ≤ D.lmin / 4 := by
        have hK := D.hKcoer
        have hden : 0 < 8 * (D.Kcoer + 1) := by positivity
        rw [show 2 * D.Kcoer * (D.lmin / (8 * (D.Kcoer + 1))) =
            (2 * D.Kcoer * D.lmin) / (8 * (D.Kcoer + 1)) by ring]
        rw [div_le_iff₀ hden]
        nlinarith [D.hlmin]
      have h3 : D.lmin / 4 ≤ LamD D s i / 2 := by linarith [hlam.1]
      linarith
    have h := penalty_bracket_lower (c := D.c) (lam := LamD D s i) (Kco := D.Kcoer)
      (H := H) (t := D.a i x) D.hc hHpos hlamp D.hKcoer hHbig habs
    have hCeq : max D.c ((LamD D s i) ^ 2 / D.c) ≤ Cχ := by
      dsimp [Cχ]
      refine max_le (le_max_left _ _) ?_
      exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hlamp.le hlamle 2) D.hc.le).trans
        (le_max_right _ _)
    have hdiv : max D.c ((LamD D s i) ^ 2 / D.c) / H ≤ Cχ / H :=
      div_le_div_of_nonneg_right hCeq hHpos.le
    have hneg : -(Cχ / H) ≤ -max D.c ((LamD D s i) ^ 2 / D.c) / H := by
      have := neg_le_neg hdiv
      simpa [neg_div] using this
    exact le_trans hneg h
  have hactive_sum :
      (∑ i ∈ D.I, ((D.c / H) * (Real.exp (H * D.a i x) - 1) -
        LamD D s i * D.a i x - 2 * D.Kcoer * (D.a i x) ^ 2)) ≥
        -((k : ℝ) * Cχ) / H := by
    calc (∑ i ∈ D.I, ((D.c / H) * (Real.exp (H * D.a i x) - 1) -
          LamD D s i * D.a i x - 2 * D.Kcoer * (D.a i x) ^ 2))
        ≥ ∑ _i ∈ D.I, (-(Cχ / H)) := Finset.sum_le_sum hbracket
      _ = -((D.I.card : ℝ) * Cχ) / H := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≥ -((k : ℝ) * Cχ) / H := by
          have hcard : (D.I.card : ℝ) ≤ (k : ℝ) := by
            have h := Finset.card_le_univ D.I
            simpa using h
          have hnn : 0 ≤ Cχ := hCχpos.le
          have := mul_le_mul_of_nonneg_right hcard hnn
          have h1 := div_le_div_of_nonneg_right this hHpos.le
          have h2 := neg_le_neg h1
          simpa [neg_div] using h2
  -- bound the whole penalty difference below
  have hpen_lower :
      highPenalty (D.g s) D.a D.c H x - highPenalty (D.g s) D.a D.c H 0 ≥
        (Lf x - Lf 0) +
          (∑ i ∈ D.I, ((D.c / H) * (Real.exp (H * D.a i x) - 1) -
            LamD D s i * D.a i x)) - (D.c * (k : ℝ)) / H := by
    rw [hhp_eq, hgdiff]
    have hsumrew :
        (D.c / H) * ((∑ i ∈ D.I, Real.exp (H * D.a i x)) + (D.I.card : ℝ) * (-1) +
          (∑ i ∈ D.Iᶜ, Real.exp (H * D.a i x)) -
          (∑ i ∈ D.Iᶜ, Real.exp (H * D.a i 0))) =
        (∑ i ∈ D.I, ((D.c / H) * (Real.exp (H * D.a i x) - 1))) +
          (D.c / H) * ((∑ i ∈ D.Iᶜ, Real.exp (H * D.a i x)) -
            (∑ i ∈ D.Iᶜ, Real.exp (H * D.a i 0))) := by
      have hcard : (D.I.card : ℝ) = ∑ _i ∈ D.I, (1 : ℝ) := by simp
      have hsum : (∑ i ∈ D.I, Real.exp (H * D.a i x)) + (D.I.card : ℝ) * (-1) =
          ∑ i ∈ D.I, (Real.exp (H * D.a i x) - 1) := by
        rw [hcard, Finset.sum_mul]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hsum]
      simp only [mul_sub, mul_add, Finset.mul_sum]
      ring
    have hineq : (D.c / H) * ((∑ i ∈ D.Iᶜ, Real.exp (H * D.a i x)) -
          (∑ i ∈ D.Iᶜ, Real.exp (H * D.a i 0))) ≥ -(D.c * (k : ℝ) / H) := by
      have h1 : (∑ i ∈ D.Iᶜ, Real.exp (H * D.a i x)) -
          (∑ i ∈ D.Iᶜ, Real.exp (H * D.a i 0)) ≥ -(k : ℝ) := by linarith
      have hcH : 0 ≤ D.c / H := (div_pos D.hc hHpos).le
      have h2 := mul_le_mul_of_nonneg_left h1 hcH
      have h3 : (D.c / H) * (-(k : ℝ)) = -(D.c * (k : ℝ) / H) := by ring
      linarith
    rw [hsumrew]
    have hsumsub : (∑ i ∈ D.I, ((D.c / H) * (Real.exp (H * D.a i x) - 1))) =
        (∑ i ∈ D.I, ((D.c / H) * (Real.exp (H * D.a i x) - 1) -
          LamD D s i * D.a i x)) +
          (∑ i ∈ D.I, LamD D s i * D.a i x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsumsub]
    have hineq' := hineq
    have htarget_eq : (D.c * (k : ℝ)) / H = D.c * (k : ℝ) / H := rfl
    linarith [hineq']
  -- combine
  have hsum_split :
      (∑ i ∈ D.I, ((D.c / H) * (Real.exp (H * D.a i x) - 1) -
        LamD D s i * D.a i x)) =
      (∑ i ∈ D.I, ((D.c / H) * (Real.exp (H * D.a i x) - 1) -
        LamD D s i * D.a i x - 2 * D.Kcoer * (D.a i x) ^ 2)) +
      2 * D.Kcoer * (∑ i ∈ D.I, (D.a i x) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hmain : (D.c1 / 32) * ‖x‖ ^ 2 - C0 / H ≤
      highPenalty (D.g s) D.a D.c H x - highPenalty (D.g s) D.a D.c H 0 := by
    have h1 := hL_lower'
    have h2 := hpen_lower
    rw [hsum_split] at h2
    have h3 := hactive_sum
    have h3' : (∑ i ∈ D.I, ((D.c / H) * (Real.exp (H * D.a i x) - 1) -
        LamD D s i * D.a i x - 2 * D.Kcoer * (D.a i x) ^ 2)) ≥
        -(((k : ℝ) * Cχ) / H) := by
      simpa [neg_div] using h3
    have hC0eq : C0 / H = ((k : ℝ) * Cχ) / H + (D.c * (k : ℝ)) / H := by
      dsimp [C0]
      ring
    have hmid :
        Lf x - Lf 0 +
          ((∑ i ∈ D.I, ((D.c / H) * (Real.exp (H * D.a i x) - 1) -
            LamD D s i * D.a i x - 2 * D.Kcoer * (D.a i x) ^ 2)) +
            2 * D.Kcoer * (∑ i ∈ D.I, (D.a i x) ^ 2)) - (D.c * (k : ℝ)) / H ≥
          (D.c1 / 32) * ‖x‖ ^ 2 - C0 / H := by
      linarith only [h1, h3', hC0eq]
    linarith [h2, hmid]
  -- choose H large enough
  have hHlarge : 128 * C0 / (D.c1 * r0 ^ 2) ≤ H :=
    le_trans ((le_max_right _ _).trans (le_max_right _ _)) hH
  have hCH : C0 / H ≤ (D.c1 / 64) * r0 ^ 2 := by
    have hposden : 0 < D.c1 * r0 ^ 2 := mul_pos D.hc1 (sq_pos_of_pos hr0pos)
    have h1 : 128 * C0 ≤ H * (D.c1 * r0 ^ 2) := by
      rw [div_le_iff₀ hposden] at hHlarge
      simpa [mul_comm, mul_left_comm, mul_assoc] using hHlarge
    rw [div_le_iff₀ hHpos]
    nlinarith [h1]
  have hx2ge : r0 ^ 2 ≤ ‖x‖ ^ 2 := by
    have := pow_le_pow_left₀ hr0pos.le hr0x 2
    simpa [sq] using this
  have hpos : 0 < highPenalty (D.g s) D.a D.c H x -
      highPenalty (D.g s) D.a D.c H 0 := by
    have hq : 0 < (D.c1 / 64) * r0 ^ 2 :=
      mul_pos (by linarith [D.hc1]) (sq_pos_of_pos hr0pos)
    have hcomb : (D.c1 / 64) * r0 ^ 2 ≤ (D.c1 / 32) * ‖x‖ ^ 2 - C0 / H := by
      have hmul : (D.c1 / 32) * r0 ^ 2 ≤ (D.c1 / 32) * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hx2ge (div_nonneg D.hc1.le (by norm_num))
      linarith only [hCH, hmul]
    linarith [hmain]
  linarith [sub_pos.mp hpos]

end Sphere.Proofs.M528Work.M1Compact
