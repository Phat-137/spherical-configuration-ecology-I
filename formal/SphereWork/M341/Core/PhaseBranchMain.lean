-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/PhaseBranchMain.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereWork.M341.Core.PhaseBranchGeom

noncomputable section
set_option maxHeartbeats 2000000
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Work.M341.Far.Phase
open Sphere Sphere.Tasks
open Sphere.Work.M341.Far.Interval
open Sphere.Proofs.M341FarInterface
open Sphere.Work.M341.Far.PhaseGeom

/-- From a feasible two-layer configuration and the two `basisInitF` successes,
build the real `PhaseBranch` required by `phaseF_sound`. -/
theorem phaseBranch_of_geom
    (hM338 : M338) (hM340 : M340)
    {X : Points 8} {h : ℝ} {Y Z : Points 4}
    (hbest : bestLayers X Y Z h) (hpos : 0 < h)
    {xI yI : PhaseLayI} {HI : I} {xR yR : PhaseLayR}
    (hxR : xR = layR_of_Y h Y) (hyR : yR = layR_of_Y h Z)
    (hHmem : Mem HI h) (hHl : 0 < HI.l)
    (hx : PhaseLayMem xI xR) (hy : PhaseLayMem yI yR)
    (a : BasisI) (ha : basisInitF xI = some a)
    (b : BasisI) (hb : basisInitF yI = some b)
    (e1 e2 f1 f2 : E) (hAY : LayerAdapted Y e1 e2) (hAZ : LayerAdapted Z f1 f2) :
    Nonempty (PhaseBranch xI yI HI (geomBasis h Y e1 e2) (geomBasis h Z f1 f2) xR yR) := by
  have hnorm := hbest.2.2.1
  have hh : ‖center4 Y‖ ^ 2 = h := hnorm.2.1
  have hneg : center4 Z = -center4 Y := hnorm.2.2
  have hhZ : ‖center4 Z‖ ^ 2 = h := by rw [hneg, norm_neg, hh]
  have hnY : ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3 := Y_norm_sq_eq_three hbest.1 hnorm
  have hnZ : ∀ i : Fin 4, ‖Z i‖ ^ 2 = 3 := Z_norm_sq_eq_three hbest.1 hnorm
  have hLx : PhaseLayMem xI (layR_of_Y h Y) := by rw [← hxR]; exact hx
  have hLy : PhaseLayMem yI (layR_of_Y h Z) := by rw [← hyR]; exact hy
  have hR00Y : 0 < R00 h Y := by
    have := (R00_pos_of_basisInit ha hLx).1
    simpa [layR_of_Y_R00] using this
  have hsubY : 0 < R11 h Y - R01 h Y ^ 2 / R00 h Y := by
    have := R11_sub_pos_of_basisInit ha hLx
    simpa [layR_of_Y_R11, layR_of_Y_R01, layR_of_Y_R00] using this
  have hR00Z : 0 < R00 h Z := by
    have := (R00_pos_of_basisInit hb hLy).1
    simpa [layR_of_Y_R00] using this
  have hsubZ : 0 < R11 h Z - R01 h Z ^ 2 / R00 h Z := by
    have := R11_sub_pos_of_basisInit hb hLy
    simpa [layR_of_Y_R11, layR_of_Y_R01, layR_of_Y_R00] using this
  set BRx := geomBasis h Y e1 e2
  set BRy := geomBasis h Z f1 f2
  have hHpos : 0 < h := hpos
  have hBx : ∀ BI, basisInitF xI = some BI → BasisMem BI BRx := by
    intro BI hBI
    exact geomBasis_mem hBI hLx hh hpos hnY hAY.he1 hAY.he2 hAY.he12 hAY.hc1 hAY.hc2
      hAY.hexp hAY.hX0 hAY.hY0 hAY.hX1 hAY.hY1 hAY.hX2 hAY.hY2 hAY.hY1ne
  have hBy : ∀ BJ, basisInitF yI = some BJ → BasisMem BJ BRy := by
    intro BJ hBJ
    exact geomBasis_mem hBJ hLy hhZ hpos hnZ hAZ.he1 hAZ.he2 hAZ.he12 hAZ.hc1 hAZ.hc2
      hAZ.hexp hAZ.hX0 hAZ.hY0 hAZ.hX1 hAZ.hY1 hAZ.hX2 hAZ.hY2 hAZ.hY1ne
  have hw00Y : ‖flat4 Y 0‖ ^ 2 = R00 h Y := by
    rw [← real_inner_self_eq_norm_sq]; exact flat4_inner_diag0 Y h hh hpos
  have hw00Z : ‖flat4 Z 0‖ ^ 2 = R00 h Z := by
    rw [← real_inner_self_eq_norm_sq]; exact flat4_inner_diag0 Z h hhZ hpos
  have hX0pos : 0 < BRx.X0 := by
    have h := hR00Y
    simp only [BRx, geomBasis, basisR_of_coords_X0, hAY.hX0, hw00Y]
    exact Real.sqrt_pos.mpr h
  have hX0pos' : 0 < BRy.X0 := by
    have h := hR00Z
    simp only [BRy, geomBasis, basisR_of_coords_X0, hAZ.hX0, hw00Z]
    exact Real.sqrt_pos.mpr h
  have hc : ‖center4 Y‖ ^ 2 ≠ 0 := by rw [hh]; exact hpos.ne'
  have hcf1 : ⟪center4 Y, f1⟫ = 0 := by
    have h := hAZ.hc1
    rw [hneg, inner_neg_left] at h
    exact neg_eq_zero.mp h
  have hcf2 : ⟪center4 Y, f2⟫ = 0 := by
    have h := hAZ.hc2
    rw [hneg, inner_neg_left] at h
    exact neg_eq_zero.mp h
  obtain ⟨C0, S0, ε, hC0eq, hS0eq, hεpm, hCSe, hform⟩ :=
    relative_orthogonal (center4 Y) e1 e2 f1 f2 hc hAY.he1 hAY.he2 hAY.he12
      hAY.hc1 hAY.hc2 hAZ.he1 hAZ.he2 hAZ.he12 hcf1 hcf2
  obtain ⟨sign, k, hs, hk, hC0b, hS0b⟩ := sign_branch C0 S0
  let sgn : ℤ := if sign = 1 then 1 else -1
  let kk : ℤ := if k = 1 then 1 else -1
  let ee : ℤ := if ε = 1 then 1 else -1
  have hsgnZ : sgn = 1 ∨ sgn = -1 := by
    dsimp [sgn]; split <;> simp
  have hkkZ : kk = 1 ∨ kk = -1 := by
    dsimp [kk]; split <;> simp
  have heeZ : ee = 1 ∨ ee = -1 := by
    dsimp [ee]; split <;> simp
  have hsgnR : (sgn : ℝ) = sign := by
    rcases hs with h | h
    · have : sgn = 1 := by dsimp only [sgn]; rw [if_pos h]
      rw [this, h]; norm_num
    · have hne : sign ≠ 1 := by rw [h]; norm_num
      have : sgn = -1 := by dsimp only [sgn]; rw [if_neg hne]
      rw [this, h]; norm_num
  have hkkR : (kk : ℝ) = k := by
    rcases hk with h | h
    · have : kk = 1 := by dsimp only [kk]; rw [if_pos h]
      rw [this, h]; norm_num
    · have hne : k ≠ 1 := by rw [h]; norm_num
      have : kk = -1 := by dsimp only [kk]; rw [if_neg hne]
      rw [this, h]; norm_num
  have heeR : (ee : ℝ) = ε := by
    rcases hεpm with h | h
    · have : ee = 1 := by dsimp only [ee]; rw [if_pos h]
      rw [this, h]; norm_num
    · have hne : ε ≠ 1 := by rw [h]; norm_num
      have : ee = -1 := by dsimp only [ee]; rw [if_neg hne]
      rw [this, h]; norm_num
  let C := |C0|
  let S := |S0|
  have hC0def' : C0 = (sgn : ℝ) * (kk : ℝ) * C := by
    rw [hsgnR, hkkR]; exact hC0b.symm
  have hS0def' : S0 = (kk : ℝ) * S := by
    rw [hkkR]; exact hS0b.symm
  have hCnonneg : 0 ≤ C := abs_nonneg C0
  have hSnonneg : 0 ≤ S := abs_nonneg S0
  have hCS' : C ^ 2 + S ^ 2 = 1 := by
    simp only [C, S, sq_abs]; exact hCSe
  -- Basic flat inner-product identity and M338 bounds
  have hcross_fl : ∀ i j : Fin 3,
      ⟪flat4 Y i, flat4 Z j⟫ = ⟪axis4 Y i, axis4 Z j⟫ + beta4 Y i * beta4 Z j / h := by
    intro i j
    have hcb := (cross_bound_coords hM338 hbest hpos e1 e2 f1 f2 hAY.he1 hAY.he2 hAY.he12
      hAY.hc1 hAY.hc2 hAZ.he1 hAZ.he2 hAZ.he12 hcf1 hcf2 C0 S0 ε hform i j).1
    have hf := hform (flat4 Y i) (flat4 Z j)
      (m1_flat4_perp_center Y i hh hpos.ne')
      (by
        have h := m1_flat4_perp_center Z j hhZ hpos.ne'
        rw [hneg, inner_neg_left] at h
        exact neg_eq_zero.mp h)
    rw [hcb, hf]; ring
  have h338 := fun i j : Fin 3 => (hM338 X Y Z h hbest).2.2.1 i j
  subst hxR
  subst hyR
  have hperpY : ∀ i : Fin 3, ⟪center4 Y, flat4 Y i⟫ = 0 :=
    fun i => m1_flat4_perp_center Y i hh hpos.ne'
  have hperpZ : ∀ j : Fin 3, ⟪center4 Y, flat4 Z j⟫ = 0 := fun j => by
    have h := m1_flat4_perp_center Z j hhZ hpos.ne'
    rw [hneg, inner_neg_left] at h
    exact neg_eq_zero.mp h
  -- ## Inner-product identity and the ABr identification
  have hAB : ∀ i j : ℕ, (i = 0 ∨ i = 1) → (j = 0 ∨ j = 1) →
      (ABr BRx BRy ee i j).1 =
        (if i = 0 then ⟪flat4 Y 0, e1⟫ else ⟪flat4 Y 1, e1⟫) *
          (if j = 0 then ⟪flat4 Z 0, f1⟫ else ⟪flat4 Z 1, f1⟫) +
        ε * ((if i = 0 then ⟪flat4 Y 0, e2⟫ else ⟪flat4 Y 1, e2⟫) *
          (if j = 0 then ⟪flat4 Z 0, f2⟫ else ⟪flat4 Z 1, f2⟫)) ∧
      (ABr BRx BRy ee i j).2 =
        (if i = 0 then ⟪flat4 Y 0, e2⟫ else ⟪flat4 Y 1, e2⟫) *
          (if j = 0 then ⟪flat4 Z 0, f1⟫ else ⟪flat4 Z 1, f1⟫) -
        ε * ((if i = 0 then ⟪flat4 Y 0, e1⟫ else ⟪flat4 Y 1, e1⟫) *
          (if j = 0 then ⟪flat4 Z 0, f2⟫ else ⟪flat4 Z 1, f2⟫)) := by
    intro i j hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [ABr, basisXr, basisYr, BRx, BRy, geomBasis, basisR_of_coords,
        hAY.hY0, hAZ.hY0, heeR]
  have hABsum : ∀ (i j : ℕ) (hi : i = 0 ∨ i = 1) (hj : j = 0 ∨ j = 1),
      (ABr BRx BRy ee i j).1 * C0 + (ABr BRx BRy ee i j).2 * S0 =
        ⟪flat4 Y (if i = 0 then (0 : Fin 3) else 1),
          flat4 Z (if j = 0 then (0 : Fin 3) else 1)⟫ := by
    intro i j hi hj
    have hab := hAB i j hi hj
    rw [hab.1, hab.2]
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · simp
      exact (hform (flat4 Y 0) (flat4 Z 0) (hperpY 0) (hperpZ 0)).symm
    · simp
      exact (hform (flat4 Y 0) (flat4 Z 1) (hperpY 0) (hperpZ 1)).symm
    · simp
      exact (hform (flat4 Y 1) (flat4 Z 0) (hperpY 1) (hperpZ 0)).symm
    · simp
      exact (hform (flat4 Y 1) (flat4 Z 1) (hperpY 1) (hperpZ 1)).symm
  -- ## The matrix bound (`hmatrix`)
  have hmatrix : ∀ i j : ℕ, (i = 0 ∨ i = 1) → (j = 0 ∨ j = 1) →
      |(ABr BRx BRy ee i j).1 * C0 + (ABr BRx BRy ee i j).2 * S0 -
          layRvr (layR_of_Y h Y) i * layRvr (layR_of_Y h Z) j / h| ≤
        2 * h - (layAr (layR_of_Y h Y) i + layAr (layR_of_Y h Z) j) / 2 := by
    intro i j hi hj
    rw [hABsum i j hi hj]
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · simp [layAr, layRvr, layR_of_Y, lU, lV, lW, lb, lc, la]
      rw [hcross_fl 0 0]
      have heq : ⟪axis4 Y 0, axis4 Z 0⟫ + beta4 Y 0 * beta4 Z 0 / h -
          beta4 Y 0 * beta4 Z 0 / h = ⟪axis4 Y 0, axis4 Z 0⟫ := by ring
      rw [heq]
      simpa using h338 0 0
    · simp [layAr, layRvr, layR_of_Y, lU, lV, lW, lb, lc, la]
      rw [hcross_fl 0 1]
      have heq : ⟪axis4 Y 0, axis4 Z 1⟫ + beta4 Y 0 * beta4 Z 1 / h -
          beta4 Y 0 * beta4 Z 1 / h = ⟪axis4 Y 0, axis4 Z 1⟫ := by ring
      rw [heq]
      simpa using h338 0 1
    · simp [layAr, layRvr, layR_of_Y, lU, lV, lW, lb, lc, la]
      rw [hcross_fl 1 0]
      have heq : ⟪axis4 Y 1, axis4 Z 0⟫ + beta4 Y 1 * beta4 Z 0 / h -
          beta4 Y 1 * beta4 Z 0 / h = ⟪axis4 Y 1, axis4 Z 0⟫ := by ring
      rw [heq]
      simpa using h338 1 0
    · simp [layAr, layRvr, layR_of_Y, lU, lV, lW, lb, lc, la]
      rw [hcross_fl 1 1]
      have heq : ⟪axis4 Y 1, axis4 Z 1⟫ + beta4 Y 1 * beta4 Z 1 / h -
          beta4 Y 1 * beta4 Z 1 / h = ⟪axis4 Y 1, axis4 Z 1⟫ := by ring
      rw [heq]
      simpa using h338 1 1
  -- ## The projection-pass bound (`hprojPass`)
  have hkkabs : |(kk : ℝ)| = 1 := by rcases hkkZ with h | h <;> simp [h]
  have hprojPass : ∀ i j : ℕ, (i = 0 ∨ i = 1) → (j = 0 ∨ j = 1) → (i ≠ 0 ∨ j ≠ 0) →
      |(sgn : ℝ) * (ABr BRx BRy ee i j).1 * C + (ABr BRx BRy ee i j).2 * S| ≤
        2 * h - (layAr (layR_of_Y h Y) i + layAr (layR_of_Y h Z) j) / 2 +
          |layRvr (layR_of_Y h Y) i * layRvr (layR_of_Y h Z) j / h| := by
    intro i j hi hj hij
    set A := (ABr BRx BRy ee i j).1
    set B := (ABr BRx BRy ee i j).2
    have key : (sgn : ℝ) * A * C + B * S = (kk : ℝ) * (A * C0 + B * S0) := by
      have hk1 : (kk : ℝ) * (kk : ℝ) = 1 := by rcases hkkZ with h | h <;> simp [h]
      rw [hC0def', hS0def']
      calc (sgn : ℝ) * A * C + B * S
          = (kk : ℝ) * ((kk : ℝ) * ((sgn : ℝ) * A * C + B * S)) := by
              rw [← mul_assoc, hk1, one_mul]
        _ = (kk : ℝ) * (A * ((sgn : ℝ) * (kk : ℝ) * C) + B * ((kk : ℝ) * S)) := by ring
    have habs : |(sgn : ℝ) * (ABr BRx BRy ee i j).1 * C + (ABr BRx BRy ee i j).2 * S| =
        |(ABr BRx BRy ee i j).1 * C0 + (ABr BRx BRy ee i j).2 * S0| := by
      rw [key, abs_mul, hkkabs, one_mul]
    rw [habs, hABsum i j hi hj]
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · rcases hij with h | h <;> exact absurd rfl h
    · simp [layAr, layRvr, layR_of_Y, lU, lV, lW, lb, lc, la]
      rw [hcross_fl 0 1]
      have h := abs_add_le (⟪axis4 Y 0, axis4 Z 1⟫) (beta4 Y 0 * beta4 Z 1 / h)
      linarith [h, h338 0 1]
    · simp [layAr, layRvr, layR_of_Y, lU, lV, lW, lb, lc, la]
      rw [hcross_fl 1 0]
      have h := abs_add_le (⟪axis4 Y 1, axis4 Z 0⟫) (beta4 Y 1 * beta4 Z 0 / h)
      linarith [h, h338 1 0]
    · simp [layAr, layRvr, layR_of_Y, lU, lV, lW, lb, lc, la]
      rw [hcross_fl 1 1]
      have h := abs_add_le (⟪axis4 Y 1, axis4 Z 1⟫) (beta4 Y 1 * beta4 Z 1 / h)
      linarith [h, h338 1 1]
  -- ## The `cr` and `cm` bounds
  have hcb00 := (cross_bound_coords hM338 hbest hpos e1 e2 f1 f2 hAY.he1 hAY.he2 hAY.he12
    hAY.hc1 hAY.hc2 hAZ.he1 hAZ.he2 hAZ.he12 hcf1 hcf2 C0 S0 ε hform 0 0).2
  have hcr : 0 ≤ 2 * h - ((layR_of_Y h Y).U + (layR_of_Y h Z).U) / 2 := by
    simp only [layR_of_Y_U, lU]
    have hnn : 0 ≤ |(⟪flat4 Y 0, e1⟫ * ⟪flat4 Z 0, f1⟫ + ε * (⟪flat4 Y 0, e2⟫ * ⟪flat4 Z 0, f2⟫)) * C0 +
        (⟪flat4 Y 0, e2⟫ * ⟪flat4 Z 0, f1⟫ - ε * (⟪flat4 Y 0, e1⟫ * ⟪flat4 Z 0, f2⟫)) * S0 -
        beta4 Y 0 * beta4 Z 0 / h| := abs_nonneg _
    linarith [hcb00, hnn]
  have hcm : |C0| ≤ (2 * h - ((layR_of_Y h Y).U + (layR_of_Y h Z).U) / 2 +
      |(layR_of_Y h Y).b * (layR_of_Y h Z).b / h|) / (BRx.X0 * BRy.X0) := by
    have hK : |BRx.X0 * BRy.X0 * C0 - beta4 Y 0 * beta4 Z 0 / h| ≤
        2 * h - (aLen Y 0 + aLen Z 0) / 2 := by
      have hA : (⟪flat4 Y 0, e1⟫ * ⟪flat4 Z 0, f1⟫ + ε * (⟪flat4 Y 0, e2⟫ * ⟪flat4 Z 0, f2⟫)) =
          BRx.X0 * BRy.X0 := by
        rw [hAY.hY0, hAZ.hY0]
        simp [BRx, BRy, geomBasis, basisR_of_coords]
      have hB : (⟪flat4 Y 0, e2⟫ * ⟪flat4 Z 0, f1⟫ - ε * (⟪flat4 Y 0, e1⟫ * ⟪flat4 Z 0, f2⟫)) = 0 := by
        rw [hAY.hY0, hAZ.hY0]; ring
      rw [hA, hB] at hcb00
      simpa using hcb00
    have h := cm_bound (2 * h - (aLen Y 0 + aLen Z 0) / 2) (beta4 Y 0) (beta4 Z 0) h C0
      BRx.X0 BRy.X0 (mul_pos hX0pos hX0pos') hpos hK
    simpa [layR_of_Y_U, layR_of_Y_b, lU, lb] using h
  -- ## Tracefree projection equations (`hproj0`, `hproj1`)
  have hQ : ∀ v : E, ⟪center4 Y, v⟫ = 0 →
      (∑ i, ⟪flat4 Y i, v⟫ ^ 2) + (∑ j, ⟪flat4 Z j, v⟫ ^ 2) = 2 * ‖v‖ ^ 2 := by
    intro v hv
    have hv' : ⟪v, center4 Y⟫ = 0 := by rw [real_inner_comm]; exact hv
    have h := (hM340 X Y Z h hbest).2.1 v hv'
    rw [Finset.sum_add_distrib] at h
    exact h
  have htf := tracefree_equations (center4 Y) e1 e2 f1 f2 (flat4 Y) (flat4 Z) hc
    hAY.he1 hAY.he2 hAY.he12 hAY.hc1 hAY.hc2 hAZ.he1 hAZ.he2 hAZ.he12 hcf1 hcf2
    hperpY hperpZ (fun u v hu hv => quad_to_bilinear (c := center4 Y) hQ hu hv)
    C0 S0 ε hC0eq hS0eq hεpm hCSe hform
  have hmxY : BRx.mx = (∑ i, ⟪flat4 Y i, e1⟫ ^ 2) - (∑ i, ⟪flat4 Y i, e2⟫ ^ 2) :=
    geomBasis_mx_eq hh hpos hnY hAY.he1 hAY.he2 hAY.he12 hAY.hexp hAY.hY0 hR00Y
  have hmyY : BRx.my = 2 * (∑ i, ⟪flat4 Y i, e1⟫ * ⟪flat4 Y i, e2⟫) :=
    geomBasis_my_eq hAY.hY0
  have hmxZ : BRy.mx = (∑ j, ⟪flat4 Z j, f1⟫ ^ 2) - (∑ j, ⟪flat4 Z j, f2⟫ ^ 2) :=
    geomBasis_mx_eq hhZ hpos hnZ hAZ.he1 hAZ.he2 hAZ.he12 hAZ.hexp hAZ.hY0 hR00Z
  have hmyZ : BRy.my = 2 * (∑ j, ⟪flat4 Z j, f1⟫ * ⟪flat4 Z j, f2⟫) :=
    geomBasis_my_eq hAZ.hY0
  have hkne : (kk : ℝ) ≠ 0 := by rcases hkkZ with h | h <;> simp [h]
  have hproj0 : (sgn : ℝ) * (BRx.mx + BRy.mx) * C + (BRx.my - (ee : ℝ) * BRy.my) * S = 0 := by
    rw [hmxY, hmxZ, hmyY, hmyZ]
    have h := htf.1
    rw [hC0def', hS0def', ← heeR] at h
    have h2 : (kk : ℝ) * ((sgn : ℝ) * ((∑ i, ⟪flat4 Y i, e1⟫ ^ 2) - (∑ i, ⟪flat4 Y i, e2⟫ ^ 2) +
        ((∑ j, ⟪flat4 Z j, f1⟫ ^ 2) - (∑ j, ⟪flat4 Z j, f2⟫ ^ 2))) * C +
        (2 * (∑ i, ⟪flat4 Y i, e1⟫ * ⟪flat4 Y i, e2⟫) -
          (ee : ℝ) * (2 * (∑ j, ⟪flat4 Z j, f1⟫ * ⟪flat4 Z j, f2⟫))) * S) = 0 := by
      rw [← h]; ring
    exact (mul_eq_zero.mp h2).resolve_left hkne
  have hproj1 : (sgn : ℝ) * (BRx.my + (ee : ℝ) * BRy.my) * C + (BRy.mx - BRx.mx) * S = 0 := by
    rw [hmxY, hmxZ, hmyY, hmyZ]
    have h := htf.2
    rw [hC0def', hS0def', ← heeR] at h
    have h2 : (kk : ℝ) * ((sgn : ℝ) * (2 * (∑ i, ⟪flat4 Y i, e1⟫ * ⟪flat4 Y i, e2⟫) +
        (ee : ℝ) * (2 * (∑ j, ⟪flat4 Z j, f1⟫ * ⟪flat4 Z j, f2⟫))) * C +
        (((∑ j, ⟪flat4 Z j, f1⟫ ^ 2) - (∑ j, ⟪flat4 Z j, f2⟫ ^ 2)) -
          ((∑ i, ⟪flat4 Y i, e1⟫ ^ 2) - (∑ i, ⟪flat4 Y i, e2⟫ ^ 2))) * S) = 0 := by
      rw [← h]; ring
    exact (mul_eq_zero.mp h2).resolve_left hkne
  -- ## The `mixed4` coordinates (`hrho1`, `hrho2`)
  have hmixed_eq : mixed4 Y = mixed4 Z := (hM340 X Y Z h hbest).1
  have hρY : ⟪center4 Y, mixed4 Y⟫ = 0 := by
    unfold mixed4
    rw [inner_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [inner_smul_right, hperpY i, mul_zero]
  have hρ : ⟪center4 Y, mixed4 Z⟫ = 0 := by rw [← hmixed_eq]; exact hρY
  have hmcr := mixed_coords_relation (c := center4 Y) e1 e2 f1 f2 hAY.he1 hAY.he2 hAY.he12
    hAY.hc1 hAY.hc2 C0 S0 ε hCSe hform (mixed4 Z) hρ
  have hpxY : BRx.px = ⟪mixed4 Z, e1⟫ := by
    rw [geomBasis_px_eq hh hpos hnY hAY.hX0 hAY.hX1 hAY.hX2 hR00Y, hmixed_eq]
  have hpxZ : BRy.px = ⟪mixed4 Z, f1⟫ :=
    geomBasis_px_eq hhZ hpos hnZ hAZ.hX0 hAZ.hX1 hAZ.hX2 hR00Z
  have hpyY : BRx.py = ⟪mixed4 Z, e2⟫ := by
    rw [geomBasis_py_eq hAY.hY0, hmixed_eq]
  have hpyZ : BRy.py = ⟪mixed4 Z, f2⟫ := geomBasis_py_eq hAZ.hY0
  have hrho1 : BRx.px - C0 * BRy.px + (ee : ℝ) * S0 * BRy.py = 0 := by
    rw [hpxY, hpxZ, hpyZ, heeR, hmcr.1]; ring
  have hrho2 : BRx.py - S0 * BRy.px - (ee : ℝ) * C0 * BRy.py = 0 := by
    rw [hpyY, hpxZ, hpyZ, heeR, hmcr.2]; ring
  -- ## The sixteen cross-vertex constraints (`hcross`)
  have hcross : ∀ ii jj rr tt : ℤ,
      (ii = -1 ∨ ii = 1) → (jj = -1 ∨ jj = 1) →
      (rr = -1 ∨ rr = 1) → (tt = -1 ∨ tt = 1) →
      3 - 4 * ((h + (ii : ℝ) * (layR_of_Y h Y).b + (jj : ℝ) * (layR_of_Y h Y).c +
            (ii * jj : ℝ) * (layR_of_Y h Y).a) +
          (h + (rr : ℝ) * (layR_of_Y h Z).b + (tt : ℝ) * (layR_of_Y h Z).c +
            (rr * tt : ℝ) * (layR_of_Y h Z).a)) +
        ((h + (ii : ℝ) * (layR_of_Y h Y).b + (jj : ℝ) * (layR_of_Y h Y).c +
            (ii * jj : ℝ) * (layR_of_Y h Y).a) *
          (h + (rr : ℝ) * (layR_of_Y h Z).b + (tt : ℝ) * (layR_of_Y h Z).c +
            (rr * tt : ℝ) * (layR_of_Y h Z).a)) / h ≤
        (((ii : ℝ) * BRx.X0 + (jj : ℝ) * BRx.X1 + (ii * jj : ℝ) * BRx.X2) *
            ((rr : ℝ) * BRy.X0 + (tt : ℝ) * BRy.X1 + (rr * tt : ℝ) * BRy.X2) +
          (ee : ℝ) * (((jj : ℝ) * BRx.Y1 + (ii * jj : ℝ) * BRx.Y2) *
            ((tt : ℝ) * BRy.Y1 + (rr * tt : ℝ) * BRy.Y2))) * C0 +
          (((jj : ℝ) * BRx.Y1 + (ii * jj : ℝ) * BRx.Y2) *
            ((rr : ℝ) * BRy.X0 + (tt : ℝ) * BRy.X1 + (rr * tt : ℝ) * BRy.X2) -
            (ee : ℝ) * (((ii : ℝ) * BRx.X0 + (jj : ℝ) * BRx.X1 + (ii * jj : ℝ) * BRx.X2) *
              ((tt : ℝ) * BRy.Y1 + (rr * tt : ℝ) * BRy.Y2))) * S0 ∧
        (((ii : ℝ) * BRx.X0 + (jj : ℝ) * BRx.X1 + (ii * jj : ℝ) * BRx.X2) *
            ((rr : ℝ) * BRy.X0 + (tt : ℝ) * BRy.X1 + (rr * tt : ℝ) * BRy.X2) +
          (ee : ℝ) * (((jj : ℝ) * BRx.Y1 + (ii * jj : ℝ) * BRx.Y2) *
            ((tt : ℝ) * BRy.Y1 + (rr * tt : ℝ) * BRy.Y2))) * C0 +
          (((jj : ℝ) * BRx.Y1 + (ii * jj : ℝ) * BRx.Y2) *
            ((rr : ℝ) * BRy.X0 + (tt : ℝ) * BRy.X1 + (rr * tt : ℝ) * BRy.X2) -
            (ee : ℝ) * (((ii : ℝ) * BRx.X0 + (jj : ℝ) * BRx.X1 + (ii * jj : ℝ) * BRx.X2) *
              ((tt : ℝ) * BRy.Y1 + (rr * tt : ℝ) * BRy.Y2))) * S0 ≤
          1 + ((h + (ii : ℝ) * (layR_of_Y h Y).b + (jj : ℝ) * (layR_of_Y h Y).c +
            (ii * jj : ℝ) * (layR_of_Y h Y).a) *
          (h + (rr : ℝ) * (layR_of_Y h Z).b + (tt : ℝ) * (layR_of_Y h Z).c +
            (rr * tt : ℝ) * (layR_of_Y h Z).a)) / h := by
    intro ii jj rr tt hii hjj hrr htt
    have hiiR : (ii : ℝ) = 1 ∨ (ii : ℝ) = -1 := by rcases hii with h | h <;> simp [h]
    have hjjR : (jj : ℝ) = 1 ∨ (jj : ℝ) = -1 := by rcases hjj with h | h <;> simp [h]
    have hrrR : (rr : ℝ) = 1 ∨ (rr : ℝ) = -1 := by rcases hrr with h | h <;> simp [h]
    have httR : (tt : ℝ) = 1 ∨ (tt : ℝ) = -1 := by rcases htt with h | h <;> simp [h]
    obtain ⟨i, hi0, hi1, hi2⟩ := signs4_surj (ii : ℝ) (jj : ℝ) hiiR hjjR
    obtain ⟨j, hj0, hj1, hj2⟩ := signs4_surj (rr : ℝ) (tt : ℝ) hrrR httR
    have hpb := point_bounds_coords hbest hpos e1 e2 f1 f2 hAY.he1 hAY.he2 hAY.he12
      hAY.hc1 hAY.hc2 hAZ.he1 hAZ.he2 hAZ.he12 hcf1 hcf2 C0 S0 ε hform i j
      (phase_bounds hM340 hbest hpos i j)
    dsimp only at hpb
    have hz : ⟪center4 Y, Y i⟫ = h + (ii : ℝ) * lb Y + (jj : ℝ) * lc Y + (ii : ℝ) * (jj : ℝ) * la Y := by
      rw [inner_center_point Y i hh]
      simp only [Fin.sum_univ_three, hi0, hi1, hi2, lb, lc, la, beta4]
      push_cast; ring
    have hz' : ⟪center4 Z, Z j⟫ = h + (rr : ℝ) * lb Z + (tt : ℝ) * lc Z + (rr : ℝ) * (tt : ℝ) * la Z := by
      rw [inner_center_point Z j hhZ]
      simp only [Fin.sum_univ_three, hj0, hj1, hj2, lb, lc, la, beta4]
      push_cast; ring
    have hxx : (∑ a : Fin 3, signs4 i a * ⟪flat4 Y a, e1⟫) =
        (ii : ℝ) * ⟪flat4 Y 0, e1⟫ + (jj : ℝ) * ⟪flat4 Y 1, e1⟫ +
          (ii : ℝ) * (jj : ℝ) * ⟪flat4 Y 2, e1⟫ := by
      simp only [Fin.sum_univ_three, hi0, hi1, hi2]
    have hyy : (∑ a : Fin 3, signs4 i a * ⟪flat4 Y a, e2⟫) =
        (ii : ℝ) * ⟪flat4 Y 0, e2⟫ + (jj : ℝ) * ⟪flat4 Y 1, e2⟫ +
          (ii : ℝ) * (jj : ℝ) * ⟪flat4 Y 2, e2⟫ := by
      simp only [Fin.sum_univ_three, hi0, hi1, hi2]
    have hXX : (∑ a : Fin 3, signs4 j a * ⟪flat4 Z a, f1⟫) =
        (rr : ℝ) * ⟪flat4 Z 0, f1⟫ + (tt : ℝ) * ⟪flat4 Z 1, f1⟫ +
          (rr : ℝ) * (tt : ℝ) * ⟪flat4 Z 2, f1⟫ := by
      simp only [Fin.sum_univ_three, hj0, hj1, hj2]
    have hYY : (∑ a : Fin 3, signs4 j a * ⟪flat4 Z a, f2⟫) =
        (rr : ℝ) * ⟪flat4 Z 0, f2⟫ + (tt : ℝ) * ⟪flat4 Z 1, f2⟫ +
          (rr : ℝ) * (tt : ℝ) * ⟪flat4 Z 2, f2⟫ := by
      simp only [Fin.sum_univ_three, hj0, hj1, hj2]
    rw [hz, hz', hxx, hyy, hXX, hYY] at hpb
    have hX0 : BRx.X0 = ⟪flat4 Y 0, e1⟫ := rfl
    have hX1 : BRx.X1 = ⟪flat4 Y 1, e1⟫ := rfl
    have hX2 : BRx.X2 = ⟪flat4 Y 2, e1⟫ := rfl
    have hY1 : BRx.Y1 = ⟪flat4 Y 1, e2⟫ := rfl
    have hY2 : BRx.Y2 = ⟪flat4 Y 2, e2⟫ := rfl
    have hY0 : (0 : ℝ) = ⟪flat4 Y 0, e2⟫ := hAY.hY0.symm
    have hZ0 : BRy.X0 = ⟪flat4 Z 0, f1⟫ := rfl
    have hZ1 : BRy.X1 = ⟪flat4 Z 1, f1⟫ := rfl
    have hZ2 : BRy.X2 = ⟪flat4 Z 2, f1⟫ := rfl
    have hW1 : BRy.Y1 = ⟪flat4 Z 1, f2⟫ := rfl
    have hW2 : BRy.Y2 = ⟪flat4 Z 2, f2⟫ := rfl
    have hW0 : (0 : ℝ) = ⟪flat4 Z 0, f2⟫ := hAZ.hY0.symm
    have hbY : (layR_of_Y h Y).b = lb Y := rfl
    have hcY : (layR_of_Y h Y).c = lc Y := rfl
    have haY : (layR_of_Y h Y).a = la Y := rfl
    have hbZ : (layR_of_Y h Z).b = lb Z := rfl
    have hcZ : (layR_of_Y h Z).c = lc Z := rfl
    have haZ : (layR_of_Y h Z).a = la Z := rfl
    rw [hbY, hcY, haY, hbZ, hcZ, haZ, hX0, hX1, hX2, hY1, hY2, hZ0, hZ1, hZ2, hW1, hW2]
    rw [hAY.hY0, hAZ.hY0, ← heeR] at hpb
    simp only [mul_zero, zero_add] at hpb
    exact hpb
  refine ⟨h, hHmem, hpos, hHl, hx, hy, ee, heeZ, sgn, hsgnZ, kk, hkkZ,
    C0, S0, C, S, hC0def', hS0def', hCnonneg, hSnonneg, hCS',
    hX0pos, hX0pos', hBx, hBy, hcr, hcm, hproj0, hproj1, hprojPass, hrho1, hrho2,
    hmatrix, hcross⟩

end Sphere.Work.M341.Far.Phase
