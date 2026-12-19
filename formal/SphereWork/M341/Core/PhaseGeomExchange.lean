-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/PhaseGeomExchange.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereTasks.Part3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# M341 single-point exchange inequality from `bestHeight`

`M338` only records the weak consequence `4 ≤ 8(z + z')`.  The phase
checker (`phase` in `cover.cpp`) needs the stronger single-point exchange
inequality `‖Y_i - Z_j‖² ≤ 8(z_i + z'_j)`, which follows directly from
`bestHeight` by exchanging one point between the two four-point groups.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Work.M341.Far.PhaseGeom
open Sphere Sphere.Tasks

lemma radiiY {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hx : capped8 X) (hn : normalizedFour X Y Z h) (i : Fin 4) :
    ‖Y i‖ = Real.sqrt 3 := by
  obtain ⟨⟨σ, hy, _⟩, _, _⟩ := hn
  rw [hy i, norm_smul, hx.1.1.2 _, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_one]

lemma radiiZ {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hx : capped8 X) (hn : normalizedFour X Y Z h) (j : Fin 4) :
    ‖Z j‖ = Real.sqrt 3 := by
  obtain ⟨⟨σ, _, hz⟩, _, _⟩ := hn
  rw [hz j, norm_smul, hx.1.1.2 _, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_one]

lemma sq_eq_three_of_radii {x : E} (hx : ‖x‖ = Real.sqrt 3) : ‖x‖ ^ 2 = 3 := by
  rw [hx, Real.sq_sqrt (by norm_num)]

lemma castAdd_ne_natAdd (i j : Fin 4) : Fin.castAdd 4 i ≠ Fin.natAdd 4 j := by
  intro h
  have hv := congrArg Fin.val h
  simp [Fin.castAdd, Fin.natAdd] at hv
  omega

lemma norm_sq_exchange_combination (c y z : E) (hy : ‖y‖ ^ 2 = 3) (hz : ‖z‖ ^ 2 = 3) :
    ‖(4 : ℝ) • c - y + z‖ ^ 2
      = 16 * ‖c‖ ^ 2 + 6 - 2 * ⟪y, z⟫ + 8 * (⟪c, z⟫ - ⟪c, y⟫) := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
    mul_pow, hy, hz]
  rw [inner_sub_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  ring

/-- Single-point exchange inequality: exchanging one vertex between the two
layers gives `⟪Y_i, Z_j⟫ ≥ 3 - 4 (⟪c,Y_i⟫ + ⟪-c,Z_j⟫)`. -/
theorem exchange_lower {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hl : bestLayers X Y Z h) (i0 j0 : Fin 4) :
    3 - 4 * (⟪center4 Y, Y i0⟫ + ⟪center4 Z, Z j0⟫) ≤ ⟪Y i0, Z j0⟫ := by
  obtain ⟨hc, hb, hn, hsy, hsz⟩ := hl
  obtain ⟨⟨σ, hy, hz⟩, hh, hneg⟩ := hn
  have hy2 : ‖Y i0‖ ^ 2 = 3 := by
    have h : ‖Y i0‖ = Real.sqrt 3 := by
      rw [hy i0, norm_smul, hc.1.1.2 _, Real.norm_of_nonneg (Real.sqrt_nonneg 3), mul_one]
    rw [h, Real.sq_sqrt (by norm_num)]
  have hz2 : ‖Z j0‖ ^ 2 = 3 := by
    have h : ‖Z j0‖ = Real.sqrt 3 := by
      rw [hz j0, norm_smul, hc.1.1.2 _, Real.norm_of_nonneg (Real.sqrt_nonneg 3), mul_one]
    rw [h, Real.sq_sqrt (by norm_num)]
  -- Define the two four-point index sets.
  let A : Finset (Fin 8) := Finset.univ.image (fun i : Fin 4 => σ (Fin.castAdd 4 i))
  let B : Finset (Fin 8) := Finset.univ.image (fun j : Fin 4 => σ (Fin.natAdd 4 j))
  have hAinj : Set.InjOn (fun i : Fin 4 => σ (Fin.castAdd 4 i)) (↑(Finset.univ : Finset (Fin 4))) := by
    intro a _ b _ hab
    exact Fin.castAdd_injective 4 4 (σ.injective hab)
  have hBinj : Set.InjOn (fun j : Fin 4 => σ (Fin.natAdd 4 j)) (↑(Finset.univ : Finset (Fin 4))) := by
    intro a _ b _ hab
    exact Fin.natAdd_injective 4 4 (σ.injective hab)
  have hAcard : A.card = 4 := by
    dsimp only [A]
    rw [Finset.card_image_of_injective (f := fun i : Fin 4 => σ (Fin.castAdd 4 i))
      Finset.univ (fun a b hab => Fin.castAdd_injective 4 4 (σ.injective hab))]
    simp
  let a0 : Fin 8 := σ (Fin.castAdd 4 i0)
  let b0 : Fin 8 := σ (Fin.natAdd 4 j0)
  have ha0 : a0 ∈ A := by
    dsimp only [A]
    exact Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, rfl⟩
  have hb0 : b0 ∉ A := by
    dsimp only [A]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨i, hi⟩
    exact castAdd_ne_natAdd i j0 (σ.injective hi)
  have hb0' : b0 ∉ A.erase a0 := by
    intro hmem
    exact hb0 (Finset.mem_of_mem_erase hmem)
  let I' : Finset (Fin 8) := insert b0 (A.erase a0)
  have hI'card : I'.card = 4 := by
    dsimp only [I']
    rw [Finset.card_insert_of_notMem hb0', Finset.card_erase_of_mem ha0, hAcard]
  have hI' : I' ∈ fourSubsets := by
    rw [fourSubsets, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hI'card⟩
  -- Sum over A, multiplied by sqrt 3, equals 4 * center4 Y.
  have hA_sum : Real.sqrt 3 • (∑ k ∈ A, X k) = (4 : ℝ) • center4 Y := by
    dsimp only [A]
    rw [Finset.sum_image (f := X) (g := fun i : Fin 4 => σ (Fin.castAdd 4 i)) hAinj]
    rw [Finset.smul_sum]
    have hY : ∑ i : Fin 4, Real.sqrt 3 • X (σ (Fin.castAdd 4 i)) = ∑ i : Fin 4, Y i :=
      Finset.sum_congr rfl (fun i _ => (hy i).symm)
    rw [hY]
    rw [center4, smul_smul]
    norm_num
  have hsumI' : ∑ k ∈ I', X k = (∑ k ∈ A, X k) - X a0 + X b0 := by
    dsimp only [I']
    rw [Finset.sum_insert hb0']
    have h := Finset.sum_erase_add A X ha0
    have h2 : ∑ x ∈ A.erase a0, X x = (∑ x ∈ A, X x) - X a0 := eq_sub_iff_add_eq.mpr h
    rw [h2]
    abel
  have hsum : Real.sqrt 3 • (∑ k ∈ I', X k)
      = (4 : ℝ) • center4 Y - Y i0 + Z j0 := by
    rw [hsumI', smul_add, smul_sub, hA_sum]
    have ha : Real.sqrt 3 • X a0 = Y i0 := by
      dsimp only [a0]
      exact (hy i0).symm
    have hb' : Real.sqrt 3 • X b0 = Z j0 := by
      dsimp only [b0]
      exact (hz j0).symm
    rw [ha, hb']
  have hfour : fourHeight X I' ≤ h := hb.2 I' hI'
  have hnorm : ‖∑ k ∈ I', X k‖ ^ 2 = ‖(4 : ℝ) • center4 Y - Y i0 + Z j0‖ ^ 2 / 3 := by
    have h := congrArg (fun v : E => ‖v‖ ^ 2) hsum
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 3), mul_pow,
      Real.sq_sqrt (by norm_num)] at h
    linarith
  unfold fourHeight at hfour
  rw [hnorm] at hfour
  have hexp := norm_sq_exchange_combination (center4 Y) (Y i0) (Z j0) hy2 hz2
  have hsq : ‖center4 Y‖ ^ 2 = h := hh
  rw [hexp, hsq] at hfour
  have hinner : ⟪center4 Z, Z j0⟫ = -⟪center4 Y, Z j0⟫ := by
    rw [hneg, inner_neg_left]
  rw [hinner]
  linarith

end Sphere.Work.M341.Far.PhaseGeom

namespace Sphere.Work.M341.Far.PhaseGeom
open Sphere Sphere.Tasks

/-- Horizontal (flat) inner product decomposition: subtracting the center
components adds back `z z' / h`. -/
lemma inner_flat_eq {Y Z : Points 4} {h : ℝ}
    (hneg : center4 Z = -center4 Y) (hh : ‖center4 Y‖ ^ 2 = h) (hpos : 0 < h)
    (i j : Fin 4) :
    ⟪Y i - (⟪Y i, center4 Y⟫ / h) • center4 Y,
      Z j - (⟪Z j, center4 Z⟫ / h) • center4 Z⟫
      = ⟪Y i, Z j⟫ + (⟪Y i, center4 Y⟫ * ⟪Z j, center4 Z⟫) / h := by
  have hc : ⟪center4 Y, center4 Y⟫ = h := by
    rw [real_inner_self_eq_norm_sq, hh]
  rw [hneg]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_neg_right, conj_trivial, hc]
  rw [real_inner_comm (center4 Y) (Z j)]
  field_simp
  ring

/-- Inequality (9a) from the paper: the horizontal point inner product is
sandwiched between the single-point exchange lower bound and the `MaxLe`
upper bound.  This is the mathematical input used by the `phase` checker. -/
theorem phase_bounds (hM340 : M340) {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hl : bestLayers X Y Z h) (hpos : 0 < h) (i j : Fin 4) :
    let z := ⟪center4 Y, Y i⟫
    let z' := ⟪center4 Z, Z j⟫
    3 - 4 * (z + z') + z * z' / h ≤
        ⟪Y i - (z / h) • center4 Y, Z j - (z' / h) • center4 Z⟫ ∧
      ⟪Y i - (z / h) • center4 Y, Z j - (z' / h) • center4 Z⟫ ≤ 1 + z * z' / h := by
  obtain ⟨hc, hb, hn, hsy, hsz⟩ := hl
  obtain ⟨⟨σ, hy, hz⟩, hh, hneg⟩ := hn
  have hbl : bestLayers X Y Z h := ⟨hc, hb, ⟨⟨σ, hy, hz⟩, hh, hneg⟩, hsy, hsz⟩
  have hdecomp := inner_flat_eq (Y := Y) (Z := Z) hneg hh hpos i j
  have hlow := exchange_lower (X := X) (Y := Y) (Z := Z) (h := h) hbl i j
  have hup := (hM340 X Y Z h hbl).2.2 i j
  have hz_eq : ⟪center4 Y, Y i⟫ = ⟪Y i, center4 Y⟫ := real_inner_comm _ _
  have hz'_eq : ⟪center4 Z, Z j⟫ = ⟪Z j, center4 Z⟫ := real_inner_comm _ _
  dsimp only
  constructor
  · rw [hz_eq, hz'_eq]
    rw [show ⟪Y i - (⟪Y i, center4 Y⟫ / h) • center4 Y,
        Z j - (⟪Z j, center4 Z⟫ / h) • center4 Z⟫
        = ⟪Y i, Z j⟫ + ⟪Y i, center4 Y⟫ * ⟪Z j, center4 Z⟫ / h from hdecomp]
    have hlow' : 3 - 4 * (⟪Y i, center4 Y⟫ + ⟪Z j, center4 Z⟫) ≤ ⟪Y i, Z j⟫ := by
      simpa [hz_eq, hz'_eq] using hlow
    linarith
  · rw [hz_eq, hz'_eq]
    exact hup

end Sphere.Work.M341.Far.PhaseGeom
