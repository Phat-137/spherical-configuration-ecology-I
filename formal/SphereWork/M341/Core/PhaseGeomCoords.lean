-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/PhaseGeomCoords.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereTasks.Part3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# M341 adapted-coordinate identities for `Basis.init`

For three vectors `w 0,w 1,w 2` expanded in an orthonormal pair `e1,e2`,
the Gram entries `R i j = ⟪w i,w j⟫` are expressed through the coordinates
`X i = ⟪w i,e1⟫`, `Y i = ⟪w i,e2⟫`.  With `Y 0 = 0` this yields the
identities required by `basisInitF_sound` in m7's `PhaseOuter.lean`.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Work.M341.Far.PhaseGeom
open Sphere Sphere.Tasks

lemma coord_inner {e1 e2 : E} (he1 : ‖e1‖ = 1) (he2 : ‖e2‖ = 1) (h12 : ⟪e1, e2⟫ = 0)
    (u v : E) (hu : u = ⟪u, e1⟫ • e1 + ⟪u, e2⟫ • e2)
    (hv : v = ⟪v, e1⟫ • e1 + ⟪v, e2⟫ • e2) :
    ⟪u, v⟫ = ⟪u, e1⟫ * ⟪v, e1⟫ + ⟪u, e2⟫ * ⟪v, e2⟫ := by
  have h21 : ⟪e2, e1⟫ = 0 := by rw [real_inner_comm]; exact h12
  rw [hv, hu]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    conj_trivial, real_inner_self_eq_norm_sq, he1, he2, h12, h21]
  ring

/-- All coordinate identities of `Basis.init` for a layer whose flat axes
`w i` are expanded in the orthonormal pair `e1,e2`. -/
theorem coord_identities {e1 e2 : E} (he1 : ‖e1‖ = 1) (he2 : ‖e2‖ = 1)
    (h12 : ⟪e1, e2⟫ = 0)
    (w : Fin 3 → E) (hexp : ∀ i, w i = ⟪w i, e1⟫ • e1 + ⟪w i, e2⟫ • e2)
    (hY0 : ⟪w 0, e2⟫ = 0) :
    let X : Fin 3 → ℝ := fun i => ⟪w i, e1⟫
    let Y : Fin 3 → ℝ := fun i => ⟪w i, e2⟫
    let R : Fin 3 → Fin 3 → ℝ := fun i j => ⟪w i, w j⟫
    R 0 0 = X 0 ^ 2 ∧
    R 0 1 = X 0 * X 1 ∧
    R 0 2 = X 0 * X 2 ∧
    R 1 1 = X 1 ^ 2 + Y 1 ^ 2 ∧
    R 1 2 = X 1 * X 2 + Y 1 * Y 2 ∧
    R 2 2 = X 2 ^ 2 + Y 2 ^ 2 ∧
    R 0 0 * (R 0 0 - R 1 1 - R 2 2) + 2 * (R 0 1 ^ 2 + R 0 2 ^ 2)
      = R 0 0 * ((X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) - (Y 0 ^ 2 + Y 1 ^ 2 + Y 2 ^ 2)) ∧
    2 * (X 1 * Y 1 + X 2 * Y 2) = 2 * (X 0 * Y 0 + X 1 * Y 1 + X 2 * Y 2) := by
  intro X Y R
  have hgram : ∀ i j : Fin 3, R i j = X i * X j + Y i * Y j := by
    intro i j
    exact coord_inner he1 he2 h12 (w i) (w j) (hexp i) (hexp j)
  have h00 : R 0 0 = X 0 ^ 2 + Y 0 ^ 2 := by simpa [sq] using hgram 0 0
  have h01 : R 0 1 = X 0 * X 1 + Y 0 * Y 1 := hgram 0 1
  have h02 : R 0 2 = X 0 * X 2 + Y 0 * Y 2 := hgram 0 2
  have h11 : R 1 1 = X 1 ^ 2 + Y 1 ^ 2 := by simpa [sq] using hgram 1 1
  have h12' : R 1 2 = X 1 * X 2 + Y 1 * Y 2 := hgram 1 2
  have h22 : R 2 2 = X 2 ^ 2 + Y 2 ^ 2 := by simpa [sq] using hgram 2 2
  have hY0' : Y 0 = 0 := hY0
  refine ⟨?_, ?_, ?_, h11, h12', h22, ?_, ?_⟩
  · rw [h00, hY0']; ring
  · rw [h01, hY0']; ring
  · rw [h02, hY0']; ring
  · rw [h00, h01, h02, h11, h22, hY0']; ring
  · rw [hY0']; ring

/-- The `p0` identity `(U - L/h) b - 2 c a = X0 (b X0 + c X1 + a X2)`. -/
lemma p0_coord (X0 X1 X2 b c a U L h R00 R01 R02 : ℝ)
    (hh : h ≠ 0) (hX0ne : X0 ≠ 0) (hL : L = b ^ 2 + c ^ 2 + a ^ 2)
    (hR00 : R00 = U - b ^ 2 / h)
    (hR01 : R01 = -a - b * c / h)
    (hR02 : R02 = -c - a * b / h)
    (hX0 : R00 = X0 ^ 2) (hX01 : R01 = X0 * X1) (hX02 : R02 = X0 * X2) :
    (U - L / h) * b - 2 * c * a = X0 * (b * X0 + c * X1 + a * X2) := by
  have hU : U = X0 ^ 2 + b ^ 2 / h := by
    rw [← hX0]; linarith
  have h01 : -a - b * c / h = X0 * X1 := by
    rw [← hX01]; exact hR01.symm
  have h02 : -c - a * b / h = X0 * X2 := by
    rw [← hX02]; exact hR02.symm
  have hX1 : X1 = (-a - b * c / h) / X0 := by
    rw [eq_div_iff hX0ne]; linarith
  have hX2 : X2 = (-c - a * b / h) / X0 := by
    rw [eq_div_iff hX0ne]; linarith
  rw [hL, hU, hX1, hX2]
  field_simp [hh, hX0ne]
  ring

/-- The `py` identity `c Y1 + a Y2 = b Y0 + c Y1 + a Y2`. -/
lemma py_coord (Y0 Y1 Y2 b c a : ℝ) (hY0 : Y0 = 0) :
    Y1 * c + Y2 * a = b * Y0 + c * Y1 + a * Y2 := by
  rw [hY0]; ring

end Sphere.Work.M341.Far.PhaseGeom
