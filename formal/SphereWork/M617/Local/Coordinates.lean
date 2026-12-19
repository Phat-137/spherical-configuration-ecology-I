/- Adapted from @inertia42, formal/SphereWork/M625/Coordinates.lean
   at c252f461427af084ff1fab56f4d4961810c2d68f (CC BY-NC 4.0).
   Use the actual M617 stable-block computation for the coordinate table. -/
/-
Adapted for M625 by @inertia42 from the author's M624 (PR #847).
Source at f5edba43636fdfc01f2112b239112d0ee94006fa, formal/SphereWork/M624/Coordinates.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/847
CC BY-NC 4.0, see LICENSE and NOTICE.md. This module is relocated to M625.
-/
/-
Adapted by @inertia42 from @Fenyutanchan's M610 (PR #807) in this project,
formal/SphereWork/M610/ at 49a0b18657115d659975d253bac5a0cf8c05683c.
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/807
CC BY-NC 4.0, see LICENSE and NOTICE.md in the repository root.
The coordinate table and derivative computations are from Trig and Expand.
Only the critical-mode coordinates and first variation from Final and Ident
are needed here.
-/
import SphereWork.M617.Base.Final
import Mathlib.Tactic.FunProp

noncomputable section
open scoped RealInnerProductSpace
namespace Sphere.M617.Local
open Sphere Sphere.Tasks

export Sphere.M617.Base (xyz_apply0 xyz_apply1 xyz_apply2 ip inner_xyz ext3
  r5 c1 c2 s1 s2 r5_sq s1_sq B bip_eq cs1 cs2 norm_xyz_sq c1_lt c2_lt cm_eq)

open Sphere.M617.Base in
theorem edge_le {i j : Fin 7} (h : i < j) : ⟪bipyramid i,bipyramid j⟫ ≤ pentCos := by
  rw [bip_eq]
  have hp : 0 < c1 := by unfold c1; linarith [r5_bounds.1]
  have hf : c2 < 0 := by unfold c2; linarith [r5_pos]
  change _ ≤ c1
  fin_cases i <;> fin_cases j <;> try (exfalso; exact (by decide : ¬ _) h)
  · exact ipB_0_1.le.trans ((by norm_num : (-1:ℝ) ≤ 0).trans hp.le)
  · exact ipB_0_2.le.trans hp.le
  · exact ipB_0_3.le.trans hp.le
  · exact ipB_0_4.le.trans hp.le
  · exact ipB_0_5.le.trans hp.le
  · exact ipB_0_6.le.trans hp.le
  · exact ipB_1_2.le.trans hp.le
  · exact ipB_1_3.le.trans hp.le
  · exact ipB_1_4.le.trans hp.le
  · exact ipB_1_5.le.trans hp.le
  · exact ipB_1_6.le.trans hp.le
  · exact ipB_2_3.le
  · exact ipB_2_4.le.trans (hf.le.trans hp.le)
  · exact ipB_2_5.le.trans (hf.le.trans hp.le)
  · exact ipB_2_6.le
  · exact ipB_3_4.le
  · exact ipB_3_5.le.trans (hf.le.trans hp.le)
  · exact ipB_3_6.le.trans (hf.le.trans hp.le)
  · exact ipB_4_5.le
  · exact ipB_4_6.le.trans (hf.le.trans hp.le)
  · exact ipB_5_6.le

end Sphere.M617.Local
