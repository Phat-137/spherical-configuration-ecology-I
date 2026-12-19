import SphereTasks.Part4
import SphereTasks.Part7
import SphereWork.M734.Complete
import SphereWork.M734.Mirror

/-!
# Lemma 10.17, one common height throughout region III

The high-power argument is adapted from @inertia42's M730 (PR #870),
https://github.com/Phat-137/spherical-configuration-ecology-I/tree/1c376bde395b0a9013656d506d9f6e73ee6629de/formal/SphereWork/M730
under CC BY-NC 4.0. See LICENSE and NOTICE.md. The auxiliary files in
SphereWork/M734 specialize that argument and retain the relevant data.
The earlier sources for Digits and Packed are named in those files.

* Chart works directly on the closed region, with either sign of h.
  The upper bounds on b and on pairwise inner products are weak.
* Select uses the exact height formula and a continuous fixed point.
  Complete proves the height is at least 0.304. This removes the lower
  endpoint regime and the need to exclude the two middle boxes.
* Panels, Certificate and Cover check the inequalities with integer
  arithmetic. Tables restricts the tree to 48 interior panels and
  16 panels at 1/3. The retained panels have their original numbers.
  Each includes all real and integer endpoints stated in the leaf.
* Mirror uses the original labelling to identify the two fixed points.
  M423 and M426 then give strictness at four for the same comparison
  height as the high powers.
-/

namespace Sphere.Proofs
open Sphere.Tasks
open M734Work

theorem verifiedM734 (hM416 : M416) (hM423 : M423) (hM426 : M426) (hM428 : M428) : M734 := by
  intro c a b m h k d
  dsimp only
  intro hc hh hm ho
  have hg := Chart.read_valid c a b m h k d hc hh hm
  rw [← Chart.read_pts] at hc ho ⊢
  obtain ⟨l,hl,hu,hp⟩ := MatrixBound.comparison hM428 hg hc
  exact M734Work.combine hM416 hM423 hM426 hc ho hl hu hp

end Sphere.Proofs
