import SphereTasks.Part5
import SphereTasks.CubeDeficit
import SphereWork.M576.Uniform

/-!
# Recovery of the twelve contacts, §8.12.5

We use finite differences between a minimizer and a competitor on the same
ray of parity differences. This avoids differentiating a local inverse.
The dilation, the diagonal loss, all three contact losses and the displacement
from the projection are controlled together by one normalization. The only
use of the rate on the exponent is in bounding the first derivative of the
remainder after the quadratic moment. The zero exponent is included.

* Box, Sample, RayLimit and Close construct the competitor. The remaining
  sixteen edges have strict slack in the limit.
* Travel and Remainder control the perturbation. Cost uses the diagonal
  entries of the frame to give a nonpositive upper bound on the first
  variation in the limit.
* Slope and Slack identify the limiting contact losses. Rigidity gives
  coefficients 16, 16 and 64, recovers all twelve linearized edge
  equations, and uses M572 to eliminate the residual velocity.

The auxiliary files name the sources adapted from @inertia42's M575 and
M578 (PRs #845 and #843), under CC BY-NC 4.0. See LICENSE and NOTICE.md.
-/

namespace Sphere.Proofs
open Sphere.Tasks M576Work Filter
open scoped Topology

theorem verifiedM576 (hM572 : M572) (hM575 : M575) : M576 := by
  intro s hs η hη
  obtain ⟨t,ht,exclude⟩ := uniform hM572
  obtain ⟨δ,hd,reg⟩ := regular_near
  let r := min (min η δ) (min t (core 2))
  have hr : 0 < r := lt_min (lt_min hη hd) (lt_min ht core_pos)
  have re : r ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have rd : r ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have rt : r ≤ t := (min_le_right _ _).trans (min_le_left _ _)
  have rc : r ≤ core 2 := (min_le_right _ _).trans (min_le_right _ _)
  have he : Tendsto (fun e => e) small (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [hM575 s hs r hr,self_mem_nhdsWithin,he.eventually_lt_const ht,
    he.eventually_lt_const (by norm_num : (0:ℝ) < 1/3),(small_rate hs).eventually_lt_const ht]
    with ε loc pos es eq rate
  change 0 < ε at pos
  intro X hX
  obtain ⟨Y,xy,ny,_,ca,cd⟩ := loc X hX
  change ‖scaledA ε Y - axis‖ < r at ca
  change ‖scaledD ε Y - core‖ < r at cd
  refine ⟨Y,xy,⟨ny.1,ny.2.trans_le re⟩,?_,cd.trans_le re⟩
  by_contra bad
  have qpos : 0 < 1/3-ε := sub_pos.mpr eq
  obtain ⟨u,hu,ray⟩ := ray_exists qpos (by linarith) (nonzero (cd.trans_le rc))
  let x : Sample := ⟨Y,ε,s ε,u⟩
  have hx : x.Good := ⟨pos,qpos,hu,ray,reg (ny.2.trans_le rd),ny.1,transport xy hX,bad⟩
  apply exclude x
  rw [← dist_eq_norm] at ca cd
  exact ⟨hx,es,ny.2.trans_le rt,ca.trans_le rt,cd.trans_le rt,rate⟩

end Sphere.Proofs
