import SphereTasks.Part1B
import SphereTasks.Part5
import SphereWork.M573.Local
import SphereWork.M573.Section

/-!
Two scales at the cube, §8.12.3. A direct comparison of the three
signed-mean coordinates uses the strict gap below 20/3 + 48 ε².
This avoids a second layer analysis after localization by M571.
-/

open scoped Topology
open Filter Sphere.Work.M573

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM573 (hM122 : M122) (hM569 : M569) (hM570 : M570) (hM571 : M571) (hM572 : M572) : M573 := by
  -- M570 stays in the fixed interface. The direct frame estimate supersedes the second use.
  clear hM570
  intro s hs
  obtain ⟨β,hβ,δ,hδ,hready⟩ := ready_near hM572
  refine ⟨C β,positive_C hβ,?_⟩
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < 1 ∧ ε < (β/5000)^2 := by
    have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    exact he.and (((gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and
      ((gt_mem_nhds (by positivity : (0:ℝ) < (β/5000)^2)).filter_mono nhdsWithin_le_nhds))
  filter_upwards [hsmall, hM569 s hs 1 one_pos, hM571 s hs (δ/4) (by positivity)]
    with ε hε hm hnear
  intro X hx
  obtain ⟨Y,hY,hS,hδY⟩ := section_near hδ (hnear X hx)
  have hcap := move_cap hY hx.1
  have hmoment : moment Y 2 < 20/3 + 48*ε^2 := by
    rw [move_moment hY]
    exact moment_lt hε.1 hε.2.1 (hm.2 X hx).1
  have hcheap := cheap_moment hM122 hcap.1.2 hmoment
  have hr := Real.sqrt_pos_of_pos hε.1
  have hr1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using hε.2.1.le⟩
  have hrβ : Real.sqrt ε ≤ β/5000 := Real.sqrt_le_iff.mpr ⟨by positivity,hε.2.2.le⟩
  refine ⟨Y,((shape_eq_iff _ _).mpr hY).symm,?_⟩
  have he := Real.sq_sqrt hε.1.le
  rw [← he] at hcap hcheap
  simpa only [he] using local_bounds hβ hr hr1 hrβ hcap hS hcheap (hready hδY)

end Sphere.Proofs
