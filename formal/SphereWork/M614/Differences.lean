import SphereWork.M614.InverseXChecks
import SphereWork.M614.InverseYChecks
import SphereWork.M614.LogXChecks
import SphereWork.M614.LogYChecks
import SphereWork.M614.Residual
import SphereWork.M614.Readout
import Mathlib.Tactic.IntervalCases

/-! Comparison of the two rays, with the derivative normalization made explicit. -/
noncomputable section
open scoped RealInnerProductSpace Topology
open Filter
namespace Sphere.Proofs.M614Work
open Sphere.Tasks

theorem inverse_difference {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ} (hm : M610)
    (hr : reducedPent invOne W P) : 2 * phaseDer P 1 = 17066972160 / 371293 := by
  have hd : ∀ k ≤ 9, (InverseX.slope.sub InverseY.slope).val k =
      if k = 9 then 10 * (17066972160 / 371293) else 0 := by
    intro k hk
    rw [Seq4.val_sub]
    interval_cases k <;>
      norm_num [InverseX.slope,InverseY.slope,Seq4.val,Seq4.entries,List.getD,
        Z4.z,Z4.fromInt,Z4.val]
  let v (r : Bool) := if r then poly InverseY.rows.u else poly InverseX.rows.u
  refine read_phase (b := false) hm hr v ?_ ?_
    (ChartRows.energy_limit InverseX.verified InverseY.verified hd)
  · rintro (_|_)
    · exact poly_trial InverseX.verified.trial
    · exact poly_trial InverseY.verified.trial
  · rintro (_|_)
    · exact InverseX.verified.residual
    · exact InverseY.verified.residual

theorem log_difference {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ} (hm : M610)
    (hr : reducedPent (potential true) W P) : 2 * phaseDer P 1 = 1000000 / 81 := by
  have hd : ∀ k ≤ 9, (LogX.slope.sub LogY.slope).val k =
      if k = 9 then 10 * (1000000 / 81) else 0 := by
    intro k hk
    rw [Seq4.val_sub]
    interval_cases k <;>
      norm_num [LogX.slope,LogY.slope,Seq4.val,Seq4.entries,List.getD,
        Z4.z,Z4.fromInt,Z4.val]
  let v (r : Bool) := if r then poly LogY.rows.u else poly LogX.rows.u
  refine read_phase (b := true) hm hr v ?_ ?_
    (ChartRows.energy_limit LogX.verified LogY.verified hd)
  · rintro (_|_)
    · exact poly_trial LogX.verified.trial
    · exact poly_trial LogY.verified.trial
  · rintro (_|_)
    · exact LogX.verified.residual
    · exact LogY.verified.residual

end Sphere.Proofs.M614Work
