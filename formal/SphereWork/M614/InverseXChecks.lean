import SphereWork.M614.InverseX

/-! Verification of the trial polynomial and the exact coefficient identities. -/
namespace Sphere.Proofs.M614Work.InverseX

set_option maxRecDepth 6000
set_option maxHeartbeats 4200000

theorem trial_checked : trialCheck false rows.u = true := by decide +kernel

theorem chart_checked (i : Fin 7) : rows.chartCheck i = true := by
  fin_cases i <;> decide +kernel

theorem edges_checked (i : Fin 7) : rows.inverseCheck i = true := by
  fin_cases i <;> decide +kernel

theorem force_checked (i : Fin 7) : rows.forceCheck false forces i = true := by
  fin_cases i <;> decide +kernel

theorem projection_checked (i : Fin 7) : rows.gradCheck false forces i = true := by
  fin_cases i <;> decide +kernel

theorem energy_checked : Seq4.check 9 (rows.totalSlope false) slope = true := by
  decide +kernel

theorem verified : ChartRows.Checks rows forces false false slope :=
  ⟨trial_checked,chart_checked,edges_checked,force_checked,projection_checked,energy_checked⟩

end Sphere.Proofs.M614Work.InverseX
