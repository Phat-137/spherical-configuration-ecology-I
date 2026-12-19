import SphereWork.M721.NearQ1Ticks

/-! The near-region first-degree matrices are evaluated by Lean on all
20 original grid roots. These checks certify the integer matrix data;
the real force transfer and different-degree cases are separate. -/
namespace Sphere.Proofs.M721Work.NearQ1Ticks

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem all_near_Q1_integer_positive (i : Fin 20) :
    integerPosCert (firstForceMatrix (nearRoot i)) := by
  have h : ∀ j : Fin 20, integerPosCert (firstForceMatrix (nearRoot j)) := by
    decide +kernel
  exact h i

end Sphere.Proofs.M721Work.NearQ1Ticks
