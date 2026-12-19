import SphereWork.M721.NearHigherCert

/-! Higher-degree kernel checks for near-region roots 0 through 9. -/
namespace Sphere.Proofs.M721Work.TickForce

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem nhOk0 : nearHigherOk (nearRoot 0) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem nhOk1 : nearHigherOk (nearRoot 1) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem nhOk2 : nearHigherOk (nearRoot 2) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem nhOk3 : nearHigherOk (nearRoot 3) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem nhOk4 : nearHigherOk (nearRoot 4) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem nhOk5 : nearHigherOk (nearRoot 5) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem nhOk6 : nearHigherOk (nearRoot 6) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem nhOk7 : nearHigherOk (nearRoot 7) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem nhOk8 : nearHigherOk (nearRoot 8) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem nhOk9 : nearHigherOk (nearRoot 9) = true := by decide +kernel

end Sphere.Proofs.M721Work.TickForce
