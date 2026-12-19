import SphereWork.M728.CoverTree
import SphereWork.M728.AngleGaps

namespace Sphere.Proofs.M728Work

open DInterval

noncomputable section

/-- The six edge entries and three additional terms used by the 4D certificates. -/
def sideAux (x : AngularPoint) : Fin 9 → ℝ :=
  let A := angularCos (x 0)
  let B := angularCos (x 1)
  let L := angularSin (x 0)*angularSin (x 1)
  let P := A*B*angularCos (x 3)
  ![angularCos (x 0+x 0),angularCos (x 1+x 1),A*angularCos (x 2),P+L,P-L,
    B*angularCos (x 2+x 3),angularCos (x 2+x 3),A*angularCos (x 3),B]

/-- Outward interval evaluation in the same multiplication order as the author kernel. -/
def sideEval (C S : DInterval → DInterval) (B : AngularBox) : Fin 9 → DInterval :=
  let u := C (B 0)
  let v := C (B 1)
  let w := mul (S (B 0)) (S (B 1))
  let p := mul (mul u v) (C (B 3))
  ![C (add (B 0) (B 0)),C (add (B 1) (B 1)),mul u (C (B 2)),
    add p w,sub p w,mul v (C (add (B 2) (B 3))),C (add (B 2) (B 3)),
    mul u (C (B 3)),v]

theorem sideEval_sound (C S : DInterval → DInterval)
    (hc : ∀ {A t}, Contains A t → Contains (C A) (angularCos t))
    (hs : ∀ {A t}, Contains A t → Contains (S A) (angularSin t))
    {B : AngularBox} {x : AngularPoint} (hx : inBox B x) (i : Fin 9) :
    Contains (sideEval C S B i) (sideAux x i) := by
  have hu := hc (hx 0)
  have hv := hc (hx 1)
  have hw := contains_mul (hs (hx 0)) (hs (hx 1))
  have hx' := hc (hx 2)
  have hy := hc (hx 3)
  have hp := contains_mul (contains_mul hu hv) hy
  have hxy := hc (contains_add (hx 2) (hx 3))
  fin_cases i
  · exact hc (contains_add (hx 0) (hx 0))
  · exact hc (contains_add (hx 1) (hx 1))
  · exact contains_mul hu hx'
  · exact contains_add hp hw
  · exact contains_sub hp hw
  · exact contains_mul hv hxy
  · exact hxy
  · exact contains_mul hu hy
  · exact hv

theorem sideAux_edge (x : AngularPoint) (i : Fin 6) :
    sideAux x (Fin.castLE (by decide : 6 ≤ 9) i) = sideDot (x 0) (x 1) (x 2) (x 3) i := by
  fin_cases i <;> simp [sideAux,sideDot,two_mul]

theorem sideAux_moments (x : AngularPoint) :
    sideCentroid (x 0) (x 1) (x 2) (x 3) = sideAux x 6+2*sideAux x 7+sideAux x 8 ∧
    sideAxialMoment (x 0) (x 1) = 1/6 - sideAux x 0 - sideAux x 1/2 := by
  simp [sideAux,sideCentroid,sideAxialMoment,two_mul,add_mul]

end
end Sphere.Proofs.M728Work
