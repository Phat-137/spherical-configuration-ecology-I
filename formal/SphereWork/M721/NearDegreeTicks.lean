import SphereWork.M721.ForceDegreeTicks

/-! The near case uses the same finite and tail evaluator, with the
different quadratic compensation from (2). This does not recompute
the separate, already checked twenty near first-degree matrices. -/
namespace Sphere.Proofs.M721Work.TickForce

def nearSeed (dist : I) : Option BoxSeed := do
  let d2 := sq dist
  let delta := c 500*d2
  let m ← root (((1:I).div 3)+(d2*(band1000 (-900) 900-c 500)).div 2)
  let a := m+dist.div 2
  let b := m-dist.div 2
  return ⟨a,b,b+sym delta,a+sym delta,sym delta,delta,delta,delta,2*delta,2*delta⟩

def nearCompensation (o : Prepared) : Option Compensation := do
  let s := o.S
  let p := s.u*o.cx
  let q := s.v*o.cy
  let r := s.b*o.cz
  let k ← posDiv (q+r-p) r
  let ell ← posDiv (q+r) r
  let m1 := p*(1-(← posDiv p (q+r)))
  let m2 ← posDiv (q*r) (q+r)
  let m := m2+c 150
  let hx := (← posDiv (2*m*k) r)-(← posDiv (2*p) (q+r))
  let hd ← posDiv (-m*ell) r
  let hk := (← posDiv m (sq r))+(← posDiv 1 (q+r))
  let phi := hi (← posDiv (sq hx+sq hd) (4*(c 500+s.H*hk)))
  let hp := rel (hi (mag s.H))*phi
  let db := c 10
  let P : Six := ![m1-m*sq k+c 35+hp,c 35,c 230+hp,0,(m*k*ell).div 2,0]
  let N0 : Six := ![c 35+hp,-c 115,c 230+hp,0,0,(-m*ell).div 2]
  let N : Six := fun j => if j.val<3 then N0 j+db*o.cz else N0 j
  let B : Six := fun j => if j.val<3 then -db else 0
  return ⟨P,N,B⟩

def nearDegrees (dist : I) : Option ForceTables := do
  let S ← nearSeed dist
  let O ← prepare S
  let F ← nearCompensation O
  forceTables O F

def nearHigherPass (dist : I) : Bool :=
  match nearDegrees dist with
  | none => false
  | some B => finitePass B true 49 && tailPass B true 50

end Sphere.Proofs.M721Work.TickForce
