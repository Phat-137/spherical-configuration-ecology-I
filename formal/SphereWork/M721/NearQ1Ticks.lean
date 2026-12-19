import SphereWork.M721.FirstNearMatrix
import SphereWork.M721.RootBoxes
import SphereWork.M721.IntervalExtras

/-! Integer-only evaluation of the near-region Q1 tick matrix.
This reconstructs the exact six signed interval pairs from the root
width and the archived formulas, instead of relying on native output.
Linking the evaluator to each real near-region force remains separate. -/
namespace Sphere.Proofs.M721Work.NearQ1Ticks

abbrev I := Dyadic

local instance : Add I := ⟨Dyadic.add⟩
local instance : Sub I := ⟨Dyadic.sub⟩
local instance : Neg I := ⟨Dyadic.neg⟩
local instance : Mul I := ⟨Dyadic.mul⟩
local instance : Div I := ⟨Dyadic.div⟩
local instance (n : Nat) : OfNat I n := ⟨Dyadic.point (Int.ofNat n)⟩

private def C (n : ℤ) : I := tick1000 n
private def sat (t : I) : I := ⟨0,t.hi⟩
private def lo (t : I) : I := ⟨t.lo,t.lo⟩
private def hi (t : I) : I := ⟨t.hi,t.hi⟩
private def sq (t : I) : I := t.squareInterval
private def mag (t : I) : I := ⟨t.magnitude,t.magnitude⟩
private def cosBox (s : I) : I := ((1:I)-sq s).sqrtInterval

abbrev Three := Fin 3 → I
abbrev Six := Fin 6 → I

private def outer (v : Three) : Six :=
  ![sq (v 0),sq (v 1),sq (v 2),v 0*v 1,v 0*v 2,v 1*v 2]

private def cross (x y : Three) : Six :=
  ![2*x 0*y 0,2*x 1*y 1,2*x 2*y 2,x 0*y 1+x 1*y 0,x 0*y 2+x 2*y 0,x 1*y 2+x 2*y 1]

private def rowNorm (M : Six) : I :=
  let n := max (mag (M 0)+mag (M 4)).hi
    (max (mag (M 1)+mag (M 5)).hi (mag (M 2)+mag (M 4)+mag (M 5)).hi)
  ⟨n,n⟩

def firstForceMatrix (dist : I) : IntervalSymmetric3 :=
  let d2 := sq dist
  let d0 := band1000 (-900) 900
  let δ := C 500*d2
  let m0 := ((1:I)/3+d2*(d0-C 500)/2).sqrtInterval
  let a := m0+dist/2
  let b := m0-dist/2
  let u := b+δ.symmetric
  let v := a+δ.symmetric
  let H := δ.symmetric
  let sx := δ.symmetric
  let sy := δ.symmetric
  let sz := δ.symmetric
  let cx := cosBox sx
  let cy := cosBox sy
  let cz := cosBox sz
  let p := u*cx
  let q := v*cy
  let r := b*cz
  let k := (q+r-p)/r
  let l := (q+r)/r
  let m1 := p*(1-p/(q+r))
  let m2 := q*r/(q+r)
  let m := m2+C 150
  let hx := 2*m*k/r-2*p/(q+r)
  let hd := -m*l/r
  let hk := m/sq r+(1:I)/(q+r)
  let phi := hi ((sq hx+sq hd)/(4*(C 500+H*hk)))
  let hp := sat (hi (mag H))*phi
  let db := C 10
  let P : Six := ![m1-m*sq k+C 35+hp,C 35,C 230+hp,0,m*k*l/2,0]
  let N0 : Six := ![C 35+hp,-C 115,C 230+hp,0,0,-m*l/2]
  let N : Six := fun j => if j.val<3 then N0 j+db*cz else N0 j
  let B : Six := fun j => if j.val<3 then -db else 0
  let i := (1:I)-2*sq u
  let j := (1:I)-2*sq v
  let ca := (1:I)-2*sq sx
  let cb := (1:I)-2*sq sy
  let cc := (1:I)-2*sq sz
  let G := hi (2*(sq a+sq b*cc-i*ca-j*cb))
  let Y := lo (j*sq cy)
  let Z0 := lo (-sq r)
  let raw : Six := ![i*sq cx+Y+Z0,Z0,Y+Z0,-Z0,-Y-Z0,Z0]
  let M0 : Six := fun t => raw t+((u*ca/cx)*P t+(v*cb/cy)*N t+(b*sq cz)*B t)
  let err := 2*mag i+3*mag j+4*sq b+
    3*((4*u+a/cx)*rowNorm P+(4*v+a/cy)*rowNorm N+(2*b+a)*db)
  let coef := C 501
  let gm := coef*d2
  let Gmin := 2*(C 600-5*sq coef*hi d2)/(sq coef*hi d2)
  let M : Six := fun t => if t.val<3 then M0 t-sq err*sq gm/Gmin-3*db*b else M0 t
  let h := i*sq cx+j*sq cy-r*(p-q)
  let X : Three := ![-r/h,-(1:I)/h,(j*sq cy+r*q)/h]
  let W : Three := ![k*X 0+(1:I)/r,k*X 1,k*X 2-l]
  let D : Three := ![0,0,1]
  let T : Fin 6 → Six := ![outer X,outer W,outer D,cross X W,cross X D,cross W D]
  let F : Six := fun n =>
    ([0,1,2,3,4,5] : List (Fin 6)).foldl (fun A i => A+M i*T i n)
      (if n.val<2 then (1:I)/G else 0)
  ⟨F 0,F 1,F 2,F 3,F 4,F 5⟩


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
/-- The Lean tick evaluator reconstructs the native source's first six
interval pairs exactly. The equality is checked by ordinary kernel
reduction, and the matrix positivity has an independent integer proof. -/
theorem firstNearQ1Ticks_exact :
    let got := firstForceMatrix (nearRoot 0)
    got.a=firstNearQ1Matrix.a ∧ got.b=firstNearQ1Matrix.b ∧ got.c=firstNearQ1Matrix.c ∧
      got.w=firstNearQ1Matrix.w ∧ got.f=firstNearQ1Matrix.f ∧ got.g=firstNearQ1Matrix.g := by
  decide +kernel

end Sphere.Proofs.M721Work.NearQ1Ticks
