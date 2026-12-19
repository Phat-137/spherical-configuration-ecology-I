import SphereWork.M715.Freeze

noncomputable section
namespace Sphere.M715.Folded
set_option maxHeartbeats 800000
/-- For the variation preserving the two same-side inner products,
    the mean of the two endpoint speeds equals the Cramer solution. -/
theorem meanSpeed (d f H p q x L : ℝ)
    (e0 : d*x+H^2*f*L=p) (e1 : f*x+d*L=q)
    (hp : 0 < d+H*f) (hm : 0 < d-H*f) :
    x = ((p+H*q)/(d+H*f)+(p-H*q)/(d-H*f))/2 := by
  have ep : (p+H*q)/(d+H*f)=x+H*L := by
    apply (div_eq_iff hp.ne').2
    rw [← e0, ← e1]
    ring
  have em : (p-H*q)/(d-H*f)=x-H*L := by
    apply (div_eq_iff hm.ne').2
    rw [← e0, ← e1]
    ring
  rw [ep,em]
  ring

/-- The same Cramer equations also give U and J without subtracting the
    intervals for m L and (1-R)x. -/
theorem fromFreeze (a b m H R A r ell delta : ℝ)
    (hr : 0 < r)
    (hd : 0 < det0 (r*m-A*H*H*delta) (-(r*(1-R)+A*ell)) H) :
    let D0 := r*m-A*H*H*delta
    let D1 := -(r*(1-R)+A*ell)
    let A0 := a*ell+r*b
    let A1 := a*delta+r*R
    let x := freezeX D0 D1 H A0 A1
    let L := freezeL D0 D1 H A0 A1
    let X := A*x/r
    let Y := (a+H^2*A*L)/r
    normU b m R 0 L 1 x = 2*(ell*X+delta*Y) ∧
    normJ b m H R 0 L 1 x = 2*(ell*Y+H^2*delta*X) := by
  intro D0 D1 A0 A1 x L X Y
  obtain ⟨f,g⟩ := freeze_line D0 D1 H A0 A1 hd
  change D0*x+H^2*D1*L=A0 at f
  change D1*x+D0*L=A1 at g
  simp only [D0,D1,A0,A1] at f g
  unfold normU normJ X Y
  constructor
  · field_simp
    linear_combination g
  · field_simp
    linear_combination f

/-- Cancellation of the product derivative, using V = u v. -/
theorem cancellation (ell delta H V X Y U J c : ℝ)
    (he : 0 < ell) (hv : 0 < V) (v : V = ell^2-H^2*delta^2)
    (hc : c = 2*ell*delta)
    (hu : U = 2*(ell*X+delta*Y))
    (hj : J = 2*(ell*Y+H^2*delta*X)) :
    c*(J-U*H^2*c/(2*ell^2))/V = 4*delta*Y := by
  rw [div_eq_iff hv.ne',hc,hu,hj,v]
  field_simp
  ring

theorem endpointDerivatives (K x ell delta X Y U adj : ℝ)
    (hu : U = 2*(ell*X+delta*Y)) (ha : adj = 4*delta*Y) :
    4*K*x+adj = 4*(K*x+delta*Y) ∧
    2*U+4*K*x-adj = 4*(ell*X+K*x) := by
  rw [ha,hu]
  constructor <;> ring

theorem traceDiff (a b m R H h : ℝ) :
    (1+2*a^2+4*(b^2+(R*H)^2)) - (2*h^2+4*(m^2+((1-R)*H)^2)) =
    1+2*a^2+4*(b^2-m^2+H^2*(2*R-1))-2*h^2 := by ring

theorem firstMoment (R Fxx Fyy Fzz Fxy K x M U y : ℝ)
    (hu : U=2*(M-K*x-R)) :
    4*(R*(Fxx-Fzz)+(K*x-M)*(Fyy-Fzz)+Fxy*y) =
    4*(R*(Fxx-Fyy)-U*(Fyy-Fzz)/2+Fxy*y) := by
  rw [hu]
  ring

#print axioms meanSpeed
#print axioms fromFreeze
#print axioms cancellation
#print axioms endpointDerivatives
#print axioms traceDiff
#print axioms firstMoment
end Sphere.M715.Folded
