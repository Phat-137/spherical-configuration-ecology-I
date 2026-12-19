import SphereWork.M714.Sharp
import SphereWork.M714.Special
import SphereWork.M714.Basis

namespace Sphere.M714Work.Moving
open Sphere.Tasks Sphere.M715
set_option maxHeartbeats 2400000

noncomputable def principalG (a b m H G L r u v D η : ℝ) :=
  let ell := (u+v)/2
  let B := η*G/(2*m)
  let e := η*(a+b)/(2*m)
  let U := L-2*a*B
  let J := m-2*b*e-H*((1-L)*H)/m+2*(G*H)*B*H
  normalWeights a b m H G L B (1/(2*m)) e (1/2) 1 r ell D (-U/r)
    (mean1 U J ell D u v) (diff1 U J H ell D u v)

theorem normal (a b m H G L D : ℝ) (n : Nat) (hn : n ≠ 16) (hm : 0 < m)
    (hr : 0 < 1-a^2-(L*H)^2)
    (hu : 0 < 1-(b+G*H)^2-(m-(1-L)*H)^2)
    (hv : 0 < 1-(b-G*H)^2-(m+(1-L)*H)^2)
    (hd : H*D = (F (b+G*H) (m-(1-L)*H) - F (b-G*H) (m+(1-L)*H))/2) :
    let k := (1-L)*H
    let d := G*H
    let h := L*H
    let s := move n a b m H G
    weights (oneFixed a b m h k d) (velocity a b m h k d s.da s.db s.dm s.dh s.dk s.dd) =
      principalG a b m H G L (F a h) (F (b+d) (m-k)) (F (b-d) (m+k)) D ((n:ℝ)/2) := by
  let B := ((n:ℝ)/2)*G/(2*m)
  let e := ((n:ℝ)/2)*(a+b)/(2*m)
  let U := L-2*a*B
  let J := m-2*b*e-H*((1-L)*H)/m+2*(G*H)*B*H
  let r := F a (L*H)
  let u := F (b+G*H) (m-(1-L)*H)
  let v := F (b-G*H) (m+(1-L)*H)
  let ell := (u+v)/2
  have eqU : normU b m G L B (1/(2*m)) e (1/2) = U := by
    unfold normU U B e; field_simp; ring
  have eqJ : normJ b m H G L B (1/(2*m)) e (1/2) = J := by
    unfold normJ J; ring
  have eqR : -normW a L B 1/(4*r) = -U/r := by unfold normW U; ring
  obtain ⟨dr,du,dv⟩ := normalized_speeds a b m H G L B (1/(2*m)) e (1/2) 1 D hr hu hv hd
  rw [eqU,eqJ] at du dv
  rw [eqR] at dr
  have eu : u = ell+H*D := by unfold ell; change H*D=(u-v)/2 at hd; rw [hd]; ring
  have ev : v = ell-H*D := by unfold ell; change H*D=(u-v)/2 at hd; rw [hd]; ring
  have he := weights_normal a b m H G L B (1/(2*m)) e (1/2) 1 r ell D (-U/r)
    (mean1 U J ell D u v) (diff1 U J H ell D u v) hr hu hv rfl eu ev dr du dv
  simp only [move,hn,ite_false,show -H/(2*m) = -H*(1/(2*m)) by ring]
  exact he

end Sphere.M714Work.Moving
