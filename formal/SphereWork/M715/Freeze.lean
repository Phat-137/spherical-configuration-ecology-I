import SphereWork.M715.NormalWeights
noncomputable section
namespace Sphere.M715

def det0 (D0 D1 H : ℝ) := D0^2-H^2*D1^2
def freezeX (D0 D1 H A0 A1 : ℝ) := (A0*D0-H^2*A1*D1)/det0 D0 D1 H
def freezeL (D0 D1 H A0 A1 : ℝ) := (A1*D0-A0*D1)/det0 D0 D1 H

theorem freeze_line (D0 D1 H A0 A1 : ℝ) (hd : 0 < det0 D0 D1 H) :
    let x := freezeX D0 D1 H A0 A1
    let L := freezeL D0 D1 H A0 A1
    D0*x + H^2*D1*L = A0 ∧ D1*x + D0*L = A1 := by
  unfold freezeX freezeL
  constructor <;> field_simp <;> unfold det0 <;> ring

set_option maxHeartbeats 1800000 in
theorem freeze_same_side (a b m H R A r ell delta u v : ℝ)
    (hu : 0 < u) (hv : 0 < v) (hr : u*v = ell^2-H^2*delta^2)
    (hd : 0 < det0 (r*m-A*H*H*delta) (-(r*(1-R)+A*ell)) H) :
    let D0 := r*m-A*H*H*delta
    let D1 := -(r*(1-R)+A*ell)
    let A0 := a*ell+r*b
    let A1 := a*delta+r*R
    let x := freezeX D0 D1 H A0 A1
    let L := freezeL D0 D1 H A0 A1
    let U := normU b m R 0 L 1 x
    let J := normJ b m H R 0 L 1 x
    let l := mean1 U J ell delta u v
    let g := diff1 U J H ell delta u v
    (-A*x+r*l=0 ∧ -A*x-r*l = -2*A*x ∧
     -A*H*L*H-a+r*g=0 ∧ -(-A*H*L*H-a)+r*g = 2*(a+A*H*L*H)) := by
  let D0 := r*m-A*H*H*delta
  let D1 := -(r*(1-R)+A*ell)
  let A0 := a*ell+r*b
  let A1 := a*delta+r*R
  let x := freezeX D0 D1 H A0 A1
  let L := freezeL D0 D1 H A0 A1
  let U := normU b m R 0 L 1 x
  let J := normJ b m H R 0 L 1 x
  obtain ⟨f,g⟩ := freeze_line D0 D1 H A0 A1 hd
  change D0*x + H^2*D1*L = A0 at f
  change D1*x + D0*L = A1 at g
  simp only [D0,D1,A0,A1] at f g
  have l : r*mean1 U J ell delta u v = A*x := by
    unfold mean1 U J normU normJ
    field_simp
    linear_combination ell*g - delta*f - A*x*hr
  have n : r*diff1 U J H ell delta u v = a+A*H*L*H := by
    unfold diff1 U J normU normJ
    field_simp
    linear_combination ell*f - H^2*delta*g - (a+A*H*L*H)*hr
  dsimp only
  rw [l,n]
  exact ⟨by ring,by ring,by ring,by ring⟩

end Sphere.M715
