import SphereWork.M714.Reduction
namespace Sphere.M714Work
set_option maxHeartbeats 1600000

/-- The four independent evaluations of the two cross inner products.
A disjoint pair of enclosures excludes the cell. -/
theorem cross_identities {b m d k u v : ℝ}
    (hu : u^2 = 1-(b+d)^2-(m-k)^2)
    (hv : v^2 = 1-(b-d)^2-(m+k)^2) :
    let V := u*v
    let D := b^2-d^2-m^2+k^2-V
    let Z := b^2-d^2-m^2+k^2+V
    let q := (u-v)/2
    D = -1+2*(b^2+k^2+q^2) ∧ Z = 1-2*(d^2+m^2+q^2) ∧ D = Z-2*V := by
  dsimp only
  refine ⟨?_,?_,by ring⟩
  · linear_combination -hu/2 - hv/2
  · linear_combination hu/2 + hv/2

theorem endpoints (a b m H L G r u v : ℝ) :
    let h := H*L
    let k := H*(1-L)
    let d := H*G
    let p := -a*b-h*k
    let c := m*L-a*G
    let ell := (u+v)/2
    let delta := (u-v)/2
    (p+r*ell)+(H*c+r*delta) = -a*(b+d)+h*(m-k)+r*u ∧
    (p+r*ell)-(H*c+r*delta) = -a*(b-d)-h*(m+k)+r*v ∧
    (p-r*ell)+(H*c-r*delta) = -a*(b+d)+h*(m-k)-r*u ∧
    (p-r*ell)-(H*c-r*delta) = -a*(b-d)-h*(m+k)-r*v := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem slope_values {a b m H G L r u v : ℝ}
    (hu : u^2 = 1-(b+G*H)^2-(m-(1-L)*H)^2)
    (hv : v^2 = 1-(b-G*H)^2-(m+(1-L)*H)^2)
    (h : 0 < H) (pos : 0 < u+v) :
    let R := r/((u+v)/2)
    let c := m*L-a*G
    let delta := (u-v)/(2*H)
    c+r*delta = m-G*(a+b*R)+m*(1-L)*(R-1) ∧
    c-r*delta = m-G*(a-b*R)-m*(1-L)*(1+R) := by
  intro R c delta
  have eq : r*delta = R*(m*(1-L)-b*G) := by
    unfold R delta
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_eq_div_iff (by positivity) (by positivity)]
    linear_combination r/2*hu-r/2*hv
  rw [eq]
  unfold c
  constructor <;> ring

theorem twin_self {b m d k u v : ℝ}
    (hu : u^2 = 1-(b+d)^2-(m-k)^2)
    (hv : v^2 = 1-(b-d)^2-(m+k)^2) :
    let Y := 2*(b^2+d^2+m^2+k^2)-1
    Y + 4*(m*k-b*d) = 1-2*v^2 ∧ Y - 4*(m*k-b*d) = 1-2*u^2 := by
  dsimp only
  constructor <;> linarith only [hu,hv]

theorem disjoint {x y l u l' u' : ℝ} (h : x = y) (a : x ∈ Set.Icc l u)
    (b : y ∈ Set.Icc l' u') : max l l' ≤ min u u' := by
  subst y
  exact (max_le a.1 b.1).trans (le_min a.2 b.2)

end Sphere.M714Work
