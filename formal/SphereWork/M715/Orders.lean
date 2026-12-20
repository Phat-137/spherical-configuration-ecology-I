import SphereWork.M715.Balance
noncomputable section
namespace Sphere.M715
open Sphere.Tasks

structure Packet.Orders (q : Packet) (B0 B1 : ℝ) : Prop where
  B : 0 ≤ q.B
  signs : 0 ≤ q.e ∧ q.yb ≤ 0 ∧ q.pb ≤ 0 ∧ q.nb ≤ 0
  D1 : 0 ≤ q.D1
  nonneg : 0 ≤ B0
  strict : 0 < B1-q.D*B0
  low : q.D ≤ q.Np ∧ q.D ≤ q.Nm ∧ q.D ≤ q.Yl ∧ q.D ≤ q.Pm ∧ q.D ≤ q.Y
  high : max q.Np q.Nm ≤ q.Yh ∧ max q.Np q.Nm ≤ q.Pp ∧ max q.Np q.Nm ≤ q.Z ∧ max q.Np q.Nm ≤ q.X
  first : q.B = 0 ∨ (0 ≤ B1 ∧ 0 ≤ q.a ∧ q.D ≤ -q.a ∧ -q.a ≤ q.Np ∧
    -q.a ≤ q.Nm ∧ -q.a ≤ q.Yl ∧ -q.a ≤ q.Pm ∧ -q.a ≤ q.Y)
  third : q.W1 = 0 ∨ max q.Np q.Nm ≤ q.W

theorem Packet.Orders.least {q : Packet} {B0 B1 : ℝ} (h : q.Orders B0 B1) :
    ∀ i, q.g i ≠ 0 → q.D ≤ q.t i := by
  have n := h.low.1.trans (le_max_left q.Np q.Nm)
  obtain ⟨p,m,y,l,r⟩ := h.low
  obtain ⟨u,v,w,z⟩ := h.high
  intro i hi
  fin_cases i
  · rcases h.first with f|f
    · simp [g,f] at hi
    exact f.2.2.1
  · exact n.trans z
  · exact r
  · rcases h.third with f|f
    · simp [g,f] at hi
    exact n.trans f
  · exact n.trans u
  · exact y
  · exact n.trans w
  · exact le_rfl
  · exact n.trans v
  · exact l
  · exact p
  · exact m

theorem Packet.Orders.fixed {q : Packet} {B0 B1 : ℝ} (h : q.Orders B0 B1) (hH : 0 < q.H) :
    q.B = 0 ∨ 0 ≤ B1 ∧ 0 ≤ q.a ∧ ∀ j, q.g j < 0 → -q.a ≤ q.t j := by
  rcases h.first with f|⟨s,t,_,p,m,y,l,r⟩
  · exact Or.inl f
  have n := p.trans (le_max_left q.Np q.Nm)
  obtain ⟨u,v,w,z⟩ := h.high
  refine Or.inr ⟨s,t,?_⟩
  intro i hi
  fin_cases i
  · exact le_rfl
  · exact n.trans z
  · exact r
  · rcases h.third with f|f
    · simp [g,f] at hi
    exact n.trans f
  · exact n.trans u
  · exact y
  · exact n.trans w
  · exact ((mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hH.le) h.D1).not_gt hi).elim
  · exact n.trans v
  · exact l
  · exact p
  · exact m

theorem packetFor_within (x : Params) (B dm z dk e : ℝ) (sp sy : Bool) (hx : 0 < x 3)
    (hc : Configuration (point x)) :
    ∀ j, (packetFor x B dm z dk e sp sy).t j ∈ Set.Icc (-1:ℝ) 1 := by
  rw [(packetFor_labels x B dm z dk e sp sy hx).2]
  intro j
  let i := ordering sp sy j
  have h := abs_real_inner_le_norm (point x (edges i).1) (point x (edges i).2)
  rw [hc.2,hc.2,mul_one] at h
  exact abs_le.mp h

theorem packetFor_gap (x : Params) (B dm z dk e : ℝ) (sp sy : Bool) (hx : 0 < x 3) :
    let q := packetFor x B dm z dk e sp sy
    q.Nm = q.Np-2*q.H*q.c := by
  dsimp only [packetFor,collect]
  rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)*x 3 ≠ 0)]
  ring

end Sphere.M715
