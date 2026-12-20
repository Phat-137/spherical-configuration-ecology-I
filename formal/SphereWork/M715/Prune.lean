import SphereWork.M715.Ascent

namespace Sphere.M715
open Sphere.Tasks
open scoped RealInnerProductSpace

private lemma ip3 (u v : E) :
    ⟪u,v⟫ = u 0*v 0 + u 1*v 1 + u 2*v 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,add_assoc,mul_comm]

private lemma radial {x y c : ℝ} (hn : ‖pairPoint x y‖ = 1)
    (he : ⟪pairPoint x y, pairBack x y⟫ ≤ c) :
    (1-c)/2 ≤ 1-x^2-y^2 := by
  have eq := real_inner_self_eq_norm_sq (pairPoint x y)
  rw [hn,ip3] at eq
  simp [ip3,pairPoint,pairBack,xyz] at eq he
  nlinarith

/-- Exact constraints before outward rounding in the seven_b reader. -/
def Feasible (a b m h k d e c : ℝ) : Prop :=
  let r := Real.sqrt (1-a^2-h^2)
  let u := Real.sqrt (1-(b+d)^2-(m-k)^2)
  let v := Real.sqrt (1-(b-d)^2-(m+k)^2)
  b+d ≤ c ∧ (1-e)/2 ≤ 1-a^2-h^2 ∧
  (1-c)/2 ≤ 1-(b+d)^2-(m-k)^2 ∧ (1-c)/2 ≤ 1-(b-d)^2-(m+k)^2 ∧
  b^2-d^2-m^2+k^2+u*v ≤ c ∧
  -a*(b+d)+h*(m-k)+r*u ≤ c ∧ -a*(b-d)-h*(m+k)+r*v ≤ c

set_option maxHeartbeats 800000 in
theorem feasible_of_edges {a b m h k d e c : ℝ}
    (hc : Configuration (oneFixed a b m h k d))
    (he : ⟪oneFixed a b m h k d 1,oneFixed a b m h k d 2⟫ ≤ e)
    (ho : sevenOtherEdges (oneFixed a b m h k d) c) :
    Feasible a b m h k d e c := by
  have h0 := ho 0 3 (by decide) (by decide)
  have hu := ho 3 4 (by decide) (by decide)
  have hv := ho 5 6 (by decide) (by decide)
  have hz := ho 3 5 (by decide) (by decide)
  have hp := ho 1 3 (by decide) (by decide)
  have hm := ho 1 5 (by decide) (by decide)
  have hr := radial (x := -a) (y := h) (hc.2 1) he
  have hU := radial (x := b+d) (y := m-k) (hc.2 3) hu
  have hV := radial (x := b-d) (y := -m-k) (hc.2 5) hv
  change ⟪xyz 1 0 0,pairPoint (b+d) (m-k)⟫ ≤ c at h0
  change ⟪pairPoint (b+d) (m-k),pairPoint (b-d) (-m-k)⟫ ≤ c at hz
  change ⟪pairPoint (-a) h,pairPoint (b+d) (m-k)⟫ ≤ c at hp
  change ⟪pairPoint (-a) h,pairPoint (b-d) (-m-k)⟫ ≤ c at hm
  simp [ip3,pairPoint,xyz] at h0 hz hp hm
  have eq : -m-k = -(m+k) := by ring
  rw [eq,neg_sq] at hV hz hm
  rw [neg_sq] at hr
  refine ⟨h0,hr,hU,hV,?_,?_,?_⟩
  · linarith only [hz]
  · linarith only [hp]
  · linarith only [hm]

def possible (x : Params) : Prop :=
  let a := x 0
  let b := x 1
  let m := x 2
  let H := x 3
  let R := x 4
  let w := x 5
  let k := (1-R)*H
  let d := R*H
  let h := 2*w*k
  0 < 2*m*R - a*(2*w*(1-R)) - 2*b*(1-R) ∧
  ((Feasible a b m h k d 0.30 0.30 ∧ h ≤ 0.26 ∧ k ≤ 0.20 ∧ d ≤ 0.20) ∨
   (Feasible a b m h k d 0.52 0.42 ∧ h ≤ 0.16 ∧ k ≤ 0.12 ∧ d ≤ 0.12))

theorem prune {x : Params} (h : ¬ possible x) : LeafDirection x := by
  intro hx
  apply False.elim
  apply h
  obtain ⟨hr,_,_,_,_,hm⟩ := hx
  refine ⟨by linarith only [hm],?_⟩
  rcases hr.2 with ⟨he,ho,_,_,_,hh,hk,hd⟩ | ⟨he,ho,_,_,_,hh,hk,hd⟩
  · exact Or.inl ⟨feasible_of_edges hr.1 he ho,hh.2,(le_abs_self _).trans hk,(le_abs_self _).trans hd⟩
  · exact Or.inr ⟨feasible_of_edges hr.1 he ho,hh.2,(le_abs_self _).trans hk,(le_abs_self _).trans hd⟩

def viable (large : Bool) (x : Params) : Prop :=
  let a := x 0
  let b := x 1
  let m := x 2
  let H := x 3
  let R := x 4
  let w := x 5
  let k := (1-R)*H
  let d := R*H
  let h := 2*w*k
  0 < 2*m*R - a*(2*w*(1-R)) - 2*b*(1-R) ∧
  (if large then Feasible a b m h k d 0.52 0.42 ∧ h ≤ 0.16 ∧ k ≤ 0.12 ∧ d ≤ 0.12
   else Feasible a b m h k d 0.30 0.30 ∧ h ≤ 0.26 ∧ k ≤ 0.20 ∧ d ≤ 0.20)

-- Each tree uses its own cap even on the intersection of the two root boxes.
set_option maxHeartbeats 1000000 in
theorem choose_domain {a b m H R w : ℝ} (hw : 0 ≤ w)
    (hp : Admissible a b m H R w) :
    ∃ large, Root large a b m H R w ∧ viable large ![a,b,m,H,R,w] := by
  obtain ⟨hr,hH,hR,hR',hw',hm⟩ := hp
  have hk : 0 ≤ (1-R)*H := mul_nonneg (by linarith) hH.le
  have hd : 0 ≤ R*H := mul_nonneg hR.le hH.le
  have sum : (1-R)*H+R*H = H := by ring
  have xy : 0 < 2*m*R - a*(2*w*(1-R)) - 2*b*(1-R) := by linarith only [hm]
  rcases hr.2 with ⟨he,ho,ha,hb,hmo,hh,hk',hd'⟩ | ⟨he,ho,ha,hb,hmo,hh,hk',hd'⟩
  · have hf := feasible_of_edges hr.1 he ho
    have hx := hf.1
    have hy := hf.2.1
    have hz := hf.2.2.2.1
    have k0 := (le_abs_self _).trans hk'
    have d0 := (le_abs_self _).trans hd'
    refine ⟨false,⟨⟨hR.le,hR'.le⟩,⟨hw,hw'.le⟩,⟨ha,?_⟩,⟨hb,?_⟩,⟨hmo,?_⟩,⟨hH.le,?_⟩⟩,
      xy,hf,hh.2,k0,d0⟩
    · nlinarith [sq_nonneg (2*w*((1-R)*H))]
    · linarith
    · nlinarith [sq_nonneg (b-R*H)]
    · linarith
  · have k0 := (le_abs_self _).trans hk'
    have d0 := (le_abs_self _).trans hd'
    refine ⟨true,⟨⟨hR.le,hR'.le⟩,⟨hw,hw'.le⟩,ha,hb,hmo,⟨hH.le,?_⟩⟩,
      xy,feasible_of_edges hr.1 he ho,hh.2,k0,d0⟩
    linarith

theorem assemble_viable {leaf : Bool → Set Params → Nat → Prop}
    (localTest : ∀ l s v, leaf l s v → ∀ x ∈ s, viable l x → LeafDirection x)
    {trees : Bool → Tree} (accepted : ∀ l, certify (leaf l) (rootSet l) (trees l)) :
    Sphere.Tasks.M715 := by
  have cert (l : Bool) {t : Tree} {s : Set Params} (h : certify (leaf l) s t) :
      ∀ x ∈ s, viable l x → LeafDirection x := by
    induction t generalizing s with
    | leaf v => exact localTest l s v h
    | split i z u d hu hd =>
      rw [certify] at h
      intro x hx
      rcases le_total z (x i) with h1|h1
      · exact hu h.1 x ⟨hx,h1⟩
      · exact hd h.2 x ⟨hx,h1⟩
  have ok (l : Bool) : RootGoal l := by
    intro a b m H R w root hr hH hR hR' hw hm
    have hp : Admissible a b m H R w := ⟨hr,hH,hR,hR',hw,hm⟩
    obtain ⟨j,r,v⟩ := choose_domain root.2.1.1 hp
    exact wins_of_direction hr.1 (cert j (accepted j) ![a,b,m,H,R,w] r v hp)
  exact assemble (ok false) (ok true)

end Sphere.M715

