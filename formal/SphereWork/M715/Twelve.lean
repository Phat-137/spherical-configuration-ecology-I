import SphereWork.SevenSlope
import SphereWork.M715.Prune
import Mathlib.Tactic.FinCases

noncomputable section
namespace Sphere.M715
open Sphere.Tasks Sphere.SevenSlope
open scoped RealInnerProductSpace

def Twin (X : Points 7) : Prop :=
  reflection mirrorNormal (X 0) = X 0 ∧
  reflection mirrorNormal (X 1) = X 2 ∧
  reflection mirrorNormal (X 3) = X 4 ∧
  reflection mirrorNormal (X 5) = X 6

private lemma ip (x y : E) : ⟪x,y⟫ = x 0*y 0+x 1*y 1+x 2*y 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp [RCLike.inner_apply,conj_trivial,mul_comm]

private lemma flip (x y z : ℝ) :
    reflection mirrorNormal (xyz x y z) = xyz x y (-z) := by
  unfold reflection
  rw [ip]
  ext i
  fin_cases i <;> simp [xyz,mirrorNormal]
  ring

theorem twins (a b m h k d : ℝ) : Twin (oneFixed a b m h k d) := by
  refine ⟨?_,flip _ _ _,flip _ _ _,flip _ _ _⟩
  change reflection mirrorNormal (xyz 1 0 0) = xyz 1 0 0
  simpa only [neg_zero] using flip 1 0 0

private lemma preserve (x y : E) :
    ⟪reflection mirrorNormal x,reflection mirrorNormal y⟫ = ⟪x,y⟫ := by
  have h : ⟪mirrorNormal,mirrorNormal⟫ = 1 := by rw [ip]; norm_num [mirrorNormal,xyz]
  unfold reflection
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,h]
  rw [real_inner_comm mirrorNormal y]
  ring

private lemma twice (x : E) : reflection mirrorNormal (reflection mirrorNormal x) = x := by
  have h : ⟪mirrorNormal,mirrorNormal⟫ = 1 := by rw [ip]; norm_num [mirrorNormal,xyz]
  unfold reflection
  rw [inner_sub_left,real_inner_smul_left,h]
  module

def partner : Fin 7 → Fin 7 := ![0,2,1,4,3,6,5]

theorem mates {X : Points 7} (h : Twin X) (i : Fin 7) :
    reflection mirrorNormal (X i) = X (partner i) := by
  obtain ⟨a,b,c,d⟩ := h
  fin_cases i
  · exact a
  · exact b
  · change reflection mirrorNormal (X 2) = X 1
    rw [← b, twice]
  · exact c
  · change reflection mirrorNormal (X 4) = X 3
    rw [← c, twice]
  · exact d
  · change reflection mirrorNormal (X 6) = X 5
    rw [← d, twice]

def edges : Fin 12 → Fin 7 × Fin 7 :=
  ![(0,1),(0,3),(0,5),(1,2),(5,6),(3,4),(3,5),(3,6),(1,3),(1,5),(1,4),(1,6)]

def mult : Fin 12 → ℝ := ![2,2,2,1,1,1,2,2,2,2,2,2]

def knots (X : Points 7) (i : Fin 12) := ⟪X (edges i).1, X (edges i).2⟫

def weights (X W : Points 7) (i : Fin 12) :=
  mult i * edgeD X W (edges i).1 (edges i).2

set_option maxHeartbeats 1300000 in
private theorem group (g : Fin 7 → Fin 7 → ℝ)
    (sym : ∀ i j, g (partner i) (partner j) = g i j) :
    (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), g i j) =
    ∑ i, mult i * g (edges i).1 (edges i).2 := by
  have h (i j : Fin 7) := sym i j
  have e01 : g 0 2 = g 0 1 := h 0 1
  have e03 : g 0 4 = g 0 3 := h 0 3
  have e05 : g 0 6 = g 0 5 := h 0 5
  have e35 : g 4 6 = g 3 5 := h 3 5
  have e36 : g 4 5 = g 3 6 := h 3 6
  have e13 : g 2 4 = g 1 3 := h 1 3
  have e15 : g 2 6 = g 1 5 := h 1 5
  have e14 : g 2 3 = g 1 4 := h 1 4
  have e16 : g 2 5 = g 1 6 := h 1 6
  simp [Finset.sum_filter,Fin.sum_univ_succ,mult,edges,e01,e03,e05,e35,e36,e13,e15,e14,e16]
  ring

theorem twelve {X W : Points 7} (hX : Twin X) (hW : Twin W)
    (tangent : ∀ i, ⟪X i,W i⟫ = 0) (n : ℕ) :
    testPower X W n = ∑ i, weights X W i * (1+knots X i)^n := by
  have eq : speed X W = W := by funext i; simp [speed,tangent]
  unfold testPower
  rw [eq,group (fun i j => (1+⟪X i,X j⟫)^n * edgeD X W i j)]
  · apply Finset.sum_congr rfl
    intro i _
    unfold weights knots
    ring
  · intro i j
    simp only [edgeD,← mates hX,← mates hW,preserve]

theorem direction_of_twelve (old : M404) {X W : Points 7}
    (hc : Configuration X) (hX : Twin X) (hW : Twin W) (ht : ∀ i, ⟪X i,W i⟫ = 0)
    (hm : 0 ≤ ∑ i, weights X W i)
    (hf : 0 < ∑ i, weights X W i * (1+knots X i))
    (hb : Breaks (weights X W) (knots X)) : Direction X := by
  refine direction old ?_ (twelve hX hW ht) ?_ hm hf hb
  · intro σ paired i
    have e := hc.1 ((paired i).symm.trans (mates hX i))
    rw [e]
    exact mates hW i
  · intro i
    have h := abs_real_inner_le_norm (X (edges i).1) (X (edges i).2)
    rw [hc.2,hc.2,mul_one] at h
    exact abs_le.mp h

def radialSpeed (x y dx dy : ℝ) :=
  -(x*dx+y*dy)/Real.sqrt (1-x^2-y^2)

def upperV (x y dx dy : ℝ) := xyz dx dy (radialSpeed x y dx dy)
def lowerV (x y dx dy : ℝ) := xyz dx dy (-radialSpeed x y dx dy)

private lemma tangentPair {x y : ℝ} (h : 0 < 1-x^2-y^2) (dx dy : ℝ) :
    ⟪pairPoint x y,upperV x y dx dy⟫ = 0 ∧ ⟪pairBack x y,lowerV x y dx dy⟫ = 0 := by
  have he := (Real.sqrt_pos.2 h).ne'
  simp [ip,pairPoint,pairBack,upperV,lowerV,xyz,radialSpeed]
  field_simp
  ring

def velocity (a b m h k d da db dm dh dk dd : ℝ) : Points 7 :=
  ![xyz 0 0 0,upperV (-a) h (-da) dh,lowerV (-a) h (-da) dh,
    upperV (b+d) (m-k) (db+dd) (dm-dk), lowerV (b+d) (m-k) (db+dd) (dm-dk),
    upperV (b-d) (-m-k) (db-dd) (-dm-dk), lowerV (b-d) (-m-k) (db-dd) (-dm-dk)]

theorem twinV (a b m h k d da db dm dh dk dd : ℝ) :
    Twin (velocity a b m h k d da db dm dh dk dd) := by
  refine ⟨?_,flip _ _ _,flip _ _ _,flip _ _ _⟩
  change reflection mirrorNormal (xyz 0 0 0) = xyz 0 0 0
  simpa only [neg_zero] using flip 0 0 0

theorem tangentV {a b m h k d : ℝ} (hr : 0 < 1-a^2-h^2)
    (hu : 0 < 1-(b+d)^2-(m-k)^2) (hv : 0 < 1-(b-d)^2-(m+k)^2)
    (da db dm dh dk dd : ℝ) (i : Fin 7) :
    ⟪oneFixed a b m h k d i,velocity a b m h k d da db dm dh dk dd i⟫ = 0 := by
  have p := tangentPair (x := -a) (y := h) (by rwa [neg_sq]) (-da) dh
  have q := tangentPair hu (db+dd) (dm-dk)
  have r := tangentPair (x := b-d) (y := -m-k) (by rwa [show -m-k = -(m+k) by ring,neg_sq]) (db-dd) (-dm-dk)
  fin_cases i
  · change ⟪xyz 1 0 0,xyz 0 0 0⟫ = 0
    simp [ip,xyz]
  · exact p.1
  · exact p.2
  · exact q.1
  · exact q.2
  · exact r.1
  · exact r.2

def Ready (a b m h k d : ℝ) : Prop :=
  ∃ da db dm dh dk dd : ℝ,
    let X := oneFixed a b m h k d
    let W := velocity a b m h k d da db dm dh dk dd
    0 ≤ ∑ i, weights X W i ∧
    0 < ∑ i, weights X W i * (1+knots X i) ∧
    Breaks (weights X W) (knots X)

theorem ready_leaf (old : M404) {x : Params} {large : Bool} (hv : viable large x)
    (h : Ready (x 0) (x 1) (x 2) (2*x 5*((1-x 4)*x 3)) ((1-x 4)*x 3) (x 4*x 3)) :
    LeafDirection x := by
  intro hp
  obtain ⟨da,db,dm,dh,dk,dd,hm,hf,hb⟩ := h
  apply direction_of_twelve old hp.1.1 (twins _ _ _ _ _ _)
    (twinV _ _ _ _ _ _ da db dm dh dk dd) _ hm hf hb
  apply tangentV
  all_goals
    cases large <;> simp only [viable, Bool.false_eq_true, ite_false, ite_true] at hv <;>
      obtain ⟨_,hfeas,_⟩ := hv <;>
      first | linarith only [hfeas.2.1] | linarith only [hfeas.2.2.1] | linarith only [hfeas.2.2.2.1]

end Sphere.M715

