import SphereWork.M715.Twelve

noncomputable section
namespace Sphere.M715
open Sphere.Tasks Sphere.SevenSlope
open scoped RealInnerProductSpace

def swing (a h : ℝ) : Points 7 :=
  ![0,xyz (-h) (-a) 0,xyz (-h) (-a) 0,0,0,0,0]

private theorem ip (x y : E) : ⟪x,y⟫ = x 0*y 0+x 1*y 1+x 2*y 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp [RCLike.inner_apply,conj_trivial,mul_comm]

private theorem move (a b m h k d : ℝ) : Twin (swing a h) ∧
    ∀ i, ⟪oneFixed a b m h k d i,swing a h i⟫ = 0 := by
  constructor
  · simp [Twin,swing,reflection,ip,xyz,mirrorNormal]
  · intro i
    fin_cases i <;> simp [swing,oneFixed,ip,pairPoint,pairBack,xyz] <;> ring

def F (x y : ℝ) := Real.sqrt (1-x^2-y^2)

def centerP (a b m h k d : ℝ) := -a*(b+d)+h*(m-k)
def centerM (a b m h k d : ℝ) := -a*(b-d)-h*(m+k)
def spanP (a b m h k d : ℝ) := F (-a) h * F (b+d) (m-k)
def spanM (a b m h k d : ℝ) := F (-a) h * F (b-d) (-m-k)
def coeffP (a b m h k d : ℝ) := h*(b+d)+a*(m-k)
def coeffM (a b m h k d : ℝ) := a*(m+k)-h*(b-d)

def turnTest (a b m h k d : ℝ) : Prop :=
  centerP a b m h k d ≤ centerM a b m h k d ∧
  centerP a b m h k d + spanP a b m h k d ≤ centerM a b m h k d + spanM a b m h k d ∧
  -a ≤ centerP a b m h k d ∧
  0 ≤ coeffP a b m h k d ∧ h < 2*(coeffM a b m h k d-coeffP a b m h k d) ∧ 0 ≤ h

set_option maxHeartbeats 1300000 in
private lemma sumSwing (a b m h k d : ℝ) (f : ℝ → ℝ) :
    let X := oneFixed a b m h k d
    let W := swing a h
    (∑ i, weights X W i * f (knots X i)) =
    2 * (-h*f (-a) -
      coeffP a b m h k d*(f (centerP a b m h k d + spanP a b m h k d)+
                           f (centerP a b m h k d - spanP a b m h k d))+
      coeffM a b m h k d*(f (centerM a b m h k d + spanM a b m h k d)+
                           f (centerM a b m h k d - spanM a b m h k d))) := by
  simp [Fin.sum_univ_succ,weights,knots,edges,mult,edgeD,swing,oneFixed,ip,pairPoint,pairBack,
      xyz,coeffP,coeffM,centerP,centerM,spanP,spanM,F]
  ring_nf

private def H (w x : ℝ) := max 0 (x-w)
private def pair (w x r : ℝ) := H w (x+r) + H w (x-r)

private lemma pair_eq {r : ℝ} (hr : 0 ≤ r) (w x : ℝ) :
    pair w x r = max (H w (x+r)) (2*(x-w)) := by
  unfold pair H
  rcases le_total (x-r-w) 0 with h|h
  · rw [max_eq_left h,add_zero,max_eq_left (by linarith [le_max_right (0:ℝ) (x+r-w)] :
      2*(x-w) ≤ max 0 (x+r-w))]
  · rw [max_eq_right h,max_eq_right (show (0:ℝ) ≤ x+r-w by linarith),
      max_eq_right (show x+r-w ≤ 2*(x-w) by linarith)]
    ring

private lemma comparison {a b m h k d : ℝ} (ht : turnTest a b m h k d) (w : ℝ) :
    let X := oneFixed a b m h k d
    let W := swing a h
    2 * (2*(coeffM a b m h k d-coeffP a b m h k d)-h)*H w (-a) ≤
      ∑ i, weights X W i * H w (knots X i) := by
  dsimp only
  rw [sumSwing]
  obtain ⟨hc,hs,ha,hp,hgap,hh⟩ := ht
  have rp : 0 ≤ spanP a b m h k d := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have rm : 0 ≤ spanM a b m h k d := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have pair1 : pair w (centerP a b m h k d) (spanP a b m h k d) ≤
      pair w (centerM a b m h k d) (spanM a b m h k d) := by
    rw [pair_eq rp,pair_eq rm]
    exact max_le_max (max_le_max le_rfl (sub_le_sub_right hs _)) (by linarith)
  have pair2 : 2*H w (-a) ≤ pair w (centerM a b m h k d) (spanM a b m h k d) := by
    rw [pair_eq rm]
    rcases le_total (-a-w) 0 with he|he
    · unfold H
      rw [max_eq_left he,mul_zero]
      exact (le_max_left _ _).trans (le_max_left _ _)
    · unfold H
      rw [max_eq_right he]
      exact le_max_of_le_right (by linarith)
  unfold pair at pair1 pair2
  linarith only [mul_le_mul_of_nonneg_left pair1 hp,
    mul_le_mul_of_nonneg_left pair2 (show 0 ≤ coeffM a b m h k d-coeffP a b m h k d by linarith)]

theorem angular (old : M404) {a b m h k d : ℝ}
    (hc : Configuration (oneFixed a b m h k d)) (ha : a < 1)
    (ht : turnTest a b m h k d) :
    Direction (oneFixed a b m h k d) := by
  let X := oneFixed a b m h k d
  let W := swing a h
  have hg : 0 < 2*(coeffM a b m h k d-coeffP a b m h k d)-h :=
    sub_pos.mpr ht.2.2.2.2.1
  have hw := move a b m h k d
  refine direction_of_twelve old hc (twins ..) hw.1 hw.2 ?_ ?_ ?_
  · have he := sumSwing a b m h k d (fun _ => 1)
    simp only [mul_one] at he
    rw [he]
    linarith
  · have he := lt_of_lt_of_le
      (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hg)
        (show 0 < H (-1) (-a) from lt_max_of_lt_right (by linarith)))
      (comparison ht (-1))
    apply he.trans_le
    apply Finset.sum_le_sum
    intro i _
    have hx := abs_real_inner_le_norm (X (edges i).1) (X (edges i).2)
    change |knots X i| ≤ _ at hx
    have hu : ∀ j, ‖X j‖ = 1 := hc.2
    rw [hu,hu,mul_one] at hx
    have e : H (-1) (knots X i) = 1 + knots X i := by
      unfold H
      rw [max_eq_right (sub_nonneg.mpr (abs_le.mp hx).1)]
      ring
    change weights X W i * H (-1) (knots X i) ≤ weights X W i * (1 + knots X i)
    rw [e]
  · intro i _ _
    left
    unfold truncPower
    simp only [pow_one]
    exact (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hg.le)
      (le_max_left _ _)).trans (comparison ht _)

theorem from_angles (old : M404) {x : Params} {large : Bool} (hv : viable large x)
    (hr : x ∈ rootSet large)
    (hpc : centerP (x 0) (x 1) (x 2) (2*x 5*((1-x 4)*x 3)) ((1-x 4)*x 3) (x 4*x 3) +
      spanP (x 0) (x 1) (x 2) (2*x 5*((1-x 4)*x 3)) ((1-x 4)*x 3) (x 4*x 3) ≤
      centerM (x 0) (x 1) (x 2) (2*x 5*((1-x 4)*x 3)) ((1-x 4)*x 3) (x 4*x 3) +
      spanM (x 0) (x 1) (x 2) (2*x 5*((1-x 4)*x 3)) ((1-x 4)*x 3) (x 4*x 3))
    (hcent : x 2*(2*x 5*(1-x 4))-x 0*x 4 ≤ 0)
    (hgap : x 0-2*x 5*(x 1+1/4) > 0)
    (hbase : 0 ≤ x 0-x 0*x 1-(2*x 5*((1-x 4)*x 3))*((1-x 4)*x 3)+
      x 3*(x 2*(2*x 5*(1-x 4))-x 0*x 4)) : LeafDirection x := by
  intro hp
  have ha : 0 ≤ x 0 ∧ x 0 < 1 ∧ 0 ≤ x 1 ∧ 0 ≤ x 5 ∧ (1-x 4)*x 3 ≤ x 2 := by
    cases large <;> simp only [rootSet,Set.mem_ofPred_eq,Root,Bool.false_eq_true,ite_false,ite_true,
      Set.mem_Icc,viable] at hr hv <;>
      obtain ⟨_,_,_,hk,_⟩ := hv <;>
      rcases hr with ⟨_,⟨hw,_⟩,⟨hl,hu⟩,⟨hb,_⟩,⟨hm,_⟩,_⟩ <;>
      exact ⟨by linarith,by linarith,by linarith,hw,by linarith⟩
  have hk := mul_pos (sub_pos.mpr hp.2.2.2.1) hp.2.1
  have hh := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha.2.2.2.1) hk.le
  apply angular old hp.1.1 ha.2.1
  refine ⟨?_,hpc,?_,?_,?_,hh⟩
  · unfold centerP centerM
    linarith only [mul_nonpos_of_nonneg_of_nonpos hp.2.1.le hcent]
  · unfold centerP
    linarith only [hbase]
  · exact add_nonneg (mul_nonneg hh (add_nonneg ha.2.2.1 (mul_pos hp.2.2.1 hp.2.1).le))
      (mul_nonneg ha.1 (sub_nonneg.mpr ha.2.2.2.2))
  · unfold coeffM coeffP
    linarith only [mul_pos hgap hk]

/-- Convert the cancellation-free comparison used when H approaches zero
    to the order of the two same-side products. -/
theorem ordered_sides {a b m H R w : ℝ}
    (hH : 0 < H)
    (hu : 0 < 1-(b+R*H)^2-(m-(1-R)*H)^2)
    (hv : 0 < 1-(b-R*H)^2-(m+(1-R)*H)^2)
    (pc : let k := (1-R)*H
          let d := R*H
          let h := 2*w*k
          let u := F (b+d) (m-k)
          let v := F (b-d) (-m-k)
          m*(2*w*(1-R))-a*R+F (-a) h*(2*(m*(1-R)-b*R)/(u+v)) ≤ 0) :
    let k := (1-R)*H
    let d := R*H
    let h := 2*w*k
    centerP a b m h k d + spanP a b m h k d ≤
    centerM a b m h k d + spanM a b m h k d := by
  let k := (1-R)*H
  let d := R*H
  let h := 2*w*k
  let u := F (b+d) (m-k)
  let v := F (b-d) (-m-k)
  have hv' : 0 < 1-(b-d)^2-(-m-k)^2 := by
    rw [show -m-k = -(m+k) by ring,neg_sq]
    exact hv
  have he : 0 < u+v := add_pos (Real.sqrt_pos.mpr hu) (Real.sqrt_pos.mpr hv')
  have eu : u^2 = 1-(b+d)^2-(m-k)^2 := Real.sq_sqrt hu.le
  have ev : v^2 = 1-(b-d)^2-(-m-k)^2 := Real.sq_sqrt hv'.le
  have de : 2*H*(2*(m*(1-R)-b*R)/(u+v)) = u-v := by
    rw [← mul_div_assoc,div_eq_iff he.ne']
    unfold d k at eu ev
    linarith only [eu,ev]
  change m*(2*w*(1-R))-a*R+F (-a) h*(2*(m*(1-R)-b*R)/(u+v)) ≤ 0 at pc
  change -a*(b+d)+h*(m-k)+F (-a) h*u ≤ -a*(b-d)-h*(m+k)+F (-a) h*v
  unfold h k at pc ⊢
  unfold d
  linarith only [mul_nonpos_of_nonneg_of_nonpos hH.le pc,congrArg (fun z => F (-a) (2*w*((1-R)*H))*z) de]

end Sphere.M715

