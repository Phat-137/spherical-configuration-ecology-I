import SphereWork.M714.Direction
noncomputable section
namespace Sphere.M714Work
open Sphere.Tasks
set_option maxHeartbeats 1600000

/-- Principal velocities in coordinate order a,b,m,h,k,d. -/
def principal (n : Nat) (a b m H G : ℝ) : Fin 6 → ℝ :=
  let η := (n:ℝ)/2
  let β := η*G/(2*m)
  ![-2*H*β,-H*β,-H/(2*m),1,1/2,η*(a+b)/(2*m)]

def variation (code : Nat) (a b m H G : ℝ) : Fin 6 → ℝ :=
  match code with
  | 7 => principal 0 a b m H G
  | 8 => principal 2 a b m H G
  | 9 => principal 1 a b m H G
  | 16 => ![0,0,-1/2,0,1/2,0]
  | _ => let t := gradient code; ![t.1,t.2.1,t.2.2,0,0,0]

theorem variation_good {x : Params} {large : Bool} {code : Nat} (old : M404)
    (ok : let h := x 5*x 3
          let k := (1-x 5)*x 3
          let d := x 4*x 3
          let v := variation code (x 0) (x 1) (x 2) (x 3) (x 4)
          jumps (oneFixed (x 0) (x 1) (x 2) h k d)
            (M715.velocity (x 0) (x 1) (x 2) h k d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))) :
    Good (if large then capsB else capsA) x := by
  apply ready_good old
  let v := variation code (x 0) (x 1) (x 2) (x 3) (x 4)
  exact ⟨v 0,v 1,v 2,v 3,v 4,v 5,ok.1,ok.2.1,knots_of_terms ok.2.2⟩

def pairedHinge (H p c i j x : ℝ) :=
  (H*i+j)*max 0 (p+H*c-x)+(H*i-j)*max 0 (p-H*c-x)

/-- Joint evaluation avoids division by a small H when both knots exceed x. -/
theorem above {H p c i j x : ℝ} (h : 0 < H) (hc : 0 ≤ c) (hx : x ≤ p-H*c) :
    pairedHinge H p c i j x / H = 2*(i*(p-x)+j*c) := by
  unfold pairedHinge
  rw [max_eq_right (by linarith [mul_nonneg h.le hc] : 0 ≤ p+H*c-x),
      max_eq_right (sub_nonneg.mpr hx),div_eq_iff h.ne']
  ring

theorem below {H p c i j x : ℝ} (h : 0 < H) (hc : 0 ≤ c) (hx : p+H*c ≤ x) :
    pairedHinge H p c i j x / H = 0 := by
  unfold pairedHinge
  rw [max_eq_left (sub_nonpos.mpr hx),
    max_eq_left (by linarith [mul_nonneg h.le hc] : p-H*c-x ≤ 0)]
  ring

theorem partial_pair {H p c i j x low gap speed hi : ℝ} (h : 0 < H)
    (hh : H ≤ hi) (hl : 0 ≤ speed) (hg : 0 ≤ gap)
    (hs : speed ≤ H*i+j) (hx : p-H*c ≤ x)
    (hw : gap ≤ max 0 (p+H*c-x)) (ok : low*hi ≤ gap*speed) :
    low ≤ pairedHinge H p c i j x / H := by
  unfold pairedHinge
  rw [max_eq_left (sub_nonpos.mpr hx),mul_zero,add_zero,le_div_iff₀ h]
  rcases le_total low 0 with hn|hn
  · exact (mul_nonpos_of_nonpos_of_nonneg hn h.le).trans
      (mul_nonneg (hl.trans hs) (le_max_left _ _))
  · rw [mul_comm gap speed] at ok
    exact ((mul_le_mul_of_nonneg_left hh hn).trans ok).trans
      (mul_le_mul hs hw hg (hl.trans hs))

theorem crossing {H p c i j x low gap speed hi : ℝ} (h : 0 < H)
    (hh : H ≤ hi) (hc : 0 ≤ c) (hl : 0 ≤ speed) (hg : 0 ≤ gap)
    (hs : speed ≤ H*i+j) (hw : gap ≤ max 0 (p+H*c-x))
    (ok : low*hi ≤ gap*speed) (joint : low ≤ 2*(i*(p-x)+j*c)) :
    low ≤ pairedHinge H p c i j x / H := by
  rcases le_total x (p-H*c) with hx|hx
  · rwa [above h hc hx]
  · exact partial_pair h hh hl hg hs hx hw ok

end Sphere.M714Work
