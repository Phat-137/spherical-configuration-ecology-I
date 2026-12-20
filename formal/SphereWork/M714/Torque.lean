import SphereWork.M714.Variation
import SphereWork.M714.Reduction

namespace Sphere.M714Work
open Variation Sphere.Tasks
set_option maxHeartbeats 1800000

theorem angular {s : Frame} {g : ℝ → ℝ} (law : Law g) (V : Valid s)
    (A : Balance s g) (h : 0 < s.h) (p : 0 ≤ s.a*s.y+s.h*s.x)
    (sum : s.a*s.z - s.h*s.w ≤ s.a*s.y+s.h*s.x)
    (plus : s.Pm ≤ s.Pp) (minus : s.Nm ≤ s.Np) : False := by
  have le : s.Um g ≤ s.Up g := add_le_add (law.weak V.Pm V.Pp plus) (law.weak V.Nm V.Np minus)
  have pos : 0 ≤ s.Um g := (add_pos (law.pos _ V.Pm) (law.pos _ V.Nm)).le
  have bound := mul_le_mul sum le pos p
  linarith only [bound,A.ang.1,A.ang.2,A.root,mul_pos h (law.pos _ V.a)]

theorem torque {a b m h k d : ℝ} {f : ℝ → ℝ} (bal : M711)
    (hf : ShiftSeries f) (hr : sevenRegion a b m h k d 0.28)
    (hd : 0 ≤ d) (_hk : 0 ≤ k) (hH : 0 < h+k)
    (turn : a*k ≤ h*b)
    (plus : let s := chart713 a b m h k d; s.Pm ≤ s.Pp)
    (minus : let s := chart713 a b m h k d; s.Nm ≤ s.Np) :
    ¬ pairedCritical f (oneFixed a b m h k d) := by
  intro crit
  let s := chart713 a b m h k d
  have e : oneFixed a b m h k d = s.pts := (shapePts _ _ _ _ _ _).symm
  have conf : Configuration s.pts := e ▸ hr.1
  have cp : pairedCritical f s.pts := e ▸ crit
  have valid := makeValid conf (makeTable (unitOf conf))
  obtain ⟨_,p,t,c⟩ := force_data hf
  have law : Law (force f) := ⟨p,t,c⟩
  have A : Balance s (force f) :=
    ⟨(bal f a b m h k d hf hr.1 crit).1, stationary hf conf cp⟩
  have env : 0 < a ∧ 0 ≤ b ∧ 0 ≤ h ∧ 0 < m-k := by
    rcases hr.2 with ⟨_,_,aa,bb,mm,hh,kk,_⟩|⟨_,_,aa,bb,mm,hh,kk,_⟩
    · exact ⟨by linarith,bb,hh.1,by linarith [(abs_le.mp kk).2]⟩
    · exact ⟨by linarith [aa.1],by linarith [bb.1],hh.1,by linarith [mm.1,(abs_le.mp kk).2]⟩
  obtain ⟨aa,bb,hh,yy⟩ := env
  have hp : 0 < h := by
    by_contra! he
    have : h=0 := by linarith
    rw [this, zero_mul] at turn
    exact (not_lt.mpr turn) (mul_pos aa (by linarith))
  apply angular law valid A hp _ _ plus minus
  · exact add_nonneg (mul_pos aa yy).le (mul_nonneg hh (add_nonneg bb hd))
  · change a*(m+k)-h*(b-d) ≤ a*(m-k)+h*(b+d)
    linarith only [turn]

theorem angle_order {a b m h k d : ℝ}
    (unit : Variation.Unit (chart713 a b m h k d))
    (split : b*d ≤ m*k)
    (margin : 2*Real.sqrt (1-(-a)^2-h^2)*(m*k-b*d) ≤
      (h*m-a*d)*(Real.sqrt (1-(b+d)^2-(m-k)^2)+Real.sqrt (1-(b-d)^2-(-m-k)^2)))
    (pos : 0 < (chart713 a b m h k d).u) :
    let s := chart713 a b m h k d; s.Pm ≤ s.Pp ∧ s.Nm ≤ s.Np := by
  intro s
  have ur : 0 ≤ s.r := Real.sqrt_nonneg _
  have uv : 0 < s.u+s.v := add_pos_of_pos_of_nonneg pos (Real.sqrt_nonneg _)
  have usq : (b+d)^2+(m-k)^2+s.u^2=1 := unit.u2
  have vsq : (b-d)^2+(m+k)^2+s.v^2=1 := unit.v2
  have rel : (s.u-s.v)*(s.u+s.v) = 4*(m*k-b*d) := by linarith only [usq,vsq]
  change 2*s.r*(m*k-b*d) ≤ (h*m-a*d)*(s.u+s.v) at margin
  have lower : 0 ≤ s.r*(s.u-s.v) := by
    apply mul_nonneg ur
    apply nonneg_of_mul_nonneg_left _ uv
    linarith only [rel,split]
  have upper : s.r*(s.u-s.v) ≤ 2*(h*m-a*d) := by
    apply le_of_mul_le_mul_right _ uv
    rw [mul_assoc,rel]
    linarith only [margin]
  change -a*(b-d)-h*(m+k)+s.r*s.v ≤ -a*(b+d)+h*(m-k)+s.r*s.u ∧
    -a*(b-d)-h*(m+k)-s.r*s.v ≤ -a*(b+d)+h*(m-k)-s.r*s.u
  constructor <;> linarith only [lower,upper]
def turnLeaf (x : Params) : Prop :=
  let a := x 0
  let b := x 1
  let m := x 2
  let H := x 3
  let G := x 4
  let L := x 5
  let s := chart713 a b m (L*H) ((1-L)*H) (G*H)
  a*(1-L) ≤ L*b ∧ b*G ≤ m*(1-L) ∧
  2*s.r*(m*(1-L)-b*G) ≤ (L*m-a*G)*(s.u+s.v)

theorem turnLeaf_sound {x : Params} {caps : Caps} (bal : M711) (ok : turnLeaf x) :
    Good caps x := by
  intro f a b m h k d _ eq hf hr hd hk hH _ _ _ _ crit
  subst x
  change a*(1-h/(h+k)) ≤ h/(h+k)*b ∧ b*(d/(h+k)) ≤ m*(1-h/(h+k)) ∧
    (let s := chart713 a b m (h/(h+k)*(h+k)) ((1-h/(h+k))*(h+k)) (d/(h+k)*(h+k))
     2*s.r*(m*(1-h/(h+k))-b*(d/(h+k))) ≤ (h/(h+k)*m-a*(d/(h+k)))*(s.u+s.v)) at ok
  obtain ⟨p,q,e⟩ := ok
  have hb : 1-h/(h+k)=k/(h+k) := by
    rw [← div_self hH.ne',← sub_div,add_sub_cancel_left]
  rw [hb] at p q e
  rw [div_mul_cancel₀ _ hH.ne',div_mul_cancel₀ _ hH.ne',div_mul_cancel₀ _ hH.ne'] at e
  let s := chart713 a b m h k d
  have cp : Configuration s.pts := by rw [show s.pts = _ from shapePts a b m h k d]; exact hr.1
  have hu : 0 < s.u := by
    have hv := (makeValid cp (makeTable (unitOf cp))).Ym.2
    unfold Frame.Ym at hv
    nlinarith [show 0 ≤ s.u from Real.sqrt_nonneg _]
  have t : a*k ≤ h*b := by field_simp at p; exact p
  have split : b*d ≤ m*k := by field_simp at q; linarith only [q]
  have margin : 2*s.r*(m*k-b*d) ≤ (h*m-a*d)*(s.u+s.v) := by
    change 2*s.r*(m*(k/(h+k))-b*(d/(h+k))) ≤ (h/(h+k)*m-a*(d/(h+k)))*(s.u+s.v) at e
    field_simp at e
    linarith only [e]
  have ord := angle_order (unitOf cp) split margin hu
  exact torque bal hf hr hd hk hH t ord.1 ord.2 crit
end Sphere.M714Work
