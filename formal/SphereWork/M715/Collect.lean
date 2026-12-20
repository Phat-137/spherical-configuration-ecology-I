import SphereWork.M715.Pure
noncomputable section
namespace Sphere.M715
open Sphere.Tasks
open scoped RealInnerProductSpace

def ordering (sp sy : Bool) : Equiv.Perm (Fin 12) :=
  let y : Equiv.Perm (Fin 12) := if sy then 1 else Equiv.swap 4 5
  let p : Equiv.Perm (Fin 12) := if sp then 1 else Equiv.swap 8 9
  (Equiv.swap 10 11).trans (p.trans y)

def ordinaryShift (H B dm z dk e : ℝ) : Shift :=
  ⟨-2*H*B,-H*B,dm,z,dk,e⟩

def collect (H a B e : ℝ) (g t : Fin 12 → ℝ) : Packet :=
  ⟨H,a,B,t 3,g 3/H,t 6,g 6/(2*H),t 7,g 7/(2*H),t 1,t 2,e,
    t 4,t 5,g 4,g 5,t 8,t 9,g 8/2,g 9/2,t 10,t 11,g 10/2,g 11/2,(t 10-t 11)/(2*H)⟩

def packetFor (x : Params) (B dm z dk e : ℝ) (sp sy : Bool) : Packet :=
  let v := ordinaryShift (x 3) B dm z dk e
  let σ := ordering sp sy
  collect (x 3) (x 0) B e (weights (point x) (variation x v) ∘ σ) (knots (point x) ∘ σ)

private lemma ip (x y : E) : ⟪x,y⟫ = x 0*y 0+x 1*y 1+x 2*y 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp [RCLike.inner_apply,conj_trivial,mul_comm]

theorem collect_labels {H a B e : ℝ} {g t : Fin 12 → ℝ} (hH : 0 < H)
    (h : t 0 = -a) (u : g 0 = 4*H*B) (v : g 1 = 2*(e-H*B)) (w : g 2 = 2*(-e-H*B)) :
    (collect H a B e g t).g = g ∧ (collect H a B e g t).t = t := by
  have h2 : (2:ℝ)*H ≠ 0 := by positivity
  constructor
  · funext i
    fin_cases i <;> simp [Packet.g,collect,h,u,v,w,hH.ne',h2] <;> field_simp
  · funext i
    fin_cases i <;> simp [Packet.t,collect,h]

set_option maxHeartbeats 1200000 in
theorem packetFor_labels (x : Params) (B dm z dk e : ℝ) (sp sy : Bool) (hx : 0 < x 3) :
    let v := ordinaryShift (x 3) B dm z dk e
    let p := packetFor x B dm z dk e sp sy
    let σ := ordering sp sy
    p.g = weights (point x) (variation x v) ∘ σ ∧ p.t = knots (point x) ∘ σ := by
  have h0 : ordering sp sy 0 = 0 := by cases sp <;> cases sy <;> decide
  have h1 : ordering sp sy 1 = 1 := by cases sp <;> cases sy <;> decide
  have h2 : ordering sp sy 2 = 2 := by cases sp <;> cases sy <;> decide
  dsimp only [packetFor]
  apply collect_labels hx
  all_goals simp [Function.comp_apply,h0,h1,h2,point,variation,ordinaryShift,weights,knots,edges,
    mult,edgeD,oneFixed,velocity,ip,pairPoint,pairBack,upperV,lowerV,xyz] <;> ring

theorem packetFor_sound (x : Params) (B dm z dk e : ℝ) (sp sy : Bool) (hx : 0 < x 3)
    {B0 B1 L : ℝ} (hc : (packetFor x B dm z dk e sp sy).Checks B0 B1 L) :
    PacketAt x (ordinaryShift (x 3) B dm z dk e) (packetFor x B dm z dk e sp sy) := by
  obtain ⟨hg,ht⟩ := packetFor_labels x B dm z dk e sp sy hx
  exact ⟨⟨ordering sp sy,congrFun hg,congrFun ht⟩,B0,B1,L,hc⟩

end Sphere.M715
