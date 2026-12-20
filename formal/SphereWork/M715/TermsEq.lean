import SphereWork.M715.Terms
noncomputable section
namespace Sphere.M715
open Sphere.Tasks

theorem rows_eq_t (a b m H R w r u v δ B L z x e : ℝ)
    (eq : H*δ=(u-v)/2) (su : u^2=1-(b+R*H)^2-(m-(1-R)*H)^2)
    (sv : v^2=1-(b-R*H)^2-(m+(1-R)*H)^2) :
    rowsT (termsF a b m H R w r u v δ B L z x e) =
     Tvec a b m (2*w*(1-R)*H) ((1-R)*H) (R*H) r u v := by
  funext i
  fin_cases i <;> simp [rowsT,termsF,Tvec,← eq] <;>
    first | ring1 | linear_combination sv-su | linear_combination su-sv

theorem rows_eq_g (a b m H R w r u v δ B L z x e : ℝ) :
    let K := 1-R
    let A := 2*w*K
    let U := normU b m R B L e x
    let J := normJ b m H R B L e x
    let ell := (u+v)/2
    rowsG (termsF a b m H R w r u v δ B L z x e) =
     normalWeights a b m H R A B L e x z r ell δ (-normW a A B z/(4*r))
      (mean1 U J ell δ u v) (diff1 U J H ell δ u v) := by
  funext i
  fin_cases i <;> simp [rowsG,termsF,normalWeights] <;> ring

def tReal (q : Params) (B L z x e : ℝ) :=
  let a := q 0
  let b := q 1
  let m := q 2
  let H := q 3
  let R := q 4
  let w := q 5
  let k := (1-R)*H
  let d := R*H
  let r := F a (2*w*(1-R)*H)
  let u := F (b+d) (m-k)
  let v := F (b-d) (m+k)
  let δ := 2*(m*(1-R)-b*R)/(2*((u+v)/2))
  termsF a b m H R w r u v δ B L z x e

set_option maxHeartbeats 1700000 in
theorem packetEq (q : Params) (B L z x e : ℝ) (sp sy : Bool)
    (hh : 0 < q 3) (hr : radii q) :
    packetFor q B (-q 3*L) z x e sp sy = realPack (tReal q B L z x e) sp sy := by
  let a := q 0
  let b := q 1
  let m := q 2
  let H := q 3
  let R := q 4
  let w := q 5
  let A := 2*w*(1-R)
  let k := (1-R)*H
  let d := R*H
  let r := F a (A*H)
  let u := F (b+d) (m-k)
  let v := F (b-d) (m+k)
  let δ := 2*(m*(1-R)-b*R)/(2*((u+v)/2))
  obtain ⟨pr,pu,pv⟩ := hr
  rw [← mul_assoc (2*q 5) (1-q 4) (q 3)] at pr
  have su : u^2=1-(b+d)^2-(m-k)^2 := Real.sq_sqrt pu.le
  have sv : v^2=1-(b-d)^2-(m+k)^2 := Real.sq_sqrt pv.le
  have eq : H*δ=(u-v)/2 := by
    have pos : 0 < u+v := add_pos (Real.sqrt_pos.mpr pu) (Real.sqrt_pos.mpr pv)
    unfold δ
    rw [show 2*((u+v)/2) = u+v by ring,← mul_div_assoc,div_eq_iff pos.ne']
    unfold k d at su sv
    linarith only [su,sv]
  obtain ⟨dr,du,dv⟩ := normalized_speeds a b m H R A B L e x z δ pr pu pv eq
  have eu : u = (u+v)/2+H*δ := by linarith only [eq]
  have ev : v = (u+v)/2-H*δ := by linarith only [eq]
  have g := weights_normal a b m H R A B L e x z r ((u+v)/2) δ _ _ _ pr pu pv rfl eu ev dr du dv
  have t := knots_vec a b m (A*H) k d pr pu pv
  have tg := rows_eq_g a b m H R w r u v δ B L z x e
  have tt := rows_eq_t a b m H R w r u v δ B L z x e eq su sv
  dsimp only [packetFor,point,variation,ordinaryShift]
  rw [← mul_assoc (2*q 5) (1-q 4) (q 3),g,t,← tg,← tt]
  exact pack_rows (tReal q B L z x e) sp sy hh

end Sphere.M715
