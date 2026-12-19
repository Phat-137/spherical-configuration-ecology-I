import SphereWork.M721.IntegerPosCert
import SphereWork.M721.NearQ1Transfer
import SphereWork.M721.NearMatrixTransfer
import SphereWork.M721.NearConstantForce
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Real lower matrix for the already checked near Q1 ticks.
Choosing endpoints for Y and Z is justified before changing coordinates.
This section leaves the componentwise enclosure hypotheses explicit. -/
noncomputable section
namespace Sphere.Proofs.M721Work

lemma near_constant_force_ge_sq {H dH K A1 A2 A3 X D phi Q0 : ℝ}
    (hD : 0<(1:ℝ)/2+H*A3)
    (hphi : (A1^2+A2^2)/(4*((1:ℝ)/2+H*A3))≤phi)
    (hdH : dH=K*(A1*X+A2*D+A3*K)+H*phi*(X^2+D^2))
    (hQ0 : Q0=2*(H*dH+K^2)) :
    K^2≤Q0 := by
  have h := tinyH_square (K:=K) (X:=X) (D:=D) hD hphi
  rw [← hdH] at h
  rw [hQ0]
  linarith only [h]

def nearPhysicalLowerMat (P N B : Mat6) (I Y0 Z0 pf nf bf pen : ℝ) : Mat6 :=
  (⟨I+Y0+Z0,Z0,Y0+Z0,-Z0,-Y0-Z0,Z0⟩ : Mat6).add
    ((((P.scale pf).add (N.scale nf)).add (B.scale bf)).add ⟨-pen,-pen,-pen,0,0,0⟩)

lemma nearPhysicalLowerMat_eval (P N B : Mat6) (I Y0 Z0 pf nf bf pen X W D : ℝ) :
    (nearPhysicalLowerMat P N B I Y0 Z0 pf nf bf pen).eval X W D =
      I*X^2+Y0*(X-D)^2+Z0*(X-W-D)^2+
        pf*P.eval X W D+nf*N.eval X W D+bf*B.eval X W D-pen*(X^2+W^2+D^2) := by
  simp only [nearPhysicalLowerMat,Mat6.eval_add,Mat6.eval_scale]
  unfold Mat6.eval quad3
  dsimp only
  ring

def Mat6.EnclosedBy (M : Mat6) (F : IntervalSymmetric3) : Prop :=
  F.a.encloses M.xx ∧ F.b.encloses M.ww ∧ F.c.encloses M.dd ∧
    F.w.encloses M.xw ∧ F.f.encloses M.xd ∧ F.g.encloses M.wd

lemma Mat6.checked_pos {M : Mat6} {F : IntervalSymmetric3}
    (h : M.EnclosedBy F) (hp : integerPosCert F) {x y z : ℝ}
    (hn : x≠0 ∨ y≠0 ∨ z≠0) : 0<M.eval x y z := by
  obtain ⟨ha,hb,hc,hw,hf,hg⟩ := h
  exact integerPosCert_sound hp ha hb hc hw hf hg hn

set_option maxHeartbeats 700000 in
theorem near_Q1_of_enclosed_rebased
    (T : IntervalSymmetric3) (certificate : integerPosCert T) (P N B : Mat6) {X W D p q r I J Y0 Z0 pf nf bf Gstar G Gmin
      Gz C gamma rho b db E Q0 Q1 M : ℝ}
    (hr : r≠0) (hh : I+J-r*(p-q)≠0)
    (hY : Y0≤J) (hZ : Z0≤-r^2)
    (hG : 0<G) (hstar : G≤Gstar) (hmin : 0<Gmin) (hscale : gamma^2*Gmin≤G)
    (hb : 0≤b) (hGz : -(rho*G)≤Gz)
    (hE : E^2≤C^2*gamma^4*(X^2+W^2+D^2))
    (hdb : db=-((X^2+W^2+D^2)/100))
    (hM : M=I*X^2+J*(X-D)^2-r^2*(X-W-D)^2+
      pf*P.eval X W D+nf*N.eval X W D+bf*B.eval X W D)
    (hn : X≠0 ∨ W≠0 ∨ D≠0) :
    let h := I+J-r*(p-q)
    let k := (q+r-p)/r
    let ell := (q+r)/r
    let K := p*X-q*(X-D)-r*(X-D-W)
    let L := -I*X-J*(X-D)+r^2*(X-D-W)
    let Xr := -r/h
    let Xl := -1/h
    let Xd := (J+r*q)/h
    let pen := (rho*b)/100+C^2*gamma^2/Gmin
    let A := nearPhysicalLowerMat P N B I Y0 Z0 pf nf bf pen
    let F := A.nearKJMatrix Xr Xl Xd (k*Xr+1/r) (k*Xl) (k*Xd-ell) Gstar
    F.EnclosedBy T →
    K^2≤Q0 →
    Q1=Q0+G*M-Gz*b*db+2*L*(L+E) → 0<Q1 := by
  dsimp only
  intro hF hQ0 hQ1
  let h := I+J-r*(p-q)
  let k := (q+r-p)/r
  let ell := (q+r)/r
  let K := p*X-q*(X-D)-r*(X-D-W)
  let L := -I*X-J*(X-D)+r^2*(X-D-W)
  let xr := -r/h
  let xl := -1/h
  let xd := (J+r*q)/h
  let penalty := (rho*b)/100+C^2*gamma^2/Gmin
  let A := nearPhysicalLowerMat P N B I Y0 Z0 pf nf bf penalty
  have hs := nearLinearSolve (p:=p) (q:=q) (I:=I) (J:=J) (X:=X) (W:=W) (D:=D) hr hh
  change X=(-r*K-L+(J+r*q)*D)/h ∧ W=k*X-ell*D+K/r at hs
  have hx : xr*K+xl*L+xd*D=X := by
    rw [hs.1]
    dsimp only [xr,xl,xd]
    ring
  have hw : (k*xr+1/r)*K+(k*xl)*L+(k*xd-ell)*D=W := by
    rw [hs.2,← hx]
    ring
  have hNZ : K≠0 ∨ L≠0 ∨ D≠0 := Mat6.nonzero_KJR_of_rebase
    (by rwa [hx,hw] : (xr*K+xl*L+xd*D)≠0 ∨
      ((k*xr+1/r)*K+(k*xl)*L+(k*xd-ell)*D)≠0 ∨ D≠0)
  have hpos : 0<(A.nearKJMatrix xr xl xd (k*xr+1/r) (k*xl) (k*xd-ell) Gstar).eval K L D :=
    Mat6.checked_pos hF certificate hNZ
  rw [Mat6.eval_nearKJMatrix,hx,hw] at hpos
  have hp : A.eval X W D ≤ M-penalty*(X^2+W^2+D^2) := by
    unfold A
    rw [nearPhysicalLowerMat_eval,hM]
    have hy := mul_le_mul_of_nonneg_right hY (sq_nonneg (X-D))
    have hz := mul_le_mul_of_nonneg_right hZ (sq_nonneg (X-W-D))
    linarith only [hy,hz]
  have hel := near_Q1_lower_transfer hG hstar hmin hscale hb
    (add_nonneg (add_nonneg (sq_nonneg X) (sq_nonneg W)) (sq_nonneg D)) hGz hE hdb hQ0 hQ1
  have hstep : A.eval X W D+(K^2+L^2)/Gstar ≤
      M-penalty*(X^2+W^2+D^2)+(K^2+L^2)/Gstar :=
    add_le_add_left hp ((K^2+L^2)/Gstar)
  have heq : M-penalty*(X^2+W^2+D^2)+(K^2+L^2)/Gstar =
      M+(K^2+L^2)/Gstar-penalty*(X^2+W^2+D^2) := by ring
  have he : 0<Q1/G := hpos.trans_le (hstep.trans (heq.le.trans hel))
  exact (div_pos_iff_of_pos_right hG).mp he

end Sphere.Proofs.M721Work
