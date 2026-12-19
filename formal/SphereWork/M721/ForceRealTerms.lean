import SphereWork.M721.ForceRowAssembly
import SphereWork.M721.SpecialWeighted
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Pair states of the genuine configuration, not of artificial rows.
The scaled implementation can use the same real data up to the
common positive factor g to the power -n. -/
noncomputable section
namespace Sphere.Proofs.M721Work
open Sphere.Tasks

def actualRowState (n : ℕ) (a b u v x y z : ℝ) (i : Fin 6) : ℝ × ℝ :=
  let p := tableBase a b u v i
  let r := tableAmp a b u v i
  let angle := tableAngle x y z i
  pairState (1+p*Real.cos angle) (r*Real.sin angle) n

def actualForceTerms (n : ℕ) (a b u v x y z : ℝ) : ForceTerms :=
  let S (i : Fin 6) := (actualRowState n a b u v x y z i).1
  let L (i : Fin 6) := (actualRowState n a b u v x y z i).2
  let heightPlus := (1-a*b*Real.cos z+rimRadius a*rimRadius b)^n
  let heightMinus := (1-a*b*Real.cos z-rimRadius a*rimRadius b)^n
  let sc : Fin 11 → ℝ := ![S 0,S 1,S 2,S 3,S 4,S 5,heightPlus,heightMinus,(2*u^2)^n,
    (2*v^2)^n,(2*b^2)^n]
  let C (i : Fin 6) :=
    (tableAmp a b u v i)^2*Real.cos (tableAngle x y z i)*L i-tableBase a b u v i*S i
  let J (i : Fin 6) :=
    Real.cos (tableAngle x y z i)*S i-tableBase a b u v i*(Real.sin (tableAngle x y z i))^2*L i
  ⟨Real.sin x,Real.sin y,Real.sin z,Real.cos x,Real.cos y,Real.cos z,
    a,b,u,v,rimRadius a,rimRadius b,rimRadius u,rimRadius v,sc,C,J,
    Real.sin (x-z)^2*L 2,Real.sin (y-z)^2*L 3⟩

def actualRowMean (n : ℕ) (a b u v x y z omega X Y Z db du dv : ℝ) (i : Fin 6) : ℝ :=
  let F := cubeWeightedEdge n a b u v x y z omega X Y Z db du dv
  (F (rowPosFrom i) (rowPosTo i)+F (rowNegFrom i) (rowNegTo i))/2

lemma actualRowMean_calc
    (n : ℕ) (a b u v x y z omega X Y Z db du dv : ℝ) (i : Fin 6)
    (hu : rimRadius u≠0) (hv : rimRadius v≠0) (hu1 : u^2≤1) (hv1 : v^2≤1) :
    let T := actualForceTerms n a b u v x y z
    actualRowMean n a b u v x y z omega X Y Z db du dv i =
      T.C i*Real.sin (tableAngle x y z i)*tableAngleSpeed omega X Y Z i+
      T.J i*(tableSlopeData a b u v db du dv i).1+
      Real.sin (tableAngle x y z i)^2*(actualRowState n a b u v x y z i).2*
        (if i=2 ∨ i=3 then b*db else 0) := by
  have h := actual_pair_force n a b u v x y z omega X Y Z db du dv i
  dsimp only at h ⊢
  rw [table_radial_norm_derivative a b u v db du dv hu hv hu1 hv1 i] at h
  exact h

private lemma sin_difference_with_slopes {x y px py : ℝ}
    (hx : Real.sin x=Real.cos x*px) (hy : Real.sin y=Real.cos y*py) :
    Real.sin (x-y)=Real.cos x*Real.cos y*(px-py) := by
  rw [Real.sin_sub,hx,hy]
  ring

theorem actual_table_raw_force (n : ℕ) (a b u v x y z omega X Y Z db du dv : ℝ)
    (hb : b^2<1) (hu : u^2<1) (hv : v^2<1)
    (hx : Real.sin x=Real.cos x*X) (hy : Real.sin y=Real.cos y*Y)
    (hz : Real.sin z=Real.cos z*Z) :
    let T := actualForceTerms n a b u v x y z
    edgePowerD (fourFixed a b u v x y z) (cubeVelocity b u v x y z omega X Y Z db du dv a) n =
      2*rawTableForce T X Y Z omega du dv db := by
  dsimp only
  let T := actualForceTerms n a b u v x y z
  let F := cubeWeightedEdge n a b u v x y z omega X Y Z db du dv
  let M := actualRowMean n a b u v x y z omega X Y Z db du dv
  have hU : rimRadius u≠0 := (Real.sqrt_pos.2 (sub_pos.mpr hu)).ne'
  have hV : rimRadius v≠0 := (Real.sqrt_pos.2 (sub_pos.mpr hv)).ne'
  have hs (i : Fin 6) := actualRowMean_calc n a b u v x y z omega X Y Z db du dv i hU hV hu.le hv.le
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  have h3 := hs 3
  have h4 := hs 4
  have h5 := hs 5
  have hxz := sin_difference_with_slopes hx hz
  have hyz := sin_difference_with_slopes hy hz
  have hxy := sin_difference_with_slopes hx hy
  obtain ⟨hd4,hd5⟩ := paired_high_row_dp a b u v db du dv
  have ha0 : M 0=T.C 0*T.sx*(X-omega)+T.J 0*a*du := by
    have hsx0 : T.sx=Real.sin x := rfl
    have ha0' : M 0=T.C 0*Real.sin x*(X-omega)+T.J 0*(a*du) := by
      simpa [M,T,tableAngle,tableAngleSpeed,tableSlopeData,show ¬((0:Fin 6)=2 ∨ (0:Fin 6)=3) by decide,if_false,mul_zero,add_zero] using h0
    rw [ha0',hsx0]
    ring
  have ha1 : M 1=T.C 1*T.sy*(Y-omega)-T.J 1*a*dv := by
    change M 1=T.C 1*Real.sin y*(Y-omega)-T.J 1*a*dv
    have h1' : M 1=T.C 1*Real.sin y*(Y-omega)+T.J 1*(-a*dv) := by
      simpa [M,T,tableAngle,tableAngleSpeed,tableSlopeData,show ¬((1:Fin 6)=2 ∨ (1:Fin 6)=3) by decide,if_false,mul_zero,add_zero] using h1
    rw [h1']
    ring
  have ha2 : M 2=T.C 2*T.cx*T.cz*(X-Z)^2+T.J 2*(-b*du-u*db)+T.lat2*b*db := by
    change M 2=T.C 2*Real.cos x*Real.cos z*(X-Z)^2+T.J 2*(-b*du-u*db)+
      (Real.sin (x-z)^2*(actualRowState n a b u v x y z 2).2)*b*db
    have h2' : M 2=T.C 2*Real.sin (x-z)*(X-Z)+T.J 2*(-b*du-u*db)+
        Real.sin (x-z)^2*(actualRowState n a b u v x y z 2).2*(b*db) := by
      simpa [M,T,tableAngle,tableAngleSpeed,tableSlopeData,show (2:Fin 6)=2 ∨ (2:Fin 6)=3 by decide,if_true] using h2
    rw [h2',hxz]
    ring
  have ha3 : M 3=T.C 3*T.cy*T.cz*(Y-Z)^2+T.J 3*(b*dv+v*db)+T.lat3*b*db := by
    change M 3=T.C 3*Real.cos y*Real.cos z*(Y-Z)^2+T.J 3*(b*dv+v*db)+
      (Real.sin (y-z)^2*(actualRowState n a b u v x y z 3).2)*b*db
    have h3' : M 3=T.C 3*Real.sin (y-z)*(Y-Z)+T.J 3*(b*dv+v*db)+
        Real.sin (y-z)^2*(actualRowState n a b u v x y z 3).2*(b*db) := by
      simpa [M,T,tableAngle,tableAngleSpeed,tableSlopeData,show (3:Fin 6)=2 ∨ (3:Fin 6)=3 by decide,if_true] using h3
    rw [h3',hyz]
    ring
  have ha4 : M 4=T.C 4*T.cx*T.cy*(X-Y)^2+
      T.J 4*(-(T.v+T.u*T.V/T.U)*du-(T.u+T.v*T.U/T.V)*dv) := by
    change M 4=T.C 4*Real.cos x*Real.cos y*(X-Y)^2+
      T.J 4*(-(v+u*rimRadius v/rimRadius u)*du-(u+v*rimRadius u/rimRadius v)*dv)
    have h4' : M 4=T.C 4*Real.sin (x-y)*(X-Y)+T.J 4*(tableSlopeData a b u v db du dv 4).1 := by
      simpa [M,T,tableAngle,tableAngleSpeed,tableSlopeData,show ¬((4:Fin 6)=2 ∨ (4:Fin 6)=3) by decide,if_false,mul_zero,add_zero] using h4
    rw [h4',hxy,hd4]
    ring
  have ha5 : M 5=T.C 5*T.cx*T.cy*(X-Y)^2+
      T.J 5*((-T.v+T.u*T.V/T.U)*du+(-T.u+T.v*T.U/T.V)*dv) := by
    change M 5=T.C 5*Real.cos x*Real.cos y*(X-Y)^2+
      T.J 5*((-v+u*rimRadius v/rimRadius u)*du+(-u+v*rimRadius u/rimRadius v)*dv)
    have h5' : M 5=T.C 5*Real.sin (x-y)*(X-Y)+T.J 5*(tableSlopeData a b u v db du dv 5).1 := by
      simpa [M,T,tableAngle,tableAngleSpeed,tableSlopeData,show ¬((5:Fin 6)=2 ∨ (5:Fin 6)=3) by decide,if_false,mul_zero,add_zero] using h5
    rw [h5',hxy,hd5]
    ring
  have hp : 2*(F 0 2+F 0 3)+F 0 1+F 2 3+F 4 5+F 6 7 =
      2*((T.S 6+T.S 7)*(T.a*T.b*T.sz*(Z-omega)-T.a*T.cz*db)-
        (T.S 6-T.S 7)*(T.b*T.A/T.B)*db+2*T.b*T.S 10*db+2*T.u*T.S 8*du+2*T.v*T.S 9*dv) :=
    special_weighted_sum n a b u v x y z omega X Y Z db du dv hb hu hv
  have hsum := cube_weighted_ledger n a b u v x y z omega X Y Z db du dv
  change edgePowerD (fourFixed a b u v x y z) (cubeVelocity b u v x y z omega X Y Z db du dv a) n=
    2*rawTableForce T X Y Z omega du dv db
  rw [hsum]
  change 2*(F 0 5+F 0 4)+2*(F 0 7+F 0 6)+2*(F 2 4+F 2 5)+2*(F 2 6+F 2 7)+
    (F 4 6+F 5 7)+(F 4 7+F 5 6)+2*(F 0 2+F 0 3)+F 0 1+F 2 3+F 4 5+F 6 7 =
      2*rawTableForce T X Y Z omega du dv db
  have hcollect :
      2*(F 0 5+F 0 4)+2*(F 0 7+F 0 6)+2*(F 2 4+F 2 5)+2*(F 2 6+F 2 7)+
        (F 4 6+F 5 7)+(F 4 7+F 5 6)+2*(F 0 2+F 0 3)+F 0 1+F 2 3+F 4 5+F 6 7 =
      4*(M 0+M 1+M 2+M 3)+2*(M 4+M 5)+(2*(F 0 2+F 0 3)+F 0 1+F 2 3+F 4 5+F 6 7) := by
    simp [M,actualRowMean,rowPosFrom,rowPosTo,rowNegFrom,rowNegTo,F]
    ring
  rw [hcollect,ha0,ha1,ha2,ha3,ha4,ha5,hp]
  unfold rawTableForce
  have hA : T.a=a := rfl
  have hB : T.b=b := rfl
  have hU' : T.u=u := rfl
  have hV' : T.v=v := rfl
  simp only [hA,hB,hU',hV']
  ring

end Sphere.Proofs.M721Work
