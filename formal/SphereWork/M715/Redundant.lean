import SphereWork.M715.Trim
namespace Sphere.M715

def redundant (p : Box36) (large : Bool) :=
  let z := initial p large
  let a := p 0
  let b := p 1
  let m := p 2
  let H := p 3
  let L := p 4
  let K := R.one.sub L
  let A := (R.two.mul (p 5)).mul K
  let xy := (((R.two.mul m).mul L).sub (a.mul A)).sub ((R.two.mul b).mul K)
  let C := R.two.mul ((m.mul K).sub (b.mul L))
  let yy := (R.one.sub z.u.square).sub z.v.square
  let dy := (R.two.mul H).mul C
  let d := (z.b.square.sub z.d.square).sub z.m.square
  let Z := (d.add z.k.square).add (z.u.mul z.v)
  decide ((∃ i, (p i).hi < (p i).lo) ∨ xy.hi ≤ 0 ∨
    (0 < (R.two.mul z.ell).lo ∧
     (if large then 42 else 30)*R.S < 100*max Z.lo
       (max (max (z.t 8).lo (z.t 9).lo) (max (yy.add dy).lo (yy.sub dy).lo))))

set_option maxHeartbeats 1600000 in
theorem redundant_sound {p : Box36} {large : Bool} {x : Params} (hp : holds p x)
    (ok : redundant p large = true) : ¬viable large x := by
  intro hv
  simp only [redundant,decide_eq_true_eq] at ok
  have K := R.one_ok.sub (hp 4)
  have A := (R.two_ok.mul (hp 5)).mul K
  have xy := (((R.two_ok.mul (hp 2)).mul (hp 4)).sub ((hp 0).mul A)).sub ((R.two_ok.mul (hp 1)).mul K)
  rcases ok with ⟨i,h⟩|h|⟨he,h⟩
  · exact h.not_ge (hp i).ordered
  · exact hv.1.not_ge (xy.npos h)
  have z := initial_ok hp hv he
  have C := R.two_ok.mul (((hp 2).mul K).sub ((hp 1).mul (hp 4)))
  have yy := (R.one_ok.sub z.hu.square).sub z.hv.square
  have dy := (R.two_ok.mul (hp 3)).mul C
  have Z := ((((z.hb.square.sub z.hd.square).sub z.hm.square).add z.hk.square).add (z.hu.mul z.hv)).1
  have P := (z.t 8).1
  have N := (z.t 9).1
  have U := (yy.add dy).1
  have V := (yy.sub dy).1
  let k := (1-x 4)*x 3
  let d := x 4*x 3
  let w := 2*x 5*k
  let u := F (x 1+d) (x 2-k)
  let v := F (x 1-d) (x 2+k)
  obtain ⟨_,hu,hv'⟩ := radii_ok hv
  have su : u^2 = 1-(x 1+d)^2-(x 2-k)^2 := Real.sq_sqrt hu.le
  have sv : v^2 = 1-(x 1-d)^2-(x 2+k)^2 := Real.sq_sqrt hv'.le
  let cap : ℝ := if large then 42 else 30
  have FZ : x 1 ^ 2-d^2-x 2 ^ 2+k^2+u*v ≤ cap/100 ∧
      -(x 0)*(x 1+d)+w*(x 2-k)+F (x 0) w*u ≤ cap/100 ∧
      -(x 0)*(x 1-d)-w*(x 2+k)+F (x 0) w*v ≤ cap/100 ∧
      (1-cap/100)/2 ≤ 1-(x 1+d)^2-(x 2-k)^2 ∧ (1-cap/100)/2 ≤ 1-(x 1-d)^2-(x 2+k)^2 := by
    simp only [cap,u,v,w,k,d,F]
    cases large <;> simp only [viable,Bool.false_eq_true,ite_false,ite_true] at hv ⊢ <;>
      obtain ⟨_,⟨_,_,i,j,o,r,s⟩,_⟩ := hv <;>
      exact ⟨by linarith only [o],by linarith only [r],by linarith only [s],by linarith only [i],by linarith only [j]⟩
  obtain ⟨f,p1,n1,u1,v1⟩ := FZ
  let z0 := initial p large
  let p0 := (R.one.sub z0.u.square).sub z0.v.square
  let dd := (R.two.mul (p 3)).mul (R.two.mul (((p 2).mul (R.one.sub (p 4))).sub ((p 1).mul (p 4))))
  let ZZ := (((z0.b.square.sub z0.d.square).sub z0.m.square).add z0.k.square).add (z0.u.mul z0.v)
  have big : cap*68719476736 < 100*max (ZZ.lo:ℝ) (max (max ((z0.t 8).lo:ℝ) ((z0.t 9).lo:ℝ))
      (max ((p0.add dd).lo:ℝ) ((p0.sub dd).lo:ℝ))) := by
    unfold cap
    unfold R.S at h
    exact_mod_cast h
  apply big.not_ge
  simp only [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 100)]
  simp [Tvec] at P N
  simp only [u,v,w,k,d] at su sv f p1 n1 u1 v1
  exact max_le (by linarith only [f,Z]) (max_le
    (max_le (by linarith only [p1,P]) (by linarith only [n1,N]))
    (max_le (by linarith only [su,sv,u1,v1,U]) (by linarith only [su,sv,u1,v1,V])))

end Sphere.M715
