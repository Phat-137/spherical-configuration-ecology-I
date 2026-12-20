import SphereWork.M714.Special
namespace Sphere.M714Work.Moving
open Sphere.Tasks Sphere.M715
open scoped RealInnerProductSpace
set_option maxHeartbeats 2200000

noncomputable def downG (m h k r u v : ℝ) : Fin 12 → ℝ :=
  let y := m-k
  let du := y/u
  ![0,0,0,0,0,-4*y,2*(m+k+v*du),2*(m+k-v*du),2*(-h+r*du),0,2*(-h-r*du),0]

private lemma ip (x y : E) : ⟪x,y⟫ = x 0*y 0+x 1*y 1+x 2*y 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp [RCLike.inner_apply,conj_trivial,mul_comm]

theorem exact_down (a b m h k d : ℝ) (hu : 0 < 1-(b+d)^2-(m-k)^2) :
    weights (oneFixed a b m h k d) (velocity a b m h k d 0 0 (-1/2) 0 (1/2) 0) =
      downG m h k (F a h) (F (b+d) (m-k)) (F (b-d) (m+k)) := by
  have eu := mul_div_cancel₀ (m-k) (Real.sqrt_pos.mpr hu).ne'
  funext i
  fin_cases i <;>
    simp [weights,edges,mult,velocity,oneFixed,upperV,lowerV,ip,pairPoint,pairBack,xyz,edgeD,downG,
      radialSpeed,F,show (-m-k)^2=(m+k)^2 by ring] <;>
    first | ring1 | linear_combination -2*eu

def downI (p : Chart) : Fin 12 → Q :=
  let y := p.m.sub p.k
  let du := y.div p.u
  let z := p.v.mul du
  let x := p.r.mul du
  let t := p.m.add p.k
  let two := M715.R.two
  ![zero,zero,zero,zero,zero,(RV 4).neg.mul y,two.mul (t.add z),two.mul (t.sub z),
    two.mul (p.h.neg.add x),zero,two.mul (p.h.neg.sub x),zero]

theorem downI_ok {p : Chart} {a b m h k d r u v : ℝ}
    (hp : p.Has a b m h k d r u v) (safe : 0 < p.u.lo) (i : Fin 12) :
    (downI p i).Has (downG m h k r u v i) := by
  have four : (RV 4).Has 4 := by simpa using rv_ok 4
  have y := hp.hm.sub hp.hk
  have du := y.div hp.hu safe
  have z := hp.hv.mul du
  have x := hp.hr.mul du
  have t := hp.hm.add hp.hk
  have two := M715.R.two_ok
  fin_cases i
  · exact zero_ok
  · exact zero_ok
  · exact zero_ok
  · exact zero_ok
  · exact zero_ok
  · exact four.neg.mul y
  · exact two.mul (t.add z)
  · exact two.mul (t.sub z)
  · exact two.mul (hp.hh.neg.add x)
  · exact zero_ok
  · exact two.mul (hp.hh.neg.sub x)
  · exact zero_ok
end Sphere.M714Work.Moving
