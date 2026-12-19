import SphereWork.M714.Cert
namespace Sphere.M714Work.Moving
open Sphere.Tasks Sphere.M715
set_option maxHeartbeats 4000000

def gather (z : Chart) (H G L D η cp cn ct : Q) (t : Fin 12 → Q) : Bundle :=
  let one := M715.R.one
  let two := M715.R.two
  let four := RV 4
  let a := z.a
  let b := z.b
  let m := z.m
  let h := z.h
  let k := z.k
  let d := z.d
  let r := z.r
  let u := z.u
  let v := z.v
  let ell := z.ell
  let q := z.q
  let B := (η.mul G).div (two.mul m)
  let e := (η.mul (a.add b)).div (two.mul m)
  let U := L.sub ((two.mul a).mul B)
  let J := ((m.sub ((two.mul b).mul e)).sub ((H.mul k).div m)).add (((two.mul d).mul B).mul H)
  let r1 := U.neg.div r
  let uv := (u.mul v).cut (ell.square.sub q.square)
  let l := ((U.mul ell).sub (J.mul D)).div (two.mul uv)
  let g := ((J.mul ell).sub ((U.mul H.square).mul D)).div (two.mul uv)
  let adj := (ct.mul (J.sub (((U.mul H.square).mul ct).div (two.mul ell.square)))).div uv
  let Z := ((two.mul (U.add (one.sub L))).sub ((four.mul b).mul B)).sub adj
  let Y := ((two.mul (one.sub L)).sub ((four.mul b).mul B)).add adj
  let p := (one.neg.add (L.div two)).add ((a.add (two.mul b)).mul B)
  let j := ((m.sub ((h.mul H).div (two.mul m))).add (((two.mul B).mul H).mul d)).sub (e.mul a)
  let pi := (p.add (r1.mul ell)).add (r.mul l)
  let pj := (j.add ((r1.mul H.square).mul D)).add (r.mul g)
  let ni := (p.sub (r1.mul ell)).sub (r.mul l)
  let nj := (j.neg.add ((r1.mul H.square).mul D)).add (r.mul g)
  let base := (a.neg.mul b).sub (h.mul k)
  let center := (two.mul (((b.square.add d.square).add m.square).add k.square)).sub one
  let slope := two.mul ct
  ⟨H,t,coeffs z H G L D η,
    ![four.mul B,zero,zero,four.mul U,zero,zero,two.mul Z,two.mul Y,zero,zero,zero,zero],
    ⟨b,G,two.neg.mul B,two.mul e⟩,
    ⟨center,slope,two.neg.mul U,two.mul J⟩,
    ⟨base.add (r.mul ell),cp,two.mul pi,two.mul pj⟩,
    ⟨base.sub (r.mul ell),cn,two.mul ni,two.neg.mul nj⟩⟩

theorem gather_ok {t : Fin 12 → Q} {cp cn ct : Q} {z : Chart} {T R₀ L₀ D₀ E₀ : Q} {a₀ b₀ m₀ H₀ G₀ A₀ r₀ u₀ v₀ δ η₀ : ℝ}
    (hz : z.Has a₀ b₀ m₀ (A₀*H₀) ((1-A₀)*H₀) (G₀*H₀) r₀ u₀ v₀)
    (H : T.Has H₀) (G : R₀.Has G₀) (L : L₀.Has A₀) (D : D₀.Has δ) (η : E₀.Has η₀)
    (hm : 0 < z.m.lo) (h2 : 0 < (M715.R.two.mul z.m).lo)
    (hr : 0 < z.r.lo) (hv : 0 < (M715.R.two.mul (uvI z)).lo)
    (pos : 0 < H₀)
    (hu2 : u₀^2 = 1-(b₀+G₀*H₀)^2-(m₀-(1-A₀)*H₀)^2)
    (hv2 : v₀^2 = 1-(b₀-G₀*H₀)^2-(m₀+(1-A₀)*H₀)^2)
    (cplus : cp.Has (m₀*A₀-a₀*G₀+r₀*δ)) (cminus : cn.Has (m₀*A₀-a₀*G₀-r₀*δ))
    (hc : ct.Has (2*(m₀*(1-A₀)-b₀*G₀)))
    (hδ : δ = 2*(m₀*(1-A₀)-b₀*G₀)/(2*((u₀+v₀)/2)))
    (he : 0 < (M715.R.two.mul z.ell.square).lo) (he₀ : 0 < (u₀+v₀)/2)
    (hv' : 0 < (uvI z).lo)
    (hd : H₀*δ=(u₀-v₀)/2)
    (ht : ∀ i, (t i).Has (Tvec a₀ b₀ m₀ (A₀*H₀) ((1-A₀)*H₀) (G₀*H₀) r₀ u₀ v₀ i)) :
    (gather z T R₀ L₀ D₀ E₀ cp cn ct t).Has H₀
      (Tvec a₀ b₀ m₀ (A₀*H₀) ((1-A₀)*H₀) (G₀*H₀) r₀ u₀ v₀)
      (weightsP a₀ b₀ m₀ H₀ G₀ A₀ r₀ u₀ v₀ δ η₀) := by
  have one := M715.R.one_ok
  have two := M715.R.two_ok
  have four : (RV 4).Has 4 := by simpa using rv_ok 4
  have a := hz.ha
  have b := hz.hb
  have m := hz.hm
  have h := hz.hh
  have k := hz.hk
  have d := hz.hd
  have r := hz.hr
  have u := hz.hu
  have v := hz.hv
  have ell := hz.he
  have q := hz.hq
  have B := (η.mul G).div (two.mul m) h2
  have e := (η.mul (a.add b)).div (two.mul m) h2
  have U := L.sub ((two.mul a).mul B)
  have J := ((m.sub ((two.mul b).mul e)).sub ((H.mul k).div m hm)).add (((two.mul d).mul B).mul H)
  have r1 := U.neg.div r hr
  have uv := (u.mul v).cut (show (z.ell.square.sub z.q.square).Has (u₀*v₀) by rw [show u₀*v₀ = ((u₀+v₀)/2)^2-((u₀-v₀)/2)^2 by ring];exact ell.square.sub q.square)
  have den := two.mul uv
  rw [← mul_assoc] at den
  have l := ((U.mul ell).sub (J.mul D)).div den hv
  have g := ((J.mul ell).sub ((U.mul H.square).mul D)).div den hv
  have adj := (hc.mul (J.sub (((U.mul H.square).mul hc).div (two.mul ell.square) he))).div uv hv'
  have hE : 0 < u₀+v₀ := by linarith only [he₀]
  have conv (J U : ℝ) :
      2*(m₀*(1-A₀)-b₀*G₀)*(J-U*H₀^2*(2*(m₀*(1-A₀)-b₀*G₀))/(2*((u₀+v₀)/2)^2))/(u₀*v₀) =
        4*δ*((J*((u₀+v₀)/2)-U*H₀^2*δ)/(2*u₀*v₀)) := by
    rw [hδ]
    rw [show 2*u₀*v₀=2*(u₀*v₀) by ring,div_mul_eq_div_div _ 2 (u₀*v₀),← mul_div_assoc]
    congr 1
    field_simp
    ring
  rw [conv] at adj
  have Z := ((two.mul (U.add (one.sub L))).sub ((four.mul b).mul B)).sub adj
  have Y := ((two.mul (one.sub L)).sub ((four.mul b).mul B)).add adj
  have p := (one.neg.add (L.div two (by decide))).add ((a.add (two.mul b)).mul B)
  have j := ((m.sub ((h.mul H).div (two.mul m) h2)).add (((two.mul B).mul H).mul d)).sub (e.mul a)
  have pi := (p.add (r1.mul ell)).add (r.mul l)
  have pj := (j.add ((r1.mul H.square).mul D)).add (r.mul g)
  have ni := (p.sub (r1.mul ell)).sub (r.mul l)
  have nj := (j.neg.add ((r1.mul H.square).mul D)).add (r.mul g)
  have base := (a.neg.mul b).sub (h.mul k)
  have center := (two.mul (((b.square.add d.square).add m.square).add k.square)).sub one
  have slope := two.mul hc
  have scale {j : Q} {x y : ℝ} (hh : j.Has x) (eq : x*H₀=y) : j.Has (y/H₀) := by
    rwa [← eq,mul_div_cancel_right₀ _ pos.ne']
  refine ⟨H,ht,coeffs_ok hz H G L D η hm h2 hr hv,?_,?_,?_,?_,?_⟩
  · intro i hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact scale (four.mul B) (by simp [weightsP,mean1,diff1];ring)
    · exact scale (four.mul U) (by simp [weightsP,mean1,diff1];ring)
    · exact scale (two.mul Z) (by simp [weightsP,mean1,diff1];ring)
    · exact scale (two.mul Y) (by simp [weightsP,mean1,diff1];ring)
  · refine ⟨_,_,_,_,b,G,two.neg.mul B,two.mul e,?_,?_,?_,?_⟩ <;> simp [Tvec,weightsP] <;> ring
  · refine ⟨_,_,_,_,center,slope,two.neg.mul U,two.mul J,?_,?_,?_,?_⟩
    · simp [Tvec];rw [hv2];ring
    · simp [Tvec];rw [hu2];ring
    · simp [weightsP,mean1,diff1];ring
    · simp [weightsP,mean1,diff1];ring
  · refine ⟨_,_,_,_,base.add (r.mul ell),cplus,two.mul pi,two.mul pj,?_,?_,?_,?_⟩
    · simp [Tvec];linear_combination -r₀*hd
    · simp [Tvec];linear_combination -r₀*hd
    · simp [weightsP,mean1,diff1];ring
    · simp [weightsP,mean1,diff1];ring
  · refine ⟨_,_,_,_,base.sub (r.mul ell),cminus,two.mul ni,two.neg.mul nj,?_,?_,?_,?_⟩
    · simp [Tvec];linear_combination r₀*hd
    · simp [Tvec];linear_combination r₀*hd
    · simp [weightsP,mean1,diff1];ring
    · simp [weightsP,mean1,diff1];ring

end Sphere.M714Work.Moving
