import SphereWork.M714.Compact
namespace Sphere.M714Work.Moving
open Sphere.Tasks Sphere.M715
set_option maxHeartbeats 1900000

def uvI (z : Chart) := (z.u.mul z.v).cut (z.ell.square.sub z.q.square)

def coeffs (z : Chart) (H G L D η : Q) : Fin 12 → Q :=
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
  let adj := (four.mul D).mul g
  let Z := ((two.mul (U.add (one.sub L))).sub ((four.mul b).mul B)).sub adj
  let Y := ((two.mul (one.sub L)).sub ((four.mul b).mul B)).add adj
  let p := (one.neg.add (L.div two)).add ((a.add (two.mul b)).mul B)
  let j := ((m.sub ((h.mul H).div (two.mul m))).add (((two.mul B).mul H).mul d)).sub (e.mul a)
  let pi := (p.add (r1.mul ell)).add (r.mul l)
  let pj := (j.add ((r1.mul H.square).mul D)).add (r.mul g)
  let ni := (p.sub (r1.mul ell)).sub (r.mul l)
  let nj := (j.neg.add ((r1.mul H.square).mul D)).add (r.mul g)
  ![(four.mul H).mul B,
    two.mul (e.sub (H.mul B)),
    two.mul (e.neg.sub (H.mul B)),
    H.mul (four.mul U),
    ((two.neg.mul H).mul U).add (two.mul J),
    ((two.neg.mul H).mul U).sub (two.mul J),
    (two.mul H).mul Z,
    (two.mul H).mul Y,
    two.mul ((H.mul pi).add pj),
    two.mul ((H.mul pi).sub pj),
    two.mul ((H.mul ni).sub nj),
    two.mul ((H.mul ni).add nj)]

theorem coeffs_ok {z : Chart} {T R₀ L₀ D₀ E₀ : Q} {a₀ b₀ m₀ H₀ G₀ A₀ r₀ u₀ v₀ δ η₀ : ℝ}
    (hz : z.Has a₀ b₀ m₀ (A₀*H₀) ((1-A₀)*H₀) (G₀*H₀) r₀ u₀ v₀)
    (H : T.Has H₀) (G : R₀.Has G₀) (L : L₀.Has A₀) (D : D₀.Has δ) (η : E₀.Has η₀)
    (hm : 0 < z.m.lo) (h2 : 0 < (M715.R.two.mul z.m).lo)
    (hr : 0 < z.r.lo) (hv : 0 < (M715.R.two.mul (uvI z)).lo) (i : Fin 12) :
    (coeffs z T R₀ L₀ D₀ E₀ i).Has (weightsP a₀ b₀ m₀ H₀ G₀ A₀ r₀ u₀ v₀ δ η₀ i) := by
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
  have adj := (four.mul D).mul g
  have Z := ((two.mul (U.add (one.sub L))).sub ((four.mul b).mul B)).sub adj
  have Y := ((two.mul (one.sub L)).sub ((four.mul b).mul B)).add adj
  have p := (one.neg.add (L.div two (by decide))).add ((a.add (two.mul b)).mul B)
  have j := ((m.sub ((h.mul H).div (two.mul m) h2)).add (((two.mul B).mul H).mul d)).sub (e.mul a)
  have pi := (p.add (r1.mul ell)).add (r.mul l)
  have pj := (j.add ((r1.mul H.square).mul D)).add (r.mul g)
  have ni := (p.sub (r1.mul ell)).sub (r.mul l)
  have nj := (j.neg.add ((r1.mul H.square).mul D)).add (r.mul g)
  fin_cases i
  · exact (four.mul H).mul B
  · exact two.mul (e.sub (H.mul B))
  · exact two.mul (e.neg.sub (H.mul B))
  · exact H.mul (four.mul U)
  · exact ((two.neg.mul H).mul U).add (two.mul J)
  · exact ((two.neg.mul H).mul U).sub (two.mul J)
  · exact (two.mul H).mul Z
  · exact (two.mul H).mul Y
  · exact two.mul ((H.mul pi).add pj)
  · exact two.mul ((H.mul pi).sub pj)
  · exact two.mul ((H.mul ni).sub nj)
  · exact two.mul ((H.mul ni).add nj)

end Sphere.M714Work.Moving
