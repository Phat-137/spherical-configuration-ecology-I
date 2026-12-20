import SphereWork.M714.Lift
namespace Sphere.M714Work
set_option maxHeartbeats 2000000

def slopeMinus (c : Fin 6 → R) (e : Enclosure) : R :=
  let a := c 0
  let b := c 1
  let m := c 2
  let G := c 4
  let L := c 5
  let r := e.r2.sqrt
  let ell := mean c e
  let ratio := r.div ell
  let t := ((m.mul L).sub (a.mul G)).sub (r.mul (delta c ell))
  let y := (m.sub (G.mul (a.sub (b.mul ratio)))).sub
    ((m.mul (one.sub L)).mul (one.add ratio))
  t.cut y

variable {c : Fin 6 → R} {e : Enclosure} {x : Params} {r u v : ℝ}

theorem both_ok (d : Data c e x r u v) (p : 0 < (rough e).lo) (pm : 0 < (mean c e).lo) :
    ((c 3).mul (slopePlus c e)).Has (x 5*x 3*x 2-x 0*(x 4*x 3)+r*((u-v)/2)) ∧
    ((c 3).mul (slopeMinus c e)).Has (x 5*x 3*x 2-x 0*(x 4*x 3)-r*((u-v)/2)) := by
  let ell := (u+v)/2
  let D := 2*(x 2*(1-x 5)-x 1*x 4)/(2*ell)
  have hell : 0 < ell := by unfold ell; linarith only [d.up,d.vp]
  have ee : x 3*D = (u-v)/2 := (height_identities d.up d.vp d.usq d.vsq).1
  have ht := d.mean_ok p
  have hD : (delta c (mean c e)).Has D := delta_ok d.cx d.hb pm ht
  have ratio : (e.r2.sqrt.div (mean c e)).Has (r/ell) := d.rr.div ht pm
  have a := d.cx 0
  have b := d.cx 1
  have m := d.cx 2
  have G := d.cx 4
  have L := d.cx 5
  have t := (m.mul L).sub (a.mul G)
  have y := (m.sub (G.mul (a.add (b.mul ratio)))).add
    ((m.mul (one_ok.sub L)).mul (ratio.sub one_ok))
  have z := (m.sub (G.mul (a.sub (b.mul ratio)))).sub
    ((m.mul (one_ok.sub L)).mul (one_ok.add ratio))
  rw [show x 2 - x 4 * (x 0 + x 1*(r/ell)) + x 2*(1-x 5)*(r/ell-1) =
      x 2*x 5-x 0*x 4+r*D by unfold D; field_simp; ring] at y
  rw [show x 2 - x 4 * (x 0 - x 1*(r/ell)) - x 2*(1-x 5)*(1+r/ell) =
      x 2*x 5-x 0*x 4-r*D by unfold D; field_simp; ring] at z
  have hp := (d.cx 3).mul ((t.add (d.rr.mul hD)).cut y)
  have hn := (d.cx 3).mul ((t.sub (d.rr.mul hD)).cut z)
  rw [← ee]
  have oe {i : R} {a b : ℝ} (h : i.Has a) (e : a = b) : i.Has b := e ▸ h
  exact ⟨oe hp (by ring),oe hn (by ring)⟩

def centredT (c : Fin 6 → R) (e : Enclosure) : Fin 12 → R :=
  let a := c 0
  let b := c 1
  let m := c 2
  let H := c 3
  let r := e.r2.sqrt
  let u := e.u2.sqrt
  let v := e.v2.sqrt
  let ell := mean c e
  let q := H.mul (delta c ell)
  let pp := H.mul (slopePlus c e)
  let nn := H.mul (slopeMinus c e)
  let X := b.add e.d
  let Y := b.sub e.d
  let A := (a.neg.mul b).sub (e.h.mul e.k)
  let P := A.add (r.mul ell)
  let N := A.sub (r.mul ell)
  let ax := (a.neg.mul X).add (e.h.mul (m.sub e.k))
  let ay := (a.neg.mul Y).sub (e.h.mul (m.add e.k))
  let uv := (u.mul v).cut (ell.square.sub q.square)
  let z := ((b.square.sub e.d.square).sub m.square).add e.k.square
  let avg := (two.mul (((b.square.add e.d.square).add m.square).add e.k.square)).sub one
  let tg := (two.mul H).mul (C c)
  ![a.neg,X,Y,one.sub (two.mul e.r2),
    (one.sub (two.mul e.v2)).cut (avg.add tg),
    (one.sub (two.mul e.u2)).cut (avg.sub tg),
    (one.sub (two.mul ((e.d.square.add m.square).add q.square))).cut (z.add uv),
    (one.neg.add (two.mul ((b.square.add e.k.square).add q.square))).cut (z.sub uv),
    (P.add pp).cut (ax.add (r.mul u)),(P.sub pp).cut (ay.add (r.mul v)),
    (N.add nn).cut (ax.sub (r.mul u)),(N.sub nn).cut (ay.sub (r.mul v))]

theorem centredT_ok (d : Data c e x r u v) (p : 0 < (rough e).lo) (pm : 0 < (mean c e).lo)
    (rs : r^2 = 1-(x 0)^2-(x 5*x 3)^2) (i : Fin 12) :
    (centredT c e i).Has
      (M715.Tvec (x 0) (x 1) (x 2) (x 5*x 3) ((1-x 5)*x 3) (x 4*x 3) r u v i) := by
  have oe {i : R} {a b : ℝ} (h : i.Has a) (e : a = b) : i.Has b := e ▸ h
  obtain ⟨h,k,D,r2,u2,v2⟩ := d.he
  have a := d.cx 0
  have b := d.cx 1
  have m := d.cx 2
  have X := b.add D
  have Y := b.sub D
  have ell := d.mean_ok p
  have q := (d.cx 3).mul (delta_ok d.cx d.hb pm ell)
  rw [(height_identities d.up d.vp d.usq d.vsq).1] at q
  obtain ⟨pp,nn⟩ := both_ok d p pm
  have A := (a.neg.mul b).sub (h.mul k)
  have P := A.add (d.rr.mul ell)
  have N := A.sub (d.rr.mul ell)
  have ax := (a.neg.mul X).add (h.mul (m.sub k))
  have ay := (a.neg.mul Y).sub (h.mul (m.add k))
  have uv := (d.uu.mul d.vv).cut (oe (ell.square.sub q.square) (by ring))
  have z := ((b.square.sub D.square).sub m.square).add k.square
  have avg := (two_ok.mul (((b.square.add D.square).add m.square).add k.square)).sub one_ok
  have tg := (two_ok.mul (d.cx 3)).mul (C_ok d.cx d.hb)
  have vq := d.vsq
  have uq := d.usq
  rw [← rs] at r2
  rw [← vq] at v2
  rw [← uq] at u2
  fin_cases i
  · exact a.neg
  · exact X
  · exact Y
  · exact one_ok.sub (two_ok.mul r2)
  · exact (one_ok.sub (two_ok.mul v2)).cut (oe (avg.add tg) (by rw [vq];ring))
  · exact (one_ok.sub (two_ok.mul u2)).cut (oe (avg.sub tg) (by rw [uq];ring))
  · exact (one_ok.sub (two_ok.mul ((D.square.add m.square).add q.square))).cut
      (oe (z.add uv) (by linear_combination uq/2+vq/2))
  · exact (one_ok.neg.add (two_ok.mul ((b.square.add k.square).add q.square))).cut
      (oe (z.sub uv) (by linear_combination -uq/2-vq/2))
  · exact (P.add pp).cut (oe (ax.add (d.rr.mul d.uu)) (by ring))
  · exact (P.sub pp).cut (oe (ay.add (d.rr.mul d.vv)) (by ring))
  · exact (N.add nn).cut (oe (ax.sub (d.rr.mul d.uu)) (by ring))
  · exact (N.sub nn).cut (oe (ay.sub (d.rr.mul d.vv)) (by ring))

end Sphere.M714Work
