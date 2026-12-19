import SphereWork.M715.OrderI
namespace Sphere.M715

structure Row where
  x : ℤ
  y : ℤ
  p : ℤ

def Row.test (r : Row) (t : AtData) (w : R) (n : ℤ) (skip : ℕ) :=
  ((skip == 1 && r.x == 0 && decide (0 ≤ t.X.c.lo)) || t.X.test t.H w r.x) &&
  ((skip == 2 && r.y == 0 && decide (0 ≤ t.Y.c.lo)) || t.Y.test t.H w r.y) &&
  ((skip == 3 && r.p == 0 && decide (0 ≤ t.P.c.lo)) || t.P.test t.H w r.p) &&
  decide (n ≤ (t.residue w).lo + 2*r.x + r.y + 2*r.p)

theorem PairData.Has.omitTop {t : PairData} {H U V A B : ℝ} (h : t.Has H U V A B)
    (hh : 0 < H) (hc : 0 ≤ t.c.lo) :
    H*decode 0 ≤ A*max 0 (U-U)+B*max 0 (V-U) := by
  obtain ⟨p,c,i,j,hp,he,hi,hj,rfl,rfl,rfl,rfl⟩ := h.rep
  have e : p-H*c-(p+H*c) ≤ 0 := by linarith [mul_nonneg hh.le (he.nonneg hc)]
  simp [max_eq_left e,decode]

theorem Row.sound {r : Row} {t : AtData} {q : Packet} {w : R} {W : ℝ} {n : ℤ} {s : ℕ}
    (ht : t.Has q) (hw : w.Has W) (hh : 0 < q.H)
    (sx : s = 1 → W = q.X) (sy : s = 2 → W = q.Yh) (sp : s = 3 → W = q.Pp)
    (ok : r.test t w n s = true) : checkAt q W (decode n) := by
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hx,hy⟩,hp⟩,hs⟩ := ok
  have h := ((R.two_ok.mul ht.Z1).mul (ht.Z.sub hw).pos).add (ht.W1.mul (ht.W.sub hw).pos)
  refine ⟨decode r.x,decode r.y,decode r.p,decode (t.residue w).lo,?_,?_,?_,lower_decode h le_rfl,?_⟩
  · rcases hx with ⟨⟨a,b⟩,c⟩|h
    · rw [sx a,b]; exact ht.X.omitTop hh c
    exact ht.X.lower ht.H hw hh h
  · rcases hy with ⟨⟨a,b⟩,c⟩|h
    · rw [sy a,b]; exact ht.Y.omitTop hh c
    exact ht.Y.lower ht.H hw hh h
  · rcases hp with ⟨⟨a,b⟩,c⟩|h
    · rw [sp a,b]; exact ht.P.omitTop hh c
    exact ht.P.lower ht.H hw hh h
  · have e : (n : ℝ) ≤ ((t.residue w).lo:ℝ)+2*r.x+r.y+2*r.p := by exact_mod_cast hs
    change (n:ℝ)/68719476736 ≤ ((t.residue w).lo:ℝ)/68719476736 +
      2*((r.x:ℝ)/68719476736)+(r.y:ℝ)/68719476736+2*((r.p:ℝ)/68719476736)
    linarith only [e]

structure Witness where
  ord : OrderI
  atK : AtData
  x : Row
  y : Row
  p : Row
  z : Row
  w : Row
  n : Row
  direct : ℤ
  other : ℤ
  order : ℤ
  alt : ℤ

def Witness.test (v : Witness) :=
  let o := v.ord
  let t := v.atK
  o.test && o.n.check v.direct v.other v.order v.alt &&
    v.x.test t o.X 0 1 && v.y.test t o.Yh 0 2 && v.p.test t o.Pp 0 3 &&
    v.z.test t o.Z 0 0 && (decide (isZeroI o.W1) || v.w.test t o.W 0 0) &&
    v.n.test t o.n.Np v.direct 0

theorem Witness.sound {v : Witness} {x : Params} {B L z dk e : ℝ} {sp sy : Bool}
    (ha : Admissible (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) (hr : radii x)
    (ok : v.test = true)
    (h : let q := packetFor x B (-x 3*L) z dk e sp sy
         v.ord.Has q (B0F (1-x 4) (x 5) z dk)
            (B1F (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) B L z dk e) ∧ v.atK.Has q) :
    let q := packetFor x B (-x 3*L) z dk e sp sy
    q.Checks (B0F (1-x 4) (x 5) z dk)
      (B1F (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) B L z dk e) (decode v.direct) := by
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨ord,np⟩,sx⟩,sy'⟩,sp'⟩,sz⟩,sw⟩,sn⟩ := ok
  obtain ⟨o,t⟩ := h
  have hh : 0 < (packetFor x B (-x 3*L) z dk e sp sy).H := ha.2.1
  have zero : decode 0 = 0 := by simp [decode]
  refine checked_packet ha hr np ⟨o.n,OrderI.sound o ord,?_,?_,?_,?_,?_,
    Row.sound t o.n.Np hh (by simp) (by simp) (by simp) sn⟩
  · intro hw
    have e := sw.resolve_left fun he => hw (isZeroI_sound o.W1 he)
    rw [← zero]
    exact Row.sound t o.W hh (by simp) (by simp) (by simp) e
  · rw [← zero]; exact Row.sound t o.Yh hh (by simp) (by simp) (by simp) sy'
  · rw [← zero]; exact Row.sound t o.Pp hh (by simp) (by simp) (by simp) sp'
  · rw [← zero]; exact Row.sound t o.Z hh (by simp) (by simp) (by simp) sz
  · rw [← zero]; exact Row.sound t o.X hh (by simp) (by simp) (by simp) sx

end Sphere.M715
