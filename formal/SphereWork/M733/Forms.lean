import SphereWork.M733.Rows
import SphereWork.M733.Input
noncomputable section
namespace Sphere.M733Proof.Mid
namespace Row
variable (a b : Row) (c : ℝ) (x y u : Triple)
def plus : Row := ⟨a.hh+b.hh,a.hk+b.hk,a.kk+b.kk,a.hd+b.hd,a.kd+b.kd,a.dd+b.dd,a.B+b.B,a.C+b.C,a.M+b.M⟩
def times : Row := ⟨c*a.hh,c*a.hk,c*a.kk,c*a.hd,c*a.kd,c*a.dd,c*a.B,c*a.C,c*a.M⟩
def sq (l m n : ℝ) : Row := ⟨l*l,l*m,m*m,l*n,m*n,n*n,0,0,0⟩
lemma plus_eval : (a.plus b).atPair x y u = a.atPair x y u + b.atPair x y u := by
  simp only [plus,atPair]; ring
lemma times_eval : (a.times c).atPair x y u = c*a.atPair x y u := by
  simp only [times,atPair]; ring
lemma sq_eval (l m n : ℝ) : (sq l m n).atPair x x u = (l*x.x+m*x.y+n*x.z)^2 := by
  simp only [sq,atPair]; ring
def basehh : Row := ⟨1,0,0,0,0,0,0,0,0⟩
lemma basehh_eval : basehh.atPair x y u = x.x*y.x := by simp [basehh,atPair]
def basehk : Row := ⟨0,1,0,0,0,0,0,0,0⟩
lemma basehk_eval : basehk.atPair x y u = x.x*y.y+x.y*y.x := by simp [basehk,atPair]
def basekk : Row := ⟨0,0,1,0,0,0,0,0,0⟩
lemma basekk_eval : basekk.atPair x y u = x.y*y.y := by simp [basekk,atPair]
def basehd : Row := ⟨0,0,0,1,0,0,0,0,0⟩
lemma basehd_eval : basehd.atPair x y u = x.x*y.z+x.z*y.x := by simp [basehd,atPair]
def basekd : Row := ⟨0,0,0,0,1,0,0,0,0⟩
lemma basekd_eval : basekd.atPair x y u = x.y*y.z+x.z*y.y := by simp [basekd,atPair]
def basedd : Row := ⟨0,0,0,0,0,1,0,0,0⟩
lemma basedd_eval : basedd.atPair x y u = x.z*y.z := by simp [basedd,atPair]
def baseB : Row := ⟨0,0,0,0,0,0,1,0,0⟩
lemma baseB_eval : baseB.atPair x y u = u.x := by simp [baseB,atPair]
def baseC : Row := ⟨0,0,0,0,0,0,0,1,0⟩
lemma baseC_eval : baseC.atPair x y u = u.y := by simp [baseC,atPair]
def baseM : Row := ⟨0,0,0,0,0,0,0,0,1⟩
lemma baseM_eval : baseM.atPair x y u = u.z := by simp [baseM,atPair]
end Row
structure QForm where
  hh : QJet
  hk : QJet
  kk : QJet
  hd : QJet
  kd : QJet
  dd : QJet
  B : QJet
  C : QJet
  M : QJet
namespace QForm
variable (a b : QForm) (c : QJet)
def plus : QForm := ⟨a.hh.add b.hh,a.hk.add b.hk,a.kk.add b.kk,a.hd.add b.hd,a.kd.add b.kd,a.dd.add b.dd,a.B.add b.B,a.C.add b.C,a.M.add b.M⟩
def times : QForm := ⟨c.mul a.hh,c.mul a.hk,c.mul a.kk,c.mul a.hd,c.mul a.kd,c.mul a.dd,c.mul a.B,c.mul a.C,c.mul a.M⟩
def sq (l m n : QJet) : QForm := ⟨l.mul l,l.mul m,m.mul m,l.mul n,m.mul n,n.mul n,
    QJet.fixed 0,QJet.fixed 0,QJet.fixed 0⟩
structure Fits (x : Coord) (w : Row) : Prop where
  hh : a.hh.Fits x w.hh
  hk : a.hk.Fits x w.hk
  kk : a.kk.Fits x w.kk
  hd : a.hd.Fits x w.hd
  kd : a.kd.Fits x w.kd
  dd : a.dd.Fits x w.dd
  B : a.B.Fits x w.B
  C : a.C.Fits x w.C
  M : a.M.Fits x w.M
variable {a b c} {x : Coord} {w z : Row} {r : ℝ}
lemma Fits.plus (h : a.Fits x w) (g : b.Fits x z) : (a.plus b).Fits x (w.plus z) :=
  ⟨h.hh.add g.hh,h.hk.add g.hk,h.kk.add g.kk,h.hd.add g.hd,h.kd.add g.kd,h.dd.add g.dd,h.B.add g.B,h.C.add g.C,h.M.add g.M⟩
lemma Fits.times (h : a.Fits x w) (g : c.Fits x r) (hx : ∀ i, |x i| ≤ 1) : (a.times c).Fits x (w.times r) :=
  ⟨g.mul h.hh hx,g.mul h.hk hx,g.mul h.kk hx,g.mul h.hd hx,g.mul h.kd hx,g.mul h.dd hx,g.mul h.B hx,g.mul h.C hx,g.mul h.M hx⟩
lemma sq_ok {l m n : QJet} {L M N : ℝ} (hl : l.Fits x L) (hm : m.Fits x M) (hn : n.Fits x N)
    (hx : ∀ i, |x i| ≤ 1) : (sq l m n).Fits x (Row.sq L M N) := by
  have h0 : (QJet.fixed 0).Fits x 0 := by simpa using QJet.fixed_ok 0 x
  exact ⟨hl.mul hl hx,hl.mul hm hx,hm.mul hm hx,hl.mul hn hx,hm.mul hn hx,hn.mul hn hx,h0,h0,h0⟩
end QForm
end Sphere.M733Proof.Mid
