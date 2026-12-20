import SphereWork.M733.Leaf
namespace Sphere.M733Proof.Mid
lemma QJet.const_fit (x : Coord) (n : ℤ) : (QJet.fixed n).Fits x n := by
  simpa using QJet.fixed_ok n x
namespace QForm
def basehh : QForm := ⟨QJet.fixed 1,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0⟩
lemma basehh_ok (x : Coord) : basehh.Fits x Row.basehh := by
  have h0 : (QJet.fixed 0).Fits x 0 := by simpa using QJet.fixed_ok 0 x
  have h1 : (QJet.fixed 1).Fits x 1 := by simpa using QJet.fixed_ok 1 x
  exact ⟨h1,h0,h0,h0,h0,h0,h0,h0,h0⟩
def basehk : QForm := ⟨QJet.fixed 0,QJet.fixed 1,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0⟩
lemma basehk_ok (x : Coord) : basehk.Fits x Row.basehk := by
  have h0 : (QJet.fixed 0).Fits x 0 := by simpa using QJet.fixed_ok 0 x
  have h1 : (QJet.fixed 1).Fits x 1 := by simpa using QJet.fixed_ok 1 x
  exact ⟨h0,h1,h0,h0,h0,h0,h0,h0,h0⟩
def basekk : QForm := ⟨QJet.fixed 0,QJet.fixed 0,QJet.fixed 1,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0⟩
lemma basekk_ok (x : Coord) : basekk.Fits x Row.basekk := by
  have h0 : (QJet.fixed 0).Fits x 0 := by simpa using QJet.fixed_ok 0 x
  have h1 : (QJet.fixed 1).Fits x 1 := by simpa using QJet.fixed_ok 1 x
  exact ⟨h0,h0,h1,h0,h0,h0,h0,h0,h0⟩
def basehd : QForm := ⟨QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 1,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0⟩
lemma basehd_ok (x : Coord) : basehd.Fits x Row.basehd := by
  have h0 : (QJet.fixed 0).Fits x 0 := by simpa using QJet.fixed_ok 0 x
  have h1 : (QJet.fixed 1).Fits x 1 := by simpa using QJet.fixed_ok 1 x
  exact ⟨h0,h0,h0,h1,h0,h0,h0,h0,h0⟩
def basekd : QForm := ⟨QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 1,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0⟩
lemma basekd_ok (x : Coord) : basekd.Fits x Row.basekd := by
  have h0 : (QJet.fixed 0).Fits x 0 := by simpa using QJet.fixed_ok 0 x
  have h1 : (QJet.fixed 1).Fits x 1 := by simpa using QJet.fixed_ok 1 x
  exact ⟨h0,h0,h0,h0,h1,h0,h0,h0,h0⟩
def basedd : QForm := ⟨QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 1,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0⟩
lemma basedd_ok (x : Coord) : basedd.Fits x Row.basedd := by
  have h0 : (QJet.fixed 0).Fits x 0 := by simpa using QJet.fixed_ok 0 x
  have h1 : (QJet.fixed 1).Fits x 1 := by simpa using QJet.fixed_ok 1 x
  exact ⟨h0,h0,h0,h0,h0,h1,h0,h0,h0⟩
def baseB : QForm := ⟨QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 1,QJet.fixed 0,QJet.fixed 0⟩
lemma baseB_ok (x : Coord) : baseB.Fits x Row.baseB := by
  have h0 : (QJet.fixed 0).Fits x 0 := by simpa using QJet.fixed_ok 0 x
  have h1 : (QJet.fixed 1).Fits x 1 := by simpa using QJet.fixed_ok 1 x
  exact ⟨h0,h0,h0,h0,h0,h0,h1,h0,h0⟩
def baseC : QForm := ⟨QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 1,QJet.fixed 0⟩
lemma baseC_ok (x : Coord) : baseC.Fits x Row.baseC := by
  have h0 : (QJet.fixed 0).Fits x 0 := by simpa using QJet.fixed_ok 0 x
  have h1 : (QJet.fixed 1).Fits x 1 := by simpa using QJet.fixed_ok 1 x
  exact ⟨h0,h0,h0,h0,h0,h0,h0,h1,h0⟩
def baseM : QForm := ⟨QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 0,QJet.fixed 1⟩
lemma baseM_ok (x : Coord) : baseM.Fits x Row.baseM := by
  have h0 : (QJet.fixed 0).Fits x 0 := by simpa using QJet.fixed_ok 0 x
  have h1 : (QJet.fixed 1).Fits x 1 := by simpa using QJet.fixed_ok 1 x
  exact ⟨h0,h0,h0,h0,h0,h0,h0,h0,h1⟩
end QForm
namespace Input
open QJet
variable (a : Input) {x : Coord} {p : Pose} {t : ℝ}
def gramJ := ((a.baseA.mul a.h).add ((a.b.scale 2).mul a.k)).add ((a.m.scale 2).mul a.d)
def gramG := ((((((a.c.sq.add (a.baseA.sq.scale 2)).add (a.b.sq.scale 4)).add (a.m.sq.scale 2)).sub
    (QJet.fixed 3)).add a.h.sq).add (a.d.sq.scale 4)).add (a.k.sq.scale 2)
def gramZ := ((((((a.baseA.sq.sub a.c.sq).add (a.b.sq.scale 2)).add (a.m.sq.scale 4)).sub
    (QJet.fixed 2)).add (a.h.sq.scale 2)).add (a.d.sq.scale 2)).add (a.k.sq.scale 4)
lemma gramJ_ok (hx : ∀ i, |x i| ≤ 1) (f : a.Fits x p t) (B C M : ℝ) :
    a.gramJ.Fits x (t*(Trial.gramJ ⟨p,B,C,M⟩)) := by
  have h := ((f.A.mul f.H hx).add ((f.B.scale 2).mul f.K hx)).add ((f.M.scale 2).mul f.D hx)
  simp only [Trial.gramJ]
  convert h using 1 <;> first | rfl | skip
  all_goals push_cast <;> ring
lemma gramG_ok (hx : ∀ i, |x i| ≤ 1) (ht : t=1 ∨ t= -1) (f : a.Fits x p t) (B C M : ℝ) :
    a.gramG.Fits x (Trial.gramG ⟨p,B,C,M⟩) := by
  have h := ((((((f.C.sq hx).add ((f.A.sq hx).scale 2)).add ((f.B.sq hx).scale 4)).add ((f.M.sq hx).scale 2)).sub (QJet.fixed_ok 3 x)).add (f.H.sq hx)).add ((f.D.sq hx).scale 4)
  have j := h.add ((f.K.sq hx).scale 2)
  simp only [Trial.gramG]
  convert j using 1 <;> first | rfl | skip
  all_goals rcases ht with rfl|rfl <;> push_cast <;> ring
lemma gramZ_ok (hx : ∀ i, |x i| ≤ 1) (ht : t=1 ∨ t= -1) (f : a.Fits x p t) (B C M : ℝ) :
    a.gramZ.Fits x (Trial.gramZ ⟨p,B,C,M⟩) := by
  have h := ((((((f.A.sq hx).sub (f.C.sq hx)).add ((f.B.sq hx).scale 2)).add ((f.M.sq hx).scale 4)).sub (QJet.fixed_ok 2 x)).add ((f.H.sq hx).scale 2)).add ((f.D.sq hx).scale 2)
  have j := h.add ((f.K.sq hx).scale 4)
  simp only [Trial.gramZ]
  convert j using 1 <;> first | rfl | skip
  all_goals rcases ht with rfl|rfl <;> push_cast <;> ring
end Input
end Sphere.M733Proof.Mid
