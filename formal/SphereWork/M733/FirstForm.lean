import SphereWork.M733.Basis
namespace Sphere.M733Proof.Mid.Input
open QJet QForm
variable (a : Input) {x : Coord} {p : Pose} {t : ℝ}
def alpha := (baseB.times (QJet.fixed 2)).plus (baseC.times (QJet.fixed (-1)))
def common := (QForm.sq (QJet.fixed 1) (QJet.fixed (-2)) (QJet.fixed 0)).plus
  (QForm.sq a.baseA (a.b.scale 2) (a.m.scale 2))
def gpart := (((baseC.times (a.c.sub a.baseA)).plus (baseB.times ((a.baseA.add a.b).scale 2))).plus
  (basedd.times (QJet.fixed 2))).times a.gramG
def zpart := ((((baseM.times (a.m.scale 2)).plus (baseC.times (a.c.scale (-1)))).plus basehh).plus
  (basekk.times (QJet.fixed 2))).times a.gramZ
def jpart := (((alpha.times a.h).plus (baseB.times (a.k.scale 2))).plus
  (baseM.times (a.d.scale 2))).times a.gramJ
def H1 := ((a.common.plus a.gpart).plus a.zpart).plus a.jpart
set_option maxHeartbeats 1600000 in
lemma first_form (hx : ∀ i, |x i| ≤ 1) (ht : t=1 ∨ t= -1) (f : a.Fits x p t) (B C M : ℝ) :
    a.H1.Fits x (Trial.H1 ⟨p,B,C,M⟩) := by
  have c0 : (QJet.fixed 0).Fits x 0 := by simpa using QJet.fixed_ok 0 x
  have c1 : (QJet.fixed 1).Fits x 1 := by simpa using QJet.fixed_ok 1 x
  have c2 : (QJet.fixed 2).Fits x 2 := by simpa using QJet.fixed_ok 2 x
  have cn : (QJet.fixed (-2)).Fits x (-2) := by simpa using QJet.fixed_ok (-2) x
  have cm : (QJet.fixed (-1)).Fits x (-1) := by simpa using QJet.fixed_ok (-1) x
  have r := (baseB_ok x).times c2 hx
  have alphaOK := r.plus ((baseC_ok x).times cm hx)
  have w := (sq_ok c1 cn c0 hx).plus (sq_ok f.A (f.B.scale 2) (f.M.scale 2) hx)
  have g := ((((baseC_ok x).times (f.C.sub f.A) hx).plus
    ((baseB_ok x).times ((f.A.add f.B).scale 2) hx)).plus ((basedd_ok x).times c2 hx)).times
    (a.gramG_ok hx ht f B C M) hx
  have z := (((((baseM_ok x).times (f.M.scale 2) hx).plus
    ((baseC_ok x).times (f.C.scale (-1)) hx)).plus (basehh_ok x)).plus ((basekk_ok x).times c2 hx)).times
    (a.gramZ_ok hx ht f B C M) hx
  have j := (((alphaOK.times f.H hx).plus ((baseB_ok x).times (f.K.scale 2) hx)).plus
    ((baseM_ok x).times (f.D.scale 2) hx)).times (a.gramJ_ok hx f B C M) hx
  have u := ((w.plus g).plus z).plus j
  simp only [Rat.cast_ofNat,Rat.cast_neg,Rat.cast_one,neg_one_mul] at u
  apply (show ∀ {q : QForm} {s r : Row}, q.Fits x r → r = s → q.Fits x s from by intros; subst_vars; assumption) u
  unfold Trial.H1 Trial.alpha
  congr 1
  all_goals rcases ht with rfl|rfl <;> simp [Row.times,Row.plus] <;> repeat' first | constructor | ring
#print axioms first_form
end Sphere.M733Proof.Mid.Input
