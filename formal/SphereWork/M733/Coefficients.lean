import SphereWork.M733.Rep
namespace Sphere.M733Proof.Mid.Input
open QJet QForm
variable (a : Input) {x : Coord} {z : Trial} {t : ℝ}
set_option maxHeartbeats 1200000
def alphaR := ((baseB.times (QJet.fixed (2))).plus (baseC.times (QJet.fixed (-1))))
lemma Data.alphaR_rep {a : Input} (D : Data a x z t) : Rep alphaR x z (z.A) := by
  refine Rep.eq (((repB x z).times (QJet.fixed_ok (2) x) D.hx).plus ((repC x z).times (QJet.fixed_ok (-1) x) D.hx)) ?_
  try simp only [Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one,Trial.A]
  all_goals rcases D.ht with rfl|rfl <;> ring
def epsR := (QForm.sq (QJet.fixed (0)) (a.m.mul a.u.inv) (a.b.mul a.u.inv))
lemma Data.epsR_rep {a : Input} (D : Data a x z t) : Rep a.epsR x z (z.e^2) := by
  refine Rep.eq (Rep.square (z:=z) (QJet.fixed_ok (0) x) (D.f.M.mul D.invu D.hx) (D.f.B.mul D.invu D.hx) D.hx) ?_
  try simp only [Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one]
  simpa using congrArg (· ^ 2) z.e_linear
def gammaR := ((((baseB.times a.b).plus (baseM.times a.m)).plus basedd).plus basekk)
lemma Data.gammaR_rep {a : Input} (D : Data a x z t) : Rep a.gammaR x z (z.G) := by
  refine Rep.eq (((((repB x z).times D.f.B D.hx).plus ((repM x z).times D.f.M D.hx)).plus (repdd x z)).plus (repkk x z)) ?_
  try simp only [Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one,Trial.G]
  all_goals rcases D.ht with rfl|rfl <;> ring
def tauR := ((baseB.times a.d).plus (baseM.times a.k))
lemma Data.tauR_rep {a : Input} (D : Data a x z t) : Rep a.tauR x z (t*z.T) := by
  refine Rep.eq (((repB x z).times D.f.D D.hx).plus ((repM x z).times D.f.K D.hx)) ?_
  try simp only [Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one,Trial.T]
  all_goals rcases D.ht with rfl|rfl <;> ring
def sigR := (baseC.times ((a.c.mul a.s.inv).scale (-1)))
lemma Data.sigR_rep {a : Input} (D : Data a x z t) : Rep a.sigR x z (z.S) := by
  refine Rep.eq ((repC x z).times ((D.f.C.mul D.invs D.hx).scale (-1)) D.hx) ?_
  try simp only [Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one,Trial.S]
  all_goals rcases D.ht with rfl|rfl <;> ring
def rhoR := (((alphaR.times a.baseA).plus basehh).times (a.r.inv.scale (-1)))
lemma Data.rhoR_rep {a : Input} (D : Data a x z t) : Rep a.rhoR x z (z.R) := by
  refine Rep.eq ((((D.alphaR_rep).times D.f.A D.hx).plus (rephh x z)).times (D.invr.scale (-1)) D.hx) ?_
  try simp only [Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one,Trial.R]
  all_goals rcases D.ht with rfl|rfl <;> ring
def uuR := ((((a.gammaR.plus a.epsR).times a.u).plus (a.tauR.times a.e)).times (a.den.inv.scale (-1)))
lemma Data.uuR_rep {a : Input} (D : Data a x z t) : Rep a.uuR x z (z.U) := by
  refine Rep.eq (((((D.gammaR_rep).plus (D.epsR_rep)).times D.f.U D.hx).plus ((D.tauR_rep).times D.f.E D.hx)).times (D.invden.scale (-1)) D.hx) ?_
  try simp only [Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one,Trial.U]
  all_goals rcases D.ht with rfl|rfl <;> ring
def vvR := ((((a.gammaR.plus a.epsR).times a.e).plus (a.tauR.times a.u)).times a.den.inv)
lemma Data.vvR_rep {a : Input} (D : Data a x z t) : Rep a.vvR x z (t*z.V) := by
  refine Rep.eq (((((D.gammaR_rep).plus (D.epsR_rep)).times D.f.E D.hx).plus ((D.tauR_rep).times D.f.U D.hx)).times D.invden D.hx) ?_
  try simp only [Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one,Trial.V]
  all_goals rcases D.ht with rfl|rfl <;> ring
def l0 := ((alphaR.times a.c).plus (baseC.times a.baseA))
lemma Data.l0_rep {a : Input} (D : Data a x z t) : Rep a.l0 x z (z.p0.L) := by
  refine Rep.eq (((D.alphaR_rep).times D.f.C D.hx).plus ((repC x z).times D.f.A D.hx)) ?_
  try simp only [Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one,Trial.p0,Trial.A]
  all_goals rcases D.ht with rfl|rfl <;> ring
def d0 := (a.sigR.times a.h)
lemma Data.d0_rep {a : Input} (D : Data a x z t) : Rep a.d0 x z (t*z.p0.D) := by
  refine Rep.eq ((D.sigR_rep).times D.f.H D.hx) ?_
  try simp only [Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one,Trial.p0]
  all_goals rcases D.ht with rfl|rfl <;> ring
def l1 := (a.gammaR.times (QJet.fixed (4)))
lemma Data.l1_rep {a : Input} (D : Data a x z t) : Rep a.l1 x z (z.p1.L) := by
  refine Rep.eq ((D.gammaR_rep).times (QJet.fixed_ok (4) x) D.hx) ?_
  try simp only [Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one,Trial.p1]
  all_goals rcases D.ht with rfl|rfl <;> ring
def d1 := (a.tauR.times (QJet.fixed (4)))
lemma Data.d1_rep {a : Input} (D : Data a x z t) : Rep a.d1 x z (t*z.p1.D) := by
  refine Rep.eq ((D.tauR_rep).times (QJet.fixed_ok (4) x) D.hx) ?_
  try simp only [Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one,Trial.p1]
  all_goals rcases D.ht with rfl|rfl <;> ring
def l2 := (((((baseM.times a.m).plus basedd).plus a.epsR).plus (a.vvR.times a.e)).times (QJet.fixed (-4)))
lemma Data.l2_rep {a : Input} (D : Data a x z t) : Rep a.l2 x z (z.p2.L) := by
  refine Rep.eq ((((((repM x z).times D.f.M D.hx).plus (repdd x z)).plus (D.epsR_rep)).plus ((D.vvR_rep).times D.f.E D.hx)).times (QJet.fixed_ok (-4) x) D.hx) ?_
  try simp only [Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one,Trial.p2]
  all_goals rcases D.ht with rfl|rfl <;> ring
def l3 := ((((baseC.times (a.b.scale (-1))).plus (baseB.times (a.c.scale (-1)))).plus (a.sigR.times a.m)).plus (baseM.times a.s))
lemma Data.l3_rep {a : Input} (D : Data a x z t) : Rep a.l3 x z (z.p3.L) := by
  refine Rep.eq (((((repC x z).times (D.f.B.scale (-1)) D.hx).plus ((repB x z).times (D.f.C.scale (-1)) D.hx)).plus ((D.sigR_rep).times D.f.M D.hx)).plus ((repM x z).times D.f.S D.hx)) ?_
  try simp only [Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one,Trial.p3,Trial.S]
  all_goals rcases D.ht with rfl|rfl <;> ring
def d3 := ((baseC.times a.d).plus (a.sigR.times (a.k.scale (-1))))
lemma Data.d3_rep {a : Input} (D : Data a x z t) : Rep a.d3 x z (t*z.p3.D) := by
  refine Rep.eq (((repC x z).times D.f.D D.hx).plus ((D.sigR_rep).times (D.f.K.scale (-1)) D.hx)) ?_
  try simp only [Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one,Trial.p3]
  all_goals rcases D.ht with rfl|rfl <;> ring
def l4 := (((((alphaR.times (a.b.scale (-1))).plus (baseB.times (a.baseA.scale (-1)))).plus (basehk.times (QJet.fixed (-1)))).plus (a.uuR.times a.r)).plus (a.rhoR.times a.u))
lemma Data.l4_rep {a : Input} (D : Data a x z t) : Rep a.l4 x z (z.p4.L) := by
  refine Rep.eq ((((((D.alphaR_rep).times (D.f.B.scale (-1)) D.hx).plus ((repB x z).times (D.f.A.scale (-1)) D.hx)).plus ((rephk x z).times (QJet.fixed_ok (-1) x) D.hx)).plus ((D.uuR_rep).times D.f.R D.hx)).plus ((D.rhoR_rep).times D.f.U D.hx)) ?_
  try simp only [Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one,Trial.p4]
  all_goals rcases D.ht with rfl|rfl <;> ring
def d4 := ((((alphaR.times a.d).plus (baseM.times a.h)).plus (a.vvR.times a.r)).plus (a.rhoR.times a.e))
lemma Data.d4_rep {a : Input} (D : Data a x z t) : Rep a.d4 x z (t*z.p4.D) := by
  refine Rep.eq (((((D.alphaR_rep).times D.f.D D.hx).plus ((repM x z).times D.f.H D.hx)).plus ((D.vvR_rep).times D.f.R D.hx)).plus ((D.rhoR_rep).times D.f.E D.hx)) ?_
  try simp only [Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one,Trial.p4]
  all_goals rcases D.ht with rfl|rfl <;> ring
def l5 := (baseC.times (a.c.scale 4))
lemma Data.l5_rep {a : Input} (D : Data a x z t) : Rep a.l5 x z (z.p5.L) := by
  refine Rep.eq ((repC x z).times (D.f.C.scale 4) D.hx) ?_
  try simp only [Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one,Trial.p5]
  all_goals rcases D.ht with rfl|rfl <;> ring
def l6 := (((alphaR.times a.baseA).plus basehh).times (QJet.fixed (4)))
lemma Data.l6_rep {a : Input} (D : Data a x z t) : Rep a.l6 x z (z.p6.L) := by
  refine Rep.eq ((((D.alphaR_rep).times D.f.A D.hx).plus (rephh x z)).times (QJet.fixed_ok (4) x) D.hx) ?_
  try simp only [Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one,Trial.p6]
  all_goals rcases D.ht with rfl|rfl <;> ring
def l7 := (((((baseB.times a.b).plus basekk).plus a.epsR).plus (a.vvR.times a.e)).times (QJet.fixed (4)))
lemma Data.l7_rep {a : Input} (D : Data a x z t) : Rep a.l7 x z (z.p7.L) := by
  refine Rep.eq ((((((repB x z).times D.f.B D.hx).plus (repkk x z)).plus (D.epsR_rep)).plus ((D.vvR_rep).times D.f.E D.hx)).times (QJet.fixed_ok (4) x) D.hx) ?_
  try simp only [Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one,Trial.p7]
  all_goals rcases D.ht with rfl|rfl <;> ring
def l8 := ((((baseC.times (a.b.scale (-1))).plus (baseB.times (a.c.scale (-1)))).plus (a.sigR.times (a.m.scale (-1)))).plus (baseM.times (a.s.scale (-1))))
lemma Data.l8_rep {a : Input} (D : Data a x z t) : Rep a.l8 x z (z.p8.L) := by
  refine Rep.eq (((((repC x z).times (D.f.B.scale (-1)) D.hx).plus ((repB x z).times (D.f.C.scale (-1)) D.hx)).plus ((D.sigR_rep).times (D.f.M.scale (-1)) D.hx)).plus ((repM x z).times (D.f.S.scale (-1)) D.hx)) ?_
  try simp only [Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one,Trial.p8]
  all_goals rcases D.ht with rfl|rfl <;> ring
def d8 := ((baseC.times a.d).plus (a.sigR.times a.k))
lemma Data.d8_rep {a : Input} (D : Data a x z t) : Rep a.d8 x z (t*z.p8.D) := by
  refine Rep.eq (((repC x z).times D.f.D D.hx).plus ((D.sigR_rep).times D.f.K D.hx)) ?_
  try simp only [Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one,Trial.p8]
  all_goals rcases D.ht with rfl|rfl <;> ring
def l9 := (((((alphaR.times (a.b.scale (-1))).plus (baseB.times (a.baseA.scale (-1)))).plus (basehk.times (QJet.fixed (-1)))).plus (a.uuR.times (a.r.scale (-1)))).plus (a.rhoR.times (a.u.scale (-1))))
lemma Data.l9_rep {a : Input} (D : Data a x z t) : Rep a.l9 x z (z.p9.L) := by
  refine Rep.eq ((((((D.alphaR_rep).times (D.f.B.scale (-1)) D.hx).plus ((repB x z).times (D.f.A.scale (-1)) D.hx)).plus ((rephk x z).times (QJet.fixed_ok (-1) x) D.hx)).plus ((D.uuR_rep).times (D.f.R.scale (-1)) D.hx)).plus ((D.rhoR_rep).times (D.f.U.scale (-1)) D.hx)) ?_
  try simp only [Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one,Trial.p9]
  all_goals rcases D.ht with rfl|rfl <;> ring
def d9 := ((((alphaR.times a.d).plus (baseM.times a.h)).plus (a.vvR.times (a.r.scale (-1)))).plus (a.rhoR.times (a.e.scale (-1))))
lemma Data.d9_rep {a : Input} (D : Data a x z t) : Rep a.d9 x z (t*z.p9.D) := by
  refine Rep.eq (((((D.alphaR_rep).times D.f.D D.hx).plus ((repM x z).times D.f.H D.hx)).plus ((D.vvR_rep).times (D.f.R.scale (-1)) D.hx)).plus ((D.rhoR_rep).times (D.f.E.scale (-1)) D.hx)) ?_
  try simp only [Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one,Trial.p9]
  all_goals rcases D.ht with rfl|rfl <;> ring
def w0R := (QForm.sq a.s (QJet.fixed (0)) (QJet.fixed (0)))
lemma Data.w0R_rep {a : Input} (D : Data a x z t) : Rep a.w0R x z (z.p0.w^2) := by
  refine Rep.eq (Rep.square (z:=z) D.f.S (QJet.fixed_ok (0) x) (QJet.fixed_ok (0) x) D.hx) ?_
  try simp only [Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one,Trial.p0]
  all_goals rcases D.ht with rfl|rfl <;> ring
def w1R := (QForm.sq (QJet.fixed (0)) (a.m.scale 4) (a.b.scale 4))
lemma Data.w1R_rep {a : Input} (D : Data a x z t) : Rep a.w1R x z (z.p1.w^2) := by
  refine Rep.eq (Rep.square (z:=z) (QJet.fixed_ok (0) x) (D.f.M.scale 4) (D.f.B.scale 4) D.hx) ?_
  try simp only [Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one,Trial.p1,Trial.P]
  all_goals rcases D.ht with rfl|rfl <;> ring
def w3R := (QForm.sq (QJet.fixed (0)) (a.s.scale (-1)) a.c)
lemma Data.w3R_rep {a : Input} (D : Data a x z t) : Rep a.w3R x z (z.p3.w^2) := by
  refine Rep.eq (Rep.square (z:=z) (QJet.fixed_ok (0) x) (D.f.S.scale (-1)) D.f.C D.hx) ?_
  try simp only [Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one,Trial.p3]
  all_goals rcases D.ht with rfl|rfl <;> ring
def w4R := (QForm.sq a.m (a.r.mul (a.m.mul a.u.inv)) (a.baseA.add (a.r.mul (a.b.mul a.u.inv))))
lemma Data.w4R_rep {a : Input} (D : Data a x z t) : Rep a.w4R x z (z.p4.w^2) := by
  refine Rep.eq (Rep.square (z:=z) D.f.M (D.f.R.mul (D.f.M.mul D.invu D.hx) D.hx) (D.f.A.add (D.f.R.mul (D.f.B.mul D.invu D.hx) D.hx)) D.hx) ?_
  try simp only [Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one,Trial.p4]
  rw [← z.e_linear]; ring
def w8R := (QForm.sq (QJet.fixed (0)) a.s a.c)
lemma Data.w8R_rep {a : Input} (D : Data a x z t) : Rep a.w8R x z (z.p8.w^2) := by
  refine Rep.eq (Rep.square (z:=z) (QJet.fixed_ok (0) x) D.f.S D.f.C D.hx) ?_
  try simp only [Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one,Trial.p8]
  all_goals rcases D.ht with rfl|rfl <;> ring
def w9R := (QForm.sq a.m ((a.r.scale (-1)).mul (a.m.mul a.u.inv)) (a.baseA.sub (a.r.mul (a.b.mul a.u.inv))))
lemma Data.w9R_rep {a : Input} (D : Data a x z t) : Rep a.w9R x z (z.p9.w^2) := by
  refine Rep.eq (Rep.square (z:=z) D.f.M ((D.f.R.scale (-1)).mul (D.f.M.mul D.invu D.hx) D.hx) (D.f.A.sub (D.f.R.mul (D.f.B.mul D.invu D.hx) D.hx)) D.hx) ?_
  try simp only [Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one,Trial.p9]
  rw [← z.e_linear]; ring
end Sphere.M733Proof.Mid.Input
