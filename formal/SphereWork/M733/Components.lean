import SphereWork.M733.Envelope
noncomputable section
namespace Sphere.M733Proof.Mid
open Sphere.Tasks Sphere.Proofs.M732Work
open scoped RealInnerProductSpace
structure Component (z : Trial) (x : Coord) (t : ℝ) (p : Pulse) (v w : QJet) (L D W : QForm) : Prop where
  sound : p.Sound
  vfit : v.Fits x p.v
  wfit : w.Fits x (t*p.w)
  lf : Rep L x z p.L
  df : Rep D x z (t*p.D)
  wf : Rep W x z (p.w^2)
lemma pair_sound {z : Trial} {p : Pulse} {i j k l : Fin 8} (hc : Configuration z.cloud)
    (a : z.Link i j p true) (b : z.Link k l p false) : p.Sound := by
  have u := abs_real_inner_le_norm (z.cloud i) (z.cloud j)
  have v := abs_real_inner_le_norm (z.cloud k) (z.cloud l)
  rw [hc.2,hc.2,mul_one] at u v
  have f := a.arg
  have g := b.arg
  simp only [ite_true,Bool.false_eq_true,ite_false] at f g
  exact abs_le.mpr (by constructor <;> linarith only [f,g,(abs_le.mp u).1,(abs_le.mp v).1])
lemma single_sound {z : Trial} {p : Pulse} {i j : Fin 8} (hc : Configuration z.cloud)
    (a : z.Link i j p true) (hw : p.w = 0) : p.Sound := by
  have u := abs_real_inner_le_norm (z.cloud i) (z.cloud j)
  rw [hc.2,hc.2,mul_one] at u
  have f := a.arg
  simp [hw] at f
  rw [Pulse.Sound,hw,abs_zero]
  linarith only [f,(abs_le.mp u).1]
namespace Input
variable {a : Input} {x : Coord} {z : Trial} {t : ℝ}
def nilForm := QForm.baseB.times (QJet.fixed 0)
lemma nil_rep (d : Data a x z t) : Rep nilForm x z 0 :=
  Rep.eq ((repB x z).times (QJet.fixed_ok 0 x) d.hx) (by simp)
lemma Data.component0 (d : Data a x z t) (hc : Configuration z.cloud) :
    Component z x t z.p0 a.v0 a.w0 a.l0 a.d0 a.w0R := by
  refine ⟨pair_sound hc z.edge02 z.edge12,a.v0_ok d.hx d.ht d.f z.B z.C z.M,
    a.w0_ok d.hx d.ht d.f z.B z.C z.M,d.l0_rep,d.d0_rep,d.w0R_rep⟩
lemma Data.component1 (d : Data a x z t) (hc : Configuration z.cloud) :
    Component z x t z.p1 a.v1 a.w1 a.l1 a.d1 a.w1R := by
  refine ⟨pair_sound hc z.edge67 z.edge45,a.v1_ok d.hx d.ht d.f z.B z.C z.M,
    a.w1_ok d.hx d.ht d.f z.B z.C z.M,d.l1_rep,d.d1_rep,d.w1R_rep⟩
lemma Data.component2 (d : Data a x z t) (hc : Configuration z.cloud) :
    Component z x t z.p2 a.v2 a.w2 a.l2 nilForm nilForm := by
  refine ⟨single_sound hc z.edge46 rfl,a.v2_ok d.hx d.ht d.f z.B z.C z.M,
    a.w2_ok d.hx d.ht d.f z.B z.C z.M,d.l2_rep,?_,?_⟩
  all_goals simpa [Trial.p2] using nil_rep d
lemma Data.component3 (d : Data a x z t) (hc : Configuration z.cloud) :
    Component z x t z.p3 a.v3 a.w3 a.l3 a.d3 a.w3R := by
  refine ⟨pair_sound hc z.edge04 z.edge16,a.v3_ok d.hx d.ht d.f z.B z.C z.M,
    a.w3_ok d.hx d.ht d.f z.B z.C z.M,d.l3_rep,d.d3_rep,d.w3R_rep⟩
lemma Data.component4 (d : Data a x z t) (hc : Configuration z.cloud) :
    Component z x t z.p4 a.v4 a.w4 a.l4 a.d4 a.w4R := by
  refine ⟨pair_sound hc z.edge24 z.edge26,a.v4_ok d.hx d.ht d.f z.B z.C z.M,
    a.w4_ok d.hx d.ht d.f z.B z.C z.M,d.l4_rep,d.d4_rep,d.w4R_rep⟩
lemma Data.component5 (d : Data a x z t) (hc : Configuration z.cloud) :
    Component z x t z.p5 a.v5 a.w5 a.l5 nilForm nilForm := by
  refine ⟨single_sound hc z.edge01 rfl,a.v5_ok d.hx d.ht d.f z.B z.C z.M,
    a.w5_ok d.hx d.ht d.f z.B z.C z.M,d.l5_rep,?_,?_⟩
  all_goals simpa [Trial.p5] using nil_rep d
lemma Data.component6 (d : Data a x z t) (hc : Configuration z.cloud) :
    Component z x t z.p6 a.v6 a.w6 a.l6 nilForm nilForm := by
  refine ⟨single_sound hc z.edge23 rfl,a.v6_ok d.hx d.ht d.f z.B z.C z.M,
    a.w6_ok d.hx d.ht d.f z.B z.C z.M,d.l6_rep,?_,?_⟩
  all_goals simpa [Trial.p6] using nil_rep d
lemma Data.component7 (d : Data a x z t) (hc : Configuration z.cloud) :
    Component z x t z.p7 a.v7 a.w7 a.l7 nilForm nilForm := by
  refine ⟨single_sound hc z.edge47 rfl,a.v7_ok d.hx d.ht d.f z.B z.C z.M,
    a.w7_ok d.hx d.ht d.f z.B z.C z.M,d.l7_rep,?_,?_⟩
  all_goals simpa [Trial.p7] using nil_rep d
lemma Data.component8 (d : Data a x z t) (hc : Configuration z.cloud) :
    Component z x t z.p8 a.v8 a.w8 a.l8 a.d8 a.w8R := by
  refine ⟨pair_sound hc z.edge14 z.edge06,a.v8_ok d.hx d.ht d.f z.B z.C z.M,
    a.w8_ok d.hx d.ht d.f z.B z.C z.M,d.l8_rep,d.d8_rep,d.w8R_rep⟩
lemma Data.component9 (d : Data a x z t) (hc : Configuration z.cloud) :
    Component z x t z.p9 a.v9 a.w9 a.l9 a.d9 a.w9R := by
  refine ⟨pair_sound hc z.edge25 z.edge27,a.v9_ok d.hx d.ht d.f z.B z.C z.M,
    a.w9_ok d.hx d.ht d.f z.B z.C z.M,d.l9_rep,d.d9_rep,d.w9R_rep⟩
end Input
end Sphere.M733Proof.Mid
