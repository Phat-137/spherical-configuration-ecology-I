-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/FinalCore.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereWork.M341.Core.CertInterval
import SphereWork.M341.Core.InterfaceD1

set_option maxHeartbeats 4000000

namespace Sphere.Work.M341.Far.FinalSound
open Sphere.Work.M341.Far
open Sphere.Work.M341.Far.Cert
open Sphere.Work.M341.Far.ChkSound
open Sphere.Work.M341.Far.Interval

/-! ## Real semantics of the corrected checker fields -/

structure LayR where
  g : ℝ
  f : ℝ
  b : ℝ
  c : ℝ
  a : ℝ
  U : ℝ
  V : ℝ
  W : ℝ
  L : ℝ
  Aiso : ℝ
  Qz : ℝ
  R00 : ℝ
  R01 : ℝ
  R02 : ℝ
  R11 : ℝ
  R12 : ℝ
  R22 : ℝ
  q0 : ℝ
  q1 : ℝ
  q2 : ℝ
  rv0 : ℝ
  rv1 : ℝ
  rv2 : ℝ
  p0 : ℝ
  p1 : ℝ
  p2 : ℝ
  T : ℝ
  D : ℝ
  P : ℝ
  R2 : ℝ
  A0 : ℝ
  A1 : ℝ
  A2 : ℝ

noncomputable def mkLayR (d H U V W b c a : ℝ) : LayR :=
  let g := 1 + d - U
  let f := 1 + d - V
  let L := a ^ 2 + b ^ 2 + c ^ 2
  let R00 := U - b ^ 2 / H
  let R11 := V - c ^ 2 / H
  let R22 := W - a ^ 2 / H
  let R01 := -a - b * c / H
  let R02 := -c - a * b / H
  let R12 := -b - c * a / H
  let p0 := (U - L / H) * b - 2 * c * a
  let p1 := (V - L / H) * c - 2 * a * b
  let p2 := (W - L / H) * a - 2 * b * c
  let q0 := 2 * U - U ^ 2 - L - b ^ 2
  let q1 := 2 * V - V ^ 2 - L - c ^ 2
  let q2 := 2 * W - W ^ 2 - L - a ^ 2
  let T := 2 + d - L / H
  let P := (U - L / H) * b ^ 2 + (V - L / H) * c ^ 2 +
    (W - L / H) * a ^ 2 - 6 * a * b * c
  let R2 := p0 ^ 2 + p1 ^ 2 + p2 ^ 2
  let delta := f - g + (c ^ 2 - b ^ 2) / H
  let D := delta ^ 2 + 4 * R01 ^ 2 + R22 ^ 2 +
    4 * (R12 ^ 2 + R02 ^ 2) - 2 * (T - R22) * R22
  let Aiso := R00 * (delta - R22) + 2 * (R01 ^ 2 + R02 ^ 2)
  { g := g, f := f, b := b, c := c, a := a, U := U, V := V, W := W, L := L,
    Aiso := Aiso, Qz := H * W - a ^ 2, R00 := R00, R01 := R01, R02 := R02,
    R11 := R11, R12 := R12, R22 := R22, q0 := q0, q1 := q1, q2 := q2,
    rv0 := b, rv1 := c, rv2 := a, p0 := p0, p1 := p1, p2 := p2,
    T := T, D := D, P := P, R2 := R2, A0 := U, A1 := V, A2 := W }

@[simp] lemma mkLayR_g (d H U V W b c a : ℝ) : (mkLayR d H U V W b c a).g = 1 + d - U := rfl
@[simp] lemma mkLayR_f (d H U V W b c a : ℝ) : (mkLayR d H U V W b c a).f = 1 + d - V := rfl
@[simp] lemma mkLayR_b (d H U V W b c a : ℝ) : (mkLayR d H U V W b c a).b = b := rfl
@[simp] lemma mkLayR_c (d H U V W b c a : ℝ) : (mkLayR d H U V W b c a).c = c := rfl
@[simp] lemma mkLayR_a (d H U V W b c a : ℝ) : (mkLayR d H U V W b c a).a = a := rfl
@[simp] lemma mkLayR_U (d H U V W b c a : ℝ) : (mkLayR d H U V W b c a).U = U := rfl
@[simp] lemma mkLayR_V (d H U V W b c a : ℝ) : (mkLayR d H U V W b c a).V = V := rfl
@[simp] lemma mkLayR_W (d H U V W b c a : ℝ) : (mkLayR d H U V W b c a).W = W := rfl
@[simp] lemma mkLayR_L (d H U V W b c a : ℝ) : (mkLayR d H U V W b c a).L = a ^ 2 + b ^ 2 + c ^ 2 := rfl
@[simp] lemma mkLayR_Aiso (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).Aiso =
      (U - b ^ 2 / H) * (((1 + d - V) - (1 + d - U) + (c ^ 2 - b ^ 2) / H) - (W - a ^ 2 / H))
        + 2 * ((-a - b * c / H) ^ 2 + (-c - a * b / H) ^ 2) := rfl
@[simp] lemma mkLayR_Qz (d H U V W b c a : ℝ) : (mkLayR d H U V W b c a).Qz = H * W - a ^ 2 := rfl
@[simp] lemma mkLayR_R00 (d H U V W b c a : ℝ) : (mkLayR d H U V W b c a).R00 = U - b ^ 2 / H := rfl
@[simp] lemma mkLayR_R01 (d H U V W b c a : ℝ) : (mkLayR d H U V W b c a).R01 = -a - b * c / H := rfl
@[simp] lemma mkLayR_R02 (d H U V W b c a : ℝ) : (mkLayR d H U V W b c a).R02 = -c - a * b / H := rfl
@[simp] lemma mkLayR_R11 (d H U V W b c a : ℝ) : (mkLayR d H U V W b c a).R11 = V - c ^ 2 / H := rfl
@[simp] lemma mkLayR_R12 (d H U V W b c a : ℝ) : (mkLayR d H U V W b c a).R12 = -b - c * a / H := rfl
@[simp] lemma mkLayR_R22 (d H U V W b c a : ℝ) : (mkLayR d H U V W b c a).R22 = W - a ^ 2 / H := rfl
@[simp] lemma mkLayR_q0 (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).q0 = 2 * U - U ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2) - b ^ 2 := rfl
@[simp] lemma mkLayR_q1 (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).q1 = 2 * V - V ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2) - c ^ 2 := rfl
@[simp] lemma mkLayR_q2 (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).q2 = 2 * W - W ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2) - a ^ 2 := rfl
@[simp] lemma mkLayR_rv0 (d H U V W b c a : ℝ) : (mkLayR d H U V W b c a).rv0 = b := rfl
@[simp] lemma mkLayR_rv1 (d H U V W b c a : ℝ) : (mkLayR d H U V W b c a).rv1 = c := rfl
@[simp] lemma mkLayR_rv2 (d H U V W b c a : ℝ) : (mkLayR d H U V W b c a).rv2 = a := rfl
@[simp] lemma mkLayR_p0 (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).p0 = (U - (a ^ 2 + b ^ 2 + c ^ 2) / H) * b - 2 * c * a := rfl
@[simp] lemma mkLayR_p1 (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).p1 = (V - (a ^ 2 + b ^ 2 + c ^ 2) / H) * c - 2 * a * b := rfl
@[simp] lemma mkLayR_p2 (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).p2 = (W - (a ^ 2 + b ^ 2 + c ^ 2) / H) * a - 2 * b * c := rfl
@[simp] lemma mkLayR_T (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).T = 2 + d - (a ^ 2 + b ^ 2 + c ^ 2) / H := rfl
@[simp] lemma mkLayR_D (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).D = ((1+d-V)-(1+d-U)+(c^2-b^2)/H)^2
      + 4 * (-a - b*c/H)^2 + (W - a^2/H)^2
      + 4 * ((-b - c*a/H)^2 + (-c - a*b/H)^2)
      - 2 * ((2+d-(a^2+b^2+c^2)/H) - (W - a^2/H)) * (W - a^2/H) := rfl
@[simp] lemma mkLayR_P (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).P = (U - (a ^ 2 + b ^ 2 + c ^ 2) / H) * b ^ 2 +
      (V - (a ^ 2 + b ^ 2 + c ^ 2) / H) * c ^ 2 +
      (W - (a ^ 2 + b ^ 2 + c ^ 2) / H) * a ^ 2 - 6 * a * b * c := rfl
@[simp] lemma mkLayR_R2 (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).R2 = ((U - (a ^ 2 + b ^ 2 + c ^ 2) / H) * b - 2 * c * a)^2 +
      ((V - (a ^ 2 + b ^ 2 + c ^ 2) / H) * c - 2 * a * b)^2 +
      ((W - (a ^ 2 + b ^ 2 + c ^ 2) / H) * a - 2 * b * c)^2 := rfl
@[simp] lemma mkLayR_A0 (d H U V W b c a : ℝ) : (mkLayR d H U V W b c a).A0 = U := rfl
@[simp] lemma mkLayR_A1 (d H U V W b c a : ℝ) : (mkLayR d H U V W b c a).A1 = V := rfl
@[simp] lemma mkLayR_A2 (d H U V W b c a : ℝ) : (mkLayR d H U V W b c a).A2 = W := rfl

/-- Membership for all 33 fields of one layer. -/
structure LayMem (LI : Cert.Lay) (LR : LayR) : Prop where
  g : MemC LI.g LR.g
  f : MemC LI.f LR.f
  b : MemC LI.b LR.b
  c : MemC LI.c LR.c
  a : MemC LI.a LR.a
  U : MemC LI.U LR.U
  V : MemC LI.V LR.V
  W : MemC LI.W LR.W
  L : MemC LI.L LR.L
  Aiso : MemC LI.Aiso LR.Aiso
  Qz : MemC LI.Qz LR.Qz
  R00 : MemC LI.R00 LR.R00
  R01 : MemC LI.R01 LR.R01
  R02 : MemC LI.R02 LR.R02
  R11 : MemC LI.R11 LR.R11
  R12 : MemC LI.R12 LR.R12
  R22 : MemC LI.R22 LR.R22
  q0 : MemC LI.q0 LR.q0
  q1 : MemC LI.q1 LR.q1
  q2 : MemC LI.q2 LR.q2
  rv0 : MemC LI.rv0 LR.rv0
  rv1 : MemC LI.rv1 LR.rv1
  rv2 : MemC LI.rv2 LR.rv2
  p0 : MemC LI.p0 LR.p0
  p1 : MemC LI.p1 LR.p1
  p2 : MemC LI.p2 LR.p2
  T : MemC LI.T LR.T
  D : MemC LI.D LR.D
  P : MemC LI.P LR.P
  R2 : MemC LI.R2 LR.R2
  A0 : MemC LI.A0 LR.A0
  A1 : MemC LI.A1 LR.A1
  A2 : MemC LI.A2 LR.A2

structure BoxMem (B : Cert.Box) (d : ℝ) (LRx LRy : LayR) : Prop where
  d : MemC B.d d
  x : LayMem B.x LRx
  y : LayMem B.y LRy

lemma int_r_nonneg_of_memC {A : Cert.I} {x : ℝ} (h : MemC A x) (hx : 0 ≤ x) : 0 ≤ A.r := by
  have h1 := h.2
  have h2 : (0 : ℝ) ≤ 67108864 * x := mul_nonneg (by norm_num) hx
  have h3 : (0 : ℝ) ≤ (A.r : ℝ) := le_trans h2 h1
  exact_mod_cast h3

lemma int_l_nonpos_of_memC {A : Cert.I} {x : ℝ} (h : MemC A x) (hx : x ≤ 0) : A.l ≤ 0 := by
  have h1 := h.1
  have h2 : 67108864 * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num) hx
  have h3 : ((A.l : ℤ) : ℝ) ≤ 0 := le_trans h1 h2
  exact_mod_cast h3

end Sphere.Work.M341.Far.FinalSound
