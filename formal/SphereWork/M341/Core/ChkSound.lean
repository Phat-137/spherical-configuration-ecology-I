-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/ChkSound.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereWork.M341.Core.CertInterval

set_option maxHeartbeats 4000000

namespace Sphere.Work.M341.Far.ChkSound
open Sphere.Work.M341.Far
open Sphere.Work.M341.Far.Interval

/-! ## Real semantics of the computational checker fields -/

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
  let q0 := 1 - (1 - U) ^ 2 - L - b ^ 2
  let q1 := 1 - (1 - V) ^ 2 - L - c ^ 2
  let q2 := 1 - (1 - W) ^ 2 - L - a ^ 2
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

/-- Interval-to-real membership for the ten base fields of a layer. -/
structure LayBaseMem (LI : Cert.Lay) (LR : LayR) : Prop where
  g : MemC LI.g LR.g
  f : MemC LI.f LR.f
  b : MemC LI.b LR.b
  c : MemC LI.c LR.c
  a : MemC LI.a LR.a
  U : MemC LI.U LR.U
  V : MemC LI.V LR.V
  W : MemC LI.W LR.W
  L : MemC LI.L LR.L
  Qz : MemC LI.Qz LR.Qz

/-- Membership for all derived fields produced by `layCheck`. -/
structure LayDerMem (LI : Cert.Lay) (LR : LayR) : Prop where
  Aiso : MemC LI.Aiso LR.Aiso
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

/-- Full membership for one layer. -/
structure LayMem (LI : Cert.Lay) (LR : LayR) : Prop where
  base : LayBaseMem LI LR
  der : LayDerMem LI LR

/-- Full box membership at a fixed real deficit `d` and layers `LRx, LRy`. -/
structure BoxMem (B : Cert.Box) (d : ℝ) (LRx LRy : LayR) : Prop where
  d : MemC B.d d
  x : LayMem B.x LRx
  y : LayMem B.y LRy

end Sphere.Work.M341.Far.ChkSound

namespace Sphere.Work.M341.Far.ChkSound
open Sphere.Work.M341.Far

/-- Real invariants of one layer used by `layPass` and `layCheck`. -/
structure BasicInv (d H U V W b c a : ℝ) : Prop where
  hH : H = 1 - d
  hHpos : 0 < H
  hd0 : 0 < d
  hdhi : d ≤ 1 / 4
  sum : U + V + W = 2 + d
  hVU : V ≤ U
  hWV : W ≤ V
  hW0 : 0 ≤ W
  hW34 : W ≤ 3 / 4
  hb0 : 0 ≤ b
  hb14 : b ≤ 1 / 4
  ha0 : 0 ≤ a
  ha58 : a ≤ 5 / 8
  hc38 : |c| ≤ 3 / 8
  h2b : 2 * b ≤ 1 + d - U
  h2c : 2 * |c| ≤ 1 + d - V
  h2a : 2 * a ≤ 1 + d - W
  ha2 : a ^ 2 ≤ W * H
  hdet : (U * V - a ^ 2) * (H * W - a ^ 2) =
    (H * U + V * W + 2 * a ^ 2) * b ^ 2 +
    (H * V + U * W + 2 * a ^ 2) * c ^ 2 +
    6 * a * b * c - (b ^ 2 - c ^ 2) ^ 2

lemma BasicInv.gf_eq {d H U V W b c a : ℝ} (h : BasicInv d H U V W b c a) :
    (1 + d - U) + (1 + d - V) = d + W := by
  have := h.sum
  linarith

lemma BasicInv.V_eq {d H U V W b c a : ℝ} (h : BasicInv d H U V W b c a) :
    V = 1 + (1 + d - U) - W := by
  have := h.sum
  linarith

end Sphere.Work.M341.Far.ChkSound

namespace Sphere.Work.M341.Far.ChkSound
open Sphere.Work.M341.Far

@[simp] lemma mkLayR_g (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).g = 1 + d - U := rfl
@[simp] lemma mkLayR_f (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).f = 1 + d - V := rfl
@[simp] lemma mkLayR_b (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).b = b := rfl
@[simp] lemma mkLayR_c (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).c = c := rfl
@[simp] lemma mkLayR_a (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).a = a := rfl
@[simp] lemma mkLayR_U (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).U = U := rfl
@[simp] lemma mkLayR_V (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).V = V := rfl
@[simp] lemma mkLayR_W (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).W = W := rfl
@[simp] lemma mkLayR_L (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).L = a ^ 2 + b ^ 2 + c ^ 2 := rfl
@[simp] lemma mkLayR_Qz (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).Qz = H * W - a ^ 2 := rfl
@[simp] lemma mkLayR_R00 (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).R00 = U - b ^ 2 / H := rfl
@[simp] lemma mkLayR_R01 (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).R01 = -a - b * c / H := rfl
@[simp] lemma mkLayR_R02 (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).R02 = -c - a * b / H := rfl
@[simp] lemma mkLayR_R11 (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).R11 = V - c ^ 2 / H := rfl
@[simp] lemma mkLayR_R12 (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).R12 = -b - c * a / H := rfl
@[simp] lemma mkLayR_R22 (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).R22 = W - a ^ 2 / H := rfl
@[simp] lemma mkLayR_q0 (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).q0 = 1 - (1 - U) ^ 2 - (a^2+b^2+c^2) - b ^ 2 := rfl
@[simp] lemma mkLayR_q1 (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).q1 = 1 - (1 - V) ^ 2 - (a^2+b^2+c^2) - c ^ 2 := rfl
@[simp] lemma mkLayR_q2 (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).q2 = 1 - (1 - W) ^ 2 - (a^2+b^2+c^2) - a ^ 2 := rfl
@[simp] lemma mkLayR_rv0 (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).rv0 = b := rfl
@[simp] lemma mkLayR_rv1 (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).rv1 = c := rfl
@[simp] lemma mkLayR_rv2 (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).rv2 = a := rfl
@[simp] lemma mkLayR_p0 (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).p0 = (U - (a^2+b^2+c^2) / H) * b - 2 * c * a := rfl
@[simp] lemma mkLayR_p1 (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).p1 = (V - (a^2+b^2+c^2) / H) * c - 2 * a * b := rfl
@[simp] lemma mkLayR_p2 (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).p2 = (W - (a^2+b^2+c^2) / H) * a - 2 * b * c := rfl
@[simp] lemma mkLayR_T (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).T = 2 + d - (a^2+b^2+c^2) / H := rfl
@[simp] lemma mkLayR_P (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).P = (U - (a^2+b^2+c^2) / H) * b ^ 2 +
      (V - (a^2+b^2+c^2) / H) * c ^ 2 + (W - (a^2+b^2+c^2) / H) * a ^ 2 - 6*a*b*c := rfl
@[simp] lemma mkLayR_R2 (d H U V W b c a : ℝ) :
    (mkLayR d H U V W b c a).R2 = ((U - (a^2+b^2+c^2) / H) * b - 2 * c * a)^2 +
      ((V - (a^2+b^2+c^2) / H) * c - 2 * a * b)^2 +
      ((W - (a^2+b^2+c^2) / H) * a - 2 * b * c)^2 := rfl
end Sphere.Work.M341.Far.ChkSound

namespace Sphere.Work.M341.Far.ChkSound
open Sphere.Work.M341.Far

/-- Determinant identities for `N`, `bi`, `M0`, `S`, `Q`, `Q0` used in `layPass`. -/
lemma det_aux {d H U V W b c a : ℝ}
    (hinv : BasicInv d H U V W b c a) :
    let L := a ^ 2 + b ^ 2 + c ^ 2
    let S := U * V - a ^ 2
    let Q := H * W - a ^ 2
    let bi := b ^ 2 + c ^ 2
    let N := (H * U + V * W + 2 * a ^ 2) * b ^ 2 +
      (H * V + U * W + 2 * a ^ 2) * c ^ 2 + 6 * a * b * c - (b ^ 2 - c ^ 2) ^ 2
    let M0 := (U * ((1 + d - V) - 2 * d) + V * W + 3 * a ^ 2) * b ^ 2 +
      (V * ((1 + d - U) - 2 * d) + U * W + 3 * a ^ 2) * c ^ 2 +
      6 * a * b * c - (b ^ 2 - c ^ 2) ^ 2
    N = S * Q ∧ M0 = N - S * bi ∧ M0 = S * (H * W - L) := by
  intro L S Q bi N M0
  have hdet := hinv.hdet
  have hH : H = 1 - d := hinv.hH
  refine ⟨hdet.symm, ?_, ?_⟩
  · subst N M0 S bi; rw [hH]; ring
  · have h1 : M0 = N - S * bi := by subst N M0 S bi; rw [hH]; ring
    rw [h1]
    have hN : N = S * Q := hdet.symm
    rw [hN]
    subst Q bi L
    ring

end Sphere.Work.M341.Far.ChkSound
