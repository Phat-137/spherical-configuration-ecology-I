-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/FinalBridge.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereWork.M341.Core.FinalGeometry
import SphereWork.M341.Core.ChkSound

/-!
# M341: conversion between `ChkSound` and `FinalSound` layer records

The final-stage development uses its own copies of the 33-field layer record;
the checker-stage development uses the nested `ChkSound.LayMem`.  This file
provides the fieldwise conversions and the compatibility of `mkLayR`.
-/

noncomputable section
open Classical
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Work.M341.Far.FinalBridge

def toFinalLR (x : Sphere.Work.M341.Far.ChkSound.LayR) :
    Sphere.Work.M341.Far.FinalSound.LayR :=
  { g := x.g, f := x.f, b := x.b, c := x.c, a := x.a, U := x.U, V := x.V, W := x.W, L := x.L, Aiso := x.Aiso, Qz := x.Qz, R00 := x.R00, R01 := x.R01, R02 := x.R02, R11 := x.R11, R12 := x.R12, R22 := x.R22, q0 := x.q0, q1 := x.q1, q2 := x.q2, rv0 := x.rv0, rv1 := x.rv1, rv2 := x.rv2, p0 := x.p0, p1 := x.p1, p2 := x.p2, T := x.T, D := x.D, P := x.P, R2 := x.R2, A0 := x.A0, A1 := x.A1, A2 := x.A2 }

def toChkLR (x : Sphere.Work.M341.Far.FinalSound.LayR) :
    Sphere.Work.M341.Far.ChkSound.LayR :=
  { g := x.g, f := x.f, b := x.b, c := x.c, a := x.a, U := x.U, V := x.V, W := x.W, L := x.L, Aiso := x.Aiso, Qz := x.Qz, R00 := x.R00, R01 := x.R01, R02 := x.R02, R11 := x.R11, R12 := x.R12, R22 := x.R22, q0 := x.q0, q1 := x.q1, q2 := x.q2, rv0 := x.rv0, rv1 := x.rv1, rv2 := x.rv2, p0 := x.p0, p1 := x.p1, p2 := x.p2, T := x.T, D := x.D, P := x.P, R2 := x.R2, A0 := x.A0, A1 := x.A1, A2 := x.A2 }

lemma toFinalLR_mkLayR (d H U V W b c a : ℝ) :
    toFinalLR (Sphere.Work.M341.Far.ChkSound.mkLayR d H U V W b c a) =
      Sphere.Work.M341.Far.FinalSound.mkLayR d H U V W b c a := by
  unfold toFinalLR Sphere.Work.M341.Far.ChkSound.mkLayR Sphere.Work.M341.Far.FinalSound.mkLayR
  dsimp only
  congr 1 <;> ring

lemma toChkLR_mkLayR (d H U V W b c a : ℝ) :
    toChkLR (Sphere.Work.M341.Far.FinalSound.mkLayR d H U V W b c a) =
      Sphere.Work.M341.Far.ChkSound.mkLayR d H U V W b c a := by
  unfold toChkLR Sphere.Work.M341.Far.ChkSound.mkLayR Sphere.Work.M341.Far.FinalSound.mkLayR
  dsimp only
  congr 1 <;> ring

def toFinalMem {LI : Sphere.Work.M341.Far.Cert.Lay} {LR : Sphere.Work.M341.Far.ChkSound.LayR}
    (h : Sphere.Work.M341.Far.ChkSound.LayMem LI LR) :
    Sphere.Work.M341.Far.FinalSound.LayMem LI (toFinalLR LR) :=
  { g := h.base.g, f := h.base.f, b := h.base.b, c := h.base.c, a := h.base.a, U := h.base.U, V := h.base.V, W := h.base.W, L := h.base.L, Aiso := h.der.Aiso, Qz := h.base.Qz, R00 := h.der.R00, R01 := h.der.R01, R02 := h.der.R02, R11 := h.der.R11, R12 := h.der.R12, R22 := h.der.R22, q0 := h.der.q0, q1 := h.der.q1, q2 := h.der.q2, rv0 := h.der.rv0, rv1 := h.der.rv1, rv2 := h.der.rv2, p0 := h.der.p0, p1 := h.der.p1, p2 := h.der.p2, T := h.der.T, D := h.der.D, P := h.der.P, R2 := h.der.R2, A0 := h.der.A0, A1 := h.der.A1, A2 := h.der.A2 }

def toChkMem {LI : Sphere.Work.M341.Far.Cert.Lay} {LR : Sphere.Work.M341.Far.FinalSound.LayR}
    (h : Sphere.Work.M341.Far.FinalSound.LayMem LI LR) :
    Sphere.Work.M341.Far.ChkSound.LayMem LI (toChkLR LR) :=
  { base := { g := h.g, f := h.f, b := h.b, c := h.c, a := h.a, U := h.U, V := h.V, W := h.W, L := h.L, Qz := h.Qz }, der := { Aiso := h.Aiso, R00 := h.R00, R01 := h.R01, R02 := h.R02, R11 := h.R11, R12 := h.R12, R22 := h.R22, q0 := h.q0, q1 := h.q1, q2 := h.q2, rv0 := h.rv0, rv1 := h.rv1, rv2 := h.rv2, p0 := h.p0, p1 := h.p1, p2 := h.p2, T := h.T, D := h.D, P := h.P, R2 := h.R2, A0 := h.A0, A1 := h.A1, A2 := h.A2 } }

def toFinalBoxMem {B : Sphere.Work.M341.Far.Cert.Box} {d : ℝ}
    {LRx LRy : Sphere.Work.M341.Far.ChkSound.LayR}
    (h : Sphere.Work.M341.Far.ChkSound.BoxMem B d LRx LRy) :
    Sphere.Work.M341.Far.FinalSound.BoxMem B d (toFinalLR LRx) (toFinalLR LRy) :=
  { d := h.d, x := toFinalMem h.x, y := toFinalMem h.y }

def toChkBoxMem {B : Sphere.Work.M341.Far.Cert.Box} {d : ℝ}
    {LRx LRy : Sphere.Work.M341.Far.FinalSound.LayR}
    (h : Sphere.Work.M341.Far.FinalSound.BoxMem B d LRx LRy) :
    Sphere.Work.M341.Far.ChkSound.BoxMem B d (toChkLR LRx) (toChkLR LRy) :=
  { d := h.d, x := toChkMem h.x, y := toChkMem h.y }

end Sphere.Work.M341.Far.FinalBridge
