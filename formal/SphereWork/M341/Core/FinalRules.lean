-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/FinalRules.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereWork.M341.Core.FinalCore

set_option maxHeartbeats 20000000

namespace Sphere.Work.M341.Far.FinalSound
open Sphere.Work.M341.Far
open Sphere.Work.M341.Far.Cert
open Sphere.Work.M341.Far.ChkSound

/-! ## Explicit mirrors of `cmom`, `block`, and the final `dx+dy` guard -/

def cmomContrib (s : Cert.I) (p : Cert.Lay) : Cert.I × Cert.I :=
  let ZZ := isub (idiv s (cI 3)) p.W
  let r := isub p.f p.g
  let E := iadd (imul (imul (cI 3) half) (isq ZZ)) (imul half (isq r))
  let C := imul (imul (imul (cI 3) quarter) ZZ) (isub (isq r) (isq ZZ))
  (E, C)

def cmomAux (v : Cert.Box) : Bool :=
  let d := v.d
  let s := iadd (cI 2) d
  let (Ex, Cx) := cmomContrib s v.x
  let (Ey, Cy) := cmomContrib s v.y
  let E := iadd Ex Ey
  let C := iadd Cx Cy
  let inner := iadd (cI 254)
    (imul d (iadd (ineg (cI 1347))
      (imul d (iadd (imul (cI 3400) d) (ineg (cI 3090))))))
  let G := idiv (imul (cI 8) inner) (cI 225)
  let lhs := isub (iadd G (imul (isub (idiv (cI 41) (cI 5)) (imul (cI 4) d)) E))
    (imul (cI 8) C)
  decide (0 ≤ lhs.r)

lemma cmomCheck_eq_cmomAux (v : Cert.Box) : cmomCheck v = cmomAux v := by
  unfold cmomCheck cmomAux cmomContrib
  rfl

def blockEInt (pI bI : Cert.Lay) (HI : Cert.I) : Cert.I :=
  let l := isub (cI 1) HI
  isub
    (iadd (isub (isub (cI 2) (imul half (iadd (isq (isub l pI.W)) (isq (isub pI.f pI.g)))))
      (imul (cI 3) pI.L)) (isq pI.a))
    bI.q2

def blockUpInt (xI yI : Cert.Lay) (HI : Cert.I) : Cert.I :=
  let a := isub (isub (imul (cI 2) HI) (cI 1))
    (imul (isub (isub (imul (isub (cI 1) HI) (cI 2)) xI.W) yI.W) quarter)
  iadd (imul (cI 4) (isq a))
    (imul quarter (iadd (isq (isub xI.f xI.g)) (isq (isub yI.f yI.g))))

def blockAux (x y : Cert.Lay) (H : Cert.I) : Bool :=
  let cr := isub (imul (cI 2) H) (imul half (iadd x.U y.U))
  if cr.r < 0 then false else
  decide ((blockEInt x y H).l ≤ (blockUpInt x y H).r) &&
    decide ((blockEInt y x H).l ≤ (blockUpInt x y H).r)

lemma blockCheck_eq_blockAux (x y : Cert.Lay) (H : Cert.I) :
    blockCheck x y H = blockAux x y H := by
  unfold blockCheck blockAux blockEInt blockUpInt
  dsimp only

def dxAux (x : Cert.Lay) : ℤ :=
  max (max x.a.l x.b.l) (max x.c.ma (isub (iadd x.a x.b) x.c).l)
def dyAux (y : Cert.Lay) : ℤ := dxAux y
def finalGuard (d H : Cert.I) (b : Cert.Box) : Bool :=
  decide ((isub (iadd (iadd (pt (dxAux b.x)) (pt (dyAux b.y))) half) (imul (cI 2) H)).l ≤ 0)

lemma finalGuard_eq (d H : Cert.I) (b : Cert.Box) :
    finalGuard d H b = decide ((isub (iadd (iadd (pt (max (max b.x.a.l b.x.b.l) (max b.x.c.ma (isub (iadd b.x.a b.x.b) b.x.c).l))) (pt (max (max b.y.a.l b.y.b.l) (max b.y.c.ma (isub (iadd b.y.a b.y.b) b.y.c).l)))) half) (imul (cI 2) H)).l ≤ 0) := rfl

/-! ## Real expressions -/

noncomputable def cmomRealE (d : ℝ) (p : LayR) : ℝ :=
  let Z := (2 + d) / 3 - p.W
  let r := p.f - p.g
  3 * (1 / 2) * Z ^ 2 + (1 / 2) * r ^ 2

noncomputable def cmomRealC (d : ℝ) (p : LayR) : ℝ :=
  let Z := (2 + d) / 3 - p.W
  let r := p.f - p.g
  3 * (1 / 4) * Z * (r ^ 2 - Z ^ 2)

noncomputable def cmomReal (d : ℝ) (x y : LayR) : ℝ :=
  let E := cmomRealE d x + cmomRealE d y
  let C := cmomRealC d x + cmomRealC d y
  let G := 8 * (254 + d * (-1347 + d * (3400 * d - 3090))) / 225
  G + (41 / 5 - 4 * d) * E - 8 * C

lemma cmomContrib_memC {sI : Cert.I} {pI : Cert.Lay} {s W f g : ℝ}
    (hS : MemC sI s) (hW : MemC pI.W W) (hf : MemC pI.f f) (hg : MemC pI.g g) :
    MemC (cmomContrib sI pI).1 (3 * (1 / 2) * (s / 3 - W) ^ 2 + (1 / 2) * (f - g) ^ 2) ∧
    MemC (cmomContrib sI pI).2
      (3 * (1 / 4) * (s / 3 - W) * ((f - g) ^ 2 - (s / 3 - W) ^ 2)) := by
  unfold cmomContrib
  dsimp only
  have h3 : MemC (cI 3) (3 : ℝ) := by simpa using point_memC 3
  have hq : MemC quarter (1 / 4 : ℝ) := quarter_memC
  have hh : MemC half (1 / 2 : ℝ) := half_memC
  have hZ : MemC (isub (idiv sI (cI 3)) pI.W) (s / 3 - W) :=
    isub_memC (idiv_memC hS h3 (by decide : (0 : ℤ) < (cI 3).l)) hW
  have hr : MemC (isub pI.f pI.g) (f - g) := isub_memC hf hg
  have hZ2 : MemC (isq (isub (idiv sI (cI 3)) pI.W)) ((s / 3 - W) * (s / 3 - W)) :=
    isq_memC hZ
  have hr2 : MemC (isq (isub pI.f pI.g)) ((f - g) * (f - g)) := isq_memC hr
  have hE : MemC (iadd (imul (imul (cI 3) half) (isq (isub (idiv sI (cI 3)) pI.W)))
      (imul half (isq (isub pI.f pI.g))))
      ((3 * (1 / 2)) * ((s / 3 - W) * (s / 3 - W)) + (1 / 2) * ((f - g) * (f - g))) :=
    iadd_memC (imul_memC (imul_memC h3 hh) hZ2) (imul_memC hh hr2)
  have hC : MemC (imul (imul (imul (cI 3) quarter) (isub (idiv sI (cI 3)) pI.W))
      (isub (isq (isub pI.f pI.g)) (isq (isub (idiv sI (cI 3)) pI.W))))
      (((3 * (1 / 4)) * (s / 3 - W)) * ((f - g) * (f - g) - (s / 3 - W) * (s / 3 - W))) :=
    imul_memC (imul_memC (imul_memC h3 hq) hZ) (isub_memC hr2 hZ2)
  constructor
  · convert hE using 2 <;> ring
  · convert hC using 2 <;> ring

end Sphere.Work.M341.Far.FinalSound

namespace Sphere.Work.M341.Far.FinalSound
open Sphere.Work.M341.Far
open Sphere.Work.M341.Far.Cert
open Sphere.Work.M341.Far.ChkSound

lemma cmomInner_memC {dI : Cert.I} {d : ℝ} (hd : MemC dI d) :
    MemC (iadd (cI 254)
      (imul dI (iadd (ineg (cI 1347))
        (imul dI (iadd (imul (cI 3400) dI) (ineg (cI 3090)))))))
      (254 + d * (-1347 + d * (3400 * d - 3090))) := by
  have h254 : MemC (cI 254) (254 : ℝ) := by simpa using point_memC 254
  have h1347 : MemC (cI 1347) (1347 : ℝ) := by simpa using point_memC 1347
  have h3090 : MemC (cI 3090) (3090 : ℝ) := by simpa using point_memC 3090
  have h3400 : MemC (cI 3400) (3400 : ℝ) := by simpa using point_memC 3400
  have h3400d : MemC (imul (cI 3400) dI) (3400 * d) := imul_memC h3400 hd
  have hsub : MemC (iadd (imul (cI 3400) dI) (ineg (cI 3090))) (3400 * d - 3090) := by
    have := iadd_memC h3400d (ineg_memC h3090)
    convert this using 2 <;> ring
  have hmul : MemC (imul dI (iadd (imul (cI 3400) dI) (ineg (cI 3090))))
      (d * (3400 * d - 3090)) := imul_memC hd hsub
  have hadd : MemC (iadd (ineg (cI 1347)) (imul dI (iadd (imul (cI 3400) dI) (ineg (cI 3090)))))
      (-1347 + d * (3400 * d - 3090)) := by
    have := iadd_memC (ineg_memC h1347) hmul
    convert this using 2 <;> ring
  have hmul2 : MemC (imul dI (iadd (ineg (cI 1347)) (imul dI (iadd (imul (cI 3400) dI) (ineg (cI 3090))))))
      (d * (-1347 + d * (3400 * d - 3090))) := imul_memC hd hadd
  have := iadd_memC h254 hmul2
  convert this using 2 <;> ring

lemma cmomCoeff_memC {dI : Cert.I} {d : ℝ} (hd : MemC dI d) :
    MemC (isub (idiv (cI 41) (cI 5)) (imul (cI 4) dI)) (41 / 5 - 4 * d) := by
  have h41 : MemC (cI 41) (41 : ℝ) := by simpa using point_memC 41
  have h5 : MemC (cI 5) (5 : ℝ) := by simpa using point_memC 5
  have hdiv : MemC (idiv (cI 41) (cI 5)) (41 / 5) := by
    have h := idiv_memC h41 h5 (by decide : (0 : ℤ) < (cI 5).l)
    convert h using 2 <;> norm_num
  have h4 : MemC (cI 4) (4 : ℝ) := by simpa using point_memC 4
  have h4d : MemC (imul (cI 4) dI) (4 * d) := imul_memC h4 hd
  have := isub_memC hdiv h4d
  convert this using 2 <;> ring

theorem cmomAux_sound (dI : Cert.I) (xI yI : Cert.Lay) (d : ℝ)
    (LRx LRy : LayR)
    (hd : MemC dI d) (hx : LayMem xI LRx) (hy : LayMem yI LRy)
    (hreal : 0 ≤ cmomReal d LRx LRy) :
    cmomAux ⟨dI, xI, yI⟩ = true := by
  have hs : MemC (iadd (cI 2) dI) (2 + d) := by
    have h2 : MemC (cI 2) (2 : ℝ) := by simpa using point_memC 2
    have := iadd_memC h2 hd
    convert this using 2 <;> ring
  have hcx := cmomContrib_memC (sI := iadd (cI 2) dI) (pI := xI)
    (s := 2 + d) (W := LRx.W) (f := LRx.f) (g := LRx.g) hs hx.W hx.f hx.g
  have hcy := cmomContrib_memC (sI := iadd (cI 2) dI) (pI := yI)
    (s := 2 + d) (W := LRy.W) (f := LRy.f) (g := LRy.g) hs hy.W hy.f hy.g
  have hE : MemC (iadd (cmomContrib (iadd (cI 2) dI) xI).1 (cmomContrib (iadd (cI 2) dI) yI).1)
      (cmomRealE d LRx + cmomRealE d LRy) := by
    have := iadd_memC hcx.1 hcy.1
    convert this using 2 <;> unfold cmomRealE <;> ring
  have hC : MemC (iadd (cmomContrib (iadd (cI 2) dI) xI).2 (cmomContrib (iadd (cI 2) dI) yI).2)
      (cmomRealC d LRx + cmomRealC d LRy) := by
    have := iadd_memC hcx.2 hcy.2
    convert this using 2 <;> unfold cmomRealC <;> ring
  have hinner := cmomInner_memC (dI := dI) (d := d) hd
  have h8 : MemC (cI 8) (8 : ℝ) := by simpa using point_memC 8
  have hG : MemC (idiv (imul (cI 8) (iadd (cI 254)
        (imul dI (iadd (ineg (cI 1347))
          (imul dI (iadd (imul (cI 3400) dI) (ineg (cI 3090)))))))) (cI 225))
      (8 * (254 + d * (-1347 + d * (3400 * d - 3090))) / 225) := by
    have h225 : MemC (cI 225) (225 : ℝ) := by simpa using point_memC 225
    have hmul := imul_memC h8 hinner
    have hdive := idiv_memC hmul h225 (by decide : (0 : ℤ) < (cI 225).l)
    convert hdive using 2 <;> ring
  have hcoeff := cmomCoeff_memC (dI := dI) (d := d) hd
  have hpart := imul_memC hcoeff hE
  have hadd := iadd_memC hG hpart
  have h8C := imul_memC h8 hC
  have hlhs := isub_memC hadd h8C
  have hlhs' : MemC
      (isub (iadd (idiv (imul (cI 8) (iadd (cI 254)
          (imul dI (iadd (ineg (cI 1347))
            (imul dI (iadd (imul (cI 3400) dI) (ineg (cI 3090)))))))) (cI 225))
        (imul (isub (idiv (cI 41) (cI 5)) (imul (cI 4) dI))
          (iadd (cmomContrib (iadd (cI 2) dI) xI).1 (cmomContrib (iadd (cI 2) dI) yI).1)))
        (imul (cI 8) (iadd (cmomContrib (iadd (cI 2) dI) xI).2 (cmomContrib (iadd (cI 2) dI) yI).2)))
      (cmomReal d LRx LRy) := by
    convert hlhs using 2
    unfold cmomReal
    ring
  unfold cmomAux
  dsimp only
  rw [decide_eq_true_eq]
  have h0 : (0 : ℝ) ≤ 67108864 * cmomReal d LRx LRy :=
    mul_nonneg (by norm_num) hreal
  have hle : (0 : ℝ) ≤ _ := le_trans h0 hlhs'.2
  exact_mod_cast hle


noncomputable def blockEIntReal (H : ℝ) (p b : LayR) : ℝ :=
  2 - ((1 - H - p.W) ^ 2 + (p.f - p.g) ^ 2) / 2 - 3 * p.L + p.a ^ 2 - b.q2

noncomputable def blockUpReal (H : ℝ) (x y : LayR) : ℝ :=
  let a := 2 * H - 1 - ((1 - H) * 2 - x.W - y.W) / 4
  4 * a ^ 2 + ((x.f - x.g) ^ 2 + (y.f - y.g) ^ 2) / 4

lemma blockEInt_memC {pI bI : Cert.Lay} {HI : Cert.I}
    {H : ℝ} {p b : LayR}
    (hH : MemC HI H) (hp : LayMem pI p) (hb : LayMem bI b) :
    MemC (blockEInt pI bI HI) (blockEIntReal H p b) := by
  unfold blockEInt blockEIntReal
  dsimp only
  have h1 : MemC (isub (cI 1) HI) (1 - H) := by
    have hc : MemC (cI 1) (1 : ℝ) := by simpa using point_memC 1
    have := isub_memC hc hH
    convert this using 2 <;> ring
  have h2 : MemC (cI 2) (2 : ℝ) := by simpa using point_memC 2
  have h3 : MemC (cI 3) (3 : ℝ) := by simpa using point_memC 3
  have hs1 : MemC (isub (isub (cI 1) HI) pI.W) (1 - H - p.W) :=
    isub_memC h1 hp.W
  have hs2 : MemC (isub pI.f pI.g) (p.f - p.g) := isub_memC hp.f hp.g
  have hsq1 := isq_memC hs1
  have hsq2 := isq_memC hs2
  have hsum : MemC (iadd (isq (isub (isub (cI 1) HI) pI.W)) (isq (isub pI.f pI.g)))
      ((1 - H - p.W) * (1 - H - p.W) + (p.f - p.g) * (p.f - p.g)) :=
    iadd_memC hsq1 hsq2
  have hhalf := imul_memC half_memC hsum
  have hA : MemC (isub (cI 2) (imul half (iadd (isq (isub (isub (cI 1) HI) pI.W)) (isq (isub pI.f pI.g)))))
      (2 - (1 / 2) * ((1 - H - p.W) * (1 - H - p.W) + (p.f - p.g) * (p.f - p.g))) :=
    isub_memC h2 hhalf
  have hB : MemC (isub (isub (cI 2) (imul half (iadd (isq (isub (isub (cI 1) HI) pI.W)) (isq (isub pI.f pI.g)))))
      (imul (cI 3) pI.L))
      (2 - (1 / 2) * ((1 - H - p.W) * (1 - H - p.W) + (p.f - p.g) * (p.f - p.g)) - 3 * p.L) :=
    isub_memC hA (imul_memC h3 hp.L)
  have hC : MemC (iadd (isub (isub (cI 2) (imul half (iadd (isq (isub (isub (cI 1) HI) pI.W)) (isq (isub pI.f pI.g)))))
      (imul (cI 3) pI.L)) (isq pI.a))
      (2 - (1 / 2) * ((1 - H - p.W) * (1 - H - p.W) + (p.f - p.g) * (p.f - p.g)) - 3 * p.L + p.a * p.a) := by
    have := iadd_memC hB (isq_memC hp.a)
    convert this using 2 <;> ring
  have hD := isub_memC hC hb.q2
  convert hD using 2 <;> ring

lemma blockUpInt_memC {xI yI : Cert.Lay} {HI : Cert.I}
    {H : ℝ} {x y : LayR}
    (hH : MemC HI H) (hx : LayMem xI x) (hy : LayMem yI y) :
    MemC (blockUpInt xI yI HI) (blockUpReal H x y) := by
  unfold blockUpInt blockUpReal
  dsimp only
  have h1 : MemC (isub (cI 1) HI) (1 - H) := by
    have hc : MemC (cI 1) (1 : ℝ) := by simpa using point_memC 1
    have := isub_memC hc hH
    convert this using 2 <;> ring
  have h2 : MemC (cI 2) (2 : ℝ) := by simpa using point_memC 2
  have h2H : MemC (imul (cI 2) HI) (2 * H) := imul_memC h2 hH
  have hsub0 : MemC (isub (imul (cI 2) HI) (cI 1)) (2 * H - 1) := by
    have := isub_memC h2H (by simpa using point_memC 1)
    convert this using 2 <;> ring
  have hq1 : MemC (isub (imul (isub (cI 1) HI) (cI 2)) xI.W) ((1 - H) * 2 - x.W) :=
    isub_memC (imul_memC h1 h2) hx.W
  have hq2 : MemC (isub (isub (imul (isub (cI 1) HI) (cI 2)) xI.W) yI.W) ((1 - H) * 2 - x.W - y.W) :=
    isub_memC hq1 hy.W
  have hquart : MemC (imul (isub (isub (imul (isub (cI 1) HI) (cI 2)) xI.W) yI.W) quarter)
      ((1 / 4) * ((1 - H) * 2 - x.W - y.W)) := by
    have h := imul_memC hq2 quarter_memC
    have heq : ((1 - H) * 2 - x.W - y.W) * (1 / 4) = (1 / 4) * ((1 - H) * 2 - x.W - y.W) := by ring
    rwa [heq] at h
  have ha : MemC (isub (isub (imul (cI 2) HI) (cI 1))
      (imul (isub (isub (imul (isub (cI 1) HI) (cI 2)) xI.W) yI.W) quarter))
      (2 * H - 1 - (1 / 4) * ((1 - H) * 2 - x.W - y.W)) :=
    isub_memC hsub0 hquart
  have h4 : MemC (cI 4) (4 : ℝ) := by simpa using point_memC 4
  have h4a := imul_memC h4 (isq_memC ha)
  have hsq1 := isq_memC (isub_memC hx.f hx.g)
  have hsq2 := isq_memC (isub_memC hy.f hy.g)
  have hsum := iadd_memC hsq1 hsq2
  have hquart2 := imul_memC quarter_memC hsum
  have := iadd_memC h4a hquart2
  convert this using 2 <;> ring

theorem blockAux_sound (xI yI : Cert.Lay) (HI : Cert.I)
    (H : ℝ) (LRx LRy : LayR)
    (hH : MemC HI H) (hx : LayMem xI LRx) (hy : LayMem yI LRy)
    (hcr : 0 ≤ 2 * H - (LRx.U + LRy.U) / 2)
    (hineq1 : blockEIntReal H LRx LRy ≤ blockUpReal H LRx LRy)
    (hineq2 : blockEIntReal H LRy LRx ≤ blockUpReal H LRx LRy) :
    blockAux xI yI HI = true := by
  have hcrMem : MemC (isub (imul (cI 2) HI) (imul half (iadd xI.U yI.U)))
      (2 * H - (1 / 2) * (LRx.U + LRy.U)) := by
    have h2 : MemC (cI 2) (2 : ℝ) := by simpa using point_memC 2
    have h := isub_memC (imul_memC h2 hH) (imul_memC half_memC (iadd_memC hx.U hy.U))
    convert h using 2 <;> ring
  have hcr' : 0 ≤ 2 * H - (1 / 2) * (LRx.U + LRy.U) := by linarith
  have hcrr : 0 ≤ (isub (imul (cI 2) HI) (imul half (iadd xI.U yI.U))).r :=
    int_r_nonneg_of_memC hcrMem hcr'
  unfold blockAux
  dsimp only
  rw [if_neg (not_lt.mpr hcrr)]
  rw [Bool.and_eq_true]
  constructor
  · rw [decide_eq_true_eq]
    have h1 := blockEInt_memC (pI := xI) (bI := yI) (HI := HI) hH hx hy
    have h2 := blockUpInt_memC (xI := xI) (yI := yI) (HI := HI) hH hx hy
    have hE : (67108864 : ℝ) * blockEIntReal H LRx LRy ≤ ((blockEInt xI yI HI).r : ℝ) := by
      simpa [MemC, toI, Interval.Mem, Interval.D0R] using h1.2
    have hU : (67108864 : ℝ) * blockUpReal H LRx LRy ≤ ((blockUpInt xI yI HI).r : ℝ) := by
      simpa [MemC, toI, Interval.Mem, Interval.D0R] using h2.2
    have hEl : ((blockEInt xI yI HI).l : ℝ) ≤ 67108864 * blockEIntReal H LRx LRy := by
      simpa [MemC, toI, Interval.Mem, Interval.D0R] using h1.1
    have hle : (67108864 : ℝ) * blockEIntReal H LRx LRy ≤ (67108864 : ℝ) * blockUpReal H LRx LRy :=
      mul_le_mul_of_nonneg_left hineq1 (by norm_num)
    have hlr : ((blockEInt xI yI HI).l : ℝ) ≤ ((blockUpInt xI yI HI).r : ℝ) := by linarith
    exact_mod_cast hlr
  · rw [decide_eq_true_eq]
    have h1 := blockEInt_memC (pI := yI) (bI := xI) (HI := HI) hH hy hx
    have h2 := blockUpInt_memC (xI := xI) (yI := yI) (HI := HI) hH hx hy
    have hEr : (67108864 : ℝ) * blockEIntReal H LRy LRx ≤ ((blockEInt yI xI HI).r : ℝ) := by
      simpa [MemC, toI, Interval.Mem, Interval.D0R] using h1.2
    have hU : (67108864 : ℝ) * blockUpReal H LRx LRy ≤ ((blockUpInt xI yI HI).r : ℝ) := by
      simpa [MemC, toI, Interval.Mem, Interval.D0R] using h2.2
    have hEl : ((blockEInt yI xI HI).l : ℝ) ≤ 67108864 * blockEIntReal H LRy LRx := by
      simpa [MemC, toI, Interval.Mem, Interval.D0R] using h1.1
    have hle : (67108864 : ℝ) * blockEIntReal H LRy LRx ≤ (67108864 : ℝ) * blockUpReal H LRx LRy :=
      mul_le_mul_of_nonneg_left hineq2 (by norm_num)
    have hlr : ((blockEInt yI xI HI).l : ℝ) ≤ ((blockUpInt xI yI HI).r : ℝ) := by linarith
    exact_mod_cast hlr

end Sphere.Work.M341.Far.FinalSound

namespace Sphere.Work.M341.Far.FinalSound
open Sphere.Work.M341.Far
open Sphere.Work.M341.Far.Cert
open Sphere.Work.M341.Far.ChkSound

noncomputable def dxReal (x : LayR) : ℝ :=
  max (max x.a x.b) (max |x.c| (x.a + x.b - x.c))

lemma dxAux_bound (xI : Cert.Lay) (x : LayR) (hx : LayMem xI x) :
    (dxAux xI : ℝ) ≤ 67108864 * dxReal x := by
  unfold dxAux dxReal
  have ha : ((xI.a.l : ℤ) : ℝ) ≤ 67108864 * x.a := by
    simpa [MemC, toI, Interval.Mem, Interval.D0R] using hx.a.1
  have hb : ((xI.b.l : ℤ) : ℝ) ≤ 67108864 * x.b := by
    simpa [MemC, toI, Interval.Mem, Interval.D0R] using hx.b.1
  have hc : ((xI.c.ma : ℤ) : ℝ) ≤ 67108864 * |x.c| := by
    have h := ma_le_abs_memC hx.c
    have habs : |67108864 * x.c| = 67108864 * |x.c| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 67108864)]
    rw [← habs]
    simpa [toI, Interval.ma, Interval.D0R] using h
  have hsub : (((isub (iadd xI.a xI.b) xI.c).l : ℤ) : ℝ) ≤
      67108864 * (x.a + x.b - x.c) := by
    have h := (isub_memC (iadd_memC hx.a hx.b) hx.c).1
    simpa [MemC, toI, Interval.Mem, Interval.D0R] using h
  push_cast
  have hD0 : (0 : ℝ) ≤ 67108864 := by norm_num
  apply max_le
  · apply max_le
    · exact le_trans ha (mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) (le_max_left _ _)) hD0)
    · exact le_trans hb (mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) (le_max_left _ _)) hD0)
  · apply max_le
    · exact le_trans hc (mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) (le_max_right _ _)) hD0)
    · exact le_trans hsub (mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) (le_max_right _ _)) hD0)

theorem finalGuard_sound (dI HI : Cert.I) (b : Cert.Box)
    (d H : ℝ) (LRx LRy : LayR)
    (hH : MemC HI H)
    (hx : LayMem b.x LRx) (hy : LayMem b.y LRy)
    (hbound : dxReal LRx + dxReal LRy ≤ 2 * H - 1 / 2) :
    finalGuard dI HI b = true := by
  have hdx := dxAux_bound b.x LRx hx
  have hdy : (dyAux b.y : ℝ) ≤ 67108864 * dxReal LRy := by
    simpa [dyAux] using dxAux_bound b.y LRy hy
  have hptx : MemC (pt (dxAux b.x)) ((dxAux b.x : ℝ) / 67108864) := by
    apply pt_memC
    field_simp
  have hpty : MemC (pt (dyAux b.y)) ((dyAux b.y : ℝ) / 67108864) := by
    apply pt_memC
    field_simp
  have hhalf : MemC half (1 / 2 : ℝ) := half_memC
  have hsum : MemC (iadd (iadd (pt (dxAux b.x)) (pt (dyAux b.y))) half)
      ((dxAux b.x : ℝ) / 67108864 + (dyAux b.y : ℝ) / 67108864 + 1 / 2) := by
    have := iadd_memC (iadd_memC hptx hpty) hhalf
    convert this using 2 <;> ring
  have h2 : MemC (cI 2) (2 : ℝ) := by simpa using point_memC 2
  have h2H : MemC (imul (cI 2) HI) (2 * H) := imul_memC h2 hH
  have hE : MemC (isub (iadd (iadd (pt (dxAux b.x)) (pt (dyAux b.y))) half) (imul (cI 2) HI))
      ((dxAux b.x : ℝ) / 67108864 + (dyAux b.y : ℝ) / 67108864 + 1 / 2 - 2 * H) :=
    isub_memC hsum h2H
  have hreal : (dxAux b.x : ℝ) / 67108864 + (dyAux b.y : ℝ) / 67108864 + 1 / 2 - 2 * H ≤ 0 := by
    have hx' : (dxAux b.x : ℝ) / 67108864 ≤ dxReal LRx := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 67108864)]
      simpa [mul_comm] using hdx
    have hy' : (dyAux b.y : ℝ) / 67108864 ≤ dxReal LRy := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 67108864)]
      simpa [mul_comm] using hdy
    linarith
  have hEl : ((isub (iadd (iadd (pt (dxAux b.x)) (pt (dyAux b.y))) half) (imul (cI 2) HI)).l : ℝ) ≤ 0 := by
    have h := hE.1
    have h0 : 67108864 * ((dxAux b.x : ℝ) / 67108864 + (dyAux b.y : ℝ) / 67108864 + 1 / 2 - 2 * H) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) hreal
    simpa [MemC, toI, Interval.Mem, Interval.D0R] using le_trans h h0
  unfold finalGuard
  rw [decide_eq_true_eq]
  exact_mod_cast hEl

theorem chkFinal_of_checks (dI HI : Cert.I) (b : Cert.Box)
    (hguard : finalGuard dI HI b = true)
    (hcmom : cmomAux b = true)
    (hblock : blockAux b.x b.y HI = true)
    (hphase : phaseCheck b.x b.y HI = true) :
    chkFinal dI HI b = some b := by
  unfold chkFinal
  dsimp only
  have hg : ¬ ((isub (iadd (iadd (pt (max (max b.x.a.l b.x.b.l) (max b.x.c.ma (isub (iadd b.x.a b.x.b) b.x.c).l))) (pt (max (max b.y.a.l b.y.b.l) (max b.y.c.ma (isub (iadd b.y.a b.y.b) b.y.c).l)))) half) (imul (cI 2) HI)).l > 0) := by
    have h := hguard
    unfold finalGuard at h
    rw [decide_eq_true_eq] at h
    exact not_lt.mpr h
  rw [if_neg hg]
  rw [cmomCheck_eq_cmomAux, blockCheck_eq_blockAux]
  simp [hcmom, hblock, hphase]

end Sphere.Work.M341.Far.FinalSound
