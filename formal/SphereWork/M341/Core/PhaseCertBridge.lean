-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/PhaseCertBridge.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereWork.M341.Core.PhaseBodySound
import SphereWork.M341.Core.CheckerEval

set_option maxHeartbeats 4000000

namespace Sphere.Work.M341.Far.CertBridge
open Sphere.Work.M341.Far
open Sphere.Work.M341.Far.Cert
open Sphere.Work.M341.Far.Phase
open Sphere.Work.M341.Far.Interval

def toI (A : Cert.I) : Interval.I := ⟨A.l, A.r⟩

@[simp] lemma toI_mk (l r : ℤ) : toI ⟨l, r⟩ = ⟨l, r⟩ := rfl
@[simp] lemma toI_cI (z : ℤ) : toI (Cert.cI z) = point z := rfl
@[simp] lemma toI_pt (z : ℤ) : toI (Cert.pt z) = Interval.pt z := rfl
@[simp] lemma toI_half : toI Cert.half = halfI := rfl
@[simp] lemma toI_quarter : toI Cert.quarter = quarterI := rfl
@[simp] lemma toI_eighth : toI Cert.eighth = eighthI := rfl
@[simp] lemma toI_ineg (A : Cert.I) : toI (Cert.ineg A) = neg (toI A) := rfl
@[simp] lemma toI_iadd (A B : Cert.I) : toI (Cert.iadd A B) = add (toI A) (toI B) := rfl
@[simp] lemma toI_isub (A B : Cert.I) : toI (Cert.isub A B) = sub (toI A) (toI B) := rfl
@[simp] lemma toI_imul (A B : Cert.I) : toI (Cert.imul A B) = mul (toI A) (toI B) := by
  unfold Cert.imul Interval.mul Cert.down Interval.down Cert.D0 Interval.D0
  rfl
@[simp] lemma toI_isq (A : Cert.I) : toI (Cert.isq A) = sq (toI A) := by
  unfold Cert.isq Interval.sq Cert.down Interval.down Cert.D0 Interval.D0
  rfl
@[simp] lemma toI_isqZ (n : ℤ) : Cert.isqZ n = Interval.isq n := by
  unfold Cert.isqZ Interval.isq Interval.D0N
  rfl
@[simp] lemma toI_irt (A : Cert.I) : toI (Cert.irt A) = rt (toI A) := by
  unfold Cert.irt Interval.rt
  dsimp only [toI]
  unfold Cert.isqZ Interval.isq Interval.D0N Cert.D0 Interval.D0
  rfl
@[simp] lemma toI_idiv (A B : Cert.I) : toI (Cert.idiv A B) = div (toI A) (toI B) := by
  unfold Cert.idiv Interval.div Interval.recip
  rw [toI_imul]
  rfl
@[simp] lemma toI_cut (A B : Cert.I) :
    Option.map toI (Cert.I.cut A B) = cutOpt (toI A) (toI B) := by
  unfold Cert.I.cut Interval.cutOpt
  dsimp only [toI]
  by_cases h : max A.l B.l ≤ min A.r B.r <;> simp [h]


@[simp] lemma toI_ineg_l (A : Cert.I) : (Cert.ineg A).l = (neg (toI A)).l := congrArg Interval.I.l (toI_ineg A)
@[simp] lemma toI_ineg_r (A : Cert.I) : (Cert.ineg A).r = (neg (toI A)).r := congrArg Interval.I.r (toI_ineg A)
@[simp] lemma toI_iadd_l (A B : Cert.I) : (Cert.iadd A B).l = (add (toI A) (toI B)).l := congrArg Interval.I.l (toI_iadd A B)
@[simp] lemma toI_iadd_r (A B : Cert.I) : (Cert.iadd A B).r = (add (toI A) (toI B)).r := congrArg Interval.I.r (toI_iadd A B)
@[simp] lemma toI_isub_l (A B : Cert.I) : (Cert.isub A B).l = (sub (toI A) (toI B)).l := congrArg Interval.I.l (toI_isub A B)
@[simp] lemma toI_isub_r (A B : Cert.I) : (Cert.isub A B).r = (sub (toI A) (toI B)).r := congrArg Interval.I.r (toI_isub A B)
@[simp] lemma toI_imul_l (A B : Cert.I) : (Cert.imul A B).l = (mul (toI A) (toI B)).l := congrArg Interval.I.l (toI_imul A B)
@[simp] lemma toI_imul_r (A B : Cert.I) : (Cert.imul A B).r = (mul (toI A) (toI B)).r := congrArg Interval.I.r (toI_imul A B)
@[simp] lemma toI_isq_l (A : Cert.I) : (Cert.isq A).l = (sq (toI A)).l := congrArg Interval.I.l (toI_isq A)
@[simp] lemma toI_isq_r (A : Cert.I) : (Cert.isq A).r = (sq (toI A)).r := congrArg Interval.I.r (toI_isq A)
@[simp] lemma toI_irt_l (A : Cert.I) : (Cert.irt A).l = (rt (toI A)).l := congrArg Interval.I.l (toI_irt A)
@[simp] lemma toI_irt_r (A : Cert.I) : (Cert.irt A).r = (rt (toI A)).r := congrArg Interval.I.r (toI_irt A)
@[simp] lemma toI_idiv_l (A B : Cert.I) : (Cert.idiv A B).l = (div (toI A) (toI B)).l := congrArg Interval.I.l (toI_idiv A B)
@[simp] lemma toI_idiv_r (A B : Cert.I) : (Cert.idiv A B).r = (div (toI A) (toI B)).r := congrArg Interval.I.r (toI_idiv A B)

def toBasis (a : Cert.Basis) : BasisI :=
  { X0 := toI a.X0, X1 := toI a.X1, X2 := toI a.X2, Y0 := toI a.Y0,
    Y1 := toI a.Y1, Y2 := toI a.Y2, mx := toI a.mx, my := toI a.my,
    px := toI a.px, py := toI a.py }

def toLay (L : Cert.Lay) : PhaseLayI :=
  { U := toI L.U, b := toI L.b, c := toI L.c, a := toI L.a,
    R00 := toI L.R00, R01 := toI L.R01, R02 := toI L.R02,
    R11 := toI L.R11, R12 := toI L.R12, Aiso := toI L.Aiso,
    p0 := toI L.p0, rv0 := toI L.rv0, rv1 := toI L.rv1, rv2 := toI L.rv2,
    A0 := toI L.A0, A1 := toI L.A1, A2 := toI L.A2 }


open Sphere.Work.M341.Far
open Sphere.Work.M341.Far.Cert
open Sphere.Work.M341.Far.Phase
open Sphere.Work.M341.Far.Interval

@[simp] lemma toLay_U (L : Cert.Lay) : (toLay L).U = toI L.U := rfl
@[simp] lemma toLay_b (L : Cert.Lay) : (toLay L).b = toI L.b := rfl
@[simp] lemma toLay_c (L : Cert.Lay) : (toLay L).c = toI L.c := rfl
@[simp] lemma toLay_a (L : Cert.Lay) : (toLay L).a = toI L.a := rfl
@[simp] lemma toLay_R00 (L : Cert.Lay) : (toLay L).R00 = toI L.R00 := rfl
@[simp] lemma toLay_R01 (L : Cert.Lay) : (toLay L).R01 = toI L.R01 := rfl
@[simp] lemma toLay_R02 (L : Cert.Lay) : (toLay L).R02 = toI L.R02 := rfl
@[simp] lemma toLay_R11 (L : Cert.Lay) : (toLay L).R11 = toI L.R11 := rfl
@[simp] lemma toLay_R12 (L : Cert.Lay) : (toLay L).R12 = toI L.R12 := rfl
@[simp] lemma toLay_Aiso (L : Cert.Lay) : (toLay L).Aiso = toI L.Aiso := rfl
@[simp] lemma toLay_p0 (L : Cert.Lay) : (toLay L).p0 = toI L.p0 := rfl
@[simp] lemma toLay_rv0 (L : Cert.Lay) : (toLay L).rv0 = toI L.rv0 := rfl
@[simp] lemma toLay_rv1 (L : Cert.Lay) : (toLay L).rv1 = toI L.rv1 := rfl
@[simp] lemma toLay_rv2 (L : Cert.Lay) : (toLay L).rv2 = toI L.rv2 := rfl
@[simp] lemma toLay_A0 (L : Cert.Lay) : (toLay L).A0 = toI L.A0 := rfl
@[simp] lemma toLay_A1 (L : Cert.Lay) : (toLay L).A1 = toI L.A1 := rfl
@[simp] lemma toLay_A2 (L : Cert.Lay) : (toLay L).A2 = toI L.A2 := rfl

@[simp] lemma toBasis_X0 (a : Cert.Basis) : (toBasis a).X0 = toI a.X0 := rfl
@[simp] lemma toBasis_X1 (a : Cert.Basis) : (toBasis a).X1 = toI a.X1 := rfl
@[simp] lemma toBasis_X2 (a : Cert.Basis) : (toBasis a).X2 = toI a.X2 := rfl
@[simp] lemma toBasis_Y0 (a : Cert.Basis) : (toBasis a).Y0 = toI a.Y0 := rfl
@[simp] lemma toBasis_Y1 (a : Cert.Basis) : (toBasis a).Y1 = toI a.Y1 := rfl
@[simp] lemma toBasis_Y2 (a : Cert.Basis) : (toBasis a).Y2 = toI a.Y2 := rfl
@[simp] lemma toBasis_mx (a : Cert.Basis) : (toBasis a).mx = toI a.mx := rfl
@[simp] lemma toBasis_my (a : Cert.Basis) : (toBasis a).my = toI a.my := rfl
@[simp] lemma toBasis_px (a : Cert.Basis) : (toBasis a).px = toI a.px := rfl
@[simp] lemma toBasis_py (a : Cert.Basis) : (toBasis a).py = toI a.py := rfl

@[simp] lemma cert_ab_eq (A : Cert.I) : Cert.I.ab A = (toI A).ab := rfl
@[simp] lemma cert_ma_eq (A : Cert.I) : Cert.I.ma A = (toI A).ma := rfl

def mapP (o : Option (Cert.I × Cert.I)) : Option (Interval.I × Interval.I) :=
  Option.map (fun p => (toI p.1, toI p.2)) o

@[simp] lemma toI_basisX (a : Cert.Basis) (i : Nat) :
    toI (Cert.basisX a i) = Phase.basisX (toBasis a) i := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

@[simp] lemma toI_basisY (a : Cert.Basis) (i : Nat) :
    toI (Cert.basisY a i) = Phase.basisY (toBasis a) i := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

@[simp] lemma toI_layA (p : Cert.Lay) (i : Nat) :
    toI (Cert.layA p i) = Phase.layA (toLay p) i := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

@[simp] lemma toI_layRv (p : Cert.Lay) (i : Nat) :
    toI (Cert.layRv p i) = Phase.layRv (toLay p) i := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

@[simp] lemma toI_bX0 (L : Cert.Lay) : toI (Cert.bX0 L) = Phase.bX0 (toLay L) := by
  unfold Cert.bX0 Phase.bX0; simp
@[simp] lemma toI_bX1 (L : Cert.Lay) : toI (Cert.bX1 L) = Phase.bX1 (toLay L) := by
  unfold Cert.bX1 Phase.bX1; simp
@[simp] lemma toI_bX2 (L : Cert.Lay) : toI (Cert.bX2 L) = Phase.bX2 (toLay L) := by
  unfold Cert.bX2 Phase.bX2; simp
@[simp] lemma toI_bY1 (L : Cert.Lay) : toI (Cert.bY1 L) = Phase.bY1 (toLay L) := by
  unfold Cert.bY1 Phase.bY1; simp
@[simp] lemma toI_bY2 (L : Cert.Lay) : toI (Cert.bY2 L) = Phase.bY2 (toLay L) := by
  unfold Cert.bY2 Phase.bY2; simp
@[simp] lemma toI_bmx (L : Cert.Lay) : toI (Cert.bmx L) = Phase.bmx (toLay L) := by
  unfold Cert.bmx Phase.bmx; simp
@[simp] lemma toI_bmy (L : Cert.Lay) : toI (Cert.bmy L) = Phase.bmy (toLay L) := by
  unfold Cert.bmy Phase.bmy; simp
@[simp] lemma toI_bpx (L : Cert.Lay) : toI (Cert.bpx L) = Phase.bpx (toLay L) := by
  unfold Cert.bpx Phase.bpx; simp
@[simp] lemma toI_bpy (L : Cert.Lay) : toI (Cert.bpy L) = Phase.bpy (toLay L) := by
  unfold Cert.bpy Phase.bpy; simp

lemma basisInit_trans (L : Cert.Lay) :
    Option.map toBasis (Cert.basisInit L) = Phase.basisInitF (toLay L) := by
  unfold Cert.basisInit Phase.basisInitF
  have hx0 : (Cert.bX0 L).l = (Phase.bX0 (toLay L)).l := rfl
  have hy1 : (Cert.bY1 L).l = (Phase.bY1 (toLay L)).l := rfl
  have hD : Cert.D0 = Interval.D0 := rfl
  simp only [hx0, hy1, hD]
  split_ifs <;> simp [toBasis, toLay, toI_bX0, toI_bX1, toI_bX2, toI_bY1, toI_bY2,
      toI_bmx, toI_bmy, toI_bpx, toI_bpy, Option.map, Interval.raw]

@[simp] lemma toI_phaseAB_fst (a b : Cert.Basis) (e : Z) (i j : Nat) :
    toI (Cert.phaseAB a b e i j).1 = (Phase.phaseAB (toBasis a) (toBasis b) e i j).1 := by
  unfold Cert.phaseAB Phase.phaseAB; simp
@[simp] lemma toI_phaseAB_snd (a b : Cert.Basis) (e : Z) (i j : Nat) :
    toI (Cert.phaseAB a b e i j).2 = (Phase.phaseAB (toBasis a) (toBasis b) e i j).2 := by
  unfold Cert.phaseAB Phase.phaseAB; simp

@[simp] lemma toI_phaseZ (x y : Cert.Lay) (H : Cert.I) (i j : Nat) :
    toI (Cert.phaseZ x y H i j) = Phase.phaseZ (toLay x) (toLay y) (toI H) i j := by
  unfold Cert.phaseZ Phase.phaseZ
  simp only [toI_iadd, toI_isub, toI_imul, toI_cI, toI_half, toI_pt, toI_idiv,
    toI_layA, toI_layRv, cert_ab_eq]
  rfl


lemma ite_bind_eq {P : Prop} [Decidable P] {α β : Type} (a b : Option α) (f : α → Option β) :
    (if P then a else b).bind f = if P then a.bind f else b.bind f := by
  by_cases h : P <;> simp [h]

lemma bind_pair_eq {o : Option Cert.I} {o' : Option Interval.I}
    {f : Cert.I → Option (Cert.I × Cert.I)}
    {f' : Interval.I → Option (Interval.I × Interval.I)}
    (ho : Option.map toI o = o')
    (hf : ∀ x, mapP (f x) = f' (toI x)) :
    mapP (o.bind f) = o'.bind f' := by
  cases o with
  | none =>
      have ho0 : o' = none := by simpa using ho.symm
      subst ho0; rfl
  | some x =>
      have ho' : o' = some (toI x) := by simpa using ho.symm
      subst ho'
      simp only [Option.bind_some]
      exact hf x

lemma opt_cut_map {P Q : Prop} [Decidable P] [Decidable Q] (hPQ : P ↔ Q) {c B : Cert.I} :
    Option.map toI (if P then Cert.I.cut c B else some c) =
    (if Q then Interval.cutOpt (toI c) (toI B) else some (toI c)) := by
  by_cases h : P
  · have hQ : Q := hPQ.mp h
    simp [h, hQ, toI_cut]
  · have hQ : ¬ Q := fun hq => h (hPQ.mpr hq)
    simp [h, hQ]

lemma projStep_trans (sgn : Z) (AI BI LI ci si : Cert.I) :
    mapP (Cert.projStep sgn AI BI LI ci si) =
    Phase.projF sgn (toI AI) (toI BI) (toI LI) (toI ci) (toI si) := by
  unfold Cert.projStep Phase.projF
  simp only [mapP, Bind.bind]
  apply bind_pair_eq
  · exact opt_cut_map (P := (Cert.imul (Cert.cI sgn) AI).l > Cert.D0 / 256)
      (Q := (mul (point sgn) (toI AI)).l > thr256) Iff.rfl
  · intro c1
    apply bind_pair_eq
    · exact opt_cut_map (P := (Cert.imul (Cert.cI sgn) AI).r < -(Cert.D0 / 256))
        (Q := (mul (point sgn) (toI AI)).r < -thr256) Iff.rfl
    · intro c2
      apply bind_pair_eq
      · simp only [toI_cut, toI_irt, toI_isub, toI_isq, toI_cI]
      · intro s1
        apply bind_pair_eq
        · exact opt_cut_map (P := BI.l > Cert.D0 / 256) (Q := (toI BI).l > thr256) Iff.rfl
        · intro s2
          apply bind_pair_eq
          · exact opt_cut_map (P := BI.r < -(Cert.D0 / 256)) (Q := (toI BI).r < -thr256) Iff.rfl
          · intro s3
            apply bind_pair_eq
            · simp only [toI_cut, toI_irt, toI_isub, toI_isq, toI_cI]
            · intro c3
              rfl



lemma projPair_trans (x y : Cert.Lay) (H : Cert.I) (a b : Cert.Basis) (e sgn : Z)
    (ij : Nat × Nat) (c s : Cert.I) :
    mapP (Cert.projPair x y H a b e sgn ij c s) =
    Phase.projPair (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) e sgn ij
      (toI c) (toI s) := by
  have hz : (Phase.phaseZ (toLay x) (toLay y) (toI H) ij.1 ij.2).r =
      (Cert.phaseZ x y H ij.1 ij.2).r := by
    rw [← toI_phaseZ x y H ij.1 ij.2]; rfl
  by_cases h : (Cert.phaseZ x y H ij.1 ij.2).r < 0
  · have hp : (Phase.phaseZ (toLay x) (toLay y) (toI H) ij.1 ij.2).r < 0 := by rwa [hz]
    simp [Cert.projPair, Phase.projPair, mapP, h, hp]
  · have hp : ¬ (Phase.phaseZ (toLay x) (toLay y) (toI H) ij.1 ij.2).r < 0 := by rwa [hz]
    simp only [Cert.projPair, Phase.projPair, mapP, if_neg h, if_neg hp]
    rw [← toI_phaseAB_fst a b e ij.1 ij.2, ← toI_phaseAB_snd a b e ij.1 ij.2,
      ← toI_phaseZ x y H ij.1 ij.2]
    exact projStep_trans sgn _ _ _ c s

lemma projPass_trans (x y : Cert.Lay) (H : Cert.I) (a b : Cert.Basis) (e sgn : Z)
    (l : List (Nat × Nat)) (c s : Cert.I) :
    mapP (Cert.projPass x y H a b e sgn l c s) =
    Phase.projPass (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) e sgn l
      (toI c) (toI s) := by
  induction l generalizing c s with
  | nil => rfl
  | cons ij rest ih =>
      unfold Cert.projPass Phase.projPass
      cases hc : Cert.projPair x y H a b e sgn ij c s with
      | none =>
          have hp : Phase.projPair (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b)
              e sgn ij (toI c) (toI s) = none := by
            rw [← projPair_trans x y H a b e sgn ij c s, hc]
            rfl
          simp [hc, hp, mapP]
      | some p =>
          obtain ⟨c1, s1⟩ := p
          have hp : Phase.projPair (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b)
              e sgn ij (toI c) (toI s) = some (toI c1, toI s1) := by
            rw [← projPair_trans x y H a b e sgn ij c s, hc]
            rfl
          simp only [hc, hp, mapP]
          exact ih c1 s1
lemma matrixPair_trans (x y : Cert.Lay) (H : Cert.I) (a b : Cert.Basis) (e : Z)
    (cp sp : Cert.I) (ij : Nat × Nat) :
    Cert.matrixPair x y H a b e cp sp ij =
    Phase.matrixPair (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) e
      (toI cp) (toI sp) ij := by
  unfold Cert.matrixPair Phase.matrixPair
  simp only [← toI_phaseAB_fst, ← toI_phaseAB_snd, ← toI_layRv, ← toI_layA]
  simp only [← toI_imul, ← toI_iadd, ← toI_isub, ← toI_idiv, ← toI_cI, ← toI_half]
  simp only [cert_ma_eq]
  rfl

lemma matrixPass_trans (x y : Cert.Lay) (H : Cert.I) (a b : Cert.Basis) (e : Z)
    (cp sp : Cert.I) (l : List (Nat × Nat)) :
    Cert.matrixPass x y H a b e cp sp l =
    Phase.matrixPass (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) e
      (toI cp) (toI sp) l := by
  induction l with
  | nil => rfl
  | cons ij rest ih =>
      unfold Cert.matrixPass Phase.matrixPass
      rw [matrixPair_trans x y H a b e cp sp ij]
      by_cases h : Phase.matrixPair (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b)
          e (toI cp) (toI sp) ij
      · simp [h, ih]
      · simp [h]


@[simp] lemma toI_cpI (sgn k : Z) (C : Cert.I) :
    toI (Cert.cpI sgn k C) = Phase.cpI sgn k (toI C) := by
  unfold Cert.cpI Phase.cpI; simp
@[simp] lemma toI_spI (k : Z) (S : Cert.I) :
    toI (Cert.spI k S) = Phase.spI k (toI S) := by
  unfold Cert.spI Phase.spI; simp
@[simp] lemma toI_rhoZero1 (a b : Cert.Basis) (e sgn k : Z) (C S : Cert.I) :
    toI (Cert.rhoZero1 a b e sgn k C S) =
    Phase.rhoZero1 (toBasis a) (toBasis b) e sgn k (toI C) (toI S) := by
  unfold Cert.rhoZero1 Phase.rhoZero1; simp
@[simp] lemma toI_rhoZero2 (a b : Cert.Basis) (e sgn k : Z) (C S : Cert.I) :
    toI (Cert.rhoZero2 a b e sgn k C S) =
    Phase.rhoZero2 (toBasis a) (toBasis b) e sgn k (toI C) (toI S) := by
  unfold Cert.rhoZero2 Phase.rhoZero2; simp
@[simp] lemma toI_crossXX (a : Cert.Basis) (ii jj : Z) :
    toI (Cert.crossXX a ii jj) = Phase.crossXX (toBasis a) ii jj := by
  unfold Cert.crossXX Phase.crossXX; simp
@[simp] lemma toI_crossYY (a : Cert.Basis) (ii jj : Z) :
    toI (Cert.crossYY a ii jj) = Phase.crossYY (toBasis a) ii jj := by
  unfold Cert.crossYY Phase.crossYY; simp
@[simp] lemma toI_crossZ (x : Cert.Lay) (H : Cert.I) (ii jj : Z) :
    toI (Cert.crossZ x H ii jj) = Phase.crossZ (toLay x) (toI H) ii jj := by
  unfold Cert.crossZ Phase.crossZ; simp
@[simp] lemma toI_crossA (x y : Cert.Lay) (H : Cert.I) (a b : Cert.Basis) (e : Z)
    (ii jj rr tt : Z) :
    toI (Cert.crossA x y H a b e ii jj rr tt) =
    Phase.crossA (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) e ii jj rr tt := by
  unfold Cert.crossA Phase.crossA; simp
@[simp] lemma toI_crossB (x y : Cert.Lay) (H : Cert.I) (a b : Cert.Basis) (e : Z)
    (ii jj rr tt : Z) :
    toI (Cert.crossB x y H a b e ii jj rr tt) =
    Phase.crossB (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) e ii jj rr tt := by
  unfold Cert.crossB Phase.crossB; simp
@[simp] lemma toI_crossU1 (x y : Cert.Lay) (H : Cert.I) (ii jj rr tt : Z) :
    toI (Cert.crossU1 x y H ii jj rr tt) =
    Phase.crossU1 (toLay x) (toLay y) (toI H) ii jj rr tt := by
  unfold Cert.crossU1 Phase.crossU1; simp
@[simp] lemma toI_crossU2 (x y : Cert.Lay) (H : Cert.I) (ii jj rr tt : Z) :
    toI (Cert.crossU2 x y H ii jj rr tt) =
    Phase.crossU2 (toLay x) (toLay y) (toI H) ii jj rr tt := by
  unfold Cert.crossU2 Phase.crossU2; simp


lemma I_eq {A B : Interval.I} (hl : A.l = B.l) (hr : A.r = B.r) : A = B := by
  cases A; cases B; simp_all
lemma toI_eq_l {A : Cert.I} {A' : Interval.I} (h : toI A = A') : A.l = A'.l := by
  simpa [toI] using congrArg Interval.I.l h
lemma toI_eq_r {A : Cert.I} {A' : Interval.I} (h : toI A = A') : A.r = A'.r := by
  simpa [toI] using congrArg Interval.I.r h

abbrev certC' := Cert.certC'

def phaseC' (A B U CI SI : Interval.I) : Interval.I :=
  let v := sub U (mul B SI)
  if A.l > 0 then ⟨CI.l, min CI.r (div v A).r⟩
  else ⟨max CI.l (div (neg v) (neg A)).l, CI.r⟩

lemma toI_certC' {A B U CI SI : Cert.I} {A' B' U' CI' SI' : Interval.I}
    (hA : toI A = A') (hB : toI B = B') (hU : toI U = U')
    (hCI : toI CI = CI') (hSI : toI SI = SI') :
    toI (certC' A B U CI SI) = phaseC' A' B' U' CI' SI' := by
  simp only [certC', Cert.certC', phaseC']
  have hv : toI (Cert.isub U (Cert.imul B SI)) = sub U' (mul B' SI') := by
    simp [hB, hU, hSI]
  have hcond : (A.l > 0) ↔ (A'.l > 0) := by
    have : A.l = A'.l := by rw [← hA]; rfl
    rw [this]
  by_cases h : A.l > 0
  · have h' : A'.l > 0 := hcond.mp h
    simp only [if_pos h, if_pos h', hv, hA]
    apply I_eq
    · have := toI_eq_l hCI; simp [this]
    · have hCIr := toI_eq_r hCI
      have hAr := toI_eq_r hA
      simp [hCIr, hAr, hA, toI_idiv_r, hv]
  · have h' : ¬ A'.l > 0 := fun hh => h (hcond.mpr hh)
    simp only [if_neg h, if_neg h', hv, hA]
    apply I_eq
    · have hCIl := toI_eq_l hCI
      have hAl := toI_eq_l hA
      simp [hCIl, hAl, hA, toI_idiv_l, toI_ineg_l, hv]
    · have := toI_eq_r hCI; simp [this]

lemma certBlock1_trans {A B U CI SI : Cert.I} {A' B' U' CI' SI' : Interval.I}
    (hA : toI A = A') (hB : toI B = B') (hU : toI U = U')
    (hCI : toI CI = CI') (hSI : toI SI = SI') :
    mapP (if A.ma > Cert.D0 / 256 then
        let C' := certC' A B U CI SI
        if C'.r < C'.l then none
        else match Cert.I.cut SI (Cert.irt (Cert.isub (Cert.cI 1) (Cert.isq C'))) with
          | none => none
          | some S1 => some (C', S1)
      else some (CI, SI)) =
    (if A'.ma > thr256 then
        let C' := phaseC' A' B' U' CI' SI'
        if C'.r < C'.l then none
        else match cutOpt SI' (rt (sub (point 1) (sq C'))) with
          | none => none
          | some S1 => some (C', S1)
      else some (CI', SI')) := by
  have hma : A.ma = A'.ma := by
    rw [cert_ma_eq, hA]
  have hD0 : Cert.D0 / 256 = thr256 := by unfold thr256 Cert.D0 Interval.D0; rfl
  have hcond : (A.ma > Cert.D0 / 256) ↔ (A'.ma > thr256) := by
    rw [hma, hD0]
  by_cases h : A.ma > Cert.D0 / 256
  · have h' : A'.ma > thr256 := hcond.mp h
    simp only [if_pos h, if_pos h', mapP]
    set C' := certC' A B U CI SI
    set C'p := phaseC' A' B' U' CI' SI'
    have hC : toI C' = C'p := toI_certC' hA hB hU hCI hSI
    have hcl : C'.l = C'p.l := by simpa [toI] using congrArg Interval.I.l hC
    have hcr : C'.r = C'p.r := by simpa [toI] using congrArg Interval.I.r hC
    by_cases hlt : C'.r < C'.l
    · have hlt' : C'p.r < C'p.l := by simpa [hcr, hcl] using hlt
      simp [hlt, hlt']
    · have hlt' : ¬ C'p.r < C'p.l := by simpa [hcr, hcl] using hlt
      simp only [if_neg hlt, if_neg hlt']
      have hcut : Option.map toI (Cert.I.cut SI (Cert.irt (Cert.isub (Cert.cI 1) (Cert.isq C')))) =
          cutOpt SI' (rt (sub (point 1) (sq C'p))) := by
        have hirt : toI (Cert.irt (Cert.isub (Cert.cI 1) (Cert.isq C'))) =
            rt (sub (point 1) (sq C'p)) := by
          simp [hC]
        have h0 := toI_cut SI (Cert.irt (Cert.isub (Cert.cI 1) (Cert.isq C')))
        rw [hirt, hSI] at h0
        exact h0
      rw [← hcut]
      cases hc : Cert.I.cut SI (Cert.irt (Cert.isub (Cert.cI 1) (Cert.isq C'))) with
      | none => rfl
      | some Sc => simp [mapP, hC]
  · have h' : ¬ A'.ma > thr256 := fun hh => h (hcond.mpr hh)
    simp only [if_neg h, if_neg h', mapP]
    have hc2 : ¬ (Cert.D0 / 256 < (toI A).ma) := by
      have : (toI A).ma = A.ma := rfl
      rw [this]; exact h
    simp only [Option.map_some]
    rw [hCI, hSI]

abbrev certS' := Cert.certS'

def phaseS' (A B U C1 S1 : Interval.I) : Interval.I :=
  let v := sub U (mul A C1)
  if B.l > 0 then ⟨S1.l, min S1.r (div v B).r⟩
  else ⟨max S1.l (div (neg v) (neg B)).l, S1.r⟩

lemma toI_certS' {A B U C1 S1 : Cert.I} {A' B' U' C1' S1' : Interval.I}
    (hA : toI A = A') (hB : toI B = B') (hU : toI U = U')
    (hC1 : toI C1 = C1') (hS1 : toI S1 = S1') :
    toI (certS' A B U C1 S1) = phaseS' A' B' U' C1' S1' := by
  simp only [certS', Cert.certS', phaseS']
  have hv : toI (Cert.isub U (Cert.imul A C1)) = sub U' (mul A' C1') := by
    simp [hA, hU, hC1]
  have hcond : (B.l > 0) ↔ (B'.l > 0) := by
    have : B.l = B'.l := by rw [← hB]; rfl
    rw [this]
  by_cases h : B.l > 0
  · have h' : B'.l > 0 := hcond.mp h
    simp only [if_pos h, if_pos h', hv, hB]
    apply I_eq
    · have hS1l := toI_eq_l hS1; simp [hS1l]
    · have hS1r := toI_eq_r hS1
      have hBr := toI_eq_r hB
      simp [hS1r, hBr, hB, toI_idiv_r, hv]
  · have h' : ¬ B'.l > 0 := fun hh => h (hcond.mpr hh)
    simp only [if_neg h, if_neg h', hv, hB]
    apply I_eq
    · have hS1l := toI_eq_l hS1
      have hBl := toI_eq_l hB
      simp [hS1l, hBl, toI_idiv_l, toI_ineg_l, hB, hv]
    · have hS1r := toI_eq_r hS1; simp [hS1r]

def certBlock2 (A B U C1 S1 : Cert.I) : Option (Cert.I × Cert.I) :=
  if B.ma > Cert.D0 / 256 then
    let S' := certS' A B U C1 S1
    if S'.r < S'.l then none
    else match Cert.I.cut C1 (Cert.irt (Cert.isub (Cert.cI 1) (Cert.isq S'))) with
      | none => none
      | some C2 => some (C2, S')
  else some (C1, S1)

def phaseBlock2 (A B U C1 S1 : Interval.I) : Option (Interval.I × Interval.I) :=
  if B.ma > thr256 then
    let S' := phaseS' A B U C1 S1
    if S'.r < S'.l then none
    else match cutOpt C1 (rt (sub (point 1) (sq S'))) with
      | none => none
      | some C2 => some (C2, S')
  else some (C1, S1)

lemma certBlock2_trans {A B U C1 S1 : Cert.I} {A' B' U' C1' S1' : Interval.I}
    (hA : toI A = A') (hB : toI B = B') (hU : toI U = U')
    (hC1 : toI C1 = C1') (hS1 : toI S1 = S1') :
    mapP (certBlock2 A B U C1 S1) = phaseBlock2 A' B' U' C1' S1' := by
  unfold certBlock2 phaseBlock2
  have hma : B.ma = B'.ma := by rw [cert_ma_eq, hB]
  have hD0 : Cert.D0 / 256 = thr256 := by unfold thr256 Cert.D0 Interval.D0; rfl
  have hcond : (B.ma > Cert.D0 / 256) ↔ (B'.ma > thr256) := by rw [hma, hD0]
  by_cases h : B.ma > Cert.D0 / 256
  · have h' : B'.ma > thr256 := hcond.mp h
    simp only [if_pos h, if_pos h']
    set S' := certS' A B U C1 S1
    set S'p := phaseS' A' B' U' C1' S1'
    have hS : toI S' = S'p := toI_certS' hA hB hU hC1 hS1
    have hsl : S'.l = S'p.l := by simpa [toI] using congrArg Interval.I.l hS
    have hsr : S'.r = S'p.r := by simpa [toI] using congrArg Interval.I.r hS
    by_cases hlt : S'.r < S'.l
    · have hlt' : S'p.r < S'p.l := by simpa [hsr, hsl] using hlt
      simp [hlt, hlt', mapP]
    · have hlt' : ¬ S'p.r < S'p.l := by simpa [hsr, hsl] using hlt
      simp only [if_neg hlt, if_neg hlt', mapP]
      have hcut : Option.map toI (Cert.I.cut C1 (Cert.irt (Cert.isub (Cert.cI 1) (Cert.isq S')))) =
          cutOpt C1' (rt (sub (point 1) (sq S'p))) := by
        have hirt : toI (Cert.irt (Cert.isub (Cert.cI 1) (Cert.isq S'))) =
            rt (sub (point 1) (sq S'p)) := by
          simp [hS]
        have h0 := toI_cut C1 (Cert.irt (Cert.isub (Cert.cI 1) (Cert.isq S')))
        rw [hirt, hC1] at h0
        exact h0
      rw [← hcut]
      cases hc : Cert.I.cut C1 (Cert.irt (Cert.isub (Cert.cI 1) (Cert.isq S'))) with
      | none => rfl
      | some C2 => simp [mapP, hS]
  · have h' : ¬ B'.ma > thr256 := fun hh => h (hcond.mpr hh)
    simp only [if_neg h, if_neg h', mapP]
    simp only [Option.map_some]
    rw [hC1, hS1]


def phaseBlock1 (A B U CI SI : Interval.I) : Option (Interval.I × Interval.I) :=
  if A.ma > thr256 then
    let C' := phaseC' A B U CI SI
    if C'.r < C'.l then none
    else match cutOpt SI (rt (sub (point 1) (sq C'))) with
      | none => none
      | some S1 => some (C', S1)
  else some (CI, SI)

lemma applyF_eq_blocks (sgn k : Z) (AI BI UI CI SI : Interval.I) :
    Phase.applyF sgn k AI BI UI CI SI =
    let A := mul (point (sgn * k)) AI
    let B := mul (point k) BI
    if (add (mul A CI) (mul B SI)).l > UI.r then none
    else match phaseBlock1 A B UI CI SI with
      | none => none
      | some (C1, S1) => phaseBlock2 A B UI C1 S1 := by
  rfl

lemma applyBlock1C_trans {A B U CI SI : Cert.I} {A' B' U' CI' SI' : Interval.I}
    (hA : toI A = A') (hB : toI B = B') (hU : toI U = U')
    (hCI : toI CI = CI') (hSI : toI SI = SI') :
    mapP (Cert.applyBlock1C A B U CI SI) = phaseBlock1 A' B' U' CI' SI' := by
  unfold Cert.applyBlock1C phaseBlock1
  exact certBlock1_trans (A := A) (B := B) (U := U) (CI := CI) (SI := SI)
    (A' := A') (B' := B') (U' := U') (CI' := CI') (SI' := SI')
    hA hB hU hCI hSI

lemma applyBlock2C_trans {A B U C1 S1 : Cert.I} {A' B' U' C1' S1' : Interval.I}
    (hA : toI A = A') (hB : toI B = B') (hU : toI U = U')
    (hC1 : toI C1 = C1') (hS1 : toI S1 = S1') :
    mapP (Cert.applyBlock2C A B U C1 S1) = phaseBlock2 A' B' U' C1' S1' := by
  unfold Cert.applyBlock2C phaseBlock2
  exact certBlock2_trans (A := A) (B := B) (U := U) (C1 := C1) (S1 := S1)
    (A' := A') (B' := B') (U' := U') (C1' := C1') (S1' := S1')
    hA hB hU hC1 hS1

lemma match_block2_trans (oC : Option (Cert.I × Cert.I)) (A B U : Cert.I)
    (A' B' U' : Interval.I) (hA : toI A = A') (hB : toI B = B') (hU : toI U = U') :
    mapP (match oC with
      | none => none
      | some (C1, S1) => Cert.applyBlock2C A B U C1 S1) =
    match mapP oC with
      | none => none
      | some (C1', S1') => phaseBlock2 A' B' U' C1' S1' := by
  cases oC with
  | none => rfl
  | some p =>
      obtain ⟨C1, S1⟩ := p
      simp only [mapP, Option.map_some]
      exact applyBlock2C_trans hA hB hU rfl rfl

lemma applyStep_trans (sgn k : Z) (AI BI UI CI SI : Cert.I) :
    mapP (Cert.applyStep sgn k AI BI UI CI SI) =
    Phase.applyF sgn k (toI AI) (toI BI) (toI UI) (toI CI) (toI SI) := by
  rw [applyF_eq_blocks]
  unfold Cert.applyStep
  simp only [mapP]
  set A := Cert.imul (Cert.cI (sgn * k)) AI
  set B := Cert.imul (Cert.cI k) BI
  set A' := mul (point (sgn * k)) (toI AI)
  set B' := mul (point k) (toI BI)
  set UI' := toI UI
  set CI' := toI CI
  set SI' := toI SI
  have hA : toI A = A' := by simp [A, A']
  have hB : toI B = B' := by simp [B, B']
  have hUI : toI UI = UI' := rfl
  have hCI : toI CI = CI' := rfl
  have hSI : toI SI = SI' := rfl
  have hUIr : UI'.r = UI.r := rfl
  simp only [toI_iadd_l, toI_imul_l, toI_imul, hA, hB, hCI, hSI, hUIr]
  by_cases h : (add (mul A' CI') (mul B' SI')).l > UI.r
  · simp [h]
  · simp only [if_neg h]
    have hb1 := applyBlock1C_trans hA hB hUI hCI hSI
    rw [← hb1]
    exact match_block2_trans _ A B UI A' B' UI' hA hB hUI


lemma crossOne_trans (x y : Cert.Lay) (H : Cert.I) (a b : Cert.Basis) (e sgn k : Z)
    (C S : Cert.I) (task : Z × Z × Z × Z) :
    mapP (Cert.crossOne x y H a b e sgn k C S task) =
    Phase.crossOne (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) e sgn k
      (toI C) (toI S) task := by
  unfold Cert.crossOne Phase.crossOne
  simp only [toI_crossA, toI_crossB, toI_crossU1, toI_crossU2]
  cases h1 : Cert.applyStep sgn k (Cert.crossA x y H a b e task.1 task.2.1 task.2.2.1 task.2.2.2)
      (Cert.crossB x y H a b e task.1 task.2.1 task.2.2.1 task.2.2.2)
      (Cert.crossU1 x y H task.1 task.2.1 task.2.2.1 task.2.2.2) C S with
  | none =>
      have hp : Phase.applyF sgn k
          (crossA (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) e task.1 task.2.1 task.2.2.1 task.2.2.2)
          (crossB (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) e task.1 task.2.1 task.2.2.1 task.2.2.2)
          (crossU1 (toLay x) (toLay y) (toI H) task.1 task.2.1 task.2.2.1 task.2.2.2)
          (toI C) (toI S) = none := by
        have h := applyStep_trans sgn k
          (Cert.crossA x y H a b e task.1 task.2.1 task.2.2.1 task.2.2.2)
          (Cert.crossB x y H a b e task.1 task.2.1 task.2.2.1 task.2.2.2)
          (Cert.crossU1 x y H task.1 task.2.1 task.2.2.1 task.2.2.2) C S
        simp only [toI_crossA, toI_crossB, toI_crossU1] at h
        rw [← h, h1]; rfl
      rw [hp]
      rfl
  | some p =>
      obtain ⟨C1, S1⟩ := p
      have hp : Phase.applyF sgn k
          (crossA (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) e task.1 task.2.1 task.2.2.1 task.2.2.2)
          (crossB (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) e task.1 task.2.1 task.2.2.1 task.2.2.2)
          (crossU1 (toLay x) (toLay y) (toI H) task.1 task.2.1 task.2.2.1 task.2.2.2)
          (toI C) (toI S) = some (toI C1, toI S1) := by
        have h := applyStep_trans sgn k
          (Cert.crossA x y H a b e task.1 task.2.1 task.2.2.1 task.2.2.2)
          (Cert.crossB x y H a b e task.1 task.2.1 task.2.2.1 task.2.2.2)
          (Cert.crossU1 x y H task.1 task.2.1 task.2.2.1 task.2.2.2) C S
        simp only [toI_crossA, toI_crossB, toI_crossU1] at h
        rw [← h, h1]; rfl
      rw [hp]
      dsimp only
      have h2 := applyStep_trans sgn k
        (Cert.ineg (Cert.crossA x y H a b e task.1 task.2.1 task.2.2.1 task.2.2.2))
        (Cert.ineg (Cert.crossB x y H a b e task.1 task.2.1 task.2.2.1 task.2.2.2))
        (Cert.crossU2 x y H task.1 task.2.1 task.2.2.1 task.2.2.2) C1 S1
      simpa [toI_ineg, toI_crossA, toI_crossB, toI_crossU2] using h2

lemma crossPass_trans (x y : Cert.Lay) (H : Cert.I) (a b : Cert.Basis) (e sgn k : Z)
    (l : List (Z × Z × Z × Z)) (C S : Cert.I) :
    mapP (Cert.crossPass x y H a b e sgn k l C S) =
    Phase.crossPass (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) e sgn k l
      (toI C) (toI S) := by
  induction l generalizing C S with
  | nil => rfl
  | cons task rest ih =>
      change mapP (match Cert.crossOne x y H a b e sgn k C S task with
        | none => none
        | some (C', S') => Cert.crossPass x y H a b e sgn k rest C' S') =
        match Phase.crossOne (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b)
          e sgn k (toI C) (toI S) task with
        | none => none
        | some (C', S') => Phase.crossPass (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b)
          e sgn k rest C' S'
      cases hc : Cert.crossOne x y H a b e sgn k C S task with
      | none =>
          have hp : Phase.crossOne (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b)
              e sgn k (toI C) (toI S) task = none := by
            rw [← crossOne_trans x y H a b e sgn k C S task, hc]
            rfl
          rw [hp]
          rfl
      | some p =>
          obtain ⟨C1, S1⟩ := p
          have hp : Phase.crossOne (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b)
              e sgn k (toI C) (toI S) task = some (toI C1, toI S1) := by
            rw [← crossOne_trans x y H a b e sgn k C S task, hc]
            rfl
          rw [hp]
          dsimp only [mapP]
          exact ih C1 S1


open Sphere.Work.M341.Far
open Sphere.Work.M341.Far.Cert
open Sphere.Work.M341.Far.Phase
open Sphere.Work.M341.Far.Interval

@[simp] lemma toI_zero_bool (A : Cert.I) : Cert.I.zero A = Interval.containsZero (toI A) := rfl

lemma phaseK_trans (x y : Cert.Lay) (H : Cert.I) (a b : Cert.Basis) (e sgn k : Z) (c s : Cert.I) :
    Cert.phaseK x y H a b e sgn k c s =
    Phase.phaseK (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) e sgn k
      (toI c) (toI s) := by
  have hpair4 : Cert.pair4 = Phase.pair4 := rfl
  have htasks : Cert.crossTasks = Phase.crossTasks := rfl
  unfold Cert.phaseK Phase.phaseK
  simp only [← hpair4, ← htasks]
  have hmat : Cert.matrixPass x y H a b e (Cert.cpI sgn k c) (Cert.spI k s) Cert.pair4 =
      Phase.matrixPass (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) e
        (Phase.cpI sgn k (toI c)) (Phase.spI k (toI s)) Cert.pair4 := by
    simpa [toI_cpI, toI_spI] using
      matrixPass_trans x y H a b e (Cert.cpI sgn k c) (Cert.spI k s) Cert.pair4
  have hcr := crossPass_trans x y H a b e sgn k Cert.crossTasks c s
  cases hc : Cert.crossPass x y H a b e sgn k Cert.crossTasks c s with
  | none =>
      have hp : Phase.crossPass (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b)
          e sgn k Cert.crossTasks (toI c) (toI s) = none := by
        rw [← hcr, hc]; rfl
      simp [hc, hp, hmat, toI_rhoZero1, toI_rhoZero2, toI_zero_bool, Interval.I.zero]
  | some p =>
      have hp : Phase.crossPass (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b)
          e sgn k Cert.crossTasks (toI c) (toI s) = some (toI p.1, toI p.2) := by
        rw [← hcr, hc]; rfl
      simp [hc, hp, hmat, toI_rhoZero1, toI_rhoZero2, toI_zero_bool, Interval.I.zero]

lemma phaseKs_trans (x y : Cert.Lay) (H : Cert.I) (a b : Cert.Basis) (e sgn : Z)
    (l : List Z) (c s : Cert.I) :
    Cert.phaseKs x y H a b e sgn c s l =
    Phase.phaseKs (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) e sgn
      (toI c) (toI s) l := by
  induction l generalizing c s with
  | nil => rfl
  | cons k rest ih =>
      simp only [Cert.phaseKs, Phase.phaseKs]
      rw [phaseK_trans x y H a b e sgn k c s]
      by_cases h : Phase.phaseK (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b)
          e sgn k (toI c) (toI s)
      · simp [h]
      · simp [h, ih c s]


open Sphere.Work.M341.Far
open Sphere.Work.M341.Far.Cert
open Sphere.Work.M341.Far.Phase
open Sphere.Work.M341.Far.Interval

@[simp] lemma toI_bodyCr (x y : Cert.Lay) (H : Cert.I) :
    toI (Cert.bodyCr x y H) = Phase.bodyCr (toLay x) (toLay y) (toI H) := by
  unfold Cert.bodyCr Phase.bodyCr
  simp only [toI_isub, toI_imul, toI_cI, toI_half, toI_iadd, toLay_U]

@[simp] lemma toI_bodyZ (x y : Cert.Lay) (H : Cert.I) :
    toI (Cert.bodyZ x y H) = Phase.bodyZ (toLay x) (toLay y) (toI H) := by
  unfold Cert.bodyZ Phase.bodyZ
  simp only [toI_iadd, toI_bodyCr, toI_pt, toI_idiv, toI_imul, toLay_b, cert_ab_eq]
  rfl

@[simp] lemma toI_bodyCm (x y : Cert.Lay) (H : Cert.I) (a b : Cert.Basis) :
    toI (Cert.bodyCm x y H a b) =
    Phase.bodyCm (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) := by
  unfold Cert.bodyCm Phase.bodyCm
  simp only [toI_idiv, toI_bodyZ, toI_imul, toBasis_X0]

lemma phaseSign_trans (x y : Cert.Lay) (H : Cert.I) (a b : Cert.Basis) (e sgn : Z) (cmr : Z) :
    Cert.phaseSign x y H a b e sgn cmr =
    Phase.phaseSign (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) e sgn cmr := by
  unfold Cert.phaseSign Phase.phaseSign
  simp only [toBasis_mx, toBasis_my]
  set c0C : Cert.I := ⟨0, cmr⟩
  have hc0 : toI c0C = raw 0 cmr := rfl
  have hs0 : toI (Cert.irt (Cert.isub (Cert.cI 1) (Cert.isq c0C))) =
      rt (sub (point 1) (sq (raw 0 cmr))) := by
    rw [toI_irt, toI_isub, toI_cI, toI_isq, hc0]
  have h1 := projStep_trans sgn (Cert.iadd a.mx b.mx)
      (Cert.isub a.my (Cert.imul (Cert.cI e) b.my)) (Cert.cI 0) c0C
      (Cert.irt (Cert.isub (Cert.cI 1) (Cert.isq c0C)))
  simp only [toI_iadd, toBasis_mx, toI_isub, toI_imul, toI_cI, toBasis_my, hc0, hs0] at h1
  cases h : Cert.projStep sgn (Cert.iadd a.mx b.mx)
      (Cert.isub a.my (Cert.imul (Cert.cI e) b.my)) (Cert.cI 0) c0C
      (Cert.irt (Cert.isub (Cert.cI 1) (Cert.isq c0C))) with
  | none =>
      have hp : Phase.projF sgn (add (toI a.mx) (toI b.mx))
          (sub (toI a.my) (mul (point e) (toI b.my))) (point 0) (raw 0 cmr)
          (rt (sub (point 1) (sq (raw 0 cmr)))) = none := by
        rw [← h1, h]; rfl
      simp [h, hp]
  | some p =>
      obtain ⟨c1, s1⟩ := p
      have hp : Phase.projF sgn (add (toI a.mx) (toI b.mx))
          (sub (toI a.my) (mul (point e) (toI b.my))) (point 0) (raw 0 cmr)
          (rt (sub (point 1) (sq (raw 0 cmr)))) = some (toI c1, toI s1) := by
        rw [← h1, h]; rfl
      have h2 := projStep_trans sgn
          (Cert.iadd a.my (Cert.imul (Cert.cI e) b.my))
          (Cert.isub b.mx a.mx) (Cert.cI 0) c1 s1
      simp only [toI_iadd, toI_imul, toI_cI, toBasis_my, toBasis_mx, toI_isub] at h2
      cases h2' : Cert.projStep sgn (Cert.iadd a.my (Cert.imul (Cert.cI e) b.my))
          (Cert.isub b.mx a.mx) (Cert.cI 0) c1 s1 with
      | none =>
          have hp2 : Phase.projF sgn (add (toI a.my) (mul (point e) (toI b.my)))
              (sub (toI b.mx) (toI a.mx)) (point 0) (toI c1) (toI s1) = none := by
            rw [← h2, h2']; rfl
          simp [h, hp, h2', hp2]
      | some q =>
          obtain ⟨c2, s2⟩ := q
          have hp2 : Phase.projF sgn (add (toI a.my) (mul (point e) (toI b.my)))
              (sub (toI b.mx) (toI a.mx)) (point 0) (toI c1) (toI s1) =
              some (toI c2, toI s2) := by
            rw [← h2, h2']; rfl
          have h3 := projPass_trans x y H a b e sgn Cert.pair3 c2 s2
          have h3p : mapP (Cert.projPass x y H a b e sgn Cert.pair3 c2 s2) =
              Phase.projPass (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b)
                e sgn Phase.pair3 (toI c2) (toI s2) := h3
          cases h3' : Cert.projPass x y H a b e sgn Cert.pair3 c2 s2 with
          | none =>
              have hp3 : Phase.projPass (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b)
                  e sgn Phase.pair3 (toI c2) (toI s2) = none := by
                rw [← h3p, h3']; rfl
              simp [h, hp, h2', hp2, h3', hp3]
          | some r =>
              obtain ⟨c3, s3⟩ := r
              have hp3 : Phase.projPass (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b)
                  e sgn Phase.pair3 (toI c2) (toI s2) = some (toI c3, toI s3) := by
                rw [← h3p, h3']; rfl
              have hsk : Cert.signKs = Phase.signKs := rfl
              simp [h, hp, h2', hp2, h3', hp3, phaseKs_trans, hsk]

lemma phaseSigns_trans (x y : Cert.Lay) (H : Cert.I) (a b : Cert.Basis) (e : Z)
    (cmr : Z) (l : List Z) :
    Cert.phaseSigns x y H a b e cmr l =
    Phase.phaseSigns (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) e cmr l := by
  induction l with
  | nil => rfl
  | cons sgn rest ih =>
      simp only [Cert.phaseSigns, Phase.phaseSigns]
      rw [phaseSign_trans x y H a b e sgn cmr]
      by_cases h : Phase.phaseSign (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) e sgn cmr
      · simp [h]
      · simp [h, ih]

lemma phaseEs_trans (x y : Cert.Lay) (H : Cert.I) (a b : Cert.Basis) (cmr : Z)
    (l : List Z) :
    Cert.phaseEs x y H a b cmr l =
    Phase.phaseEs (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) cmr l := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
      simp only [Cert.phaseEs, Phase.phaseEs]
      have hss : Cert.signSs = Phase.signSs := rfl
      rw [← hss, phaseSigns_trans x y H a b e cmr Cert.signSs]
      by_cases h : Phase.phaseSigns (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) e cmr Cert.signSs
      · simp [h]
      · simp [h, ih]

lemma phaseBody_trans (x y : Cert.Lay) (H : Cert.I) (a b : Cert.Basis) :
    Cert.phaseBody x y H a b =
    Phase.phaseBody (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) := by
  unfold Cert.phaseBody Phase.phaseBody
  have hCr := toI_bodyCr x y H
  have hCm := toI_bodyCm x y H a b
  have hr1 : (Phase.bodyCr (toLay x) (toLay y) (toI H)).r = (Cert.bodyCr x y H).r := by
    rw [← hCr]; rfl
  have hr2 : (Phase.bodyCm (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b)).r =
      (Cert.bodyCm x y H a b).r := by
    rw [← hCm]; rfl
  by_cases h1 : (Cert.bodyCr x y H).r < 0
  · simp [h1, hr1]
  · have h1' : ¬ (Phase.bodyCr (toLay x) (toLay y) (toI H)).r < 0 := by rwa [hr1]
    simp only [if_neg h1, if_neg h1']
    by_cases h2 : (Cert.bodyCm x y H a b).r < 0
    · simp [h2, hr2]
    · have h2' : ¬ (Phase.bodyCm (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b)).r < 0 := by
        rwa [hr2]
      simp only [if_neg h2, if_neg h2']
      have hmin : min (Cert.bodyCm x y H a b).r Cert.D0 =
          min (Phase.bodyCm (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b)).r Interval.D0 := by
        rw [hr2]; rfl
      have hes := phaseEs_trans x y H a b
        (min (Cert.bodyCm x y H a b).r Cert.D0) Cert.signEs
      have hse : Cert.signEs = Phase.signEs := rfl
      rw [← hse, hes]
      congr 1

lemma phaseCheck_trans (x y : Cert.Lay) (H : Cert.I) :
    Cert.phaseCheck x y H = Phase.phaseF (toLay x) (toLay y) (toI H) := by
  unfold Cert.phaseCheck Phase.phaseF
  have hx := basisInit_trans x
  have hy := basisInit_trans y
  cases h1 : Cert.basisInit x with
  | none =>
      have hx' : Phase.basisInitF (toLay x) = none := by rw [← hx, h1]; rfl
      cases h2 : Cert.basisInit y with
      | none =>
          have hy' : Phase.basisInitF (toLay y) = none := by rw [← hy, h2]; rfl
          simp [h1, h2, hx', hy']
      | some b =>
          have hy' : Phase.basisInitF (toLay y) = some (toBasis b) := by rw [← hy, h2]; rfl
          simp [h1, h2, hx', hy']
  | some a =>
      have hx' : Phase.basisInitF (toLay x) = some (toBasis a) := by rw [← hx, h1]; rfl
      cases h2 : Cert.basisInit y with
      | none =>
          have hy' : Phase.basisInitF (toLay y) = none := by rw [← hy, h2]; rfl
          simp [h1, h2, hx', hy']
      | some b =>
          have hy' : Phase.basisInitF (toLay y) = some (toBasis b) := by rw [← hy, h2]; rfl
          simp [h1, h2, hx', hy', phaseBody_trans x y H a b]


end Sphere.Work.M341.Far.CertBridge
