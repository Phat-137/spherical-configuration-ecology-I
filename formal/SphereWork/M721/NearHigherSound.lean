import SphereWork.M721.NearHigherCertA
import SphereWork.M721.NearHigherCertB
import SphereWork.M721.NearQ1Sound
import SphereWork.M721.PreparedSound
import SphereWork.M721.TableSourcesSound
import SphereWork.M721.SpecialRowsSound
import SphereWork.M721.RadialPacketSound
import SphereWork.M721.LowerPacketSound
import SphereWork.M721.TailPacketBounds
import SphereWork.M721.ActualTailSigns
import SphereWork.M721.ActualForceMatrix

/-! Soundness of `TickForce.nearHigherOk` for all 20 near-region roots
(`TickForce.allNearHigherOk`), proving `0 ≤ edgePowerD Q V n` for all `n ≥ 2`
with the exact same real compensation matrices `D.Pmat, D.Nmat, D.Bmat` used
by `near_Q1_positive`. -/
noncomputable section
namespace Sphere.Proofs.M721Work.TickForce
open Sphere.Tasks

private lemma pairState_abs (t w : ℝ) (n : ℕ) : pairState t |w| n = pairState t w n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pairState, ih, sq_abs]

private lemma pairS_abs (t w : ℝ) (n : ℕ) : pairS t |w| n = pairS t w n := by
  simp [pairS, pairState_abs]

private lemma pairL_abs (t w : ℝ) (n : ℕ) : pairL t |w| n = pairL t w n := by
  simp [pairL, pairState_abs]

private lemma pair_w_L_le_S {t w : ℝ} (ht : 0 ≤ t) (hw : 0 ≤ w) (hwt : w ≤ t) (n : ℕ) :
    w * pairL t w n ≤ pairS t w n := by
  induction n with
  | zero => simp [pairS, pairL, pairState]
  | succ n ih =>
    have hnn := pair_nonnegative w ht n
    rw [pairS_succ, pairL_succ]
    have hdiff := mul_nonneg (sub_nonneg.mpr hwt) (sub_nonneg.mpr ih)
    linarith only [hdiff]

private lemma matrix_nonneg_of_strict {F : Six} {M : Mat6}
    (hF : strictlyPos F = true) (hM : M.EnclosedBy (asMat F)) (X W D : ℝ) :
    0 ≤ M.eval X W D := by
  by_cases hn : X = 0 ∧ W = 0 ∧ D = 0
  · obtain ⟨hx, hw, hd⟩ := hn; subst hx hw hd; simp [Mat6.eval, quad3]
  · exact (strict_matrix_sound hF hM (by tauto)).le

private lemma mag_exact (A : I) :
    (mag A).encloses (Dyadic.tickValue A.magnitude) :=
  Dyadic.exactTick_sound A.magnitude

private lemma mag_le {A : I} {x : ℝ} (h : A.encloses x) :
    |x| ≤ Dyadic.tickValue A.magnitude := by
  have h1 : |Dyadic.scale * x| ≤ (A.magnitude : ℝ) := by
    apply abs_le.mpr
    have hl : -(A.magnitude : ℝ) ≤ (A.lo : ℝ) := by
      have : -A.magnitude ≤ A.lo := by unfold Dyadic.magnitude; omega
      exact_mod_cast this
    have hr : (A.hi : ℝ) ≤ (A.magnitude : ℝ) := by
      have : A.hi ≤ A.magnitude := by unfold Dyadic.magnitude; omega
      exact_mod_cast this
    exact ⟨hl.trans h.1, h.2.trans hr⟩
  rw [abs_mul, abs_of_pos Dyadic.scale_pos] at h1
  unfold Dyadic.tickValue
  exact (le_div_iff₀ Dyadic.scale_pos).mpr (by linarith)

private lemma sin_sub_abs_le (a b : ℝ) : |Real.sin (a - b)| ≤ |Real.sin a| + |Real.sin b| := by
  rw [Real.sin_sub]
  calc |Real.sin a * Real.cos b - Real.cos a * Real.sin b|
      ≤ |Real.sin a * Real.cos b| + |Real.cos a * Real.sin b| := abs_sub _ _
    _ = |Real.sin a| * |Real.cos b| + |Real.cos a| * |Real.sin b| := by rw [abs_mul, abs_mul]
    _ ≤ |Real.sin a| * 1 + 1 * |Real.sin b| := add_le_add
        (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one b) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one a) (abs_nonneg _))
    _ = |Real.sin a| + |Real.sin b| := by ring

private lemma cosB_eq_some {s c : I} (h : cosB s = some c) :
    c = ((1 : I) - sq s).sqrtInterval := by
  unfold cosB root at h
  split_ifs at h
  exact (Option.some.inj h).symm

private lemma posDiv_eq_some {a b c : I} (h : posDiv a b = some c) :
    c = Dyadic.div a b := by
  unfold posDiv at h
  split_ifs at h
  exact (Option.some.inj h).symm

private lemma prepare_fields {S : BoxSeed} {O : Prepared} (h : prepare S = some O) :
    O.S = S ∧
    O.cx = ((1 : I) - sq (sym S.ax)).sqrtInterval ∧
    O.cy = ((1 : I) - sq (sym S.ay)).sqrtInterval ∧
    O.cz = ((1 : I) - sq (sym S.az)).sqrtInterval := by
  unfold prepare at h
  dsimp only [Bind.bind, Option.bind, Pure.pure] at h
  cases hA : cosB S.a with | none => simp [hA] at h | some A =>
  cases hB : cosB S.b with | none => simp [hA, hB] at h | some B =>
  cases hU : cosB S.u with | none => simp [hA, hB, hU] at h | some U =>
  cases hV : cosB S.v with | none => simp [hA, hB, hU, hV] at h | some V =>
  cases hcx : cosB (sym S.ax) with | none => simp [hA, hB, hU, hV, hcx] at h | some cx =>
  cases hcy : cosB (sym S.ay) with | none => simp [hA, hB, hU, hV, hcx, hcy] at h | some cy =>
  cases hcz : cosB (sym S.az) with | none => simp [hA, hB, hU, hV, hcx, hcy, hcz] at h | some cz =>
  cases hcd : cosB (sym S.ad) with | none => simp [hA, hB, hU, hV, hcx, hcy, hcz, hcd] at h | some cd =>
  cases hcw : cosB (sym S.aw) with | none => simp [hA, hB, hU, hV, hcx, hcy, hcz, hcd, hcw] at h | some cw =>
  cases hct : cosB (sym (S.ad + S.aw)) with | none => simp [hA, hB, hU, hV, hcx, hcy, hcz, hcd, hcw, hct] at h | some ct =>
  simp only [hA, hB, hU, hV, hcx, hcy, hcz, hcd, hcw, hct, Option.some.injEq] at h
  subst O
  exact ⟨rfl, cosB_eq_some hcx, cosB_eq_some hcy, cosB_eq_some hcz⟩

private lemma forceTables_peel {O : Prepared} {K : Compensation} {B : ForceTables}
    (h : forceTables O K = some B) :
    B.o = O ∧ B.K = K ∧
    B.p = baseTicks O ∧ B.r = ampTicks O ∧ B.cv = cosTicks O ∧ B.sv = sinTicks O ∧
    (∀ i : Fin 6, B.t (liftRow i) = explicitTableBase O i) ∧
    (∀ j : Fin 5, B.t ⟨j.val + 6, by omega⟩ = singleBasesTicks O j) ∧
    (∀ i : Fin 6, B.w2 i = sq (ampTicks O i * sinTicks O i)) ∧
    0 ≤ (B.p 4).lo ∧ 0 ≤ (B.J4 2).lo ∧
    posDiv (O.S.u * O.V) O.U = some B.u1 ∧
    posDiv (O.S.v * O.U) O.V = some B.v1 ∧
    ∃ pc nc : I, posDiv (O.S.v + B.u1) O.cx = some pc ∧
      posDiv (O.S.u + B.v1) O.cy = some nc ∧
      B.J4 = compSum K pc nc 0 := by
  unfold forceTables at h
  dsimp only [Bind.bind, Option.bind, Pure.pure, Alternative.failure, instAlternativeOption] at h
  split_ifs at h with hp4
  cases hu1 : posDiv (O.S.u * O.V) O.U with
  | none => simp [hu1] at h
  | some u1 =>
    cases hv1 : posDiv (O.S.v * O.U) O.V with
    | none => simp [hu1, hv1] at h
    | some v1 =>
      cases hpc : posDiv (O.S.v + u1) O.cx with
      | none => simp [hu1, hv1, hpc] at h
      | some pc =>
        cases hnc : posDiv (O.S.u + v1) O.cy with
        | none => simp [hu1, hv1, hpc, hnc] at h
        | some nc =>
          simp only [hu1, hv1, hpc, hnc] at h
          split_ifs at h with hd4
          simp only [Option.some.injEq] at h
          subst B
          refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, fun _ => rfl, ?_, ?_,
            by simpa using hu1, by simpa using hv1, ⟨pc, nc, hpc, hnc, rfl⟩⟩
          · intro i; fin_cases i <;>
              (simp [explicitTableBase, Dyadic.nonnegativePart, baseTicks, cosTicks, liftRow, max_comm];
               exact ⟨rfl, rfl⟩)
          · intro j; fin_cases j <;> simp [singleBasesTicks, Dyadic.nonnegativePart, max_comm]
          · exact le_of_not_gt hp4
          · exact le_of_not_gt hd4

private structure RealPacketIn (Q : Packet) (Fp : RealForcePacket) : Prop where
  S : ∀ i, (Q.S i).encloses (Fp.S i)
  C : ∀ i, (Q.C i).encloses (Fp.C i)
  J : ∀ i, (Q.J i).encloses (Fp.J i)
  h : Q.h.encloses Fp.h
  l2 : Q.l2.encloses Fp.l2
  l3 : Q.l3.encloses Fp.l3

private lemma omit_near_tail {T : ForceTerms} {F : RealForcePacket} {X W D P N db : ℝ}
    (h1 : 0 ≤ 2 * F.C 1 * T.cy) (h2 : 0 ≤ 2 * F.C 2 * T.cx * T.cz)
    (h5 : 0 ≤ F.C 5 * T.cx * T.cy) :
    RealForcePacket.value T (F.zeroPart false) X W D P N db 1 ≤
      RealForcePacket.value T F X W D P N db 1 := by
  have a := mul_nonneg h1 (sq_nonneg (X - D))
  have b := mul_nonneg h2 (sq_nonneg (W + D))
  have c := mul_nonneg h5 (sq_nonneg D)
  simp [RealForcePacket.zeroPart, RealForcePacket.value, RealForcePacket.dP, RealForcePacket.dN,
    RealForcePacket.dB, RealForcePacket.hFull]
  ring_nf at a b c ⊢
  linarith only [a, b, c]

private lemma packetMatrix_near_sound {B : ForceTables} {Q : Packet} {F : Six}
    {T : ForceTerms} {P N Bm : Mat6} {Fp : RealForcePacket}
    {ra rb ru rv x y z : ℝ}
    (hO : PreparedContains B.o ra rb ru rv x y z)
    (hB_p : B.p = baseTicks B.o) (hB_r : B.r = ampTicks B.o)
    (hP_enc : ∀ i : Fin 6, (B.K.P i).encloses (coeff P i))
    (hN_enc : ∀ i : Fin 6, (B.K.N i).encloses (coeff N i))
    (hBm_enc : ∀ i : Fin 6, (B.K.B i).encloses (coeff Bm i))
    (hu1 : posDiv (B.o.S.u * B.o.V) B.o.U = some B.u1)
    (hv1 : posDiv (B.o.S.v * B.o.U) B.o.V = some B.v1)
    (pc nc : I) (hpc : posDiv (B.o.S.v + B.u1) B.o.cx = some pc)
    (hnc : posDiv (B.o.S.u + B.v1) B.o.cy = some nc)
    (hJ4_eq : B.J4 = compSum B.K pc nc 0)
    (hd4_nn : 0 ≤ (B.J4 2).lo)
    (hG_eq : ForceGeomIn B.o T)
    (hQ_in : RealPacketIn Q Fp)
    (hpm : packetMatrix B Q true = some F)
    (hpos : strictlyPos F = true)
    (hcx_nn : 0 ≤ T.cx) (hcy_nn : 0 ≤ T.cy)
    (hfin_bd : ∀ q, Q.finiteRatio = some q →
      ∃ r : ℝ, q.encloses r ∧
        ((tableAmp ra rb ru rv 4) ^ 2 * Real.cos (x - y) * r - tableBase ra rb ru rv 4) * Fp.S 4 ≤ Fp.C 4 ∧
        Fp.J 4 ≤ Real.cos (x - y) * Fp.S 4)
    (hT_cx : T.cx = Real.cos x) (hT_cy : T.cy = Real.cos y)
    (X W D : ℝ) :
    0 ≤ RealForcePacket.value T Fp X W D (P.eval X W D) (N.eval X W D) (Bm.eval X W D) 1 := by
  unfold packetMatrix at hpm
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hpm
  change (do
    let DP ← posDiv (2 * B.o.S.u * Q.S 8 + 2 * B.o.S.a * Q.J 0 - 2 * B.o.S.b * Q.J 2 +
      (-B.o.S.v + B.u1) * Q.J 5 + angularTicks B.o Q * B.o.sx) B.o.cx
    let DN ← posDiv (2 * B.o.S.v * Q.S 9 - 2 * B.o.S.a * Q.J 1 + 2 * B.o.S.b * Q.J 3 +
      (-B.o.S.u + B.v1) * Q.J 5 - angularTicks B.o Q * B.o.sy) B.o.cy
    let AB ← posDiv B.o.A B.o.B
    let DB := 2 * B.o.S.b * (Q.S 10 + Q.l2 + Q.l3) + 2 * B.o.S.v * Q.J 3 - 2 * B.o.S.u * Q.J 2 -
      B.o.S.a * B.o.cz * (Q.S 6 + Q.S 7) - B.o.S.b * AB * (Q.S 6 - Q.S 7) - angularTicks B.o Q * B.o.sz
    let d4 := B.J4 2
    let E0 := Q.C 4 * B.o.cx * B.o.cy - d4 * Q.J 4
    let E ← match Q.finiteRatio with
      | none => some E0
      | some q => tightenLower E0 (((sq (B.r 4) * B.o.cd * q - B.p 4) * B.o.cx * B.o.cy - d4 * B.o.cd) * Q.S 4)
    let Y := lo (2 * Q.C 1 * B.o.cy)
    let Z := if Q.finiteRatio.isNone && !true then (0 : I) else lo (B.o.S.a * B.o.S.b * B.o.cz * (Q.S 6 + Q.S 7))
    let T := lo (2 * Q.C 2 * B.o.cx * B.o.cz)
    let X : Six := ![2 * Q.C 0 * B.o.cx + Y + Z, 2 * Q.C 3 * B.o.cy * B.o.cz + Z + T,
      Q.C 5 * B.o.cx * B.o.cy + E + Y + Z + T, -Z, -Y - Z, Z + T]
    some (fun i => X i + compSum B.K DP DN DB i - (if i = 2 then 0 else B.J4 i * Q.J 4))) = some F at hpm
  dsimp only [Bind.bind, Option.bind] at hpm
  cases hDP : posDiv (2 * B.o.S.u * Q.S 8 + 2 * B.o.S.a * Q.J 0 - 2 * B.o.S.b * Q.J 2 +
      (-B.o.S.v + B.u1) * Q.J 5 + angularTicks B.o Q * B.o.sx) B.o.cx with
  | none => simp [hDP] at hpm
  | some DP =>
    cases hDN : posDiv (2 * B.o.S.v * Q.S 9 - 2 * B.o.S.a * Q.J 1 + 2 * B.o.S.b * Q.J 3 +
        (-B.o.S.u + B.v1) * Q.J 5 - angularTicks B.o Q * B.o.sy) B.o.cy with
    | none => simp [hDP, hDN] at hpm
    | some DN =>
      cases hAB : posDiv B.o.A B.o.B with
      | none => simp [hDP, hDN, hAB] at hpm
      | some AB =>
        simp only [hDP, hDN, hAB] at hpm
        let DB := 2 * B.o.S.b * (Q.S 10 + Q.l2 + Q.l3) + 2 * B.o.S.v * Q.J 3 - 2 * B.o.S.u * Q.J 2 -
          B.o.S.a * B.o.cz * (Q.S 6 + Q.S 7) - B.o.S.b * AB * (Q.S 6 - Q.S 7) - angularTicks B.o Q * B.o.sz
        let d4 := B.J4 2
        let E0 := Q.C 4 * B.o.cx * B.o.cy - d4 * Q.J 4
        have hAng_e : (angularTicks B.o Q).encloses (Fp.hFull T) := by
          unfold angularTicks RealForcePacket.hFull
          exact Dyadic.add_sound hQ_in.h (Dyadic.mul_sound (Dyadic.mul_sound hG_eq.b hG_eq.sz)
            (Dyadic.add_sound (hQ_in.S 6) (hQ_in.S 7)))
        have hpc_e : pc.encloses ((T.v + T.u * T.V / T.U) / T.cx) :=
          posDiv_sound hpc (Dyadic.add_sound hG_eq.v (posDiv_sound hu1 (Dyadic.mul_sound hG_eq.u hG_eq.rv) hG_eq.ru)) hG_eq.cx
        have hnc_e : nc.encloses ((T.u + T.v * T.U / T.V) / T.cy) :=
          posDiv_sound hnc (Dyadic.add_sound hG_eq.u (posDiv_sound hv1 (Dyadic.mul_sound hG_eq.v hG_eq.ru) hG_eq.rv)) hG_eq.cy
        have hJ4_enc (i : Fin 6) : (B.J4 i).encloses (coeff (T.j4Correction P N) i) := by
          rw [hJ4_eq]
          have h := compSum_encloses_common (hP_enc i) (hN_enc i) (hBm_enc i) hpc_e hnc_e
            (by change (Dyadic.point 0).encloses (0 : ℝ); simpa using Dyadic.exact_sound 0)
          convert h using 1
          fin_cases i <;> simp [ForceTerms.j4Correction, coeff, Mat6.add, Mat6.scale]
        have hd4_e : d4.encloses (T.j4Correction P N).dd := hJ4_enc 2
        have hd4_real_nn : 0 ≤ (T.j4Correction P N).dd :=
          nonneg_of_mul_nonneg_right ((by exact_mod_cast hd4_nn : (0 : ℝ) ≤ (d4.lo : ℝ)).trans hd4_e.1) Dyadic.scale_pos
        have hE0_e : E0.encloses (Fp.C 4 * T.cx * T.cy - (T.j4Correction P N).dd * Fp.J 4) :=
          Dyadic.sub_sound (Dyadic.mul_sound (Dyadic.mul_sound (hQ_in.C 4) hG_eq.cx) hG_eq.cy)
            (Dyadic.mul_sound hd4_e (hQ_in.J 4))
        have hDP_e : DP.encloses (RealForcePacket.dP T Fp) := by
          have hur := posDiv_sound hu1 (Dyadic.mul_sound hG_eq.u hG_eq.rv) hG_eq.ru
          exact posDiv_sound hDP (Dyadic.add_sound (Dyadic.add_sound (Dyadic.sub_sound
            (Dyadic.add_sound (Dyadic.mul_sound (Dyadic.mul_sound c2_sound hG_eq.u) (hQ_in.S 8))
              (Dyadic.mul_sound (Dyadic.mul_sound c2_sound hG_eq.a) (hQ_in.J 0)))
            (Dyadic.mul_sound (Dyadic.mul_sound c2_sound hG_eq.b) (hQ_in.J 2)))
            (Dyadic.mul_sound (Dyadic.add_sound (Dyadic.neg_sound hG_eq.v) hur) (hQ_in.J 5)))
            (Dyadic.mul_sound hAng_e hG_eq.sx)) hG_eq.cx
        have hDN_e : DN.encloses (RealForcePacket.dN T Fp) := by
          have hvr := posDiv_sound hv1 (Dyadic.mul_sound hG_eq.v hG_eq.ru) hG_eq.rv
          exact posDiv_sound hDN (Dyadic.sub_sound (Dyadic.add_sound (Dyadic.add_sound
            (Dyadic.sub_sound (Dyadic.mul_sound (Dyadic.mul_sound c2_sound hG_eq.v) (hQ_in.S 9))
              (Dyadic.mul_sound (Dyadic.mul_sound c2_sound hG_eq.a) (hQ_in.J 1)))
            (Dyadic.mul_sound (Dyadic.mul_sound c2_sound hG_eq.b) (hQ_in.J 3)))
            (Dyadic.mul_sound (Dyadic.add_sound (Dyadic.neg_sound hG_eq.u) hvr) (hQ_in.J 5)))
            (Dyadic.mul_sound hAng_e hG_eq.sy)) hG_eq.cy
        have hDB_e : DB.encloses (RealForcePacket.dB T Fp) := by
          have hR := posDiv_sound hAB hG_eq.ra hG_eq.rb
          exact Dyadic.sub_sound (Dyadic.sub_sound (Dyadic.sub_sound (Dyadic.sub_sound
            (Dyadic.add_sound (Dyadic.mul_sound (Dyadic.mul_sound c2_sound hG_eq.b)
              (Dyadic.add_sound (Dyadic.add_sound (hQ_in.S 10) hQ_in.l2) hQ_in.l3))
              (Dyadic.mul_sound (Dyadic.mul_sound c2_sound hG_eq.v) (hQ_in.J 3)))
            (Dyadic.mul_sound (Dyadic.mul_sound c2_sound hG_eq.u) (hQ_in.J 2)))
            (Dyadic.mul_sound (Dyadic.mul_sound hG_eq.a hG_eq.cz) (Dyadic.add_sound (hQ_in.S 6) (hQ_in.S 7))))
            (Dyadic.mul_sound (Dyadic.mul_sound hG_eq.b hR) (Dyadic.sub_sound (hQ_in.S 6) (hQ_in.S 7))))
            (Dyadic.mul_sound hAng_e hG_eq.sz)
        let Y_ := Dyadic.tickValue (2 * Q.C 1 * B.o.cy).lo
        let Z_ := Dyadic.tickValue (B.o.S.a * B.o.S.b * B.o.cz * (Q.S 6 + Q.S 7)).lo
        let V_ := Dyadic.tickValue (2 * Q.C 2 * B.o.cx * B.o.cz).lo
        have hY_le : Y_ ≤ 2 * Fp.C 1 * T.cy := Dyadic.lower_value
          (Dyadic.mul_sound (Dyadic.mul_sound c2_sound (hQ_in.C 1)) hG_eq.cy)
        have hZ_le : Z_ ≤ T.a * T.b * T.cz * (Fp.S 6 + Fp.S 7) := Dyadic.lower_value
          (Dyadic.mul_sound (Dyadic.mul_sound (Dyadic.mul_sound hG_eq.a hG_eq.b) hG_eq.cz)
            (Dyadic.add_sound (hQ_in.S 6) (hQ_in.S 7)))
        have hV_le : V_ ≤ 2 * Fp.C 2 * T.cx * T.cz := Dyadic.lower_value
          (Dyadic.mul_sound (Dyadic.mul_sound (Dyadic.mul_sound c2_sound (hQ_in.C 2)) hG_eq.cx) hG_eq.cz)
        have finish (ER : ℝ) (EI : I) (hE_enc : EI.encloses ER)
            (hE_le : ER ≤ Fp.C 4 * T.cx * T.cy - (T.j4Correction P N).dd * Fp.J 4)
            (hF_eq : F = fun i =>
              (![2 * Q.C 0 * B.o.cx + lo (2 * Q.C 1 * B.o.cy) + lo (B.o.S.a * B.o.S.b * B.o.cz * (Q.S 6 + Q.S 7)),
                2 * Q.C 3 * B.o.cy * B.o.cz + lo (B.o.S.a * B.o.S.b * B.o.cz * (Q.S 6 + Q.S 7)) + lo (2 * Q.C 2 * B.o.cx * B.o.cz),
                Q.C 5 * B.o.cx * B.o.cy + EI + lo (2 * Q.C 1 * B.o.cy) + lo (B.o.S.a * B.o.S.b * B.o.cz * (Q.S 6 + Q.S 7)) + lo (2 * Q.C 2 * B.o.cx * B.o.cz),
                -(lo (B.o.S.a * B.o.S.b * B.o.cz * (Q.S 6 + Q.S 7))),
                -(lo (2 * Q.C 1 * B.o.cy)) - lo (B.o.S.a * B.o.S.b * B.o.cz * (Q.S 6 + Q.S 7)),
                lo (B.o.S.a * B.o.S.b * B.o.cz * (Q.S 6 + Q.S 7)) + lo (2 * Q.C 2 * B.o.cx * B.o.cz)] : Six) i +
              compSum B.K DP DN DB i - (if i = 2 then 0 else B.J4 i * Q.J 4)) :
            0 ≤ RealForcePacket.value T Fp X W D (P.eval X W D) (N.eval X W D) (Bm.eval X W D) 1 := by
          let Xmat : Mat6 := ⟨2 * Fp.C 0 * T.cx + Y_ + Z_, 2 * Fp.C 3 * T.cy * T.cz + Z_ + V_,
            Fp.C 5 * T.cx * T.cy + ER + Y_ + Z_ + V_, -Z_, -Y_ - Z_, Z_ + V_⟩
          let M_low : Mat6 := (Xmat.add
            (((P.scale (RealForcePacket.dP T Fp)).add (N.scale (RealForcePacket.dN T Fp))).add
              (Bm.scale (RealForcePacket.dB T Fp)))).add
            ((T.j4Correction P N).eraseDD.scale (-Fp.J 4))
          have hY_e : (lo (2 * Q.C 1 * B.o.cy)).encloses Y_ := Dyadic.exactTick_sound (2 * Q.C 1 * B.o.cy).lo
          have hZ_e : (lo (B.o.S.a * B.o.S.b * B.o.cz * (Q.S 6 + Q.S 7))).encloses Z_ :=
            Dyadic.exactTick_sound (B.o.S.a * B.o.S.b * B.o.cz * (Q.S 6 + Q.S 7)).lo
          have hV_e : (lo (2 * Q.C 2 * B.o.cx * B.o.cz)).encloses V_ :=
            Dyadic.exactTick_sound (2 * Q.C 2 * B.o.cx * B.o.cz).lo
          have hX0 := Dyadic.add_sound (Dyadic.add_sound (Dyadic.mul_sound (Dyadic.mul_sound c2_sound (hQ_in.C 0)) hG_eq.cx) hY_e) hZ_e
          have hX1 := Dyadic.add_sound (Dyadic.add_sound (Dyadic.mul_sound (Dyadic.mul_sound (Dyadic.mul_sound c2_sound (hQ_in.C 3)) hG_eq.cy) hG_eq.cz) hZ_e) hV_e
          have hX2 := Dyadic.add_sound (Dyadic.add_sound (Dyadic.add_sound (Dyadic.add_sound (Dyadic.mul_sound (Dyadic.mul_sound (hQ_in.C 5) hG_eq.cx) hG_eq.cy) hE_enc) hY_e) hZ_e) hV_e
          have hX3 := Dyadic.neg_sound hZ_e
          have hX4 := Dyadic.sub_sound (Dyadic.neg_sound hY_e) hZ_e
          have hX5 := Dyadic.add_sound hZ_e hV_e
          have hc := fun i : Fin 6 => compSum_encloses_common (hP_enc i) (hN_enc i) (hBm_enc i) hDP_e hDN_e hDB_e
          have hM_enc : M_low.EnclosedBy (asMat F) := by
            rw [hF_eq]
            dsimp only [asMat, Xmat]
            simp only [Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · have := Dyadic.sub_sound (Dyadic.add_sound hX0 (hc 0)) (Dyadic.mul_sound (hJ4_enc 0) (hQ_in.J 4))
              rw [show M_low.xx = (2 * Fp.C 0 * T.cx + Y_ + Z_) + (RealForcePacket.dP T Fp * coeff P 0 + RealForcePacket.dN T Fp * coeff N 0 + RealForcePacket.dB T Fp * coeff Bm 0) - coeff (T.j4Correction P N) 0 * Fp.J 4 by
                dsimp [M_low, Xmat, Mat6.add, Mat6.scale, Mat6.eraseDD, coeff]; ring]
              exact this
            · have := Dyadic.sub_sound (Dyadic.add_sound hX1 (hc 1)) (Dyadic.mul_sound (hJ4_enc 1) (hQ_in.J 4))
              rw [show M_low.ww = (2 * Fp.C 3 * T.cy * T.cz + Z_ + V_) + (RealForcePacket.dP T Fp * coeff P 1 + RealForcePacket.dN T Fp * coeff N 1 + RealForcePacket.dB T Fp * coeff Bm 1) - coeff (T.j4Correction P N) 1 * Fp.J 4 by
                dsimp [M_low, Xmat, Mat6.add, Mat6.scale, Mat6.eraseDD, coeff]; ring]
              exact this
            · have := Dyadic.sub_sound (Dyadic.add_sound hX2 (hc 2)) (by change (Dyadic.point 0).encloses (0 : ℝ); simpa using Dyadic.exact_sound 0)
              rw [show M_low.dd = (Fp.C 5 * T.cx * T.cy + ER + Y_ + Z_ + V_) + (RealForcePacket.dP T Fp * coeff P 2 + RealForcePacket.dN T Fp * coeff N 2 + RealForcePacket.dB T Fp * coeff Bm 2) - 0 by
                dsimp [M_low, Xmat, Mat6.add, Mat6.scale, Mat6.eraseDD, coeff]; ring]
              exact this
            · have := Dyadic.sub_sound (Dyadic.add_sound hX3 (hc 3)) (Dyadic.mul_sound (hJ4_enc 3) (hQ_in.J 4))
              rw [show M_low.xw = (-Z_) + (RealForcePacket.dP T Fp * coeff P 3 + RealForcePacket.dN T Fp * coeff N 3 + RealForcePacket.dB T Fp * coeff Bm 3) - coeff (T.j4Correction P N) 3 * Fp.J 4 by
                dsimp [M_low, Xmat, Mat6.add, Mat6.scale, Mat6.eraseDD, coeff]; ring]
              exact this
            · have := Dyadic.sub_sound (Dyadic.add_sound hX4 (hc 4)) (Dyadic.mul_sound (hJ4_enc 4) (hQ_in.J 4))
              rw [show M_low.xd = (-Y_ - Z_) + (RealForcePacket.dP T Fp * coeff P 4 + RealForcePacket.dN T Fp * coeff N 4 + RealForcePacket.dB T Fp * coeff Bm 4) - coeff (T.j4Correction P N) 4 * Fp.J 4 by
                dsimp [M_low, Xmat, Mat6.add, Mat6.scale, Mat6.eraseDD, coeff]; ring]
              exact this
            · have := Dyadic.sub_sound (Dyadic.add_sound hX5 (hc 5)) (Dyadic.mul_sound (hJ4_enc 5) (hQ_in.J 4))
              rw [show M_low.wd = (Z_ + V_) + (RealForcePacket.dP T Fp * coeff P 5 + RealForcePacket.dN T Fp * coeff N 5 + RealForcePacket.dB T Fp * coeff Bm 5) - coeff (T.j4Correction P N) 5 * Fp.J 4 by
                dsimp [M_low, Xmat, Mat6.add, Mat6.scale, Mat6.eraseDD, coeff]; ring]
              exact this
          have hnn := matrix_nonneg_of_strict hpos hM_enc X W D
          have hle : M_low.eval X W D ≤ RealForcePacket.value T Fp X W D (P.eval X W D) (N.eval X W D) (Bm.eval X W D) 1 := by
            have ha := mul_le_mul_of_nonneg_right hY_le (sq_nonneg (X - D))
            have hb := mul_le_mul_of_nonneg_right hZ_le (sq_nonneg (X - W - D))
            have hcv := mul_le_mul_of_nonneg_right hV_le (sq_nonneg (W + D))
            have he := mul_le_mul_of_nonneg_right hE_le (sq_nonneg D)
            simp only [ForceTerms.j4Correction, Mat6.add, Mat6.scale] at he
            simp only [M_low, Xmat, Mat6.add, Mat6.scale, Mat6.eraseDD, RealForcePacket.value,
              ForceTerms.j4Correction, Mat6.eval, quad3]
            ring_nf at ha hb hcv he ⊢
            linarith only [ha, hb, hcv, he]
          exact hnn.trans hle
        cases hfr : Q.finiteRatio with
        | none =>
          simp only [hfr, Option.isNone_none, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq] at hpm
          exact finish _ E0 hE0_e le_rfl hpm.symm
        | some q =>
          simp only [hfr, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hpm
          cases htE : tightenLower E0 (((sq (B.r 4) * B.o.cd * q - B.p 4) * B.o.cx * B.o.cy - d4 * B.o.cd) * Q.S 4) with
          | none => simp [E0, d4, htE] at hpm
          | some E =>
            simp only [E0, d4, htE, Option.some.injEq] at hpm
            obtain ⟨r, hr_e, hC4_lo, hJ4_le⟩ := hfin_bd q hfr
            have hr4_e : (B.r 4).encloses (tableAmp ra rb ru rv 4) := by rw [hB_r]; exact ampTicks_sound hO 4
            have hp4_e : (B.p 4).encloses (tableBase ra rb ru rv 4) := by rw [hB_p]; exact baseTicks_sound hO 4
            have ht_e : ((((B.r 4).squareInterval * B.o.cd * q - B.p 4) * B.o.cx * B.o.cy - d4 * B.o.cd) * Q.S 4).encloses
                ((((tableAmp ra rb ru rv 4) ^ 2 * Real.cos (x - y) * r - tableBase ra rb ru rv 4) * Real.cos x * Real.cos y -
                  (T.j4Correction P N).dd * Real.cos (x - y)) * Fp.S 4) :=
              Dyadic.mul_sound (Dyadic.sub_sound
                (Dyadic.mul_sound (Dyadic.mul_sound (Dyadic.sub_sound
                  (Dyadic.mul_sound (Dyadic.mul_sound (Dyadic.squareInterval_sound hr4_e) hO.hCd) hr_e) hp4_e)
                  hO.hCx) hO.hCy)
                (Dyadic.mul_sound hd4_e hO.hCd)) (hQ_in.S 4)
            have hE_le : ((((tableAmp ra rb ru rv 4) ^ 2 * Real.cos (x - y) * r - tableBase ra rb ru rv 4) * Real.cos x * Real.cos y -
                  (T.j4Correction P N).dd * Real.cos (x - y)) * Fp.S 4) ≤
                Fp.C 4 * T.cx * T.cy - (T.j4Correction P N).dd * Fp.J 4 := by
              have h1 := mul_le_mul_of_nonneg_right hC4_lo (mul_nonneg (hT_cx ▸ hcx_nn) (hT_cy ▸ hcy_nn))
              have h2 := mul_le_mul_of_nonneg_left hJ4_le hd4_real_nn
              rw [hT_cx, hT_cy]
              nlinarith only [h1, h2]
            exact finish _ E (tightenLower_sound hE0_e ht_e hE_le htE) le_rfl hpm.symm

private lemma pureFinIter_pairs_eq (B : ForceTables) (n : ℕ) (j : Fin 6) :
    (pureFinIter B n).pairs j = forcePairTicks (c 1400) (B.t (liftRow j)) (B.w2 j) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pureFinIter, pureFinStep]; dsimp only; rw [ih]; rfl

private lemma pureFinIter_single_eq (B : ForceTables) (n : ℕ) (j : Fin 5) :
    (pureFinIter B n).single j = singleTicks (c 1400) (B.t ⟨j.val + 6, by omega⟩) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pureFinIter, pureFinStep]; dsimp only; rw [ih]; rfl

private lemma pureFinLoop_extract (B : ForceTables) :
    ∀ (m k : ℕ), pureFinLoop B (pureFinIter B k) k m = true →
      ∀ j : ℕ, k ≤ j → j < k + m → 0 < j →
        ∃ p F, pureFinPacket B (pureFinIter B (j + 1)) (j + 1) = some p ∧
          packetMatrix B p true = some F ∧ strictlyPos F = true := by
  intro m
  induction m with
  | zero => intro k _ j h1 h2; omega
  | succ m ih =>
    intro k h j h1 h2 hj0
    unfold pureFinLoop at h
    rw [Bool.and_eq_true] at h
    by_cases hjk : j = k
    · subst hjk
      have hok := h.1
      rw [if_pos hj0] at hok
      cases hp : pureFinPacket B (pureFinStep B (pureFinIter B j)) (j + 1) with
      | none => simp [hp] at hok
      | some p =>
        cases hpm : packetMatrix B p true with
        | none => simp [hp, hpm] at hok
        | some F =>
          simp only [hp, hpm, Option.bind_some] at hok
          exact ⟨p, F, hp, hpm, hok⟩
    · exact ih (k + 1) h.2 j (by omega) (by omega) hj0

private lemma intervalPower_sound {a : I} {x : ℝ} (ha : a.encloses x) (n : ℕ) :
    (intervalPower a n).encloses (x ^ n) := by
  unfold intervalPower
  have hgen : ∀ (l : List ℕ) (b : I) (v : ℝ), b.encloses v →
      (l.foldl (fun acc _ => acc * a) b).encloses (v * x ^ l.length) := by
    intro l
    induction l with
    | nil => intro b v hb; simpa using hb
    | cons _ rest ih =>
      intro b v hb
      have h := ih (b * a) (v * x) (Dyadic.mul_sound hb ha)
      rw [List.length_cons, pow_succ, mul_comm (x ^ rest.length), ← mul_assoc]
      exact h
  have h1 : (1 : I).encloses (1 : ℝ) := by
    change (Dyadic.point 1).encloses (1 : ℝ); simpa using Dyadic.exact_sound 1
  simpa using hgen (List.range n) 1 1 h1

private lemma rowRatio_bound {B : ForceTables} {ra rb ru rv x y z : ℝ}
    (hO : PreparedContains B.o ra rb ru rv x y z)
    (hQ : Configuration (fourFixed ra rb ru rv x y z))
    (hreg : fourCriticalRegion ra rb ru rv x y z)
    (hN : fourSmall ra rb ru rv x y z)
    (hB_p : B.p = baseTicks B.o) (hB_r : B.r = ampTicks B.o)
    (hB_cv : B.cv = cosTicks B.o) (hB_sv : B.sv = sinTicks B.o)
    (hB_t6 : ∀ i : Fin 6, B.t (liftRow i) = explicitTableBase B.o i)
    (j : Fin 6) {m n : ℕ} (hmn : m ≤ n) (hn : 1 ≤ n) {q : I} (hq : rowRatio B j (m + 1) = some q) :
    ∃ r : ℝ, q.encloses r ∧
      ((tableAmp ra rb ru rv j) ^ 2 * Real.cos (tableAngle x y z j) * r - tableBase ra rb ru rv j) *
        pairS (1 + tableBase ra rb ru rv j * Real.cos (tableAngle x y z j))
          (tableAmp ra rb ru rv j * Real.sin (tableAngle x y z j)) (n + 1) ≤
      (tableAmp ra rb ru rv j) ^ 2 * Real.cos (tableAngle x y z j) *
        pairL (1 + tableBase ra rb ru rv j * Real.cos (tableAngle x y z j))
          (tableAmp ra rb ru rv j * Real.sin (tableAngle x y z j)) (n + 1) -
        tableBase ra rb ru rv j *
        pairS (1 + tableBase ra rb ru rv j * Real.cos (tableAngle x y z j))
          (tableAmp ra rb ru rv j * Real.sin (tableAngle x y z j)) (n + 1) := by
  unfold rowRatio at hq
  have ht_e : (B.t (liftRow j)).encloses (1 + tableBase ra rb ru rv j * Real.cos (tableAngle x y z j)) := by
    rw [hB_t6 j]; exact explicitTableBase_sound hO hQ j
  have hw_e : (B.sv j * B.r j).encloses (tableAmp ra rb ru rv j * Real.sin (tableAngle x y z j)) := by
    rw [hB_sv, hB_r, mul_comm]; exact Dyadic.mul_sound (sinTicks_sound hO j) (ampTicks_sound hO j)
  have hm_e := mag_exact (B.sv j * B.r j)
  have hm_ge := mag_le hw_e
  have h1_e : (rat (m + 1)).encloses (((m : ℝ) + 1)) := by
    simpa [rat] using Dyadic.exact_sound (Int.ofNat (m + 1))
  have hm'_e : (rat m).encloses (m : ℝ) := by
    simpa [rat] using Dyadic.exact_sound (Int.ofNat m)
  set tR := 1 + tableBase ra rb ru rv j * Real.cos (tableAngle x y z j)
  set wR := tableAmp ra rb ru rv j * Real.sin (tableAngle x y z j)
  set wM := Dyadic.tickValue (B.sv j * B.r j).magnitude
  have hq_e := posDiv_sound hq h1_e (Dyadic.add_sound ht_e (Dyadic.mul_sound hm'_e hm_e))
  have ht_nn : 0 ≤ tR := shifted_table_mean_nonnegative ra rb ru rv x y z hQ j
  have hwt : |wR| ≤ tR := shifted_table_mean_abs_amp ra rb ru rv x y z hQ j
  refine ⟨((m : ℝ) + 1) / (tR + (m : ℝ) * wM), hq_e, ?_⟩
  by_cases ht_pos : 0 < tR
  · have hx := hreg.2.2.2.2.2.2.2.1
    have hy := hreg.2.2.2.2.2.2.2.2.1
    have hz := hreg.2.2.2.2.2.2.2.2.2.1
    have hd_pos : 0 < radialGap ra rb := hN.1
    have hd_le : radialGap ra rb ≤ (1 : ℝ) / 10 := by simpa [radialGap, show (0.10 : ℝ) = 1 / 10 by norm_num] using hN.2.1
    have hd2_le : radialGap ra rb ^ 2 ≤ (1 : ℝ) / 100 := by
      have := (sq_le_sq₀ hd_pos.le (by norm_num)).mpr hd_le; norm_num at this; exact this
    have hsx_bnd : |Real.sin x| ≤ (1 : ℝ) / 2 * radialGap ra rb ^ 2 := by
      simpa [radialGap, show (0.5 : ℝ) = 1 / 2 by norm_num] using hN.2.2.2.2 (Real.sin x) (by simp)
    have hsy_bnd : |Real.sin y| ≤ (1 : ℝ) / 2 * radialGap ra rb ^ 2 := by
      simpa [radialGap, show (0.5 : ℝ) = 1 / 2 by norm_num] using hN.2.2.2.2 (Real.sin y) (by simp)
    have hsz_bnd : |Real.sin z| ≤ (1 : ℝ) / 2 * radialGap ra rb ^ 2 := by
      simpa [radialGap, show (0.5 : ℝ) = 1 / 2 by norm_num] using hN.2.2.2.2 (Real.sin z) (by simp)
    have hc_nn : 0 ≤ Real.cos (tableAngle x y z j) := by
      fin_cases j
      · exact (principal_cos_pos hx).le
      · exact (principal_cos_pos hy).le
      · exact (cosine_difference_pos hx hz (hsx_bnd.trans (by nlinarith only [hd2_le])) (hsz_bnd.trans (by nlinarith only [hd2_le]))).le
      · exact (cosine_difference_pos hy hz (hsy_bnd.trans (by nlinarith only [hd2_le])) (hsz_bnd.trans (by nlinarith only [hd2_le]))).le
      · exact (cosine_difference_pos hx hy (hsx_bnd.trans (by nlinarith only [hd2_le])) (hsy_bnd.trans (by nlinarith only [hd2_le]))).le
      · exact (cosine_difference_pos hx hy (hsx_bnd.trans (by nlinarith only [hd2_le])) (hsy_bnd.trans (by nlinarith only [hd2_le]))).le
    have htail := tail_C_ratio_lower (r := tableAmp ra rb ru rv j) (c := Real.cos (tableAngle x y z j))
      (p := tableBase ra rb ru rv j) ht_pos (abs_nonneg wR) hwt hc_nn hmn
    rw [pairS_abs, pairL_abs] at htail
    have hratio_mono : ((m : ℝ) + 1) / (tR + (m : ℝ) * wM) ≤ ((m : ℝ) + 1) / (tR + (m : ℝ) * |wR|) :=
      div_le_div_of_nonneg_left (by positivity)
        (add_pos_of_pos_of_nonneg ht_pos (mul_nonneg (Nat.cast_nonneg m) (abs_nonneg _)))
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm_ge (Nat.cast_nonneg m)))
    have hpairS_nn : 0 ≤ pairS tR wR (n + 1) := (pair_nonnegative _ ht_nn (n + 1)).1
    have h1 := mul_le_mul_of_nonneg_right
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hratio_mono (mul_nonneg (sq_nonneg (tableAmp ra rb ru rv j)) hc_nn)) (tableBase ra rb ru rv j)) hpairS_nn
    exact h1.trans (by simpa only [mul_div_assoc] using htail)
  · have htz : tR = 0 := le_antisymm (le_of_not_gt ht_pos) ht_nn
    have hwz : wR = 0 := abs_eq_zero.mp (le_antisymm (htz ▸ hwt) (abs_nonneg _))
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hL0 : pairL tR wR (k + 2) = 0 := by rw [htz, hwz]; exact (pair_state_zero_after_two k).2
    have hS0' : pairS tR wR (k + 2) = 0 := by rw [htz, hwz]; exact (pair_state_zero_after_two k).1
    simp [hS0', hL0]

set_option maxHeartbeats 1200000 in
private lemma pureFinPass_near_sound {B : ForceTables} {P N Bm : Mat6}
    {ra rb ru rv x y z : ℝ}
    (hO : PreparedContains B.o ra rb ru rv x y z)
    (hQ : Configuration (fourFixed ra rb ru rv x y z))
    (hreg : fourCriticalRegion ra rb ru rv x y z)
    (hN : fourSmall ra rb ru rv x y z)
    (hB_p : B.p = baseTicks B.o) (hB_r : B.r = ampTicks B.o)
    (hB_cv : B.cv = cosTicks B.o) (hB_sv : B.sv = sinTicks B.o)
    (hB_t6 : ∀ i : Fin 6, B.t (liftRow i) = explicitTableBase B.o i)
    (hB_t5 : ∀ j : Fin 5, B.t ⟨j.val + 6, by omega⟩ = singleBasesTicks B.o j)
    (hB_w2 : ∀ i : Fin 6, B.w2 i = sq (ampTicks B.o i * sinTicks B.o i))
    (hP_enc : ∀ i : Fin 6, (B.K.P i).encloses (coeff P i))
    (hN_enc : ∀ i : Fin 6, (B.K.N i).encloses (coeff N i))
    (hBm_enc : ∀ i : Fin 6, (B.K.B i).encloses (coeff Bm i))
    (hu1 : posDiv (B.o.S.u * B.o.V) B.o.U = some B.u1)
    (hv1 : posDiv (B.o.S.v * B.o.U) B.o.V = some B.v1)
    (pc nc : I) (hpc : posDiv (B.o.S.v + B.u1) B.o.cx = some pc)
    (hnc : posDiv (B.o.S.u + B.v1) B.o.cy = some nc)
    (hJ4_eq : B.J4 = compSum B.K pc nc 0)
    (hp4_nn : 0 ≤ (B.p 4).lo) (hd4_nn : 0 ≤ (B.J4 2).lo)
    (hfin : pureFinPass B 49 = true)
    (n : ℕ) (hn2 : 2 ≤ n) (hn49 : n ≤ 49) :
    let X := Real.sin x / Real.cos x; let Y := Real.sin y / Real.cos y; let Z := Real.sin z / Real.cos z
    let Pv := P.eval X (Y - Z) (X - Y); let Nv := N.eval X (Y - Z) (X - Y); let Bv := Bm.eval X (Y - Z) (X - Y)
    0 ≤ edgePowerD (fourFixed ra rb ru rv x y z) (prescribedSpeed ra rb ru rv x y z Pv Nv Bv) n := by
  dsimp only
  obtain ⟨p, F, hpkt, hpm, hpos⟩ := pureFinLoop_extract B 49 0 hfin (n - 1) (by omega) (by omega) (by omega)
  have hkn : n - 1 + 1 = n := by omega
  rw [hkn] at hpkt
  have ha0 : 0 < ra := hreg.1.trans hreg.2.1
  have hb_sq : rb ^ 2 < 1 := by nlinarith only [hreg.1, hreg.2.1, hreg.2.2.1]
  have hu_sq : ru ^ 2 < 1 := by nlinarith only [hreg.2.2.2.1, hreg.2.2.2.2.1]
  have hv_sq : rv ^ 2 < 1 := by nlinarith only [hreg.2.2.2.2.2.1, hreg.2.2.2.2.2.2.1]
  have hx := hreg.2.2.2.2.2.2.2.1
  have hy := hreg.2.2.2.2.2.2.2.2.1
  have hz := hreg.2.2.2.2.2.2.2.2.2.1
  have hcx_pos := principal_cos_pos hx
  have hcy_pos := principal_cos_pos hy
  set g := (7 : ℝ) / 5
  have hg_pos : 0 < g ^ n := pow_pos (by norm_num) n
  set T := actualForceTerms n ra rb ru rv x y z
  set Fp := (RealForcePacket.actual T).scale (g ^ n)⁻¹
  have hpair (j : Fin 6) :
      ((pureFinIter B n).pairs j).S.encloses (Fp.S (liftRow j)) ∧
      ((pureFinIter B n).pairs j).L.encloses ((actualRowState n ra rb ru rv x y z j).2 / g ^ n) := by
    rw [pureFinIter_pairs_eq, hB_t6 j, hB_w2 j]
    have hs := table_numeric_finite_state_sound hO hQ j n
    dsimp only at hs
    have hSeq : Fp.S (liftRow j) = pairS (1 + tableBase ra rb ru rv j * Real.cos (tableAngle x y z j))
        (tableAmp ra rb ru rv j * Real.sin (tableAngle x y z j)) n / g ^ n := by
      fin_cases j <;> simp [Fp, RealForcePacket.scale, RealForcePacket.actual, T, actualForceTerms,
        actualRowState, pairS, liftRow, div_eq_mul_inv, mul_comm]
    rw [hSeq]; exact hs
  have hsingle (j : Fin 5) :
      ((pureFinIter B n).single j).encloses (Fp.S ⟨j.val + 6, by omega⟩) := by
    rw [pureFinIter_single_eq, hB_t5 j]
    have hs := table_numeric_single_state_sound hO hQ j n
    have hSeq : Fp.S ⟨j.val + 6, by omega⟩ = singleBasesReal ra rb ru rv z j ^ n / g ^ n := by
      fin_cases j <;> simp [Fp, RealForcePacket.scale, RealForcePacket.actual, T, actualForceTerms,
        singleBasesReal, div_eq_mul_inv, mul_comm]
    rw [hSeq]; exact hs
  have hrawC (j : Fin 6) :
      (sq (B.r j) * B.cv j * ((pureFinIter B n).pairs j).L -
        B.p j * ((pureFinIter B n).pairs j).S).encloses (Fp.C j) := by
    have hr := Dyadic.squareInterval_sound (hB_r.symm ▸ ampTicks_sound hO j)
    have hc : (B.cv j).encloses (Real.cos (tableAngle x y z j)) := hB_cv.symm ▸ cosTicks_sound hO j
    have hp : (B.p j).encloses (tableBase ra rb ru rv j) := hB_p.symm ▸ baseTicks_sound hO j
    have h := Dyadic.sub_sound (Dyadic.mul_sound (Dyadic.mul_sound hr hc) (hpair j).2)
      (Dyadic.mul_sound hp (hpair j).1)
    have hEq : Fp.C j = (tableAmp ra rb ru rv j ^ 2 * Real.cos (tableAngle x y z j) *
        ((actualRowState n ra rb ru rv x y z j).2 / g ^ n) - tableBase ra rb ru rv j * Fp.S (liftRow j)) := by
      fin_cases j <;> simp [Fp, RealForcePacket.scale, RealForcePacket.actual, T, actualForceTerms,
        actualRowState, pairS, pairL, liftRow, div_eq_mul_inv] <;> ring
    rw [hEq]; exact h
  have hratio_bd (j : Fin 6) (q : I) (hq : rowRatio B j n = some q) :
      ∃ r : ℝ, q.encloses r ∧
        ((tableAmp ra rb ru rv j) ^ 2 * Real.cos (tableAngle x y z j) * r - tableBase ra rb ru rv j) *
          Fp.S (liftRow j) ≤ Fp.C j := by
    obtain ⟨r, hr_e, hb⟩ := rowRatio_bound hO hQ hreg hN hB_p hB_r hB_cv hB_sv hB_t6 j
      (m := n - 1) (n := n - 1) le_rfl (by omega) (by rwa [hkn])
    rw [hkn] at hb
    refine ⟨r, hr_e, ?_⟩
    have hsc := mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr hg_pos.le)
    convert hsc using 1
    · dsimp [Fp, RealForcePacket.scale, RealForcePacket.actual, T, actualForceTerms, actualRowState, liftRow]
      fin_cases j <;> simp [pairS] <;> ring
    · dsimp [Fp, RealForcePacket.scale, RealForcePacket.actual, T, actualForceTerms, actualRowState]
      fin_cases j <;> simp [pairS, pairL] <;> ring
  unfold pureFinPacket at hpkt
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hpkt
  let raw (j : Fin 6) : I := sq (B.r j) * B.cv j * ((pureFinIter B n).pairs j).L - B.p j * ((pureFinIter B n).pairs j).S
  cases hr0 : rowRatio B 0 n with
  | none => simp [hr0] at hpkt
  | some g0 =>
    cases ht0 : tightenLower (raw 0) ((sq (B.r 0) * B.cv 0 * g0 - B.p 0) * ((pureFinIter B n).pairs 0).S) with
    | none => simp [raw, hr0, ht0] at hpkt
    | some C0 =>
      cases hr3 : rowRatio B 3 n with
      | none => simp [raw, hr0, ht0, hr3] at hpkt
      | some g3 =>
        cases ht3 : tightenLower (raw 3) ((sq (B.r 3) * B.cv 3 * g3 - B.p 3) * ((pureFinIter B n).pairs 3).S) with
        | none => simp [raw, hr0, ht0, hr3, ht3] at hpkt
        | some C3 =>
          cases hr4 : rowRatio B 4 n with
          | none => simp [raw, hr0, ht0, hr3, ht3, hr4] at hpkt
          | some g4 =>
            cases ht4 : tightenLower (raw 4) ((sq (B.r 4) * B.cv 4 * g4 - B.p 4) * ((pureFinIter B n).pairs 4).S) with
            | none => simp [raw, hr0, ht0, hr3, ht3, hr4, ht4] at hpkt
            | some C4 =>
              simp only [raw, hr0, ht0, hr3, ht3, hr4, ht4] at hpkt
              cases hh : posDiv (2 * (C0 * B.o.sx + raw 1 * B.o.sy)) B.o.S.a with
              | none => simp [raw, hh] at hpkt
              | some hI =>
                simp only [raw, hh, Option.some.injEq] at hpkt
                subst p
                have hC_tight (j : Fin 6) (gj Cj : I) (hrj : rowRatio B j n = some gj)
                    (htj : tightenLower (raw j) ((sq (B.r j) * B.cv j * gj - B.p j) * ((pureFinIter B n).pairs j).S) = some Cj) :
                    Cj.encloses (Fp.C j) := by
                  obtain ⟨rj, hrej, hloj⟩ := hratio_bd j gj hrj
                  have hrj_e := Dyadic.squareInterval_sound (hB_r.symm ▸ ampTicks_sound hO j)
                  have hcj_e : (B.cv j).encloses (Real.cos (tableAngle x y z j)) := hB_cv.symm ▸ cosTicks_sound hO j
                  have hpj_e : (B.p j).encloses (tableBase ra rb ru rv j) := hB_p.symm ▸ baseTicks_sound hO j
                  exact tightenLower_sound (hrawC j)
                    (Dyadic.mul_sound (Dyadic.sub_sound (Dyadic.mul_sound (Dyadic.mul_sound hrj_e hcj_e) hrej) hpj_e) (hpair j).1)
                    hloj htj
                have hC0_e := hC_tight 0 g0 C0 hr0 ht0
                have hC3_e := hC_tight 3 g3 C3 hr3 ht3
                have hC4_e := hC_tight 4 g4 C4 hr4 ht4
                have hQ_in : RealPacketIn
                    { S := fun j => if h : j.val < 6 then ((pureFinIter B n).pairs ⟨j.val, h⟩).S else (pureFinIter B n).single ⟨j.val - 6, by omega⟩
                      C := ![C0, raw 1, raw 2, C3, C4, raw 5]
                      J := fun j => ((pureFinIter B n).pairs j).S * B.cv j - B.p j * sq (B.sv j) * ((pureFinIter B n).pairs j).L
                      h := hI
                      l2 := sq B.o.st * ((pureFinIter B n).pairs 2).L
                      l3 := sq B.o.sw * ((pureFinIter B n).pairs 3).L
                      finiteRatio := some g4 } Fp :=
                  { S := fun j => by
                      by_cases hj : j.val < 6
                      · dsimp only; rw [dif_pos hj]; exact (hpair ⟨j.val, hj⟩).1
                      · dsimp only; rw [dif_neg hj]
                        have h := hsingle ⟨j.val - 6, by omega⟩
                        have hj_eq : (⟨j.val - 6 + 6, by omega⟩ : Fin 11) = j := Fin.ext (by dsimp only; omega)
                        rwa [hj_eq] at h
                    C := fun j => by
                      fin_cases j <;>
                        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                          Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val]
                      · exact hC0_e
                      · exact hrawC 1
                      · exact hrawC 2
                      · exact hC3_e
                      · exact hC4_e
                      · exact hrawC 5
                    J := fun j => by
                      have hc : (B.cv j).encloses (Real.cos (tableAngle x y z j)) := by rw [hB_cv]; exact cosTicks_sound hO j
                      have hp : (B.p j).encloses (tableBase ra rb ru rv j) := by rw [hB_p]; exact baseTicks_sound hO j
                      have hs : (B.sv j).encloses (Real.sin (tableAngle x y z j)) := by rw [hB_sv]; exact sinTicks_sound hO j
                      have h := Dyadic.sub_sound (Dyadic.mul_sound (hpair j).1 hc)
                        (Dyadic.mul_sound (Dyadic.mul_sound hp (Dyadic.squareInterval_sound hs)) (hpair j).2)
                      have hEq : Fp.J j = Fp.S (liftRow j) * Real.cos (tableAngle x y z j) -
                          tableBase ra rb ru rv j * Real.sin (tableAngle x y z j) ^ 2 *
                            ((actualRowState n ra rb ru rv x y z j).2 / g ^ n) := by
                        fin_cases j <;> simp [Fp, RealForcePacket.scale, RealForcePacket.actual, T, actualForceTerms,
                          actualRowState, pairS, pairL, liftRow, div_eq_mul_inv] <;> ring
                      rw [hEq]; exact h
                    h := by
                      have h := posDiv_sound hh (Dyadic.mul_sound c2_sound
                        (Dyadic.add_sound (Dyadic.mul_sound hC0_e hO.hSx) (Dyadic.mul_sound (hrawC 1) hO.hSy))) hO.ha
                      have hEq : Fp.h = 2 * (Fp.C 0 * Real.sin x + Fp.C 1 * Real.sin y) / ra := by
                        dsimp [Fp, RealForcePacket.scale, RealForcePacket.actual, T, actualForceTerms]; ring
                      rw [hEq]; exact h
                    l2 := by
                      have h := Dyadic.mul_sound (Dyadic.squareInterval_sound hO.hSt) (hpair 2).2
                      have hEq : Fp.l2 = Real.sin (x - z) ^ 2 * ((actualRowState n ra rb ru rv x y z 2).2 / g ^ n) := by
                        dsimp [Fp, RealForcePacket.scale, RealForcePacket.actual, T, actualForceTerms]; ring
                      rw [hEq]; exact h
                    l3 := by
                      have h := Dyadic.mul_sound (Dyadic.squareInterval_sound hO.hSw) (hpair 3).2
                      have hEq : Fp.l3 = Real.sin (y - z) ^ 2 * ((actualRowState n ra rb ru rv x y z 3).2 / g ^ n) := by
                        dsimp [Fp, RealForcePacket.scale, RealForcePacket.actual, T, actualForceTerms]; ring
                      rw [hEq]; exact h }
                have hp4_real_nn : 0 ≤ tableBase ra rb ru rv 4 :=
                  nonneg_of_mul_nonneg_right ((by exact_mod_cast hp4_nn : (0 : ℝ) ≤ ((B.p 4).lo : ℝ)).trans (by rw [hB_p]; exact (baseTicks_sound hO 4).1)) Dyadic.scale_pos
                have hJ4_le : Fp.J 4 ≤ Real.cos (x - y) * Fp.S 4 := by
                  have hL4_nn : 0 ≤ (actualRowState n ra rb ru rv x y z 4).2 :=
                    (pair_nonnegative _ (shifted_table_mean_nonnegative ra rb ru rv x y z hQ 4) n).2
                  dsimp [Fp, RealForcePacket.scale, RealForcePacket.actual, T, actualForceTerms]
                  have := mul_nonneg (mul_nonneg hp4_real_nn (sq_nonneg (Real.sin (x - y)))) (mul_nonneg (inv_nonneg.mpr hg_pos.le) hL4_nn)
                  dsimp [tableAngle]; linarith
                have hval := packetMatrix_near_sound hO hB_p hB_r hP_enc hN_enc hBm_enc hu1 hv1 pc nc hpc hnc hJ4_eq hd4_nn
                  (actual_geometry_in hO n) hQ_in hpm hpos hcx_pos.le hcy_pos.le
                  (fun q hq => by
                    simp only [Option.some.injEq] at hq; subst hq
                    obtain ⟨r4, hre4, hlo4⟩ := hratio_bd 4 g4 hr4
                    exact ⟨r4, hre4, hlo4, hJ4_le⟩)
                  rfl rfl (Real.sin x / Real.cos x) (Real.sin y / Real.cos y - Real.sin z / Real.cos z)
                  (Real.sin x / Real.cos x - Real.sin y / Real.cos y)
                rw [RealForcePacket.value_scale, RealForcePacket.actual_value] at hval
                have hraw_val : 0 ≤ (T.fullForceMat P N Bm).eval (Real.sin x / Real.cos x)
                    (Real.sin y / Real.cos y - Real.sin z / Real.cos z)
                    (Real.sin x / Real.cos x - Real.sin y / Real.cos y) := by
                  have h := mul_nonneg hg_pos.le hval
                  rwa [← mul_assoc, mul_inv_cancel₀ hg_pos.ne', one_mul] at h
                have hexact := prescribed_force_matrix_exact n ra rb ru rv x y z P N Bm ha0.ne' hb_sq hu_sq hv_sq hx hy hz
                dsimp only at hexact; rw [hexact]; linarith only [hraw_val]

set_option maxHeartbeats 2400000 in
private lemma pureTailPass_near_sound {B : ForceTables} {P N Bm : Mat6}
    {ra rb ru rv x y z : ℝ}
    (hO : PreparedContains B.o ra rb ru rv x y z)
    (hQ : Configuration (fourFixed ra rb ru rv x y z))
    (hreg : fourCriticalRegion ra rb ru rv x y z)
    (hN : fourSmall ra rb ru rv x y z)
    (hB_p : B.p = baseTicks B.o) (hB_r : B.r = ampTicks B.o)
    (hB_cv : B.cv = cosTicks B.o) (hB_sv : B.sv = sinTicks B.o)
    (hB_t6 : ∀ i : Fin 6, B.t (liftRow i) = explicitTableBase B.o i)
    (hB_t5 : ∀ j : Fin 5, B.t ⟨j.val + 6, by omega⟩ = singleBasesTicks B.o j)
    (hP_enc : ∀ i : Fin 6, (B.K.P i).encloses (coeff P i))
    (hN_enc : ∀ i : Fin 6, (B.K.N i).encloses (coeff N i))
    (hBm_enc : ∀ i : Fin 6, (B.K.B i).encloses (coeff Bm i))
    (hu1 : posDiv (B.o.S.u * B.o.V) B.o.U = some B.u1)
    (hv1 : posDiv (B.o.S.v * B.o.U) B.o.V = some B.v1)
    (pc nc : I) (hpc : posDiv (B.o.S.v + B.u1) B.o.cx = some pc)
    (hnc : posDiv (B.o.S.u + B.v1) B.o.cy = some nc)
    (hJ4_eq : B.J4 = compSum B.K pc nc 0)
    (hd4_nn : 0 ≤ (B.J4 2).lo)
    (htail : pureTailPass B 50 = true)
    (n : ℕ) (hn50 : 50 ≤ n) :
    let X := Real.sin x / Real.cos x; let Y := Real.sin y / Real.cos y; let Z := Real.sin z / Real.cos z
    let Pv := P.eval X (Y - Z) (X - Y); let Nv := N.eval X (Y - Z) (X - Y); let Bv := Bm.eval X (Y - Z) (X - Y)
    0 ≤ edgePowerD (fourFixed ra rb ru rv x y z) (prescribedSpeed ra rb ru rv x y z Pv Nv Bv) n := by
  dsimp only
  unfold pureTailPass at htail
  cases h0 : (pureTailOwner0Pkt B 50).bind (fun q => packetMatrix B q true) with
  | none => simp [h0] at htail
  | some M0 =>
    cases h1 : (pureTailOwner1Pkt B 50).bind (fun q => packetMatrix B q true) with
    | none => simp [h0, h1] at htail
    | some M1 =>
      cases h2 : (pureTailOwner2Pkt B 50).bind (fun q => packetMatrix B q true) with
      | none => simp [h0, h1, h2] at htail
      | some M2 =>
        cases h3 : packetMatrix B pureTailOwner3Pkt true with
        | none => simp [h0, h1, h2, h3] at htail
        | some M3 =>
          simp only [h0, h1, h2, h3, Bool.and_eq_true] at htail
          obtain ⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩ := htail
          cases hpk0 : pureTailOwner0Pkt B 50 with
          | none => simp [hpk0] at h0
          | some pk0 =>
            cases hpk1 : pureTailOwner1Pkt B 50 with
            | none => simp [hpk1] at h1
            | some pk1 =>
              cases hpk2 : pureTailOwner2Pkt B 50 with
              | none => simp [hpk2] at h2
              | some pk2 =>
                simp only [hpk0, Option.bind_some] at h0
                simp only [hpk1, Option.bind_some] at h1
                simp only [hpk2, Option.bind_some] at h2
                have ha0 : 0 < ra := hreg.1.trans hreg.2.1
                have hb_sq : rb ^ 2 < 1 := by nlinarith only [hreg.1, hreg.2.1, hreg.2.2.1]
                have hu_sq : ru ^ 2 < 1 := by nlinarith only [hreg.2.2.2.1, hreg.2.2.2.2.1]
                have hv_sq : rv ^ 2 < 1 := by nlinarith only [hreg.2.2.2.2.2.1, hreg.2.2.2.2.2.2.1]
                have hx := hreg.2.2.2.2.2.2.2.1
                have hy := hreg.2.2.2.2.2.2.2.2.1
                have hz := hreg.2.2.2.2.2.2.2.2.2.1
                have hcx_pos := principal_cos_pos hx
                have hcy_pos := principal_cos_pos hy
                have hcz_pos := principal_cos_pos hz
                have hd_pos : 0 < radialGap ra rb := hN.1
                have hd_le : radialGap ra rb ≤ (1 : ℝ) / 10 := by simpa [radialGap, show (0.10 : ℝ) = 1 / 10 by norm_num] using hN.2.1
                have hd2_le : radialGap ra rb ^ 2 ≤ (1 : ℝ) / 100 := by
                  have := (sq_le_sq₀ hd_pos.le (by norm_num)).mpr hd_le; norm_num at this; exact this
                have hsx_bnd : |Real.sin x| ≤ (1 : ℝ) / 2 * radialGap ra rb ^ 2 := by
                  simpa [radialGap, show (0.5 : ℝ) = 1 / 2 by norm_num] using hN.2.2.2.2 (Real.sin x) (by simp)
                have hsy_bnd : |Real.sin y| ≤ (1 : ℝ) / 2 * radialGap ra rb ^ 2 := by
                  simpa [radialGap, show (0.5 : ℝ) = 1 / 2 by norm_num] using hN.2.2.2.2 (Real.sin y) (by simp)
                have hsz_bnd : |Real.sin z| ≤ (1 : ℝ) / 2 * radialGap ra rb ^ 2 := by
                  simpa [radialGap, show (0.5 : ℝ) = 1 / 2 by norm_num] using hN.2.2.2.2 (Real.sin z) (by simp)
                have hcd_pos := cosine_difference_pos hx hy (hsx_bnd.trans (by nlinarith only [hd2_le])) (hsy_bnd.trans (by nlinarith only [hd2_le]))
                have hct_pos := cosine_difference_pos hx hz (hsx_bnd.trans (by nlinarith only [hd2_le])) (hsz_bnd.trans (by nlinarith only [hd2_le]))
                have hcw_pos := cosine_difference_pos hy hz (hsy_bnd.trans (by nlinarith only [hd2_le])) (hsz_bnd.trans (by nlinarith only [hd2_le]))
                set T := actualForceTerms n ra rb ru rv x y z
                set Fp := RealForcePacket.actual T
                let X := Real.sin x / Real.cos x
                let Y := Real.sin y / Real.cos y
                let Z := Real.sin z / Real.cos z
                let W := Y - Z
                let D_ := X - Y
                let Pv := P.eval X W D_; let Nv := N.eval X W D_; let Bv := Bm.eval X W D_
                have hbt_e (j : Fin 6) : (B.t (liftRow j)).encloses
                    (1 + tableBase ra rb ru rv j * Real.cos (tableAngle x y z j)) := by
                  rw [hB_t6 j]; exact explicitTableBase_sound hO hQ j
                have hst_e (j : Fin 5) : (B.t ⟨j.val + 6, by omega⟩).encloses
                    (singleBasesReal ra rb ru rv z j) := by
                  rw [hB_t5 j]; exact single_bases_sound hO hQ j
                have hr_e (j : Fin 6) : (B.r j).encloses (tableAmp ra rb ru rv j) := by
                  rw [hB_r]; exact ampTicks_sound hO j
                have hp_e (j : Fin 6) : (B.p j).encloses (tableBase ra rb ru rv j) := by
                  rw [hB_p]; exact baseTicks_sound hO j
                have hcv_e (j : Fin 6) : (B.cv j).encloses (Real.cos (tableAngle x y z j)) := by
                  rw [hB_cv]; exact cosTicks_sound hO j
                have hsv_e (j : Fin 6) : (B.sv j).encloses (Real.sin (tableAngle x y z j)) := by
                  rw [hB_sv]; exact sinTicks_sound hO j
                have hrow_t_nn (j : Fin 6) : 0 ≤ 1 + tableBase ra rb ru rv j * Real.cos (tableAngle x y z j) :=
                  shifted_table_mean_nonnegative ra rb ru rv x y z hQ j
                have hrow_w_abs (j : Fin 6) : |tableAmp ra rb ru rv j * Real.sin (tableAngle x y z j)| ≤
                    1 + tableBase ra rb ru rv j * Real.cos (tableAngle x y z j) :=
                  shifted_table_mean_abs_amp ra rb ru rv x y z hQ j
                have hrow_c_nn (j : Fin 6) : 0 ≤ Real.cos (tableAngle x y z j) := by
                  fin_cases j
                  · exact hcx_pos.le
                  · exact hcy_pos.le
                  · exact hct_pos.le
                  · exact hcw_pos.le
                  · exact hcd_pos.le
                  · exact hcd_pos.le
                have hS_eq (j : Fin 6) : T.S (liftRow j) = pairS (1 + tableBase ra rb ru rv j * Real.cos (tableAngle x y z j))
                    (tableAmp ra rb ru rv j * Real.sin (tableAngle x y z j)) n := by
                  fin_cases j <;> rfl
                have hL_eq (j : Fin 6) : (actualRowState n ra rb ru rv x y z j).2 =
                    pairL (1 + tableBase ra rb ru rv j * Real.cos (tableAngle x y z j))
                      (tableAmp ra rb ru rv j * Real.sin (tableAngle x y z j)) n := rfl
                have hS_nn (j : Fin 6) : 0 ≤ T.S (liftRow j) := by
                  rw [hS_eq j]; exact (pair_nonnegative _ (hrow_t_nn j) n).1
                have hL_nn (j : Fin 6) : 0 ≤ (actualRowState n ra rb ru rv x y z j).2 := by
                  rw [hL_eq j]; exact (pair_nonnegative _ (hrow_t_nn j) n).2
                have h0_e : (0 : I).encloses (0 : ℝ) := by
                  change (Dyadic.point 0).encloses (0 : ℝ); simpa using Dyadic.exact_sound 0
                have h1_e : (1 : I).encloses (1 : ℝ) := by
                  change (Dyadic.point 1).encloses (1 : ℝ); simpa using Dyadic.exact_sound 1
                have hC_lo_of_ratio (j : Fin 6) (ratio : I) (hrat : rowRatio B j 50 = some ratio)
                    (hSj_pos : 0 < T.S (liftRow j)) :
                    Dyadic.tickValue (sq (B.r j) * B.cv j * ratio - B.p j).lo ≤ T.C j / T.S (liftRow j) := by
                  have hkn : n - 1 + 1 = n := by omega
                  obtain ⟨r, hr_e', hb⟩ := rowRatio_bound hO hQ hreg hN hB_p hB_r hB_cv hB_sv hB_t6 j
                    (m := 49) (n := n - 1) (by omega) (by omega) hrat
                  rw [hkn, ← hS_eq j, ← hL_eq j] at hb
                  have hEqC : T.C j = tableAmp ra rb ru rv j ^ 2 * Real.cos (tableAngle x y z j) *
                      (actualRowState n ra rb ru rv x y z j).2 - tableBase ra rb ru rv j * T.S (liftRow j) := by
                    fin_cases j <;> simp [T, actualForceTerms, actualRowState, pairS, pairL, liftRow]
                  have he := Dyadic.sub_sound (Dyadic.mul_sound (Dyadic.mul_sound (Dyadic.squareInterval_sound (hr_e j)) (hcv_e j)) hr_e') (hp_e j)
                  have hdiv : ((tableAmp ra rb ru rv j) ^ 2 * Real.cos (tableAngle x y z j) * r - tableBase ra rb ru rv j) ≤
                      T.C j / T.S (liftRow j) := (le_div_iff₀ hSj_pos).mpr (by rw [hEqC]; exact hb)
                  exact (Dyadic.lower_value he).trans hdiv
                have hJ_e_of_ang (j : Fin 6) (ang : I) (hrr_pos : 0 < (B.r j).lo)
                    (hang : posDiv (mag (B.sv j)) (B.r j) = some ang) (hSj_pos : 0 < T.S (liftRow j)) :
                    (B.cv j - B.p j * rel ang).encloses (T.J j / T.S (liftRow j)) := by
                  have hrr : 0 < tableAmp ra rb ru rv j := Dyadic.positive_lower (hr_e j) hrr_pos
                  have hw_bd : tableAmp ra rb ru rv j * |Real.sin (tableAngle x y z j)| * (actualRowState n ra rb ru rv x y z j).2 ≤ T.S (liftRow j) := by
                    rw [hS_eq j, hL_eq j]
                    have h1 := pair_w_L_le_S (hrow_t_nn j) (abs_nonneg _) (hrow_w_abs j) n
                    rwa [pairS_abs, pairL_abs, abs_mul, abs_of_pos hrr] at h1
                  obtain ⟨t, ht0, ht1, ht_eq⟩ := tail_j_normalized hrr hSj_pos (hL_nn j) hw_bd
                  have hang_e := posDiv_sound hang (mag_exact (B.sv j)) (hr_e j)
                  have hrel_e := rel_sound hang_e ht0 (ht1.trans (div_le_div_of_nonneg_right (mag_le (hsv_e j)) hrr.le))
                  have hsub := Dyadic.sub_sound (hcv_e j) (Dyadic.mul_sound (hp_e j) hrel_e)
                  have hEqJ' : T.J j = Real.cos (tableAngle x y z j) * T.S (liftRow j) -
                      tableBase ra rb ru rv j * Real.sin (tableAngle x y z j) ^ 2 * (actualRowState n ra rb ru rv x y z j).2 := by
                    fin_cases j <;> simp [T, actualForceTerms, actualRowState, pairS, pairL, liftRow]
                  have hEqJ : T.J j / T.S (liftRow j) = Real.cos (tableAngle x y z j) - tableBase ra rb ru rv j * t := by
                    rw [hEqJ']; exact ht_eq
                  rw [hEqJ]; exact hsub
                -- Owner 0
                have hown0 : 0 ≤ RealForcePacket.value T ((Fp.zeroPart false).forOwner 0) X W D_ Pv Nv Bv 1 := by
                  unfold pureTailOwner0Pkt at hpk0
                  dsimp only [Bind.bind, Option.bind, Pure.pure] at hpk0
                  cases hr0 : rowRatio B 0 50 with
                  | none => simp [hr0] at hpk0
                  | some rat0 =>
                    cases hang0 : posDiv (mag (B.sv 0)) (B.r 0) with
                    | none => simp [hr0, hang0] at hpk0
                    | some ang0 =>
                      cases hh0 : posDiv (2 * sym (B.r 0 * B.cv 0 + mag (B.p 0 * B.sv 0))) B.o.S.a with
                      | none => simp [hr0, hang0, hh0] at hpk0
                      | some h0I =>
                        cases hm1 : pureTailMinor6 B 1 50 with
                        | none => simp [hr0, hang0, hh0, hm1] at hpk0
                        | some t1 =>
                          obtain ⟨s1, L1, J1⟩ := t1
                          cases hh1 : posDiv (2 * (sq (B.r 1) * B.cv 1 * L1 - B.p 1 * s1) * B.o.sy) B.o.S.a with
                          | none => simp [hr0, hang0, hh0, hm1, hh1] at hpk0
                          | some h1I =>
                            cases hm2 : pureTailMinor6 B 2 50 with
                            | none => simp [hr0, hang0, hh0, hm1, hh1, hm2] at hpk0
                            | some t2 =>
                              obtain ⟨s2, L2, J2⟩ := t2
                              cases hm5 : pureTailMinor6 B 5 50 with
                              | none => simp [hr0, hang0, hh0, hm1, hh1, hm2, hm5] at hpk0
                              | some t5 =>
                                obtain ⟨s5, L5, J5⟩ := t5
                                cases hs7 : pureTailMinorS B 1 50 with
                                | none => simp [hr0, hang0, hh0, hm1, hh1, hm2, hm5, hs7] at hpk0
                                | some s7 =>
                                  cases hs8 : pureTailMinorS B 2 50 with
                                  | none => simp [hr0, hang0, hh0, hm1, hh1, hm2, hm5, hs7, hs8] at hpk0
                                  | some s8 =>
                                    cases hs9 : pureTailMinorS B 3 50 with
                                    | none => simp [hr0, hang0, hh0, hm1, hh1, hm2, hm5, hs7, hs8, hs9] at hpk0
                                    | some s9 =>
                                      cases hs10 : pureTailMinorS B 4 50 with
                                      | none => simp [hr0, hang0, hh0, hm1, hh1, hm2, hm5, hs7, hs8, hs9, hs10] at hpk0
                                      | some s10 =>
                                        simp only [hr0, hang0, hh0, hm1, hh1, hm2, hm5, hs7, hs8, hs9, hs10, Option.some.injEq] at hpk0
                                        subst pk0
                                        have hlo0_pos : 0 < (lo (B.t 0)).lo := by
                                          unfold pureTailMinor6 at hm1
                                          dsimp only [Bind.bind, Option.bind, Pure.pure] at hm1
                                          cases hs : posDiv (hi (B.t (liftRow 1) + mag (B.r 1 * B.sv 1))) (lo (B.t 0)) with
                                          | none => simp [hs] at hm1
                                          | some _ => unfold posDiv at hs; split_ifs at hs with hp; exact hp
                                        have hbt0_lo : (lo (B.t 0)).encloses (Dyadic.tickValue (B.t 0).lo) := Dyadic.exactTick_sound _
                                        have ht0_lb : 0 < Dyadic.tickValue (B.t 0).lo := Dyadic.positive_lower hbt0_lo hlo0_pos
                                        have ht0_ge : Dyadic.tickValue (B.t 0).lo ≤ 1 + tableBase ra rb ru rv 0 * Real.cos (tableAngle x y z 0) :=
                                          Dyadic.lower_value (hbt_e 0)
                                        have h0_pos : 0 < 1 + tableBase ra rb ru rv 0 * Real.cos (tableAngle x y z 0) := ht0_lb.trans_le ht0_ge
                                        have hS0_pos : 0 < T.S 0 :=
                                          (pow_pos h0_pos n).trans_le (by rw [show T.S 0 = T.S (liftRow 0) from rfl, hS_eq 0]; exact pairS_lower h0_pos.le n)
                                        have hminor6_sound (f : Fin 6) (sf Lf Jf : I) (hm : pureTailMinor6 B f 50 = some (sf, Lf, Jf)) :
                                            sf.encloses (T.S (liftRow f) / T.S 0) ∧
                                            Lf.encloses ((actualRowState n ra rb ru rv x y z f).2 / T.S 0) ∧
                                            Jf.encloses (T.J f / T.S 0) := by
                                          unfold pureTailMinor6 at hm
                                          dsimp only [Bind.bind, Option.bind, Pure.pure] at hm
                                          cases hs : posDiv (hi (B.t (liftRow f) + mag (B.r f * B.sv f))) (lo (B.t 0)) with
                                          | none => simp [hs] at hm
                                          | some sig =>
                                            simp only [hs] at hm
                                            by_cases hsig : (rat 49).lo ≤ (sig * rat 50).hi
                                            · simp [if_pos hsig] at hm
                                            simp only [if_neg hsig] at hm
                                            cases hL : posDiv (intervalPower sig 49 * rat 50) (lo (B.t 0)) with
                                            | none => simp [hL] at hm
                                            | some LI =>
                                              simp only [hL] at hm
                                              by_cases hpf : 0 < (B.p f).hi
                                              · simp [if_pos hpf] at hm
                                              simp only [if_neg hpf, Option.some.injEq, Prod.mk.injEq] at hm
                                              obtain ⟨hsf, hLf, hJf⟩ := hm
                                              subst sf Lf Jf
                                              have hwj_e := Dyadic.mul_sound (hr_e f) (hsv_e f)
                                              have htj_hi : (hi (B.t (liftRow f) + mag (B.r f * B.sv f))).encloses
                                                  (Dyadic.tickValue (B.t (liftRow f) + mag (B.r f * B.sv f)).hi) := Dyadic.exactTick_sound _
                                              have hσ_e := posDiv_sound hs htj_hi hbt0_lo
                                              set σR := Dyadic.tickValue (B.t (liftRow f) + mag (B.r f * B.sv f)).hi / Dyadic.tickValue (B.t 0).lo
                                              have hσR_nn : 0 ≤ σR := div_nonneg ((add_nonneg (hrow_t_nn f) ((abs_nonneg _).trans (mag_le hwj_e))).trans
                                                (Dyadic.upper_value (Dyadic.add_sound (hbt_e f) (mag_exact (B.r f * B.sv f))))) ht0_lb.le
                                              have h50σ : 50 * σR ≤ 49 := by
                                                have hlt : (sig * rat 50).hi < (rat 49).lo := lt_of_not_ge hsig
                                                have h1 := (Dyadic.mul_sound hσ_e (by simpa [rat] using Dyadic.exact_sound (50 : ℤ))).2
                                                have h2 : ((sig * rat 50).hi : ℝ) < ((rat 49).lo : ℝ) := by exact_mod_cast hlt
                                                have h3 : Dyadic.scale * (σR * 50) < Dyadic.scale * 49 :=
                                                  (h1.trans_lt h2).trans_le (by simp [rat, Dyadic.point, Dyadic.scale])
                                                linarith [lt_of_mul_lt_mul_left h3 Dyadic.scale_pos.le]
                                              have hbase : (1 + tableBase ra rb ru rv f * Real.cos (tableAngle x y z f)) +
                                                  |tableAmp ra rb ru rv f * Real.sin (tableAngle x y z f)| ≤
                                                  σR * (1 + tableBase ra rb ru rv 0 * Real.cos (tableAngle x y z 0)) := by
                                                have hu := (add_le_add le_rfl (mag_le hwj_e)).trans
                                                  (Dyadic.upper_value (Dyadic.add_sound (hbt_e f) (mag_exact (B.r f * B.sv f))))
                                                calc _ ≤ Dyadic.tickValue (B.t (liftRow f) + mag (B.r f * B.sv f)).hi := hu
                                                  _ = σR * Dyadic.tickValue (B.t 0).lo := by dsimp [σR]; field_simp [ht0_lb.ne']
                                                  _ ≤ σR * (1 + tableBase ra rb ru rv 0 * Real.cos (tableAngle x y z 0)) :=
                                                      mul_le_mul_of_nonneg_left ht0_ge hσR_nn
                                              have hyI_e := intervalPower_sound hσ_e 49
                                              have hSx_e : (rel (intervalPower sig 49 * sig)).encloses (T.S (liftRow f) / T.S 0) := by
                                                have hratio := pairS_tail_ratio (W := tableAmp ra rb ru rv 0 * Real.sin (tableAngle x y z 0))
                                                  (hrow_t_nn f) (abs_nonneg _) h0_pos hσR_nn (by linarith) hbase hn50
                                                rw [pairS_abs, ← hS_eq f, ← hS_eq 0] at hratio
                                                have hpow : (intervalPower sig 49 * sig).encloses (σR ^ 50) := by
                                                  rw [show σR ^ 50 = σR ^ 49 * σR by ring]
                                                  exact Dyadic.mul_sound hyI_e hσ_e
                                                exact rel_sound hpow (div_nonneg (hS_nn f) hS0_pos.le) hratio
                                              have hLx_e : (rel LI).encloses ((actualRowState n ra rb ru rv x y z f).2 / T.S 0) := by
                                                have hL_e := posDiv_sound hL (Dyadic.mul_sound hyI_e (by simpa [rat] using Dyadic.exact_sound (50 : ℤ))) hbt0_lo
                                                have hratio := pairL_tail_ratio (W := tableAmp ra rb ru rv 0 * Real.sin (tableAngle x y z 0))
                                                  (hrow_t_nn f) (abs_nonneg _) h0_pos hσR_nn (by linarith) hbase
                                                  (m := 49) (n := n - 1) (by norm_num; exact h50σ) (by omega)
                                                rw [show n - 1 + 1 = n by omega, pairL_abs, ← hL_eq f, ← hS_eq 0] at hratio
                                                have hle_L : (actualRowState n ra rb ru rv x y z f).2 / T.S 0 ≤
                                                    σR ^ 49 * 50 / Dyadic.tickValue (B.t 0).lo := hratio.trans (by
                                                  rw [show ((49 : ℕ) : ℝ) + 1 = 50 by norm_num, mul_comm 50]
                                                  exact div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hσR_nn 49) (by norm_num)) ht0_lb ht0_ge)
                                                exact rel_sound hL_e (div_nonneg (hL_nn f) hS0_pos.le) hle_L
                                              have hJx_e : (B.cv f * rel (intervalPower sig 49 * sig) - B.p f * sq (B.sv f) * rel LI).encloses (T.J f / T.S 0) := by
                                                have h := Dyadic.sub_sound (Dyadic.mul_sound (hcv_e f) hSx_e)
                                                  (Dyadic.mul_sound (Dyadic.mul_sound (hp_e f) (Dyadic.squareInterval_sound (hsv_e f))) hLx_e)
                                                have hEqJf : T.J f = Real.cos (tableAngle x y z f) * T.S (liftRow f) -
                                                    tableBase ra rb ru rv f * Real.sin (tableAngle x y z f) ^ 2 *
                                                    (actualRowState n ra rb ru rv x y z f).2 := by
                                                  fin_cases f <;> simp [T, actualForceTerms, actualRowState, pairS, pairL, liftRow]
                                                rw [hEqJf, show (Real.cos (tableAngle x y z f) * T.S (liftRow f) -
                                                    tableBase ra rb ru rv f * Real.sin (tableAngle x y z f) ^ 2 *
                                                    (actualRowState n ra rb ru rv x y z f).2) / T.S 0 =
                                                  Real.cos (tableAngle x y z f) * (T.S (liftRow f) / T.S 0) -
                                                  tableBase ra rb ru rv f * Real.sin (tableAngle x y z f) ^ 2 *
                                                    ((actualRowState n ra rb ru rv x y z f).2 / T.S 0) by ring]
                                                exact h
                                              exact ⟨hSx_e, hLx_e, hJx_e⟩
                                        have hminorS_sound (q : Fin 5) (sqI : I) (hm : pureTailMinorS B q 50 = some sqI) :
                                            sqI.encloses (T.S ⟨q.val + 6, by omega⟩ / T.S 0) := by
                                          unfold pureTailMinorS at hm
                                          dsimp only [Bind.bind, Option.bind, Pure.pure] at hm
                                          cases hs : posDiv (hi (B.t ⟨q.val + 6, by omega⟩)) (lo (B.t 0)) with
                                          | none => simp [hs] at hm
                                          | some sig =>
                                            simp only [hs] at hm
                                            split_ifs at hm with hsig
                                            simp only [Option.some.injEq] at hm
                                            subst sqI
                                            set v := singleBasesReal ra rb ru rv z q
                                            have hv_nn : 0 ≤ v := by
                                              fin_cases q
                                              · exact (shifted_mirror_rows_nonnegative ra rb ru rv x y z hQ).1
                                              · exact (shifted_mirror_rows_nonnegative ra rb ru rv x y z hQ).2
                                              · dsimp [v, singleBasesReal]; positivity
                                              · dsimp [v, singleBasesReal]; positivity
                                              · dsimp [v, singleBasesReal]; positivity
                                            have htj_hi : (hi (B.t ⟨q.val + 6, by omega⟩)).encloses
                                                (Dyadic.tickValue (B.t ⟨q.val + 6, by omega⟩).hi) := Dyadic.exactTick_sound _
                                            have hσ_e := posDiv_sound hs htj_hi hbt0_lo
                                            set σR := Dyadic.tickValue (B.t ⟨q.val + 6, by omega⟩).hi / Dyadic.tickValue (B.t 0).lo
                                            have hσR_nn : 0 ≤ σR := div_nonneg (hv_nn.trans (Dyadic.upper_value (hst_e q))) ht0_lb.le
                                            have hσR_le1 : σR ≤ 1 := by
                                              have hlt : (sig * rat 50).hi < (rat 49).lo := lt_of_not_ge hsig
                                              have h1 := (Dyadic.mul_sound hσ_e (by simpa [rat] using Dyadic.exact_sound (50 : ℤ))).2
                                              have h2 : ((sig * rat 50).hi : ℝ) < ((rat 49).lo : ℝ) := by exact_mod_cast hlt
                                              have h3 : Dyadic.scale * (σR * 50) < Dyadic.scale * 49 :=
                                                (h1.trans_lt h2).trans_le (by simp [rat, Dyadic.point, Dyadic.scale])
                                              linarith [lt_of_mul_lt_mul_left h3 Dyadic.scale_pos.le]
                                            have hbase : v ≤ σR * (1 + tableBase ra rb ru rv 0 * Real.cos (tableAngle x y z 0)) := by
                                              calc v ≤ Dyadic.tickValue (B.t ⟨q.val + 6, by omega⟩).hi := Dyadic.upper_value (hst_e q)
                                                _ = σR * Dyadic.tickValue (B.t 0).lo := by dsimp [σR]; field_simp [ht0_lb.ne']
                                                _ ≤ σR * (1 + tableBase ra rb ru rv 0 * Real.cos (tableAngle x y z 0)) :=
                                                    mul_le_mul_of_nonneg_left ht0_ge hσR_nn
                                            have hS_j : T.S ⟨q.val + 6, by omega⟩ = v ^ n := by fin_cases q <;> rfl
                                            have hratio : T.S ⟨q.val + 6, by omega⟩ / T.S 0 ≤ σR ^ 50 := by
                                              rw [hS_j]; apply (div_le_iff₀ hS0_pos).mpr
                                              calc v ^ n ≤ (σR * (1 + tableBase ra rb ru rv 0 * Real.cos (tableAngle x y z 0))) ^ n :=
                                                    pow_le_pow_left₀ hv_nn hbase n
                                                _ = σR ^ n * (1 + tableBase ra rb ru rv 0 * Real.cos (tableAngle x y z 0)) ^ n := mul_pow _ _ n
                                                _ ≤ σR ^ 50 * (1 + tableBase ra rb ru rv 0 * Real.cos (tableAngle x y z 0)) ^ n :=
                                                    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hσR_nn hσR_le1 hn50) (pow_nonneg h0_pos.le n)
                                                _ ≤ σR ^ 50 * T.S 0 := mul_le_mul_of_nonneg_left
                                                    (by rw [show T.S 0 = T.S (liftRow 0) from rfl, hS_eq 0]; exact pairS_lower h0_pos.le n)
                                                    (pow_nonneg hσR_nn 50)
                                            have hpow : (intervalPower sig 49 * sig).encloses (σR ^ 50) := by
                                              convert Dyadic.mul_sound (intervalPower_sound hσ_e 49) hσ_e using 1; ring
                                            exact rel_sound hpow (div_nonneg (hS_j ▸ pow_nonneg hv_nn n) hS0_pos.le) hratio
                                        have hm1' := hminor6_sound 1 s1 L1 J1 hm1
                                        have hm2' := hminor6_sound 2 s2 L2 J2 hm2
                                        have hm5' := hminor6_sound 5 s5 L5 J5 hm5
                                        have hS7_e := hminorS_sound 1 s7 hs7
                                        have hS8_e := hminorS_sound 2 s8 hs8
                                        have hS9_e := hminorS_sound 3 s9 hs9
                                        have hS10_e := hminorS_sound 4 s10 hs10
                                        have hrr0_pos : 0 < (B.r 0).lo := by unfold posDiv at hang0; split_ifs at hang0 with h; exact h
                                        have hC0_le := hC_lo_of_ratio 0 rat0 hr0 hS0_pos
                                        have hJ0_e := hJ_e_of_ang 0 ang0 hrr0_pos hang0 hS0_pos
                                        have hh0_e : h0I.encloses (2 * (T.C 0 * T.sx / T.S 0) / T.a) := by
                                          have hrr0 : 0 < tableAmp ra rb ru rv 0 := Dyadic.positive_lower (hr_e 0) hrr0_pos
                                          have hw0_bd : tableAmp ra rb ru rv 0 * |Real.sin x| * (actualRowState n ra rb ru rv x y z 0).2 ≤ T.S 0 := by
                                            rw [show T.S 0 = T.S (liftRow 0) from rfl, hS_eq 0, hL_eq 0]
                                            have h1 := pair_w_L_le_S (hrow_t_nn 0) (abs_nonneg _) (hrow_w_abs 0) n
                                            rwa [pairS_abs, pairL_abs, abs_mul, abs_of_pos hrr0] at h1
                                          have hpe := tail_pitch_error (p := tableBase ra rb ru rv 0) hrr0.le hcx_pos.le (hL_nn 0) hS0_pos hw0_bd
                                          have hsym := sym_bound_sound (Dyadic.add_sound (Dyadic.mul_sound (hr_e 0) (hcv_e 0))
                                            (mag_exact (B.p 0 * B.sv 0)))
                                            (hpe.trans (add_le_add le_rfl (mag_le (Dyadic.mul_sound (hp_e 0) (hsv_e 0)))))
                                          have hdiv := posDiv_sound hh0 (Dyadic.mul_sound c2_sound hsym) hO.ha
                                          convert hdiv using 1
                                          dsimp [T, actualForceTerms, tableAngle]
                                        have hh1_e : h1I.encloses (2 * (T.C 1 * T.sy / T.S 0) / T.a) := by
                                          have hC1_e := Dyadic.sub_sound (Dyadic.mul_sound (Dyadic.mul_sound (Dyadic.squareInterval_sound (hr_e 1)) (hcv_e 1)) hm1'.2.1)
                                            (Dyadic.mul_sound (hp_e 1) hm1'.1)
                                          have hdiv := posDiv_sound hh1 (Dyadic.mul_sound (Dyadic.mul_sound c2_sound hC1_e) hO.hSy) hO.ha
                                          convert hdiv using 1
                                          dsimp [T, actualForceTerms, tableAngle, liftRow]; ring
                                        have hC0_lo : (lo (sq (B.r 0) * B.cv 0 * rat0 - B.p 0)).encloses
                                            (Dyadic.tickValue (sq (B.r 0) * B.cv 0 * rat0 - B.p 0).lo) := Dyadic.exactTick_sound _
                                        let Fp' : RealForcePacket :=
                                          { ((Fp.zeroPart false).forOwner 0).scale (T.S 0)⁻¹ with
                                            C := fun j => if j = 0 then Dyadic.tickValue (sq (B.r 0) * B.cv 0 * rat0 - B.p 0).lo else 0 }
                                        have hQ_in : RealPacketIn
                                            ⟨![1, s1, s2, 0, 0, s5, 0, s7, s8, s9, s10],
                                             ![lo (sq (B.r 0) * B.cv 0 * rat0 - B.p 0), 0, 0, 0, 0, 0],
                                             ![B.cv 0 - B.p 0 * rel ang0, J1, J2, 0, 0, J5],
                                             h0I + h1I, sq B.o.st * L2, 0, none⟩ Fp' :=
                                          { S := fun j => by
                                              fin_cases j <;> simp [Fp', RealForcePacket.scale, RealForcePacket.forOwner,
                                                RealForcePacket.zeroPart, RealForcePacket.singleOwner, Fp, RealForcePacket.actual, hS0_pos.ne'] <;>
                                                first | exact h1_e | exact h0_e
                                                      | (simpa [liftRow, div_eq_mul_inv, mul_comm] using hm1'.1)
                                                      | (simpa [liftRow, div_eq_mul_inv, mul_comm] using hm2'.1)
                                                      | (simpa [liftRow, div_eq_mul_inv, mul_comm] using hm5'.1)
                                                      | (simpa [div_eq_mul_inv, mul_comm] using hS7_e)
                                                      | (simpa [div_eq_mul_inv, mul_comm] using hS8_e)
                                                      | (simpa [div_eq_mul_inv, mul_comm] using hS9_e)
                                                      | (simpa [div_eq_mul_inv, mul_comm] using hS10_e)
                                            C := fun j => by fin_cases j <;> simp [Fp'] <;> first | exact hC0_lo | exact h0_e
                                            J := fun j => by
                                              fin_cases j <;> simp [Fp', RealForcePacket.scale, RealForcePacket.forOwner,
                                                RealForcePacket.zeroPart, RealForcePacket.pairOwner, Fp, RealForcePacket.actual] <;>
                                                first | (simpa [liftRow, div_eq_mul_inv, mul_comm] using hJ0_e)
                                                      | (simpa [div_eq_mul_inv, mul_comm] using hm1'.2.2)
                                                      | (simpa [div_eq_mul_inv, mul_comm] using hm2'.2.2)
                                                      | (simpa [div_eq_mul_inv, mul_comm] using hm5'.2.2)
                                                      | exact h0_e
                                            h := by
                                              have hadd := Dyadic.add_sound hh0_e hh1_e
                                              convert hadd using 1
                                              simp [Fp', RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart,
                                                Fp, RealForcePacket.actual]; ring
                                            l2 := by
                                              have hmul := Dyadic.mul_sound (Dyadic.squareInterval_sound hO.hSt) hm2'.2.1
                                              have hEq : Fp'.l2 = Real.sin (x - z) ^ 2 * ((actualRowState n ra rb ru rv x y z 2).2 / T.S 0) := by
                                                simp [Fp', RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart,
                                                  Fp, RealForcePacket.actual, T, actualForceTerms, div_eq_mul_inv]; ring
                                              rw [hEq]; exact hmul
                                            l3 := by simp [Fp', RealForcePacket.scale, RealForcePacket.forOwner]; exact h0_e }
                                        have hval := packetMatrix_near_sound hO hB_p hB_r hP_enc hN_enc hBm_enc
                                          hu1 hv1 pc nc hpc hnc hJ4_eq hd4_nn (actual_geometry_in hO n) hQ_in h0 hp0
                                          hcx_pos.le hcy_pos.le (by simp) rfl rfl X W D_
                                        have hmono : RealForcePacket.value T Fp' X W D_ Pv Nv Bv 1 ≤
                                            RealForcePacket.value T (((Fp.zeroPart false).forOwner 0).scale (T.S 0)⁻¹) X W D_ Pv Nv Bv 1 := by
                                          simp [RealForcePacket.value, Fp', RealForcePacket.scale, RealForcePacket.forOwner,
                                            RealForcePacket.zeroPart, RealForcePacket.pairOwner, RealForcePacket.singleOwner,
                                            RealForcePacket.dP, RealForcePacket.dN, RealForcePacket.dB, RealForcePacket.hFull,
                                            Fp, RealForcePacket.actual, div_eq_mul_inv]
                                          have : 0 ≤ 2 * (T.C 0 * (T.S 0)⁻¹ - Dyadic.tickValue (sq (B.r 0) * B.cv 0 * rat0 - B.p 0).lo) *
                                              T.cx * X ^ 2 :=
                                            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (by simpa [liftRow, div_eq_mul_inv] using hC0_le))) hcx_pos.le) (sq_nonneg _)
                                          linarith only [this]
                                        exact RealForcePacket.owner_positive_from_normalized T _ hS0_pos X W D_ Pv Nv Bv 1 (hval.trans hmono)
                -- Owner 1
                have hown1 : 0 ≤ RealForcePacket.value T ((Fp.zeroPart false).forOwner 1) X W D_ Pv Nv Bv 1 := by
                  by_cases hS3 : T.S 3 = 0
                  · have hL3 : (actualRowState n ra rb ru rv x y z 3).2 = 0 := by
                      have hz := tail_zero_weight_row (hrow_t_nn 3) (abs_nonneg _) (hrow_w_abs 3) (n - 2)
                        (by rw [show n - 2 + 2 = n by omega, pairS_abs, ← hS_eq 3]; exact hS3)
                      rwa [show n - 2 + 2 = n by omega, pairL_abs, ← hL_eq 3] at hz
                    have hS3' : (actualRowState n ra rb ru rv x y z 3).1 = 0 := hS3
                    simp [RealForcePacket.value, RealForcePacket.forOwner, RealForcePacket.zeroPart,
                      RealForcePacket.singleOwner, RealForcePacket.pairOwner, RealForcePacket.dP,
                      RealForcePacket.dN, RealForcePacket.dB, RealForcePacket.hFull, Fp, RealForcePacket.actual,
                      T, actualForceTerms, hS3', hL3]
                  · have hS3_pos : 0 < T.S 3 := lt_of_le_of_ne (hS_nn 3) (Ne.symm hS3)
                    unfold pureTailOwner1Pkt at hpk1
                    dsimp only [Bind.bind, Option.bind, Pure.pure] at hpk1
                    cases hr3 : rowRatio B 3 50 with
                    | none => simp [hr3] at hpk1
                    | some rat3 =>
                      cases hang3 : posDiv (mag (B.sv 3)) (B.r 3) with
                      | none => simp [hr3, hang3] at hpk1
                      | some ang3 =>
                        simp only [hr3, hang3, Option.some.injEq] at hpk1
                        subst pk1
                        have hrr3_pos : 0 < (B.r 3).lo := by unfold posDiv at hang3; split_ifs at hang3 with h; exact h
                        have hrr3 : 0 < tableAmp ra rb ru rv 3 := Dyadic.positive_lower (hr_e 3) hrr3_pos
                        have hC3_le := hC_lo_of_ratio 3 rat3 hr3 hS3_pos
                        have hJ3_e := hJ_e_of_ang 3 ang3 hrr3_pos hang3 hS3_pos
                        have hw_bd : tableAmp ra rb ru rv 3 * |Real.sin (tableAngle x y z 3)| * (actualRowState n ra rb ru rv x y z 3).2 ≤ T.S 3 := by
                          rw [show T.S 3 = T.S (liftRow 3) from rfl, hS_eq 3, hL_eq 3]; have h1 := pair_w_L_le_S (hrow_t_nn 3) (abs_nonneg _) (hrow_w_abs 3) n
                          rwa [pairS_abs, pairL_abs, abs_mul, abs_of_pos hrr3] at h1
                        have hl3_e := rel_sound (posDiv_sound hang3 (mag_exact (B.sv 3)) (hr_e 3))
                          (divided_tail_L_from_w hrr3 hS3_pos (hL_nn 3) hw_bd).1
                          ((divided_tail_L_from_w hrr3 hS3_pos (hL_nn 3) hw_bd).2.trans
                            (div_le_div_of_nonneg_right (mag_le (hsv_e 3)) hrr3.le))
                        have hC3_lo : (lo (sq (B.r 3) * B.cv 3 * rat3 - B.p 3)).encloses
                            (Dyadic.tickValue (sq (B.r 3) * B.cv 3 * rat3 - B.p 3).lo) := Dyadic.exactTick_sound _
                        let Fp' : RealForcePacket :=
                          { ((Fp.zeroPart false).forOwner 1).scale (T.S 3)⁻¹ with
                            C := fun j => if j = 3 then Dyadic.tickValue (sq (B.r 3) * B.cv 3 * rat3 - B.p 3).lo else 0 }
                        have hQ_in : RealPacketIn
                            ⟨![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
                             ![0, 0, 0, lo (sq (B.r 3) * B.cv 3 * rat3 - B.p 3), 0, 0],
                             ![0, 0, 0, B.cv 3 - B.p 3 * rel ang3, 0, 0],
                             0, 0, rel ang3, none⟩ Fp' :=
                          { S := fun j => by
                              fin_cases j <;> simp [Fp', RealForcePacket.scale, RealForcePacket.forOwner,
                                RealForcePacket.zeroPart, RealForcePacket.singleOwner, Fp, RealForcePacket.actual, hS3_pos.ne'] <;>
                                first | exact h1_e | exact h0_e
                            C := fun j => by fin_cases j <;> simp [Fp'] <;> first | exact hC3_lo | exact h0_e
                            J := fun j => by
                              fin_cases j <;> simp [Fp', RealForcePacket.scale, RealForcePacket.forOwner,
                                RealForcePacket.zeroPart, RealForcePacket.pairOwner, Fp, RealForcePacket.actual] <;>
                                first | (simpa [liftRow, div_eq_mul_inv, mul_comm] using hJ3_e) | exact h0_e
                            h := by simp [Fp', RealForcePacket.scale, RealForcePacket.forOwner]; exact h0_e
                            l2 := by simp [Fp', RealForcePacket.scale, RealForcePacket.forOwner]; exact h0_e
                            l3 := by
                              have hEq : Fp'.l3 = Real.sin (y - z) ^ 2 * ((actualRowState n ra rb ru rv x y z 3).2 / T.S 3) := by
                                simp [Fp', RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart,
                                  Fp, RealForcePacket.actual, T, actualForceTerms, div_eq_mul_inv]; ring
                              rw [hEq]; simpa [tableAngle] using hl3_e }
                        have hval := packetMatrix_near_sound hO hB_p hB_r hP_enc hN_enc hBm_enc
                          hu1 hv1 pc nc hpc hnc hJ4_eq hd4_nn (actual_geometry_in hO n) hQ_in h1 hp1
                          hcx_pos.le hcy_pos.le (by simp) rfl rfl X W D_
                        have hmono : RealForcePacket.value T Fp' X W D_ Pv Nv Bv 1 ≤
                            RealForcePacket.value T (((Fp.zeroPart false).forOwner 1).scale (T.S 3)⁻¹) X W D_ Pv Nv Bv 1 := by
                          simp [RealForcePacket.value, Fp', RealForcePacket.scale, RealForcePacket.forOwner,
                            RealForcePacket.zeroPart, RealForcePacket.pairOwner, RealForcePacket.singleOwner,
                            RealForcePacket.dP, RealForcePacket.dN, RealForcePacket.dB, RealForcePacket.hFull,
                            Fp, RealForcePacket.actual, div_eq_mul_inv]
                          have : 0 ≤ 2 * (T.C 3 * (T.S 3)⁻¹ - Dyadic.tickValue (sq (B.r 3) * B.cv 3 * rat3 - B.p 3).lo) *
                              T.cy * T.cz * W ^ 2 :=
                            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (by simpa [liftRow, div_eq_mul_inv] using hC3_le))) hcy_pos.le) hcz_pos.le) (sq_nonneg _)
                          linarith only [this]
                        exact RealForcePacket.owner_positive_from_normalized T _ hS3_pos X W D_ Pv Nv Bv 1 (hval.trans hmono)
                -- Owner 2
                have hown2 : 0 ≤ RealForcePacket.value T ((Fp.zeroPart false).forOwner 2) X W D_ Pv Nv Bv 1 := by
                  by_cases hS4 : T.S 4 = 0
                  · have hL4 : (actualRowState n ra rb ru rv x y z 4).2 = 0 := by
                      have hz := tail_zero_weight_row (hrow_t_nn 4) (abs_nonneg _) (hrow_w_abs 4) (n - 2)
                        (by rw [show n - 2 + 2 = n by omega, pairS_abs, ← hS_eq 4]; exact hS4)
                      rwa [show n - 2 + 2 = n by omega, pairL_abs, ← hL_eq 4] at hz
                    have hS4' : (actualRowState n ra rb ru rv x y z 4).1 = 0 := hS4
                    simp [RealForcePacket.value, RealForcePacket.forOwner, RealForcePacket.zeroPart,
                      RealForcePacket.singleOwner, RealForcePacket.pairOwner, RealForcePacket.dP,
                      RealForcePacket.dN, RealForcePacket.dB, RealForcePacket.hFull, Fp, RealForcePacket.actual,
                      T, actualForceTerms, hS4', hL4]
                  · have hS4_pos : 0 < T.S 4 := lt_of_le_of_ne (hS_nn 4) (Ne.symm hS4)
                    unfold pureTailOwner2Pkt at hpk2
                    dsimp only [Bind.bind, Option.bind, Pure.pure] at hpk2
                    cases hr4 : rowRatio B 4 50 with
                    | none => simp [hr4] at hpk2
                    | some rat4 =>
                      cases hang4 : posDiv (mag (B.sv 4)) (B.r 4) with
                      | none => simp [hr4, hang4] at hpk2
                      | some ang4 =>
                        simp only [hr4, hang4, Option.some.injEq] at hpk2
                        subst pk2
                        have hrr4_pos : 0 < (B.r 4).lo := by unfold posDiv at hang4; split_ifs at hang4 with h; exact h
                        have hC4_le := hC_lo_of_ratio 4 rat4 hr4 hS4_pos
                        have hJ4_e := hJ_e_of_ang 4 ang4 hrr4_pos hang4 hS4_pos
                        have hC4_lo : (lo (sq (B.r 4) * B.cv 4 * rat4 - B.p 4)).encloses
                            (Dyadic.tickValue (sq (B.r 4) * B.cv 4 * rat4 - B.p 4).lo) := Dyadic.exactTick_sound _
                        let Fp' : RealForcePacket :=
                          { ((Fp.zeroPart false).forOwner 2).scale (T.S 4)⁻¹ with
                            C := fun j => if j = 4 then Dyadic.tickValue (sq (B.r 4) * B.cv 4 * rat4 - B.p 4).lo else 0 }
                        have hQ_in : RealPacketIn
                            ⟨![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
                             ![0, 0, 0, 0, lo (sq (B.r 4) * B.cv 4 * rat4 - B.p 4), 0],
                             ![0, 0, 0, 0, B.cv 4 - B.p 4 * rel ang4, 0],
                             0, 0, 0, none⟩ Fp' :=
                          { S := fun j => by
                              fin_cases j <;> simp [Fp', RealForcePacket.scale, RealForcePacket.forOwner,
                                RealForcePacket.zeroPart, RealForcePacket.singleOwner, Fp, RealForcePacket.actual, hS4_pos.ne'] <;>
                                first | exact h1_e | exact h0_e
                            C := fun j => by fin_cases j <;> simp [Fp'] <;> first | exact hC4_lo | exact h0_e
                            J := fun j => by
                              fin_cases j <;> simp [Fp', RealForcePacket.scale, RealForcePacket.forOwner,
                                RealForcePacket.zeroPart, RealForcePacket.pairOwner, Fp, RealForcePacket.actual] <;>
                                first | (simpa [liftRow, div_eq_mul_inv, mul_comm] using hJ4_e) | exact h0_e
                            h := by simp [Fp', RealForcePacket.scale, RealForcePacket.forOwner]; exact h0_e
                            l2 := by simp [Fp', RealForcePacket.scale, RealForcePacket.forOwner]; exact h0_e
                            l3 := by simp [Fp', RealForcePacket.scale, RealForcePacket.forOwner]; exact h0_e }
                        have hval := packetMatrix_near_sound hO hB_p hB_r hP_enc hN_enc hBm_enc
                          hu1 hv1 pc nc hpc hnc hJ4_eq hd4_nn (actual_geometry_in hO n) hQ_in h2 hp2
                          hcx_pos.le hcy_pos.le (by simp) rfl rfl X W D_
                        have hmono : RealForcePacket.value T Fp' X W D_ Pv Nv Bv 1 ≤
                            RealForcePacket.value T (((Fp.zeroPart false).forOwner 2).scale (T.S 4)⁻¹) X W D_ Pv Nv Bv 1 := by
                          simp [RealForcePacket.value, Fp', RealForcePacket.scale, RealForcePacket.forOwner,
                            RealForcePacket.zeroPart, RealForcePacket.pairOwner, RealForcePacket.singleOwner,
                            RealForcePacket.dP, RealForcePacket.dN, RealForcePacket.dB, RealForcePacket.hFull,
                            Fp, RealForcePacket.actual, div_eq_mul_inv]
                          have : 0 ≤ (T.C 4 * (T.S 4)⁻¹ - Dyadic.tickValue (sq (B.r 4) * B.cv 4 * rat4 - B.p 4).lo) *
                              T.cx * T.cy * D_ ^ 2 :=
                            mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (by simpa [liftRow, div_eq_mul_inv] using hC4_le)) hcx_pos.le) hcy_pos.le) (sq_nonneg _)
                          linarith only [this]
                        exact RealForcePacket.owner_positive_from_normalized T _ hS4_pos X W D_ Pv Nv Bv 1 (hval.trans hmono)
                -- Owner 3
                have hown3 : 0 ≤ RealForcePacket.value T ((Fp.zeroPart false).forOwner 3) X W D_ Pv Nv Bv 1 := by
                  have hS6_nn : 0 ≤ T.S 6 := pow_nonneg (shifted_mirror_rows_nonnegative ra rb ru rv x y z hQ).1 n
                  by_cases hS6 : T.S 6 = 0
                  · simp [RealForcePacket.value, RealForcePacket.forOwner, RealForcePacket.zeroPart,
                      RealForcePacket.singleOwner, RealForcePacket.pairOwner, RealForcePacket.dP,
                      RealForcePacket.dN, RealForcePacket.dB, RealForcePacket.hFull, Fp, RealForcePacket.actual, hS6]
                  · have hS6_pos : 0 < T.S 6 := lt_of_le_of_ne hS6_nn (Ne.symm hS6)
                    have hQ_in : RealPacketIn pureTailOwner3Pkt (((Fp.zeroPart false).forOwner 3).scale (T.S 6)⁻¹) :=
                      { S := fun j => by
                          fin_cases j <;> simp [pureTailOwner3Pkt, RealForcePacket.scale, RealForcePacket.forOwner,
                            RealForcePacket.zeroPart, RealForcePacket.singleOwner, Fp, RealForcePacket.actual, hS6_pos.ne'] <;>
                            first | exact h1_e | exact h0_e
                        C := fun j => by
                          fin_cases j <;> simp [pureTailOwner3Pkt, RealForcePacket.scale, RealForcePacket.forOwner,
                            RealForcePacket.zeroPart, RealForcePacket.pairOwner] <;> exact h0_e
                        J := fun j => by
                          fin_cases j <;> simp [pureTailOwner3Pkt, RealForcePacket.scale, RealForcePacket.forOwner,
                            RealForcePacket.zeroPart, RealForcePacket.pairOwner] <;> exact h0_e
                        h := by simp [pureTailOwner3Pkt, RealForcePacket.scale, RealForcePacket.forOwner]; exact h0_e
                        l2 := by simp [pureTailOwner3Pkt, RealForcePacket.scale, RealForcePacket.forOwner]; exact h0_e
                        l3 := by simp [pureTailOwner3Pkt, RealForcePacket.scale, RealForcePacket.forOwner]; exact h0_e }
                    exact RealForcePacket.owner_positive_from_normalized T _ hS6_pos X W D_ Pv Nv Bv 1
                      (packetMatrix_near_sound hO hB_p hB_r hP_enc hN_enc hBm_enc
                        hu1 hv1 pc nc hpc hnc hJ4_eq hd4_nn (actual_geometry_in hO n) hQ_in h3 hp3
                        hcx_pos.le hcy_pos.le (by simp [pureTailOwner3Pkt]) rfl rfl X W D_)
                have h1_nn : 0 ≤ 2 * Fp.C 1 * T.cy :=
                  mul_nonneg (mul_nonneg (by norm_num)
                    (actual_row_C_nonnegative n ra rb ru rv x y z 1 hQ
                      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hreg.2.2.2.2.2.1.le) ha0.le) hcy_pos.le))
                    hcy_pos.le
                have h2_nn : 0 ≤ 2 * Fp.C 2 * T.cx * T.cz :=
                  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
                    (actual_row_C_nonnegative n ra rb ru rv x y z 2 hQ
                      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hreg.2.2.2.1.le) hreg.1.le) hct_pos.le))
                    hcx_pos.le) hcz_pos.le
                have h5_nn : 0 ≤ Fp.C 5 * T.cx * T.cy :=
                  mul_nonneg (mul_nonneg
                    (actual_row_C_nonnegative n ra rb ru rv x y z 5 hQ
                      (sub_nonpos_of_le ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _))
                        (Real.sqrt_nonneg _)).trans (mul_nonneg hreg.2.2.2.1.le hreg.2.2.2.2.2.1.le)))
                      hcd_pos.le) hcx_pos.le) hcy_pos.le
                have hpart := add_nonneg (add_nonneg (add_nonneg hown0 hown1) hown2) hown3
                rw [RealForcePacket.owner_value_partition] at hpart
                have hval_nn := hpart.trans (omit_near_tail h1_nn h2_nn h5_nn)
                rw [RealForcePacket.actual_value] at hval_nn
                have hexact := prescribed_force_matrix_exact n ra rb ru rv x y z P N Bm ha0.ne' hb_sq hu_sq hv_sq hx hy hz
                dsimp only at hexact; rw [hexact]; linarith only [hval_nn]

private lemma allNearHigherOk (i : Fin 20) : nearHigherOk (nearRoot i) = true := by
  fin_cases i
  · exact nhOk0
  · exact nhOk1
  · exact nhOk2
  · exact nhOk3
  · exact nhOk4
  · exact nhOk5
  · exact nhOk6
  · exact nhOk7
  · exact nhOk8
  · exact nhOk9
  · exact nhOk10
  · exact nhOk11
  · exact nhOk12
  · exact nhOk13
  · exact nhOk14
  · exact nhOk15
  · exact nhOk16
  · exact nhOk17
  · exact nhOk18
  · exact nhOk19

private lemma nearHigherOk_eq_true {dist : I} (h : nearHigherOk dist = true) :
    ∃ S O K B, nearSeed dist = some S ∧ prepare S = some O ∧
      nearCompensation O = some K ∧ forceTables O K = some B ∧
      pureFinPass B 49 = true ∧ pureTailPass B 50 = true := by
  unfold nearHigherOk at h
  cases hdeg : nearDegrees dist with
  | none => rw [hdeg] at h; cases h
  | some B =>
    rw [hdeg] at h
    rw [Bool.and_eq_true] at h
    unfold nearDegrees at hdeg
    dsimp only [Bind.bind, Option.bind, Pure.pure] at hdeg
    cases hS : nearSeed dist with
    | none => rw [hS] at hdeg; cases hdeg
    | some S =>
      rw [hS] at hdeg; dsimp only at hdeg
      cases hO : prepare S with
      | none => rw [hO] at hdeg; cases hdeg
      | some O =>
        rw [hO] at hdeg; dsimp only at hdeg
        cases hK : nearCompensation O with
        | none => rw [hK] at hdeg; cases hdeg
        | some K =>
          rw [hK] at hdeg; dsimp only at hdeg
          cases hB : forceTables O K with
          | none => rw [hB] at hdeg; cases hdeg
          | some B' =>
            rw [hB] at hdeg
            cases hdeg
            exact ⟨S, O, K, B, by first | rfl | exact hS, by first | rfl | exact hO,
              by first | rfl | exact hK, by first | rfl | exact hB, h.1, h.2⟩

private lemma nearSeed_eq_some {dist : I} {S : BoxSeed} (h : nearSeed dist = some S) :
    let d2 := sq dist
    let δ := c 500 * d2
    let m := (nearSquareInput dist).sqrtInterval
    S = ⟨m + dist.div 2, m - dist.div 2,
         m - dist.div 2 + sym δ, m + dist.div 2 + sym δ,
         sym δ, δ, δ, δ, 2 * δ, 2 * δ⟩ := by
  unfold nearSeed at h
  dsimp only [Bind.bind, Option.bind, Pure.pure] at h
  cases hrt : root (((1 : I).div 3) + (sq dist * (band1000 (-900) 900 - c 500)).div 2) with
  | none => rw [hrt] at h; cases h
  | some m =>
    rw [hrt] at h
    dsimp only at h
    cases h
    have hm_eq : m = (nearSquareInput dist).sqrtInterval := by
      unfold root at hrt
      split_ifs at hrt
      exact (Option.some.inj hrt).symm
    subst hm_eq
    rfl

theorem near_higher_sound {i : Fin 20} {ra rb ru rv x y z : ℝ}
    (hQ : Configuration (fourFixed ra rb ru rv x y z))
    (hreg : fourCriticalRegion ra rb ru rv x y z)
    (hN : fourSmall ra rb ru rv x y z)
    (hD : (nearRoot i).encloses (radialGap ra rb))
    (hD0 : (band1000 (-900) 900).encloses (radialD0 ra rb))
    (D : NearCompData i ra rb ru rv x y z)
    (n : ℕ) (hn2 : 2 ≤ n) :
    let X := Real.sin x / Real.cos x; let Y := Real.sin y / Real.cos y; let Z := Real.sin z / Real.cos z
    let Pv := D.Pmat.eval X (Y - Z) (X - Y)
    let Nv := D.Nmat.eval X (Y - Z) (X - Y)
    let Bv := D.Bmat.eval X (Y - Z) (X - Y)
    0 ≤ edgePowerD (fourFixed ra rb ru rv x y z) (prescribedSpeed ra rb ru rv x y z Pv Nv Bv) n := by
  dsimp only
  obtain ⟨S, O, K, B, hS, hO, hK, hB, hfin, htail⟩ := nearHigherOk_eq_true (allNearHigherOk i)
  obtain ⟨hBo, hBK, hBp, hBr, hBcv, hBsv, hBt6, hBt5, hBw2, hp4_nn, hd4_nn, hu1, hv1, pc, nc, hpc, hnc, hJ4_eq⟩ := forceTables_peel hB
  have hIn := TickForce.near_input_sound hreg.1 hN hD hD0
  have hd_pos : 0 < radialGap ra rb := hN.1
  have hd_le : radialGap ra rb ≤ (1 : ℝ) / 10 := by simpa [radialGap, show (0.10 : ℝ) = 1 / 10 by norm_num] using hN.2.1
  have hd2_le : radialGap ra rb ^ 2 ≤ (1 : ℝ) / 100 := by
    have := (sq_le_sq₀ hd_pos.le (by norm_num)).mpr hd_le; norm_num at this; exact this
  have hS_eq := nearSeed_eq_some hS
  have hSeed : SeedContains S ra rb ru rv x y z
      ((1 : ℝ) / 2 * radialGap ra rb ^ 2) ((1 : ℝ) / 2 * radialGap ra rb ^ 2)
      ((1 : ℝ) / 2 * radialGap ra rb ^ 2) (2 * ((1 : ℝ) / 2 * radialGap ra rb ^ 2))
      (2 * ((1 : ℝ) / 2 * radialGap ra rb ^ 2)) := by
    rw [hS_eq]
    have hδ_e : (c 500 * sq (nearRoot i)).encloses ((1 : ℝ) / 2 * radialGap ra rb ^ 2) :=
      Dyadic.mul_sound (by convert decimal_sound 500 using 1; norm_num) (Dyadic.squareInterval_sound hD)
    exact ⟨hIn.ha, hIn.hb, hIn.hu, hIn.hv, hIn.hH, hδ_e, hδ_e, hδ_e,
      Dyadic.mul_sound c2_sound hδ_e, Dyadic.mul_sound c2_sound hδ_e⟩
  have hsx_bnd : |Real.sin x| ≤ (1 : ℝ) / 2 * radialGap ra rb ^ 2 := by
    simpa [radialGap, show (0.5 : ℝ) = 1 / 2 by norm_num] using hN.2.2.2.2 (Real.sin x) (by simp)
  have hsy_bnd : |Real.sin y| ≤ (1 : ℝ) / 2 * radialGap ra rb ^ 2 := by
    simpa [radialGap, show (0.5 : ℝ) = 1 / 2 by norm_num] using hN.2.2.2.2 (Real.sin y) (by simp)
  have hsz_bnd : |Real.sin z| ≤ (1 : ℝ) / 2 * radialGap ra rb ^ 2 := by
    simpa [radialGap, show (0.5 : ℝ) = 1 / 2 by norm_num] using hN.2.2.2.2 (Real.sin z) (by simp)
  have hO_in : PreparedContains O ra rb ru rv x y z :=
    prepare_sound hO hSeed
      (by nlinarith only [hreg.1, hreg.2.1, hreg.2.2.1])
      (by nlinarith only [hreg.1, hreg.2.1, hreg.2.2.1])
      (by nlinarith only [hreg.2.2.2.1, hreg.2.2.2.2.1])
      (by nlinarith only [hreg.2.2.2.2.2.1, hreg.2.2.2.2.2.2.1])
      hreg.2.2.2.2.2.2.2.1 hreg.2.2.2.2.2.2.2.2.1 hreg.2.2.2.2.2.2.2.2.2.1
      hsx_bnd hsy_bnd hsz_bnd
      ((sin_sub_abs_le x y).trans (by linarith only [hsx_bnd, hsy_bnd]))
      ((sin_sub_abs_le y z).trans (by linarith only [hsy_bnd, hsz_bnd]))
      (by nlinarith only [hd2_le]) (by nlinarith only [hd2_le]) (by nlinarith only [hd2_le])
  have hO_in' : PreparedContains B.o ra rb ru rv x y z := hBo.symm ▸ hO_in
  have hK_enc : (∀ j : Fin 6, (B.K.P j).encloses (coeff D.Pmat j)) ∧
      (∀ j : Fin 6, (B.K.N j).encloses (coeff D.Nmat j)) ∧
      (∀ j : Fin 6, (B.K.B j).encloses (coeff D.Bmat j)) := by
    simp only [hBK]; unfold nearCompensation at hK
    dsimp only [Bind.bind, Option.bind, Pure.pure] at hK
    have hc1 : (1 : I).encloses (1 : ℝ) := by change (Dyadic.point 1).encloses (1 : ℝ); simpa using Dyadic.exact_sound 1
    have hc2 : (2 : I).encloses (2 : ℝ) := by change (Dyadic.point 2).encloses (2 : ℝ); simpa using Dyadic.exact_sound 2
    have hc4 : (4 : I).encloses (4 : ℝ) := by change (Dyadic.point 4).encloses (4 : ℝ); simpa using Dyadic.exact_sound 4
    have hc10 : (c 10).encloses ((1 : ℝ) / 100) := by convert decimal_sound 10 using 1; norm_num
    have hc35 : (c 35).encloses ((35 : ℝ) / 1000) := by simpa using decimal_sound 35
    have hc115 : (c 115).encloses ((115 : ℝ) / 1000) := by simpa using decimal_sound 115
    have hc150 : (c 150).encloses ((15 : ℝ) / 100) := by convert decimal_sound 150 using 1; norm_num
    have hc230 : (c 230).encloses ((23 : ℝ) / 100) := by convert decimal_sound 230 using 1; norm_num
    have hc500 : (c 500).encloses ((1 : ℝ) / 2) := by convert decimal_sound 500 using 1; norm_num
    have h0_e : (0 : I).encloses (0 : ℝ) := by change (Dyadic.point 0).encloses (0 : ℝ); simpa using Dyadic.exact_sound 0
    cases hk : posDiv (O.S.v * O.cy + O.S.b * O.cz - O.S.u * O.cx) (O.S.b * O.cz) with
    | none => simp [hk] at hK
    | some kI =>
      cases hl : posDiv (O.S.v * O.cy + O.S.b * O.cz) (O.S.b * O.cz) with
      | none => simp [hk, hl] at hK
      | some lI =>
        cases hpq : posDiv (O.S.u * O.cx) (O.S.v * O.cy + O.S.b * O.cz) with
        | none => simp [hk, hl, hpq] at hK
        | some pqI =>
          cases hm2 : posDiv (O.S.v * O.cy * (O.S.b * O.cz)) (O.S.v * O.cy + O.S.b * O.cz) with
          | none => simp [hk, hl, hpq, hm2] at hK
          | some m2I =>
            let mI := m2I + c 150
            cases hhx1 : posDiv (2 * mI * kI) (O.S.b * O.cz) with
            | none => simp [hk, hl, hpq, hm2, mI, hhx1] at hK
            | some hx1 =>
              cases hhx2 : posDiv (2 * (O.S.u * O.cx)) (O.S.v * O.cy + O.S.b * O.cz) with
              | none => simp [hk, hl, hpq, hm2, mI, hhx1, hhx2] at hK
              | some hx2 =>
                cases hhd : posDiv (-mI * lI) (O.S.b * O.cz) with
                | none => simp [hk, hl, hpq, hm2, mI, hhx1, hhx2, hhd] at hK
                | some hdI =>
                  cases hhk1 : posDiv mI (sq (O.S.b * O.cz)) with
                  | none => simp [hk, hl, hpq, hm2, mI, hhx1, hhx2, hhd, hhk1] at hK
                  | some hk1 =>
                    cases hhk2 : posDiv 1 (O.S.v * O.cy + O.S.b * O.cz) with
                    | none => simp [hk, hl, hpq, hm2, mI, hhx1, hhx2, hhd, hhk1, hhk2] at hK
                    | some hk2 =>
                      cases hphi : posDiv (sq (hx1 - hx2) + sq hdI) (4 * (c 500 + O.S.H * (hk1 + hk2))) with
                      | none => simp [hk, hl, hpq, hm2, mI, hhx1, hhx2, hhd, hhk1, hhk2, hphi] at hK
                      | some phiI =>
                        simp only [hk, hl, hpq, hm2, mI, hhx1, hhx2, hhd, hhk1, hhk2, hphi, Option.some.injEq] at hK
                        rw [← hK]
                        have hp_e := Dyadic.mul_sound hO_in.hu hO_in.hCx
                        have hq_e := Dyadic.mul_sound hO_in.hv hO_in.hCy
                        have hr_e := Dyadic.mul_sound hO_in.hb hO_in.hCz
                        have hk_e := posDiv_sound hk (Dyadic.sub_sound (Dyadic.add_sound hq_e hr_e) hp_e) hr_e
                        have hl_e := posDiv_sound hl (Dyadic.add_sound hq_e hr_e) hr_e
                        have hm1_e := Dyadic.mul_sound hp_e (Dyadic.sub_sound hc1 (posDiv_sound hpq hp_e (Dyadic.add_sound hq_e hr_e)))
                        have hm_e := Dyadic.add_sound (posDiv_sound hm2 (Dyadic.mul_sound hq_e hr_e) (Dyadic.add_sound hq_e hr_e)) hc150
                        have hphi_hi_e : (hi phiI).encloses D.phiR := by
                          obtain ⟨hOS, hOcx, hOcy, hOcz⟩ := prepare_fields hO
                          have hk_eq := posDiv_eq_some hk
                          have hl_eq := posDiv_eq_some hl
                          have hm2_eq := posDiv_eq_some hm2
                          have hphi_eq : phiI = Dyadic.div (Dyadic.add
                              (Dyadic.squareInterval (Dyadic.sub (Dyadic.div (Dyadic.mul (Dyadic.mul (Dyadic.point 2) mI) kI) (O.S.b * O.cz))
                                (Dyadic.div (Dyadic.mul (Dyadic.point 2) (O.S.u * O.cx)) (O.S.v * O.cy + O.S.b * O.cz))))
                              (Dyadic.squareInterval (Dyadic.div (Dyadic.mul (Dyadic.neg mI) lI) (O.S.b * O.cz))))
                              (Dyadic.mul (Dyadic.point 4) (Dyadic.add (c 500) (Dyadic.mul O.S.H
                                (Dyadic.add (Dyadic.div mI (Dyadic.squareInterval (O.S.b * O.cz)))
                                  (Dyadic.div (Dyadic.point 1) (O.S.v * O.cy + O.S.b * O.cz)))))) := by
                            rw [posDiv_eq_some hphi, posDiv_eq_some hhx1, posDiv_eq_some hhx2,
                              posDiv_eq_some hhd, posDiv_eq_some hhk1, posDiv_eq_some hhk2]
                            rfl
                          rw [hphi_eq, show mI = m2I + c 150 from rfl, hk_eq, hl_eq, hm2_eq, hOS, hOcx, hOcy, hOcz, hS_eq]
                          exact D.phi_enc
                        have hmagH := Dyadic.exactTick_sound (mag O.S.H).hi
                        have hHle : |horizontalH ra rb ru rv x y z| ≤ Dyadic.tickValue (mag O.S.H).hi := mag_le hO_in.hH
                        have hpos_hp : (rel (hi (mag O.S.H))).encloses (max (horizontalH ra rb ru rv x y z) 0) :=
                          rel_sound hmagH (le_max_right _ _) (max_le ((le_abs_self _).trans hHle) ((abs_nonneg _).trans hHle))
                        have hneg_hp : (rel (hi (mag O.S.H))).encloses (max (-horizontalH ra rb ru rv x y z) 0) :=
                          rel_sound hmagH (le_max_right _ _) (max_le ((neg_le_abs _).trans hHle) ((abs_nonneg _).trans hHle))
                        have hhp_e := Dyadic.mul_sound hpos_hp hphi_hi_e
                        have hhn_e := Dyadic.mul_sound hneg_hp hphi_hi_e
                        have hdbcz := Dyadic.mul_sound hc10 hO_in.hCz
                        have hP0_e := Dyadic.add_sound (Dyadic.add_sound (Dyadic.sub_sound hm1_e (Dyadic.mul_sound hm_e (Dyadic.squareInterval_sound hk_e))) hc35) hhp_e
                        have hP2_e := Dyadic.add_sound hc230 hhp_e
                        have hP4_e := Dyadic.div_sound (by decide) (Dyadic.mul_sound (Dyadic.mul_sound hm_e hk_e) hl_e) hc2
                        have hN0_e := Dyadic.add_sound (Dyadic.add_sound hc35 hhn_e) hdbcz
                        have hN1_e := Dyadic.add_sound (Dyadic.neg_sound hc115) hdbcz
                        have hN2_e := Dyadic.add_sound (Dyadic.add_sound hc230 hhn_e) hdbcz
                        have hN5_e := Dyadic.div_sound (by decide) (Dyadic.mul_sound (Dyadic.neg_sound hm_e) hl_e) hc2
                        have hB_d := Dyadic.neg_sound hc10
                        refine ⟨?_, ?_, ?_⟩
                        · intro j; rw [D.Pdef]; fin_cases j
                          · exact hP0_e
                          · exact hc35
                          · exact hP2_e
                          · exact h0_e
                          · dsimp only [coeff, Matrix.cons_val_four, Matrix.cons_val]; exact hP4_e
                          · exact h0_e
                        · intro j; rw [D.Ndef]; fin_cases j
                          · dsimp only [coeff, Matrix.cons_val_zero]; rw [show Real.cos z / 100 = (1 : ℝ) / 100 * Real.cos z by ring]; exact hN0_e
                          · dsimp only [coeff, Matrix.cons_val_one, Matrix.cons_val]; rw [show (-115 : ℝ) / 1000 + Real.cos z / 100 = -(115 / 1000) + 1 / 100 * Real.cos z by ring]; exact hN1_e
                          · dsimp only [coeff, Matrix.cons_val_two, Matrix.cons_val]; rw [show Real.cos z / 100 = (1 : ℝ) / 100 * Real.cos z by ring]; exact hN2_e
                          · exact h0_e
                          · exact h0_e
                          · dsimp only [coeff, Matrix.cons_val]; exact hN5_e
                        · intro j; rw [D.Bdef]; fin_cases j
                          · dsimp only [coeff, Matrix.cons_val_zero]; rw [neg_div]; exact hB_d
                          · dsimp only [coeff, Matrix.cons_val_one, Matrix.cons_val]; rw [neg_div]; exact hB_d
                          · dsimp only [coeff, Matrix.cons_val_two, Matrix.cons_val]; rw [neg_div]; exact hB_d
                          · exact h0_e
                          · exact h0_e
                          · exact h0_e
  by_cases hn49 : n ≤ 49
  · exact pureFinPass_near_sound hO_in' hQ hreg hN (hBo ▸ hBp) (hBo ▸ hBr) (hBo ▸ hBcv) (hBo ▸ hBsv)
      (hBo ▸ hBt6) (hBo ▸ hBt5) (hBo ▸ hBw2)
      hK_enc.1 hK_enc.2.1 hK_enc.2.2 (hBo ▸ hu1) (hBo ▸ hv1) pc nc (hBo ▸ hpc) (hBo ▸ hnc)
      (hBK.symm ▸ hJ4_eq) hp4_nn hd4_nn hfin n hn2 hn49
  · exact pureTailPass_near_sound hO_in' hQ hreg hN (hBo ▸ hBp) (hBo ▸ hBr) (hBo ▸ hBcv) (hBo ▸ hBsv)
      (hBo ▸ hBt6) (hBo ▸ hBt5)
      hK_enc.1 hK_enc.2.1 hK_enc.2.2 (hBo ▸ hu1) (hBo ▸ hv1) pc nc (hBo ▸ hpc) (hBo ▸ hnc)
      (hBK.symm ▸ hJ4_eq) hd4_nn htail n (by omega)

end Sphere.Proofs.M721Work.TickForce
