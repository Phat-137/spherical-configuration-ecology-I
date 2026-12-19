import SphereWork.M528.D1.UniformExistence
import SphereWork.M528.M522.Local

/-!
# Connectedness argument for coexistence of two types

For fixed parameters, consider the compact space `K` of unit seven-tuples and
the continuous family of capped energies `E_s`.  If every minimizer of `E_s`
over `K` lies in one of two compact shape balls `K_C`, `K_V`, with a
minimizer in `K_V` at the left endpoint `s1` and a minimizer in `K_C` at the
right endpoint `s2`, then at some intermediate `s` both balls contain
minimizers.
-/

set_option maxHeartbeats 4000000

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Topology

namespace Sphere.Proofs.M528Work.D1

open Sphere Sphere.Tasks
open Sphere.Proofs.M528Work.M522

/-- The compact space of unit seven-tuples. -/
def unitTuples7 : Set (Points 7) := {X | ∀ i, ‖X i‖ = 1}

lemma isCompact_unitTuples7 : IsCompact unitTuples7 := by
  have hsphere : IsCompact {x : E | ‖x‖ = 1} := by
    simpa only [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : E) 1
  exact isCompact_pi_infinite (s := fun _ : Fin 7 => {x : E | ‖x‖ = 1}) (fun _ => hsphere)

/-- A compact closed shape ball inside the unit tuples. -/
def shapeBall7 (Z : Points 7) (ε : ℝ) : Set (Points 7) :=
  unitTuples7 ∩ {X | dist (shape X) (shape Z) ≤ ε}

lemma isCompact_shapeBall7 (Z : Points 7) (ε : ℝ) : IsCompact (shapeBall7 Z ε) :=
  isCompact_unitTuples7.inter_right (isClosed_le (cont_shape_dist Z) continuous_const)

lemma self_mem_shapeBall7 {Z : Points 7} (hZ : Z ∈ unitTuples7) {ε : ℝ} (hε : 0 ≤ ε) :
    Z ∈ shapeBall7 Z ε :=
  ⟨hZ, by simpa using hε⟩

lemma continuousOn_cappedPot_param (m c H : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => cappedPot (softExp p.1) m c H p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  unfold cappedPot
  have hs : ContinuousOn (fun p : ℝ × ℝ => softExp p.1 p.2) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    continuousOn_softExp_param
  have hexp : ContinuousOn (fun p : ℝ × ℝ =>
      c / H * Real.exp (H * (p.2 - m))) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
    refine continuousOn_const.mul (Real.continuous_exp.comp_continuousOn ?_)
    fun_prop
  exact hs.add hexp

/-- Continuity in `(s, X)` of the capped energy for `s > 0`. -/
lemma continuousOn_capEnergy_param (m c H : ℝ) :
    ContinuousOn (fun p : ℝ × Points 7 =>
      Energy (dot (cappedPot (softExp p.1) m c H)) p.2) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  have hg := continuousOn_cappedPot_param m c H
  unfold Energy dot
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
  have hinner : Continuous (fun p : ℝ × Points 7 => ⟪p.2 i, p.2 j⟫) := by
    have h : Continuous (fun X : Points 7 => ⟪X i, X j⟫) :=
      (continuous_apply i).inner (continuous_apply j)
    simpa only [Function.comp_def] using h.comp continuous_snd
  have hpair : Continuous (fun p : ℝ × Points 7 => (p.1, ⟪p.2 i, p.2 j⟫)) :=
    continuous_fst.prodMk hinner
  have H := hg.comp' (s := Set.Ioi (0 : ℝ) ×ˢ Set.univ) (t := Set.Ioi (0 : ℝ) ×ˢ Set.univ)
    hpair.continuousOn (fun p hp => ⟨hp.1, trivial⟩)
  exact H

/-- Continuity of `s ↦ sInf (F s '' S)` for compact `S` and jointly continuous `F`. -/
lemma continuousOn_sInf_compact {s1 s2 : ℝ} {F : ℝ → Points 7 → ℝ} {S : Set (Points 7)}
    (hS : IsCompact S) (hSne : S.Nonempty)
    (hF : ContinuousOn (fun p : ℝ × Points 7 => F p.1 p.2) (Set.Icc s1 s2 ×ˢ S)) :
    ContinuousOn (fun s => sInf (F s '' S)) (Set.Icc s1 s2) := by
  have hK : IsCompact (Set.Icc s1 s2 ×ˢ S) := isCompact_Icc.prod hS
  have hunif := hK.uniformContinuousOn_of_continuous hF
  rw [Metric.continuousOn_iff]
  intro s0 hs0 ε hε
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ, hδb⟩ := hunif (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun s hs hdist => ?_⟩
  have hFt : ∀ t ∈ Set.Icc s1 s2, ContinuousOn (fun X : Points 7 => F t X) S := by
    intro t ht
    have hpair : Continuous (fun X : Points 7 => (t, X)) :=
      continuous_const.prodMk continuous_id
    have H := hF.comp' (s := S) (t := Set.Icc s1 s2 ×ˢ S)
      hpair.continuousOn (fun X hX => ⟨ht, hX⟩)
    exact H
  obtain ⟨x, hxS, hxmin⟩ := hS.exists_sInf_image_eq_and_le hSne (hFt s hs)
  obtain ⟨x', hx'S, hx'min⟩ := hS.exists_sInf_image_eq_and_le hSne (hFt s0 hs0)
  set mx := sInf (F s '' S)
  set mx' := sInf (F s0 '' S)
  have hclose1 : |F s x' - F s0 x'| ≤ ε / 2 := by
    have hdist' : dist (s, x') (s0, x') < δ := by
      simpa [Prod.dist_eq] using hdist
    have := hδb (s, x') ⟨hs, hx'S⟩ (s0, x') ⟨hs0, hx'S⟩ hdist'
    simpa [Real.dist_eq] using this.le
  have hclose2 : |F s x - F s0 x| ≤ ε / 2 := by
    have hdist' : dist (s, x) (s0, x) < δ := by
      simpa [Prod.dist_eq] using hdist
    have := hδb (s, x) ⟨hs, hxS⟩ (s0, x) ⟨hs0, hxS⟩ hdist'
    simpa [Real.dist_eq] using this.le
  have hmx_eq : mx = F s x := hxmin.1
  have hmx'_eq : mx' = F s0 x' := hx'min.1
  have hle1 : mx ≤ mx' + ε / 2 := by
    rw [hmx_eq, hmx'_eq]
    have h1 := hxmin.2 x' hx'S
    have h2 := abs_le.mp hclose1
    linarith
  have hle2 : mx' ≤ mx + ε / 2 := by
    rw [hmx_eq, hmx'_eq]
    have h1 := hx'min.2 x hxS
    have h2 := abs_le.mp hclose2
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The energy family used in the connectedness argument. -/
noncomputable def Fcap (m c H s : ℝ) (X : Points 7) : ℝ :=
  Energy (dot (cappedPot (softExp s) m c H)) X

lemma continuousOn_Fcap_fixed {m c H t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun X : Points 7 => Fcap m c H t X) unitTuples7 := by
  have hpair : Continuous (fun X : Points 7 => (t, X)) :=
    continuous_const.prodMk continuous_id
  have H := (continuousOn_capEnergy_param m c H).comp' (s := unitTuples7)
    (t := Set.Ioi (0 : ℝ) ×ˢ Set.univ) hpair.continuousOn
    (fun X hX => ⟨ht, trivial⟩)
  exact H

lemma sInf_image_eq_of_forall_le {S : Set (Points 7)} {f : Points 7 → ℝ} {X : Points 7}
    (hX : X ∈ S) (hmin : ∀ Y ∈ S, f X ≤ f Y) : sInf (f '' S) = f X := by
  apply le_antisymm
  · exact csInf_le ⟨f X, by rintro _ ⟨Y, hY, rfl⟩; exact hmin Y hY⟩ (Set.mem_image_of_mem f hX)
  · exact le_csInf ⟨f X, ⟨X, hX, rfl⟩⟩ (by rintro _ ⟨Y, hY, rfl⟩; exact hmin Y hY)

lemma le_sInf_image_of_forall_le {S : Set (Points 7)} {f : Points 7 → ℝ} {X : Points 7}
    (hSne : S.Nonempty) (hmin : ∀ Y ∈ S, f X ≤ f Y) : f X ≤ sInf (f '' S) :=
  le_csInf ⟨f hSne.choose, ⟨hSne.choose, hSne.choose_spec, rfl⟩⟩
    (by rintro _ ⟨Y, hY, rfl⟩; exact hmin Y hY)

/-- Connectedness: if every minimizer over unit tuples lies in one of two compact
shape balls, and opposite endpoints have minimizers in different balls, then at
some intermediate exponent both balls contain minimizers. -/
theorem exists_common_minimizer
    {m c H εC εV s1 s2 : ℝ} (hs1 : 0 < s1) (hs12 : s1 ≤ s2)
    {Ccfg Vcfg : Points 7} (hCmem : Ccfg ∈ unitTuples7) (hVmem : Vcfg ∈ unitTuples7)
    (hεC : 0 ≤ εC) (hεV : 0 ≤ εV)
    (hCoverK : ∀ s ∈ Set.Icc s1 s2, ∀ X ∈ unitTuples7,
      (∀ Y ∈ unitTuples7, Fcap m c H s X ≤ Fcap m c H s Y) →
      dist (shape X) (shape Ccfg) ≤ εC ∨ dist (shape X) (shape Vcfg) ≤ εV)
    (hLeft : ∃ X ∈ unitTuples7,
      (∀ Y ∈ unitTuples7, Fcap m c H s1 X ≤ Fcap m c H s1 Y) ∧
      dist (shape X) (shape Vcfg) ≤ εV)
    (hRight : ∃ X ∈ unitTuples7,
      (∀ Y ∈ unitTuples7, Fcap m c H s2 X ≤ Fcap m c H s2 Y) ∧
      dist (shape X) (shape Ccfg) ≤ εC) :
    ∃ s ∈ Set.Icc s1 s2, ∃ X Y : Points 7,
      X ∈ unitTuples7 ∧ Y ∈ unitTuples7 ∧
      (∀ Z ∈ unitTuples7, Fcap m c H s X ≤ Fcap m c H s Z) ∧
      (∀ Z ∈ unitTuples7, Fcap m c H s Y ≤ Fcap m c H s Z) ∧
      dist (shape X) (shape Ccfg) ≤ εC ∧ dist (shape Y) (shape Vcfg) ≤ εV := by
  let SC := shapeBall7 Ccfg εC
  let SV := shapeBall7 Vcfg εV
  have hSC : IsCompact SC := isCompact_shapeBall7 Ccfg εC
  have hSV : IsCompact SV := isCompact_shapeBall7 Vcfg εV
  have hSCne : SC.Nonempty := ⟨Ccfg, self_mem_shapeBall7 hCmem hεC⟩
  have hSVne : SV.Nonempty := ⟨Vcfg, self_mem_shapeBall7 hVmem hεV⟩
  have hIcc_pos : Set.Icc s1 s2 ⊆ Set.Ioi (0 : ℝ) := fun s hs => lt_of_lt_of_le hs1 hs.1
  have hFcontSC : ContinuousOn (fun p : ℝ × Points 7 => Fcap m c H p.1 p.2)
      (Set.Icc s1 s2 ×ˢ SC) :=
    (continuousOn_capEnergy_param m c H).mono fun p hp => ⟨hIcc_pos hp.1, trivial⟩
  have hFcontSV : ContinuousOn (fun p : ℝ × Points 7 => Fcap m c H p.1 p.2)
      (Set.Icc s1 s2 ×ˢ SV) :=
    (continuousOn_capEnergy_param m c H).mono fun p hp => ⟨hIcc_pos hp.1, trivial⟩
  have hCcont : ContinuousOn (fun s => sInf (Fcap m c H s '' SC)) (Set.Icc s1 s2) :=
    continuousOn_sInf_compact hSC hSCne hFcontSC
  have hVcont : ContinuousOn (fun s => sInf (Fcap m c H s '' SV)) (Set.Icc s1 s2) :=
    continuousOn_sInf_compact hSV hSVne hFcontSV
  let D : ℝ → ℝ := fun s => sInf (Fcap m c H s '' SC) - sInf (Fcap m c H s '' SV)
  have hDcont : ContinuousOn D (Set.Icc s1 s2) := hCcont.sub hVcont
  -- endpoint signs
  have hDleft : 0 ≤ D s1 := by
    obtain ⟨X, hXK, hXmin, hXV⟩ := hLeft
    have hXV' : X ∈ SV := ⟨hXK, hXV⟩
    have hsInfV : sInf (Fcap m c H s1 '' SV) = Fcap m c H s1 X :=
      sInf_image_eq_of_forall_le hXV' (fun Y hY => hXmin Y hY.1)
    have hsInfC_ge : Fcap m c H s1 X ≤ sInf (Fcap m c H s1 '' SC) :=
      le_sInf_image_of_forall_le hSCne (fun Y hY => hXmin Y hY.1)
    dsimp [D]
    rw [hsInfV]
    linarith
  have hDright : D s2 ≤ 0 := by
    obtain ⟨X, hXK, hXmin, hXC⟩ := hRight
    have hXC' : X ∈ SC := ⟨hXK, hXC⟩
    have hsInfC : sInf (Fcap m c H s2 '' SC) = Fcap m c H s2 X :=
      sInf_image_eq_of_forall_le hXC' (fun Y hY => hXmin Y hY.1)
    have hsInfV_ge : Fcap m c H s2 X ≤ sInf (Fcap m c H s2 '' SV) :=
      le_sInf_image_of_forall_le hSVne (fun Y hY => hXmin Y hY.1)
    dsimp [D]
    rw [hsInfC]
    linarith
  -- IVT on -D
  have hnegcont : ContinuousOn (fun s => -D s) (Set.Icc s1 s2) := hDcont.neg
  have hzero_between : (-D s1) ≤ 0 ∧ 0 ≤ (-D s2) := by constructor <;> linarith
  obtain ⟨sstar, hsstarI, hsstar0⟩ := intermediate_value_Icc hs12 hnegcont hzero_between
  have hDs : D sstar = 0 := by linarith
  -- extract minimizers in both balls
  have hsstar_pos : 0 < sstar := hIcc_pos hsstarI
  have hcontstar : ContinuousOn (fun X : Points 7 => Fcap m c H sstar X) unitTuples7 :=
    continuousOn_Fcap_fixed hsstar_pos
  obtain ⟨X, hXSC, hXminSC⟩ := hSC.exists_sInf_image_eq_and_le hSCne
    (hcontstar.mono (fun X hX => hX.1))
  obtain ⟨Y, hYSV, hYminSV⟩ := hSV.exists_sInf_image_eq_and_le hSVne
    (hcontstar.mono (fun X hX => hX.1))
  have heq : Fcap m c H sstar X = Fcap m c H sstar Y := by
    have h1 : Fcap m c H sstar X = sInf (Fcap m c H sstar '' SC) := hXminSC.1.symm
    have h2 : Fcap m c H sstar Y = sInf (Fcap m c H sstar '' SV) := hYminSV.1.symm
    have hsub : sInf (Fcap m c H sstar '' SC) - sInf (Fcap m c H sstar '' SV) = 0 := hDs
    linarith
  -- a global minimizer over unit tuples
  obtain ⟨Z0, hZ0K, hZ0min⟩ :=
    isCompact_unitTuples7.exists_sInf_image_eq_and_le ⟨Ccfg, hCmem⟩ hcontstar
  have hZ0min' : ∀ W ∈ unitTuples7, Fcap m c H sstar Z0 ≤ Fcap m c H sstar W :=
    fun W hW => hZ0min.2 W hW
  have hcoverZ0 := hCoverK sstar hsstarI Z0 hZ0K hZ0min'
  have hXmin : ∀ Z ∈ unitTuples7, Fcap m c H sstar X ≤ Fcap m c H sstar Z := by
    intro Z hZ
    rcases hcoverZ0 with hZ0C | hZ0V
    · have hZ0SC : Z0 ∈ SC := ⟨hZ0K, hZ0C⟩
      exact le_trans (hXminSC.2 Z0 hZ0SC) (hZ0min' Z hZ)
    · have hZ0SV : Z0 ∈ SV := ⟨hZ0K, hZ0V⟩
      exact le_trans (le_of_eq heq) (le_trans (hYminSV.2 Z0 hZ0SV) (hZ0min' Z hZ))
  have hYmin : ∀ Z ∈ unitTuples7, Fcap m c H sstar Y ≤ Fcap m c H sstar Z := by
    intro Z hZ
    rcases hcoverZ0 with hZ0C | hZ0V
    · have hZ0SC : Z0 ∈ SC := ⟨hZ0K, hZ0C⟩
      exact le_trans (le_of_eq heq.symm) (le_trans (hXminSC.2 Z0 hZ0SC) (hZ0min' Z hZ))
    · have hZ0SV : Z0 ∈ SV := ⟨hZ0K, hZ0V⟩
      exact le_trans (hYminSV.2 Z0 hZ0SV) (hZ0min' Z hZ)
  exact ⟨sstar, hsstarI, X, Y, hXSC.1, hYSV.1, hXmin, hYmin, hXSC.2, hYSV.2⟩

end Sphere.Proofs.M528Work.D1
