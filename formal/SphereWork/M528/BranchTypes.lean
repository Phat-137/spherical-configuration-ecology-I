import SphereTasks.Part5
import SphereWork.M528.M102Aux
import SphereWork.M528.M517Aux
import SphereWork.M528.M531Aux
import SphereWork.M528.GroupOrder
import SphereWork.M528.M527.VertexCap

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter

namespace Sphere.Proofs
namespace M528Work
open Sphere Sphere.Tasks
open Sphere.Proofs.M527Work Sphere.Proofs.M531Work Sphere.Proofs.M517Aux

/-! ### Vertex branch: group and orbit computation -/

private lemma tag1_cases {a b : Fin 7} (h : tags a b = 1) :
    (a = 2 ∧ b = 5) ∨ (a = 5 ∧ b = 2) := by
  fin_cases a <;> fin_cases b <;> simp [tags] at h ⊢

private lemma tag2_cases {a b : Fin 7} (h : tags a b = 2) :
    (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) := by
  fin_cases a <;> fin_cases b <;> simp [tags] at h ⊢

private lemma tag5_cases {a b : Fin 7} (h : tags a b = 5) :
    (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) := by
  fin_cases a <;> fin_cases b <;> simp [tags] at h ⊢

private lemma tag6_cases {a b : Fin 7} (h : tags a b = 6) :
    (a = 4 ∧ b = 6) ∨ (a = 6 ∧ b = 4) := by
  fin_cases a <;> fin_cases b <;> simp [tags] at h ⊢

private lemma tag0_cases {a b : Fin 7} (h : tags a b = 0) :
    (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 1) ∨
      (a = 3 ∧ b = 6) ∨ (a = 6 ∧ b = 3) := by
  fin_cases a <;> fin_cases b <;> simp [tags] at h ⊢

private def permR : Equiv.Perm (Fin 7) where
  toFun := ![0, 3, 2, 1, 6, 5, 4]
  invFun := ![0, 3, 2, 1, 6, 5, 4]
  left_inv := by decide
  right_inv := by decide

private lemma tags_aut_eq (σ : Equiv.Perm (Fin 7))
    (h : ∀ i j, tags (σ i) (σ j) = tags i j) :
    σ = 1 ∨ σ = permR := by
  have hpair1 : σ 2 = 2 ∧ σ 5 = 5 := by
    have h1 := tag1_cases (h 2 5)
    have h2 := tag2_cases (h 0 2)
    rcases h1 with h | h
    · exact h
    · exfalso
      rcases h2 with h2 | h2
      · rw [h.1] at h2; norm_num at h2
      · rw [h.1] at h2; norm_num at h2
  have hσ0 : σ 0 = 0 := by
    have h2 := tag2_cases (h 0 2)
    rcases h2 with h2 | h2
    · exact h2.1
    · have h22 : σ 2 = 0 := h2.2
      rw [hpair1.1] at h22; norm_num at h22
  have hσ1 : (σ 1 = 1 ∧ σ 3 = 3) ∨ (σ 1 = 3 ∧ σ 3 = 1) := by
    have h3 := tag5_cases (h 1 3)
    rcases h3 with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hσ4 : (σ 4 = 4 ∧ σ 6 = 6) ∨ (σ 4 = 6 ∧ σ 6 = 4) := by
    have h4 := tag6_cases (h 4 6)
    rcases h4 with h | h
    · exact Or.inl h
    · exact Or.inr h
  have h0 := tag0_cases (h 1 4)
  rcases hσ1 with ⟨h1', h3'⟩ | ⟨h1', h3'⟩
  · rcases hσ4 with ⟨h4', h6'⟩ | ⟨h4', h6'⟩
    · left
      ext i
      fin_cases i <;> simp [hσ0, hpair1.1, hpair1.2, h1', h3', h4', h6']
    · exfalso
      rcases h0 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp_all
  · rcases hσ4 with ⟨h4', h6'⟩ | ⟨h4', h6'⟩
    · exfalso
      rcases h0 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp_all
    · right
      ext i
      fin_cases i <;> simp [permR, hσ0, hpair1.1, hpair1.2, h1', h3', h4', h6']

-- Coordinate form of the vertex reflection.
private def axisA (w : ℝ) : ℝ := 2 * Real.pi / 3 - 2 * w

private lemma turn_axis_north (a : ℝ) :
    turn a (-1) 1 (xyz 0 0 1) = xyz 0 0 1 := by
  ext k; fin_cases k <;> simp [turn, xyz]

private lemma vertex_reflection_coord (δ : ℝ) :
    let w := vertexWidth δ
    let M := codeM + δ
    let V := gapLine M (-w)
    (∀ i, turn (axisA w) (-1) 1 (V i) = V (permR i)) ∧
    V 0 = xyz 0 0 1 ∧ V 1 = polar M 0 ∧
    V 3 = polar M (2 * Real.pi / 3 - 2 * w) ∧ V 5 = polar M (4 * Real.pi / 3 - w) ∧
    V 2 = polar (-ringDepth M (vertexGaps δ) 0) (Real.pi / 3 - w) ∧
    V 4 = polar (-ringDepth M (vertexGaps δ) 1) (Real.pi - 3 * w / 2) ∧
    V 6 = polar (-ringDepth M (vertexGaps δ) 2) (5 * Real.pi / 3 - w / 2) := by
  intro w M V
  have hV : V = gapPoints M (vertexGaps δ) := by
    dsimp [V]
    exact (vertexGaps_line M δ).symm
  have hz : vertexGaps δ = ![-2 * w, w, w] := by
    simp [vertexGaps, facetPoint, w]
    ring_nf
  have hgz0 : gapAngle (vertexGaps δ) 0 = 2 * Real.pi / 3 - 2 * w := by
    simp [gapAngle, vertexGaps, facetPoint]
    dsimp only [w]
    ring_nf
  have hgz1 : gapAngle (vertexGaps δ) 1 = 2 * Real.pi / 3 + w := by
    simp [gapAngle, vertexGaps, facetPoint]
    dsimp only [w]
  have hgz2 : gapAngle (vertexGaps δ) 2 = 2 * Real.pi / 3 + w := by
    simp [gapAngle, vertexGaps, facetPoint]
    dsimp only [w]
  have h0 : V 0 = xyz 0 0 1 := by rw [hV]; exact gapP0 M _
  have h1 : V 1 = polar M 0 := by rw [hV]; exact gapU0 M _
  have h2 : V 2 = polar (-ringDepth M (vertexGaps δ) 0) (Real.pi / 3 - w) := by
    rw [hV, gapL0, hgz0]
    apply congrArg (polar (-ringDepth M (vertexGaps δ) 0))
    ring
  have h3 : V 3 = polar M (2 * Real.pi / 3 - 2 * w) := by
    rw [hV, gapU1, hgz0]
  have h4 : V 4 = polar (-ringDepth M (vertexGaps δ) 1) (Real.pi - 3 * w / 2) := by
    rw [hV, gapL1, hgz0, hgz1]
    apply congrArg (polar (-ringDepth M (vertexGaps δ) 1))
    ring
  have h5 : V 5 = polar M (4 * Real.pi / 3 - w) := by
    rw [hV, gapU2, hgz0, hgz1]
    apply congrArg (polar M)
    ring
  have h6 : V 6 = polar (-ringDepth M (vertexGaps δ) 2) (5 * Real.pi / 3 - w / 2) := by
    rw [hV, gapL2, hgz0, hgz1, hgz2]
    apply congrArg (polar (-ringDepth M (vertexGaps δ) 2))
    ring
  refine ⟨?_, h0, h1, h3, h5, h2, h4, h6⟩
  intro i
  have ha : axisA w = 2 * Real.pi / 3 - 2 * w := rfl
  have hrd : ringDepth M (vertexGaps δ) 2 = ringDepth M (vertexGaps δ) 1 := by
    simp [ringDepth, gapAngle, vertexGaps, facetPoint]
  fin_cases i
  · change turn (axisA w) (-1) 1 (V 0) = V (permR 0)
    rw [show permR 0 = 0 by decide, h0, turn_axis_north]
  · change turn (axisA w) (-1) 1 (V 1) = V (permR 1)
    rw [show permR 1 = 3 by decide, h1, h3, turn_polar_neg]
    apply congrArg (polar M)
    rw [ha]; ring
  · change turn (axisA w) (-1) 1 (V 2) = V (permR 2)
    rw [show permR 2 = 2 by decide, h2, turn_polar_neg]
    apply congrArg (polar (-ringDepth M (vertexGaps δ) 0))
    rw [ha]; ring
  · change turn (axisA w) (-1) 1 (V 3) = V (permR 3)
    rw [show permR 3 = 1 by decide, h3, h1, turn_polar_neg]
    apply congrArg (polar M)
    rw [ha]; ring
  · change turn (axisA w) (-1) 1 (V 4) = V (permR 4)
    rw [show permR 4 = 6 by decide, h4, h6, turn_polar_neg, hrd]
    rw [show axisA w - (Real.pi - 3 * w / 2) = (5 * Real.pi / 3 - w / 2) - 2 * Real.pi by
      simp [ha]; ring]
    exact polar_sub_two_pi _ _
  · change turn (axisA w) (-1) 1 (V 5) = V (permR 5)
    rw [show permR 5 = 5 by decide, h5, turn_polar_neg]
    rw [show axisA w - (4 * Real.pi / 3 - w) = (4 * Real.pi / 3 - w) - 2 * Real.pi by
      simp [ha]; ring]
    exact polar_sub_two_pi _ _
  · change turn (axisA w) (-1) 1 (V 6) = V (permR 6)
    rw [show permR 6 = 4 by decide, h6, h4, turn_polar_neg, hrd]
    rw [show axisA w - (5 * Real.pi / 3 - w / 2) = (Real.pi - 3 * w / 2) - 2 * Real.pi by
      simp [ha]; ring]
    exact polar_sub_two_pi _ _


private lemma fullRank_coords (V : Points 7) (M θ : ℝ)
    (h0 : V 0 = xyz 0 0 1) (h1 : V 1 = polar M 0) (h3 : V 3 = polar M θ)
    (hM0 : 0 < M) (hM1 : M < 1) (hsin : Real.sin θ ≠ 0) : FullRank V := by
  let r := Real.sqrt (1 - M ^ 2)
  have hr0 : 0 < r := by
    dsimp [r]
    exact Real.sqrt_pos.mpr (by nlinarith)
  let S := Submodule.span ℝ (Set.range V)
  have hV0 : V 0 ∈ S := Submodule.subset_span ⟨0, rfl⟩
  have hV1 : V 1 ∈ S := Submodule.subset_span ⟨1, rfl⟩
  have hV3 : V 3 ∈ S := Submodule.subset_span ⟨3, rfl⟩
  have he3 : xyz 0 0 1 ∈ S := by rwa [← h0]
  have hr0' : Real.sqrt (1 - M ^ 2) ≠ 0 := by
    exact (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have he1 : xyz 1 0 0 ∈ S := by
    have hm := Submodule.smul_mem S r⁻¹ (Submodule.sub_mem S hV1 (Submodule.smul_mem S M hV0))
    convert hm using 1
    ext k
    fin_cases k <;> simp [h1, h0, polar, xyz, r]
    all_goals field_simp [hr0']
    all_goals ring
  have hbase : V 3 - M • V 0 - Real.cos θ • (V 1 - M • V 0) =
      (r * Real.sin θ) • xyz 0 1 0 := by
    ext k
    fin_cases k <;> simp [h3, h1, h0, polar, xyz, r]
    all_goals ring
  have he2 : xyz 0 1 0 ∈ S := by
    have hcoef : (r * Real.sin θ) ≠ 0 := mul_ne_zero hr0.ne' hsin
    have hmem := Submodule.smul_mem S (r * Real.sin θ)⁻¹
      (Submodule.sub_mem S (Submodule.sub_mem S hV3 (Submodule.smul_mem S M hV0))
        (Submodule.smul_mem S (Real.cos θ) (Submodule.sub_mem S hV1 (Submodule.smul_mem S M hV0))))
    have heq : (r * Real.sin θ)⁻¹ •
        (V 3 - M • V 0 - Real.cos θ • (V 1 - M • V 0)) = xyz 0 1 0 := by
      rw [hbase, smul_smul, inv_mul_cancel₀ hcoef, one_smul]
    rwa [heq] at hmem
  change Submodule.span ℝ (Set.range V) = ⊤
  rw [eq_top_iff]
  intro p hp
  have hpdecomp : p = p 0 • xyz 1 0 0 + p 1 • xyz 0 1 0 + p 2 • xyz 0 0 1 := by
    apply PiLp.ext
    intro k
    fin_cases k <;> simp [xyz]
  rw [hpdecomp]
  exact Submodule.add_mem S
    (Submodule.add_mem S (Submodule.smul_mem S _ he1) (Submodule.smul_mem S _ he2))
    (Submodule.smul_mem S _ he3)

private lemma reflect_rot_comm (b : ℝ) (p : E) :
    turn 0 (-1) 1 (turn b 1 1 p) = turn (-b) 1 1 (turn 0 (-1) 1 p) := by
  ext k
  fin_cases k <;> simp [turn, xyz, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg] <;> ring

private lemma turn_conj_reflect (a : ℝ) (p : E) :
    turn (-a / 2) 1 1 (turn a (-1) 1 (turn (a / 2) 1 1 p)) = turn 0 (-1) 1 p := by
  rw [turn_neg_comp]
  calc turn (-a / 2) 1 1 (turn a 1 1 (turn 0 (-1) 1 (turn (a / 2) 1 1 p)))
      = turn ((-a / 2) + a) 1 1 (turn 0 (-1) 1 (turn (a / 2) 1 1 p)) := by
        exact (turn_add_pos (-a / 2) a _).symm
    _ = turn (a / 2) 1 1 (turn 0 (-1) 1 (turn (a / 2) 1 1 p)) := by ring_nf
    _ = turn (a / 2) 1 1 (turn (-(a / 2)) 1 1 (turn 0 (-1) 1 p)) := by
        rw [reflect_rot_comm]
    _ = turn ((a / 2) + -(a / 2)) 1 1 (turn 0 (-1) 1 p) := by
        exact (turn_add_pos (a / 2) (-(a / 2)) _).symm
    _ = turn 0 (-1) 1 p := by
        have h0 : (a / 2) + -(a / 2) = (0 : ℝ) := by ring
        rw [h0]
        exact turn_zero_pos _


private lemma turn_add_cancel (a : ℝ) (p : E) : turn (-a) 1 1 (turn a 1 1 p) = p := by
  rw [← turn_add_pos (-a) a p]
  have h : (-a) + a = (0 : ℝ) := by ring
  rw [h, turn_zero_pos]

private lemma turn_add_cancel' (a : ℝ) (p : E) : turn a 1 1 (turn (-a) 1 1 p) = p := by
  rw [← turn_add_pos a (-a) p]
  have h : a + (-a) = (0 : ℝ) := by ring
  rw [h, turn_zero_pos]

private noncomputable def rotO (θ : ℝ) : O :=
  LinearIsometryEquiv.mk
    { toFun := turn θ 1 1
      invFun := turn (-θ) 1 1
      left_inv := turn_add_cancel θ
      right_inv := turn_add_cancel' θ
      map_add' := fun p q => by ext k; fin_cases k <;> simp [turn, xyz] <;> ring
      map_smul' := fun r p => by ext k; fin_cases k <;> simp [turn, xyz] <;> ring }
    (fun p => turn_norm θ 1 (Or.inl rfl) p)

private lemma coe_rotO (θ : ℝ) : ⇑(rotO θ) = turn θ 1 1 := rfl
private lemma coe_rotO_symm (θ : ℝ) : ⇑((rotO θ).symm) = turn (-θ) 1 1 := rfl

private noncomputable def reflO (a : ℝ) : O := turnO a (-1) (Or.inr rfl)
private lemma coe_reflO (a : ℝ) : ⇑(reflO a) = turn a (-1) 1 := rfl

private lemma mem_fullGroup_orth_act (Q : O) {n : ℕ} (X : Points n) (g : E → E) :
    g ∈ FullGroup (fun i => Q (X i)) ↔
      (fun x => Q.symm (g (Q x))) ∈ FullGroup X := by
  have hpres := preserves_conj_iff Q (Y := X) g
  constructor
  · rintro ⟨⟨U, hU⟩, hp⟩
    refine ⟨⟨Q.trans (U.trans Q.symm), ?_⟩, ?_⟩
    · funext x
      change Q.symm (U (Q x)) = Q.symm (g (Q x))
      rw [hU]
    · exact hpres.mpr (by simpa [hU, Function.comp_def] using hp)
  · rintro ⟨⟨V, hV⟩, hp⟩
    refine ⟨⟨Q.symm.trans (V.trans Q), ?_⟩, ?_⟩
    · funext x
      change Q (V (Q.symm x)) = g x
      have hx := congrFun hV (Q.symm x)
      change V (Q.symm x) = Q.symm (g (Q (Q.symm x))) at hx
      rw [hx]
      simp
    · exact hpres.mp (by simpa [hV, Function.comp_def] using hp)

private lemma Cs_eq_pair :
    Cs = {id, ⇑(reflO 0)} := by
  ext g
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases hs with rfl | rfl
    · left
      funext x
      exact turn_zero_pos x
    · right
      rfl
  · rintro (rfl | rfl)
    · refine ⟨1, Or.inl rfl, ?_⟩
      funext x
      exact (turn_zero_pos x).symm
    · exact ⟨-1, Or.inr rfl, rfl⟩

private def Vtx (δ : ℝ) : Points 7 := gapLine (codeM + δ) (-vertexWidth δ)
private noncomputable def reflV (δ : ℝ) : O := reflO (axisA (vertexWidth δ))

set_option maxHeartbeats 800000 in
private lemma vertex_fullGroup {δ : ℝ}
    (hconf : Configuration (Vtx δ))
    (hsep : Separated (gram (Vtx δ) (Equiv.refl _)))
    (hfull : FullRank (Vtx δ))
    (hcoord : ∀ i, turn (axisA (vertexWidth δ)) (-1) 1 (Vtx δ i) = Vtx δ (permR i)) :
    FullGroup (Vtx δ) = {id, ⇑(reflV δ)} := by
  have hRcoe : ⇑(reflV δ) = turn (axisA (vertexWidth δ)) (-1) 1 := coe_reflO _
  have hRmem : ⇑(reflV δ) ∈ FullGroup (Vtx δ) := by
    refine ⟨⟨reflV δ, rfl⟩, ?_⟩
    unfold Preserves
    ext z
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨permR i, ?_⟩
      change Vtx δ (permR i) = ⇑(reflV δ) (Vtx δ i)
      rw [hRcoe]
      exact (hcoord i).symm
    · rintro ⟨i, rfl⟩
      refine ⟨Vtx δ (permR.symm i), ⟨permR.symm i, rfl⟩, ?_⟩
      change ⇑(reflV δ) (Vtx δ (permR.symm i)) = Vtx δ i
      rw [hRcoe, hcoord]
      simp
  have hsub : ∀ g : E → E, g ∈ FullGroup (Vtx δ) → g = id ∨ g = ⇑(reflV δ) := by
    intro g hg
    obtain ⟨⟨U, hU⟩, hp⟩ := hg
    have hp' : U '' Set.range (Vtx δ) = Set.range (Vtx δ) := by
      unfold Preserves at hp
      simpa [hU] using hp
    have hpre : ∀ i : Fin 7, ∃ j : Fin 7, Vtx δ j = U (Vtx δ i) := by
      intro i
      have hmem : U (Vtx δ i) ∈ Set.range (Vtx δ) := by
        rw [← hp']
        exact ⟨Vtx δ i, ⟨i, rfl⟩, rfl⟩
      obtain ⟨j, hj⟩ := hmem
      exact ⟨j, hj⟩
    let pre : Fin 7 → Fin 7 := fun i => Classical.choose (hpre i)
    have hpreV : ∀ i, Vtx δ (pre i) = U (Vtx δ i) := fun i => Classical.choose_spec (hpre i)
    have hpre_inj : Function.Injective pre := by
      intro i j hij
      apply hconf.1
      apply U.injective
      rw [← hpreV i, ← hpreV j, hij]
    have hpre_surj : Function.Surjective pre := by
      intro j
      have hmem : Vtx δ j ∈ U '' Set.range (Vtx δ) := by
        rw [hp']
        exact ⟨j, rfl⟩
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hmem
      refine ⟨i, hconf.1 ?_⟩
      rw [hpreV i]
      exact hi
    let σ : Equiv.Perm (Fin 7) := Equiv.ofBijective pre ⟨hpre_inj, hpre_surj⟩
    have hσV : ∀ i, Vtx δ (σ i) = U (Vtx δ i) := by
      intro i
      change Vtx δ (pre i) = U (Vtx δ i)
      exact hpreV i
    have htag : ∀ i j, tags (σ i) (σ j) = tags i j := by
      intro i j
      by_contra hne
      have hsep' := hsep (σ i) (σ j) i j hne
      apply hsep'
      simp only [gram, Equiv.refl_apply]
      rw [hσV i, hσV j]
      exact U.inner_map_map _ _
    rcases tags_aut_eq σ htag with hσ | hσ
    · left
      have hUI : U = LinearIsometryEquiv.refl ℝ E := by
        apply Sphere.Proofs.verifiedM102.2 7 (Vtx δ) hfull U (LinearIsometryEquiv.refl ℝ E)
        intro i
        have hi := hσV i
        rw [hσ] at hi
        simpa using hi.symm
      rw [← hU, hUI]
      rfl
    · right
      have hUR : U = reflV δ := by
        apply Sphere.Proofs.verifiedM102.2 7 (Vtx δ) hfull U (reflV δ)
        intro i
        have hi := hσV i
        rw [hσ] at hi
        rw [hRcoe]
        exact hi.symm.trans (hcoord i).symm
      rw [← hU, hUR]
  ext g
  constructor
  · intro hg
    rcases hsub g hg with h | h
    · left; exact h
    · right; exact h
  · intro hg
    rcases hg with hg | hg
    · rw [show g = id from hg]
      refine ⟨⟨LinearIsometryEquiv.refl ℝ E, rfl⟩, ?_⟩
      unfold Preserves
      simp
    · rw [show g = ⇑(reflV δ) from hg]
      exact hRmem

private def orbP (k : Fin 7) (i : Fin 5) : Prop :=
  (k = 0 ∧ i = 0) ∨ (k = 2 ∧ i = 1) ∨ (k = 5 ∧ i = 2) ∨
    ((k = 1 ∨ k = 3) ∧ i = 3) ∨ ((k = 4 ∨ k = 6) ∧ i = 4)

private lemma orbP_unique : ∀ k : Fin 7, ∃! i : Fin 5, orbP k i := by
  intro k
  fin_cases k
  · exact ⟨0, by simp [orbP], fun j hj => by fin_cases j <;> simp_all [orbP]⟩
  · exact ⟨3, by simp [orbP], fun j hj => by fin_cases j <;> simp_all [orbP]⟩
  · exact ⟨1, by simp [orbP], fun j hj => by fin_cases j <;> simp_all [orbP]⟩
  · exact ⟨3, by simp [orbP], fun j hj => by fin_cases j <;> simp_all [orbP]⟩
  · exact ⟨4, by simp [orbP], fun j hj => by fin_cases j <;> simp_all [orbP]⟩
  · exact ⟨2, by simp [orbP], fun j hj => by fin_cases j <;> simp_all [orbP]⟩
  · exact ⟨4, by simp [orbP], fun j hj => by fin_cases j <;> simp_all [orbP]⟩

set_option maxHeartbeats 400000 in
private lemma vertex_orbitSizes {δ : ℝ}
    (hconf : Configuration (Vtx δ))
    (hgroup : FullGroup (Vtx δ) = {id, ⇑(reflV δ)})
    (hcoord : ∀ i, turn (axisA (vertexWidth δ)) (-1) 1 (Vtx δ i) = Vtx δ (permR i)) :
    OrbitSizes (Vtx δ) (FullGroup (Vtx δ)) [1, 1, 1, 2, 2] := by
  let G := FullGroup (Vtx δ)
  have hRcoe : ⇑(reflV δ) = turn (axisA (vertexWidth δ)) (-1) 1 := coe_reflO _
  have horb (i : Fin 7) : orbit G (Vtx δ i) = {Vtx δ i, Vtx δ (permR i)} := by
    ext z
    constructor
    · rintro ⟨g, hg, rfl⟩
      have hg' : g = id ∨ g = ⇑(reflV δ) := by
        have := hg
        rw [show G = FullGroup (Vtx δ) from rfl, hgroup] at this
        simpa using this
      rcases hg' with rfl | rfl
      · left; rfl
      · right
        exact hcoord i
    · rintro (rfl | rfl)
      · exact ⟨id, by change id ∈ FullGroup (Vtx δ); rw [hgroup]; simp, rfl⟩
      · refine ⟨⇑(reflV δ), ?_, ?_⟩
        · change ⇑(reflV δ) ∈ FullGroup (Vtx δ); rw [hgroup]; simp
        · exact hcoord i
  have h0 : orbit G (Vtx δ 0) = {Vtx δ 0} := by
    rw [horb 0, show permR 0 = 0 by decide]; simp
  have h2 : orbit G (Vtx δ 2) = {Vtx δ 2} := by
    rw [horb 2, show permR 2 = 2 by decide]; simp
  have h5 : orbit G (Vtx δ 5) = {Vtx δ 5} := by
    rw [horb 5, show permR 5 = 5 by decide]; simp
  have h1 : orbit G (Vtx δ 1) = {Vtx δ 1, Vtx δ 3} := by
    rw [horb 1, show permR 1 = 3 by decide]
  have h4 : orbit G (Vtx δ 4) = {Vtx δ 4, Vtx δ 6} := by
    rw [horb 4, show permR 4 = 6 by decide]
  have h13 : Vtx δ 1 ≠ Vtx δ 3 := fun h => absurd (hconf.1 h) (by decide)
  have h46 : Vtx δ 4 ≠ Vtx δ 6 := fun h => absurd (hconf.1 h) (by decide)
  have hrange : ∀ i, Vtx δ i ∈ Set.range (Vtx δ) := fun i => ⟨i, rfl⟩
  let p : Fin 5 → E := fun i =>
    match i with
    | ⟨0, _⟩ => Vtx δ 0
    | ⟨1, _⟩ => Vtx δ 2
    | ⟨2, _⟩ => Vtx δ 5
    | ⟨3, _⟩ => Vtx δ 1
    | _ => Vtx δ 4
  have hp0 : p 0 = Vtx δ 0 := rfl
  have hp1 : p 1 = Vtx δ 2 := rfl
  have hp2 : p 2 = Vtx δ 5 := rfl
  have hp3 : p 3 = Vtx δ 1 := rfl
  have hp4 : p 4 = Vtx δ 4 := rfl
  refine ⟨p, ?_, ?_⟩
  · intro i
    fin_cases i
    · refine ⟨hrange 0, ?_⟩
      change (orbit G (p 0)).ncard = [1, 1, 1, 2, 2].get 0
      rw [hp0, h0, Set.ncard_singleton]
      rfl
    · refine ⟨hrange 2, ?_⟩
      change (orbit G (p 1)).ncard = [1, 1, 1, 2, 2].get 1
      rw [hp1, h2, Set.ncard_singleton]
      rfl
    · refine ⟨hrange 5, ?_⟩
      change (orbit G (p 2)).ncard = [1, 1, 1, 2, 2].get 2
      rw [hp2, h5, Set.ncard_singleton]
      rfl
    · refine ⟨hrange 1, ?_⟩
      change (orbit G (p 3)).ncard = [1, 1, 1, 2, 2].get 3
      rw [hp3, h1, Set.ncard_pair h13]
      rfl
    · refine ⟨hrange 4, ?_⟩
      change (orbit G (p 4)).ncard = [1, 1, 1, 2, 2].get 4
      rw [hp4, h4, Set.ncard_pair h46]
      rfl
  · intro x hx
    have mem0 : Vtx δ 0 ∈ orbit G (p 0) := by rw [hp0, h0]; simp
    have mem2 : Vtx δ 2 ∈ orbit G (p 1) := by rw [hp1, h2]; simp
    have mem5 : Vtx δ 5 ∈ orbit G (p 2) := by rw [hp2, h5]; simp
    have mem13a : Vtx δ 1 ∈ orbit G (p 3) := by rw [hp3, h1]; simp
    have mem13b : Vtx δ 3 ∈ orbit G (p 3) := by rw [hp3, h1]; simp
    have mem46a : Vtx δ 4 ∈ orbit G (p 4) := by rw [hp4, h4]; simp
    have mem46b : Vtx δ 6 ∈ orbit G (p 4) := by rw [hp4, h4]; simp
    have hmem_iff : ∀ (k : Fin 7) (i : Fin 5),
        Vtx δ k ∈ orbit G (p i) ↔ orbP k i := by
      intro k i
      fin_cases i
      · change Vtx δ k ∈ orbit G (Vtx δ 0) ↔ orbP k 0
        rw [h0]; simp [orbP, hconf.1.eq_iff]
      · change Vtx δ k ∈ orbit G (Vtx δ 2) ↔ orbP k 1
        rw [h2]; simp [orbP, hconf.1.eq_iff]
      · change Vtx δ k ∈ orbit G (Vtx δ 5) ↔ orbP k 2
        rw [h5]; simp [orbP, hconf.1.eq_iff]
      · change Vtx δ k ∈ orbit G (Vtx δ 1) ↔ orbP k 3
        rw [h1]; simp [orbP, hconf.1.eq_iff]
      · change Vtx δ k ∈ orbit G (Vtx δ 4) ↔ orbP k 4
        rw [h4]; simp [orbP, hconf.1.eq_iff]
    obtain ⟨k, rfl⟩ := hx
    obtain ⟨i, hi, huniq⟩ := orbP_unique k
    refine ⟨i, (hmem_iff k i).mpr hi, ?_⟩
    intro j hj
    exact huniq j ((hmem_iff k j).mp hj)


private lemma turn_cancel_half (a : ℝ) (p : E) :
    turn (a / 2) 1 1 (turn (-a / 2) 1 1 p) = p := by
  rw [← turn_add_pos (a / 2) (-a / 2) p]
  have h : a / 2 + -a / 2 = (0 : ℝ) := by ring
  rw [h, turn_zero_pos]

private lemma turn_conj_reflect_symm (a : ℝ) (x : E) :
    turn (a / 2) 1 1 (turn 0 (-1) 1 (turn (-a / 2) 1 1 x)) = turn a (-1) 1 x := by
  have h := turn_conj_reflect a (turn (-a / 2) 1 1 x)
  have hl : turn (a / 2) 1 1 (turn (-a / 2) 1 1 x) = x := turn_cancel_half a x
  rw [hl] at h
  have h2 := congrArg (fun p => turn (a / 2) 1 1 p) h
  have hl2 : turn (a / 2) 1 1 (turn (-a / 2) 1 1 (turn a (-1) 1 x)) = turn a (-1) 1 x :=
    turn_cancel_half a (turn a (-1) 1 x)
  rw [hl2] at h2
  exact h2.symm

set_option maxHeartbeats 600000 in
private lemma fullGroup_after_rot {δ : ℝ}
    (hgroup : FullGroup (Vtx δ) = {id, ⇑(reflV δ)}) :
    FullGroup (fun i => rotO (-(axisA (vertexWidth δ)) / 2) (Vtx δ i)) =
      {id, ⇑(reflO 0)} := by
  let a := axisA (vertexWidth δ)
  let Q := rotO (-a / 2)
  ext g
  rw [mem_fullGroup_orth_act Q (Vtx δ) g]
  have hQ : ⇑Q = turn (-a / 2) 1 1 := coe_rotO _
  have hQs : ⇑Q.symm = turn (a / 2) 1 1 := by
    have h0 := coe_rotO_symm (-a / 2)
    have heq : -(-a / 2) = a / 2 := by ring
    rw [heq] at h0
    exact h0
  have hRcoe : ⇑(reflV δ) = turn a (-1) 1 := coe_reflO _
  have hmemV : (fun x => Q.symm (g (Q x))) ∈ FullGroup (Vtx δ) ↔
      g = id ∨ g = ⇑(reflO 0) := by
    rw [hgroup]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h)
      · left
        funext x
        have hx := congrFun h (Q.symm x)
        simp only [id_eq] at hx
        have hx' : Q.symm (g x) = Q.symm x := by
          simpa [Q.apply_symm_apply] using hx
        have h2 := Q.symm.injective hx'
        simpa using h2
      · right
        funext x
        have hx := congrFun h (Q.symm x)
        have hx' : Q.symm (g x) = turn a (-1) 1 (Q.symm x) := by
          simpa [hRcoe, Q.apply_symm_apply] using hx
        have hq := congrArg (fun y => Q y) hx'
        have hq' : g x = Q (turn a (-1) 1 (Q.symm x)) := by
          simpa [Q.apply_symm_apply] using hq
        have hc : Q (turn a (-1) 1 (Q.symm x)) = turn 0 (-1) 1 x := by
          simpa [hQ, hQs] using turn_conj_reflect a x
        exact hq'.trans hc
    · rintro (rfl | rfl)
      · left
        funext x
        exact Q.symm_apply_apply x
      · right
        funext x
        change Q.symm (turn 0 (-1) 1 (Q x)) = ⇑(reflV δ) x
        rw [hRcoe]
        have hc := turn_conj_reflect_symm a x
        have hQx : Q x = turn (-a / 2) 1 1 x := by rw [hQ]
        rw [hQx]
        have hQs' : ⇑Q.symm = turn (a / 2) 1 1 := hQs
        rw [hQs']
        exact hc
  exact hmemV

set_option maxHeartbeats 800000 in
theorem eventually_hasType_vertex :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), HasType (Vtx δ) Cs [1, 1, 1, 2, 2] := by
  have hvconf : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Configuration (Vtx δ) := by
    filter_upwards [vertex_true_cap] with δ h
    have h' := h.1
    simpa [Vtx, vertexGaps_line] using h'
  have hsep : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Separated (gram (Vtx δ) (Equiv.refl _)) :=
    (branchLocal vertexWidth_lim vertexWidth_positive).mono (fun δ h => h.1)
  have hwsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), vertexWidth δ < Real.pi / 6 := by
    have hL := sevenL_pos
    have hbound : ∀ᶠ δ in 𝓝[>] (0 : ℝ), vertexWidth δ / δ < sevenL + 1 :=
      vertexWidth_lim.eventually (Iio_mem_nhds (by linarith))
    have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < Real.pi / (6 * (sevenL + 1)) := by
      apply nhdsWithin_le_nhds
      exact Iio_mem_nhds (by positivity)
    filter_upwards [hbound, hδ, self_mem_nhdsWithin] with δ hb hd hpos
    have hpos' : 0 < δ := hpos
    have hwlt : vertexWidth δ < (sevenL + 1) * δ := (div_lt_iff₀ hpos').mp hb
    have hmul : (sevenL + 1) * δ < (sevenL + 1) * (Real.pi / (6 * (sevenL + 1))) := by
      exact mul_lt_mul_of_pos_left hd (by linarith)
    have heq : (sevenL + 1) * (Real.pi / (6 * (sevenL + 1))) = Real.pi / 6 := by
      field_simp [show sevenL + 1 ≠ 0 by linarith]
    linarith
  have hδsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1/4 := by
    apply nhdsWithin_le_nhds
    exact Iio_mem_nhds (by norm_num)
  filter_upwards [hvconf, hsep, vertexWidth_positive, hwsmall, hδsmall,
    self_mem_nhdsWithin] with δ hconf hsepδ hwpos hwsmallδ hδsmallδ hδpos
  have hδp : 0 < δ := hδpos
  have hwpos' := hwpos
  let w := vertexWidth δ
  let M := codeM + δ
  have hM0 : 0 < M := by dsimp [M]; linarith [codeM_pos]
  have hM1 : M < 1 := by
    dsimp [M]
    have := codeM_quarter
    linarith
  have hθ0 : 0 < 2 * Real.pi / 3 - 2 * w := by
    dsimp [w]
    have hpi := Real.pi_pos
    linarith
  have hθ1 : 2 * Real.pi / 3 - 2 * w < Real.pi := by
    dsimp [w]
    have hpi := Real.pi_pos
    linarith
  have hsin : Real.sin (2 * Real.pi / 3 - 2 * w) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1).ne'
  have hcoordred := vertex_reflection_coord δ
  have hcoord : ∀ i, turn (axisA (vertexWidth δ)) (-1) 1 (Vtx δ i) = Vtx δ (permR i) := by
    simpa [Vtx] using hcoordred.1
  have h0 : Vtx δ 0 = xyz 0 0 1 := by simpa [Vtx, w, M] using hcoordred.2.1
  have h1 : Vtx δ 1 = polar (codeM+δ) 0 := by simpa [Vtx, w, M] using hcoordred.2.2.1
  have h3 : Vtx δ 3 = polar (codeM+δ) (2 * Real.pi / 3 - 2 * w) := by
    simpa [Vtx, w, M] using hcoordred.2.2.2.1
  have hfull : FullRank (Vtx δ) := by
    apply fullRank_coords (Vtx δ) (codeM+δ) (2 * Real.pi / 3 - 2 * w) h0 h1 h3 hM0 hM1 hsin
  have hgroup := vertex_fullGroup hconf hsepδ hfull hcoord
  have horbits := vertex_orbitSizes hconf hgroup hcoord
  refine ⟨?_, horbits⟩
  rw [Cs_eq_pair]
  exact ⟨rotO (-(axisA (vertexWidth δ)) / 2), fullGroup_after_rot hgroup⟩

/-- The mirror-vertex branch has symmetry type `Cs` with orbit sizes
`[1,1,1,2,2]` for all sufficiently small positive relaxation. -/
theorem eventually_hasType_vertex_gap :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      HasType (gapLine (codeM + δ) (-vertexWidth δ)) Cs [1, 1, 1, 2, 2] := by
  filter_upwards [eventually_hasType_vertex] with δ h
  simpa [Vtx] using h

end M528Work
end Sphere.Proofs
