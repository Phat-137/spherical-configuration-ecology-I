-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/Compose.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereWork.M341.Core.Cert

/-!
# M341 checker composition

Pure `Option` composition of the executable checker `chkOpt`.  The semantic
stage lemmas are required only for the canonical parameters
`d = b.d`, `H = 1 - d`, `L2 = 2*d*H` produced by `chkOpt`; this file folds
them through `chkRounds`.
-/

namespace Sphere.Work.M341.Far.Cert

/-- The initial `L` reset of `chkOpt`, keeping all other fields. -/
def initL (v : Box) : Box :=
  let d := v.d
  let H := isub (cI 1) d
  let L2 := imul (imul (cI 2) d) H
  let x0 := { v.x with L := ⟨0, (imul half L2).r⟩ }
  let y0 := { v.y with L := ⟨(imul half L2).l, L2.r⟩ }
  { v with x := x0, y := y0 }

theorem chkOpt_eq (v : Box) (rounds : Nat) (split : Bool) :
    chkOpt v rounds split =
      chkRounds v.d (isub (cI 1) v.d)
        (imul (imul (cI 2) v.d) (isub (cI 1) v.d)) rounds (initL v) split := rfl

theorem chkRound_d {d H L2 : I} {b b' : Box}
    (h : chkRound d H L2 b = some b') : b'.d = b.d := by
  unfold chkRound at h
  simp only [bind, Option.bind] at h
  repeat (split at h <;> try simp_all)
  rcases h with ⟨_, _, hb⟩
  rw [← hb]

/-- Guarded composition of `chkRounds` from canonical-parameter stage lemmas. -/
theorem chkRounds_sound_on
    (P : Box → Prop)
    (feasible : (Fin 13 → ℝ) → Prop) (Rel : Box → (Fin 13 → ℝ) → Prop)
    (hstepNone : ∀ (d H L2 : I) (b : Box) (z : Fin 13 → ℝ),
      d = b.d → H = isub (cI 1) d → L2 = imul (imul (cI 2) d) H →
      P b → feasible z → Rel b z → chkRound d H L2 b = none → False)
    (hstepSome : ∀ (d H L2 : I) (b b' : Box) (z : Fin 13 → ℝ),
      d = b.d → H = isub (cI 1) d → L2 = imul (imul (cI 2) d) H →
      P b → feasible z → Rel b z → chkRound d H L2 b = some b' →
      P b' ∧ Rel b' z)
    (hfinalNone : ∀ (d H : I) (b : Box) (z : Fin 13 → ℝ),
      d = b.d → H = isub (cI 1) d →
      P b → feasible z → Rel b z → chkFinal d H b = none → False)
    (d H L2 : I) (rounds : Nat) :
    ∀ (b : Box) (z : Fin 13 → ℝ),
      P b → d = b.d → H = isub (cI 1) d → L2 = imul (imul (cI 2) d) H →
      feasible z → Rel b z → chkRounds d H L2 rounds b false = none → False := by
  induction rounds with
  | zero =>
      intro b z hPb hd hH hL2 hfeas hrel h
      rw [chkRounds.eq_1] at h
      simp only [Bool.false_eq_true, ite_false] at h
      exact hfinalNone d H b z hd hH hPb hfeas hrel h
  | succ n ih =>
      intro b z hPb hd hH hL2 hfeas hrel h
      rw [chkRounds.eq_2] at h
      simp only [bind, Option.bind] at h
      cases hstep : chkRound d H L2 b with
      | none =>
          rw [hstep] at h
          exact hstepNone d H L2 b z hd hH hL2 hPb hfeas hrel hstep
      | some b' =>
          rw [hstep] at h
          simp only at h
          obtain ⟨hPb', hrel'⟩ :=
            hstepSome d H L2 b b' z hd hH hL2 hPb hfeas hrel hstep
          have hd' : d = b'.d := hd.trans (chkRound_d hstep).symm
          exact ih b' z hPb' hd' hH hL2 hfeas hrel' h

/-- Guarded composition theorem. -/
theorem chkOpt_sound_of_stage_on
    (P : Box → Prop)
    (feasible : (Fin 13 → ℝ) → Prop) (Inside : Box → (Fin 13 → ℝ) → Prop)
    (Rel : Box → (Fin 13 → ℝ) → Prop)
    (hPinit : ∀ B : Box, P B → P (initL B))
    (hinit : ∀ (v : Box) (z : Fin 13 → ℝ),
      P v → feasible z → Inside v z → Rel (initL v) z)
    (hstepNone : ∀ (d H L2 : I) (b : Box) (z : Fin 13 → ℝ),
      d = b.d → H = isub (cI 1) d → L2 = imul (imul (cI 2) d) H →
      P b → feasible z → Rel b z → chkRound d H L2 b = none → False)
    (hstepSome : ∀ (d H L2 : I) (b b' : Box) (z : Fin 13 → ℝ),
      d = b.d → H = isub (cI 1) d → L2 = imul (imul (cI 2) d) H →
      P b → feasible z → Rel b z → chkRound d H L2 b = some b' →
      P b' ∧ Rel b' z)
    (hfinalNone : ∀ (d H : I) (b : Box) (z : Fin 13 → ℝ),
      d = b.d → H = isub (cI 1) d →
      P b → feasible z → Rel b z → chkFinal d H b = none → False) :
    ∀ (B : Box) (t : Nat) (z : Fin 13 → ℝ),
      P B → (chkOpt B t false).isNone = true → feasible z → Inside B z → False := by
  intro B t z hPB hnone hfeas hins
  have hPinitB : P (initL B) := hPinit B hPB
  have hrel' : Rel (initL B) z := hinit B z hPB hfeas hins
  have hnone' : chkRounds B.d (isub (cI 1) B.d)
      (imul (imul (cI 2) B.d) (isub (cI 1) B.d)) t (initL B) false = none := by
    rw [← chkOpt_eq]
    simpa using hnone
  exact chkRounds_sound_on P feasible Rel hstepNone hstepSome hfinalNone
    B.d (isub (cI 1) B.d) (imul (imul (cI 2) B.d) (isub (cI 1) B.d)) t
    (initL B) z hPinitB (by simp [initL]) rfl rfl hfeas hrel' hnone'

end Sphere.Work.M341.Far.Cert
