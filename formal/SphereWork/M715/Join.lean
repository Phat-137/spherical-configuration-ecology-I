import SphereWork.M715.Mixed
namespace Sphere.M715
open Sphere.Tasks

/-- All quantities computed after reading one ordinary witness byte. -/
structure Enclosed (v : Witness) (x : Params) (B L z dk e : ℝ) (sp sy : Bool) : Prop where
  order : v.ord.Has (packetFor x B (-x 3*L) z dk e sp sy)
    (B0F (1-x 4) (x 5) z dk) (B1F (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) B L z dk e)
  pairs : v.atK.Has (packetFor x B (-x 3*L) z dk e sp sy)

def accepted (large : Bool) (s : Set Params) (code : ℕ) : Prop :=
  ∃ p : Box36, (∀ x ∈ s, holds p x) ∧ s ⊆ rootSet large ∧
   ((code = 1 ∧ pruneOK p large = true) ∨
    (code = 2 ∧ ∃ ws : Fin 4 → Option Witness,
      (∀ i w, ws i = some w → w.test = true) ∧
      ∀ x ∈ s, viable large x → Admissible (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) →
      ∃ i w B L z dk e sp sy, ws i = some w ∧ Enclosed w x B L z dk e sp sy) ∨
    (10 ≤ code ∧ ∃ α β μ r, Raw.Valid r ∧ mixedOK (tighten p large) large α β μ r = true))

theorem from_accepted (old : M404) (trees : Bool → Tree)
    (cert : ∀ large, certify (accepted large) (rootSet large) (trees large)) : Sphere.Tasks.M715 := by
  apply assemble_viable _ cert
  intro large s code hc x hx hv
  obtain ⟨p,hp,hr,h⟩ := hc
  have g := hp x hx
  rcases h with ⟨_,a⟩|⟨_,ws,ok,f⟩|⟨_,α,β,μ,r,ok,e⟩
  · exact prune_sound old g (hr hx) hv a
  · intro had
    obtain ⟨i,w,B,L,z,dk,e,sp,sy,hs,hc⟩ := f x hx hv had
    have hy := Witness.sound (B:=B) (L:=L) (z:=z) (dk:=dk) (e:=e) (sp:=sp) (sy:=sy)
      had (radii_ok hv) (ok i w hs) ⟨hc.order,hc.pairs⟩
    exact ordinary_leaf old hv (packetFor_sound x B (-x 3*L) z dk e sp sy had.2.1 hy) had
  · exact pure_leaf old hv ok (mixedOK_sound (tighten_ok g hv (hr hx)) hv e)

end Sphere.M715
