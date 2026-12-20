import SphereWork.M715.Collect
noncomputable section
namespace Sphere.M715
open Sphere.Tasks

def boxed (large : Bool) (s : Set Params) (code : ℕ) : Prop :=
  ∃ p : Box36, (∀ x ∈ s, holds p x) ∧ s ⊆ rootSet large ∧
    ((check (fun i => (p i).lo) (fun i => (p i).hi) code large = true ∨ sideOK p large = true) ∨
     (code = 1 ∧ (angleOK p = true ∨ pcOK p = true)) ∨
     (code = 2 ∧ ∀ x ∈ s, viable large x →
       Admissible (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) →
       ∃ B dm z dk e sp sy B0 B1 L, (packetFor x B dm z dk e sp sy).Checks B0 B1 L) ∨
     (10 ≤ code ∧ ∃ α β μ r, Raw.Valid r ∧ pureOK p large α β μ r = true))

theorem from_boxes (old : M404) (trees : Bool → Tree)
    (cert : ∀ large, certify (boxed large) (rootSet large) (trees large)) : Sphere.Tasks.M715 := by
  apply assemble_viable _ cert
  intro large s code hc x hx hv
  obtain ⟨p,hp,hr,h⟩ := hc
  have g := hp x hx
  rcases h with (a|b)|⟨_,a|b⟩|⟨_,f⟩|⟨_,α,β,μ,r,ok,e⟩
  · exact (check_sound a (by intro i; rw [mul_comm]; exact g i) hv).elim
  · exact (side_sound g b hv).elim
  · exact angle_sound old hv (hr hx) g a
  · exact pc_sound old hv (hr hx) g b
  · intro had
    obtain ⟨B,dm,z,dk,e,sp,sy,B0,B1,L,hc⟩ := f x hx hv had
    exact ordinary_leaf old hv (packetFor_sound x B dm z dk e sp sy had.2.1 hc) had
  · exact pure_leaf old hv ok (pureOK_sound g hv e)

end Sphere.M715
