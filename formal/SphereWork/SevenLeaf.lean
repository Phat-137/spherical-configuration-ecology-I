import SphereWork.M715.Ascent
import SphereWork.M714.Reduction

noncomputable section
namespace Sphere.M714Work
open Sphere.Tasks

def HasDirection (caps : Caps) (x : Params) : Prop :=
  let h := x 5*x 3
  let k := (1-x 5)*x 3
  let d := x 4*x 3
  Feasible caps x → 0 < x 3 → sevenRegion (x 0) (x 1) (x 2) h k d 0.28 →
    Sphere.M715.Direction (oneFixed (x 0) (x 1) (x 2) h k d)

theorem use_direction {caps : Caps} {x : Params} (hv : HasDirection caps x) :
    Good caps x := by
  intro f a b m h k d cap e hf region _ _ pos _ hu hv' hw hc
  subst x
  have hd : Sphere.M715.Direction (oneFixed a b m h k d) := by
    change (Feasible caps ![a,b,m,h+k,d/(h+k),h/(h+k)] → 0 < h+k →
      sevenRegion a b m (h/(h+k)*(h+k)) ((1-h/(h+k))*(h+k)) (d/(h+k)*(h+k)) 0.28 →
      Sphere.M715.Direction (oneFixed a b m (h/(h+k)*(h+k)) ((1-h/(h+k))*(h+k)) (d/(h+k)*(h+k)))) at hv
    rw [sub_mul,one_mul,div_mul_cancel₀ _ pos.ne',div_mul_cancel₀ _ pos.ne',add_sub_cancel_left] at hv
    apply hv _ pos region
    refine ⟨?_,hu,hv',hw⟩
    change caps a b m (h/(h+k)*(h+k)) ((1-h/(h+k))*(h+k)) (d/(h+k)*(h+k))
    rwa [sub_mul,one_mul,div_mul_cancel₀ _ pos.ne',div_mul_cancel₀ _ pos.ne',add_sub_cancel_left]
  obtain ⟨σ,hp,hs⟩ := hc
  obtain ⟨γ,r,e,hγ,he,hr,hder⟩ := Sphere.M715.wins_of_direction region.1 hd f hf σ hp
  exact hr.ne (hs γ e hγ he |>.unique hder)

def Covered (caps : Caps) (region : ℝ → ℝ → ℝ → ℝ → ℝ → Prop) (l r : ℝ) : Prop :=
  ∃ tree, certify (fun s _ => ∀ x ∈ s, HasDirection caps x)
    {x | region (x 0) (x 1) (x 2) (x 3) (x 4) ∧ x 5 ∈ Set.Icc l r} tree

theorem Covered.exclude {caps : Caps} {region : ℝ → ℝ → ℝ → ℝ → ℝ → Prop} {l r : ℝ}
    (h : Covered caps region l r) : Exclude caps region l r := by
  obtain ⟨t,ht⟩ := h
  exact exclude_of_certify (fun _ _ valid x hx => use_direction (valid x hx)) ht

theorem from_directions (bal : M711)
    (al : Covered capsA regionA 0 (2/3)) (au : Covered capsA regionA (2/3) 1)
    (bl : Covered capsB regionB 0 (2/3)) (bu : Covered capsB regionB (2/3) 1) : M714 :=
  assemble bal al.exclude au.exclude bl.exclude bu.exclude

end Sphere.M714Work
