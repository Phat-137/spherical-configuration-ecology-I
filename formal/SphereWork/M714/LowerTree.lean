import SphereWork.M714.Down
import SphereWork.M714.Dispatch
namespace Sphere.M714Work.LowerTree
open Sphere.Tasks
set_option maxHeartbeats 2000000
theorem join {l u : Grid} {large : Bool} (i : Fin 6)
    (upper : Moving.Lower large (Function.update l i (middle l u i)) u)
    (lower : Moving.Lower large l (Function.update u i (middle l u i))) : Moving.Lower large l u := by
  intro x hx side
  obtain ⟨a,b⟩ := hx
  rcases le_total ((middle l u i : ℝ)/33554432) (x i) with p|p
  · apply upper x _ side
    refine ⟨?_, b⟩
    intro j
    by_cases h : j = i
    · subst j; simpa only [decode, Function.update_self] using p
    · simpa only [decode, Function.update_of_ne h] using a j
  · apply lower x _ side
    refine ⟨a, ?_⟩
    intro j
    by_cases h : j = i
    · subst j; simpa only [decode, Function.update_self] using p
    · simpa only [decode, Function.update_of_ne h] using b j


inductive Tree
  | leaf (r : Dispatch.Branch)
  | descend
  | split (axis : Fin 6) (a b : Tree)

def check (large : Bool) (l u : Grid) : Tree → Bool
  | .leaf r => Dispatch.verify large l u r
  | .descend => Moving.down l u large
  | .split i a b => check large (Function.update l i (middle l u i)) u a &&
      check large l (Function.update u i (middle l u i)) b

theorem sound {large : Bool} {l u : Grid} {t : Tree} (old : M404) (bal : M711)
    (ok : check large l u t = true) : Moving.Lower large l u := by
  induction t generalizing l u with
  | leaf r => exact fun x hx _ => Dispatch.verify_sound (route := r) old bal ok x hx
  | descend => exact Moving.down_closed old ok
  | split i a b ha hb =>
    rw [check,Bool.and_eq_true] at ok
    exact join i (ha ok.1) (hb ok.2)

theorem complete (bal : M711)
    (roots : ∀ (large top : Bool), (if top then Closed else Moving.Lower) large (rootLo large top) (rootHi large top)) : M714 := by
  intro f a b m h k d hf hr hd hk hH mix crit
  obtain ⟨reg,levels,s,t,v⟩ := initial bal hf hr hd hk hH mix crit
  let x : Params := ![a,b,m,h+k,d/(h+k),h/(h+k)]
  have run (large top : Bool) (side : top = false → x 5 ≤ 2/3) (caps : (if large then capsB else capsA) a b m h k d)
      (inbox : x ∈ domain (rootLo large top) (rootHi large top)) : False := by
    cases top
    · exact roots large false x inbox (side rfl) f a b m h k d caps rfl hf hr hd hk hH mix s t v crit
    · exact roots large true x inbox f a b m h k d caps rfl hf hr hd hk hH mix s t v crit
  rcases reg with ⟨r,c⟩|⟨r,c⟩ <;> rcases levels with e|e
  · apply run false false (fun _ => e.2) c
    obtain ⟨⟨a₁,a₂⟩,⟨b₁,b₂⟩,⟨m₁,m₂⟩,⟨h₁,h₂⟩,g₁,g₂⟩ := r
    obtain ⟨e₁,e₂⟩ := e
    constructor <;> intro i <;> fin_cases i <;>
      norm_num [x, decode, rootLo, rootHi] <;> linarith only [a₁,a₂,b₁,b₂,m₁,m₂,h₁,h₂,g₁,g₂,e₁,e₂]
  · apply run false true (by simp) c
    obtain ⟨⟨a₁,a₂⟩,⟨b₁,b₂⟩,⟨m₁,m₂⟩,⟨h₁,h₂⟩,g₁,g₂⟩ := r
    obtain ⟨e₁,e₂⟩ := e
    constructor <;> intro i <;> fin_cases i <;>
      norm_num [x, decode, rootLo, rootHi] <;> linarith only [a₁,a₂,b₁,b₂,m₁,m₂,h₁,h₂,g₁,g₂,e₁,e₂]
  · apply run true false (fun _ => e.2) c
    obtain ⟨⟨a₁,a₂⟩,⟨b₁,b₂⟩,⟨m₁,m₂⟩,⟨h₁,h₂⟩,g₁,g₂⟩ := r
    obtain ⟨e₁,e₂⟩ := e
    constructor <;> intro i <;> fin_cases i <;>
      norm_num [x, decode, rootLo, rootHi] <;> linarith only [a₁,a₂,b₁,b₂,m₁,m₂,h₁,h₂,g₁,g₂,e₁,e₂]
  · apply run true true (by simp) c
    obtain ⟨⟨a₁,a₂⟩,⟨b₁,b₂⟩,⟨m₁,m₂⟩,⟨h₁,h₂⟩,g₁,g₂⟩ := r
    obtain ⟨e₁,e₂⟩ := e
    constructor <;> intro i <;> fin_cases i <;>
      norm_num [x, decode, rootLo, rootHi] <;> linarith only [a₁,a₂,b₁,b₂,m₁,m₂,h₁,h₂,g₁,g₂,e₁,e₂]

end Sphere.M714Work.LowerTree


#print axioms Sphere.M714Work.LowerTree.sound
#print axioms Sphere.M714Work.LowerTree.complete
