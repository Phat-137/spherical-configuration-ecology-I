import SphereWork.M714.BasicBool
import SphereWork.M714.EdgeBool
import SphereWork.M714.TorqueBool

namespace Sphere.M714Work
open Sphere.Tasks
set_option maxHeartbeats 1600000

def Closed (large : Bool) (l u : Grid) : Prop :=
  ∀ x ∈ domain l u, Good (if large then capsB else capsA) x

def checked (l u : Grid) (c : Nat) (large : Bool) : Bool :=
  check l u c large || check4 l u c large || check5 l u c large

theorem of_checked {l u : Grid} {c : Nat} {large : Bool}
    (bal : M711) (ok : checked l u c large = true) : Closed large l u := by
  intro x hx
  simp only [checked, Bool.or_eq_true] at ok
  rcases ok with (h|h)|h
  · exact check_sound h hx
  · exact check4_sound h hx
  · exact check5_sound bal h hx

def middle (l u : Grid) (i : Fin 6) := (l i + u i) / 2

theorem join {l u : Grid} {large : Bool} (i : Fin 6)
    (upper : Closed large (Function.update l i (middle l u i)) u)
    (lower : Closed large l (Function.update u i (middle l u i))) : Closed large l u := by
  intro x hx
  obtain ⟨a,b⟩ := hx
  rcases le_total ((middle l u i : ℝ)/33554432) (x i) with p|p
  · apply upper x
    refine ⟨?_, b⟩
    intro j
    by_cases h : j = i
    · subst j; simpa only [decode, Function.update_self] using p
    · simpa only [decode, Function.update_of_ne h] using a j
  · apply lower x
    refine ⟨a, ?_⟩
    intro j
    by_cases h : j = i
    · subst j; simpa only [decode, Function.update_self] using p
    · simpa only [decode, Function.update_of_ne h] using b j

/-- A fragment may end at a previously certified subtree or at a fresh terminal. -/
inductive Fragment
  | stop
  | leaf (code : Nat)
  | split (axis : Fin 6) (upper lower : Fragment)

def validate (large : Bool) (l u : Grid) : Fragment → Prop
  | .stop => Closed large l u
  | .leaf c => checked l u c large = true
  | .split i high low =>
      validate large (Function.update l i (middle l u i)) u high ∧
      validate large l (Function.update u i (middle l u i)) low

theorem combine {large : Bool} {l u : Grid} {t : Fragment} (bal : M711)
    (h : validate large l u t) : Closed large l u := by
  induction t generalizing l u with
  | stop => exact h
  | leaf c => exact of_checked bal h
  | split i a b ha hb =>
    rw [validate] at h
    exact join i (ha h.1) (hb h.2)

def rootLo (large top : Bool) : Grid :=
  let n : Int := if top then 22369621 else 0
  if large then ![23488102,2348810,20803747,0,0,n]
  else ![20803747,0,18454937,0,0,n]

def rootHi (large top : Bool) : Grid :=
  let n : Int := if top then 33554432 else 22369622
  if large then ![29192356,9395241,26843546,9395241,20803748,n]
  else ![27078427,10066330,27078427,15435039,22817014,n]

theorem complete (bal : M711)
    (roots : ∀ large top, Closed large (rootLo large top) (rootHi large top)) : M714 := by
  intro f a b m h k d hf hr hd hk hH mix crit
  obtain ⟨reg,levels,s,t,v⟩ := initial bal hf hr hd hk hH mix crit
  let x : Params := ![a,b,m,h+k,d/(h+k),h/(h+k)]
  have run (large top : Bool) (caps : (if large then capsB else capsA) a b m h k d)
      (inbox : x ∈ domain (rootLo large top) (rootHi large top)) : False :=
    roots large top x inbox f a b m h k d caps rfl hf hr hd hk hH mix s t v crit
  rcases reg with ⟨r,c⟩|⟨r,c⟩ <;> rcases levels with e|e
  · apply run false false c
    obtain ⟨⟨a₁,a₂⟩,⟨b₁,b₂⟩,⟨m₁,m₂⟩,⟨h₁,h₂⟩,g₁,g₂⟩ := r
    obtain ⟨e₁,e₂⟩ := e
    constructor <;> intro i <;> fin_cases i <;>
      norm_num [x, decode, rootLo, rootHi] <;> linarith only [a₁,a₂,b₁,b₂,m₁,m₂,h₁,h₂,g₁,g₂,e₁,e₂]
  · apply run false true c
    obtain ⟨⟨a₁,a₂⟩,⟨b₁,b₂⟩,⟨m₁,m₂⟩,⟨h₁,h₂⟩,g₁,g₂⟩ := r
    obtain ⟨e₁,e₂⟩ := e
    constructor <;> intro i <;> fin_cases i <;>
      norm_num [x, decode, rootLo, rootHi] <;> linarith only [a₁,a₂,b₁,b₂,m₁,m₂,h₁,h₂,g₁,g₂,e₁,e₂]
  · apply run true false c
    obtain ⟨⟨a₁,a₂⟩,⟨b₁,b₂⟩,⟨m₁,m₂⟩,⟨h₁,h₂⟩,g₁,g₂⟩ := r
    obtain ⟨e₁,e₂⟩ := e
    constructor <;> intro i <;> fin_cases i <;>
      norm_num [x, decode, rootLo, rootHi] <;> linarith only [a₁,a₂,b₁,b₂,m₁,m₂,h₁,h₂,g₁,g₂,e₁,e₂]
  · apply run true true c
    obtain ⟨⟨a₁,a₂⟩,⟨b₁,b₂⟩,⟨m₁,m₂⟩,⟨h₁,h₂⟩,g₁,g₂⟩ := r
    obtain ⟨e₁,e₂⟩ := e
    constructor <;> intro i <;> fin_cases i <;>
      norm_num [x, decode, rootLo, rootHi] <;> linarith only [a₁,a₂,b₁,b₂,m₁,m₂,h₁,h₂,g₁,g₂,e₁,e₂]

end Sphere.M714Work
