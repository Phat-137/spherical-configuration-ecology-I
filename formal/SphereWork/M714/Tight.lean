import SphereWork.M714.Clip
namespace Sphere.M714Work
open Sphere.Tasks
set_option maxHeartbeats 1000000

/-- Contract one endpoint from a verified inequality x*y ≤ z. -/
def R.capRatio (a b c : R) : R :=
  if b.lo > 0 then a.restrict (R.up (c.hi*R.S) b.lo) else a

theorem R.Has.capRatio {a b c : R} {x y z : ℝ}
    (ha : a.Has x) (hb : b.Has y) (hc : c.Has z) (hp : 0 ≤ x)
    (h : x*y ≤ z) : (a.capRatio b c).Has x := by
  unfold R.capRatio
  split
  next hpos =>
    apply ha.restrict
    have pb : (0:ℝ) < b.lo := by exact_mod_cast hpos
    apply le_of_mul_le_mul_right _ pb
    have up : ((c.hi*R.S:Int):ℝ) ≤ (R.up (c.hi*R.S) b.lo:ℝ) * b.lo := by
      unfold R.up
      push_cast
      have d := Int.ediv_mul_le (-(c.hi*R.S)) (Int.ne_of_gt hpos)
      have e : ((-(c.hi*R.S)/b.lo:Int):ℝ) * b.lo ≤ (-(c.hi*R.S:Int):ℝ) := by exact_mod_cast d
      push_cast at e
      linarith
    have t := mul_le_mul_of_nonneg_left hb.1 hp
    norm_num only [R.S,Int.cast_mul,Int.cast_ofNat] at up ⊢
    linarith only [up,t,h,hc.2]
  next => exact ha

def contract (c : Fin 6 → R) (large : Bool) : Fin 6 → R :=
  let a := c 0
  let b := c 1
  let m := c 2
  let L := c 5
  let B := one.sub L
  let e := clip c large
  let H := (((c 3).capRatio B e.k).capRatio L e.h).capRatio (c 4) e.d
  let g0 := (c 4).capRatio H e.d
  let g1 := g0.capRatio (m.add (m.add m)) (a.add b)
  let g2 := g1.capRatio m ((a.add b).mul B)
  let g3 := g2.capRatio (m.add m) ((a.mul L).add (two.mul (b.mul B)))
  let g4 := g3.capRatio (m.add m) ((two.mul b).add ((a.sub (two.mul b)).mul L))
  ![a,b,m,H,g4,L]

theorem contract_ok {c : Fin 6 → R} {x : Params} {large : Bool}
    (cx : ∀ i, (c i).Has (x i)) (hf : Feasible (cap large) x)
    (p : 0 ≤ x 3) (q : 0 ≤ x 4) :
    ∀ i, (contract c large i).Has (x i) := by
  obtain ⟨h,k,d,_⟩ := clip_ok cx hf
  obtain ⟨_,s,t,v⟩ := hf
  have m := cx 2
  have b := one_ok.sub (cx 5)
  have h0 := (cx 3).capRatio b k p (by linarith only)
  have h1 := h0.capRatio (cx 5) h p (by linarith only)
  have h2 := h1.capRatio (cx 4) d p (by linarith only)
  have g0 := (cx 4).capRatio h2 d q le_rfl
  have g1 := g0.capRatio (m.add (m.add m)) ((cx 0).add (cx 1)) q (by linarith only [s])
  have g2 := g1.capRatio m (((cx 0).add (cx 1)).mul b) q (by linarith only [t])
  have g3 := g2.capRatio (m.add m) (((cx 0).mul (cx 5)).add (two_ok.mul ((cx 1).mul b)))
    q (by linarith only [v])
  have g4 := g3.capRatio (m.add m)
    ((two_ok.mul (cx 1)).add (((cx 0).sub (two_ok.mul (cx 1))).mul (cx 5))) q (by linarith only [v])
  intro i
  fin_cases i
  · exact cx 0
  · exact cx 1
  · exact m
  · exact h2
  · exact g4
  · exact cx 5

def tight (l u : Grid) (large : Bool) : Bool :=
  let c := contract (cell l u) large
  decide (0 ≤ l 3 ∧ 0 ≤ l 4) &&
    (decide ((c 3).hi < (c 3).lo ∨ (c 4).hi < (c 4).lo) ||
      fails c ((clip c large).trim large) large)

theorem tight_closed {l u : Grid} {large : Bool} (bal : M711)
    (ok : tight l u large = true) : Closed large l u := by
  intro x hx
  by_cases hf : Feasible (cap large) x
  · unfold tight at ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨p,q⟩ := of_decide_eq_true a
    have cx := contract_ok (cell_ok hx) hf ((cell_ok hx 3).nonneg p) ((cell_ok hx 4).nonneg q)
    rcases Bool.or_eq_true_iff.mp b with e|e
    · exact False.elim ((of_decide_eq_true e).elim (not_lt.mpr (cx 3).ordered) (not_lt.mpr (cx 4).ordered))
    · exact fails_sound bal cx hf (clip_ok cx hf) e
  · exact geometric hf
end Sphere.M714Work
