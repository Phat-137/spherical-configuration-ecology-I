import SphereWork.M729.Planes
import SphereWork.M729.Angular
import SphereWork.M729.Bisection

namespace Sphere.Proofs.M729Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable section

/-! Enclose all scalar coefficients of the angular Taylor estimate. -/

lemma Close.min {d x y u v e} (h : Close d x u e) (k : Close d y v e) :
    Close d (min x y) (min u v) e := by
  unfold Close at *
  rw [Nat.cast_min, abs_le]
  rcases le_total x y with h' | h'
  · rw [min_eq_left h']
    refine ⟨le_sub_iff_add_le.mpr (le_min ?_ ?_), ?_⟩
    · linarith [abs_le.mp h]
    · nlinarith [abs_le.mp k, Nat.cast_nonneg (α := ℝ) d]
    · linarith [abs_le.mp h, min_le_left (u:ℝ) v]
  · rw [min_eq_right h']
    refine ⟨le_sub_iff_add_le.mpr (le_min ?_ ?_), ?_⟩
    · nlinarith [abs_le.mp h, Nat.cast_nonneg (α := ℝ) d]
    · linarith [abs_le.mp k]
    · linarith [abs_le.mp k, min_le_right (u:ℝ) v]

lemma Near.flip {x u m e} (h : Near den x u m e) (b : Bool) (hm : m ≤ 64 := by decide) :
    Near den (orient b * x) (M729Work.flip b u) m e := by
  cases b
  · simpa only [orient, Bool.false_eq_true, ite_false, one_mul, M729Work.flip] using h
  · simpa only [orient, ite_true, neg_one_mul, M729Work.flip] using h.neg hm

lemma Near.div6 {x u e} (h : Near den x u 64 e) : Near den (x/6) (dn den 6 u) 11 (e+1) := by
  have ht := h.div 6
  rw [Nat.cast_ofNat] at ht
  refine ht.sharpen ?_
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 6)]
  have hh := h.mag
  rw [Nat.cast_ofNat] at hh ⊢
  linarith

def Phase.width (p : Phase) := realOf (p.x + p.y)

structure Axis.Bounded (a : Axis) : Prop where
  trig : Trig den a.center a.rot 1024
  rad : a.rad ≤ den

lemma Axis.Bounded.radius {a : Axis} (h : a.Bounded) :
    Near den a.radius (enc den a.rad) 1 0 := by
  apply Near.encode_val
  rw [abs_of_nonneg (realOf_nonneg _), Nat.cast_one, realOf, div_le_iff₀ den_pos, one_mul]
  exact_mod_cast h.rad

structure Phase.Bounded (p : Phase) (u : ℝ) : Prop where
  trig : Trig den u p.turn 4100
  width : p.x + p.y ≤ 2*den

lemma Phase.Bounded.radius {p : Phase} {u} (h : p.Bounded u) :
    Near den p.width (enc den (p.x+p.y)) 2 0 := by
  apply Near.encode_val
  rw [abs_of_nonneg (realOf_nonneg _), Nat.cast_ofNat, realOf, div_le_iff₀ den_pos]
  exact_mod_cast h.width

structure Precise (F : Slopes) (s v w u R S W : ℝ) : Prop where
  t : Near den (dot0 s v w u) F.t 2 8300
  dv : Near den (dotV s v w u) F.v 2 8300
  dw : Near den (dotW s v w u) F.w 2 8300
  du : Near den (dotU v w u) F.u 1 6200
  hi : Near den ((R+S+W)^2/2) F.hi 16 10
  lo : Close den (min ((R+S+W)^2/2) (loss s v w u R S W)) F.lo 75000

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma precise_slopes (s : Bool) {v w : Axis} {p : Phase} {u : ℝ}
    (hv : v.Bounded) (hw : w.Bounded) (hp : p.Bounded u) :
    Precise (slopes s v w p) (orient s) v.center w.center u v.radius w.radius p.width := by
  have c := hv.trig.c
  have d := hw.trig.c
  have i := hv.trig.s
  have j := hw.trig.s
  have f := hp.trig.c
  have g := hp.trig.s
  have cc := c.mul d
  have sc := i.mul d
  have cs := c.mul j
  have ss := i.mul j
  have t0 := cc.mul f
  have t := t0.add ((i.flip s).mul j)
  have dv := (sc.mul f).neg.add ((c.flip s).mul j)
  have dw := (cs.mul f).neg.add ((i.flip s).mul d)
  have du := (cc.mul g).neg
  have R := hv.radius
  have S := hw.radius
  have W := hp.radius
  have a := ((((ss.mul f).add ((c.flip s).mul d)).neg).mul R).mul S
  have b := ((sc.mul g).neg.mul R).mul W
  have e := ((cs.mul g).neg.mul S).mul W
  have cross := (a.add (b.add e).abs).max (a.neg.add (b.sub e).abs)
  have diag1 := (((R.mul R).add (S.mul S)).mul t.pos).div 2
  have diag2 := ((W.mul W).mul t0.pos).div 2
  have D := (R.add S).add W
  have D2 := D.mul D
  have cubic := (D2.mul D).div6
  have hi := D2.div 2
  rw [Nat.cast_ofNat] at diag1 diag2 hi
  have lo := ((diag1.add diag2).add cross).add cubic
  simp only [slopes, Nat.add_eq]
  constructor <;> dsimp only
  · exact t.widen (n := 2) (f := 8300)
  · exact dv.widen (n := 2) (f := 8300)
  · exact dw.widen (n := 2) (f := 8300)
  · exact du.widen (n := 1) (f := 6200)
  · rw [sq]
    exact hi.widen (n := 16) (f := 10)
  · simp only [loss, dot0, pow_succ, pow_zero, one_mul]
    exact (hi.err.weaken (f := 75000) (by decide)).min (lo.err.weaken (by decide))

end
end Sphere.Proofs.M729Work
