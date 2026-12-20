import SphereWork.M715.Four
namespace Sphere.M715
open Sphere.Tasks

def edgeCut (c : Chart) (large : Bool) :=
  let P := ((c.a.neg.mul (c.b.add c.d)).add (c.h.mul (c.m.sub c.k))).add (c.r.mul c.u)
  let M := ((c.a.neg.mul (c.b.sub c.d)).sub (c.h.mul (c.m.add c.k))).add (c.r.mul c.v)
  let Z := (((c.b.square.sub c.d.square).sub c.m.square).add c.k.square).add (c.u.mul c.v)
  decide (0 < (R.two.mul c.ell).lo ∧ (if large then 42 else 30)*R.S <
    100*max Z.lo (max P.lo M.lo))

theorem edgeCut_sound {p : Box36} {x : Params} {large : Bool} (hp : holds p x)
    (ok : edgeCut (initial p large) large = true) : ¬viable large x := by
  intro hv
  simp only [edgeCut,decide_eq_true_eq] at ok
  have c := initial_ok hp hv ok.1
  have p1 := (((c.ha.neg.mul (c.hb.add c.hd)).add (c.hh.mul (c.hm.sub c.hk))).add (c.hr.mul c.hu))
  have m1 := (((c.ha.neg.mul (c.hb.sub c.hd)).sub (c.hh.mul (c.hm.add c.hk))).add (c.hr.mul c.hv))
  have z1 := ((((c.hb.square.sub c.hd.square).sub c.hm.square).add c.hk.square).add (c.hu.mul c.hv))
  have bound {a : R} {r : ℝ} (h : a.Has r) (hr : r ≤ (if large then (0.42:ℝ) else 0.30)) :
      100*a.lo ≤ (if large then 42 else 30)*R.S := by
    unfold R.S
    cases large <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hr ⊢
    · exact_mod_cast (show (100:ℝ)*a.lo ≤ 30*68719476736 by linarith only [h.1,hr])
    · exact_mod_cast (show (100:ℝ)*a.lo ≤ 42*68719476736 by linarith only [h.1,hr])
  apply ok.2.not_ge
  rw [mul_max_of_nonneg _ _ (by decide : (0:ℤ) ≤ 100),mul_max_of_nonneg _ _ (by decide : (0:ℤ) ≤ 100)]
  refine max_le (bound z1 ?_) (max_le (bound p1 ?_) (bound m1 ?_))
  all_goals cases large <;> simp only [viable,Bool.false_eq_true,ite_false,ite_true] at hv ⊢ <;>
    obtain ⟨_,⟨_,_,_,_,z,u,v⟩,_⟩ := hv <;> first | exact z | exact u | exact v

def angularCut (p : Box36) (large : Bool) :=
  let c := initial p large
  let center := (sides p).center
  let base := (((c.a.sub (c.a.mul c.b)).sub (c.h.mul c.k)).add ((p 3).mul center))
  decide (0 < (R.two.mul c.ell).lo ∧ (codeP c (p 4) (p 5) (deltaI p c)).hi ≤ 0 ∧
    center.hi ≤ 0 ∧ 0 < (sides p).gap.lo ∧ 0 ≤ base.lo)

theorem angularCut_sound (old : M404) {x : Params} {large : Bool} {p : Box36}
    (hv : viable large x) (hr : x ∈ rootSet large) (hp : holds p x)
    (ok : angularCut p large = true) : LeafDirection x := by
  simp only [angularCut,decide_eq_true_eq] at ok
  have c := initial_ok hp hv ok.1
  have z := sides_ok hp
  have K := R.one_ok.sub (hp 4)
  have C := R.two_ok.mul (((hp 2).mul K).sub ((hp 1).mul (hp 4)))
  have del := C.div (R.two_ok.mul c.he) ok.1
  have h := (z.center.add (c.hr.mul del)).npos ok.2.1
  have base := (((c.ha.sub (c.ha.mul c.hb)).sub (c.hh.mul c.hk)).add ((hp 3).mul z.center)).nonneg ok.2.2.2.2
  intro hx
  refine from_angles old hv hr ?_ (z.center.npos ok.2.2.1) (z.gap.strict ok.2.2.2.1) base hx
  obtain ⟨_,pu,pv⟩ := radii_ok hv
  apply ordered_sides (a:=x 0) (b:=x 1) (m:=x 2) (H:=x 3) (R:=x 4) (w:=x 5) hx.2.1 pu pv
  simp only [F] at h ⊢
  rw [neg_sq,show -(x 2)-(1-x 4)*x 3 = -(x 2+(1-x 4)*x 3) by ring,neg_sq]
  rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h

inductive Tag where
| empty | basic | radius | edge | extra | angle

def Tag.test (v : Tag) (p : Box36) (b : Bool) :=
  match v with
  | .empty => decide (∃ i, (p i).hi < (p i).lo)
  | .basic => check (fun i => (p i).lo) (fun i => (p i).hi) 1 b
  | .radius => emptyRadii p b
  | .edge => edgeCut (initial p b) b
  | .extra => redundant p b
  | .angle => angularCut p b

theorem tagNode (old : M404) {p : Box36} {b : Bool} (v : Tag)
    (ok : v.test (tighten p b) b = true) : NodeOK b p := by
  intro x hr hp hv
  have g := tighten_ok hp hv hr
  cases v with
  | empty =>
    obtain ⟨i,h⟩ := of_decide_eq_true (p:=∃ i, (tighten p b i).hi < (tighten p b i).lo) ok
    exact (h.not_ge (g i).ordered).elim
  | basic =>
    exact (check_sound (l:=fun i => (tighten p b i).lo) (u:=fun i => (tighten p b i).hi)
      (code:=1) ok (by intro i; rw [mul_comm]; exact g i) hv).elim
  | radius => exact (emptyRadii_sound g ok hv).elim
  | edge => exact (edgeCut_sound g ok hv).elim
  | extra => exact (redundant_sound g ok hv).elim
  | angle => exact angularCut_sound old hv hr g ok

end Sphere.M715
