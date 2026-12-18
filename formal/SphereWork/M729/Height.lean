import SphereWork.M729.Direction

namespace Sphere.Proofs.M729Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable section

/-!
Use a single choice of the five coefficients on the entire box. Only
a nonnegative vertical translation is allowed after the slope is fixed.
-/

lemma fixed_line_ok (hM432 : M432) {w : Five ℕ} (hw : GoodWeights w)
    {v : Axis} {x a : ℝ} (hv : Sample v x a) :
    Fits (fixedLine w v) (atFixed (decode w) x) a 0 16 40004 := by
  obtain ⟨hh,_,_,hj,_⟩ := hw
  exact ((simple_ok hM432 hv).scale hh).add ((doubled_ok hM432 hv).scale hj)

lemma lat_line_ok (hM432 : M432) {w : Five ℕ} (hw : GoodWeights w) (s : Bool)
    {v u : Axis} {x y a b : ℝ} (hv : Sample v x a) (hu : Sample u y b) :
    Fits (latLine w s v u) (atLat (decode w) s x y) a b 40 100010 := by
  obtain ⟨hh,hk,hr,hj,hc⟩ := hw
  have h₁ := ((first_ok hM432 false hv hu).scale hh).add
    ((first_ok hM432 true hv hu).scale (hk.flip s))
  have h₂ := ((second_ok hM432 false hv hu).scale hj).add
    ((second_ok hM432 true hv hu).scale (hc.flip s))
  exact (h₁.add ((radial_ok hM432 hv b).scale hr)).add h₂

private lemma adjust_bound {r : ℕ} (hr : Near den (liftCoord r) r 1 0) :
    (adjust r:ℝ) ≤ (64+liftCoord r*(5/3))*den + 2 := by
  have h5 : Near den (5/3) (enc den 5497558138880000) 2 0 := by
    apply Near.const (by norm_num)
    norm_num [enc, den, base]
  have ht : Close den (liftCoord r*(5/3)) (adjust r) 2 := (hr.mul h5).err
  unfold Close at ht
  rw [Nat.cast_ofNat] at ht
  linarith only [abs_le.mp ht]

private lemma sumLines_base (r k : ℕ) (f l p q : Line) :
    (f.both:ℝ) + l.both + p.both + q.both + den / (3:ℝ) + 2000000 -
      (6*bias + (adjust r:ℝ)) ≤ (sumLines r k f l p q).c := by
  have hd : (den:ℝ)/3 = 1099511627776000 := by norm_num [den]
  have hs (x y : ℕ) : (x:ℝ)-y ≤ ((x-y:ℕ):ℝ) := by
    rw [sub_le_iff_le_add, ← Nat.cast_add]
    exact_mod_cast (by omega : x ≤ x-y+y)
  simp only [sumLines, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  apply le_trans _ (hs _ _)
  simp only [lineSlack, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [hd, Nat.cast_nonneg (α := ℝ) k]

set_option maxHeartbeats 800000 in
lemma height_bound (hM429 : M429) (hM432 : M432)
    {ω z : Seven ℝ} {b : Box} (h : Configuration (chart ω)) (hs : Samples b ω z)
    {w : Five ℕ} (hw : directionCheck w = true) (k : ℕ) :
    hStar (chart ω) ≤ (upperHeight b w k).value z := by
  have hw' := direction_ok hw
  have hgood := good_weights hw'
  have hh := height_proposal hM429 h hw'
  apply hh.trans
  have hf := (fixed_line_ok hM432 hgood hs.a).upper hs.a.bound (by norm_num)
  have hl := (lat_line_ok hM432 hgood false hs.l hs.x).upper hs.l.bound hs.x.bound
  have hp := (lat_line_ok hM432 hgood false hs.p hs.y).upper hs.p.bound hs.y.bound
  have hq := (lat_line_ok hM432 hgood true hs.q hs.z).upper hs.q.bound hs.z.bound
  have hr := adjust_bound hgood.2.2.1
  have ht := sumLines_base w.r k (fixedLine w b.a) (latLine w false b.l b.x)
    (latLine w false b.p b.y) (latLine w true b.q b.z)
  have hu : upperHeight b w k = sumLines w.r k (fixedLine w b.a) (latLine w false b.l b.x)
      (latLine w false b.p b.y) (latLine w true b.q b.z) := by cases b; rfl
  rw [Jet.value, Jet.eval, le_div_iff₀ den_pos, Jet.raw, Nat.cast_one, mul_one, proposal, hu]
  simp only [Nat.cast_ofNat, mul_zero, add_zero] at hf hl hp hq
  have hd (f l p q : Line) :
      (sumLines w.r k f l p q).d = ⟨f.v,l.v,p.v,q.v,l.u,p.u,q.u⟩ := rfl
  rw [hd]
  simp only [Seven.linear]
  have hw₁ : (decode w).r = liftCoord w.r := rfl
  rw [hw₁]
  linarith only [hf,hl,hp,hq,hr,ht,bias_real]

end
end Sphere.Proofs.M729Work
