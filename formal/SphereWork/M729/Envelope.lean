import SphereWork.M729.Directions

namespace Sphere.Proofs.M729Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable section

/-! A certified interval for an edge with an affine lower endpoint. -/

lemma Close.component {x u e z} (h : Close den x u e) (hz : |z| ≤ (1:ℝ)) :
    |((u:ℝ)-bias)*z - (x*z)*den| ≤ e := by
  unfold Close at h
  rw [bias_real, show ((u:ℝ)-64*den)*z - (x*z)*den = ((u:ℝ)-(64+x)*den)*z by ring, abs_mul]
  exact (mul_le_mul h hz (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq (mul_one _)

def columns (F : Slopes) (v w : Axis) (p : Phase) (pack : Pack) :=
  pack (ml den F.v (enc den v.rad)) (ml den F.w (enc den w.rad))
    (ml den F.u (enc den p.x)) (ml den (flip p.sub F.u) (enc den p.y))

def firstOrder (s v w u x y a : ℝ) :=
  dot0 s v w u + (dotV s v w u*x + dotW s v w u*y + dotU v w u*a)

set_option maxHeartbeats 800000 in
lemma firstOrder_error {F : Slopes} {z : Seven ℝ} {s u α β θ a b c d : ℝ}
    {v w : Axis} {p : Phase} {pack : Pack}
    (hv : Sample v α a) (hw : Sample w β b) (hp : p.At θ c d)
    (hu : p.Bounded u) (hf : Packed pack z a b c d)
    (hk : Precise F s v.center w.center u v.radius w.radius p.width) :
    |(F.t:ℝ) - bias + (columns F v w p pack).linear bias z -
      firstOrder s v.center w.center u (v.radius*a) (w.radius*b) (p.shift c d) * den| ≤
      (52000:ℝ) := by
  have hn (i : ℕ) (h : i ≤ 2*den) : Near den (realOf i) (enc den i) 2 0 := by
    apply Near.encode_val
    rw [abs_of_nonneg (realOf_nonneg _), Nat.cast_ofNat, realOf, div_le_iff₀ den_pos]
    exact_mod_cast h
  have hx := hu.width
  have h₁ := ((hk.dv.mul hv.good.radius).err.weaken (f := 8400) (by decide)).component hv.bound
  have h₂ := ((hk.dw.mul hw.good.radius).err.weaken (f := 8400) (by decide)).component hw.bound
  have h₃ := ((hk.du.mul (hn p.x (by omega))).err.weaken (f := 12500)
    (by decide)).component hp.1
  have h₄ := (((hk.du.flip p.sub).mul (hn p.y (by omega))).err.weaken (f := 12500)
    (by decide)).component hp.2.1
  have h₀ := hk.t.err
  unfold Close at h₀
  rw [columns, hf, firstOrder, Phase.shift]
  rw [bias_real] at h₁ h₂ h₃ h₄ ⊢
  simp only [Nat.cast_ofNat, abs_le] at h₀ h₁ h₂ h₃ h₄ ⊢
  constructor <;> linarith only [h₀,h₁,h₂,h₃,h₄]

def Enclosure.Valid (g : Enclosure) (z : Seven ℝ) (t : ℝ) : Prop :=
  g.low.value z ≤ t ∧ (128+t)*den ≤ g.upper

private lemma can_subtract {F : Slopes} {s v w u R S W}
    (h : Precise F s v w u R S W) :
    F.lo + edgeSlack ≤ F.t + bias := by
  have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp h.t.mag).1 den_pos.le
  have h₂ := mul_le_mul_of_nonneg_right
    ((min_le_left _ (loss s v w u R S W)).trans (abs_le.mp h.hi.mag).2) den_pos.le
  have h₃ := h.t.err
  have h₄ := h.lo
  have h₅ : (1000000:ℝ) ≤ den := by norm_num [den]
  rw [← Nat.cast_le (α := ℝ), Nat.cast_add, Nat.cast_add, bias_real]
  simp only [Close, edgeSlack, Nat.cast_ofNat, abs_le] at h₁ h₂ h₃ h₄ ⊢
  linarith only [h₁,h₂,h₃,h₄,h₅]

set_option maxHeartbeats 900000 in
private lemma assemble {F : Slopes} {s v w u R S W A t}
    (h : Precise F s v w u R S W) {d : Seven ℕ} {z : Seven ℝ} (hz : UnitOffsets z)
    (ha : |(F.t:ℝ) - bias + d.linear bias z - A * den| ≤ (52000:ℝ))
    (ht : A - min ((R+S+W)^2/2) (loss s v w u R S W) ≤ t ∧
      t ≤ A + (R+S+W)^2/2) :
    let j := Jet.mk (F.t+bias-(F.lo+edgeSlack)) d
    Enclosure.Valid ⟨j, F.t + F.hi + (j.spread + edgeSlack)⟩ z t := by
  let j := Jet.mk (F.t+bias-(F.lo+edgeSlack)) d
  have hb : d.linear bias z ≤ (j.spread:ℝ) := (abs_le.mp (linear_abs j hz)).2
  have h₁ := h.lo
  have h₂ := h.hi.err
  have h₃ := mul_le_mul_of_nonneg_right ht.1 den_pos.le
  have h₄ := mul_le_mul_of_nonneg_right ht.2 den_pos.le
  simp only [Close, Nat.cast_ofNat, abs_le] at h₁ h₂ ha
  constructor
  · change j.value z ≤ t
    rw [Jet.value, Jet.eval, div_le_iff₀ den_pos, Jet.raw, Nat.cast_one, mul_one]
    change ((F.t+bias-(F.lo+edgeSlack):ℕ):ℝ) + d.linear bias z - bias ≤ _
    rw [Nat.cast_sub (can_subtract h), Nat.cast_add, Nat.cast_add, edgeSlack, Nat.cast_ofNat]
    linarith only [h₁, ha, h₃, bias_real]
  · change (128+t)*den ≤ ((F.t + F.hi + (j.spread + edgeSlack):ℕ):ℝ)
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, edgeSlack, Nat.cast_ofNat]
    linarith only [hb, h₂, ha, h₄, bias_real]

lemma envelope_ok (hM432 : M432) {z : Seven ℝ} (hz : UnitOffsets z)
    {α β θ a b c d : ℝ} {v w : Axis} {p : Phase}
    (s : Bool) (hv : Sample v α a) (hw : Sample w β b) (hp : p.At θ c d)
    {pack : Pack} (hf : Packed pack z a b c d) :
    (envelope s v w p pack).Valid z (dot0 (orient s) α β θ) := by
  obtain ⟨u, hu, he⟩ := hp.2.2
  have hk := precise_slopes s hv.good hw.good hu
  have hm := firstOrder_error hv hw hp hu hf hk
  have hl := edge_limits hM432 (v := v.center) (w := w.center) (u := u)
    (orient_sign s) hv.offset hw.offset (Phase.shift_abs hp)
  rw [hv.eq, hw.eq, he]
  simp only [envelope, Nat.add_eq, Nat.sub_eq]
  exact assemble hk hz hm hl

end
end Sphere.Proofs.M729Work
