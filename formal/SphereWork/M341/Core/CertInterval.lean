-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/CertInterval.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereWork.M341.Core.CheckerEval
import SphereWork.M341.Core.Interval

set_option maxHeartbeats 2000000

namespace Sphere.Work.M341.Far.ChkSound

open Sphere.Work.M341.Far

/-- Translation from the computational interval type to m7's verified interval type. -/
def toI (A : Cert.I) : Interval.I := ⟨A.l, A.r⟩
def ofI (A : Interval.I) : Cert.I := ⟨A.l, A.r⟩

@[simp] lemma toI_mk (l r : ℤ) : toI ⟨l, r⟩ = ⟨l, r⟩ := rfl

lemma cert_ineg_eq (A : Cert.I) : toI (Cert.ineg A) = Interval.neg (toI A) := rfl
lemma cert_iadd_eq (A B : Cert.I) : toI (Cert.iadd A B) = Interval.add (toI A) (toI B) := rfl
lemma cert_isub_eq (A B : Cert.I) : toI (Cert.isub A B) = Interval.sub (toI A) (toI B) := rfl

lemma cert_imul_eq (A B : Cert.I) : toI (Cert.imul A B) = Interval.mul (toI A) (toI B) := by
  unfold Cert.imul Interval.mul Cert.down Interval.down Cert.D0 Interval.D0 Interval.up
  rfl

lemma cert_isq_eq (A : Cert.I) : toI (Cert.isq A) = Interval.sq (toI A) := by
  unfold Cert.isq Interval.sq Cert.down Interval.down Cert.D0 Interval.D0 Interval.up
  simp only [Cert.I.ma, Cert.I.ab, Interval.ma, Interval.ab]
  rfl

lemma cert_isqZ_eq (n : ℤ) : Cert.isqZ n = Interval.isq n := by
  unfold Cert.isqZ Interval.isq
  simp [Cert.D0, Interval.D0N]

lemma cert_irt_eq (A : Cert.I) : toI (Cert.irt A) = Interval.rt (toI A) := by
  unfold Cert.irt Interval.rt
  simp only [toI, cert_isqZ_eq, Cert.D0, Interval.D0]
  by_cases h : Interval.isq A.r * Interval.isq A.r < A.r * 67108864
  · simp [h]
  · simp [h]

lemma cert_idiv_eq (A B : Cert.I) : toI (Cert.idiv A B) = Interval.div (toI A) (toI B) := by
  unfold Cert.idiv Interval.div Interval.recip
  rw [cert_imul_eq]
  rfl

lemma cert_cutOpt_eq (A B : Cert.I) : Cert.I.cut A B = Option.map ofI (Interval.cutOpt (toI A) (toI B)) := by
  unfold Cert.I.cut Interval.cutOpt
  simp only [toI]
  split_ifs <;> simp_all [ofI]

lemma cert_restrictTo_eq (A : Cert.I) (a b : ℤ) :
    Cert.I.restrictTo A a b = Option.map ofI (Interval.restrictTo (toI A) a b) := by
  unfold Cert.I.restrictTo Interval.restrictTo
  simp only [toI]
  split_ifs
  · simp [Interval.cutOpt, Cert.I.cut, ofI]
  · simp

end Sphere.Work.M341.Far.ChkSound

namespace Sphere.Work.M341.Far.ChkSound
open Sphere.Work.M341.Far

/-- Membership in a computational interval, in m7's real semantics. -/
def MemC (A : Cert.I) (x : ℝ) : Prop := Interval.Mem (toI A) x

lemma memC_iff (A : Cert.I) (x : ℝ) :
    MemC A x ↔ (A.l : ℝ) ≤ 67108864 * x ∧ 67108864 * x ≤ (A.r : ℝ) := by
  unfold MemC Interval.Mem toI
  simp [Interval.D0R, Interval.D0, Cert.D0]

lemma memC_mk {l r : ℤ} {x : ℝ} :
    MemC ⟨l, r⟩ x ↔ (l : ℝ) ≤ 67108864 * x ∧ 67108864 * x ≤ (r : ℝ) := memC_iff _ _

lemma ineg_memC {A : Cert.I} {x : ℝ} (h : MemC A x) :
    MemC (Cert.ineg A) (-x) := by
  have h' : Interval.Mem (Interval.neg (toI A)) (-x) := Interval.neg_mem h
  simpa [MemC, cert_ineg_eq] using h'

lemma iadd_memC {A B : Cert.I} {x y : ℝ} (hx : MemC A x) (hy : MemC B y) :
    MemC (Cert.iadd A B) (x + y) := by
  have h' : Interval.Mem (Interval.add (toI A) (toI B)) (x + y) := Interval.add_mem hx hy
  simpa [MemC, cert_iadd_eq] using h'

lemma isub_memC {A B : Cert.I} {x y : ℝ} (hx : MemC A x) (hy : MemC B y) :
    MemC (Cert.isub A B) (x - y) := by
  have h' : Interval.Mem (Interval.sub (toI A) (toI B)) (x - y) := Interval.sub_mem hx hy
  simpa [MemC, cert_isub_eq] using h'

lemma imul_memC {A B : Cert.I} {x y : ℝ} (hx : MemC A x) (hy : MemC B y) :
    MemC (Cert.imul A B) (x * y) := by
  have h' : Interval.Mem (Interval.mul (toI A) (toI B)) (x * y) := Interval.mul_mem hx hy
  simpa [MemC, cert_imul_eq] using h'

lemma isq_memC {A : Cert.I} {x : ℝ} (hx : MemC A x) :
    MemC (Cert.isq A) (x * x) := by
  have h' : Interval.Mem (Interval.sq (toI A)) (x * x) := Interval.sq_mem hx
  simpa [MemC, cert_isq_eq] using h'

lemma irt_memC {A : Cert.I} {x : ℝ} (hx : MemC A x) :
    MemC (Cert.irt A) (Real.sqrt x) := by
  have h' : Interval.Mem (Interval.rt (toI A)) (Real.sqrt x) := Interval.rt_mem_any hx
  simpa [MemC, cert_irt_eq] using h'

lemma idiv_memC {A B : Cert.I} {x y : ℝ} (hx : MemC A x) (hy : MemC B y)
    (hpos : 0 < B.l) : MemC (Cert.idiv A B) (x / y) := by
  have hpos' : 0 < (toI B).l := hpos
  have h' : Interval.Mem (Interval.div (toI A) (toI B)) (x / y) :=
    Interval.div_mem hx hy hpos'
  simpa [MemC, cert_idiv_eq] using h'

lemma point_memC (a : ℤ) : MemC (Cert.cI a) (a : ℝ) := by
  rw [memC_mk]
  unfold Cert.cI Cert.D0
  constructor <;> (push_cast; linarith)

lemma pt_memC {z : ℤ} {x : ℝ} (h : 67108864 * x = (z : ℝ)) : MemC (Cert.pt z) x := by
  have h' : Interval.Mem (Interval.pt z) x := Interval.pt_mem h
  simpa [MemC, Cert.pt, toI, Interval.pt] using h'

lemma half_memC : MemC Cert.half (1 / 2 : ℝ) := by
  rw [memC_mk]; unfold Cert.half Cert.pt Cert.D0; norm_num

lemma quarter_memC : MemC Cert.quarter (1 / 4 : ℝ) := by
  rw [memC_mk]; unfold Cert.quarter Cert.pt Cert.D0; norm_num

lemma eighth_memC : MemC Cert.eighth (1 / 8 : ℝ) := by
  rw [memC_mk]; unfold Cert.eighth Cert.pt Cert.D0; norm_num

lemma cert_cut_isSome {A B : Cert.I} {x : ℝ} (hA : MemC A x) (hB : MemC B x) :
    ∃ C, Cert.I.cut A B = some C ∧ MemC C x := by
  obtain ⟨C, hC⟩ := Interval.cutOpt_isSome hA hB
  refine ⟨ofI C, ?_, ?_⟩
  · rw [cert_cutOpt_eq, hC]; rfl
  · have hmem := Interval.cutOpt_sound hC hA hB
    simpa [MemC, toI, ofI] using hmem

lemma cert_cut_fail {A B : Cert.I} (h : Cert.I.cut A B = none) :
    ¬ ∃ x : ℝ, MemC A x ∧ MemC B x := by
  intro ⟨x, hA, hB⟩
  obtain ⟨C, hC, _⟩ := cert_cut_isSome hA hB
  rw [h] at hC
  cases hC

lemma cert_restrict_isSome {A : Cert.I} {a b : ℤ} {x : ℝ}
    (hx : MemC A x) (ha : (a : ℝ) ≤ 67108864 * x) (hb : 67108864 * x ≤ (b : ℝ)) :
    ∃ C, Cert.I.restrictTo A a b = some C ∧ MemC C x := by
  have hB : MemC ⟨a, b⟩ x := by
    rw [memC_mk]; exact ⟨ha, hb⟩
  -- unfold restrictTo and use cutOpt
  unfold Cert.I.restrictTo
  by_cases hab : a ≤ b
  · rw [if_pos hab]
    obtain ⟨C, hC, hmem⟩ := cert_cut_isSome hx hB
    exact ⟨C, hC, hmem⟩
  · -- impossible since a≤b follows from bounds
    exfalso
    have hx1 := hx
    rw [memC_iff] at hx1
    have : (a : ℝ) ≤ (b : ℝ) := by linarith [hx1.1, hx1.2, ha, hb]
    exact hab (by exact_mod_cast this)

lemma cert_restrict_fail {A : Cert.I} {a b : ℤ}
    (h : Cert.I.restrictTo A a b = none) :
    ¬ ∃ x : ℝ, MemC A x ∧ (a : ℝ) ≤ 67108864 * x ∧ 67108864 * x ≤ (b : ℝ) := by
  intro ⟨x, hx, ha, hb⟩
  obtain ⟨C, hC, _⟩ := cert_restrict_isSome hx ha hb
  rw [h] at hC
  cases hC

end Sphere.Work.M341.Far.ChkSound

namespace Sphere.Work.M341.Far.ChkSound
open Sphere.Work.M341.Far

lemma ma_le_abs_memC {A : Cert.I} {x : ℝ} (hx : MemC A x) :
    (Cert.I.ma A : ℝ) ≤ |67108864 * x| := by
  have h := Interval.ma_le_abs hx
  simpa [MemC, Cert.I.ma, toI, Interval.ma, Interval.D0R, Cert.D0, Interval.D0] using h

lemma abs_le_ab_memC {A : Cert.I} {x : ℝ} (hx : MemC A x) :
    |67108864 * x| ≤ (Cert.I.ab A : ℝ) := by
  have h := Interval.abs_le_ab hx
  simpa [MemC, Cert.I.ab, toI, Interval.ab, Interval.D0R, Cert.D0, Interval.D0] using h

lemma zero_memC_containsZero {A : Cert.I} (h : MemC A 0) : Cert.I.zero A = true := by
  rw [memC_iff] at h
  norm_num at h
  unfold Cert.I.zero
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  exact h

lemma not_memC_zero_of_zero_false {A : Cert.I} (h : Cert.I.zero A = false) :
    ¬ MemC A 0 := by
  intro hz
  have h' := zero_memC_containsZero hz
  rw [h] at h'
  exact Bool.false_ne_true h'

lemma memC_of_int_lower {A : Cert.I} {k : ℤ} {x : ℝ} (hk : k ≤ A.l) (hx : MemC A x) :
    (k : ℝ) ≤ 67108864 * x := by
  have h := Interval.mem_of_int_lower hk hx
  simpa [MemC, toI, Interval.D0R, Cert.D0, Interval.D0] using h

lemma memC_of_int_upper {A : Cert.I} {k : ℤ} {x : ℝ} (hk : A.r ≤ k) (hx : MemC A x) :
    67108864 * x ≤ (k : ℝ) := by
  have h := Interval.mem_of_int_upper hk hx
  simpa [MemC, toI, Interval.D0R, Cert.D0, Interval.D0] using h

lemma memC_mono {A B : Cert.I} {x : ℝ} (hBA : B.l ≤ A.l) (hAB : A.r ≤ B.r)
    (hx : MemC A x) : MemC B x := by
  rw [memC_iff] at hx ⊢
  have h1 : (B.l : ℝ) ≤ (A.l : ℝ) := by exact_mod_cast hBA
  have h2 : (A.r : ℝ) ≤ (B.r : ℝ) := by exact_mod_cast hAB
  constructor <;> linarith

end Sphere.Work.M341.Far.ChkSound
