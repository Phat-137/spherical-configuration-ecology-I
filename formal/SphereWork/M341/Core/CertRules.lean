-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/CertRules.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereWork.M341.Core.CertInterval

set_option maxHeartbeats 2000000

namespace Sphere.Work.M341.Far.CertRules
open Sphere.Work.M341.Far
open Sphere.Work.M341.Far.ChkSound
open Sphere.Work.M341.Far.Cert

abbrev I := Cert.I
abbrev Mem := MemC
abbrev D0R : ℝ := 67108864
lemma D0_posR : (0 : ℝ) < D0R := by norm_num [D0R]
abbrev cutOpt := Cert.I.cut
abbrev restrictTo := Cert.I.restrictTo
abbrev add := Cert.iadd
abbrev sub := Cert.isub
abbrev mul := Cert.imul
abbrev neg := Cert.ineg
abbrev sq := Cert.isq
abbrev rt := Cert.irt
abbrev div := Cert.idiv
abbrev point := Cert.cI
abbrev halfI := Cert.half
abbrev quarterI := Cert.quarter
abbrev eighthI := Cert.eighth
abbrev ma := Cert.I.ma
abbrev ab := Cert.I.ab
abbrev cdiv := Interval.cdiv
abbrev ceil_div_eq := Interval.ceil_div_eq
abbrev le_cdiv_mul := Interval.le_cdiv_mul
abbrev ma_le_abs := @ma_le_abs_memC
abbrev abs_le_ab := @abs_le_ab_memC
abbrev point_mem := @point_memC
abbrev halfI_mem := half_memC
abbrev neg_mem := @ineg_memC
abbrev add_mem := @iadd_memC
abbrev sub_mem := @isub_memC
abbrev mul_mem := @imul_memC
abbrev sq_mem := @isq_memC
abbrev rt_mem_any := @irt_memC
abbrev div_mem := @idiv_memC

lemma cutOpt_isSome {A B : I} {x : ℝ} (hx : Mem A x) (hy : Mem B x) :
    ∃ C, cutOpt A B = some C := by
  obtain ⟨C, hC, _⟩ := cert_cut_isSome hx hy
  exact ⟨C, hC⟩

lemma cutOpt_sound {A B C : I} (hc : cutOpt A B = some C) {x : ℝ}
    (hx : Mem A x) (hy : Mem B x) : Mem C x := by
  unfold cutOpt at hc
  have heq := cert_cutOpt_eq A B
  rw [hc] at heq
  cases hI : Interval.cutOpt (toI A) (toI B) with
  | none => simp [hI] at heq
  | some D =>
      simp [hI] at heq
      subst heq
      have hm := Interval.cutOpt_sound hI hx hy
      simpa [Mem, MemC, toI, ofI] using hm

lemma cutOpt_fail {A B : I} (hc : cutOpt A B = none) : ¬ ∃ x, Mem A x ∧ Mem B x :=
  cert_cut_fail hc

lemma restrictTo_isSome {A : I} {a b : ℤ} {x : ℝ} (hx : Mem A x)
    (ha : (a : ℝ) ≤ D0R * x) (hb : D0R * x ≤ (b : ℝ)) :
    ∃ C, restrictTo A a b = some C := by
  obtain ⟨C, hC, _⟩ := cert_restrict_isSome hx (by simpa [D0R] using ha) (by simpa [D0R] using hb)
  exact ⟨C, hC⟩

lemma restrictTo_sound {A : I} {a b : ℤ} {C : I}
    (hc : restrictTo A a b = some C) {x : ℝ} (hx : Mem A x)
    (ha : (a : ℝ) ≤ D0R * x) (hb : D0R * x ≤ (b : ℝ)) : Mem C x := by
  unfold restrictTo at hc
  have heq := cert_restrictTo_eq A a b
  rw [hc] at heq
  cases hI : Interval.restrictTo (toI A) a b with
  | none => simp [hI] at heq
  | some D =>
      simp [hI] at heq
      subst heq
      have hm := Interval.restrictTo_sound hI hx (by simpa [D0R] using ha) (by simpa [D0R] using hb)
      simpa [Mem, MemC, toI, ofI] using hm

lemma le_of_D0_mul_le {a b : ℝ} (h : D0R * a ≤ D0R * b) : a ≤ b :=
  le_of_mul_le_mul_left h D0_posR

lemma int_max_cast_le {a b : ℤ} {x : ℝ} (ha : (a : ℝ) ≤ x) (hb : (b : ℝ) ≤ x) :
    ((max a b : ℤ) : ℝ) ≤ x := by
  rw [Int.cast_max]; exact max_le ha hb

lemma int_min_cast_le {a b : ℤ} {x : ℝ} (ha : x ≤ (a : ℝ)) (hb : x ≤ (b : ℝ)) :
    x ≤ ((min a b : ℤ) : ℝ) := by
  rw [Int.cast_min]; exact le_min ha hb

lemma cdiv_two_eq (n : ℤ) : cdiv n 2 = (n + 1) / 2 := by
  change Interval.cdiv n 2 = (n + 1) / 2
  rw [Interval.ceil_div_eq n (by decide : (0 : ℤ) < 2)]
  congr 1; ring

lemma cdiv_two_bound (n : ℤ) (x : ℝ) (h : 2 * x ≤ (n : ℝ)) :
    x ≤ ((cdiv n 2 : ℤ) : ℝ) := by
  have hc := Interval.le_cdiv_mul n (b := 2) (by decide : (0 : ℤ) < 2)
  have hc2 : (n : ℝ) ≤ 2 * ((Interval.cdiv n 2 : ℤ) : ℝ) := by
    calc (n : ℝ) ≤ ((Interval.cdiv n 2 : ℤ) : ℝ) * (2 : ℝ) := hc
      _ = 2 * ((Interval.cdiv n 2 : ℤ) : ℝ) := by ring
  linarith

end Sphere.Work.M341.Far.CertRules
