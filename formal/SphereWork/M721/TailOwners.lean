import SphereWork.M721.TailSuperposition
import SphereWork.M721.TailAssembly
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! Partition the retained tail into rows 0, 3, 4, and 6 exactly.
In particular, the C1-dependent horizontal force stays in owner 0
even though the explicit C1 angular square has been discarded. -/
noncomputable section
namespace Sphere.Proofs.M721Work.RealForcePacket

def singleOwner (i : Fin 11) : Fin 4 :=
  if i=3 then 1 else if i=4 then 2 else if i=6 then 3 else 0

def pairOwner (i : Fin 6) : Fin 4 :=
  if i=3 then 1 else if i=4 then 2 else 0

def forOwner (F : RealForcePacket) (i : Fin 4) : RealForcePacket :=
  ⟨(fun j => if singleOwner j=i then F.S j else 0),
   (fun j => if pairOwner j=i then F.C j else 0),
   (fun j => if pairOwner j=i then F.J j else 0),
   (if i=0 then F.h else 0),(if i=0 then F.l2 else 0),(if i=1 then F.l3 else 0)⟩

lemma owner_partition (F : RealForcePacket) :
    (((F.forOwner 0).add (F.forOwner 1)).add (F.forOwner 2)).add (F.forOwner 3)=F := by
  cases F
  simp [forOwner,add]
  refine ⟨?_,?_,?_⟩ <;> funext j <;> fin_cases j <;> simp [singleOwner,pairOwner]

theorem owner_value_partition (T : ForceTerms) (F : RealForcePacket) (X W D P N db z : ℝ) :
    value T (F.forOwner 0) X W D P N db z+
      value T (F.forOwner 1) X W D P N db z+
      value T (F.forOwner 2) X W D P N db z+
      value T (F.forOwner 3) X W D P N db z =
      value T F X W D P N db z := by
  rw [← value_add,← value_add,← value_add,owner_partition]

lemma owner_positive_from_normalized (T : ForceTerms) (F : RealForcePacket)
    {w : ℝ} (hw : 0<w) (X W D P N db z : ℝ)
    (h : 0≤value T (F.scale w⁻¹) X W D P N db z) :
    0≤value T F X W D P N db z := by
  rw [value_scale] at h
  have q := mul_nonneg hw.le h
  have hEq : w*(w⁻¹*value T F X W D P N db z)=value T F X W D P N db z := by
    rw [← mul_assoc,mul_inv_cancel₀ hw.ne',one_mul]
  rwa [hEq] at q

theorem force_tail_of_owner_certificates (T : ForceTerms) (F : RealForcePacket)
    (X W D P N db : ℝ) (outside : Bool)
    (h1 : 0≤2*F.C 1*T.cy) (h2 : 0≤2*F.C 2*T.cx*T.cz)
    (h5 : 0≤F.C 5*T.cx*T.cy) (h9 : 0≤(2*T.v*F.S 9/T.cy)*N)
    (hz : 0≤T.a*T.b*T.cz*(F.S 6+F.S 7))
    (howners : ∀ i : Fin 4, 0≤value T ((F.zeroPart outside).forOwner i)
      X W D P N db (if outside then 0 else 1)) :
    0≤value T F X W D P N db 1 := by
  have hh := add_nonneg (add_nonneg (add_nonneg (howners 0) (howners 1)) (howners 2)) (howners 3)
  rw [owner_value_partition] at hh
  exact hh.trans (omit_positive_tail_components T F X W D P N db outside h1 h2 h5 h9 hz)

end Sphere.Proofs.M721Work.RealForcePacket
