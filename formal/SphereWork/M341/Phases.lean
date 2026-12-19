import SphereWork.M341.Projections

/-!
The phase test explores the same sign choices in both representations.
A failed basis construction deliberately leaves the box undecided.
-/
namespace Sphere.Work.M341.Far.Fast
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

lemma passed_transfer (p : Option (I × I)) :
    passed p = (match Option.map toPair p with | some _ => true | none => false) := by
  cases p <;> rfl

lemma transfer_usePair {x : Option (I × I)} {y : Option (Cert.I × Cert.I)}
    {f : I → I → Bool} {g : Cert.I → Cert.I → Bool} :
    (Option.map toPair x = y) →
    (∀ c s, f c s = g (toI c) (toI s)) →
    usePair x f = (match y with | none => false | some (c,s) => g c s) := by
  intro hq hf
  subst y
  rcases x with _ | ⟨c,s⟩
  · rfl
  · exact hf c s

lemma transfer_useBases {x y : Option Basis} {x' y' : Option Cert.Basis}
    {f : Basis → Basis → Bool} {g : Cert.Basis → Cert.Basis → Bool} :
    (Option.map toBasis x = x') → (Option.map toBasis y = y') →
    (∀ a b, f a b = g (toBasis a) (toBasis b)) →
    useBases x y f = (match x', y' with | some a, some b => g a b | _, _ => true) := by
  intro hx hy hf
  subst x'
  subst y'
  cases x <;> cases y
  · rfl
  · rfl
  · rfl
  · exact hf _ _

@[simp] lemma transfer_phaseK (x y : Lay) (H : I) (a b : Basis) (e sgn k : Int)
    (c s : I) :
    phaseK x y H a b e sgn k c s =
      Cert.phaseK (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) e sgn k (toI c) (toI s) := by
  unfold phaseK Cert.phaseK
  simp only [toI_zero, transfer_rhoZero1, transfer_rhoZero2,
    transfer_matrixPass, transfer_cpI, transfer_spI, passed_transfer, transfer_crossPass]
  rfl

@[simp] lemma transfer_phaseKs (x y : Lay) (H : I) (a b : Basis) (e sgn : Int)
    (c s : I) (ts : List Int) :
    phaseKs x y H a b e sgn c s ts =
      Cert.phaseKs (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) e sgn (toI c) (toI s) ts := by
  unfold phaseKs
  induction ts with
  | nil => rfl
  | cons i ts ih =>
    rw [anyPass, Cert.phaseKs, transfer_phaseK, ih]

@[simp] lemma transfer_phaseSign (x y : Lay) (H : I) (a b : Basis) (e sgn : Int)
    (cmr : Z) :
    phaseSign x y H a b e sgn cmr =
      Cert.phaseSign (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) e sgn cmr.val := by
  unfold phaseSign Cert.phaseSign
  refine transfer_usePair ?_ ?_
  · simp
  intro c₁ s₁
  refine transfer_usePair ?_ ?_
  · simp
  intro c₂ s₂
  refine transfer_usePair ?_ ?_
  · exact transfer_projPass x y H a b e sgn pair3 c₂ s₂
  intro c₃ s₃
  exact transfer_phaseKs x y H a b e sgn c₃ s₃ signKs

@[simp] lemma transfer_phaseSigns (x y : Lay) (H : I) (a b : Basis) (e : Int)
    (cmr : Z) (ts : List Int) :
    phaseSigns x y H a b e cmr ts =
      Cert.phaseSigns (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) e cmr.val ts := by
  unfold phaseSigns
  induction ts with
  | nil => rfl
  | cons i ts ih =>
    rw [anyPass, Cert.phaseSigns, transfer_phaseSign, ih]

@[simp] lemma transfer_phaseEs (x y : Lay) (H : I) (a b : Basis) (cmr : Z) (ts : List Int) :
    phaseEs x y H a b cmr ts =
      Cert.phaseEs (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) cmr.val ts := by
  unfold phaseEs
  induction ts with
  | nil => rfl
  | cons i ts ih =>
    rw [anyPass, Cert.phaseEs, transfer_phaseSigns, ih, show signSs = Cert.signSs from rfl]

@[simp] lemma transfer_bodyCr (x y : Lay) (H : I) :
    toI (bodyCr x y H) =
      Cert.bodyCr (toLay x) (toLay y) (toI H) := by
  simp [bodyCr, Cert.bodyCr]

@[simp] lemma transfer_bodyZ (x y : Lay) (H : I) :
    toI (bodyZ x y H) =
      Cert.bodyZ (toLay x) (toLay y) (toI H) := by
  simp [bodyZ, Cert.bodyZ]

@[simp] lemma transfer_bodyCm (x y : Lay) (H : I) (a b : Basis) :
    toI (bodyCm x y H a b) =
      Cert.bodyCm (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) := by
  simp [bodyCm, Cert.bodyCm]

@[simp] lemma transfer_phaseBody (x y : Lay) (H : I) (a b : Basis) :
    phaseBody x y H a b =
      Cert.phaseBody (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) := by
  simp [phaseBody, Cert.phaseBody, show signEs = Cert.signEs from rfl]

@[simp] lemma transfer_phaseCheck (x y : Lay) (H : I) :
    phaseCheck x y H =
      Cert.phaseCheck (toLay x) (toLay y) (toI H) := by
  unfold phaseCheck Cert.phaseCheck
  refine transfer_useBases ?_ ?_ ?_
  · exact transfer_basisInit x
  · exact transfer_basisInit y
  exact transfer_phaseBody x y H

end Sphere.Work.M341.Far.Fast
