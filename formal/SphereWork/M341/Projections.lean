import SphereWork.M341.Contraction

/-!
Compatibility of basis construction and the two-dimensional tests.
Passing through a list of sign constraints preserves the same contracted
pair of intervals, or fails at the same constraint in both checkers.
-/
namespace Sphere.Work.M341.Far.Fast
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

lemma transferPair {α β : Type} {da : α → β} {x : Option (I × I)}
    {y : Option (Cert.I × Cert.I)} {f : I → I → Option α}
    {g : Cert.I → Cert.I → Option β} :
    (Option.map toPair x = y) →
    (∀ a b, Option.map da (f a b) = g (toI a) (toI b)) →
    Option.map da (match x with | none => none | some (a, b) => f a b) =
      (match y with | none => none | some (a, b) => g a b) := by
  intro hx hf
  subst y
  rcases x with _ | ⟨a,b⟩
  · rfl
  · exact hf a b

lemma transferI {α β : Type} {da : α → β} {x : Option I}
    {y : Option Cert.I} {f : I → Option α} {g : Cert.I → Option β} :
    (Option.map toI x = y) →
    (∀ a, Option.map da (f a) = g (toI a)) →
    Option.map da (match x with | none => none | some a => f a) =
      (match y with | none => none | some a => g a) := by
  intro hx hf
  subst y
  cases x with
  | none => rfl
  | some a => exact hf a

@[simp] lemma toOption_if {α β : Type} (p : Prop) [Decidable p] (x y : Option α)
    (f : α → β) : Option.map f (if p then x else y) =
      if p then Option.map f x else Option.map f y := by
  split <;> rfl

@[simp] lemma transfer_ecost (p : Lay) (d : I) :
    toI (ecost p d) =
      Cert.ecost (toLay p) (toI d) := by
  simp [ecost, Cert.ecost]

@[simp] lemma transfer_blockCheck (x y : Lay) (H : I) :
    blockCheck x y H =
      Cert.blockCheck (toLay x) (toLay y) (toI H) := by
  simp [blockCheck, Cert.blockCheck]

lemma decide_nonnegative (x : I) :
    decide (0 ≤ x.r) = decide (0 ≤ (toI x).r) := by simp

@[simp] lemma transfer_cmomCheck (v : Box) :
    cmomCheck v =
      Cert.cmomCheck (toBox v) := by
  unfold cmomCheck Cert.cmomCheck
  refine Eq.trans (decide_nonnegative _) ?_
  apply congrArg (fun a : Cert.I => decide (0 ≤ a.r))
  simp

@[simp] lemma transfer_basisX (a : Basis) (i : Nat) :
    toI (basisX a i) =
      Cert.basisX (toBasis a) i := by
  rcases i with _ | _ | i <;> rfl

@[simp] lemma transfer_basisY (a : Basis) (i : Nat) :
    toI (basisY a i) =
      Cert.basisY (toBasis a) i := by
  rcases i with _ | _ | i <;> rfl

@[simp] lemma transfer_layA (p : Lay) (i : Nat) :
    toI (layA p i) =
      Cert.layA (toLay p) i := by
  rcases i with _ | _ | i <;> rfl

@[simp] lemma transfer_layRv (p : Lay) (i : Nat) :
    toI (layRv p i) =
      Cert.layRv (toLay p) i := by
  rcases i with _ | _ | i <;> rfl

@[simp] lemma transfer_bX0 (L : Lay) :
    toI (bX0 L) =
      Cert.bX0 (toLay L) := by
  simp [bX0, Cert.bX0]

@[simp] lemma transfer_bX1 (L : Lay) :
    toI (bX1 L) =
      Cert.bX1 (toLay L) := by
  simp [bX1, Cert.bX1]

@[simp] lemma transfer_bX2 (L : Lay) :
    toI (bX2 L) =
      Cert.bX2 (toLay L) := by
  simp [bX2, Cert.bX2]

@[simp] lemma transfer_bY1 (L : Lay) :
    toI (bY1 L) =
      Cert.bY1 (toLay L) := by
  simp [bY1, Cert.bY1]

@[simp] lemma transfer_bY2 (L : Lay) :
    toI (bY2 L) =
      Cert.bY2 (toLay L) := by
  simp [bY2, Cert.bY2]

@[simp] lemma transfer_bmx (L : Lay) :
    toI (bmx L) =
      Cert.bmx (toLay L) := by
  simp [bmx, Cert.bmx]

@[simp] lemma transfer_bmy (L : Lay) :
    toI (bmy L) =
      Cert.bmy (toLay L) := by
  simp [bmy, Cert.bmy]

@[simp] lemma transfer_bpx (L : Lay) :
    toI (bpx L) =
      Cert.bpx (toLay L) := by
  simp [bpx, Cert.bpx]

@[simp] lemma transfer_bpy (L : Lay) :
    toI (bpy L) =
      Cert.bpy (toLay L) := by
  simp [bpy, Cert.bpy]

@[simp] lemma transfer_basisInit (L : Lay) :
    Option.map toBasis (basisInit L) =
      Cert.basisInit (toLay L) := by
  simp [basisInit, Cert.basisInit]

@[simp] lemma transfer_projStep (sgn : Int) (AI BI LI ci si : I) :
    Option.map toPair (projStep sgn AI BI LI ci si) =
      Cert.projStep sgn (toI AI) (toI BI) (toI LI) (toI ci) (toI si) := by
  unfold projStep Cert.projStep
  iterate 6
    refine transferBind toI ?_ ?_
    · simp
    intro
  simp

@[simp] lemma transfer_certC' (A B U CI SI : I) :
    toI (certC' A B U CI SI) =
      Cert.certC' (toI A) (toI B) (toI U) (toI CI) (toI SI) := by
  simp [certC', Cert.certC']

@[simp] lemma transfer_certS' (A B U C1 S1 : I) :
    toI (certS' A B U C1 S1) =
      Cert.certS' (toI A) (toI B) (toI U) (toI C1) (toI S1) := by
  simp [certS', Cert.certS']

@[simp] lemma transfer_applyBlock1C (A B U CI SI : I) :
    Option.map toPair (applyBlock1C A B U CI SI) =
      Cert.applyBlock1C (toI A) (toI B) (toI U) (toI CI) (toI SI) := by
  unfold applyBlock1C Cert.applyBlock1C
  refine transferIf ?_ ?_ ?_
  · simp
  refine transferIf ?_ ?_ ?_
  · simp
  · rfl
  · refine transferI ?_ ?_
    · simp
    intro
    simp
  · simp

@[simp] lemma transfer_applyBlock2C (A B U C1 S1 : I) :
    Option.map toPair (applyBlock2C A B U C1 S1) =
      Cert.applyBlock2C (toI A) (toI B) (toI U) (toI C1) (toI S1) := by
  unfold applyBlock2C Cert.applyBlock2C
  refine transferIf ?_ ?_ ?_
  · simp
  refine transferIf ?_ ?_ ?_
  · simp
  · rfl
  · refine transferI ?_ ?_
    · simp
    intro
    simp
  · simp

@[simp] lemma transfer_applyStep (sgn k : Int) (AI BI UI CI SI : I) :
    Option.map toPair (applyStep sgn k AI BI UI CI SI) =
      Cert.applyStep sgn k (toI AI) (toI BI) (toI UI) (toI CI) (toI SI) := by
  unfold applyStep Cert.applyStep
  refine transferIf ?_ ?_ ?_
  · simp
  · rfl
  refine transferPair ?_ ?_
  · simp
  intro _ _
  simp

@[simp] lemma transfer_phaseAB (a b : Basis) (e : Int) (i j : Nat) :
    toPair (phaseAB a b e i j) =
      Cert.phaseAB (toBasis a) (toBasis b) e i j := by
  simp [phaseAB, Cert.phaseAB]

@[simp] lemma transfer_phaseZ (x y : Lay) (H : I) (i j : Nat) :
    toI (phaseZ x y H i j) =
      Cert.phaseZ (toLay x) (toLay y) (toI H) i j := by
  simp [phaseZ, Cert.phaseZ]

@[simp] lemma toI_phaseA (a b : Basis) (e : Int) (i j : Nat) :
    toI (phaseAB a b e i j).1 = (Cert.phaseAB (toBasis a) (toBasis b) e i j).1 :=
  congrArg Prod.fst (transfer_phaseAB a b e i j)

@[simp] lemma toI_phaseB (a b : Basis) (e : Int) (i j : Nat) :
    toI (phaseAB a b e i j).2 = (Cert.phaseAB (toBasis a) (toBasis b) e i j).2 :=
  congrArg Prod.snd (transfer_phaseAB a b e i j)

@[simp] lemma transfer_projPair (x y : Lay) (H : I) (a b : Basis) (e sgn : Int)
    (ij : Nat × Nat) (c s : I) :
    Option.map toPair (projPair x y H a b e sgn ij c s) =
      Cert.projPair (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) e sgn ij (toI c) (toI s) := by
  simp [projPair, Cert.projPair]

lemma pairPass_transfer {α : Type} (step : α → I → I → Option (I × I))
    (step' : α → Cert.I → Cert.I → Option (Cert.I × Cert.I))
    (pass : List α → Cert.I → Cert.I → Option (Cert.I × Cert.I))
    (hf : ∀ i c s, Option.map toPair (step i c s) = step' i (toI c) (toI s))
    (hz : ∀ c s, pass [] c s = some (c,s))
    (hs : ∀ i ts c s, pass (i :: ts) c s =
       match step' i c s with
       | none => none
       | some (c', s') => pass ts c' s')
    (ts : List α) (c s : I) :
    Option.map toPair (pairPass step ts c s) = pass ts (toI c) (toI s) := by
  induction ts generalizing c s with
  | nil => rw [hz]; rfl
  | cons i ts ih =>
    rw [pairPass, hs]
    exact transferPair (hf i c s) ih

@[simp] lemma transfer_projPass (x y : Lay) (H : I) (a b : Basis) (e sgn : Int) (ts : List (Nat × Nat)) (c s : I) :
    Option.map toPair (projPass x y H a b e sgn ts c s) =
      Cert.projPass (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) e sgn ts (toI c) (toI s) := by
  exact pairPass_transfer (projPair x y H a b e sgn)
    (Cert.projPair (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) e sgn)
    (Cert.projPass (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) e sgn)
    (fun i c s => transfer_projPair x y H a b e sgn i c s)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) ts c s

@[simp] lemma transfer_matrixPair (x y : Lay) (H : I) (a b : Basis) (e : Int)
    (cp sp : I) (ij : Nat × Nat) :
    matrixPair x y H a b e cp sp ij =
      Cert.matrixPair (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) e (toI cp) (toI sp) ij := by
  simp [matrixPair, Cert.matrixPair]

@[simp] lemma transfer_matrixPass (x y : Lay) (H : I) (a b : Basis) (e : Int)
    (cp sp : I) (ts : List (Nat × Nat)) :
    matrixPass x y H a b e cp sp ts =
      Cert.matrixPass (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) e (toI cp) (toI sp) ts := by
  unfold matrixPass
  induction ts with
  | nil => rfl
  | cons i ts ih =>
    rw [allPass, Cert.matrixPass, transfer_matrixPair, ih]

@[simp] lemma transfer_cpI (sgn k : Int) (C : I) :
    toI (cpI sgn k C) =
      Cert.cpI sgn k (toI C) := by
  simp [cpI, Cert.cpI]

@[simp] lemma transfer_spI (k : Int) (S : I) :
    toI (spI k S) =
      Cert.spI k (toI S) := by
  simp [spI, Cert.spI]

@[simp] lemma transfer_rhoZero1 (a b : Basis) (e sgn k : Int) (C S : I) :
    toI (rhoZero1 a b e sgn k C S) =
      Cert.rhoZero1 (toBasis a) (toBasis b) e sgn k (toI C) (toI S) := by
  simp [rhoZero1, Cert.rhoZero1]

@[simp] lemma transfer_rhoZero2 (a b : Basis) (e sgn k : Int) (C S : I) :
    toI (rhoZero2 a b e sgn k C S) =
      Cert.rhoZero2 (toBasis a) (toBasis b) e sgn k (toI C) (toI S) := by
  simp [rhoZero2, Cert.rhoZero2]

@[simp] lemma transfer_crossXX (a : Basis) (ii jj : Int) :
    toI (crossXX a ii jj) =
      Cert.crossXX (toBasis a) ii jj := by
  simp [crossXX, Cert.crossXX]

@[simp] lemma transfer_crossYY (a : Basis) (ii jj : Int) :
    toI (crossYY a ii jj) =
      Cert.crossYY (toBasis a) ii jj := by
  simp [crossYY, Cert.crossYY]

@[simp] lemma transfer_crossZ (x : Lay) (H : I) (ii jj : Int) :
    toI (crossZ x H ii jj) =
      Cert.crossZ (toLay x) (toI H) ii jj := by
  simp [crossZ, Cert.crossZ]

@[simp] lemma transfer_crossA (_x _y : Lay) (_H : I) (a b : Basis) (e : Int)
    (ii jj rr tt : Int) :
    toI (crossA _x _y _H a b e ii jj rr tt) =
      Cert.crossA (toLay _x) (toLay _y) (toI _H) (toBasis a) (toBasis b) e ii jj rr tt := by
  simp [crossA, Cert.crossA]

@[simp] lemma transfer_crossB (_x _y : Lay) (_H : I) (a b : Basis) (e : Int)
    (ii jj rr tt : Int) :
    toI (crossB _x _y _H a b e ii jj rr tt) =
      Cert.crossB (toLay _x) (toLay _y) (toI _H) (toBasis a) (toBasis b) e ii jj rr tt := by
  simp [crossB, Cert.crossB]

@[simp] lemma transfer_crossU1 (x y : Lay) (H : I) (ii jj rr tt : Int) :
    toI (crossU1 x y H ii jj rr tt) =
      Cert.crossU1 (toLay x) (toLay y) (toI H) ii jj rr tt := by
  simp [crossU1, Cert.crossU1]

@[simp] lemma transfer_crossU2 (x y : Lay) (H : I) (ii jj rr tt : Int) :
    toI (crossU2 x y H ii jj rr tt) =
      Cert.crossU2 (toLay x) (toLay y) (toI H) ii jj rr tt := by
  simp [crossU2, Cert.crossU2]

def certBindPairs (q : Option (Cert.I × Cert.I))
    (f : Cert.I → Cert.I → Option (Cert.I × Cert.I)) : Option (Cert.I × Cert.I) :=
  match q with
  | none => none
  | some (c, s) => f c s

lemma transfer_bindPairs {q : Option (I × I)} {q' : Option (Cert.I × Cert.I)}
    {f : I → I → Option (I × I)} {g : Cert.I → Cert.I → Option (Cert.I × Cert.I)}
    (hq : Option.map toPair q = q')
    (hf : ∀ c s, Option.map toPair (f c s) = g (toI c) (toI s)) :
    Option.map toPair (bindPairs q f) = certBindPairs q' g := by
  subst q'
  rcases q with _ | ⟨c,s⟩
  · rfl
  · exact hf c s

def certBoth (sgn k : Int) (A B U V C S : Cert.I) : Option (Cert.I × Cert.I) :=
  certBindPairs (Cert.applyStep sgn k A B U C S) (Cert.applyStep sgn k (Cert.ineg A) (Cert.ineg B) V)

lemma transfer_applyBoth (sgn k : Int) (A B U V C S : I) :
    Option.map toPair (applyBoth sgn k A B U V C S) =
    certBoth sgn k (toI A) (toI B) (toI U) (toI V) (toI C) (toI S) := by
  unfold applyBoth certBoth
  refine transfer_bindPairs ?_ ?_
  · exact transfer_applyStep sgn k A B U C S
  intro c s
  rw [transfer_applyStep, toI_ineg, toI_ineg]

lemma cert_crossOne (x y : Cert.Lay) (H : Cert.I) (a b : Cert.Basis) (e sgn k : Int)
    (C S : Cert.I) (task : Int × Int × Int × Int) :
    Cert.crossOne x y H a b e sgn k C S task =
    certBoth sgn k
      (Cert.crossA x y H a b e task.1 task.2.1 task.2.2.1 task.2.2.2)
      (Cert.crossB x y H a b e task.1 task.2.1 task.2.2.1 task.2.2.2)
      (Cert.crossU1 x y H task.1 task.2.1 task.2.2.1 task.2.2.2)
      (Cert.crossU2 x y H task.1 task.2.1 task.2.2.1 task.2.2.2) C S := by
  unfold Cert.crossOne certBoth
  dsimp only
  cases h : Cert.applyStep sgn k
      (Cert.crossA x y H a b e task.1 task.2.1 task.2.2.1 task.2.2.2)
      (Cert.crossB x y H a b e task.1 task.2.1 task.2.2.1 task.2.2.2)
      (Cert.crossU1 x y H task.1 task.2.1 task.2.2.1 task.2.2.2) C S with
  | none => rfl
  | some p => cases p; rfl

@[simp] lemma transfer_crossOne (x y : Lay) (H : I) (a b : Basis) (e sgn k : Int)
    (C S : I) (task : Int × Int × Int × Int) :
    Option.map toPair (crossOne x y H a b e sgn k C S task) =
      Cert.crossOne (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) e sgn k (toI C) (toI S) task := by
  rw [cert_crossOne]
  unfold crossOne
  simp only [transfer_applyBoth, transfer_crossA, transfer_crossB, transfer_crossU1, transfer_crossU2]

@[simp] lemma transfer_crossPass (x y : Lay) (H : I) (a b : Basis) (e sgn k : Int) (ts : List (Int × Int × Int × Int)) (c s : I) :
    Option.map toPair (crossPass x y H a b e sgn k ts c s) =
      Cert.crossPass (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) e sgn k ts (toI c) (toI s) := by
  exact pairPass_transfer (fun i c s => crossOne x y H a b e sgn k c s i)
    (fun i c s => Cert.crossOne (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) e sgn k c s i)
    (Cert.crossPass (toLay x) (toLay y) (toI H) (toBasis a) (toBasis b) e sgn k)
    (fun i c s => transfer_crossOne x y H a b e sgn k c s i)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) ts c s

end Sphere.Work.M341.Far.Fast
