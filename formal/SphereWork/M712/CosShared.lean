import SphereWork.M712.Centered
namespace Sphere.M712Bridge.Fx.Shared
open Sphere.Tasks
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false
inductive GridTable where
  | empty
  | fork (key : ℤ) (v : R) (l r : GridTable)
def valid : GridTable → Bool
  | .empty => true
  | .fork k v l r => decide (v = cp k) && valid l && valid r
def lookup (i : ℤ) : GridTable → R
  | .empty => cp i
  | .fork k v l r => if i = k then v else if i < k then lookup i l else lookup i r
theorem correct (i : ℤ) (t : GridTable) (h : valid t = true) : lookup i t = cp i := by
  induction t with
  | empty => rfl
  | fork k v l r hl hr =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [lookup]
    split
    · next e => subst i; exact h.1.1
    · split
      · exact hl h.1.2
      · exact hr h.2
def get (t : GridTable) (i : ℤ) := lookup i t
theorem get_eq (t : GridTable) (h : valid t = true) : get t = cp := funext fun i => correct i t h

def cached_foldCos (t : GridTable) (l u : ℤ) : R :=
  (if u ≤ S then (get t u).1 else if S ≤ l then (get t (2*S-l)).1 else -S,
    (get t (min l (2*S-u))).2)
theorem foldCos_eq (t : GridTable) (h : valid t = true) : cached_foldCos t = foldCos := by
  funext l u
  simp only [cached_foldCos, foldCos, get_eq t h]

def cached_circ (t : GridTable) (a : R) : R :=
  let r := absR a
  if r.2 ≤ 2*S then cached_foldCos t r.1 r.2 else (-S,S)
theorem circ_eq (t : GridTable) (h : valid t = true) : cached_circ t = circ := by
  funext a
  simp only [cached_circ, circ, foldCos_eq t h]

def cached_sinc (t : GridTable) (a : R) := cached_circ t (sub (point 549755813888) a)
theorem sinc_eq (t : GridTable) (h : valid t = true) : cached_sinc t = sinc := by
  funext a
  simp only [cached_sinc, sinc, circ_eq t h]

def cached_trig (t : GridTable) (i : R) : Trig := ⟨cached_circ t i,cached_sinc t i⟩
theorem trig_eq (t : GridTable) (h : valid t = true) : cached_trig t = trig := by
  funext i
  simp only [cached_trig, trig, circ_eq t h, sinc_eq t h]

def cached_err (t : GridTable) (s arg : R) (v w u : Arc) :=
  let V := cached_trig t v.span
  let W := cached_trig t w.span
  let U := cached_trig t u.span
  remainder v.rad w.rad u.rad (cap (dotR s arg V W U)) (dotR (point 0) arg V W U)
    (dotR s arg V.turn W.turn U) (dotR (point 0) arg V.turn W U.turn)
    (dotR (point 0) arg V W.turn U.turn)
theorem err_eq (t : GridTable) (h : valid t = true) : cached_err t = err := by
  funext s b v w u
  simp only [cached_err, err, trig_eq t h]

def cached_jet (t : GridTable) (s arg : R) (v w u : Arc) : Jet :=
  let V := cached_trig t v.centre
  let W := cached_trig t w.centre
  let U := cached_trig t u.centre
  let dv := dotR s arg V.turn W U
  let dw := dotR s arg V W.turn U
  let du := dotR (point 0) arg V W U.turn
  ⟨sub (dotR s arg V W U) (cached_err t s arg v w u),
    fun i => add (add (mul (v.g i) dv) (mul (w.g i) dw)) (mul (u.g i) du)⟩
theorem jet_eq (t : GridTable) (h : valid t = true) : cached_jet t = jet := by
  funext s b v w u
  simp only [cached_jet, jet, trig_eq t h, err_eq t h]

def cached_jets (t : GridTable) (B : Box) : Fin 12 → Jet :=
  let r := Arc.axis B
  let z := Arc.fixed (point 0)
  let o := Arc.fixed Ione
  let p := (r 3).plus (r 4)
  let q := (r 5).minus (r 3)
  let m := ((r 4).plus (r 5)).minus o
  ![cached_jet t (point 0) (neg Ione) (r 0) (r 3) z,
    cached_jet t (point 0) Ione (r 1) (r 4) z,
    cached_jet t (point 0) Ione (r 2) (r 5) z,
    cached_jet t (point 0) Ione ((r 0).plus (r 0)) z z,
    cached_jet t (point 0) Ione ((r 1).plus (r 1)) z z,
    cached_jet t (point 0) Ione ((r 2).plus (r 2)) z z,
    cached_jet t Ione (neg Ione) (r 0) (r 1) p,
    cached_jet t Ione (neg Ione) (r 0) (r 2) q,
    cached_jet t Ione (neg Ione) (r 1) (r 2) m,
    cached_jet t (neg Ione) (neg Ione) (r 0) (r 1) p,
    cached_jet t (neg Ione) (neg Ione) (r 0) (r 2) q,
    cached_jet t (neg Ione) (neg Ione) (r 1) (r 2) m]
theorem jets_eq (t : GridTable) (h : valid t = true) : cached_jets t = jets := by
  funext B
  simp only [cached_jets, jets, jet_eq t h]

def cached_planned (t : GridTable) (B : Box) (jetRoute : Bool) (w : Witness) (n : ℕ) : Witness :=
  let slope := if jetRoute then (linearI B (cached_jets t B) w.Z n).1
               else (slopeI (fun i => cap ((tight B).T i)) w.Z n).1
  ⟨w.Z,slope,(interceptI w.Z n).1⟩
theorem planned_eq (t : GridTable) (h : valid t = true) : cached_planned t = planned := by
  funext B r w n
  simp only [cached_planned, planned, jets_eq t h]

def cached_scheduled (t : GridTable) (B : Box) (n : ℕ) : List Bool → Windows → Bool
  | [r], .tail w u =>
    let z := cached_planned t B r w n
    nonneg w && decide (0 ≤ z.s ∧ (refI (n+1)).2 - u ≤ ((n+1:ℕ):ℤ)*(z.s-w.s) + (z.c-w.c))
  | r::rs, .chord w k u v rest =>
    let z := cached_planned t B r w n
    nonneg w && decide ((refI (n+1)).2 - u ≤ ((n+1:ℕ):ℤ)*(z.s-w.s) + (z.c-w.c) ∧
      (refI k).2 - v ≤ (k:ℤ)*(z.s-w.s) + (z.c-w.c)) && cached_scheduled t B k rs rest
  | _, _ => false
theorem scheduled_eq (t : GridTable) (h : valid t = true) : cached_scheduled t = scheduled := by
  funext B n rs ws
  induction ws generalizing n rs with
  | tail w u =>
    cases rs with
    | nil => rfl
    | cons r rs =>
      cases rs with
      | nil => simp only [scheduled,cached_scheduled,planned_eq t h]
      | cons => rfl
  | chord w k u v rest ih =>
    cases rs with
    | nil => rfl
    | cons r rs => simp only [scheduled,cached_scheduled,planned_eq t h,ih]
#print axioms scheduled_eq
end Sphere.M712Bridge.Fx.Shared
