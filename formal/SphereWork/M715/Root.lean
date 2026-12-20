import SphereTasks.Part7
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
namespace Sphere.M715
open Sphere.Tasks
open scoped RealInnerProductSpace Topology

def Wins (a b m h k d : ℝ) : Prop :=
  ∀ f, ShiftSeries f →
    let X := oneFixed a b m h k d
    ∀ σ, Paired X mirrorNormal σ →
    ∃ (γ : ℝ → Points 7) (r : ℝ), γ 0 = X ∧ DifferentiableAt ℝ γ 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), Configuration (γ t) ∧ Paired (γ t) mirrorNormal σ) ∧
      0 < r ∧ HasDerivAt (fun t => Energy (dot f) (γ t)) r 0

def Root (large : Bool) (a b m H R w : ℝ) : Prop :=
  R ∈ Set.Icc 0 1 ∧ w ∈ Set.Icc 0 1 ∧
    if large then
      a ∈ Set.Icc 0.70 0.87 ∧ b ∈ Set.Icc 0.07 0.30 ∧ m ∈ Set.Icc 0.62 0.80 ∧ H ∈ Set.Icc 0 0.24
    else
      a ∈ Set.Icc 0.62 0.807 ∧ b ∈ Set.Icc 0 0.30 ∧ m ∈ Set.Icc 0.55 0.807 ∧ H ∈ Set.Icc 0 0.4

def AtPoint (a b m H R w : ℝ) : Prop :=
  let k := (1-R)*H
  let h := 2*w*k
  let d := R*H
  sevenRegion a b m h k d 0.30 → 0 < H → 0 < R → R < 1 → w < 1 →
    (a*w+b)*(1-R) < m*R → Wins a b m h k d

def RootGoal (large : Bool) : Prop :=
  ∀ a b m H R w, Root large a b m H R w → AtPoint a b m H R w

private theorem ip (u v : E) :
    ⟪u,v⟫ = u 0*v 0 + u 1*v 1 + u 2*v 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,add_assoc,mul_comm]

private theorem pair_bound {x y : ℝ} (hn : ‖pairPoint x y‖ = 1)
    (he : ⟪pairPoint x y, pairBack x y⟫ ≤ 0.30) : x^2 + y^2 ≤ 0.65 := by
  have eq := real_inner_self_eq_norm_sq (pairPoint x y)
  rw [hn,ip] at eq
  simp [ip,pairPoint,pairBack,xyz] at eq he
  nlinarith

set_option maxHeartbeats 1000000 in
theorem assemble (small : RootGoal false) (large : RootGoal true) : Sphere.Tasks.M715 := by
  intro f a b m h k d hf hr hd hh hmix
  have hk : 0 < k := by
    have hn : 0 ≤ h := hr.2.elim (fun t => t.2.2.2.2.2.1.1) (fun t => t.2.2.2.2.2.1.1)
    linarith
  let H := k+d
  have hH : 0 < H := add_pos hk hd
  let R := d/H
  let w := h/(2*k)
  have hR : 0 < R := div_pos hd hH
  have hr1 : R < 1 := (div_lt_one hH).2 (by unfold H; linarith)
  have hw1 : w < 1 := (div_lt_one (by positivity : 0 < 2*k)).2 hh
  have he : R*H = d := div_mul_cancel₀ _ hH.ne'
  have ke : (1-R)*H = k := by rw [sub_mul, he, one_mul]; unfold H; ring
  have we : 2*w*k = h := by
    rw [mul_comm 2, mul_assoc]
    exact div_mul_cancel₀ _ (by positivity)
  have hm : (a*w+b)*(1-R) < m*R := by
    apply lt_of_mul_lt_mul_right _ hH.le
    rw [mul_assoc, ke, mul_assoc, he]
    have hw := congrArg (fun z => a*z) we
    change a*(2*w*k) = a*h at hw
    linarith
  have hp : AtPoint a b m H R w := by
    rcases hr.2 with ⟨e,edges,ha,hb,hmo,h0,h1,h2⟩ | ⟨_,_,ha,hb,hmo,h0,h1,h2⟩
    · have eb := edges 0 3 (by decide) (by decide)
      have em := edges 5 6 (by decide) (by decide)
      have en := pair_bound (x := -a) (y := h) (hr.1.2 1) e
      have ep := pair_bound (x := b-d) (y := -m-k) (hr.1.2 5) em
      change ⟪xyz 1 0 0,pairPoint (b+d) (m-k)⟫ ≤ 0.30 at eb
      simp [ip,xyz,pairPoint] at eb
      apply small
      refine ⟨⟨hR.le,hr1.le⟩, ⟨div_nonneg h0.1 (by positivity),hw1.le⟩,
        ⟨ha,?_⟩, ⟨hb,?_⟩, ⟨hmo,?_⟩, ⟨hH.le,?_⟩⟩
      · nlinarith [sq_nonneg h]
      · linarith
      · nlinarith [sq_nonneg (b-d)]
      · unfold H; linarith [(le_abs_self k).trans h1,(le_abs_self d).trans h2]
    · apply large
      refine ⟨⟨hR.le,hr1.le⟩, ⟨div_nonneg h0.1 (by positivity),hw1.le⟩,
        ha,hb,hmo, ⟨hH.le,?_⟩⟩
      unfold H; linarith [(le_abs_self k).trans h1,(le_abs_self d).trans h2]
  unfold AtPoint at hp
  try dsimp only at hp
  rw [ke,we,he] at hp
  exact hp hr hH hR hr1 hw1 hm f hf

/-- A split certificate describes a closed dyadic cover. The two branches
    overlap at the cut. Leaf selectors carry the witness for the local test. -/
inductive Tree where
  | leaf : Nat → Tree
  | split : Fin 6 → ℝ → Tree → Tree → Tree

abbrev Params := Fin 6 → ℝ

def Good (x : Params) := AtPoint (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

def certify (leaf : Set Params → Nat → Prop) (s : Set Params) : Tree → Prop
  | .leaf v => leaf s v
  | .split i t u l =>
    certify leaf {x ∈ s | t ≤ x i} u ∧ certify leaf {x ∈ s | x i ≤ t} l

theorem certify_sound {leaf : Set Params → Nat → Prop}
    (valid : ∀ s v, leaf s v → ∀ x ∈ s, Good x)
    {s : Set Params} {tr : Tree} (ok : certify leaf s tr) :
    ∀ x ∈ s, Good x := by
  induction tr generalizing s with
  | leaf v => exact valid s v ok
  | split i t u l iu il =>
    rw [certify] at ok
    intro x hx
    rcases le_total t (x i) with h|h
    · exact iu ok.1 x ⟨hx,h⟩
    · exact il ok.2 x ⟨hx,h⟩

def rootSet (large : Bool) : Set Params :=
  {x | Root large (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)}

theorem rootGoal_of_certify {leaf : Set Params → Nat → Prop}
    (valid : ∀ s v, leaf s v → ∀ x ∈ s, Good x)
    {large : Bool} {tr : Tree} (ok : certify leaf (rootSet large) tr) :
    RootGoal large := by
  intro a b m H R w h
  exact certify_sound valid ok ![a,b,m,H,R,w] h

end Sphere.M715
