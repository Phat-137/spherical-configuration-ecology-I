import SphereWork.M614.Potentials

/-! Directional gradient on the unconstrained chart. -/
noncomputable section
open scoped RealInnerProductSpace Topology
open Filter
namespace Sphere.Proofs.M614Work
open Sphere.Tasks

/-- The tangent of the chart in the direction v. -/
def L (u v : Points 7) : Points 7 := fun i =>
  (2*(1+‖u i‖^2)⁻¹) • (v i - ⟪u i,v i⟫ • (bipyramid i + Y u i))

def pairD (b : Bool) (u v : Points 7) (i j : Fin 7) : ℝ :=
  weight b ⟪Y u i,Y u j⟫ * (⟪L u v i,Y u j⟫ + ⟪Y u i,L u v j⟫)

def D (b : Bool) (u v : Points 7) : ℝ :=
  ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j), pairD b u v i j

theorem Y_line (u v : Points 7) (i : Fin 7) :
    HasDerivAt (fun t : ℝ => Y (u + t • v) i) (L u v i) 0 :=
  pointChart_line_hasDerivAt _ _ _

theorem near_edges :
    ∀ᶠ u in 𝓝 (0 : Points 7), ∀ i j : Fin 7, i < j → ⟪Y u i,Y u j⟫ < 1 := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases h : i < j
  · have he := ((Y_smooth 0 i).inner ℝ (Y_smooth 0 j)).continuousAt
    have ht : ⟪Y 0 i, Y 0 j⟫ < 1 := by simpa only [Y_zero] using base_lt i j h
    filter_upwards [he.eventually (gt_mem_nhds ht)] with x hx
    exact fun _ => hx
  · exact Eventually.of_forall fun _ h' => (h h').elim

theorem edge_sum_deriv {F : Fin 7 → Fin 7 → ℝ → ℝ} {G : Fin 7 → Fin 7 → ℝ}
    (h : ∀ i j, i < j → HasDerivAt (F i j) (G i j) 0) :
    HasDerivAt (fun t => ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j), F i j t)
      (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j), G i j) 0 := by
  refine HasDerivAt.fun_sum (A := fun i t => ∑ j ∈ Finset.univ.filter (fun j => i < j), F i j t)
    (A' := fun i => ∑ j ∈ Finset.univ.filter (fun j => i < j), G i j) ?_
  intro i _
  exact HasDerivAt.fun_sum (A := F i) (A' := G i) fun j hj => h i j (Finset.mem_filter.mp hj).2

theorem line_first (b : Bool) {u : Points 7}
    (hu : ∀ i j : Fin 7, i < j → ⟪Y u i,Y u j⟫ < 1) (v : Points 7) :
    HasDerivAt (fun t : ℝ => H b (u + t • v)) (D b u v) 0 := by
  refine edge_sum_deriv
    (F := fun i j t => potential b ⟪Y (u + t • v) i, Y (u + t • v) j⟫)
    (G := pairD b u v) ?_
  intro i j hj
  have hp := hu i j hj
  have h := (Y_line u v i).inner ℝ (Y_line u v j)
  have hp' : ⟪Y (u + (0:ℝ) • v) i,Y (u + (0:ℝ) • v) j⟫ < 1 := by simpa using hp
  have hd := (pot_hasDeriv b hp').comp (h := fun t => ⟪Y (u + t • v) i,Y (u + t • v) j⟫) 0 h
  simp only [zero_smul, add_zero, Function.comp_def] at hd
  unfold pairD
  rwa [add_comm ⟪L u v i,Y u j⟫]

theorem near_first (b : Bool) :
    ∀ᶠ u in 𝓝 (0 : Points 7), ∀ v : Points 7, fderiv ℝ (H b) u v = D b u v := by
  filter_upwards [near_edges,(H_smooth b).eventually (by norm_num)] with u hu hs v
  have hd := (hs.differentiableAt (by norm_num)).hasFDerivAt
  have ht : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add u
  have hf : HasFDerivAt (H b) (fderiv ℝ (H b) u) (u + (0:ℝ) • v) := by simpa using hd
  exact (hf.comp_hasDerivAt (l := H b) (f := fun t : ℝ => u+t • v) 0 ht).unique (line_first b hu v)

end Sphere.Proofs.M614Work
