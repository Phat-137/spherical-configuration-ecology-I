"""From formal/, build each pinned proof once, then audit the PRs independently."""
from pathlib import Path
import hashlib, os, re, subprocess, sys, tarfile, urllib.request
import accept, build_local as b
from external.check_sources import INPUTS
from make_tasks import parse
from graphlib import TopologicalSorter
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED

seven="ThomsonN7.Solution"
eight="ThomsonCompact.Main.Final"
cache=b.CACHE
root=Path.cwd()
def source(m):
    return root/(m.replace(".","/")+".lean")

def graph():
    deps={}
    def visit(m):
        if m in deps:return
        text=source(m).read_text(encoding="utf8")
        deps[m]=[x for x in re.findall(r"^(?:(?:public|meta|private|all) )*import[ \t]+([\w.]+)",text,re.M)
                 if x.split(".")[0] in ("Lean_Code","ThomsonCompact","AllS","Pilot","Blueprint")]
        for x in deps[m]:visit(x)
    visit(eight)
    return deps

def plan(d):

    order=list(TopologicalSorter({m:sorted(d[m]) for m in sorted(d)}).static_order())
    remaining=set(d)
    labels={}
    for wave in range(30):
        ancestors={}
        clusters={}
        for m in order:
            if m not in remaining: continue
            merged={m}
            for x in d[m]:
                if x in remaining:merged.update(clusters.get(x,()))
            if any(x in remaining and x not in clusters for x in d[m]) or len(merged)>220:continue
            for x in merged:clusters[x]=merged
        bins=[[] for _ in range(min(18,(len(clusters)+119)//120))]
        for c in sorted({tuple(sorted(v)) for v in clusters.values()},key=lambda t:(-len(t),t)):
            min(bins,key=len).extend(c)
        for i,ms in enumerate(bins):
            for m in ms:labels[m]=f"{wave}-{i}"
        remaining.difference_update(clusters)
        print(wave,len(clusters),max(map(len,bins)),len(remaining))
        if not remaining:return labels
    raise ValueError("too many stages")

# Match the exact pinned upstream files before adapting proof steps for Lean 4.36.
# These replacements leave the statements and dependencies unchanged.
# Resolve the vector derivative instance once per file.
VEC3 = 'local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)'.encode()
VEC3_SMUL = 'local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)\n\nset_option synthInstance.maxHeartbeats 100000 in\nlocal instance : ContinuousSMul ℝ ℝ³ := inferInstance'.encode()
ADAPT = {
    'AllS.Units.N_GI.N_centered_quadratic.N_stress_rotation': ("f1bdd66147725d14d11079dda36a8e12f4d55fc9aa17794ec5a5ab0edc9fe741", [(
        """theorem stressH_raw_rotation (k : Fin 8 × Fin 2) (j : Fin 3) :
    stressH (meanTangentRaw k) (boundaryRotation j)=0 := by
  rw [boundaryRotation_mean]
  have hsm (c : ℝ) (u v : TangentCoordinates) : stressH u (c • v)=c*stressH u v := by
    rw [stressH_symm,stressH_smul_left,stressH_symm]
  fin_cases j
  all_goals
    first
    | change stressH (meanTangentRaw k) ((-packingZHeight) • meanTangentRaw (5,0)-meanTangentRaw (6,1))=0
    | change stressH (meanTangentRaw k) (packingZHeight • meanTangentRaw (6,0)-meanTangentRaw (5,1))=0
    | change stressH (meanTangentRaw k) (packingRadius • meanTangentRaw (0,0))=0
    simp only [stressH_sub_right,hsm,meanH_raw]
  all_goals
    rcases k with ⟨k,b⟩
    fin_cases k <;> fin_cases b <;>
      norm_num [meanHEntry,meanScalarWeight,meanPartner,meanPhiEigen,meanMeridianEigen,meanBetaFactor,
        meanSinSign,Fin.ext_iff] <;>
      ring_nf <;> simp [packing_parameters.2.2.1,packingHeight,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] <;> ring_nf <;> norm_num [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

""".encode(),
        """set_option maxHeartbeats 10000000 in
private theorem stressRotationAxis0 (k : Fin 8 × Fin 2) :
    stressH (meanTangentRaw k) ((-packingZHeight) • meanTangentRaw (5,0)-meanTangentRaw (6,1))=0 := by
  have hsm (c : ℝ) (u v : TangentCoordinates) : stressH u (c • v)=c*stressH u v := by
    rw [stressH_symm,stressH_smul_left,stressH_symm]
  simp only [stressH_sub_right,hsm,meanH_raw]
  rcases k with ⟨k,b⟩
  fin_cases k <;> fin_cases b <;>
      norm_num [meanHEntry,meanScalarWeight,meanPartner,meanPhiEigen,meanMeridianEigen,meanBetaFactor,
        meanSinSign,Fin.ext_iff] <;>
      ring_nf <;> (try simp [packing_parameters.2.2.1,packingHeight,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]) <;> ring_nf <;> norm_num [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

set_option maxHeartbeats 10000000 in
private theorem stressRotationAxis1 (k : Fin 8 × Fin 2) :
    stressH (meanTangentRaw k) (packingZHeight • meanTangentRaw (6,0)-meanTangentRaw (5,1))=0 := by
  have hsm (c : ℝ) (u v : TangentCoordinates) : stressH u (c • v)=c*stressH u v := by
    rw [stressH_symm,stressH_smul_left,stressH_symm]
  simp only [stressH_sub_right,hsm,meanH_raw]
  rcases k with ⟨k,b⟩
  fin_cases k <;> fin_cases b <;>
      norm_num [meanHEntry,meanScalarWeight,meanPartner,meanPhiEigen,meanMeridianEigen,meanBetaFactor,
        meanSinSign,Fin.ext_iff] <;>
      ring_nf <;> (try simp [packing_parameters.2.2.1,packingHeight,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]) <;> ring_nf <;> norm_num [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

set_option maxHeartbeats 10000000 in
private theorem stressRotationAxis2 (k : Fin 8 × Fin 2) :
    stressH (meanTangentRaw k) (packingRadius • meanTangentRaw (0,0))=0 := by
  have hsm (c : ℝ) (u v : TangentCoordinates) : stressH u (c • v)=c*stressH u v := by
    rw [stressH_symm,stressH_smul_left,stressH_symm]
  simp only [stressH_sub_right,hsm,meanH_raw]
  rcases k with ⟨k,b⟩
  fin_cases k <;> fin_cases b <;>
      norm_num [meanHEntry,meanScalarWeight,meanPartner,meanPhiEigen,meanMeridianEigen,meanBetaFactor,
        meanSinSign,Fin.ext_iff] <;>
      ring_nf <;> (try simp [packing_parameters.2.2.1,packingHeight,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]) <;> ring_nf <;> norm_num [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem stressH_raw_rotation (k : Fin 8 × Fin 2) (j : Fin 3) :
    stressH (meanTangentRaw k) (boundaryRotation j)=0 := by
  rw [boundaryRotation_mean]
  fin_cases j
  · exact stressRotationAxis0 k
  · exact stressRotationAxis1 k
  · exact stressRotationAxis2 k

""".encode())]),
    "AllS.Units.N_GI.N_signed_mean.N_gram_exact": ("cf68d6c02a1ed3fa23518ba4b28503158b5b78c7b42df946d4ff41023e9bd05d", [
        ('    meanPhiEigen,meanMeridianEigen,meanBetaFactor,meanSinSign,meanPartner]\n  simp [Fin.ext_iff]\n  <;> ring'.encode(), '    meanPhiEigen,meanMeridianEigen,meanBetaFactor,meanSinSign,meanPartner]\n  all_goals (try simp [Fin.ext_iff]) <;> ring'.encode()),
        ('    meanRadialFactor,meanBetaFactor,meanSinSign,meanPartner]\n  simp [Fin.ext_iff]\n  <;> ring'.encode(), '    meanRadialFactor,meanBetaFactor,meanSinSign,meanPartner]\n  all_goals (try simp [Fin.ext_iff]) <;> ring'.encode()),
    ]),
    "AllS.Units.N_GI.N_signed_mean.N_physical_bounds": ("4dec67111f4a86a9d677feaaf428b090538dec3adba24087f3977b5e0e7d12d3", [
        ('  norm_num [Fin.sum_univ_succ,Fin.succ,Fin.instOfNat,Fin.ofNat,meanPartner,meanScalarWeight]\n  simp [Fin.ext_iff]\n  <;> ring'.encode(), '  norm_num [Fin.sum_univ_succ,Fin.succ,Fin.instOfNat,Fin.ofNat,meanPartner,meanScalarWeight]\n  all_goals (try simp [Fin.ext_iff]) <;> ring'.encode()),
    ]),
    "AllS.Units.N_GI.N_centered_quadratic.N_synthesis_helpers": ("919f8345ea4f212c72544103abb5c19ed17528110b69a929aacbf3c4d4668038", [
        ('    centeredPhiEigen,centeredMeridianEigen,centeredBetaFactor,meanSinSign,meanPartner]\n  simp [Fin.ext_iff]\n  <;> ring'.encode(), '    centeredPhiEigen,centeredMeridianEigen,centeredBetaFactor,meanSinSign,meanPartner]\n  all_goals (try simp [Fin.ext_iff]) <;> ring'.encode()),
    ]),
    "AllS.Units.N_GI.N_derivative_stability.N_operator_error": ("4f6d165fbbfb26621737f08e8892909f6c75ef79b87e1271c6d973faafe4ee4d", [
        ('    have := chartStretch_nonneg ‖q‖\n    positivity'.encode(), '    have hr : 0 ≤ chartMinRoot ‖q‖ := Real.sqrt_nonneg _\n    exact add_nonneg (chartStretch_nonneg _) (div_nonneg zero_le_one hr)'.encode()),
    ]),
    "AllS.Units.N_GI.N_trial_ceiling.N_scalar_log": ("edc38d5f18c5eeafea073c08c310002fb6aa97ad6516321bf3fde8a57339f435", [
        ('      (((hasDerivAt_id t).pow 2).div\n        (((hasDerivAt_const t 1).sub (hasDerivAt_id t)).const_mul 2) (by positivity))).add'.encode(), '      (((hasDerivAt_id t).pow 2).div\n        (((hasDerivAt_const t 1).sub (hasDerivAt_id t)).const_mul 2) (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hne))).add'.encode()),
    ]),
    "AllS.Units.N_GI.N_contact_spectrum.N_gram_exact": ("e86767a962b39036fb4cc0310d06fcd6797e343b5f0ed7af3ad5f32814a6bd98", [
        ('  norm_num [Fin.sum_univ_succ,Fin.succ,Fin.instOfNat,Fin.ofNat,contactGramEntry,contactBlockSum,contactBlockValue,contactGramDiagonal]\n  dsimp'.encode(), '  norm_num [Fin.sum_univ_succ,Fin.succ,Fin.instOfNat,Fin.ofNat,contactGramEntry,contactBlockSum,contactBlockValue,contactGramDiagonal]\n  try dsimp'.encode()),
        ('  norm_num [Fin.sum_univ_succ,Fin.succ,Fin.instOfNat,Fin.ofNat,boundaryWeight,boundaryBasisIndex,contactRawNormSquare,hH]\n  dsimp'.encode(), '  norm_num [Fin.sum_univ_succ,Fin.succ,Fin.instOfNat,Fin.ofNat,boundaryWeight,boundaryBasisIndex,contactRawNormSquare,hH]\n  try dsimp'.encode()),
    ]),
    "AllS.Units.N_GI.N_full_hessian.N_negative_part": ("576feaa23f9bab5239372fc3d158ca838054dca9ebe4d5b327865f33e040de5c", [
        ('  norm_num [unorderedPairs,Finset.sum_filter,Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.succ,Fin.instOfNat,Fin.ofNat]\n  dsimp'.encode(), '  norm_num [unorderedPairs,Finset.sum_filter,Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.succ,Fin.instOfNat,Fin.ofNat]\n  try dsimp'.encode()),
    ]),
    "ThomsonCompact.Floor.B.SoundRowT": ("d49b8fd75746981b1ee180134539433b4faa3f215558e0d1c143cec5eeeaa9be", [
        ("    rw [hLV, List.map_map, list_sum_range', ← pval_eval, Finset.mul_sum]\n    congr 1".encode(), "    rw [hLV, List.map_map, list_sum_range', ← pval_eval, Finset.mul_sum]\n    refine congrArg (fun z : ℝ => z / 2 ^ Fp) ?_".encode()),
        ('      rw [← zpow_natCast (2 : ℝ) Fp, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]\n      congr 1; ring'.encode(), '      rw [← zpow_natCast (2 : ℝ) Fp, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]\n      refine congrArg (fun z : ℤ => (2 : ℝ) ^ z) ?_\n      ring'.encode()),
        ('      rw [hBd, hP, hK, ← zpow_natCast (2 : ℝ) FpDn, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]\n      congr 1; rw [hFDz]; ring'.encode(), '      rw [hBd, hP, hK, ← zpow_natCast (2 : ℝ) FpDn, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]\n      refine congrArg (fun z : ℤ => (2 : ℝ) ^ z) ?_\n      rw [hFDz]; ring'.encode()),
    ]),
    "ThomsonCompact.CoeffMap.GramSound": ("a32282092b392aa1bc9455d42a5e55a0e488ad8e18b82bf764c5775949daa305", [
        ('          ← zpow_add₀ (by norm_num)]\n        congr 1'.encode(), '          ← zpow_add₀ (by norm_num)]\n        refine congrArg (fun z : ℤ => (2 : ℚ) ^ z) ?_'.encode()),
    ]),
    "ThomsonCompact.CoeffMap.Deg.W0LinkD": ("10e365bbdcb7f36523ff55986979f5bb05187e88152b6e1409a284a1eede021d", [
        ('    simp only [sourceKernelL, momentCoordinateKernel, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]\n    rfl'.encode(), '    simp only [sourceKernelL, momentCoordinateKernel, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul] <;> rfl'.encode()),
        ('    simp only [sourceKernelL, scalarCoordinateKernel, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]\n    rfl'.encode(), '    simp only [sourceKernelL, scalarCoordinateKernel, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul] <;> rfl'.encode()),
    ]),
    "AllS.Units.N_GI.N_variance_sharp.N_column_dual_bound": ("a53819bd5c923ea1ccf5d5d2d71275003cf98a7d810dbe24dacac93fee07a894", [
        ('    simp only [sum_inner,real_inner_smul_left]\n    rfl'.encode(), '    simp only [sum_inner,real_inner_smul_left] <;> rfl'.encode()),
    ]),
    "AllS.Units.N_AI.N_fixed_tables.GramEntrySupport": ("cac040bd7066a1fd34767211c350640b35c2f1388457403d235c8a8785796fc0", [
        ('  simp only [map_smul,smul_eq_mul]\n  rfl'.encode(), '  simp only [map_smul,smul_eq_mul] <;> rfl'.encode()),
    ]),
    "AllS.Units.N_GI.N_signed_mean.N_column_dual_bound": ("5cce0c80a6e6196c513169a76f32740f8c5ad10e6e59f8255820cc814217cf2e", [
        ('    simp only [sum_inner,real_inner_smul_left]\n    rfl'.encode(), '    simp only [sum_inner,real_inner_smul_left] <;> rfl'.encode()),
    ]),
    "AllS.Units.N_FI.N_quotient.N_inverse_laws": ("df217457be28929a5495f323940c3a45c8447036fb5b2afbead814f91a66cd20", [
        ('    simp only [recoveredPolynomial,hs,hc,map_smul,mul_smul,smul_add]\n    rfl'.encode(), '    simp only [recoveredPolynomial,hs,hc,map_smul,mul_smul,smul_add] <;> rfl'.encode()),
    ]),
    "AllS.Units.N_GI.N_derivative_stability.N_row_error": ("c732be62c6fe39f377eae2b1b1e33eb222bd90e76010bb15ea6a415f5f74f27f", [
        ('by positivity : 0≤‖tangentVector q i‖'.encode(), 'div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hs.le : 0≤‖tangentVector q i‖'.encode()),
        ('(chartStretch_nonneg _) (by positivity)'.encode(), '(chartStretch_nonneg _) (show 0 ≤ 1 / chartMinRoot ‖q‖ from div_nonneg zero_le_one hs.le)'.encode()),
        ('1/chartMinRoot ‖q‖ := by positivity'.encode(), '1/chartMinRoot ‖q‖ := add_nonneg hc (div_nonneg zero_le_one hs.le)'.encode()),
    ]),
    "AllS.Units.N_GI.N_centered_quadratic.N_contact_operator": ("d8a57a6c3cd833fc04642d30da5cb324f3a5bdfb5180665ffb7d88f44d086eda", [
        ('  simp only [add_assoc]\n  rfl'.encode(), '  simp only [add_assoc] <;> rfl'.encode()),
    ]),
    "ThomsonCompact.Floor.B.SoundRow": ("4bda2d7bf4afb28d7372427c21272969b5edc08ef9568c2e5022f26198e4226e", [
        ('by simp [hp0, h1]'.encode(), 'by\n      intro d hd\n      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd\n      rcases hd with rfl | rfl\n      · exact hp0\n      · exact h1'.encode()),
        ('by simp [hq0]'.encode(), 'by\n      intro d hd\n      rw [List.mem_singleton.mp hd]\n      exact hq0'.encode()),
    ]),
    "AllS.Units.N_GI.N_product_gauge.N_invariant_and_one": ("3b473d2437f0008d1fe2ac9b7d213298a02addb977bfc33b99bbc87605322c15", [
        ('Finset.prod_le_one '.encode(), 'Finset.prod_le_one₀ '.encode()),
        ('Finset.prod_le_prod_of_subset_of_le_one '.encode(), 'Finset.prod_le_prod_of_subset_of_le_one₀ '.encode()),
    ]),
    "AllS.Units.N_AI.N_elementary_series.PointLogSupport": ("aed7b171e1204cabc14c217660d66bdbdb88d2a7c0e9c650c1131a738d42d8d0", [
        ('  have hg : LogInitialGate (v:ℝ) n ⟨qLogLower n v,qLogUpper n v⟩ := by\n    constructor\n    · exact (qLogLower_cast n v).le\n    · exact (qLogUpper_cast n v).symm.le\n  exact Box.contains_log_initial (by exact_mod_cast hv1) (by exact_mod_cast hv2) hg'.encode(), '  have h1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv1\n  have h2 : (v : ℝ) ≤ (2 : ℝ) := by exact_mod_cast hv2\n  have hr := logTransform_range (v : ℝ) h1 h2\n  have hu : logTransform (v : ℝ) < 1 := lt_of_le_of_lt hr.2 (by norm_num)\n  have h := elementary_series_log_geometric (logTransform (v : ℝ)) n hr.1 hu\n  rw [logTransform_inverse (v : ℝ) h1] at h\n  rw [qLogLower_cast, qLogUpper_cast]\n  exact h'.encode()),
    ]),
    "AllS.Units.N_FI.N_newton_hermite.N_power_jets": ("4a5b7015bfc3f571b9303497a474a1c38e2dced3905a2140e92de0af6fd8f0b9", [
        ('Polynomial.eval_finset_sum'.encode(), 'Polynomial.eval_finsetSum'.encode()),
        ('  rw [Finset.sum_eq_single 0]\n  · simp [Polynomial.iterate_derivative_X_sub_pow_self]'.encode(), '  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr j.succ_pos)]\n  · rw [j.choose_zero_right, one_smul, Polynomial.eval_mul, j.sub_zero,\n      Polynomial.iterate_derivative_X_sub_pow_self, Polynomial.eval_natCast] <;> rfl'.encode()),
        ('    simp [Polynomial.eval_smul, Polynomial.eval_mul, hz]\n  · simp'.encode(), '    simp [Polynomial.eval_smul, Polynomial.eval_mul, hz]'.encode()),
    ]),
    "AllS.Units.N_GI.N_minimizer_exists.N_stationarity": ("49245a70077b55023d8589be29a2c8df1ddcb122fb28993c8c43bdc9bd5af88e", [
        ('have hn := hc.eventually (isOpen_Ioi.mem_nhds hp)'.encode(), 'have hn : ∀ᶠ t in nhds (0 : ℝ), 0 < ‖γ t i - γ t j‖ :=\n        (continuousAt_const (y := (0 : ℝ))).eventually_lt hc hp'.encode()),
    ]),
    "AllS.Units.N_GI.N_outer_annulus.N_concave_scalar": ("af2bc51baa8b4c8d870fc22707f65a930ffca590cd0d44d1a3baec8e96beb502", [
        ('hc.eventually (isOpen_Ioi.mem_nhds hr)'.encode(), '(continuousAt_const (y := (0 : ℝ))).eventually_lt hc hr'.encode()),
    ]),
    "AllS.Units.N_GI.N_minimizer_exists.N_continuous_energy": ("fede4ec678d3e1db843ed9572885c6afa89329bc1ceed36f898d63cfcafda224", [
        ('  apply continuousOn_finset_sum\n  intro i _\n  apply continuousOn_finset_sum\n  intro j hj'.encode(), '  refine continuousOn_finsetSum _ (fun i _ => ?_)\n  refine continuousOn_finsetSum _ (fun j hj => ?_)'.encode()),
    ]),
    "AllS.Units.N_GI.N_continuous_annulus.N_cubic_exponential": ("9ca3a0eaec4ee734d7246cff7bd47b2357eef6d91eb74d96e496b14abea7f399", [
        ('          have h := hm2 ht.le\n          rwa [hz2] at h)\n      have h := hm (by simp) hx hx'.encode(), '          exact hz2.ge.trans (hm2 (show (0 : ℝ) < t from ht).le))\n      have h := hm (by simp) hx hx'.encode()),
        ('          have h := hm2 ht.le\n          rwa [hz2] at h)'.encode(), '          exact (hm2 (show t < (0 : ℝ) from ht).le).trans hz2.le)'.encode()),
    ]),
    "AllS.Units.N_AI.N_scalar_models.N_log_integrated_defect": ("2fed6745628f5dfef681b54328beac5dbb3581c31c5f7564584ee9a00097ecc5", [
        ("    apply ContinuousOn.div (by fun_prop) (by fun_prop)\n    exact fun u hu => (hpos u hu).ne'".encode(), "    have hn : Continuous (fun u : ℝ => (finitePolynomial r).eval u) :=\n      continuous_iff_continuousAt.mpr (fun u => ((finitePolynomial r).hasDerivAt u).continuousAt)\n    have hdP : Continuous (fun u : ℝ => P.eval u) :=\n      continuous_iff_continuousAt.mpr (fun u => (P.hasDerivAt u).continuousAt)\n    exact hn.continuousOn.div hdP.continuousOn (fun u hu => (hpos u hu).ne')".encode()),
    ]),
    "ThomsonCompact.Floor.SoundMetric": ("963f558bd561478f32b4ac87b021f2e9388baed46e21a05ab7219980f43f3e4c", [
        ('  obtain ⟨-, h2, h3⟩ := checkTotal_parts h'.encode(), '  have hparts := (checkTotal_parts (f := f) (n := n) h).2\n  have h2 := hparts.1\n  have h3 := hparts.2'.encode()),
        ('/-- **Gap.**'.encode(), 'set_option maxRecDepth 4096 in\n/-- **Gap.**'.encode()),
    ]),
    "Lean_Code.CycleEdgeSeparation": ("fbad40f652e81a1989dcd6c599637c8ee4c2e3d1b25d739c8c0051dc851fb1e5", [('cycleSeparationValue_joinedIn σ v c hv hc hcontact'.encode(), 'cycleSeparationValue_joinedIn σ v c hv hc hcontact (D := {z : ℝ³ | ‖z‖ = 1 ∧ z ∉ cycleArcTrace σ v})'.encode())]),
    "Lean_Code.SolidAngleDerivative": ("a71b94e75f4e4848215b2a47b7a02fe6f3042e17d7ab1090bf551873193568d7", [(VEC3, VEC3_SMUL)]),
    "Lean_Code.CycleSeparationValue": ("4b8274d8596e81a3907a0e964b52df22be2982d752b63a05cd5de0c01cee385f", [(VEC3, VEC3_SMUL)]),
    "Lean_Code.LocalChart": ("72331d74ccb0cba7ee1890ed9592398ec81404168448e095cad5a450e3a4c2fb", [(VEC3, VEC3_SMUL)]),
    "Lean_Code.Stationarity": ("3cb95c797eca032352f4e76ad6490220c62931c7ddf613cf4c1b197b85400411", [(VEC3, VEC3_SMUL)]),
    "Lean_Code.StationarityCalculus": ("ad5c203b5f83a4b606a6ac5e9edf70e4df6f4159f01b301922a603fb4ac08190", [(VEC3, VEC3_SMUL)]),
    "Lean_Code.ShortArcPatchChains": ("933dafa62668de5e324c24fcfdf23cbf819eb5e524425ad9fb11e3832c3cf82f", [
        ("""    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro u hu
      exact (shortArcParameter_den_pos θ hθ u hu).ne'""".encode(), """    have hA : Continuous (fun u : ℝ => Real.sin (θ - u) / Real.sin θ) :=
      (Real.continuous_sin.comp (continuous_const.sub continuous_id)).div_const (Real.sin θ)
    have hB : Continuous (fun u : ℝ => Real.sin u / Real.sin θ) :=
      Real.continuous_sin.div_const (Real.sin θ)
    exact ContinuousOn.div hB.continuousOn (hA.add hB).continuousOn
      (fun u hu => (shortArcParameter_den_pos θ hθ u hu).ne')""".encode()),
    ]),
    "AllS.Units.N_AI.N_matrix_polynomials.N_bernstein_interval": ("317ff84cd21a420b3fa9760a7cc30fba7341f4169e1515f47bf6cb5d852c43d3", [
        ("""def bernsteinHullBound""".encode(), """private lemma control_le_hull {n : ℕ} (f : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    f i ≤ Finset.univ.sup' Finset.univ_nonempty f :=
  Finset.le_sup' f (Finset.mem_univ i)

def bernsteinHullBound""".encode()),
        ("""exact Finset.le_sup' (fun j=>|bernsteinControls mid j|+bernsteinRadii rad j) (Finset.mem_univ i)""".encode(), """unfold bernsteinHullBound
        exact control_le_hull (fun j=>|bernsteinControls mid j|+bernsteinRadii rad j) i""".encode()),
    ]),
    "Lean_Code.SliceCovering": ("76aa8963946b6dfe77997f89b4eaaeb4555247260d1c90f0876c37f639d4a696", [
        ("""  have hrad : aInf ^ 2 < sliceTargetDen := by
    unfold sliceTargetDen
    linarith [aInf_mem_Ioo.2]
  have hdot : ∀ᶠ Y in nhds P, sliceDot Y ^ 2 < sliceTargetDen := by
    have hc : ContinuousAt (fun Y => sliceDot Y ^ 2) P := sliceDot_continuous.continuousAt.pow 2
    have hv : sliceDot P ^ 2 < sliceTargetDen := by rw [sliceDot_P]; exact hrad
    exact hc.tendsto.eventually (eventually_lt_nhds hv)
  have hcoords : ContinuousAt (fun Y => coordinateInverse (alignedConfiguration Y)) P :=
    ContinuousAt.comp (f := alignedConfiguration)
      coordinateInverse_continuous.continuousAt alignedConfiguration_continuousAt
  have hcoordsmall : ∀ᶠ Y in nhds P, ‖coordinateInverse (alignedConfiguration Y)‖ < ε := by
    have hcenter : ‖coordinateInverse (alignedConfiguration P)‖ < ε := by
      rw [alignedConfiguration_P, coordinateInverse_P, norm_zero]
      exact hε
    exact hcoords.norm.tendsto.eventually (eventually_lt_nhds hcenter)
  have hside : ∀ i : Fin 8, ∀ᶠ Y in nhds P,
      0 < inner ℝ (alignedConfiguration Y i) (polarP i) := by
    intro i
    have hc : ContinuousAt (fun Y => inner ℝ (alignedConfiguration Y i) (polarP i)) P :=
      ((continuousAt_pi.mp alignedConfiguration_continuousAt) i).inner continuousAt_const
    have hcenter : 0 < inner ℝ (alignedConfiguration P i) (polarP i) := by
      rw [alignedConfiguration_P, P_eq_polarP]
      simp [polarP_norm]
    exact hc.tendsto.eventually (eventually_gt_nhds hcenter)
""".encode(), """""".encode()),
        ("""/-- Every sufficiently nearby""".encode(), """private lemma chart_lt_near (g : (Fin 8 → ℝ³) → ℝ) (x : Fin 8 → ℝ³)
    (c : ℝ) (hg : ContinuousAt g x) (h : g x < c) :
    ∀ᶠ y in nhds x, g y < c :=
  hg.tendsto.eventually (eventually_lt_nhds h)

private lemma chart_dot_near :
    ∀ᶠ Y in nhds P, sliceDot Y ^ 2 < sliceTargetDen := by
  have hrad : aInf ^ 2 < sliceTargetDen := by
    unfold sliceTargetDen
    linarith [aInf_mem_Ioo.2]
  refine chart_lt_near (fun Y => sliceDot Y ^ 2) P sliceTargetDen
    (sliceDot_continuous.continuousAt.pow 2) ?_
  rw [sliceDot_P]
  exact hrad

private lemma chart_pullback_near (A : (Fin 8 → ℝ³) → (Fin 8 → ℝ³))
    (x : Fin 8 → ℝ³) (ha : ContinuousAt A x) (hx : A x = x)
    (p : (Fin 8 → ℝ³) → Prop) (hp : ∀ᶠ y in nhds x, p y) :
    ∀ᶠ y in nhds x, p (A y) := by
  have ht : Tendsto A (nhds x) (nhds (A x)) := ha
  rw [hx] at ht
  exact ht.eventually hp

private lemma chart_norm_near (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y in nhds P, ‖coordinateInverse (alignedConfiguration Y)‖ < ε := by
  have h0 : ‖coordinateInverse P‖ < ε := by
    rw [coordinateInverse_P, norm_zero]
    exact hε
  exact chart_pullback_near alignedConfiguration P alignedConfiguration_continuousAt
    alignedConfiguration_P (fun Y => ‖coordinateInverse Y‖ < ε)
    (chart_lt_near (fun Y => ‖coordinateInverse Y‖) P ε
      (coordinateInverse_continuous.norm.continuousAt) h0)

private lemma chart_pos_near (g : (Fin 8 → ℝ³) → ℝ) (x : Fin 8 → ℝ³)
    (hg : ContinuousAt g x) (h : 0 < g x) : ∀ᶠ y in nhds x, 0 < g y :=
  hg.tendsto.eventually (eventually_gt_nhds h)

private lemma chart_side_near (i : Fin 8) :
    ∀ᶠ Y in nhds P, 0 < inner ℝ (alignedConfiguration Y i) (polarP i) := by
  have hc : ContinuousAt (fun Y : Fin 8 → ℝ³ => inner ℝ (Y i) (polarP i)) P :=
    (continuous_apply i).continuousAt.inner continuousAt_const
  have hv : 0 < inner ℝ (P i) (polarP i) := by
    rw [P_eq_polarP, real_inner_self_eq_norm_sq, polarP_norm, one_pow]
    exact zero_lt_one
  exact chart_pullback_near alignedConfiguration P alignedConfiguration_continuousAt
    alignedConfiguration_P (fun Y => 0 < inner ℝ (Y i) (polarP i))
    (chart_pos_near (fun Y => inner ℝ (Y i) (polarP i)) P hc hv)

/-- Every sufficiently nearby""".encode()),
        ("""hdot.and (hcoordsmall.and (Filter.eventually_all.mpr hside))""".encode(), """chart_dot_near.and ((chart_norm_near ε hε).and (Filter.eventually_all.mpr chart_side_near))""".encode()),
    ]),
    "Lean_Code.PackingMaximum": (
        "8fa68d158fcbccc3f103f492d3e8d3619c8504ef8041e9a2321010de597566df", [
        ("""lemma inner_le_packingMaxInner""".encode(), """private lemma member_le_max {α : Type} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) (x : α) (hx : x ∈ s) : f x ≤ s.sup' hs f :=
  Finset.le_sup' f hx

lemma inner_le_packingMaxInner""".encode()),
        ("""  Finset.le_sup' (fun ij => inner ℝ (Y ij.1) (Y ij.2)) ((mem_packingIndexPairs (i, j)).mpr hij)""".encode(), """by
  have hm : (i, j) ∈ packingIndexPairs := (mem_packingIndexPairs _).mpr hij
  unfold packingMaxInner
  exact member_le_max packingIndexPairs packingIndexPairs_nonempty
    (fun ij => inner ℝ (Y ij.1) (Y ij.2)) (i, j) hm""".encode()),
        ("""  let f : SphereTuple → ℝ := fun Z => packingMaxInner (fromSphereTuple Z)
  have hcont : Continuous f := packingMaxInner_continuous.comp (by unfold fromSphereTuple; fun_prop)
  have hnonempty : (Set.univ : Set SphereTuple).Nonempty :=
    ⟨toSphereTuple P P_isConfiguration.1, Set.mem_univ _⟩
  obtain ⟨Z, hZ, hmin⟩ := isCompact_univ.exists_isMinOn hnonempty hcont.continuousOn
  let Y := fromSphereTuple Z
  have hY : ∀ i, ‖Y i‖ = 1 := fromSphereTuple_sphere Z
  have hmin' : ∀ W : Fin 8 → ℝ³, (∀ i, ‖W i‖ = 1) → packingMaxInner Y ≤ packingMaxInner W := by
    intro W hW
    exact hmin (Set.mem_univ (toSphereTuple W hW))
""".encode(), """  obtain ⟨Y, hY, hmin'⟩ := sphere_tuple_minimum packingMaxInner packingMaxInner_continuous
""".encode()),
        ("""/-- Compactness produces""".encode(), """private lemma sphere_tuple_minimum (F : (Fin 8 → ℝ³) → ℝ) (hF : Continuous F) :
    ∃ Y : Fin 8 → ℝ³, (∀ i, ‖Y i‖ = 1) ∧
      ∀ W : Fin 8 → ℝ³, (∀ i, ‖W i‖ = 1) → F Y ≤ F W := by
  let f : SphereTuple → ℝ := fun Z => F (fromSphereTuple Z)
  have hcont : Continuous f := hF.comp (by unfold fromSphereTuple; fun_prop)
  have hnonempty : (Set.univ : Set SphereTuple).Nonempty :=
    ⟨toSphereTuple P P_isConfiguration.1, Set.mem_univ _⟩
  obtain ⟨Z, hZ, hmin⟩ := isCompact_univ.exists_isMinOn hnonempty hcont.continuousOn
  let Y := fromSphereTuple Z
  have hY : ∀ i, ‖Y i‖ = 1 := fromSphereTuple_sphere Z
  have hmin' : ∀ W : Fin 8 → ℝ³, (∀ i, ‖W i‖ = 1) → F Y ≤ F W := by
    intro W hW
    have roundtrip : fromSphereTuple (toSphereTuple W hW) = W := by
      funext i
      rfl
    have h : F Y ≤ F (fromSphereTuple (toSphereTuple W hW)) :=
      hmin (Set.mem_univ (toSphereTuple W hW))
    exact le_trans h (le_of_eq (congrArg F roundtrip))
  exact ⟨Y, hY, hmin'⟩

/-- Compactness produces""".encode()),
        ("""  · intro h
    exact Finset.sup'_le packingIndexPairs_nonempty _""".encode(), """  · intro h
    unfold packingMaxInner
    exact Finset.sup'_le packingIndexPairs_nonempty (fun ij => inner ℝ (Y ij.1) (Y ij.2))""".encode()),
        ("""  rw [heq] at hcontact""".encode(), """  have hcontact' := hcontact.trans heq""".encode()),
        ("""⟨hij, hcontact⟩""".encode(), """⟨hij, hcontact'⟩""".encode()),
    ]),
    "Lean_Code.ContactGeometry": (
        "49a084bef0dba54a4b4fbae992b3677400f115e09e78436257c7a9ee0e478fc2", [
            (b'  norm_num\n  dsimp\n  linear_combination h', b'  norm_num\n  linear_combination h'),
        ]),
    "AllS.Units.N_AI.N_scalar_models.N_cauchy_low_high": (
        "e4735fd1b77e4223467c83d72cf3eff55ecff8e02e2ed6312a7daba690fd8620", [
            (b'Polynomial.finset_sum_coeff', b'Polynomial.finsetSum_coeff'),
            (b'Polynomial.eval_finset_sum', b'Polynomial.eval_finsetSum'),
            (b'Polynomial.coeff_monomial]', b'Polynomial.coeff_monomial_apply]'),
            (b'Polynomial.coeff_monomial, cauchyCoeff', b'Polynomial.coeff_monomial_apply, cauchyCoeff'),
        ]),
    "AllS.Units.N_AI.N_scalar_models.N_entire_remainder": (
        "715558fe832c0caafebf16372705a06b5c497e7bea94f733efe891d01254e4e5", [
            (b'intervalIntegral.integral_finset_sum', b'intervalIntegral.integral_finsetSum'),
        ]),
}


# Mathlib 4.36 exposes coefficients as p.coeff d. The pinned sources
# apply the old projection to d first, including partially in congrArg.
def adapt_coeff(text):
    term=r"[^()]*"
    for _ in range(8):
        term=r"(?:[^()]|\("+term+r"\))*"
    atom=r"\("+term+r"\)|[a-zA-Z_]\w*"
    text=re.sub(r"congrArg \(MvPolynomial\.coeff ("+atom+r")\)",
                r"congrArg (fun p => AddMonoidAlgebra.coeff p \1)",text)
    text=re.sub(r"(?<![\x60\w])MvPolynomial\.coeff\s+("+atom+r")\s+("+atom+r")",
                r"(AddMonoidAlgebra.coeff \2 \1)",text)
    return text.replace("MvPolynomial.coeff_zero] at hcoeff",
                        "MvPolynomial.coeff_zero, Finsupp.zero_apply] at hcoeff")

ADAPT.update({'AllS.Units.N_GI.N_continuous_annulus.N_inner_endpoint_exclusion': ('46b631419fcf878b6debb9452a84d68b9615acbfb608474a9ea0ee2b9a31414e', [(b'    apply mul_lt_mul_of_pos_left _ hLam\n    linarith\n  have hC', b'    apply mul_lt_mul_of_pos_left _ hLam\n    have hbase : contactTotalWeight + 63/1024 \xe2\x89\xa4 twoValueExp contactTotalWeight (3/8) 1 := by\n      linarith only [hT]\n    exact lt_of_le_of_lt hbase hF\n  have hC')]), 'AllS.Units.N_GI.N_signed_mean.N_basis_row_04': ('c6fa6c3852d20e9b5bcda5603e6da8796954d3c2439e3d61822587bca16a5aea', [(b'meanPartner (\xe2\x9f\xa82,by decide\xe2\x9f\xa9:Fin 8)=(\xe2\x9f\xa81,by decide\xe2\x9f\xa9:Fin 8)', b'meanPartner (2 : Fin 8) = (1 : Fin 8)')])})

ADAPT.update({'ThomsonCompact.TailC.Boundary.Sound': ('aa4d77247ade70c6b696e06301d57faa355fad62dd8a8e104262ddb1182d343f', [(b'    field_simp; linarith\n  rw [h3, abs_div', b"    exact (eq_div_iff hbD.ne').2 ((mul_comm _ _).trans hid)\n  rw [h3, abs_div")])})

def adapt(m):
    if m not in ADAPT:
        return
    digest, edits = ADAPT[m]
    path = source(m)
    src = path.read_bytes()
    if hashlib.sha256(src).hexdigest() != digest:
        raise ValueError(f"Unexpected source for {m}")
    for old, new in edits:
        if src.count(old) != 1:
            raise ValueError(f"Unexpected proof text in {m}")
        src = src.replace(old, new)
    path.write_bytes(src)
    print("Adapt proof for Lean 4.36", m, flush=True)

def compile_set(d,labels,stage):
    targets={m for m in d if labels[m]==stage}
    env=b.environment()
    def compile_one(m):
        out=cache/(m.replace(".","/")+".olean")
        out.parent.mkdir(parents=True,exist_ok=True)
        print("Building",m,flush=True)
        adapt(m)
        if m.startswith(("AllS.", "ThomsonCompact.", "Blueprint.", "Pilot.")):
            path = source(m)
            raw = path.read_bytes()
            if b"MvPolynomial.coeff" in raw:
                updated = adapt_coeff(raw.decode()).encode()
                if updated != raw:
                    path.write_bytes(updated)
                    print("Adapt coefficient projection", m, flush=True)
        # Lean 4.36 names the Nat.strong_induction_on alternative ind.
        if m.startswith("AllS."):
            src=source(m).read_bytes()
            fixed=re.sub(rb"(using Nat\.strong_induction_on with\r?\n[ \t]*\| )h ",rb"\g<1>ind ",src)
            if fixed!=src:
                print("Adapt strong induction label",m,flush=True)
                source(m).write_bytes(fixed)
        limit = 80000000 if m == "Lean_Code.PackingMaximum" else 10000000
        depth = ["-DmaxRecDepth=32768", "-s65536"]
        b.run_lean([*depth,f"-DmaxHeartbeats={limit}","-o",str(out),str(source(m).relative_to(root))],env)
    failed={}
    blocked={}
    import json
    prior=json.loads((cache/'energy-status'/f'{stage}.json').read_text())
    passed=set(prior['passed'])
    retry=set(prior['failed']) | set(prior['blocked'])
    assert passed | retry == targets and not passed & retry
    assert len(passed)=={'3-2':18,'3-5':112}.get(stage,len(passed))
    assert all((cache/(m.replace('.','/')+'.olean')).is_file() for m in passed)
    assert all(not (set(d[m]) & retry) for m in passed)
    print('Reusing',len(passed),'verified modules, retrying',len(retry),flush=True)
    def available(m):
        return m in passed if m in targets else (cache/(m.replace(".","/")+".olean")).is_file()
    sorter=TopologicalSorter({m:set(d[m])&targets for m in targets})
    sorter.prepare()
    with ThreadPoolExecutor(max_workers=1) as pool:
        jobs={}
        while sorter.is_active():
            for m in sorted(sorter.get_ready()):
                if m in passed:
                    sorter.done(m)
                    continue
                missing=[x for x in d[m] if not available(x)]
                if missing:
                    blocked[m]=missing
                    sorter.done(m)
                else:
                    jobs[pool.submit(compile_one,m)]=m
            if not jobs:continue
            for job in wait(jobs,return_when=FIRST_COMPLETED).done:
                m=jobs.pop(job)
                try:
                    job.result()
                    passed.add(m)
                except (Exception,SystemExit) as exc:
                    failed[m]=repr(exc)
                    print(f"::error::{m}: {exc!r}",flush=True)
                sorter.done(m)
    with tarfile.open(stage+".tar","w") as tar:
        import json
        report=Path(stage+".json")
        report.write_text(json.dumps(dict(passed=sorted(passed),failed=failed,blocked=blocked),indent=2))
        tar.add(report,arcname="energy-status/"+report.name)
        for m in sorted(passed):
            f=cache/m.replace(".","/")
            for file in f.parent.glob(f.name+".*"):
                tar.add(file,arcname=file.relative_to(cache))

    summary=f"{stage}: {len(passed)} passed, {len(failed)} failed, {len(blocked)} blocked"
    print(summary)
    if "GITHUB_STEP_SUMMARY" in os.environ:
        with open(os.environ["GITHUB_STEP_SUMMARY"],"a") as f:
            print(summary,*failed,sep="\n\n",file=f)
    if failed or blocked:
        raise SystemExit(summary)

def unpack(stage):
    with tarfile.open(stage+".tar") as tar:tar.extractall(cache,filter="data")

def audit(is7):
    mod=seven if is7 else eight
    names=["ThomsonN7."+n for n in ("pentBipyramid_mem","thomson_seven","thomson_seven_unique")] if is7 else ["ThomsonCompact.Statement.all_s_global_optimality"]
    env=b.environment()
    accept.run("import "+mod+"\n"+"".join("#print axioms "+n+"\n" for n in names),env,names)
    db=parse()[0]
    failed=[]
    for k in (["M637","M638"] if is7 else ["M593","M594","M595"]):
        try:accept.batch(db,[k],env)
        except (Exception,SystemExit) as e:
            print("::error::",k,e)
            failed.append(k)
    if failed:sys.exit("Failed: "+str(failed))

def verify_file(f,idx):
    if hashlib.sha256(f.read_bytes()).hexdigest()!=INPUTS[idx][1]:
        sys.exit("Upstream source mismatch: "+str(f))

def main(stage):
    if stage=="seven":
        f=source(seven)
        f.parent.mkdir(exist_ok=True)
        urllib.request.urlretrieve(INPUTS[0][0],f)
        verify_file(f,0)
        compile_set({seven:[]},{seven:stage},stage)
        return
    if stage=="audit7":
        unpack("seven")
        return audit(True)
    if stage=="audit8":
        for f in root.glob("*-*.tar"):unpack(f.stem)
        import json
        expected={f"{i}-{j}" for i,n in enumerate((8,18,18,18,11,5,1)) for j in range(n)}
        missing=expected-{f.stem for f in root.glob("*-*.tar")}
        if missing:sys.exit(f"Missing groups: {sorted(missing)}")
        for report in (cache/"energy-status").glob("*.json"):
            status=json.loads(report.read_text())
            if status["failed"] or status["blocked"]:sys.exit(f"Incomplete: {report.name}")
        return audit(False)
    repo=root.parent/"upstream"
    sha=subprocess.check_output(["git","-C",str(repo),"rev-parse","HEAD"],text=True).strip()
    if sha!="51c415bc78d4c3b164e4296d458a9d0e98c3f74d":sys.exit("Wrong upstream revision")
    for name in ("Lean_Code","ThomsonCompact","Blueprint","AllS","Pilot"):
        folder=repo/"LeanCode"/("LargeS" if name=="Lean_Code" else "AllS")/name
        if not Path(name).exists():folder.rename(Path(name))
    verify_file(source(eight),2)
    verify_file(source("ThomsonCompact.Main.Bridge"),1)
    d=graph()
    labels=plan(d)
    assert len(d)==11930 and stage in labels.values()
    if sys.argv[2]=="deps":
        needed=set()
        def collect(m):
            if m in needed:return
            needed.add(m)
            for x in d[m]:collect(x)
        for m in d:
            if labels[m]==stage:collect(m)
        deps=sorted({labels[m] for m in needed}-{stage})
        with open(os.environ["GITHUB_OUTPUT"],"a") as out:print("deps="+",".join(deps),file=out)
        return
    for f in root.glob("*-*.tar"):unpack(f.stem)
    compile_set(d,labels,stage)

if __name__=="__main__":main(sys.argv[1])
