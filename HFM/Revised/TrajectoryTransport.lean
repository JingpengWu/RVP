import HFM.Revised
import HFM.Framework.Main
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace HFM.Revised
theorem solution_transport_along_trajectory (W : Weights) (d : Dynamics)
    (f₀ : Phase → ℝ) (f : Distribution) (hf : HFM.GlobalClassical W d f₀ f)
    (T : ℝ) (Z : ℝ → Phase → Phase)
    (hinit : ∀ z, Z 0 z = z)
    (hZcont : ∀ z, Continuous (fun r => Z r z))
    (htraj : ∀ r, r ∈ Icc 0 T → ∀ z,
      HasDerivAt (fun s => Z s z)
        (velocity d (Z r z).2,electricField f r (Z r z).1) r) :
    ∀ t ∈ Icc 0 T, ∀ z, f t (Z t z) = f₀ z := by
  intro t ht z
  by_cases htz : t = 0
  · subst t
    change f 0 (Z 0 z) = f₀ z
    rw [hinit]
    exact hf.initial z
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htz)
  let u : ℝ → ℝ := fun r => f r (Z r z)
  have hucont : ContinuousOn u (Icc 0 t) := by
    change ContinuousOn ((fun q : ℝ × Phase => f q.1 q.2) ∘ (fun r => (r,Z r z))) (Icc 0 t)
    apply hf.c1.continuousOn.comp
      (continuous_id.prodMk (hZcont z)).continuousOn
    intro r hr
    exact hr.1
  have hdu (r : ℝ) (hr : r ∈ Ioo 0 t) : HasDerivAt u 0 r := by
    let q : ℝ × Phase := (r, Z r z)
    let V : Phase := (velocity d (Z r z).2, electricField f r (Z r z).1)
    have hrT : 0 ≤ r := hr.1.le
    have hn : future ∈ 𝓝 q := by
      apply mem_of_superset ((continuous_fst.tendsto q).eventually
        (Ioi_mem_nhds hr.1))
      intro v hv
      exact le_of_lt (show 0 < v.1 from hv)
    have hj := ((hf.c1 q hrT).contDiffAt hn).differentiableAt (by norm_num)
    let A := fderiv ℝ (fun q : ℝ × Phase => f q.1 q.2) q
    have hA : HasFDerivAt (fun q : ℝ × Phase => f q.1 q.2) A q := hj.hasFDerivAt
    have htime : HasDerivAt (fun s => f s (Z r z)) (A (1,0)) r := by
      exact hA.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r (Z r z)))
    have hspace : HasFDerivAt (f r)
        (A.comp (ContinuousLinearMap.inr ℝ ℝ Phase)) (Z r z) := by
      exact hA.comp (Z r z) (hasFDerivAt_prodMk_right r (Z r z))
    have hsplit : A (1,V) = A (1,0) + fderiv ℝ (f r) (Z r z) V := by
      rw [hspace.fderiv]
      change A (1,V) = A (1,0) + A (0,V)
      rw [← map_add]
      congr 1
      simp
    have hpde := hf.vlasov r hrT (Z r z).1 (Z r z).2
    have hz : A (1,V) = 0 := by
      rw [hsplit]
      rw [← htime.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_of_mem_nhds (Ici_mem_nhds hr.1) : UniqueDiffWithinAt ℝ (Ici 0) r)]
      exact hpde
    have hh := hA.comp_hasDerivAt r ((hasDerivAt_id r).prodMk
      (htraj r ⟨hr.1.le, le_trans hr.2.le ht.2⟩ z))
    change HasDerivAt u (A (1,V)) r at hh
    rw [hz] at hh
    exact hh
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo 0 t).isPreconnected
    (fun r hr => (hdu r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hdu r hr).deriv)
  have hcl : EqOn u (fun _ => c) (Icc 0 t) := by
    apply (show EqOn u (fun _ => c) (Ioo 0 t) from hc).of_subset_closure
      hucont continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo htpos.ne])
  have htval := hcl (right_mem_Icc.mpr htpos.le)
  have hzero := hcl (left_mem_Icc.mpr htpos.le)
  have heq : u t = u 0 := htval.trans hzero.symm
  have hzero : u 0 = f₀ z := by
    change f 0 (Z 0 z) = f₀ z
    rw [hinit]
    exact hf.initial z
  exact heq.trans hzero
end HFM.Revised
