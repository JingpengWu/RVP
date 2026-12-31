import HFM.Revised.Open
import HFM.Framework.LocalTheory
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
open HFM.Evolution HFM.Evolution.Remaining HFM.F04PhaseClamp HFM.F04Flow
namespace HFM.Revised

/-- Concrete volume-preserving characteristics of a revised global solution. -/
theorem open_classical_characteristics (W : Exponents) (d : Dynamics)
    (f₀ : Phase → ℝ) (f : Distribution) (U : ℝ) (hf : LocalClassicalOpen W d f₀ U f)
    (T : ℝ) (hT : 0 < T) (hTU : T < U) :
    ∃ Z : Evolution.Characteristics d T f₀ f,
      ∀ t ∈ Evolution.times T,
        ContDiff ℝ 1 (fun z : Phase => Z.flow t z) ∧
        ContDiff ℝ 1 (fun z : Phase => (Z.flow t).symm z) := by
  classical
  obtain ⟨C, hC⟩ := hf.field_bounded T ⟨hT.le,hTU⟩
  let B : NNReal := ⟨max C 0, le_max_right C 0⟩
  have hslab : PrescribedSlab T (electricField f) B B := by
    refine ⟨hT.le, hf.field_continuous T ⟨hT.le,hTU⟩, ?_,
      hf.field_derivative_continuous T ⟨hT.le,hTU⟩, ?_, ?_⟩
    · intro t ht
      exact hf.field_differentiable t ⟨ht.1,ht.2.trans_lt hTU⟩
    · intro t ht x
      exact le_trans (hC t ht x).1 (le_max_left C 0)
    · intro t ht x
      exact le_trans (hC t ht x).2 (le_max_left C 0)
  let E := clampedField (electricField f) T
  obtain ⟨hc, hd, hdc, hb, hdb, he⟩ := clampedField_properties T (electricField f) B B hslab
  have hphase := phaseField_joint_continuity d E hc hdc
  have hlip := phaseField_lipschitz d E B hd hdb
  let F : GlobalField Phase := ⟨phaseField d E, hphase.1, max 1 B, hlip.2⟩
  have hdF (t : ℝ) : Differentiable ℝ (F.toFun t) := fun z =>
    (phaseField_hasFDerivAt d E t (hd t) z).1.differentiableAt
  have hDF : Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) := by
    have heq : (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) =
        (fun q : ℝ × Phase => phaseDerivative d E q.1 q.2) :=
      funext fun q => (phaseField_hasFDerivAt d E q.1 (hd q.1) q.2).2
    rw [heq]
    exact hphase.2
  have hbound (t : ℝ) (z : Phase) : ‖fderiv ℝ (F.toFun t) z‖ ≤ (max (1 : NNReal) B : ℝ) := by
    rw [(phaseField_hasFDerivAt d E t (hd t) z).2]
    exact hlip.1 t z
  have htrace (t : ℝ) (z : Phase) :
      LinearMap.trace ℝ Phase (fderiv ℝ (F.toFun t) z).toLinearMap = 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℝ phaseBasis]
    exact phaseField_fderiv_trace_zero d E t (hd t) z
  have hsmooth (t s : ℝ) := F04InitialDerivative.contDiff_flow_slice F hdF hDF (max 1 B) hbound t s
  let Z : ℝ → Phase ≃ᵐ Phase := fun t => {
    toFun := flow F t 0
    invFun := flow F 0 t
    left_inv := (flow_inverse F t 0).1
    right_inv := (flow_inverse F t 0).2
    measurable_toFun := (hsmooth t 0).continuous.measurable
    measurable_invFun := (hsmooth 0 t).continuous.measurable }
  have htraj (t : ℝ) (ht : t ∈ times T) (z : Phase) :
      HasDerivAt (fun r => Z r z) (velocity d (Z t z).2, electricField f t (Z t z).1) t := by
    have hh := (flow_trajectory F 0 z).2 t
    change HasDerivAt (fun r => flow F r 0 z)
      (velocity d (flow F t 0 z).2, electricField f t (flow F t 0 z).1) t
    change HasDerivAt _ (velocity d (flow F t 0 z).2, E t (flow F t 0 z).1) t at hh
    simpa only [E, he t ⟨ht.1,ht.2.le⟩] using hh
  refine ⟨⟨Z, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact flow_initial F 0
  · intro t ht
    exact (F04JacobianVolume.flow_measurePreserving F hdF hDF (max 1 B) hbound htrace t 0).1
  · intro t ht z
    exact ((hasFDerivAt_fst).comp_hasDerivAt t (htraj t ht z)).hasDerivWithinAt
  · intro t ht z
    exact ((hasFDerivAt_snd).comp_hasDerivAt t (htraj t ht z)).hasDerivWithinAt
  · intro t ht z
    by_cases htz : t = 0
    · subst t
      change f 0 (flow F 0 0 z) = f₀ z
      rw [flow_initial]
      exact hf.initial z
    have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htz)
    let u : ℝ → ℝ := fun r => f r (Z r z)
    have hucont : ContinuousOn u (Icc 0 t) := by
      apply hf.c1.continuousOn.comp
        (continuous_id.prodMk (flow_trajectory F 0 z).1.continuous).continuousOn
      intro r hr
      exact ⟨hr.1, (hr.2.trans_lt ht.2).trans hTU⟩
    have hdu (r : ℝ) (hr : r ∈ Ioo 0 t) : HasDerivAt u 0 r := by
      let q : ℝ × Phase := (r, Z r z)
      let V : Phase := (velocity d (Z r z).2, electricField f r (Z r z).1)
      have hrT : r ∈ Ico 0 U := ⟨hr.1.le, (hr.2.trans ht.2).trans hTU⟩
      have hn : {q : ℝ × Phase | q.1 ∈ Ico 0 U} ∈ 𝓝 q := by
        apply mem_of_superset ((continuous_fst.tendsto q).eventually (Ioo_mem_nhds hr.1 hrT.2))
        intro v hv
        exact ⟨hv.1.le,hv.2⟩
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
        (htraj r ⟨hr.1.le, lt_trans hr.2 ht.2⟩ z))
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
      change f 0 (flow F 0 0 z) = f₀ z
      rw [flow_initial]
      exact hf.initial z
    exact heq.trans hzero
  · intro t ht
    exact ⟨hsmooth t 0, hsmooth 0 t⟩


end HFM.Revised
