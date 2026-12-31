import V3Local.Flow
import V3Local.Tail
import HFM.Revised.Numbered.Terminal

/-!
# Closed characteristic flow up to the endpoint of §6.2

Clamp the electric field in time, solve the ODE for this prescribed field
and use the Liouville and chain-rule arguments on the given interval.
Adapted from HFM.Revised.OpenCharacteristics. Only the solution on the
given closed slab is used, with a one-sided time derivative there. No
spatial envelope, larger time interval or global existence is required.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
open HFM.Evolution HFM.Evolution.Remaining HFM.F04PhaseClamp HFM.F04Flow
namespace HFM.Revised.V3Local
open HFM.Revised.Numbered
set_option maxHeartbeats 1800000

/-- A nonrelativistic solution in a classical characteristic setting on
[0,H]. The full density and field integrals must be genuine. No bound on
the total mass or spatial decay assumption is made. -/
structure ClassicalSlab (f₀ : Phase → ℝ) (H : ℝ) (f : Distribution) : Prop where
  bounds : ArXivV3.Scope.Bounds H f
  initial : ∀ z, f 0 z = f₀ z
  c1 : ContDiffOn ℝ 1 (fun q : ℝ × Phase => f q.1 q.2) {q | q.1 ∈ Icc 0 H}
  field_differentiable : ∀ t ∈ Icc 0 H, Differentiable ℝ (electricField f t)
  field_derivative_continuous :
    ContinuousOn (fun q : ℝ × Space => spatialFieldDerivative f q.1 q.2) (slab H)
  vlasov : ∀ t ∈ Icc 0 H, ∀ x p,
    derivWithin (fun s : ℝ => f s (x,p)) (Icc 0 H) t +
      fderiv ℝ (f t) (x,p) (p,electricField f t x) = 0

variable {f₀ : Phase → ℝ} {H : ℝ} {f : Distribution}

theorem of_slab (W : Exponents)
    (hf : ArXivV3.Paper.Slab W.a W.b false f₀ H f) : ClassicalSlab f₀ H f := by
  have h : ArXivV3.Paper.Slab W.a W.b (ArXivV3.isRel .nonrelativistic) f₀ H f := hf
  exact ⟨⟨hf.nonneg,fun t ht x => (h.integrals t ht x).1,fun t ht x => (h.integrals t ht x).2,
    hf.cont,hf.bdd⟩,hf.trace,hf.c1,hf.diff,hf.contD,h.transport_total⟩

theorem ClassicalSlab.datum (hf : ClassicalSlab f₀ H f) (hH : 0 < H) :
    ArXivV3.Scope.Datum f₀ := by
  rw [← funext hf.initial]
  have h0 : (0:ℝ) ∈ Icc 0 H := ⟨le_rfl,hH.le⟩
  exact ⟨hf.c1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => h0),hf.bounds.nonneg 0 h0⟩

/-- In addition to the ClosedFlow object, the ODE, transport and C¹
diffeomorphism properties hold all the way to H. -/
theorem closed_flow (hf : ClassicalSlab f₀ H f) (hH : 0 < H) :
    ∃ C : ClosedFlow H f₀ f, ∀ t ∈ Icc 0 H,
      ContDiff ℝ 1 (fun z : Phase => C.toOpen.flow t z) ∧
      ContDiff ℝ 1 (fun z : Phase => (C.toOpen.flow t).symm z) ∧
      ∀ z, HasDerivWithinAt (fun s => C.toOpen.flow s z)
        ((C.toOpen.flow t z).2,electricField f t (C.toOpen.flow t z).1) (Icc 0 H) t := by
    let d := Dynamics.nonrelativistic
    obtain ⟨C, hC⟩ := hf.bounds.field_bounded
    let B : NNReal := ⟨max C 0, le_max_right C 0⟩
    have hslab : PrescribedSlab H (electricField f) B B := by
      refine ⟨hH.le, hf.bounds.field_continuous, ?_,
        hf.field_derivative_continuous, ?_, ?_⟩
      · intro t ht
        exact hf.field_differentiable t ht
      · intro t ht x
        exact le_trans (hC t ht x).1 (le_max_left C 0)
      · intro t ht x
        exact le_trans (hC t ht x).2 (le_max_left C 0)
    let E := clampedField (electricField f) H
    obtain ⟨hc, hd, hdc, hb, hdb, he⟩ := clampedField_properties H (electricField f) B B hslab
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
    have htraj (t : ℝ) (ht : t ∈ Icc 0 H) (z : Phase) :
        HasDerivAt (fun r => Z r z) (velocity d (Z t z).2, electricField f t (Z t z).1) t := by
      have hh := (flow_trajectory F 0 z).2 t
      change HasDerivAt (fun r => flow F r 0 z)
        (velocity d (flow F t 0 z).2, electricField f t (flow F t 0 z).1) t
      change HasDerivAt _ (velocity d (flow F t 0 z).2, E t (flow F t 0 z).1) t at hh
      simpa only [E, he t ht] using hh
    have htr (t : ℝ) (ht : t ∈ Icc 0 H) (z : Phase) : f t (Z t z) = f₀ z := by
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
        exact ⟨hr.1,hr.2.trans ht.2⟩
      have hdu (r : ℝ) (hr : r ∈ Ioo 0 t) : HasDerivAt u 0 r := by
        let q : ℝ × Phase := (r, Z r z)
        let V : Phase := (velocity d (Z r z).2, electricField f r (Z r z).1)
        have hrT : r ∈ times H := ⟨hr.1.le, hr.2.trans_le ht.2⟩
        have hn : {q : ℝ × Phase | q.1 ∈ Icc 0 H} ∈ 𝓝 q := by
          apply mem_of_superset ((continuous_fst.tendsto q).eventually
            (Ioo_mem_nhds hr.1 hrT.2))
          intro v hv
          exact ⟨hv.1.le, hv.2.le⟩
        have hj := ((hf.c1 q ⟨hrT.1,hrT.2.le⟩).contDiffAt hn).differentiableAt (by norm_num)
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
        have hpde := hf.vlasov r ⟨hrT.1,hrT.2.le⟩ (Z r z).1 (Z r z).2
        have hz : A (1,V) = 0 := by
          rw [hsplit]
          rw [← htime.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_of_mem_nhds (Icc_mem_nhds hr.1 hrT.2) : UniqueDiffWithinAt ℝ (Icc 0 H) r)]
          exact hpde
        have hh := hA.comp_hasDerivAt r ((hasDerivAt_id r).prodMk
          (htraj r ⟨hr.1.le,hr.2.le.trans ht.2⟩ z))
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
    have hp (t : ℝ) : MeasurePreserving (Z t) volume volume :=
      (F04JacobianVolume.flow_measurePreserving F hdF hDF (max 1 B) hbound htrace t 0).1
    let G : Characteristics .nonrelativistic H f₀ f := {
      flow := Z
      initial := flow_initial F 0
      preserve := fun t _ => hp t
      position := fun t ht z =>
        ((show HasFDerivAt (@Prod.fst Space Space) (ContinuousLinearMap.fst ℝ Space Space) (Z t z) from hasFDerivAt_fst).comp_hasDerivAt t (htraj t ⟨ht.1,ht.2.le⟩ z)).hasDerivWithinAt
      momentum := fun t ht z =>
        ((show HasFDerivAt (@Prod.snd Space Space) (ContinuousLinearMap.snd ℝ Space Space) (Z t z) from hasFDerivAt_snd).comp_hasDerivAt t (htraj t ⟨ht.1,ht.2.le⟩ z)).hasDerivWithinAt
      transport := fun t ht => htr t ⟨ht.1,ht.2.le⟩ }
    exact ⟨⟨G,fun t _ => hp t,htr,fun z =>
      (continuous_snd.comp (flow_trajectory F 0 z).1.continuous).continuousOn⟩,
      fun t ht => ⟨hsmooth t 0,hsmooth 0 t,fun z => (htraj t ht z).hasDerivWithinAt⟩⟩

#print axioms closed_flow
end HFM.Revised.V3Local
