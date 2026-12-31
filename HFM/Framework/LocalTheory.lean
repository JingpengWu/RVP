import HFM.Framework.ContinuationInterfaces
import HFM.Framework.OsgoodInterface
import HFM.Framework.FlowVolumeSupport
import HFM.Framework.MainAuxInterfaces
import HFM.Framework.LocalConstructionInterfaces
import HFM.Framework.Remaining

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace HFM.Evolution
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
open HFM.Evolution.Remaining HFM.F04PhaseClamp HFM.F04Flow
open Remaining

/-- The local existence, uniqueness, norm-uniform lifespan and finite-lifespan
continuation clauses. Every clause is an output of the local theory theorem. -/
structure LocalTheory (W : Weights) (d : Dynamics) : Prop where
  local_unique : ∀ f₀ : Phase → ℝ, InitialData W f₀ →
    ∃ T : ℝ, ∃ f : Distribution, LocalClassical W d f₀ T f ∧
      ∀ S g, LocalClassical W d f₀ S g →
        ∀ t ∈ times (min T S), ∀ z, g t z = f t z
  /-- Uniqueness for arbitrary local pairs on their full common interval, not
  merely against one chosen short-time canonical solution. -/
  overlap_unique : ∀ f₀ : Phase → ℝ, InitialData W f₀ →
    ∀ S T : ℝ, ∀ f g : Distribution,
      LocalClassical W d f₀ S f → LocalClassical W d f₀ T g →
        ∀ t ∈ times (min S T), ∀ z, f t z = g t z
  uniform_lifespan : ∀ B : ℝ, 0 ≤ B → ∃ δ : ℝ, 0 < δ ∧
    ∀ f₀ : Phase → ℝ, ContDiff ℝ 1 f₀ → (∀ z, 0 ≤ f₀ z) →
      (∀ z, firstOrderSize f₀ z ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
      ∃ f : Distribution, LocalClassical W d f₀ δ f
  continuation : ∀ f₀ T f, InitialData W f₀ → LocalClassical W d f₀ T f →
    ∀ Z : Characteristics d T f₀ f,
      (match d with
        | .relativistic => (⨆ S : times T, energyIncrement Z S) < ⊤
        | .nonrelativistic => (⨆ S : times T, momentumIncrement Z S) < ⊤) →
      Extends W d f₀ T f







theorem local_existence_uniqueness (W : Weights) (d : Dynamics) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀) :
    ∃ T : ℝ, ∃ f : Distribution, LocalClassical W d f₀ T f ∧
      ∀ S g, LocalClassical W d f₀ S g →
        ∀ t ∈ times (min T S), ∀ z, g t z = f t z := by
  obtain ⟨B,hB,hbound⟩ := h₀.2.2
  obtain ⟨δ,hδ,hδ1,M,hM,hex⟩ := HFM.Evolution.LocalConstruction.norm_uniform_local_existence W d B hB
  obtain ⟨f,hf,hweighted⟩ := hex f₀ h₀.1 h₀.2.1 hbound
  refine ⟨δ,f,hf,?_⟩
  intro S g hg
  exact HFM.Evolution.LocalConstruction.arbitrary_local_overlap_unique W d f₀ δ S f g hf hg


theorem classical_characteristics (W : Weights) (d : Dynamics) (f₀ : Phase → ℝ)
    (T : ℝ) (f : Distribution) (h₀ : InitialData W f₀) (hf : LocalClassical W d f₀ T f) :
    ∃ Z : Characteristics d T f₀ f, ∀ t ∈ times T,
      ContDiff ℝ 1 (fun z : Phase => Z.flow t z) ∧
      ContDiff ℝ 1 (fun z : Phase => (Z.flow t).symm z) := by
  classical
  have hcompact (H : ℝ) (hH : 0 < H) (hHT : H < T) :
      ∃ Z : Characteristics d H f₀ f, ∀ t ∈ times H,
        ContDiff ℝ 1 (fun z : Phase => Z.flow t z) ∧
        ContDiff ℝ 1 (fun z : Phase => (Z.flow t).symm z) := by
    obtain ⟨C, hC⟩ := hf.field_bounded H ⟨hH.le,hHT⟩
    let B : NNReal := ⟨max C 0, le_max_right C 0⟩
    have hslab : PrescribedSlab H (electricField f) B B := by
      refine ⟨hH.le, hf.field_continuous H ⟨hH.le,hHT⟩, ?_,
        hf.derivative_continuous H ⟨hH.le,hHT⟩, ?_, ?_⟩
      · intro t ht
        exact hf.field_differentiable t ⟨ht.1, lt_of_le_of_lt ht.2 hHT⟩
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
    have htraj (t : ℝ) (ht : t ∈ times H) (z : Phase) :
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
        exact ⟨hr.1, lt_trans (lt_of_le_of_lt hr.2 ht.2) hHT⟩
      have hdu (r : ℝ) (hr : r ∈ Ioo 0 t) : HasDerivAt u 0 r := by
        let q : ℝ × Phase := (r, Z r z)
        let V : Phase := (velocity d (Z r z).2, electricField f r (Z r z).1)
        have hrT : r ∈ times T := ⟨hr.1.le, lt_trans (lt_trans hr.2 ht.2) hHT⟩
        have hn : {q : ℝ × Phase | q.1 ∈ times T} ∈ 𝓝 q := by
          apply mem_of_superset ((continuous_fst.tendsto q).eventually
            (Ioo_mem_nhds hr.1 hrT.2))
          intro v hv
          exact ⟨hv.1.le, hv.2⟩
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
  have hlocal (H : ℝ) (hH : 0 < H) (hHT : H < T) : LocalClassical W d f₀ H f := by
    have hsub : times H ⊆ times T := fun _ ht => ⟨ht.1, lt_trans ht.2 hHT⟩
    exact { positive_time := hH
            c1 := hf.c1.mono (fun _ hr => hsub hr)
            nonneg := fun t ht => hf.nonneg t (hsub ht)
            initial := hf.initial
            density_integrable := fun t ht => hf.density_integrable t (hsub ht)
            field_integrable := fun t ht => hf.field_integrable t (hsub ht)
            field_differentiable := fun t ht => hf.field_differentiable t (hsub ht)
            vlasov := fun t ht => hf.vlasov t (hsub ht)
            weighted := fun t ht => hf.weighted t (hsub ht)
            field_continuous := fun t ht => hf.field_continuous t (hsub ht)
            derivative_continuous := fun t ht => hf.derivative_continuous t (hsub ht)
            field_bounded := fun t ht => hf.field_bounded t (hsub ht) }
  let I := {H : ℝ // 0 < H ∧ H < T}
  let Z (H : I) := (hcompact H.val H.property.1 H.property.2).choose
  have hZ (H : I) := (hcompact H.val H.property.1 H.property.2).choose_spec
  let horizon (t : ℝ) := (max t 0 + T) / 2
  have hhor (t : ℝ) (ht : t ∈ times T) :
      0 < horizon t ∧ horizon t < T ∧ t < horizon t := by
    dsimp [horizon]
    rw [max_eq_left ht.1]
    have := hf.positive_time
    have ht0 := ht.1
    have htT := ht.2
    constructor
    · linarith
    constructor <;> linarith
  let index (t : ℝ) (ht : t ∈ times T) : I := ⟨horizon t, (hhor t ht).1, (hhor t ht).2.1⟩
  let Φ : ℝ → Phase ≃ᵐ Phase := fun t => if ht : t ∈ times T then
    (Z (index t ht)).flow t else MeasurableEquiv.refl Phase
  have hagree (H : I) (t : ℝ) (ht : t ∈ times H.val) : Φ t = (Z H).flow t := by
    have htT : t ∈ times T := ⟨ht.1, lt_trans ht.2 H.property.2⟩
    dsimp only [Φ]
    rw [dif_pos htT]
    apply MeasurableEquiv.ext
    funext z
    exact characteristics_flow_overlap W d f₀ _ _ f f
      (hlocal _ (index t htT).property.1 (index t htT).property.2)
      (hlocal _ H.property.1 H.property.2) (Z (index t htT)) (Z H)
      (fun _ _ _ => rfl) t ⟨ht.1, lt_min (hhor t htT).2.2 ht.2⟩ z
  have hevent (H : I) (t : ℝ) (ht : t ∈ times H.val) :
      Φ =ᶠ[𝓝[Set.Ici 0] t] (fun r => (Z H).flow r) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds ht.2)] with r hr hrH
    exact hagree H r ⟨hr,hrH⟩
  refine ⟨⟨Φ, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro z
    let H : I := ⟨T/2, by linarith [hf.positive_time], by linarith [hf.positive_time]⟩
    rw [hagree H 0 ⟨le_rfl,H.property.1⟩]
    exact (Z H).initial z
  · intro t ht
    rw [hagree (index t ht) t ⟨ht.1,(hhor t ht).2.2⟩]
    exact (Z (index t ht)).preserve t ⟨ht.1,(hhor t ht).2.2⟩
  · intro t ht z
    let H := index t ht
    have htH : t ∈ times H.val := ⟨ht.1,(hhor t ht).2.2⟩
    have hd := (Z H).position t htH z
    have he : (fun r => (Φ r z).1) =ᶠ[𝓝[Set.Ici 0] t]
        (fun r => ((Z H).flow r z).1) := (hevent H t htH).mono fun r hr => congrArg (fun e : Phase ≃ᵐ Phase => (e z).1) hr
    have hh := hd.congr_of_eventuallyEq he (congrArg (fun e : Phase ≃ᵐ Phase => (e z).1) (hagree H t htH))
    rw [hagree H t htH]
    exact hh
  · intro t ht z
    let H := index t ht
    have htH : t ∈ times H.val := ⟨ht.1,(hhor t ht).2.2⟩
    have hd := (Z H).momentum t htH z
    have he : (fun r => (Φ r z).2) =ᶠ[𝓝[Set.Ici 0] t]
        (fun r => ((Z H).flow r z).2) := (hevent H t htH).mono fun r hr => congrArg (fun e : Phase ≃ᵐ Phase => (e z).2) hr
    have hh := hd.congr_of_eventuallyEq he (congrArg (fun e : Phase ≃ᵐ Phase => (e z).2) (hagree H t htH))
    rw [hagree H t htH]
    exact hh
  · intro t ht z
    rw [hagree (index t ht) t ⟨ht.1,(hhor t ht).2.2⟩]
    exact (Z (index t ht)).transport t ⟨ht.1,(hhor t ht).2.2⟩ z
  · intro t ht
    change ContDiff ℝ 1 (fun z => Φ t z) ∧ ContDiff ℝ 1 (fun z => (Φ t).symm z)
    rw [hagree (index t ht) t ⟨ht.1,(hhor t ht).2.2⟩]
    exact hZ (index t ht) t ⟨ht.1,(hhor t ht).2.2⟩

open LocalConstruction Remaining
-- Private adapter to the reviewed canonical uniform restart proof.
private theorem uniform_restart_stage (W : Weights) (d : Dynamics)
    (H M₀ : ℝ) (hH : 0 ≤ H) (hM₀ : 0 ≤ M₀) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ t₀ ∈ Set.Icc 0 H, ∀ h : Phase → ℝ,
        ContDiff ℝ 1 h → (∀ z, 0 ≤ h z) →
        (∀ z, firstOrderSize h z ≤ M₀ * transportedWeight W d t₀ z) →
        ∃ g : Distribution, ShiftedClassical W d h t₀ (t₀ + δ) g ∧
          (∀ t ∈ shiftedTimes t₀ (t₀ + δ), ∀ z,
            firstOrderSize (g t) z ≤ M * transportedWeight W d t z) ∧
          (∀ (S : ℝ) (k : Distribution), ShiftedClassical W d h t₀ S k →
            ∀ t ∈ shiftedTimes t₀ (min (t₀ + δ) S), ∀ z, k t z = g t z) := by
  exact HFM.F06.uniform_absolute_time_restart W d H M₀ hH hM₀

private theorem continue_from_envelope (W : Weights) (d : Dynamics)
    (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution) (h₀ : InitialData W f₀)
    (hf : LocalClassical W d f₀ T f) (M : ℝ) (hM : 0 ≤ M)
    (henv : ∀ t ∈ times T, ∀ z, f t z ≤ M * transportedWeight W d t z) :
    Extends W d f₀ T f := by
  obtain ⟨C,D₀,hC,hD₀,D,hD,hinit,hAC,hbound,hderiv⟩ :=
    derivative_growth_majorant W d f₀ T f h₀ hf M hM henv
  obtain ⟨hpoint,horizon⟩ := HFM.F06.locallyAC_log_osgood_bound T C D₀ hf.positive_time.le
    hC hD₀ D hAC hD hinit hderiv
  let B := C * Real.exp ((1 + Real.log D₀) * Real.exp (C*T) - 1)
  have hB : 0 ≤ B := mul_nonneg hC (Real.exp_pos _).le
  have hweight (t : ℝ) (z : Phase) : 0 ≤ transportedWeight W d t z := by
    have hb (x : Space) : 1 ≤ bracket x := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [sq_nonneg ‖x‖]
    have hl (x : Space) : 0 ≤ logWeight (bracket x) := by
      unfold logWeight
      linarith [Real.log_nonneg (hb x)]
    unfold transportedWeight spatialWeight momentumWeight gamma
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_trans (by norm_num) (hb _)) _)
      (Real.rpow_nonneg (hl _) _)) (Real.rpow_nonneg (le_trans (by norm_num) (hb _)) _)
  have huniform (t : ℝ) (ht : t ∈ times T) (z : Phase) :
      firstOrderSize (f t) z ≤ B * transportedWeight W d t z := by
    apply (hbound t ht z).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (horizon t ht) hC) (hweight t z)
  obtain ⟨δ,hδ,hδ1,N,hN,hex⟩ := uniform_restart_stage W d (T+1) B (by linarith [hf.positive_time]) hB
  obtain ⟨a, ha, haT⟩ := exists_between (max_lt hf.positive_time (by linarith : T-δ < T))
  have ha0 : 0 < a := lt_of_le_of_lt (le_max_left _ _) ha
  have had : T-δ < a := lt_of_le_of_lt (le_max_right _ _) ha
  have hTaδ : T < a+δ := by linarith
  have hat : a ∈ times T := ⟨ha0.le,haT⟩
  have hac1 : ContDiff ℝ 1 (f a) := by
    have hm : ContDiffOn ℝ 1 (fun z : Phase => (a,z)) Set.univ :=
      (contDiff_const.prodMk contDiff_id).contDiffOn
    have hh := hf.c1.comp hm (fun z _ => hat)
    simpa only [contDiffOn_univ, Function.comp_def] using hh
  obtain ⟨g,hg,hgweighted,huniq⟩ := hex a ⟨ha0.le,by linarith⟩ (f a) hac1
    (hf.nonneg a hat) (huniform a hat)
  have hshift := local_to_shifted W d f₀ T f hf a hat
  have hagree : ∀ t ∈ shiftedTimes a T, ∀ z, g t z = f t z := by
    intro t ht z
    have hh := huniq T f hshift t (by simpa only [min_eq_right hTaδ.le] using ht) z
    exact hh.symm
  obtain ⟨hj,hagreej⟩ := restart_glue W d f₀ T (a+δ) a f g hf ha0 haT hTaδ hg hagree
  exact ⟨a+δ,hTaδ,restartJoin a f g,hj,hagreej⟩

private theorem assemble (W : Weights) (d : Dynamics)
    (hcont : ∀ f₀ T f, InitialData W f₀ → LocalClassical W d f₀ T f →
      ∀ Z : Characteristics d T f₀ f,
        (match d with
        | .relativistic => (⨆ S : times T, energyIncrement Z S) < ⊤
        | .nonrelativistic => (⨆ S : times T, momentumIncrement Z S) < ⊤) →
        Extends W d f₀ T f) : LocalTheory W d := by
  refine ⟨?_,?_,?_,?_⟩
  · intro f₀ h₀
    exact local_existence_uniqueness W d f₀ h₀
  · intro f₀ h₀ S T f g hf hg t ht z
    exact (arbitrary_local_overlap_unique W d f₀ S T f g hf hg t ht z).symm
  · intro B hB
    obtain ⟨δ,hδ,hδ1,M,hM,hex⟩ := norm_uniform_local_existence W d B hB
    refine ⟨δ,hδ,?_⟩
    intro f₀ hc hn hb
    obtain ⟨f,hf,hweighted⟩ := hex f₀ hc hn hb
    exact ⟨f,hf⟩
  · cases d <;> exact hcont

/-- Proposition 2.1, PDF p.7: full relativistic local theory. Finite speed
makes fixed and transported spatial weighted bounds equivalent on finite slabs. -/
theorem proposition_2_1 (W : Weights) : LocalTheory W .relativistic := by
  apply assemble W .relativistic
  intro f₀ T f h₀ hf Z hA
  obtain ⟨A,M,hA0,hM,hinc,henv⟩ := relativistic_increment_envelope W f₀ T f h₀ hf Z hA
  exact continue_from_envelope W .relativistic f₀ T f h₀ hf M hM
    (fun t ht z => (henv t ht z).2.2)

/-- Proposition 6.1, PDF pp.36–37: full transported-weight local theory,
including norm-uniform lifespan and the bounded momentum-increment criterion. -/
theorem proposition_6_1 (W : Weights) : LocalTheory W .nonrelativistic := by
  apply assemble W .nonrelativistic
  intro f₀ T f h₀ hf Z hQ
  obtain ⟨Q,M,hQ0,hM,hinc,hdisp,henv⟩ := nonrelativistic_increment_envelope W f₀ T f h₀ hf Z hQ
  exact continue_from_envelope W .nonrelativistic f₀ T f h₀ hf M hM
    (fun t ht z => (henv t ht z).2)

end HFM.Evolution
