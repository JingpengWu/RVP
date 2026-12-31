import HFM.Revised.Open
import HFM.Framework.LocalTheory

noncomputable section
open MeasureTheory
namespace HFM.Revised.OpenFlow


open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
open HFM.Evolution HFM.Evolution.Remaining HFM.F04PhaseClamp HFM.F04Flow
theorem characteristics_flow_overlap
    (W : Exponents) (d : Dynamics) (f₀ : Phase → ℝ)
    (S T : ℝ) (f g : Distribution)
    (hf : LocalClassicalOpen W d f₀ S f) (hg : LocalClassicalOpen W d f₀ T g)
    (Zf : Characteristics d S f₀ f) (Zg : Characteristics d T f₀ g)
    (hfg : ∀ t ∈ times (min S T), ∀ z : Phase, f t z = g t z) :
    ∀ t ∈ times (min S T), ∀ z : Phase, Zf.flow t z = Zg.flow t z := by
  intro b hb z
  have hbf : b ∈ times S := ⟨hb.1, lt_of_lt_of_le hb.2 (min_le_left _ _)⟩
  have hbg : b ∈ times T := ⟨hb.1, lt_of_lt_of_le hb.2 (min_le_right _ _)⟩
  have huf (u : ℝ) (hu : u ∈ Icc 0 b) : u ∈ times S := ⟨hu.1, lt_of_le_of_lt hu.2 hbf.2⟩
  have hug (u : ℝ) (hu : u ∈ Icc 0 b) : u ∈ times T := ⟨hu.1, lt_of_le_of_lt hu.2 hbg.2⟩
  have hderf (u : ℝ) (hu : u ∈ Icc 0 b) :=
    (Zf.position u (huf u hu) z).prodMk (Zf.momentum u (huf u hu) z)
  have hderg (u : ℝ) (hu : u ∈ Icc 0 b) :=
    (Zg.position u (hug u hu) z).prodMk (Zg.momentum u (hug u hu) z)
  have hcf : ContinuousOn (fun u => Zf.flow u z) (Icc 0 b) := by
    intro u hu
    exact (hderf u hu).continuousWithinAt.mono (fun v hv => hv.1)
  have hcg : ContinuousOn (fun u => Zg.flow u z) (Icc 0 b) := by
    intro u hu
    exact (hderg u hu).continuousWithinAt.mono (fun v hv => hv.1)
  obtain ⟨Bf, hBf⟩ := isCompact_Icc.exists_bound_of_continuousOn hcf
  obtain ⟨Bg, hBg⟩ := isCompact_Icc.exists_bound_of_continuousOn hcg
  let R := max Bf Bg
  have hvel : ContDiff ℝ ⊤ (velocity d) := by
    cases d with
    | nonrelativistic => exact contDiff_id
    | relativistic =>
      have hg : ContDiff ℝ ⊤ gamma := by
        unfold gamma bracket
        exact (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt (fun p => by positivity)
      exact (hg.inv (fun p => by unfold gamma bracket; positivity)).smul contDiff_id
  obtain ⟨Kv, hKv⟩ := hvel.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : Space) R) (isCompact_closedBall 0 R)
  obtain ⟨C, hC⟩ := hf.field_bounded b hbf
  let Ke : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  have hKe (u : ℝ) (hu : u ∈ Icc 0 b) : LipschitzWith Ke (electricField f u) := by
    apply lipschitzWith_of_nnnorm_fderiv_le (hf.field_differentiable u (huf u hu))
    intro x
    change ‖spatialFieldDerivative f u x‖₊ ≤ Ke
    exact_mod_cast (le_trans (hC u hu x).2 (le_max_left C 0))
  have hfield (u : ℝ) (hu : u ∈ Icc 0 b) : electricField f u = electricField g u := by
    have he : f u = g u := funext (hfg u ⟨hu.1, lt_of_le_of_lt hu.2 hb.2⟩)
    have hd : density f u = density g u := funext fun x =>
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => congrFun he (x,p))
    unfold electricField
    rw [hd]
  let v : ℝ → Phase → Phase := fun u q => (velocity d q.2, electricField f u q.1)
  let A : Set Phase := {q | q.2 ∈ Metric.closedBall 0 R}
  have hAf (u : ℝ) (hu : u ∈ Icc 0 b) : Zf.flow u z ∈ A := by
    change dist (Zf.flow u z).2 0 ≤ R
    simpa only [dist_zero_right] using le_trans (norm_snd_le (Zf.flow u z))
      (le_trans (hBf u hu) (le_max_left Bf Bg))
  have hAg (u : ℝ) (hu : u ∈ Icc 0 b) : Zg.flow u z ∈ A := by
    change dist (Zg.flow u z).2 0 ≤ R
    simpa only [dist_zero_right] using le_trans (norm_snd_le (Zg.flow u z))
      (le_trans (hBg u hu) (le_max_right Bf Bg))
  have hv (u : ℝ) (hu : u ∈ Ico 0 b) : LipschitzOnWith (max Kv Ke) (v u) A := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    change dist (velocity d x.2, electricField f u x.1)
      (velocity d y.2, electricField f u y.1) ≤ _
    rw [Prod.dist_eq]
    apply max_le
    · exact le_trans (hKv.dist_le_mul x.2 hx y.2 hy)
        (mul_le_mul (by exact_mod_cast le_max_left Kv Ke) (show dist x.2 y.2 ≤ dist x y by rw [Prod.dist_eq]; exact le_max_right _ _) dist_nonneg (by positivity))
    · exact le_trans ((hKe u ⟨hu.1, hu.2.le⟩).dist_le_mul x.1 y.1)
        (mul_le_mul (by exact_mod_cast le_max_right Kv Ke) (show dist x.1 y.1 ≤ dist x y by rw [Prod.dist_eq]; exact le_max_left _ _) dist_nonneg (by positivity))
  have heq := ODE_solution_unique_of_mem_Icc_right hv hcf
    (fun u hu => (hderf u ⟨hu.1, hu.2.le⟩).mono (show Set.Ici u ⊆ Set.Ici 0 from fun _ hv => le_trans hu.1 hv))
    (fun u hu => hAf u ⟨hu.1, hu.2.le⟩) hcg
    (fun u hu => by
      have hd := (hderg u ⟨hu.1, hu.2.le⟩).mono (show Set.Ici u ⊆ Set.Ici 0 from fun _ hv => le_trans hu.1 hv)
      simpa only [v, hfield u ⟨hu.1, hu.2.le⟩, Prod.mk.eta] using hd)
    (fun u hu => hAg u ⟨hu.1, hu.2.le⟩)
    (by rw [Zf.initial, Zg.initial])
  exact heq ⟨hb.1, le_rfl⟩

theorem classical_characteristics (W : Exponents) (d : Dynamics) (f₀ : Phase → ℝ)
    (T : ℝ) (f : Distribution) (hf : LocalClassicalOpen W d f₀ T f) :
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
        hf.field_derivative_continuous H ⟨hH.le,hHT⟩, ?_, ?_⟩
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
  have hlocal (H : ℝ) (hH : 0 < H) (hHT : H < T) : LocalClassicalOpen W d f₀ H f := by
    have hsub : times H ⊆ times T := fun _ ht => ⟨ht.1, lt_trans ht.2 hHT⟩
    exact { positive_time := hH
            c1 := hf.c1.mono (fun _ hr => hsub hr)
            nonneg := fun t ht => hf.nonneg t (hsub ht)
            initial := hf.initial
            density_integrable := fun t ht => hf.density_integrable t (hsub ht)
            field_integrable := fun t ht => hf.field_integrable t (hsub ht)
            field_differentiable := fun t ht => hf.field_differentiable t (hsub ht)
            vlasov := fun t ht => hf.vlasov t (hsub ht)
            weighted_bound := fun t ht => hf.weighted_bound t (hsub ht)
            derivative_bound := fun t ht => hf.derivative_bound t (hsub ht)
            field_continuous := fun t ht => hf.field_continuous t (hsub ht)
            field_derivative_continuous := fun t ht => hf.field_derivative_continuous t (hsub ht)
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


theorem supplied_characteristics_smooth (W : Exponents) (d : Dynamics)
    (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (hf : LocalClassicalOpen W d f₀ T f)
    (Z : Characteristics d T f₀ f) :
    ∀ t ∈ times T, ContDiff ℝ 1 (fun z => Z.flow t z) ∧
      ContDiff ℝ 1 (fun z => (Z.flow t).symm z) := by
  obtain ⟨Y,hY⟩ := classical_characteristics W d f₀ T f hf
  intro t ht
  have he : Z.flow t = Y.flow t := by
    apply MeasurableEquiv.ext
    funext z
    exact characteristics_flow_overlap W d f₀ T T f f hf hf Z Y
      (fun _ _ _ => rfl) t (by simpa only [min_self] using ht) z
  rw [he]
  exact hY t ht
private theorem truncated_label_measurable
    (W : Exponents) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀) (hf : LocalClassicalOpen W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (N : ℝ) :
    MeasurableSet (selectedLabels Z ∩ {z : Phase | gamma z.2 ≤ N}) := by
  have hg : Continuous gamma := by unfold gamma bracket; fun_prop
  have hflow (u : times T) : Continuous (Z.flow u) := by
    obtain ⟨Y,hY⟩ := classical_characteristics W .relativistic f₀ T f hf
    have hh := characteristics_flow_overlap W .relativistic f₀ T T f f hf hf Z Y
      (fun _ _ _ => rfl) u (by simpa [times] using u.property)
    have heq : (Z.flow u : Phase → Phase) = Y.flow u := funext hh
    rw [heq]
    exact (hY u (by simpa [times] using u.property)).1.continuous
  have hs : IsOpen (selectedLabels Z) := by
    have he : selectedLabels Z = ⋃ u : times T,
        {z : Phase | 2 * gamma z.2 < gamma (Z.flow u z).2} := by
      ext z
      simp [selectedLabels]
    rw [he]
    exact isOpen_iUnion fun u =>
      isOpen_lt (continuous_const.mul (hg.comp continuous_snd))
        (hg.comp ((hflow u).snd))
  exact hs.measurableSet.inter
    (isClosed_le (hg.comp continuous_snd) continuous_const).measurableSet

/-- Product pushforward for the actual truncated label population. -/
theorem truncated_label_pair_pushforward
    (W : Exponents) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀)
    (hf : LocalClassicalOpen W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f)
    (N : ℝ) (t : ℝ) (ht : t ∈ times T)
    (K : Space × Space → ℝ≥0∞) (hK : Measurable K) :
    ∫⁻ x : Space, ∫⁻ y : Space,
      K (x,y) * ENNReal.ofReal (density (truncated Z N) t x) *
        ENNReal.ofReal (density (truncated Z N) t y) =
    ∫⁻ z : Phase, ∫⁻ w : Phase,
      K ((Z.flow t z).1, (Z.flow t w).1) *
        ENNReal.ofReal ((truncated Z N) 0 z) *
        ENNReal.ofReal ((truncated Z N) 0 w) := by
  classical
  let L : Set Phase := selectedLabels Z ∩ {z | gamma z.2 ≤ N}
  have hL : MeasurableSet L := truncated_label_measurable W f₀ T f h₀ hf Z N
  have hflow : MeasurePreserving (Z.flow t) (volume : Measure Phase) volume :=
    Z.preserve t ht
  have htr : Measurable (truncated Z N t) := by
    change Measurable (fun z => L.indicator f₀ ((Z.flow t).symm z))
    exact (h₀.1.continuous.measurable.indicator hL).comp (Z.flow t).symm.measurable
  have hden (x : Space) :
      ENNReal.ofReal (density (truncated Z N) t x) =
        ∫⁻ p : Space, ENNReal.ofReal (truncated Z N t (x,p)) := by
    have hnonneg (p : Space) : 0 ≤ truncated Z N t (x,p) := by
      by_cases hp : (Z.flow t).symm (x,p) ∈ L
      · simp [truncated, population, L, hp, h₀.2.1]
      · simp [truncated, population, L, hp]
    have hmeas : Measurable (fun p : Space => truncated Z N t (x,p)) := by
      change Measurable (fun p => L.indicator f₀ ((Z.flow t).symm (x,p)))
      exact (h₀.1.continuous.measurable.indicator hL).comp
        ((Z.flow t).symm.measurable.comp (measurable_const.prodMk measurable_id))
    have hle (p : Space) : truncated Z N t (x,p) ≤ f t (x,p) := by
      let q : Phase := (Z.flow t).symm (x,p)
      have hq : Z.flow t q = (x,p) := (Z.flow t).apply_symm_apply _
      by_cases hqL : q ∈ L
      · have hval : f t (x,p) = f₀ q := by
          simpa only [hq] using Z.transport t ht q
        simpa [truncated, population, L, q, hqL] using le_of_eq hval.symm
      · simp [truncated, population, L, q, hqL]
        exact hf.nonneg t ht (x,p)
    have hi : Integrable (fun p : Space => truncated Z N t (x,p)) := by
      apply (hf.density_integrable t ht x).mono' hmeas.aestronglyMeasurable
      filter_upwards [] with p
      simpa [Real.norm_eq_abs, abs_of_nonneg (hnonneg p),
        abs_of_nonneg (hf.nonneg t ht (x,p))] using hle p
    simpa [HFM.Static.nn, HFM.Static.density, HFM.Static.ρ,
      HFM.Static.mom, density] using
      HFM.Static.density_extended_bridge (fun y p => truncated Z N t (y,p)) x
        hnonneg hi
  have hleftPhase :
      (∫⁻ x : Space, ∫⁻ y : Space,
        K (x,y) * ENNReal.ofReal (density (truncated Z N) t x) *
          ENNReal.ofReal (density (truncated Z N) t y)) =
      ∫⁻ a : Phase, ∫⁻ b : Phase,
        K (a.1,b.1) * ENNReal.ofReal (truncated Z N t a) *
          ENNReal.ofReal (truncated Z N t b) := by
    let g : Phase × Phase → ℝ≥0∞ := fun ab =>
      K (ab.1.1,ab.2.1) * ENNReal.ofReal (truncated Z N t ab.1) *
        ENNReal.ofReal (truncated Z N t ab.2)
    have hg : Measurable g := by
      dsimp [g]
      exact ((hK.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd))).mul
          (htr.ennreal_ofReal.comp measurable_fst)).mul
          (htr.ennreal_ofReal.comp measurable_snd)
    simp only [Measure.volume_eq_prod]
    conv_rhs =>
      arg 2
      ext a
      change ∫⁻ b : Phase, g (a,b) ∂volume.prod volume
      rw [lintegral_prod (fun b : Phase => g (a,b))
        ((hg.comp (measurable_const.prodMk measurable_id)).aemeasurable)]
    have hh : Measurable (fun a : Phase => ∫⁻ y : Space, ∫⁻ q : Space, g (a,(y,q))) := by
      have hm : Measurable (fun a : Phase => ∫⁻ b : Phase, g (a,b)) :=
        (show Measurable (Function.uncurry (fun a b => g (a,b))) from hg).lintegral_prod_right
      convert hm using 1
      funext a
      simpa only [Measure.volume_eq_prod] using
        (lintegral_prod (fun b : Phase => g (a,b))
          ((hg.comp (measurable_const.prodMk measurable_id)).aemeasurable)).symm
    rw [lintegral_prod _ hh.aemeasurable]
    apply lintegral_congr
    intro x
    rw [lintegral_lintegral_swap (f := fun p y : Space => ∫⁻ q : Space, g ((x,p),(y,q)))
      (by
        have hm : Measurable (fun v : Space × Space => ∫⁻ q : Space, g ((x,v.1),(v.2,q))) := by
          apply Measurable.lintegral_prod_right
          exact hg.comp (by fun_prop)
        exact hm.aemeasurable)]
    apply lintegral_congr
    intro y
    change K (x,y) * ENNReal.ofReal (density (truncated Z N) t x) *
      ENNReal.ofReal (density (truncated Z N) t y) = _
    rw [hden x, hden y]
    simp only [g]
    have ha : Measurable (fun p : Space => ENNReal.ofReal (truncated Z N t (x,p))) :=
      htr.ennreal_ofReal.comp (measurable_const.prodMk measurable_id)
    have hb : Measurable (fun q : Space => ENNReal.ofReal (truncated Z N t (y,q))) :=
      htr.ennreal_ofReal.comp (measurable_const.prodMk measurable_id)
    simp_rw [lintegral_const_mul _ hb]
    rw [lintegral_mul_const _ (ha.const_mul _), lintegral_const_mul _ ha]
  have hpair : MeasurePreserving
      (fun a : Phase × Phase => (Z.flow t a.1, Z.flow t a.2))
      ((volume : Measure (Phase × Phase))) volume := by
    change MeasurePreserving (Prod.map (Z.flow t) (Z.flow t)) _ _
    rw [Measure.volume_eq_prod]
    exact hflow.prod hflow
  have hrightPhase :
      (∫⁻ a : Phase × Phase,
        K ((Z.flow t a.1).1, (Z.flow t a.2).1) *
          ENNReal.ofReal (truncated Z N t (Z.flow t a.1)) *
          ENNReal.ofReal (truncated Z N t (Z.flow t a.2))) =
      ∫⁻ a : Phase × Phase,
        K (a.1.1,a.2.1) * ENNReal.ofReal (truncated Z N t a.1) *
          ENNReal.ofReal (truncated Z N t a.2) := by
    symm
    let e : Phase × Phase ≃ᵐ Phase × Phase :=
      (Z.flow t).prodCongr (Z.flow t)
    have he : MeasurePreserving e (volume : Measure (Phase × Phase)) volume := by
      change MeasurePreserving (Prod.map (Z.flow t) (Z.flow t)) _ _
      rw [Measure.volume_eq_prod]
      exact hflow.prod hflow
    exact (he.lintegral_comp_emb e.measurableEmbedding _).symm
  have htransport (z : Phase) :
      truncated Z N t (Z.flow t z) = truncated Z N 0 z := by
    have hzero : (Z.flow 0).symm z = z := by
      apply (Z.flow 0).injective
      simpa [Z.initial z] using (Z.flow 0).apply_symm_apply z
    simp [truncated, population, L, hzero]
  calc
    _ = ∫⁻ a : Phase, ∫⁻ b : Phase,
        K (a.1,b.1) * ENNReal.ofReal (truncated Z N t a) *
          ENNReal.ofReal (truncated Z N t b) := hleftPhase
    _ = ∫⁻ a : Phase × Phase,
        K (a.1.1,a.2.1) * ENNReal.ofReal (truncated Z N t a.1) *
          ENNReal.ofReal (truncated Z N t a.2) := by
      have hm : Measurable (fun a : Phase × Phase =>
          K (a.1.1,a.2.1) * ENNReal.ofReal (truncated Z N t a.1) *
            ENNReal.ofReal (truncated Z N t a.2)) :=
        ((hK.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_fst.comp measurable_snd))).mul
          (htr.ennreal_ofReal.comp measurable_fst)).mul
          (htr.ennreal_ofReal.comp measurable_snd)
      simpa only [Measure.volume_eq_prod] using (lintegral_prod _ hm.aemeasurable).symm
    _ = ∫⁻ a : Phase × Phase,
        K ((Z.flow t a.1).1,(Z.flow t a.2).1) *
          ENNReal.ofReal (truncated Z N t (Z.flow t a.1)) *
          ENNReal.ofReal (truncated Z N t (Z.flow t a.2)) := hrightPhase.symm
    _ = ∫⁻ z : Phase, ∫⁻ w : Phase,
        K ((Z.flow t z).1,(Z.flow t w).1) *
          ENNReal.ofReal (truncated Z N 0 z) *
          ENNReal.ofReal (truncated Z N 0 w) := by
      have hm : Measurable (fun a : Phase × Phase =>
          K ((Z.flow t a.1).1,(Z.flow t a.2).1) *
          ENNReal.ofReal (truncated Z N t (Z.flow t a.1)) *
          ENNReal.ofReal (truncated Z N t (Z.flow t a.2))) := by
        exact ((hK.comp (((Z.flow t).measurable.comp measurable_fst |>.fst).prodMk
          ((Z.flow t).measurable.comp measurable_snd |>.fst))).mul
          (htr.ennreal_ofReal.comp ((Z.flow t).measurable.comp measurable_fst))).mul
          (htr.ennreal_ofReal.comp ((Z.flow t).measurable.comp measurable_snd))
      rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
      apply lintegral_congr
      intro z
      apply lintegral_congr
      intro w
      rw [htransport z,htransport w]


end HFM.Revised.OpenFlow
