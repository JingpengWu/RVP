import HFM.Framework.Estimates
import HFM.Revised.LocalField
import HFM.Revised.InitialDensity
noncomputable section
open MeasureTheory Filter
open scoped ENNReal BigOperators
namespace HFM.Evolution.RevisedUniform
open HFM.Evolution
private theorem selected_crossing_window {W f₀ T f}
    (hf : LocalClassical W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (z : Phase) (hz : z ∈ selectedLabels Z) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b < T ∧
      (∀ t ∈ Set.Icc a b, gamma z.2 ≤ gamma (Z.flow t z).2 ∧
        gamma (Z.flow t z).2 ≤ 2 * gamma z.2) ∧
      gamma z.2 ≤ ∫ t in a..b, ‖electricField f t (Z.flow t z).1‖ := by
  obtain ⟨H,hH,hhigh⟩ := hz
  let e : ℝ → ℝ := fun t => gamma (Z.flow t z).2
  let v : ℝ → ℝ := fun t =>
    (2 * inner ℝ (Z.flow t z).2 (electricField f t (Z.flow t z).1)) /
      (2 * gamma (Z.flow t z).2)
  have hgp (p : Space) : 0 < gamma p := by unfold gamma bracket; positivity
  have hpn (p : Space) : ‖p‖ ≤ gamma p := by
    unfold gamma bracket
    rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
    nlinarith
  have hder (t : ℝ) (ht : t ∈ times T) : HasDerivWithinAt e (v t) (Set.Ici 0) t := by
    exact (((Z.momentum t ht z).norm_sq).const_add 1).sqrt (by positivity)
  have hc : ContinuousOn e (Set.Icc 0 H) := by
    intro t ht
    exact ((hder t ⟨ht.1,ht.2.trans_lt hH.2⟩).mono (fun _ h => h.1)).continuousWithinAt
  have he0 : e 0 = gamma z.2 := by simp [e,Z.initial]
  let K := Set.Icc 0 H ∩ e ⁻¹' {2 * gamma z.2}
  have hKc : IsCompact K := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) Set.inter_subset_left
  have hKn : K.Nonempty := by
    obtain ⟨b,hb,he⟩ := intermediate_value_Icc hH.1 hc
      (show 2 * gamma z.2 ∈ Set.Icc (e 0) (e H) by rw [he0]; exact ⟨by linarith [hgp z.2],hhigh.le⟩)
    exact ⟨b,hb,he⟩
  obtain ⟨b,hb,hmin⟩ := hKc.exists_isLeast hKn
  have heb : e b = 2 * gamma z.2 := hb.2
  have hupper : ∀ t ∈ Set.Icc 0 b, e t ≤ 2 * gamma z.2 := by
    intro t ht
    by_contra hn
    have hh : 2 * gamma z.2 < e t := lt_of_not_ge hn
    obtain ⟨u,hu,heu⟩ := intermediate_value_Icc ht.1
      (hc.mono (Set.Icc_subset_Icc le_rfl (ht.2.trans hb.1.2)))
      (show 2 * gamma z.2 ∈ Set.Icc (e 0) (e t) by rw [he0]; exact ⟨by linarith [hgp z.2],hh.le⟩)
    have hbu := hmin (show u ∈ K from ⟨⟨hu.1,hu.2.trans (ht.2.trans hb.1.2)⟩,heu⟩)
    have hut : u < t := lt_of_le_of_ne hu.2 (by intro he; subst u; linarith)
    exact (not_lt_of_ge (ht.2.trans hbu)) hut
  obtain ⟨a,ha,hea,hlower⟩ := CrossingScalar.last_crossing e 0 b (gamma z.2)
    hb.1.1 (hc.mono (Set.Icc_subset_Icc le_rfl hb.1.2)) he0.le (by rw [heb]; linarith [hgp z.2])
  have hab : a ≤ b := ha.2.le
  have htime (t : ℝ) (ht : t ∈ Set.Icc a b) : t ∈ times T :=
    ⟨ha.1.trans ht.1,(ht.2.trans hb.1.2).trans_lt hH.2⟩
  have hpos : ContinuousOn (fun t => (Z.flow t z).1) (Set.Icc a b) := by
    intro t ht
    exact ((Z.position t (htime t ht) z).mono (fun _ h => ha.1.trans h.1)).continuousWithinAt
  have hE : ContinuousOn (fun t => ‖electricField f t (Z.flow t z).1‖) (Set.Icc a b) := by
    apply ContinuousOn.norm
    exact (hf.field_continuous H hH).comp (continuousOn_id.prodMk hpos)
      (fun t ht => ⟨(htime t ht).1,ht.2.trans hb.1.2⟩)
  have hbd (t : ℝ) (ht : t ∈ Set.Ioo a b) : v t ≤ ‖electricField f t (Z.flow t z).1‖ := by
    have hi := real_inner_le_norm (Z.flow t z).2 (electricField f t (Z.flow t z).1)
    dsimp [v]
    apply (div_le_iff₀ (mul_pos (by norm_num) (hgp _))).mpr
    nlinarith [hpn (Z.flow t z).2,norm_nonneg (electricField f t (Z.flow t z).1)]
  have hbound := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab
    (hc.mono (fun t ht => ⟨ha.1.trans ht.1,ht.2.trans hb.1.2⟩))
    (fun t ht => (hder t (htime t ⟨ht.1.le,ht.2.le⟩)).mono (fun u hu => (ha.1.trans ht.1.le).trans hu.le))
    (hE.integrableOn_Icc) hbd
  refine ⟨a,b,ha.1,hab,hb.1.2.trans_lt hH.2,?_,?_⟩
  · intro t ht
    exact ⟨hlower t ht,hupper t ⟨ha.1.trans ht.1,ht.2⟩⟩
  · rw [heb,hea] at hbound
    linarith

private theorem initial_band_weight {W f₀ T f} (h₀ : InitialData W f₀)
    (hf : LocalClassical W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (a₀ k B H : ℝ) (hB : 0 ≤ B) (hH : 0 ≤ H) (hTH : T ≤ H)
    (hinit : ∀ z, |f₀ z| ≤ B*spatialWeight W z.1*momentumWeight W z.2)
    (ha₀ : 1 < a₀) (ha : a₀ ≤ min W.a 2) (hk : 0 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase, ∀ t ∈ times T,
      gamma z.2 ≤ gamma (Z.flow t z).2 → gamma (Z.flow t z).2 ≤ 2 * gamma z.2 →
      f₀ z * logWeight (gamma z.2)^k ≤
        C * wZero a₀ (Z.flow t z).1 * gamma (Z.flow t z).2 ^ (-W.b) *
          logWeight (gamma (Z.flow t z).2)^k := by
  have hbr (x : Space) : 1 ≤ bracket x ∧ ‖x‖ ≤ bracket x ∧ bracket x ≤ 1+‖x‖ := by
    have hs := Real.sq_sqrt (show 0 ≤ 1+‖x‖^2 by positivity)
    have hp := Real.sqrt_nonneg (1+‖x‖^2)
    dsimp [bracket]
    constructor
    · nlinarith [sq_nonneg ‖x‖]
    · constructor <;> nlinarith [norm_nonneg x]
  have hgp (p : Space) : 0 < gamma p := lt_of_lt_of_le zero_lt_one (hbr p).1
  have hl (p : Space) : 0 ≤ logWeight (gamma p) := by
    unfold logWeight
    linarith [Real.log_nonneg (show 1 ≤ gamma p from (hbr p).1)]
  have hweight (x : Space) : spatialWeight W x ≤ wZero a₀ x := by
    have hp : bracket x ^ (-W.a) ≤ bracket x ^ (-a₀) :=
      Real.rpow_le_rpow_of_exponent_le (hbr x).1 (by linarith [le_trans ha (min_le_left _ _)])
    have hlog : logWeight (bracket x) ^ (-W.sigma) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos
      · unfold logWeight; linarith [Real.log_nonneg (hbr x).1]
      · exact neg_nonpos.mpr W.sigma_nonneg
    unfold spatialWeight wZero
    calc
      _ ≤ bracket x ^ (-W.a) * 1 := mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg (hgp x).le _)
      _ ≤ _ := by simpa using hp
  have hdatum (z : Phase) : f₀ z ≤ B * wZero a₀ z.1 * gamma z.2 ^ (-W.b) := by
    calc
      _ ≤ B * spatialWeight W z.1 * momentumWeight W z.2 := (le_abs_self _).trans (hinit z)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hweight z.1) hB)
        (Real.rpow_nonneg (hgp z.2).le _)
  have hT : 0 < H+2 := by linarith [hf.positive_time]
  refine ⟨B*(H+2)^a₀*2^W.b,mul_nonneg (mul_nonneg hB (Real.rpow_nonneg hT.le _)) (Real.rpow_nonneg (by norm_num) _),?_⟩
  intro z t ht hlo hhi
  have hODE (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) t) :
      HasDerivWithinAt (fun r => (Z.flow r z).1) (velocity .relativistic (Z.flow u z).2) (Set.Icc 0 t) u :=
    (Z.position u ⟨hu.1,hu.2.trans_lt ht.2⟩ z).mono (fun v hv => hv.1)
  have hdisp := norm_image_sub_le_of_norm_deriv_le_segment' hODE
    (fun u _ => HFM.F04Velocity.norm_velocity_relativistic_le_one (Z.flow u z).2) t ⟨ht.1,le_rfl⟩
  rw [Z.initial] at hdisp
  have hdist : ‖(Z.flow t z).1-z.1‖ ≤ H := by
    have hh : ‖(Z.flow t z).1-z.1‖ ≤ t := by simpa using hdisp
    exact hh.trans (ht.2.le.trans hTH)
  have hbxy : bracket (Z.flow t z).1 ≤ (H+2)*bracket z.1 := by
    have hn := norm_le_insert' (Z.flow t z).1 z.1
    nlinarith [(hbr (Z.flow t z).1).2.2,(hbr z.1).1,(hbr z.1).2.1, mul_nonneg hH (sub_nonneg.mpr (hbr z.1).1)]
  have hc : 0 < H+2 := by linarith [hf.positive_time]
  have hwb : wZero a₀ z.1 ≤ (H+2)^a₀ * wZero a₀ (Z.flow t z).1 := by
    have hh := Real.rpow_le_rpow_of_nonpos
      (div_pos (show 0 < bracket (Z.flow t z).1 from hgp _) hc)
      ((div_le_iff₀ hc).mpr (by simpa only [mul_comm] using hbxy))
      (show -a₀ ≤ 0 by linarith)
    rw [Real.div_rpow (show 0 ≤ bracket (Z.flow t z).1 from (hgp _).le) hc.le,Real.rpow_neg hc.le,div_inv_eq_mul] at hh
    simpa only [wZero,mul_comm] using hh
  have hm : gamma z.2 ^ (-W.b) ≤ 2^W.b * gamma (Z.flow t z).2 ^ (-W.b) := by
    have hh := Real.rpow_le_rpow_of_nonpos
      (div_pos (hgp (Z.flow t z).2) (by norm_num : (0:ℝ)<2))
      (show gamma (Z.flow t z).2 / 2 ≤ gamma z.2 by linarith)
      (show -W.b ≤ 0 by linarith [W.b_gt])
    rw [Real.div_rpow (hgp _).le (by norm_num : (0:ℝ)≤2),Real.rpow_neg (by norm_num : (0:ℝ)≤2),div_inv_eq_mul] at hh
    simpa only [mul_comm] using hh
  have hlog : logWeight (gamma z.2)^k ≤ logWeight (gamma (Z.flow t z).2)^k := by
    apply Real.rpow_le_rpow (hl z.2) _ hk
    unfold logWeight
    exact add_le_add_right (Real.log_le_log (hgp z.2) hlo) 1
  calc
    _ ≤ (B * wZero a₀ z.1 * gamma z.2 ^ (-W.b)) * logWeight (gamma z.2)^k :=
      mul_le_mul_of_nonneg_right (hdatum z) (Real.rpow_nonneg (hl z.2) _)
    _ ≤ (B * ((H+2)^a₀ * wZero a₀ (Z.flow t z).1) *
        (2^W.b * gamma (Z.flow t z).2 ^ (-W.b))) * logWeight (gamma (Z.flow t z).2)^k := by
      have hw : 0 ≤ wZero a₀ (Z.flow t z).1 := Real.rpow_nonneg (hgp _).le _
      have hm0 := Real.rpow_nonneg (hgp z.2).le (-W.b)
      have hlg0 := Real.rpow_nonneg (hl z.2) k
      have hm1 := Real.rpow_nonneg (hgp (Z.flow t z).2).le (-W.b)
      have ht2 := Real.rpow_nonneg hT.le a₀
      have ht3 := Real.rpow_nonneg (show (0:ℝ) ≤ 2 by norm_num) W.b
      gcongr
    _ = _ := by ring
private theorem selected_occupation {W f₀ T f}
    (hf : LocalClassical W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (z : Phase) (hz : z ∈ selectedLabels Z) :
    ENNReal.ofReal (gamma z.2) ≤
      ∫⁻ t in times T, if gamma z.2 ≤ gamma (Z.flow t z).2 ∧
        gamma (Z.flow t z).2 ≤ 2 * gamma z.2 then
        ENNReal.ofReal ‖electricField f t (Z.flow t z).1‖ else 0 := by
  classical
  obtain ⟨a,b,ha,hab,hb,hband,hwork⟩ := selected_crossing_window hf Z z hz
  have hpos : ContinuousOn (fun t => (Z.flow t z).1) (Set.Icc a b) := by
    intro t ht
    exact ((Z.position t ⟨ha.trans ht.1,ht.2.trans_lt hb⟩ z).mono
      (fun _ h => ha.trans h.1)).continuousWithinAt
  have hE : ContinuousOn (fun t => ‖electricField f t (Z.flow t z).1‖) (Set.Icc a b) := by
    apply ContinuousOn.norm
    exact (hf.field_continuous b ⟨ha.trans hab,hb⟩).comp (continuousOn_id.prodMk hpos)
      (fun t ht => ⟨ha.trans ht.1,ht.2⟩)
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc] at hwork
  calc
    _ ≤ ENNReal.ofReal (∫ t in Set.Icc a b, ‖electricField f t (Z.flow t z).1‖) :=
      ENNReal.ofReal_le_ofReal hwork
    _ = ∫⁻ t in Set.Icc a b, ENNReal.ofReal ‖electricField f t (Z.flow t z).1‖ :=
      ofReal_integral_eq_lintegral_ofReal hE.integrableOn_Icc (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
    _ = ∫⁻ t in Set.Icc a b, if gamma z.2 ≤ gamma (Z.flow t z).2 ∧
        gamma (Z.flow t z).2 ≤ 2 * gamma z.2 then
        ENNReal.ofReal ‖electricField f t (Z.flow t z).1‖ else 0 := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro t ht
      simp only [if_pos (hband t ht)]
    _ ≤ _ := lintegral_mono_set (show Set.Icc a b ⊆ times T from fun t ht => ⟨ha.trans ht.1,ht.2.trans_lt hb⟩)

private theorem joint_flow {d T f₀ f} (Z : Characteristics d T f₀ f) :
    Measurable (fun q : times T × Phase => Z.flow q.1 q.2) := by
  apply measurable_uncurry_of_continuous_of_measurable (u := fun (t : times T) (z : Phase) => Z.flow t z)
  · intro z
    change Continuous ((times T).domRestrict (fun t : ℝ => Z.flow t z))
    apply ContinuousOn.domRestrict
    intro t ht
    exact (((Z.position t ht z).prodMk (Z.momentum t ht z)).continuousWithinAt).mono
      (fun u hu => hu.1)
  · intro t
    exact (Z.flow t).measurable

private theorem joint_field {W f₀ T f} (hf : LocalClassical W .relativistic f₀ T f) :
    Continuous (fun q : times T × Space => electricField f q.1 q.2) := by
  have hlocal : ContinuousOn (fun q : ℝ × Space => electricField f q.1 q.2)
      {q | q.1 ∈ times T} := by
    intro q hq
    let S := (q.1+T)/2
    have hqS : q.1 < S := by dsimp [S]; linarith [hq.2]
    have hST : S < T := by dsimp [S]; linarith [hq.2]
    have hS0 : 0 ≤ S := hq.1.trans hqS.le
    apply ((hf.field_continuous S ⟨hS0,hST⟩) q ⟨hq.1,hqS.le⟩).mono_of_mem_nhdsWithin
    have hn : {r : ℝ × Space | r.1 < S} ∈ nhds q :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds hqS
    exact Filter.mem_of_superset
      (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hn))
      (fun r hr => ⟨hr.1.1,hr.2.le⟩)
  have hc : Continuous (fun q : times T × Space => ((q.1 : ℝ),q.2)) := by fun_prop
  have hh := hlocal.comp hc.continuousOn
    (show Set.MapsTo (fun q : times T × Space => ((q.1 : ℝ),q.2)) Set.univ
      {q : ℝ × Space | q.1 ∈ times T} from fun q _ => q.1.property)
  exact continuousOn_univ.mp hh

attribute [local instance] Measure.Subtype.measureSpace
private theorem occupation_transport {d T f₀ f} (Z : Characteristics d T f₀ f)
    (H : times T × Phase → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ z : Phase, ∫⁻ t : times T, H (t,Z.flow t z)) =
      ∫⁻ t : times T, ∫⁻ z : Phase, H (t,z) := by
  letI : IsFiniteMeasure (volume : Measure (times T)) := ⟨by
    rw [Measure.Subtype.volume_univ (show NullMeasurableSet (times T) from measurableSet_Ico.nullMeasurableSet)]
    simp [times]
    ⟩
  have hm : Measurable (fun q : times T × Phase => H (q.1,Z.flow q.1 q.2)) :=
    hH.comp (measurable_fst.prodMk (joint_flow Z))
  rw [lintegral_lintegral_swap (f := fun (z : Phase) (t : times T) => H (t,Z.flow t z)) (show AEMeasurable _ _ from (hm.comp measurable_swap).aemeasurable)]
  apply lintegral_congr
  intro t
  exact ((Z.preserve t t.property).lintegral_comp_emb (Z.flow t).measurableEmbedding (fun z => H (t,z)))

private theorem lemma42_finite_speed {T f₀ f} (Z : Characteristics .relativistic T f₀ f)
    (t : ℝ) (ht : t ∈ times T) (z : Phase) : ‖(Z.flow t z).1-z.1‖ ≤ T := by
  have hODE (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) t) :
      HasDerivWithinAt (fun r => (Z.flow r z).1) (velocity .relativistic (Z.flow u z).2) (Set.Icc 0 t) u :=
    (Z.position u ⟨hu.1,hu.2.trans_lt ht.2⟩ z).mono (fun v hv => hv.1)
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' hODE
    (fun u _ => HFM.F04Velocity.norm_velocity_relativistic_le_one (Z.flow u z).2) t ⟨ht.1,le_rfl⟩
  rw [Z.initial] at hh
  have hd : ‖(Z.flow t z).1-z.1‖ ≤ t := by simpa using hh
  exact hd.trans ht.2.le


theorem initial_band_weight_value {W f₀ T f} (h₀ : InitialData W f₀)
    (hf : LocalClassical W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (a₀ k B H : ℝ) (hB : 0 ≤ B) (hH : 0 ≤ H) (hTH : T ≤ H)
    (hinit : ∀ z, |f₀ z| ≤ B*spatialWeight W z.1*momentumWeight W z.2)
    (ha₀ : 1 < a₀) (ha : a₀ ≤ min W.a 2) (hk : 0 ≤ k) :
    ∀ z : Phase, ∀ t ∈ times T,
      gamma z.2 ≤ gamma (Z.flow t z).2 → gamma (Z.flow t z).2 ≤ 2 * gamma z.2 →
      f₀ z * logWeight (gamma z.2)^k ≤
        (B*(H+2)^a₀*2^W.b) * wZero a₀ (Z.flow t z).1 * gamma (Z.flow t z).2 ^ (-W.b) *
          logWeight (gamma (Z.flow t z).2)^k := by
  have hbr (x : Space) : 1 ≤ bracket x ∧ ‖x‖ ≤ bracket x ∧ bracket x ≤ 1+‖x‖ := by
    have hs := Real.sq_sqrt (show 0 ≤ 1+‖x‖^2 by positivity)
    have hp := Real.sqrt_nonneg (1+‖x‖^2)
    dsimp [bracket]
    constructor
    · nlinarith [sq_nonneg ‖x‖]
    · constructor <;> nlinarith [norm_nonneg x]
  have hgp (p : Space) : 0 < gamma p := lt_of_lt_of_le zero_lt_one (hbr p).1
  have hl (p : Space) : 0 ≤ logWeight (gamma p) := by
    unfold logWeight
    linarith [Real.log_nonneg (show 1 ≤ gamma p from (hbr p).1)]
  have hweight (x : Space) : spatialWeight W x ≤ wZero a₀ x := by
    have hp : bracket x ^ (-W.a) ≤ bracket x ^ (-a₀) :=
      Real.rpow_le_rpow_of_exponent_le (hbr x).1 (by linarith [le_trans ha (min_le_left _ _)])
    have hlog : logWeight (bracket x) ^ (-W.sigma) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos
      · unfold logWeight; linarith [Real.log_nonneg (hbr x).1]
      · exact neg_nonpos.mpr W.sigma_nonneg
    unfold spatialWeight wZero
    calc
      _ ≤ bracket x ^ (-W.a) * 1 := mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg (hgp x).le _)
      _ ≤ _ := by simpa using hp
  have hdatum (z : Phase) : f₀ z ≤ B * wZero a₀ z.1 * gamma z.2 ^ (-W.b) := by
    calc
      _ ≤ B * spatialWeight W z.1 * momentumWeight W z.2 := (le_abs_self _).trans (hinit z)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hweight z.1) hB)
        (Real.rpow_nonneg (hgp z.2).le _)
  have hT : 0 < H+2 := by linarith [hf.positive_time]
  intro z t ht hlo hhi
  have hODE (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) t) :
      HasDerivWithinAt (fun r => (Z.flow r z).1) (velocity .relativistic (Z.flow u z).2) (Set.Icc 0 t) u :=
    (Z.position u ⟨hu.1,hu.2.trans_lt ht.2⟩ z).mono (fun v hv => hv.1)
  have hdisp := norm_image_sub_le_of_norm_deriv_le_segment' hODE
    (fun u _ => HFM.F04Velocity.norm_velocity_relativistic_le_one (Z.flow u z).2) t ⟨ht.1,le_rfl⟩
  rw [Z.initial] at hdisp
  have hdist : ‖(Z.flow t z).1-z.1‖ ≤ H := by
    have hh : ‖(Z.flow t z).1-z.1‖ ≤ t := by simpa using hdisp
    exact hh.trans (ht.2.le.trans hTH)
  have hbxy : bracket (Z.flow t z).1 ≤ (H+2)*bracket z.1 := by
    have hn := norm_le_insert' (Z.flow t z).1 z.1
    nlinarith [(hbr (Z.flow t z).1).2.2,(hbr z.1).1,(hbr z.1).2.1, mul_nonneg hH (sub_nonneg.mpr (hbr z.1).1)]
  have hc : 0 < H+2 := by linarith [hf.positive_time]
  have hwb : wZero a₀ z.1 ≤ (H+2)^a₀ * wZero a₀ (Z.flow t z).1 := by
    have hh := Real.rpow_le_rpow_of_nonpos
      (div_pos (show 0 < bracket (Z.flow t z).1 from hgp _) hc)
      ((div_le_iff₀ hc).mpr (by simpa only [mul_comm] using hbxy))
      (show -a₀ ≤ 0 by linarith)
    rw [Real.div_rpow (show 0 ≤ bracket (Z.flow t z).1 from (hgp _).le) hc.le,Real.rpow_neg hc.le,div_inv_eq_mul] at hh
    simpa only [wZero,mul_comm] using hh
  have hm : gamma z.2 ^ (-W.b) ≤ 2^W.b * gamma (Z.flow t z).2 ^ (-W.b) := by
    have hh := Real.rpow_le_rpow_of_nonpos
      (div_pos (hgp (Z.flow t z).2) (by norm_num : (0:ℝ)<2))
      (show gamma (Z.flow t z).2 / 2 ≤ gamma z.2 by linarith)
      (show -W.b ≤ 0 by linarith [W.b_gt])
    rw [Real.div_rpow (hgp _).le (by norm_num : (0:ℝ)≤2),Real.rpow_neg (by norm_num : (0:ℝ)≤2),div_inv_eq_mul] at hh
    simpa only [mul_comm] using hh
  have hlog : logWeight (gamma z.2)^k ≤ logWeight (gamma (Z.flow t z).2)^k := by
    apply Real.rpow_le_rpow (hl z.2) _ hk
    unfold logWeight
    exact add_le_add_right (Real.log_le_log (hgp z.2) hlo) 1
  calc
    _ ≤ (B * wZero a₀ z.1 * gamma z.2 ^ (-W.b)) * logWeight (gamma z.2)^k :=
      mul_le_mul_of_nonneg_right (hdatum z) (Real.rpow_nonneg (hl z.2) _)
    _ ≤ (B * ((H+2)^a₀ * wZero a₀ (Z.flow t z).1) *
        (2^W.b * gamma (Z.flow t z).2 ^ (-W.b))) * logWeight (gamma (Z.flow t z).2)^k := by
      have hw : 0 ≤ wZero a₀ (Z.flow t z).1 := Real.rpow_nonneg (hgp _).le _
      have hm0 := Real.rpow_nonneg (hgp z.2).le (-W.b)
      have hlg0 := Real.rpow_nonneg (hl z.2) k
      have hm1 := Real.rpow_nonneg (hgp (Z.flow t z).2).le (-W.b)
      have ht2 := Real.rpow_nonneg hT.le a₀
      have ht3 := Real.rpow_nonneg (show (0:ℝ) ≤ 2 by norm_num) W.b
      gcongr
    _ = _ := by ring
theorem selected_dominated_work_value {W f₀ T f} (h₀ : InitialData W f₀)
    (hf : LocalClassical W .relativistic f₀ T f) (Z : Characteristics .relativistic T f₀ f)
    (a₀ R k B H : ℝ) (hB : 0 ≤ B) (hH : 0 ≤ H) (hTH : T ≤ H)
    (hinit : ∀ z, |f₀ z| ≤ B*spatialWeight W z.1*momentumWeight W z.2) (ha₀ : 1 < a₀) (ha : a₀ ≤ min W.a 2) (hk : 0 ≤ k) :
    ∀ c z, z ∈ selectedLabels Z → ‖z.1-c‖ < R →
      ENNReal.ofReal (f₀ z * gamma z.2 * logWeight (gamma z.2)^k) ≤
        ENNReal.ofReal (B*(H+2)^a₀*2^W.b) * ∫⁻ t : times T,
          if ‖(Z.flow t z).1-c‖ < R+T then
            ENNReal.ofReal (wZero a₀ (Z.flow t z).1) *
            ENNReal.ofReal (gamma (Z.flow t z).2 ^ (-W.b)) *
            ENNReal.ofReal (logWeight (gamma (Z.flow t z).2)^k) *
            ENNReal.ofReal ‖electricField f t (Z.flow t z).1‖ else 0 := by
  classical
  let C := B*(H+2)^a₀*2^W.b
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound := initial_band_weight_value h₀ hf Z a₀ k B H hB hH hTH hinit ha₀ ha hk
  intro c z hz hball
  have hgp (p : Space) : 0 < gamma p := by unfold gamma bracket; positivity
  have hlog (p : Space) : 0 ≤ logWeight (gamma p)^k := by
    apply Real.rpow_nonneg
    unfold logWeight
    have hg : 1 ≤ gamma p := by
      unfold gamma bracket
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith [sq_nonneg ‖p‖]
    linarith [Real.log_nonneg hg]
  let A := ENNReal.ofReal (f₀ z * logWeight (gamma z.2)^k)
  have hA : 0 ≤ f₀ z * logWeight (gamma z.2)^k := mul_nonneg (h₀.2.1 z) (hlog _)
  have hoc := selected_occupation hf Z z hz
  rw [← lintegral_subtype_comap (μ := volume) (show MeasurableSet (times T) from measurableSet_Ico)] at hoc
  calc
    _ = A * ENNReal.ofReal (gamma z.2) := by
      rw [← ENNReal.ofReal_mul hA]
      congr 1
      ring
    _ ≤ A * ∫⁻ t : times T, if gamma z.2 ≤ gamma (Z.flow t z).2 ∧
        gamma (Z.flow t z).2 ≤ 2 * gamma z.2 then
        ENNReal.ofReal ‖electricField f t (Z.flow t z).1‖ else 0 := by
      apply mul_le_mul_right
      exact hoc
    _ = ∫⁻ t : times T, A * (if gamma z.2 ≤ gamma (Z.flow t z).2 ∧
        gamma (Z.flow t z).2 ≤ 2 * gamma z.2 then
        ENNReal.ofReal ‖electricField f t (Z.flow t z).1‖ else 0) :=
      (lintegral_const_mul' A _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ t : times T, ENNReal.ofReal (B*(H+2)^a₀*2^W.b) *
          (if ‖(Z.flow t z).1-c‖ < R+T then
            ENNReal.ofReal (wZero a₀ (Z.flow t z).1) *
            ENNReal.ofReal (gamma (Z.flow t z).2 ^ (-W.b)) *
            ENNReal.ofReal (logWeight (gamma (Z.flow t z).2)^k) *
            ENNReal.ofReal ‖electricField f t (Z.flow t z).1‖ else 0) := by
      apply lintegral_mono
      intro t
      dsimp only
      split_ifs with hband hb
      · have hw : 0 ≤ wZero a₀ (Z.flow t z).1 := Real.rpow_nonneg (hgp _).le _
        have hm : 0 ≤ gamma (Z.flow t z).2 ^ (-W.b) := Real.rpow_nonneg (hgp _).le _
        have hh := ENNReal.ofReal_le_ofReal (hbound z t t.property hband.1 hband.2)
        rw [ENNReal.ofReal_mul' (hlog (Z.flow t z).2),ENNReal.ofReal_mul' hm,ENNReal.ofReal_mul hC] at hh
        exact (mul_le_mul_left hh (ENNReal.ofReal ‖electricField f t (Z.flow t z).1‖)).trans_eq (by dsimp [C]; simp only [mul_assoc])
      · exfalso
        have hd : ‖(Z.flow t z).1-c‖ ≤ ‖(Z.flow t z).1-z.1‖ + ‖z.1-c‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le ((Z.flow t z).1-z.1) (z.1-c)
        have hfsp := lemma42_finite_speed Z t t.property z
        exact hb (by linarith)
      · simp
      · simp
    _ = _ := lintegral_const_mul' (ENNReal.ofReal C) _ ENNReal.ofReal_ne_top


private theorem center_weight (a₀ D : ℝ) (ha : 0 ≤ a₀) (hD : 0 ≤ D)
    (c x : Space) (hx : ‖x-c‖ < D) :
    wZero a₀ x ≤ (D+2)^a₀ * wZero a₀ c := by
  have hbr (y : Space) : 1 ≤ bracket y ∧ ‖y‖ ≤ bracket y ∧ bracket y ≤ 1+‖y‖ := by
    have hs := Real.sq_sqrt (show 0 ≤ 1+‖y‖^2 by positivity)
    have hp := Real.sqrt_nonneg (1+‖y‖^2)
    dsimp [bracket]
    constructor
    · nlinarith [sq_nonneg ‖y‖]
    · constructor <;> nlinarith [norm_nonneg y]
  have hpos (y : Space) : 0 < bracket y := lt_of_lt_of_le zero_lt_one (hbr y).1
  have hb : bracket c ≤ (D+2)*bracket x := by
    have hn := norm_le_insert' c x
    rw [norm_sub_rev c x] at hn
    nlinarith [(hbr c).2.2,(hbr x).1,(hbr x).2.1,mul_nonneg hD (sub_nonneg.mpr (hbr x).1)]
  have hc : 0 < D+2 := by linarith
  have hh := Real.rpow_le_rpow_of_nonpos (div_pos (hpos c) hc)
    ((div_le_iff₀ hc).mpr (by simpa only [mul_comm] using hb)) (neg_nonpos.mpr ha)
  rw [Real.div_rpow (hpos c).le hc.le,Real.rpow_neg hc.le,div_inv_eq_mul] at hh
  simpa only [wZero,mul_comm] using hh

private def workMajorant (W : Weights) (f : Distribution) (T a₀ R k : ℝ) (c : Space)
    (q : times T × Phase) : ℝ≥0∞ :=
  if ‖q.2.1-c‖ < R+T then
    ENNReal.ofReal (wZero a₀ q.2.1) * ENNReal.ofReal (gamma q.2.2 ^ (-W.b)) *
      ENNReal.ofReal (logWeight (gamma q.2.2)^k) * ENNReal.ofReal ‖electricField f q.1 q.2.1‖
  else 0

private theorem workMajorant_measurable {W f₀ T f}
    (hf : LocalClassical W .relativistic f₀ T f) (a₀ R k : ℝ) (c : Space) :
    Measurable (workMajorant W f T a₀ R k c) := by
  have he : Measurable (fun q : times T × Phase => electricField f q.1 q.2.1) :=
    (joint_field hf).measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  unfold workMajorant
  refine Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) ?_ measurable_const
  unfold wZero gamma bracket logWeight
  fun_prop

theorem work_integral_bound_value (W : Weights) (B H a₀ R k : ℝ)
    (hB0 : 0 ≤ B) (hH : 0 ≤ H) (ha₀ : 1 < a₀) (ha : a₀ ≤ min W.a 2) (hR : 0 < R) (hk : 0 ≤ k) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution), T ≤ H →
      InitialData W f₀ → LocalClassical W .relativistic f₀ T f →
      (∀ z, |f₀ z| ≤ B*spatialWeight W z.1*momentumWeight W z.2) →
      ∀ Z : Characteristics .relativistic T f₀ f, ∀ c : Space,
      (∫⁻ t : times T, ∫⁻ z : Phase, workMajorant W f T a₀ (R+(H-T)) k c (t,z)) ≤
        ENNReal.ofReal (K * wZero a₀ c) := by
  let D := R+H
  have hD : 0 < D := add_pos_of_pos_of_nonneg hR hH
  obtain ⟨F,hF,hfield⟩ := local_field_value_uniform W B H D hB0 hH hD
  let m : Space → ℝ := fun p => gamma p ^ (-W.b) * logWeight (gamma p)^k
  have hgp (p : Space) : 0 < gamma p := by unfold gamma bracket; positivity
  have hlog (p : Space) : 0 ≤ logWeight (gamma p)^k := by
    apply Real.rpow_nonneg
    unfold logWeight
    have hg : 1 ≤ gamma p := by
      unfold gamma bracket
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith [sq_nonneg ‖p‖]
    linarith [Real.log_nonneg hg]
  have hm0 (p : Space) : 0 ≤ m p := mul_nonneg (Real.rpow_nonneg (hgp p).le _) (hlog p)
  have hmint : Integrable m := HFM.Static.polynomial_log_tail_integrable W.b k W.b_gt hk
  let M := ∫ p : Space, m p
  have hM : 0 ≤ M := integral_nonneg hm0
  have hmeq : (∫⁻ p : Space, ENNReal.ofReal (gamma p ^ (-W.b)) * ENNReal.ofReal (logWeight (gamma p)^k)) = ENNReal.ofReal M := by
    rw [ofReal_integral_eq_lintegral_ofReal hmint (Filter.Eventually.of_forall hm0)]
    apply lintegral_congr
    intro p
    exact (ENNReal.ofReal_mul (Real.rpow_nonneg (hgp p).le _)).symm
  have hmm : AEMeasurable (fun p : Space => ENNReal.ofReal (gamma p ^ (-W.b)) * ENNReal.ofReal (logWeight (gamma p)^k)) volume := by
    convert hmint.aestronglyMeasurable.aemeasurable.ennreal_ofReal using 1
    funext p
    exact (ENNReal.ofReal_mul (Real.rpow_nonneg (hgp p).le _)).symm
  let A := (D+2)^a₀
  have hA : 0 ≤ A := Real.rpow_nonneg (by dsimp [D]; positivity) _
  refine ⟨A*F*M*H,mul_nonneg (mul_nonneg (mul_nonneg hA hF) hM) hH,?_⟩
  intro f₀ T f hTH h₀ hf hdata Z c
  have hw : 0 ≤ wZero a₀ c := Real.rpow_nonneg (show 0 ≤ bracket c by unfold bracket; positivity) _
  have htbound (t : times T) :
      (∫⁻ z : Phase, workMajorant W f T a₀ (R+(H-T)) k c (t,z)) ≤
        ENNReal.ofReal (A * wZero a₀ c) * ENNReal.ofReal F * ENNReal.ofReal M := by
    let g : Space → ℝ≥0∞ := (Metric.ball c D).indicator (fun x => ENNReal.ofReal ‖electricField f t x‖)
    have hgm : Measurable g := by
      apply Measurable.indicator _ measurableSet_ball
      exact (((joint_field hf).comp (continuous_const.prodMk continuous_id)).norm.measurable).ennreal_ofReal
    calc
      _ ≤ ∫⁻ z : Phase, ENNReal.ofReal (A*wZero a₀ c) * (g z.1 *
        (ENNReal.ofReal (gamma z.2 ^ (-W.b)) * ENNReal.ofReal (logWeight (gamma z.2)^k))) := by
        apply lintegral_mono
        intro z
        dsimp [workMajorant]
        have hradeq : R + (H - T) + T = D := by dsimp [D]; ring
        split_ifs with hz
        · have hcw := ENNReal.ofReal_le_ofReal (center_weight a₀ D (by linarith) hD.le c z.1 (by simpa only [hradeq] using hz))
          have hg : g z.1 = ENNReal.ofReal ‖electricField f t z.1‖ := by
            have hzD : ‖z.1-c‖ < D := by simpa only [hradeq] using hz
            simp [g,Metric.mem_ball,dist_eq_norm,hzD]
          rw [hg]
          calc
            _ ≤ ENNReal.ofReal (A*wZero a₀ c) * ENNReal.ofReal (gamma z.2 ^ (-W.b)) *
              ENNReal.ofReal (logWeight (gamma z.2)^k) * ENNReal.ofReal ‖electricField f t z.1‖ := by gcongr
            _ = _ := by ac_rfl
        · exact zero_le
      _ = ENNReal.ofReal (A*wZero a₀ c) * ((∫⁻ x : Space, g x) * ENNReal.ofReal M) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,Measure.volume_eq_prod,
          lintegral_prod_mul hgm.aemeasurable hmm,hmeq]
      _ ≤ _ := by
        have hgint : (∫⁻ x : Space, g x) ≤ ENNReal.ofReal F := by
          simpa only [g,lintegral_indicator measurableSet_ball] using hfield f₀ T f hTH h₀ hf hdata t t.property c
        calc
          _ ≤ ENNReal.ofReal (A*wZero a₀ c) * (ENNReal.ofReal F * ENNReal.ofReal M) := by gcongr
          _ = _ := by ac_rfl
  have hvol : (volume (Set.univ : Set (times T))) = ENNReal.ofReal T := by
    rw [Measure.Subtype.volume_univ (show NullMeasurableSet (times T) from measurableSet_Ico.nullMeasurableSet)]
    simp [times]
  calc
    _ ≤ ∫⁻ _t : times T, ENNReal.ofReal (A*wZero a₀ c) * ENNReal.ofReal F * ENNReal.ofReal M := lintegral_mono htbound
    _ ≤ ENNReal.ofReal (A * wZero a₀ c) * ENNReal.ofReal F * ENNReal.ofReal M * ENNReal.ofReal H := by
      rw [lintegral_const,hvol]
      gcongr
    _ = _ := by
      simp only [ENNReal.ofReal_mul hA,ENNReal.ofReal_mul (mul_nonneg hA hF),
        ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hA hF) hM),
        ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg hA hF) hM) hH)]
      ac_rfl

theorem selected_local_moment_value_uniform (W : Weights) (B H a₀ R k : ℝ)
    (hB : 0 ≤ B) (hH : 0 ≤ H) (ha₀ : 1 < a₀) (ha : a₀ ≤ min W.a 2)
    (hR : 0 < R) (hk : 0 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution),
      T ≤ H → InitialData W f₀ → LocalClassical W .relativistic f₀ T f →
      (∀ z, |f₀ z| ≤ B*spatialWeight W z.1*momentumWeight W z.2) →
      ∀ Z : Characteristics .relativistic T f₀ f, ∀ c : Space,
      ∫⁻ z in selectedLabels Z ∩ {z | ‖z.1-c‖ < R},
        ENNReal.ofReal (f₀ z * gamma z.2 * logWeight (gamma z.2)^k)
          ≤ ENNReal.ofReal (C * wZero a₀ c) := by

  classical
  obtain ⟨K,hK,hwork⟩ := work_integral_bound_value W B H a₀ R k hB hH ha₀ ha hR hk
  let C := B*(H+2)^a₀*2^W.b
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C*K,mul_nonneg hC hK,?_⟩
  intro f₀ T f hTH h₀ hf hdata Z
  letI : IsFiniteMeasure (volume : Measure (times T)) := ⟨by
    rw [Measure.Subtype.volume_univ (show NullMeasurableSet (times T) from measurableSet_Ico.nullMeasurableSet)]
    simp [times]
    ⟩
  have hdom := selected_dominated_work_value h₀ hf Z a₀ (R+(H-T)) k B H hB hH hTH hdata ha₀ ha hk
  intro c
  let J := workMajorant W f T a₀ (R+(H-T)) k c
  have hH : Measurable J := workMajorant_measurable hf a₀ (R+(H-T)) k c
  have hm : Measurable (fun q : times T × Phase => J (q.1,Z.flow q.1 q.2)) :=
    hH.comp (measurable_fst.prodMk (joint_flow Z))
  have hinner : Measurable (fun z : Phase => ∫⁻ t : times T, J (t,Z.flow t z)) :=
    (hm.comp measurable_swap).lintegral_prod_right'
  calc
    _ ≤ ∫⁻ z in selectedLabels Z ∩ {z | ‖z.1-c‖ < R},
      ENNReal.ofReal C * ∫⁻ t : times T, J (t,Z.flow t z) := by
      apply setLIntegral_mono (measurable_const.mul hinner)
      intro z hz
      exact hdom c z hz.1 (by have hz2 : ‖z.1-c‖ < R := hz.2; linarith)
    _ = ENNReal.ofReal C * ∫⁻ z in selectedLabels Z ∩ {z | ‖z.1-c‖ < R},
      ∫⁻ t : times T, J (t,Z.flow t z) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C * ∫⁻ z : Phase, ∫⁻ t : times T, J (t,Z.flow t z) := by
      apply mul_le_mul_right
      exact lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal C * ∫⁻ t : times T, ∫⁻ z : Phase, J (t,z) := by
      rw [occupation_transport Z J hH]
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (K*wZero a₀ c) := by
      apply mul_le_mul_right
      exact hwork f₀ T f hTH h₀ hf hdata Z c
    _ = _ := by
      rw [← ENNReal.ofReal_mul hC]
      congr 1
      ring

open HFM.Evolution.Remaining HFM.Evolution.Prop48Scratch HFM.Evolution.Complete53
theorem initial_truncated_logMoment_value_uniform
    (W : Weights) (B H s : ℝ) (hB : 0 ≤ B) (hH : 0 ≤ H) (hs : 3 < s) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution),
      T ≤ H → InitialData W f₀ → LocalClassical W .relativistic f₀ T f →
      (∀ z, |f₀ z| ≤ B*spatialWeight W z.1*momentumWeight W z.2) →
      ∀ Z : Characteristics .relativistic T f₀ f, ∀ N : ℝ, ∀ c : Space,
      logMoment (truncated Z N) s 0 c ≤ ENNReal.ofReal C := by
  let a := (1+min W.a 2)/2
  have hamin : 1 < min W.a 2 := lt_min W.a_gt (by norm_num)
  have ha : 1 < a := by dsimp [a]; linarith
  have ha' : a ≤ min W.a 2 := by dsimp [a]; linarith
  obtain ⟨C,hC,hlocal⟩ := selected_local_moment_value_uniform W B H a 1 2 hB hH ha ha' (by norm_num) (by norm_num)
  let J := ∫ y : Space,omega s 0 y
  have hJ : 0 ≤ J := integral_nonneg (fun y => Remaining.Complete52.omega_nonneg s 0 y)
  have heJ : (∫⁻ y : Space,ENNReal.ofReal (omega s 0 y)) = ENNReal.ofReal J :=
    (ofReal_integral_eq_lintegral_ofReal (omega_integrable s hs 0)
      (Eventually.of_forall (fun y => Remaining.Complete52.omega_nonneg s 0 y))).symm
  let K := ENNReal.ofReal ((3:ℝ)^s)*ENNReal.ofReal C*ENNReal.ofReal J /
    volume (Metric.ball (0:Space) 1)
  have hv0 : volume (Metric.ball (0:Space) 1) ≠ 0 := (Metric.measure_ball_pos volume 0 (by norm_num)).ne'
  have hK : K ≠ ∞ := ENNReal.div_ne_top (by finiteness) hv0
  refine ⟨K.toReal,ENNReal.toReal_nonneg,?_⟩
  intro f₀ T f hTH h₀ hf hdata Z
  let m := (selectedLabels Z).indicator
    (fun z : Phase => ENNReal.ofReal (f₀ z*gamma z.2*logWeight (gamma z.2)^2))
  have hm : Measurable m := by
    apply Measurable.indicator _ (selected_measurable Z)
    apply ENNReal.measurable_ofReal.comp
    have hγ : Continuous (fun z : Phase => gamma z.2) := by unfold gamma bracket; fun_prop
    have hL := hγ.log (fun z => by unfold gamma bracket; positivity)
    exact ((h₀.1.continuous.mul hγ).mul ((continuous_const.add hL).pow 2)).measurable
  have hloc : ∀ y : Space,(∫⁻ z in {z : Phase | ‖z.1-y‖ < 1},m z) ≤ ENNReal.ofReal C := by
    intro y
    have hh := hlocal f₀ T f hTH h₀ hf hdata Z y
    simp only [Real.rpow_two] at hh
    have hw : wZero a y ≤ 1 := by
      have hb : 1 ≤ bracket y := by
        unfold bracket
        have hsqrt := Real.sq_sqrt (show 0 ≤ 1+‖y‖^2 by positivity)
        nlinarith [sq_nonneg ‖y‖,Real.sqrt_nonneg (1+‖y‖^2)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hb (by linarith)
    have he : (∫⁻ z in {z : Phase | ‖z.1-y‖ < 1},m z) =
        ∫⁻ z in selectedLabels Z ∩ {z : Phase | ‖z.1-y‖ < 1},
          ENNReal.ofReal (f₀ z*gamma z.2*logWeight (gamma z.2)^2) := by
      dsimp only [m]
      rw [lintegral_indicator (selected_measurable Z),Measure.restrict_restrict (selected_measurable Z)]
    rw [he]
    exact hh.trans (ENNReal.ofReal_le_ofReal (by nlinarith))

  intro N c
  rw [ENNReal.ofReal_toReal hK]
  have havg := weighted_local_mass_averaging m hm (ENNReal.ofReal C) hloc s (by linarith) c
  have hec : (∫⁻ y : Space,ENNReal.ofReal (omega s c y)) = ENNReal.ofReal J := by
    have hh := (measurePreserving_sub_right (volume : Measure Space) c).lintegral_comp_emb
      (MeasurableEquiv.subRight c).measurableEmbedding
      (fun y : Space => ENNReal.ofReal (bracket y^(-s)))
    have heJ' : (∫⁻ y : Space,ENNReal.ofReal (bracket y^(-s))) = ENNReal.ofReal J := by
      simpa only [omega,sub_zero,bracket] using heJ
    calc
      _ = ∫⁻ y : Space,ENNReal.ofReal (bracket y^(-s)) := by
        simpa only [omega,bracket,sub_eq_add_neg] using hh
      _ = _ := heJ' 
  rw [hec] at havg
  have hweighted : (∫⁻ z : Phase,ENNReal.ofReal (omega s c z.1)*m z) ≤ K := by
    apply (ENNReal.le_div_iff_mul_le (Or.inl hv0) (Or.inl measure_ball_lt_top.ne)).mpr
    simpa only [mul_comm] using havg
  apply le_trans _ hweighted
  apply lintegral_mono
  intro z
  have hinv : (Z.flow 0).symm z = z := by
    simpa only [Z.initial] using (Z.flow 0).apply_symm_apply z
  change ENNReal.ofReal (phi (gamma z.2)*omega s c z.1*truncated Z N 0 z) ≤
    ENNReal.ofReal (omega s c z.1)*m z
  unfold truncated population
  rw [hinv]
  by_cases hz : z ∈ selectedLabels Z
  · dsimp only [m]
    rw [Set.indicator_of_mem hz]
    by_cases hN : gamma z.2 ≤ N
    · rw [Set.indicator_of_mem (show z ∈ selectedLabels Z ∩ {z | gamma z.2 ≤ N} from ⟨hz,hN⟩)]
      rw [← ENNReal.ofReal_mul (Remaining.Complete52.omega_nonneg s c z.1)]
      apply le_of_eq
      congr 1
      unfold phi
      ring
    · rw [Set.indicator_of_notMem (show z ∉ selectedLabels Z ∩ {z | gamma z.2 ≤ N} from by simp [hN])]
      simp only [mul_zero,ENNReal.ofReal_zero]
      exact zero_le
  · have hn : z ∉ selectedLabels Z ∩ {z | gamma z.2 ≤ N} := fun h => hz h.1
    simp only [Set.indicator_of_notMem hn,mul_zero,ENNReal.ofReal_zero]
    exact zero_le


theorem initial_corrected_moment_value_uniform
    (W : Weights) (χ : Cutoff) (s B H : ℝ) (hs : 3 < s) (hB : 0 ≤ B) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution),
        T ≤ H → InitialData W f₀ → LocalClassical W .relativistic f₀ T f →
        (∀ z, |f₀ z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
        ∀ Z : Characteristics .relativistic T f₀ f, ∀ N : ℝ, ∀ c : Space,
          correctedMoment χ (truncated Z N) s 0 c ≤ ENNReal.ofReal C := by

  obtain ⟨D,hD,hd⟩ := initial_truncated_density_value_uniform W B hB
  obtain ⟨V,hV,hpot⟩ := cutoff_potential_uniform_bound χ
    (fun _ : Space => ENNReal.ofReal D) D hD (fun _ => le_rfl)
  obtain ⟨Y,hY,hy⟩ := initial_truncated_logMoment_value_uniform W B H s hB hH hs
  let B : ℝ≥0∞ := (1+(2:ℝ≥0∞)⁻¹*ENNReal.ofReal V*3)*ENNReal.ofReal Y
  have hB : B ≠ ∞ := by dsimp [B]; finiteness
  refine ⟨B.toReal,ENNReal.toReal_nonneg,?_⟩
  intro f₀ T f hTH h₀ hf hdata Z N c
  have hg : ∀ z : Phase,0 ≤ truncated Z N 0 z := by
    intro z
    exact Set.indicator_nonneg (fun q _ => h₀.2.1 q) _
  have hp : ∀ x,selfPotential χ (truncated Z N) 0 x ≤ ENNReal.ofReal V := by
    intro x
    apply le_trans _ (hpot x)
    apply lintegral_mono
    intro y
    exact mul_le_mul le_rfl (hd f₀ T f h₀.2.1 hdata Z N y) zero_le zero_le
  calc
    _ ≤ (1+(2:ℝ≥0∞)⁻¹*ENNReal.ofReal V*3)*logMoment (truncated Z N) s 0 c :=
      correctedMoment_le_scaled_logMoment χ (truncated Z N) s 0 c V hV hg hp
    _ ≤ B := mul_le_mul le_rfl (hy f₀ T f hTH h₀ hf hdata Z N c) zero_le zero_le
    _ = ENNReal.ofReal B.toReal := (ENNReal.ofReal_toReal hB).symm


end HFM.Evolution.RevisedUniform
