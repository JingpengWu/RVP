import HFM.Framework.Main
import HFM.Revised.CoulombPotential

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
open scoped Topology
namespace HFM.Evolution.Remaining.NRAssembly.Active64

theorem spatial_weight_le_one_revised (W : Weights) (x : Space) : spatialWeight W x ≤ 1 := by
  have hb : 1 ≤ bracket x := by
    unfold bracket
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg ‖x‖]
  have hl : 1 ≤ logWeight (bracket x) := by
    dsimp [logWeight]
    linarith [Real.log_nonneg hb]
  exact mul_le_one₀ (Real.rpow_le_one_of_one_le_of_nonpos hb (by linarith [W.a_gt]))
    (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr W.sigma_nonneg))

theorem core_mass_finite_revised (W : Weights) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀) (B R : ℝ) (hB : 0 ≤ B)
    (he : ∀ z, |f₀ z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) :
    (2 * ∫⁻ z in {z : Phase | ‖z.1‖ ≤ R}, ENNReal.ofReal (f₀ z)) < ⊤ := by
  have hx : Integrable ((Metric.closedBall (0 : Space) R).indicator (fun _ => B)) := by
    apply (integrable_indicator_iff measurableSet_closedBall).2
    exact continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hp : Integrable (momentumWeight W) := by
    change Integrable (fun p : Space => gamma p ^ (-W.b))
    simpa [HFM.Static.L, momentumWeight, HFM.Static.γ] using
      HFM.Static.polynomial_log_tail_integrable W.b 0 W.b_gt (by norm_num)
  have hbound (z : Phase) : f₀ z ≤ B*momentumWeight W z.2 := by
    have hw := spatial_weight_le_one_revised W z.1
    have hm : 0 ≤ momentumWeight W z.2 := by exact Real.rpow_nonneg (by unfold gamma bracket; positivity) _
    exact ((le_abs_self _).trans (he z)).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hB hw) hm)
  let K := {z : Phase | ‖z.1‖ ≤ R}
  have hK : MeasurableSet K := (isClosed_le continuous_fst.norm continuous_const).measurableSet
  have hi : Integrable (K.indicator f₀) := by
    apply (hx.mul_prod hp).mono' ((h₀.1.continuous.measurable.indicator hK).aestronglyMeasurable)
    filter_upwards [] with z
    by_cases hz : z ∈ K
    · have hxz : z.1 ∈ Metric.closedBall (0 : Space) R := by simpa [K,Metric.mem_closedBall,dist_zero_right] using hz
      simp only [Set.indicator_of_mem hz,Set.indicator_of_mem hxz,Real.norm_eq_abs,abs_of_nonneg (h₀.2.1 z)]
      exact hbound z
    · have hxz : z.1 ∉ Metric.closedBall (0 : Space) R := by simpa [K,Metric.mem_closedBall,dist_zero_right] using hz
      simp [Set.indicator_of_notMem hz,Set.indicator_of_notMem hxz]
  have hfin : (∫⁻ z, ENNReal.ofReal (K.indicator f₀ z)) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun z => Set.indicator_nonneg (fun z _ => h₀.2.1 z) z))).1 hi.hasFiniteIntegral
  have heq : (∫⁻ z, ENNReal.ofReal (K.indicator f₀ z)) = ∫⁻ z in K, ENNReal.ofReal (f₀ z) := by
    rw [← lintegral_indicator hK]
    congr 1
    funext z
    by_cases hz : z ∈ K <;> simp [hz]
  rw [heq] at hfin
  exact ENNReal.mul_lt_top (by norm_num) hfin

theorem inactive_increment_revised {T f₀ f}
    (Z : Characteristics .nonrelativistic T f₀ f) (S R : ℝ) (z : Phase)
    (hz : z ∉ activeLabels Z S R) :
    R < ‖z.1‖ ∧ ∀ t ∈ Set.Icc (0:ℝ) S, ‖(Z.flow t z).2-z.2‖ ≤ 1 := by
  simp only [activeLabels,Set.mem_setOf_eq,not_or,not_le,not_and,not_exists] at hz
  refine ⟨hz.1,?_⟩
  intro t ht
  exact le_of_not_gt (hz.2 hz.1 t ht)

theorem active_labels_measurable_revised {T f₀ f}
    (Z : Characteristics .nonrelativistic T f₀ f) (S R : ℝ)
    (hS : 0 ≤ S) (hST : S < T) : MeasurableSet (activeLabels Z S R) := by
  let q : Set.Icc (0:ℝ) S → Phase → ℝ≥0∞ := fun t z =>
    ENNReal.ofReal ‖(Z.flow t z).2-z.2‖
  have hm (t : Set.Icc (0:ℝ) S) : Measurable (q t) :=
    ((measurable_snd.comp (Z.flow t).measurable).sub measurable_snd).norm.ennreal_ofReal
  have hc (z : Phase) : Continuous (fun t : Set.Icc (0:ℝ) S => q t z) := by
    have hp : ContinuousOn (fun t => (Z.flow t z).2) (Set.Icc (0:ℝ) S) := by
      intro t ht
      exact ((Z.momentum t ⟨ht.1,ht.2.trans_lt hST⟩ z).mono
        (fun v (hv : v ∈ Set.Icc (0:ℝ) S) => hv.1)).continuousWithinAt
    exact ENNReal.continuous_ofReal.comp (((continuousOn_iff_continuous_restrict.mp hp).sub continuous_const).norm)
  have hs : Measurable (fun z => ⨆ t, q t z) :=
    by
      have hh := measurable_iSup_of_lowerSemicontinuous hm (fun z => (hc z).lowerSemicontinuous)
      convert hh using 1
      funext z
      simp only [iSup_apply]
  have heq : activeLabels Z S R = {z : Phase | ‖z.1‖ ≤ R} ∪
      ({z : Phase | R < ‖z.1‖} ∩ {z | (1:ℝ≥0∞) < ⨆ t, q t z}) := by
    ext z
    simp only [activeLabels,Set.mem_setOf_eq,Set.mem_union,Set.mem_inter_iff,lt_iSup_iff]
    apply or_congr_right
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨t,ht,ht'⟩
      exact ⟨⟨t,ht⟩, by simpa [q] using (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < ‖(Z.flow t z).2-z.2‖)).2 ht'⟩
    · rintro ⟨t,ht⟩
      refine ⟨t,t.2,?_⟩
      have hh : ENNReal.ofReal 1 < ENNReal.ofReal ‖(Z.flow t z).2-z.2‖ := by simpa [q] using ht
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num) |>.mp hh
  rw [heq]
  exact ((isClosed_le continuous_fst.norm continuous_const).measurableSet).union
    (((isOpen_lt continuous_const continuous_fst.norm).measurableSet).inter
      (measurableSet_lt measurable_const hs))

theorem bounded_history_displacement_revised {T f₀ f}
    (Z : Characteristics .nonrelativistic T f₀ f) (t : ℝ)
    (ht : t ∈ times T) (z : Phase)
    (hp : ∀ s ∈ Set.Icc (0:ℝ) t, ‖(Z.flow s z).2-z.2‖ ≤ 1) :
    ‖(Z.flow t z).1-t • (Z.flow t z).2-z.1‖ ≤ 2*t := by
  have hct : ContinuousOn (fun s => (Z.flow s z).2) (Set.Icc (0:ℝ) t) := by
    intro s hs
    exact ((Z.momentum s ⟨hs.1,hs.2.trans_lt ht.2⟩ z).mono
      (fun v (hv : v ∈ Set.Icc (0:ℝ) t) => hv.1)).continuousWithinAt
  have hcx : ContinuousOn (fun s => (Z.flow s z).1) (Set.Icc (0:ℝ) t) := by
    intro s hs
    exact ((Z.position s ⟨hs.1,hs.2.trans_lt ht.2⟩ z).mono
      (fun v (hv : v ∈ Set.Icc (0:ℝ) t) => hv.1)).continuousWithinAt
  have heq := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hcx
    (fun s hs => (Z.position s ⟨hs.1.le,hs.2.trans ht.2⟩ z).mono
      (fun v hv => hs.1.le.trans hv.le)) (hct.intervalIntegrable_of_Icc ht.1)
  change (∫ s in 0..t, (Z.flow s z).2) = _ at heq
  have hn (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) t) :
      ‖(Z.flow s z).2-(Z.flow t z).2‖ ≤ 2 := by
    have hh := norm_sub_le_norm_sub_add_norm_sub (Z.flow s z).2 z.2 (Z.flow t z).2
    rw [norm_sub_rev z.2] at hh
    linarith [hp s hs,hp t ⟨ht.1,le_rfl⟩]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (show ∀ s ∈ Set.uIoc (0:ℝ) t, ‖(Z.flow s z).2-(Z.flow t z).2‖ ≤ 2 from
      fun s hs => hn s (by
        rw [Set.uIoc_of_le ht.1] at hs
        exact ⟨hs.1.le,hs.2⟩))
  rw [intervalIntegral.integral_sub (hct.intervalIntegrable_of_Icc ht.1)
    intervalIntegrable_const,heq] at hi
  have hr : (Z.flow t z).1 - (Z.flow 0 z).1 - t • (Z.flow t z).2 =
      (Z.flow t z).1 - t • (Z.flow t z).2 - z.1 := by
    simp only [Z.initial]
    abel
  simpa only [intervalIntegral.integral_const,sub_zero,hr,abs_of_nonneg ht.1] using hi

theorem finite_mass_absorption_revised (m c δ : ℝ) (hm : 0 ≤ m) (hc : 0 ≤ c)
    (hδ : δ ≤ 3/8) (h : (3/4)*(m-c) ≤ δ*m) : m ≤ 2*c := by
  have hh := mul_le_mul_of_nonneg_right hδ hm
  nlinarith


theorem history_weight_transfer_revised (A : Weights) (S : ℝ) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (q z : Phase),
      ‖q.1-t • q.2-z.1‖ ≤ 2*S → ‖q.2-z.2‖ ≤ 1 →
      spatialWeight A z.1 * momentumWeight A z.2 ≤
        C * transportedWeight A .nonrelativistic t q := by
  obtain ⟨K,hK,hweight⟩ := HFM.F05WeightLogDisplacement.phaseWeight_displacement A
  refine ⟨Real.exp (K*(2*S+1)),Real.exp_pos _,?_⟩
  intro t q z hx hp
  let v : Phase := (q.1-t • q.2,q.2)
  have hd : ‖z-v‖ ≤ 2*S+1 := by
    rw [Prod.norm_def]
    change max ‖z.1-(q.1-t • q.2)‖ ‖z.2-q.2‖ ≤ 2*S+1
    rw [norm_sub_rev z.1,norm_sub_rev z.2]
    exact max_le (by linarith) (by linarith)
  have hh := hweight v z
  have hnon : 0 ≤ HFM.F05WeightLogDisplacement.phaseWeight A v := by
    exact (HFM.F05WeightLogDisplacement.phaseWeight_positive_contDiff A).2 v |>.le
  have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hK)
  have hout := hh.trans (mul_le_mul_of_nonneg_right hexp hnon)
  simpa [HFM.F05WeightLogDisplacement.phaseWeight,transportedWeight,velocity,v] using hout

theorem exterior_weight_smallness_revised (W : Weights) (α R : ℝ)
    (hα : 1 < α) (hαa : α < W.a) (hR : 1 ≤ R) (x p : Space)
    (hx : R < ‖x‖) :
    spatialWeight W x * momentumWeight W p ≤
      R^(α-W.a) * (bracket x^(-α) * momentumWeight W p) := by
  have hbr : 1 ≤ bracket x := by
    unfold bracket
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg ‖x‖]
  have hxp : 0 < bracket x := by linarith
  have hxnorm : ‖x‖ ≤ bracket x := by
    unfold bracket
    rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
    nlinarith
  have hl : 1 ≤ logWeight (bracket x) := by
    unfold logWeight
    linarith [Real.log_nonneg hbr]
  have hlw : logWeight (bracket x)^(-W.sigma) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr W.sigma_nonneg)
  have hp : 0 ≤ momentumWeight W p := by
    unfold momentumWeight gamma bracket
    positivity
  have hpow : bracket x^(α-W.a) ≤ R^(α-W.a) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (hx.le.trans hxnorm) (by linarith)
  have hsplit : bracket x^(-W.a) = bracket x^(α-W.a)*bracket x^(-α) := by
    rw [← Real.rpow_add hxp]
    congr 1
    ring
  unfold spatialWeight
  calc
    (bracket x^(-W.a)*logWeight (bracket x)^(-W.sigma))*momentumWeight W p ≤
        bracket x^(-W.a)*momentumWeight W p := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (Real.rpow_nonneg hxp.le _) hlw) hp
    _ ≤ R^(α-W.a)*(bracket x^(-α)*momentumWeight W p) := by
      rw [hsplit,mul_assoc]
      exact mul_le_mul_of_nonneg_right hpow
        (mul_nonneg (Real.rpow_nonneg hxp.le _) hp)

theorem truncated_total_mass_finite_revised (W : Weights) (χ : Cutoff)
    (f₀ : Phase → ℝ) (h₀ : InitialData W f₀) (B N : ℝ)
    (hB : 0 ≤ B) (hN : 1 ≤ N)
    (he : ∀ z, |f₀ z| ≤ B * spatialWeight W z.1*momentumWeight W z.2) :
    (∫⁻ z : Phase, ENNReal.ofReal (truncatedData χ f₀ N z)) < ⊤ := by
  let K := {z : Phase | ‖z.1‖ ≤ 2*N}
  have hK : MeasurableSet K := (isClosed_le continuous_fst.norm continuous_const).measurableSet
  have hb : ∀ z, ENNReal.ofReal (truncatedData χ f₀ N z) ≤
      K.indicator (fun z => ENNReal.ofReal (f₀ z)) z := by
    intro z
    have hNp : 0 < N := by linarith
    by_cases hz : z ∈ K
    · rw [Set.indicator_of_mem hz]
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_of_le_one_left (h₀.2.1 z)
        (χ.le_one _ (div_nonneg (norm_nonneg _) hNp.le))
    · rw [Set.indicator_of_notMem hz]
      have hx : 2 ≤ ‖z.1‖/N := by
        apply (le_div_iff₀ hNp).2
        have : 2*N < ‖z.1‖ := lt_of_not_ge hz
        linarith
      simp [truncatedData,χ.zero _ hx]
  have hcore := core_mass_finite_revised W f₀ h₀ B (2*N) hB he
  have hc : (∫⁻ z in K, ENNReal.ofReal (f₀ z)) < ⊤ := by
    by_contra! hnot
    have htop : (∫⁻ z in K, ENNReal.ofReal (f₀ z)) = ⊤ := top_le_iff.mp hnot
    change 2*(∫⁻ z in K, ENNReal.ofReal (f₀ z)) < ⊤ at hcore
    rw [htop] at hcore
    norm_num at hcore
  exact (lintegral_mono hb).trans_lt (by rwa [lintegral_indicator hK])

theorem weighted_coulomb_majorant_revised (A : Weights) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y : Space,
      Integrable (fun x : Space => spatialWeight A x / ‖y-x‖^2) ∧
      (∫ x : Space, spatialWeight A x / ‖y-x‖^2) ≤ D := by
  obtain ⟨_,hn,_⟩ := HFM.spatialProfile_properties A
  let D := 4*Real.pi*∫ r in Set.Ici (0:ℝ), HFM.spatialProfile A r
  have hD : 0 ≤ D := by
    apply mul_nonneg (by positivity)
    exact setIntegral_nonneg measurableSet_Ici hn
  refine ⟨D,hD,?_⟩
  intro y
  exact HFM.Revised.spatial_majorant A y

theorem population_bounds_revised {W d T f₀ f}
    (h₀ : InitialData W f₀) (Z : Characteristics d T f₀ f)
    (L : Set Phase) (t : ℝ) (ht : t ∈ times T) (q : Phase) :
    0 ≤ population Z L t q ∧ population Z L t q ≤ f t q := by
  let z := (Z.flow t).symm q
  have he : f t q = f₀ z := by simpa [z] using Z.transport t ht z
  rw [he]
  change 0 ≤ L.indicator f₀ z ∧ L.indicator f₀ z ≤ f₀ z
  by_cases hz : z ∈ L
  · simp [hz,h₀.2.1 z]
  · simp [hz,h₀.2.1 z]

theorem population_split_revised {d T f₀ f}
    (Z : Characteristics d T f₀ f) (L : Set Phase)
    (t : ℝ) (ht : t ∈ times T) (q : Phase) :
    f t q = population Z L t q + population Z Lᶜ t q := by
  let z := (Z.flow t).symm q
  have he : f t q = f₀ z := by simpa [z] using Z.transport t ht z
  rw [he]
  by_cases hz : z ∈ L <;> simp [population,z,hz]

theorem population_slice_integrable_revised {W d T f₀ f}
    (h₀ : InitialData W f₀) (hf : LocalClassical W d f₀ T f)
    (Z : Characteristics d T f₀ f) (L : Set Phase) (hL : MeasurableSet L)
    (t : ℝ) (ht : t ∈ times T) (x : Space) :
    Integrable (fun p : Space => population Z L t (x,p)) := by
  have hm : Measurable (population Z L t) :=
    (h₀.1.continuous.measurable.indicator hL).comp (Z.flow t).symm.measurable
  apply (hf.density_integrable t ht x).mono'
    (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  filter_upwards [] with p
  have hb := population_bounds_revised h₀ Z L t ht (x,p)
  change ‖population Z L t (x,p)‖ ≤ f t (x,p)
  rw [Real.norm_eq_abs,abs_of_nonneg hb.1]
  exact hb.2

theorem population_density_bounds_revised {W d T f₀ f}
    (h₀ : InitialData W f₀) (hf : LocalClassical W d f₀ T f)
    (Z : Characteristics d T f₀ f) (L : Set Phase) (hL : MeasurableSet L)
    (t : ℝ) (ht : t ∈ times T) (x : Space) :
    0 ≤ density (population Z L) t x ∧ density (population Z L) t x ≤ density f t x := by
  constructor
  · exact integral_nonneg (fun p => (population_bounds_revised h₀ Z L t ht (x,p)).1)
  · exact integral_mono (population_slice_integrable_revised h₀ hf Z L hL t ht x)
      (hf.density_integrable t ht x) (fun p => (population_bounds_revised h₀ Z L t ht (x,p)).2)

theorem population_field_integrable_revised {W d T f₀ f}
    (h₀ : InitialData W f₀) (hf : LocalClassical W d f₀ T f)
    (Z : Characteristics d T f₀ f) (L : Set Phase) (hL : MeasurableSet L)
    (t : ℝ) (ht : t ∈ times T) (x : Space) :
    Integrable (fun y : Space => density (population Z L) t y • coulomb (x-y)) := by
  have hm : Measurable (population Z L t) :=
    (h₀.1.continuous.measurable.indicator hL).comp (Z.flow t).symm.measurable
  have hρ : Measurable (density (population Z L) t) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  have hκ : Measurable (fun y : Space => coulomb (x-y)) := by unfold coulomb; fun_prop
  apply (hf.field_integrable t ht x).norm.mono' (hρ.smul hκ).aestronglyMeasurable
  filter_upwards [] with y
  have hb := population_density_bounds_revised h₀ hf Z L hL t ht y
  have hfnon : 0 ≤ density f t y := integral_nonneg (fun p => hf.nonneg t ht (y,p))
  change ‖density (population Z L) t y • coulomb (x-y)‖ ≤
    ‖density f t y • coulomb (x-y)‖
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hb.1,abs_of_nonneg hfnon]
  exact mul_le_mul_of_nonneg_right hb.2 (norm_nonneg _)

theorem population_field_split_revised {W d T f₀ f}
    (h₀ : InitialData W f₀) (hf : LocalClassical W d f₀ T f)
    (Z : Characteristics d T f₀ f) (L : Set Phase) (hL : MeasurableSet L)
    (t : ℝ) (ht : t ∈ times T) (x : Space) :
    electricField f t x = electricField (population Z L) t x + electricField (population Z Lᶜ) t x := by
  have hd (y : Space) : density f t y = density (population Z L) t y + density (population Z Lᶜ) t y := by
    unfold density
    have he : (fun p : Space => f t (y,p)) = fun p => population Z L t (y,p)+population Z Lᶜ t (y,p) :=
      funext (fun p => population_split_revised Z L t ht (y,p))
    rw [he,integral_add (population_slice_integrable_revised h₀ hf Z L hL t ht y)
      (population_slice_integrable_revised h₀ hf Z Lᶜ hL.compl t ht y)]
  unfold electricField
  simp_rw [hd,add_smul]
  exact integral_add (population_field_integrable_revised h₀ hf Z L hL t ht x)
    (population_field_integrable_revised h₀ hf Z Lᶜ hL.compl t ht x)

theorem first_crossing_revised (e : ℝ → ℝ) (H : ℝ) (hH : 0 ≤ H)
    (he : ContinuousOn e (Set.Icc (0:ℝ) H)) (hzero : e 0 = 0) (hlarge : 1 < e H) :
    ∃ σ : ℝ, σ ∈ Set.Ioc (0:ℝ) H ∧ e σ = 1 ∧
      ∀ t ∈ Set.Icc (0:ℝ) σ, e t ≤ 1 := by
  let K := Set.Icc (0:ℝ) H ∩ e ⁻¹' {(1:ℝ)}
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset
    (he.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) Set.inter_subset_left
  have hKn : K.Nonempty := by
    obtain ⟨σ,hσ,heq⟩ := intermediate_value_Icc hH he
      (show (1:ℝ) ∈ Set.Icc (e 0) (e H) by rw [hzero]; exact ⟨by norm_num,hlarge.le⟩)
    exact ⟨σ,hσ,heq⟩
  obtain ⟨σ,hσ,hmin⟩ := hK.exists_isLeast hKn
  have hpos : 0 < σ := by
    by_contra! hh
    have hz : σ = 0 := le_antisymm hh hσ.1.1
    have hv : e σ = 1 := hσ.2
    rw [hz,hzero] at hv
    norm_num at hv
  refine ⟨σ,⟨hpos,hσ.1.2⟩,hσ.2,?_⟩
  intro t ht
  by_contra! hh
  have hc : ContinuousOn e (Set.Icc (0:ℝ) t) := he.mono
    (Set.Icc_subset_Icc_right (ht.2.trans hσ.1.2))
  obtain ⟨u,hu,heq⟩ := intermediate_value_Icc ht.1 hc
    (show (1:ℝ) ∈ Set.Icc (e 0) (e t) by rw [hzero]; exact ⟨by norm_num,hh.le⟩)
  have humin : σ ≤ u := hmin ⟨⟨hu.1,hu.2.trans (ht.2.trans hσ.1.2)⟩,heq⟩
  have hσt : σ = t := le_antisymm (humin.trans hu.2) ht.2
  rw [← hσt,hσ.2] at hh
  exact lt_irrefl _ hh

theorem nr_characteristic_variation_revised {W f₀ T f}
    (hf : LocalClassical W .nonrelativistic f₀ T f)
    (Z : Characteristics .nonrelativistic T f₀ f)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T) (z : Phase) :
    ENNReal.ofReal ‖(Z.flow t z).2 - (Z.flow s z).2‖ ≤
      ∫⁻ u in Set.Icc s t, ENNReal.ofReal ‖electricField f u (Z.flow u z).1‖ := by
  have htime : ∀ u ∈ Set.Icc s t, u ∈ times T := by
    intro u hu
    exact ⟨le_trans hs hu.1, lt_of_le_of_lt hu.2 ht⟩
  have hcpos : ContinuousOn (fun u => (Z.flow u z).1) (Set.Icc s t) := by
    intro u hu
    exact ((Z.position u (htime u hu) z).mono (fun v hv => le_trans hs hv.1)).continuousWithinAt
  have hcmom : ContinuousOn (fun u => (Z.flow u z).2) (Set.Icc s t) := by
    intro u hu
    exact ((Z.momentum u (htime u hu) z).mono (fun v hv => le_trans hs hv.1)).continuousWithinAt
  have hcfield : ContinuousOn (fun u => electricField f u (Z.flow u z).1) (Set.Icc s t) := by
    apply (hf.field_continuous t ⟨le_trans hs hst, ht⟩).comp (continuousOn_id.prodMk hcpos)
    intro u hu
    exact ⟨le_trans hs hu.1, hu.2⟩
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hst hcmom
    (fun u hu => (Z.momentum u ⟨le_trans hs hu.1.le, lt_trans hu.2 ht⟩ z).mono
      (fun v hv => le_trans (le_trans hs hu.1.le) hv.le))
    (hcfield.intervalIntegrable_of_Icc hst)
  have heq : (∫ u in Set.Icc s t, electricField f u (Z.flow u z).1) =
      (Z.flow t z).2 - (Z.flow s z).2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hst]
    exact hFTC
  rw [← heq]
  simpa only [ofReal_norm] using
    (enorm_integral_le_lintegral_enorm (μ := volume.restrict (Set.Icc s t))
      (fun u => electricField f u (Z.flow u z).1))




theorem crossing_impulse_lower_bound_revised {W T f₀ f}
    (h₀ : InitialData W f₀) (hf : LocalClassical W .nonrelativistic f₀ T f)
    (Z : Characteristics .nonrelativistic T f₀ f) (S R B : ℝ)
    (hS : 0 ≤ S) (hST : S < T) (hB : 0 ≤ B) (hsmall : B*S ≤ 1/4)
    (hL : MeasurableSet (activeLabels Z S R))
    (hrem : ∀ t ∈ Set.Icc (0:ℝ) S, ∀ x,
      ‖electricField (population Z (activeLabels Z S R)ᶜ) t x‖ ≤ B)
    (z : Phase) (hz : z ∈ activeLabels Z S R) (hexterior : R < ‖z.1‖) :
    ∃ σ : ℝ, σ ∈ Set.Ioc (0:ℝ) S ∧
      (∀ t ∈ Set.Icc (0:ℝ) σ, ‖(Z.flow t z).2-z.2‖ ≤ 1) ∧
      ENNReal.ofReal (3/4:ℝ) ≤
        ∫⁻ t in Set.Icc (0:ℝ) σ,
          ENNReal.ofReal ‖electricField (population Z (activeLabels Z S R)) t (Z.flow t z).1‖ := by
  have hex : ∃ t ∈ Set.Icc (0:ℝ) S, 1 < ‖(Z.flow t z).2-z.2‖ := by
    rcases hz with hh | ⟨_,hh⟩
    · exact False.elim (not_le_of_gt hexterior hh)
    · exact hh
  obtain ⟨t,ht,hlarge⟩ := hex
  have hc : ContinuousOn (fun u => ‖(Z.flow u z).2-z.2‖) (Set.Icc (0:ℝ) t) := by
    apply ContinuousOn.norm
    apply ContinuousOn.sub _ continuousOn_const
    intro u hu
    exact ((Z.momentum u ⟨hu.1,hu.2.trans_lt (ht.2.trans_lt hST)⟩ z).mono
      (fun v (hv : v ∈ Set.Icc (0:ℝ) t) => hv.1)).continuousWithinAt
  obtain ⟨σ,hσ,hval,hhist⟩ := first_crossing_revised _ t ht.1 hc (by simp [Z.initial]) hlarge
  have hσS : σ ≤ S := hσ.2.trans ht.2
  refine ⟨σ,⟨hσ.1,hσS⟩,hhist,?_⟩
  let H : ℝ≥0∞ := ∫⁻ u in Set.Icc (0:ℝ) σ,
    ENNReal.ofReal ‖electricField (population Z (activeLabels Z S R)) u (Z.flow u z).1‖
  have hv := nr_characteristic_variation_revised hf Z 0 σ (by norm_num) hσ.1.le
    (hσS.trans_lt hST) z
  have hfull : (∫⁻ u in Set.Icc (0:ℝ) σ,
      ENNReal.ofReal ‖electricField f u (Z.flow u z).1‖) ≤ H+ENNReal.ofReal (B*S) := by
    have hpoint (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) σ) :
        ENNReal.ofReal ‖electricField f u (Z.flow u z).1‖ ≤
        ENNReal.ofReal ‖electricField (population Z (activeLabels Z S R)) u (Z.flow u z).1‖+
          ENNReal.ofReal B := by
      have huS : u ∈ Set.Icc (0:ℝ) S := ⟨hu.1,hu.2.trans hσS⟩
      have he := population_field_split_revised h₀ hf Z _ hL u ⟨hu.1,huS.2.trans_lt hST⟩ (Z.flow u z).1
      have hn : ‖electricField f u (Z.flow u z).1‖ ≤
          ‖electricField (population Z (activeLabels Z S R)) u (Z.flow u z).1‖+B := by
        rw [he]
        exact (norm_add_le _ _).trans
          (add_le_add (le_refl _) (hrem u huS (Z.flow u z).1))
      calc
        _ ≤ ENNReal.ofReal (‖electricField (population Z (activeLabels Z S R)) u (Z.flow u z).1‖+B) :=
          ENNReal.ofReal_le_ofReal hn
        _ = _ := ENNReal.ofReal_add (norm_nonneg _) hB
    have hh := lintegral_mono_ae (μ := volume.restrict (Set.Icc (0:ℝ) σ))
      (show ∀ᵐ u ∂volume.restrict (Set.Icc (0:ℝ) σ), _ from by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
        exact hpoint u hu)
    rw [lintegral_add_right _ measurable_const,lintegral_const] at hh
    apply hh.trans
    apply add_le_add (le_refl H)
    simp only [Measure.restrict_apply_univ,Real.volume_Icc]
    rw [← ENNReal.ofReal_mul hB]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by simpa only [sub_zero] using hσS) hB)
  have hone : ENNReal.ofReal (1:ℝ) ≤ H+ENNReal.ofReal (1/4:ℝ) := by
    have hh := hv.trans hfull
    simpa only [Z.initial,hval] using hh.trans
      (add_le_add (le_refl H) (ENNReal.ofReal_le_ofReal hsmall))
  have hsplit : ENNReal.ofReal (1:ℝ) = ENNReal.ofReal (3/4:ℝ)+ENNReal.ofReal (1/4:ℝ) := by
    rw [← ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num : (0:ℝ) ≤ 1/4)]
    norm_num
  rw [hsplit] at hone
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hone

theorem exterior_history_population_envelope_value (W : Weights) (χ : Cutoff)
    (α S : ℝ) (hα : 1 < α) (hαa : α < W.a) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f₀ : Phase → ℝ) (B R N T : ℝ) (f : Distribution),
      InitialData W f₀ → 0 ≤ B → 1 ≤ R → 1 ≤ N →
      (∀ z, |f₀ z| ≤ B * spatialWeight W z.1*momentumWeight W z.2) →
      ∀ Z : Characteristics .nonrelativistic T (truncatedData χ f₀ N) f,
      ∀ t : ℝ, t ∈ times T → t ≤ S → ∀ L : Set Phase,
      (∀ z ∈ L, R < ‖z.1‖ ∧ ∀ s ∈ Set.Icc (0:ℝ) t, ‖(Z.flow s z).2-z.2‖ ≤ 1) →
      ∀ q : Phase, |population Z L t q| ≤
        (B*R^(α-W.a)*C) * transportedWeight ⟨α,W.b,0,hα,W.b_gt,le_rfl⟩ .nonrelativistic t q := by
  let A : Weights := ⟨α,W.b,0,hα,W.b_gt,le_rfl⟩
  obtain ⟨C,hC,htransfer⟩ := history_weight_transfer_revised A S hS
  refine ⟨C,hC,?_⟩
  intro f₀ B R N T f h₀ hB hR hN he Z t ht htS L hL q
  let z := (Z.flow t).symm q
  by_cases hz : z ∈ L
  · have hzinfo := hL z hz
    have htinfo : 0 ≤ t := ht.1
    have hdis := bounded_history_displacement_revised Z t ht z hzinfo.2
    have hflow : Z.flow t z = q := by simp [z]
    have hpx : ‖q.2-z.2‖ ≤ 1 := by simpa only [hflow] using hzinfo.2 t ⟨ht.1,le_rfl⟩
    have hxx : ‖q.1-t • q.2-z.1‖ ≤ 2*S := by rw [hflow] at hdis; linarith
    have hw := htransfer t q z hxx hpx
    have hext := exterior_weight_smallness_revised W α R hα hαa hR z.1 z.2 hzinfo.1
    have hdata : 0 ≤ truncatedData χ f₀ N z ∧ truncatedData χ f₀ N z ≤ f₀ z := by
      have harg : 0 ≤ ‖z.1‖/N := div_nonneg (norm_nonneg _) (by linarith)
      exact ⟨mul_nonneg (χ.nonneg _ harg) (h₀.2.1 z),
        mul_le_of_le_one_left (h₀.2.1 z) (χ.le_one _ harg)⟩
    change |L.indicator (truncatedData χ f₀ N) z| ≤ _
    rw [Set.indicator_of_mem hz,abs_of_nonneg hdata.1]
    calc
      _ ≤ B*(spatialWeight W z.1*momentumWeight W z.2) := by
        have hh := hdata.2.trans ((le_abs_self _).trans (he z))
        simpa only [mul_assoc] using hh
      _ ≤ B*(R^(α-W.a)*(bracket z.1^(-α)*momentumWeight W z.2)) :=
        mul_le_mul_of_nonneg_left hext hB
      _ = (B*R^(α-W.a))*(spatialWeight A z.1*momentumWeight A z.2) := by
        simp [A,spatialWeight,momentumWeight,mul_assoc]
      _ ≤ (B*R^(α-W.a))*(C*transportedWeight A .nonrelativistic t q) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := by ring
  · have htw : 0 ≤ transportedWeight A .nonrelativistic t q := by
      change 0 ≤ HFM.F05WeightLogDisplacement.phaseWeight A (q.1-t • q.2,q.2)
      exact ((HFM.F05WeightLogDisplacement.phaseWeight_positive_contDiff A).2 _).le
    change |L.indicator (truncatedData χ f₀ N) z| ≤ _
    rw [Set.indicator_of_notMem hz,abs_zero]
    exact mul_nonneg (by positivity) htw

theorem weighted_field_mass_bound_revised (A : Weights) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (g : Distribution) (t : ℝ),
    Measurable (density g t) → (∀ y, 0 ≤ density g t y) →
      (∫⁻ x : Space, ENNReal.ofReal (spatialWeight A x) * ENNReal.ofReal ‖electricField g t x‖) ≤
        ENNReal.ofReal D * (∫⁻ y : Space, ENNReal.ofReal (density g t y)) := by
  obtain ⟨D,hD,hmajor⟩ := weighted_coulomb_majorant_revised A
  refine ⟨D,hD,?_⟩
  intro g t hm hn
  have hw : Measurable (spatialWeight A) := by
    unfold spatialWeight bracket logWeight
    fun_prop
  have hwn (x : Space) : 0 ≤ spatialWeight A x := by
    simpa [HFM.F05WeightLogDisplacement.phaseWeight,momentumWeight,gamma,bracket]
      using ((HFM.F05WeightLogDisplacement.phaseWeight_positive_contDiff A).2 (x,0)).le
  have hp (x : Space) : ENNReal.ofReal ‖electricField g t x‖ ≤
      ∫⁻ y : Space, ENNReal.ofReal (density g t y) * ENNReal.ofReal (‖x-y‖^2)⁻¹ := by
    have hh := enorm_integral_le_lintegral_enorm (μ := volume) (fun y : Space => density g t y • coulomb (x-y))
    simp only [← ofReal_norm] at hh
    change ENNReal.ofReal ‖electricField g t x‖ ≤ _ at hh
    apply hh.trans_eq
    congr 1
    funext y
    simp only [norm_smul, Real.norm_eq_abs,abs_of_nonneg (hn y),
      HFM.F03Kernel.norm_coulomb]
    exact ENNReal.ofReal_mul (hn y)
  calc
    _ ≤ ∫⁻ x : Space, ENNReal.ofReal (spatialWeight A x) *
        ∫⁻ y : Space, ENNReal.ofReal (density g t y) * ENNReal.ofReal (‖x-y‖^2)⁻¹ := by
      exact lintegral_mono (fun x => mul_le_mul_of_nonneg_left (hp x) (show (0:ℝ≥0∞) ≤ _ from zero_le))
    _ = ∫⁻ x : Space, ∫⁻ y : Space, ENNReal.ofReal (density g t y) *
        (ENNReal.ofReal (spatialWeight A x) * ENNReal.ofReal (‖x-y‖^2)⁻¹) := by
      apply lintegral_congr
      intro x
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro y
      ring
    _ = ∫⁻ y : Space, ∫⁻ x : Space, ENNReal.ofReal (density g t y) *
        (ENNReal.ofReal (spatialWeight A x) * ENNReal.ofReal (‖x-y‖^2)⁻¹) := by
      apply lintegral_lintegral_swap
      exact ((hm.comp measurable_snd).ennreal_ofReal.mul
        ((hw.comp measurable_fst).ennreal_ofReal.mul
          ((measurable_fst.sub measurable_snd).norm.pow_const 2).inv.ennreal_ofReal)).aemeasurable
    _ ≤ ∫⁻ y : Space, ENNReal.ofReal (density g t y) * ENNReal.ofReal D := by
      apply lintegral_mono
      intro y
      change (∫⁻ x : Space, ENNReal.ofReal (density g t y) *
        (ENNReal.ofReal (spatialWeight A x)*ENNReal.ofReal (‖x-y‖^2)⁻¹)) ≤
        ENNReal.ofReal (density g t y)*ENNReal.ofReal D
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply mul_le_mul_of_nonneg_left _ (show (0:ℝ≥0∞) ≤ _ from zero_le)
      have heq : (∫⁻ x : Space, ENNReal.ofReal (spatialWeight A x) * ENNReal.ofReal (‖x-y‖^2)⁻¹) =
          ENNReal.ofReal (∫ x : Space, spatialWeight A x/‖y-x‖^2) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hmajor y).1
          (Eventually.of_forall (fun x => div_nonneg (hwn x) (sq_nonneg _)))]
        apply lintegral_congr
        intro x
        rw [norm_sub_rev x y,div_eq_mul_inv,ENNReal.ofReal_mul (hwn x)]
      rw [heq]
      exact ENNReal.ofReal_le_ofReal (hmajor y).2
    _ = _ := by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,mul_comm]

theorem flow_joint_measurable_revised {T f₀ f}
    (Z : Characteristics .nonrelativistic T f₀ f) (S : ℝ) (hST : S < T) :
    Measurable (fun q : Set.Icc (0:ℝ) S × Phase => Z.flow q.1 q.2) := by
  apply measurable_uncurry_of_continuous_of_measurable
    (u := fun (t : Set.Icc (0:ℝ) S) (z : Phase) => Z.flow t z)
  · intro z
    have hp : ContinuousOn (fun t => (Z.flow t z).1) (Set.Icc (0:ℝ) S) := by
      intro t ht
      exact ((Z.position t ⟨ht.1,ht.2.trans_lt hST⟩ z).mono
        (fun v (hv : v ∈ Set.Icc (0:ℝ) S) => hv.1)).continuousWithinAt
    have hv : ContinuousOn (fun t => (Z.flow t z).2) (Set.Icc (0:ℝ) S) := by
      intro t ht
      exact ((Z.momentum t ⟨ht.1,ht.2.trans_lt hST⟩ z).mono
        (fun v (hv : v ∈ Set.Icc (0:ℝ) S) => hv.1)).continuousWithinAt
    exact (continuousOn_iff_continuous_restrict.mp hp).prodMk
      (continuousOn_iff_continuous_restrict.mp hv)
  · intro t
    exact (Z.flow t).measurable

def historyEN_revised {T f₀ f} (Z : Characteristics .nonrelativistic T f₀ f)
    (t : ℝ) (z : Phase) : ℝ≥0∞ :=
  ⨆ θ : Set.Icc (0:ℝ) 1, ENNReal.ofReal ‖(Z.flow (θ*t) z).2-z.2‖

theorem history_joint_measurable_revised {T f₀ f}
    (Z : Characteristics .nonrelativistic T f₀ f) (S : ℝ) (hST : S < T) :
    Measurable (fun q : Set.Icc (0:ℝ) S × Phase => historyEN_revised Z q.1 q.2) := by
  let r : Set.Icc (0:ℝ) 1 → (Set.Icc (0:ℝ) S × Phase) → ℝ≥0∞ :=
    fun θ q => ENNReal.ofReal ‖(Z.flow (θ*q.1) q.2).2-q.2.2‖
  have hm (θ : Set.Icc (0:ℝ) 1) : Measurable (r θ) := by
    have hmτ : Measurable (fun q : Set.Icc (0:ℝ) S × Phase =>
        (⟨θ*q.1, mul_nonneg θ.2.1 q.1.2.1,
          (mul_le_of_le_one_left q.1.2.1 θ.2.2).trans q.1.2.2⟩ : Set.Icc (0:ℝ) S)) := by
      apply Measurable.subtype_mk
      exact measurable_const.mul (measurable_subtype_coe.comp measurable_fst)
    exact ((((flow_joint_measurable_revised Z S hST).comp (hmτ.prodMk measurable_snd)).snd.sub
      measurable_snd.snd).norm).ennreal_ofReal
  have hc (q : Set.Icc (0:ℝ) S × Phase) : Continuous (fun θ => r θ q) := by
    have hp : ContinuousOn (fun t => (Z.flow t q.2).2) (Set.Icc (0:ℝ) S) := by
      intro t ht
      exact ((Z.momentum t ⟨ht.1,ht.2.trans_lt hST⟩ q.2).mono
        (fun v (hv : v ∈ Set.Icc (0:ℝ) S) => hv.1)).continuousWithinAt
    have hmap : Continuous (fun θ : Set.Icc (0:ℝ) 1 =>
        (⟨θ*q.1,mul_nonneg θ.2.1 q.1.2.1,
          (mul_le_of_le_one_left q.1.2.1 θ.2.2).trans q.1.2.2⟩ : Set.Icc (0:ℝ) S)) := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val.mul_const _
    exact ENNReal.continuous_ofReal.comp
      ((((continuousOn_iff_continuous_restrict.mp hp).comp hmap).sub continuous_const).norm)
  have hh := measurable_iSup_of_lowerSemicontinuous hm (fun q => (hc q).lowerSemicontinuous)
  convert hh using 1
  funext q
  simp only [historyEN_revised,r,iSup_apply]

theorem history_le_one_iff_revised {T f₀ f}
    (Z : Characteristics .nonrelativistic T f₀ f) (t : ℝ) (ht : 0 ≤ t) (z : Phase) :
    historyEN_revised Z t z ≤ 1 ↔ ∀ s ∈ Set.Icc (0:ℝ) t, ‖(Z.flow s z).2-z.2‖ ≤ 1 := by
  rw [historyEN_revised,iSup_le_iff]
  constructor
  · intro hh s hs
    by_cases htpos : 0 < t
    · have hθ : s/t ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg hs.1 ht,(div_le_one htpos).2 hs.2⟩
      have hv := hh (⟨s/t,hθ⟩ : Set.Icc (0:ℝ) 1)
      have he : (s/t)*t = s := div_mul_cancel₀ _ (ne_of_gt htpos)
      rw [he] at hv
      exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1)).mp (by simpa using hv)
    · have hz : t = 0 := le_antisymm (le_of_not_gt htpos) ht
      have hs0 : s = 0 := le_antisymm (hz ▸ hs.2) hs.1
      simp [hs0,Z.initial]
  · intro hh θ
    have hs : θ*t ∈ Set.Icc (0:ℝ) t := ⟨mul_nonneg θ.2.1 ht,mul_le_of_le_one_left ht θ.2.2⟩
    simpa using ENNReal.ofReal_le_ofReal (hh _ hs)

theorem transported_envelope_density_field_revised (W : Weights) (S : ℝ) (hS : 0 ≤ S) :
    ∃ C D : ℝ, 0 < C ∧ 0 ≤ D ∧ ∀ t ∈ Set.Icc (0:ℝ) S,
      ∀ (g : Phase → ℝ) (m : ℝ), Measurable g → 0 ≤ m →
      (∀ z, |g z| ≤ m*transportedWeight W .nonrelativistic t z) →
      (∀ x, Integrable (fun p : Space => g (x,p))) ∧
      (∀ x, |density (fun _ => g) t x| ≤ C*m*bracket x^(-HFM.F05.densityExponent W)) ∧
      (∀ x, ‖electricField (fun _ => g) t x‖ ≤ D*m) := by
  obtain ⟨C,hC,hmajor⟩ := HFM.F05.transported_density_majorant W S hS
  have hα : 1 < HFM.F05.densityExponent W := by
    have hm : 1 < min W.a 3 := lt_min W.a_gt (by norm_num)
    dsimp [HFM.F05.densityExponent]
    linarith
  let A : Weights := ⟨HFM.F05.densityExponent W,W.b,0,hα,W.b_gt,le_rfl⟩
  obtain ⟨K,hK,hkernel⟩ := weighted_coulomb_majorant_revised A
  refine ⟨C,C*K,hC,mul_nonneg hC.le hK,?_⟩
  intro t ht g m hgm hm henv
  have hρ := hmajor .nonrelativistic t ht g m hgm hm henv
  have hden (y : Space) : |density (fun _ => g) t y| ≤ C*m*spatialWeight A y := by
    simpa [A,spatialWeight] using (hρ y).2
  have hmeas : Measurable (density (fun _ => g) t) :=
    hgm.stronglyMeasurable.integral_prod_right'.measurable
  have hκ : Measurable coulomb := by unfold coulomb; fun_prop
  have hi (x : Space) : Integrable (fun y : Space => density (fun _ => g) t y • coulomb (x-y)) := by
    apply ((hkernel x).1.const_mul (C*m)).mono'
      (hmeas.smul (hκ.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    filter_upwards [] with y
    change ‖density (fun _ => g) t y • coulomb (x-y)‖ ≤ (C*m)*(spatialWeight A y/‖x-y‖^2)
    rw [norm_smul,Real.norm_eq_abs,HFM.F03Kernel.norm_coulomb]
    exact (mul_le_mul_of_nonneg_right (hden y) (by positivity)).trans_eq (by ring)
  refine ⟨fun x => (hρ x).1,fun x => (hρ x).2,?_⟩
  intro x
  change ‖∫ y : Space, density (fun _ => g) t y • coulomb (x-y)‖ ≤ _
  calc
    _ ≤ ∫ y : Space, ‖density (fun _ => g) t y • coulomb (x-y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : Space, (C*m)*(spatialWeight A y/‖x-y‖^2) := by
      apply integral_mono (hi x).norm ((hkernel x).1.const_mul _)
      intro y
      change ‖density (fun _ => g) t y • coulomb (x-y)‖ ≤ (C*m)*(spatialWeight A y/‖x-y‖^2)
      rw [norm_smul,Real.norm_eq_abs,HFM.F03Kernel.norm_coulomb]
      exact (mul_le_mul_of_nonneg_right (hden y) (by positivity)).trans_eq (by ring)
    _ = (C*m)*∫ y : Space, spatialWeight A y/‖x-y‖^2 := integral_const_mul _ _
    _ ≤ (C*m)*K := mul_le_mul_of_nonneg_left (hkernel x).2 (mul_nonneg hC.le hm)
    _ = _ := by ring

theorem flow_inverse_joint_measurable_revised {T f₀ f}
    (Z : Characteristics .nonrelativistic T f₀ f) (S : ℝ) (hST : S < T) :
    Measurable (fun q : Set.Icc (0:ℝ) S × Phase => (Z.flow q.1).symm q.2) := by
  let F : (Set.Icc (0:ℝ) S × Phase) → (Set.Icc (0:ℝ) S × Phase) :=
    fun q => (q.1,Z.flow q.1 q.2)
  have hmF : Measurable F := measurable_fst.prodMk (flow_joint_measurable_revised Z S hST)
  have hiF : Function.Injective F := by
    intro q r hqr
    have ht := congrArg (fun a : Set.Icc (0:ℝ) S × Phase => a.1) hqr
    have hp := congrArg (fun a : Set.Icc (0:ℝ) S × Phase => a.2) hqr
    change q.1 = r.1 at ht
    change Z.flow q.1 q.2 = Z.flow r.1 r.2 at hp
    rw [← ht] at hp
    exact Prod.ext ht ((Z.flow q.1).injective hp)
  have hEmb := hmF.measurableEmbedding hiF
  have hmG : Measurable (fun q : Set.Icc (0:ℝ) S × Phase => (q.1,(Z.flow q.1).symm q.2)) := by
    apply hEmb.measurable_comp_iff.mp
    convert measurable_id using 1
    funext q
    simp [F]
  exact hmG.snd

theorem population_joint_measurable_revised {T f₀ f}
    (Z : Characteristics .nonrelativistic T f₀ f) (S : ℝ) (hST : S < T)
    (hf₀ : Measurable f₀) (L : Set Phase) (hL : MeasurableSet L) :
    Measurable (fun q : Set.Icc (0:ℝ) S × Phase => population Z L q.1 q.2) :=
  (hf₀.indicator hL).comp (flow_inverse_joint_measurable_revised Z S hST)

theorem population_field_joint_measurable_revised {T f₀ f}
    (Z : Characteristics .nonrelativistic T f₀ f) (S : ℝ) (hST : S < T)
    (hf₀ : Measurable f₀) (L : Set Phase) (hL : MeasurableSet L) :
    Measurable (fun q : Set.Icc (0:ℝ) S × Space => electricField (population Z L) q.1 q.2) := by
  have hg := population_joint_measurable_revised Z S hST hf₀ L hL
  have hρ : Measurable (fun q : Set.Icc (0:ℝ) S × Space => density (population Z L) q.1 q.2) := by
    have hh : Measurable (fun q : (Set.Icc (0:ℝ) S × Space) × Space =>
        population Z L q.1.1 (q.1.2,q.2)) :=
      hg.comp ((measurable_fst.fst).prodMk (measurable_fst.snd.prodMk measurable_snd))
    exact hh.stronglyMeasurable.integral_prod_right'.measurable
  have hκ : Measurable coulomb := by unfold coulomb; fun_prop
  have hh : Measurable (fun q : (Set.Icc (0:ℝ) S × Space) × Space =>
      density (population Z L) q.1.1 q.2 • coulomb (q.1.2-q.2)) :=
    (hρ.comp (measurable_fst.fst.prodMk measurable_snd)).smul
      (hκ.comp (measurable_fst.snd.sub measurable_snd))
  exact hh.stronglyMeasurable.integral_prod_right'.measurable

theorem population_density_mass_revised {W d T f₀ f}
    (h₀ : InitialData W f₀) (hf : LocalClassical W d f₀ T f)
    (Z : Characteristics d T f₀ f) (L : Set Phase) (hL : MeasurableSet L)
    (t : ℝ) (ht : t ∈ times T) :
    (∫⁻ x : Space, ENNReal.ofReal (density (population Z L) t x)) =
      ∫⁻ z : Phase, ENNReal.ofReal (L.indicator f₀ z) := by
  have hm : Measurable (population Z L t) :=
    (h₀.1.continuous.measurable.indicator hL).comp (Z.flow t).symm.measurable
  have hd (x : Space) : ENNReal.ofReal (density (population Z L) t x) =
      ∫⁻ p : Space, ENNReal.ofReal (population Z L t (x,p)) := by
    exact ofReal_integral_eq_lintegral_ofReal
      (population_slice_integrable_revised h₀ hf Z L hL t ht x)
      (Eventually.of_forall (fun p => (population_bounds_revised h₀ Z L t ht (x,p)).1))
  simp_rw [hd]
  rw [← lintegral_prod _ hm.ennreal_ofReal.aemeasurable,← Measure.volume_eq_prod]
  have hh := (Z.preserve t ht).lintegral_comp_emb (Z.flow t).measurableEmbedding
    (fun z : Phase => ENNReal.ofReal (population Z L t z))
  rw [← hh]
  simp only [population,MeasurableEquiv.symm_apply_apply]

theorem population_work_bound_revised (V : Weights) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {W T f₀ f}
    (h₀ : InitialData W f₀) (hf : LocalClassical W .nonrelativistic f₀ T f)
    (Z : Characteristics .nonrelativistic T f₀ f) (A L : Set Phase)
    (hA : MeasurableSet A) (hL : MeasurableSet L)
    (t : ℝ) (ht : t ∈ times T) (d : ℝ), 0 ≤ d →
    (∀ x, density (population Z L) t x ≤ d*spatialWeight V x) →
      (∫⁻ z : Phase, ENNReal.ofReal (L.indicator f₀ z) *
        ENNReal.ofReal ‖electricField (population Z A) t (Z.flow t z).1‖) ≤
          ENNReal.ofReal (d*D) * (∫⁻ z : Phase, ENNReal.ofReal (A.indicator f₀ z)) := by
  obtain ⟨D,hD,hSchurAll⟩ := weighted_field_mass_bound_revised V
  refine ⟨D,hD,?_⟩
  intro W T f₀ f h₀ hf Z A L hA hL t ht d hd hdensity

  have hρm : Measurable (density (population Z A) t) :=
    ((h₀.1.continuous.measurable.indicator hA).comp (Z.flow t).symm.measurable).stronglyMeasurable.integral_prod_right'.measurable
  have hSchur := hSchurAll (population Z A) t hρm
    (fun y => (population_density_bounds_revised h₀ hf Z A hA t ht y).1)
  have hmL : Measurable (population Z L t) :=
    (h₀.1.continuous.measurable.indicator hL).comp (Z.flow t).symm.measurable
  have hp : (∫⁻ q : Phase, ENNReal.ofReal (population Z L t q) *
      ENNReal.ofReal ‖electricField (population Z A) t q.1‖) =
      ∫⁻ x : Space, ENNReal.ofReal (density (population Z L) t x) *
        ENNReal.ofReal ‖electricField (population Z A) t x‖ := by
    have heqm : Measurable (electricField (population Z A) t) := by
      unfold electricField
      have hh : Measurable (fun q : Space × Space => density (population Z A) t q.2 • coulomb (q.1-q.2)) :=
        (hρm.comp measurable_snd).smul (by unfold coulomb; fun_prop)
      exact hh.stronglyMeasurable.integral_prod_right'.measurable
    have hh := lintegral_prod (μ := (volume : Measure Space)) (ν := (volume : Measure Space))
      (fun q : Phase => ENNReal.ofReal (population Z L t q)*ENNReal.ofReal ‖electricField (population Z A) t q.1‖)
      (((hmL.ennreal_ofReal).mul ((heqm.comp measurable_fst).norm.ennreal_ofReal)).aemeasurable)
    change (∫⁻ q : Phase, ENNReal.ofReal (population Z L t q)*ENNReal.ofReal ‖electricField (population Z A) t q.1‖ ∂volume.prod volume) = _ at hh
    rw [← Measure.volume_eq_prod] at hh
    rw [hh]
    apply lintegral_congr
    intro x
    simp only [Prod.fst] 
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    congr 1
    exact (ofReal_integral_eq_lintegral_ofReal
      (population_slice_integrable_revised h₀ hf Z L hL t ht x)
      (Eventually.of_forall (fun p => (population_bounds_revised h₀ Z L t ht (x,p)).1))).symm
  have hchange := (Z.preserve t ht).lintegral_comp_emb (Z.flow t).measurableEmbedding
    (fun q : Phase => ENNReal.ofReal (population Z L t q) *
      ENNReal.ofReal ‖electricField (population Z A) t q.1‖)
  simp only [population,MeasurableEquiv.symm_apply_apply] at hchange
  rw [hchange]
  change (∫⁻ q : Phase, ENNReal.ofReal (population Z L t q)*ENNReal.ofReal ‖electricField (population Z A) t q.1‖) ≤ _
  rw [hp]
  calc
    _ ≤ ∫⁻ x : Space, (ENNReal.ofReal d * ENNReal.ofReal (spatialWeight V x))*
        ENNReal.ofReal ‖electricField (population Z A) t x‖ := by
      apply lintegral_mono
      intro x
      exact mul_le_mul_of_nonneg_right
        ((ENNReal.ofReal_le_ofReal (hdensity x)).trans_eq (ENNReal.ofReal_mul hd)) zero_le
    _ = ENNReal.ofReal d * ∫⁻ x : Space, ENNReal.ofReal (spatialWeight V x)*
        ENNReal.ofReal ‖electricField (population Z A) t x‖ := by
      simp_rw [mul_assoc]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal d*(ENNReal.ofReal D*∫⁻ x : Space, ENNReal.ofReal (density (population Z A) t x)) :=
      mul_le_mul_of_nonneg_left hSchur zero_le
    _ = _ := by
      rw [population_density_mass_revised h₀ hf Z A hA t ht,← mul_assoc,← ENNReal.ofReal_mul hd]

theorem uniform_core_mass_value (W : Weights) (B R : ℝ) (hB : 0 ≤ B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f₀ : Phase → ℝ, InitialData W f₀ →
      (∀ z, |f₀ z| ≤ B * spatialWeight W z.1*momentumWeight W z.2) →
      (2*∫⁻ z in {z : Phase | ‖z.1‖ ≤ R}, ENNReal.ofReal (f₀ z)) ≤ ENNReal.ofReal M := by
  let K := {z : Phase | ‖z.1‖ ≤ R}
  let H : Phase → ℝ := fun z =>
    ((Metric.closedBall (0:Space) R).indicator (fun _ => B) z.1)*momentumWeight W z.2
  have hx : Integrable ((Metric.closedBall (0:Space) R).indicator (fun _ => B)) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  have hp : Integrable (momentumWeight W) := HFM.momentumWeight_integrable W
  have hH : Integrable H := hx.mul_prod hp
  have hHnon (z : Phase) : 0 ≤ H z := by
    apply mul_nonneg (Set.indicator_nonneg (fun _ _ => hB) _)
    unfold momentumWeight gamma bracket
    positivity
  let M := 2*∫ z : Phase, H z
  have hM : 0 ≤ M := mul_nonneg (by norm_num) (integral_nonneg hHnon)
  refine ⟨M,hM,?_⟩
  intro f₀ h₀ he
  have hK : MeasurableSet K := (isClosed_le continuous_fst.norm continuous_const).measurableSet
  have hb (z : Phase) : K.indicator (fun z => ENNReal.ofReal (f₀ z)) z ≤ ENNReal.ofReal (H z) := by
    by_cases hz : z ∈ K
    · have hxz : z.1 ∈ Metric.closedBall (0:Space) R := by simpa [K,Metric.mem_closedBall,dist_zero_right] using hz
      rw [Set.indicator_of_mem hz]
      apply ENNReal.ofReal_le_ofReal
      change f₀ z ≤ ((Metric.closedBall (0:Space) R).indicator (fun _ => B) z.1)*momentumWeight W z.2
      rw [Set.indicator_of_mem hxz]
      exact ((le_abs_self _).trans (he z)).trans
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hB (spatial_weight_le_one_revised W _))
          (by unfold momentumWeight gamma bracket; positivity))
    · rw [Set.indicator_of_notMem hz]
      exact zero_le
  have hh := lintegral_mono (μ := volume) hb
  rw [lintegral_indicator hK,← ofReal_integral_eq_lintegral_ofReal hH (Eventually.of_forall hHnon)] at hh
  have hmul := mul_le_mul_of_nonneg_left hh (show (0:ℝ≥0∞) ≤ 2 from zero_le)
  change 2*(∫⁻ z in K, ENNReal.ofReal (f₀ z)) ≤ _
  exact hmul.trans_eq (by dsimp [M]; rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]; norm_num)

def stoppedLabelWork_revised {T f₀ f}
    (Z : Characteristics .nonrelativistic T f₀ f) (S R : ℝ) (z : Phase) : ℝ≥0∞ :=
  ∫⁻ t in Set.Icc (0:ℝ) S, {u : ℝ | historyEN_revised Z u z ≤ 1}.indicator
    (fun u => ENNReal.ofReal ‖electricField (population Z (activeLabels Z S R)) u (Z.flow u z).1‖) t

theorem stopped_label_work_lower_revised {W T f₀ f}
    (h₀ : InitialData W f₀) (hf : LocalClassical W .nonrelativistic f₀ T f)
    (Z : Characteristics .nonrelativistic T f₀ f) (S R B : ℝ)
    (hS : 0 ≤ S) (hST : S < T) (hB : 0 ≤ B) (hsmall : B*S ≤ 1/4)
    (hL : MeasurableSet (activeLabels Z S R))
    (hrem : ∀ t ∈ Set.Icc (0:ℝ) S, ∀ x,
      ‖electricField (population Z (activeLabels Z S R)ᶜ) t x‖ ≤ B)
    (z : Phase) (hz : z ∈ activeLabels Z S R) (hexterior : R < ‖z.1‖) :
    ENNReal.ofReal (3/4:ℝ) ≤ stoppedLabelWork_revised Z S R z := by
  obtain ⟨σ,hσ,hhist,himp⟩ := crossing_impulse_lower_bound_revised h₀ hf Z S R B hS hST hB hsmall hL hrem z hz hexterior
  apply himp.trans
  have heq : (∫⁻ t in Set.Icc (0:ℝ) σ,
      ENNReal.ofReal ‖electricField (population Z (activeLabels Z S R)) t (Z.flow t z).1‖) =
      ∫⁻ t in Set.Icc (0:ℝ) σ, {u : ℝ | historyEN_revised Z u z ≤ 1}.indicator
        (fun u => ENNReal.ofReal ‖electricField (population Z (activeLabels Z S R)) u (Z.flow u z).1‖) t := by
    apply setLIntegral_congr_fun measurableSet_Icc
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have hh : historyEN_revised Z t z ≤ 1 := (history_le_one_iff_revised Z t ht0 z).2
      (fun u hu => hhist u ⟨hu.1,hu.2.trans ht.2⟩)
    rw [Set.indicator_of_mem (show t ∈ {u : ℝ | historyEN_revised Z u z ≤ 1} from hh)]
  rw [heq]
  exact lintegral_mono_set (Set.Icc_subset_Icc_right hσ.2)

def clampTime_revised (S : ℝ) (hS : 0 ≤ S) (t : ℝ) : Set.Icc (0:ℝ) S :=
  ⟨max 0 (min t S),le_max_left _ _,max_le hS (min_le_right _ _)⟩

theorem clampTime_eq_revised (S : ℝ) (hS : 0 ≤ S) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) S) :
    (clampTime_revised S hS t : ℝ) = t := by
  simp [clampTime_revised,min_eq_left ht.2,max_eq_right ht.1]

def stoppedForce_revised {T f₀ f}
    (Z : Characteristics .nonrelativistic T f₀ f) (S R : ℝ) (hS : 0 ≤ S)
    (q : ℝ × Phase) : ℝ≥0∞ :=
  {v : ℝ × Phase | historyEN_revised Z (clampTime_revised S hS v.1) v.2 ≤ 1}.indicator
    (fun v => ENNReal.ofReal ‖electricField (population Z (activeLabels Z S R))
      (clampTime_revised S hS v.1) (Z.flow (clampTime_revised S hS v.1) v.2).1‖) q

theorem stoppedForce_measurable_revised {T f₀ f}
    (Z : Characteristics .nonrelativistic T f₀ f) (S R : ℝ) (hS : 0 ≤ S) (hST : S < T)
    (hf₀ : Measurable f₀) : Measurable (stoppedForce_revised Z S R hS) := by
  have hcm : Measurable (clampTime_revised S hS) := by
    apply Measurable.subtype_mk
    exact measurable_const.max (measurable_id.min measurable_const)
  have hmap : Measurable (fun q : ℝ × Phase => (clampTime_revised S hS q.1,q.2)) :=
    (hcm.comp measurable_fst).prodMk measurable_snd
  have hh := (history_joint_measurable_revised Z S hST).comp hmap
  have hflow := (flow_joint_measurable_revised Z S hST).comp hmap
  have hL := active_labels_measurable_revised Z S R hS hST
  have hfield := population_field_joint_measurable_revised Z S hST hf₀ _ hL
  have hEh := hfield.comp ((hcm.comp measurable_fst).prodMk hflow.fst)
  exact hEh.norm.ennreal_ofReal.indicator (measurableSet_le hh measurable_const)

theorem stopped_work_tonelli_revised {T f₀ f}
    (Z : Characteristics .nonrelativistic T f₀ f) (S R : ℝ) (hS : 0 ≤ S) (hST : S < T)
    (hf₀ : Measurable f₀) (E : Set Phase) (hE : MeasurableSet E) :
    (∫⁻ z : Phase, ENNReal.ofReal (E.indicator f₀ z)*stoppedLabelWork_revised Z S R z) =
      ∫⁻ t in Set.Icc (0:ℝ) S, ∫⁻ z : Phase,
        ENNReal.ofReal (E.indicator f₀ z)*stoppedForce_revised Z S R hS (t,z) := by
  have hF := stoppedForce_measurable_revised Z S R hS hST hf₀
  have heq (z : Phase) : stoppedLabelWork_revised Z S R z =
      ∫⁻ t in Set.Icc (0:ℝ) S, stoppedForce_revised Z S R hS (t,z) := by
    apply setLIntegral_congr_fun measurableSet_Icc
    intro t ht
    by_cases hh : historyEN_revised Z t z ≤ 1 <;>
      simp [stoppedForce_revised,Set.indicator_apply,clampTime_eq_revised S hS t ht,hh]
  simp_rw [heq,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_lintegral_swap
  exact (((hf₀.indicator hE).ennreal_ofReal.comp measurable_fst).mul
    (hF.comp (measurable_snd.prodMk measurable_fst))).aemeasurable

theorem exterior_population_bounds_revised (W : Weights) (χ : Cutoff)
    (α S : ℝ) (hα : 1 < α) (hαa : α < W.a) (hS : 0 ≤ S) :
    ∃ V : Weights, ∃ Cρ CF : ℝ, 0 ≤ Cρ ∧ 0 ≤ CF ∧
      ∀ (f₀ : Phase → ℝ) (B R N T : ℝ) (f : Distribution),
      InitialData W f₀ → 0 ≤ B → 1 ≤ R → 1 ≤ N →
      (∀ z, |f₀ z| ≤ B * spatialWeight W z.1*momentumWeight W z.2) →
      ∀ Z : Characteristics .nonrelativistic T (truncatedData χ f₀ N) f,
      ∀ t : ℝ, t ∈ times T → t ≤ S → ∀ L : Set Phase, MeasurableSet L →
      (∀ z ∈ L, R < ‖z.1‖ ∧ ∀ s ∈ Set.Icc (0:ℝ) t, ‖(Z.flow s z).2-z.2‖ ≤ 1) →
      (∀ x, |density (population Z L) t x| ≤ Cρ*B*R^(α-W.a)*spatialWeight V x) ∧
      (∀ x, ‖electricField (population Z L) t x‖ ≤ CF*B*R^(α-W.a)) := by
  let A : Weights := ⟨α,W.b,0,hα,W.b_gt,le_rfl⟩
  obtain ⟨E,hE,henv⟩ := exterior_history_population_envelope_value W χ α S hα hαa hS
  obtain ⟨C,D,hC,hD,hfield⟩ := transported_envelope_density_field_revised A S hS
  have hβ : 1 < HFM.F05.densityExponent A := by
    have hh : 1 < min A.a 3 := lt_min A.a_gt (by norm_num)
    dsimp [HFM.F05.densityExponent]
    linarith
  let V : Weights := ⟨HFM.F05.densityExponent A,W.b,0,hβ,W.b_gt,le_rfl⟩
  refine ⟨V,C*E,D*E,mul_nonneg hC.le hE.le,mul_nonneg hD hE.le,?_⟩
  intro f₀ B R N T f h₀ hB hR hN he Z t ht htS L hL hhist
  have hdata : Measurable (truncatedData χ f₀ N) :=
    ((χ.smooth.continuous.measurable.comp (measurable_fst.norm.div_const N)).mul h₀.1.continuous.measurable)
  have hm : Measurable (population Z L t) := (hdata.indicator hL).comp (Z.flow t).symm.measurable
  have he' := henv f₀ B R N T f h₀ hB hR hN he Z t ht htS L hhist
  have hb := hfield t ⟨ht.1,htS⟩ (population Z L t) (B*R^(α-W.a)*E) hm
    (by positivity) he'
  refine ⟨?_,?_⟩
  · intro x
    have hh := hb.2.1 x
    simpa [density,V,spatialWeight,mul_assoc,mul_left_comm,mul_comm] using hh
  · intro x
    have hh := hb.2.2 x
    simpa [electricField,density,mul_assoc,mul_left_comm,mul_comm] using hh

theorem choose_small_exterior_radius_revised (a α K : ℝ) (hαa : α < a) (hK : 0 ≤ K) :
    ∃ R : ℝ, 1 ≤ R ∧ K*R^(α-a) ≤ 1/8 := by
  have ht : Tendsto (fun R : ℝ => K*R^(α-a)) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_neg_atTop (sub_pos.mpr hαa)).const_mul K
    simpa only [mul_zero,neg_sub] using hh
  have hh : ∀ᶠ R : ℝ in atTop, K*R^(α-a) < 1/8 := ht.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨R,hR,hhR⟩ := (hh.and (eventually_ge_atTop (1:ℝ))).exists
  exact ⟨R,hhR,hR.le⟩

theorem finite_ennreal_mass_absorption_revised (m c e : ℝ≥0∞) (hm : m ≠ ⊤)
    (hce : m = c+e)
    (hbound : ENNReal.ofReal (3/4:ℝ)*e ≤ ENNReal.ofReal (3/8:ℝ)*m) :
    m ≤ 2*c := by
  have hc : c ≠ ⊤ := ne_top_of_le_ne_top hm (hce ▸ le_add_right le_rfl)
  have he : e ≠ ⊤ := ne_top_of_le_ne_top hm (hce ▸ le_add_left le_rfl)
  have heq : m.toReal = c.toReal+e.toReal := by rw [hce,ENNReal.toReal_add hc he]
  have hh := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm) hbound
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 3/4),
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 3/8)] at hh
  have hr : m.toReal ≤ 2*c.toReal := by nlinarith
  apply (ENNReal.toReal_le_toReal hm (ENNReal.mul_ne_top (by norm_num) hc)).mp
  simpa using hr

def exteriorActive_revised {T f₀ f} (Z : Characteristics .nonrelativistic T f₀ f)
    (S R : ℝ) : Set Phase := activeLabels Z S R ∩ {z : Phase | R < ‖z.1‖}
def stoppedLabels_revised {T f₀ f} (Z : Characteristics .nonrelativistic T f₀ f)
    (S R t : ℝ) : Set Phase := exteriorActive_revised Z S R ∩ {z : Phase | historyEN_revised Z t z ≤ 1}

theorem exteriorActive_measurable_revised {T f₀ f}
    (Z : Characteristics .nonrelativistic T f₀ f) (S R : ℝ) (hS : 0 ≤ S) (hST : S < T) :
    MeasurableSet (exteriorActive_revised Z S R) :=
  (active_labels_measurable_revised Z S R hS hST).inter (isOpen_lt continuous_const continuous_fst.norm).measurableSet

theorem stoppedLabels_measurable_revised {T f₀ f}
    (Z : Characteristics .nonrelativistic T f₀ f) (S R t : ℝ) (hS : 0 ≤ S) (hST : S < T)
    (ht : t ∈ Set.Icc (0:ℝ) S) : MeasurableSet (stoppedLabels_revised Z S R t) := by
  have hh := (history_joint_measurable_revised Z S hST).comp
    (measurable_const.prodMk measurable_id : Measurable (fun z : Phase => ((⟨t,ht⟩ : Set.Icc (0:ℝ) S),z)))
  change Measurable (fun z : Phase => historyEN_revised Z t z) at hh
  exact (exteriorActive_measurable_revised Z S R hS hST).inter (measurableSet_le hh measurable_const)

theorem stoppedLabels_history_revised {T f₀ f}
    (Z : Characteristics .nonrelativistic T f₀ f) (S R t : ℝ) (ht : 0 ≤ t) :
    ∀ z ∈ stoppedLabels_revised Z S R t, R < ‖z.1‖ ∧
      ∀ s ∈ Set.Icc (0:ℝ) t, ‖(Z.flow s z).2-z.2‖ ≤ 1 := by
  intro z hz
  exact ⟨hz.1.2,(history_le_one_iff_revised Z t ht z).1 hz.2⟩

theorem active_mass_partition_revised {T f₀ f}
    (Z : Characteristics .nonrelativistic T f₀ f) (S R : ℝ) (hS : 0 ≤ S) (hST : S < T) :
    (∫⁻ z in activeLabels Z S R, ENNReal.ofReal (f₀ z)) =
      (∫⁻ z in {z : Phase | ‖z.1‖ ≤ R}, ENNReal.ofReal (f₀ z))+
      (∫⁻ z in exteriorActive_revised Z S R, ENNReal.ofReal (f₀ z)) := by
  have hset : activeLabels Z S R = {z : Phase | ‖z.1‖ ≤ R} ∪ exteriorActive_revised Z S R := by
    ext z
    simp only [exteriorActive_revised,activeLabels,Set.mem_union,Set.mem_inter_iff,Set.mem_setOf_eq]
    by_cases hh : ‖z.1‖ ≤ R
    · simp [hh]
    · simp [hh,lt_of_not_ge hh]
  have hdis : Disjoint {z : Phase | ‖z.1‖ ≤ R} (exteriorActive_revised Z S R) := by
    apply Set.disjoint_left.mpr
    intro z hz he
    have hz' : ‖z.1‖ ≤ R := hz
    have he' : R < ‖z.1‖ := he.2
    exact not_lt_of_ge hz' he'
  rw [hset,lintegral_union (exteriorActive_measurable_revised Z S R hS hST) hdis]

theorem stopped_work_upper_revised (V : Weights) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {W T f₀ f}
    (h₀ : InitialData W f₀) (hf : LocalClassical W .nonrelativistic f₀ T f)
    (Z : Characteristics .nonrelativistic T f₀ f) (S R d : ℝ),
    0 ≤ S → S < T → 0 ≤ d →
    (∀ t ∈ Set.Icc (0:ℝ) S, ∀ x,
      density (population Z (stoppedLabels_revised Z S R t)) t x ≤ d*spatialWeight V x) →
    (∫⁻ z : Phase, ENNReal.ofReal ((exteriorActive_revised Z S R).indicator f₀ z)*stoppedLabelWork_revised Z S R z) ≤
      ENNReal.ofReal (d*D*S)*(∫⁻ z in activeLabels Z S R, ENNReal.ofReal (f₀ z)) := by
  obtain ⟨D,hD,hwork⟩ := population_work_bound_revised V
  refine ⟨D,hD,?_⟩
  intro W T f₀ f h₀ hf Z S R d hS hST hd hρ
  have hA := active_labels_measurable_revised Z S R hS hST
  have hE := exteriorActive_measurable_revised Z S R hS hST
  rw [stopped_work_tonelli_revised Z S R hS hST h₀.1.continuous.measurable _ hE]
  have hb : ∀ t ∈ Set.Icc (0:ℝ) S,
      (∫⁻ z : Phase, ENNReal.ofReal ((exteriorActive_revised Z S R).indicator f₀ z)*stoppedForce_revised Z S R hS (t,z)) ≤
        ENNReal.ofReal (d*D)*(∫⁻ z in activeLabels Z S R, ENNReal.ofReal (f₀ z)) := by
    intro t ht
    have hL := stoppedLabels_measurable_revised Z S R t hS hST ht
    have hw := hwork h₀ hf Z (activeLabels Z S R) (stoppedLabels_revised Z S R t) hA hL t
      ⟨ht.1,ht.2.trans_lt hST⟩ d hd (hρ t ht)
    have hindeq : (∫⁻ z : Phase, ENNReal.ofReal ((activeLabels Z S R).indicator f₀ z)) =
        ∫⁻ z in activeLabels Z S R, ENNReal.ofReal (f₀ z) := by
      rw [← lintegral_indicator hA]
      apply lintegral_congr
      intro z
      by_cases hz : z ∈ activeLabels Z S R <;> simp [hz]
    rw [hindeq] at hw
    apply le_trans (le_of_eq _) hw
    apply lintegral_congr
    intro z
    by_cases he : z ∈ exteriorActive_revised Z S R <;> by_cases hh : historyEN_revised Z t z ≤ 1 <;>
      simp [stoppedLabels_revised,stoppedForce_revised,Set.indicator_apply,clampTime_eq_revised S hS t ht,he,hh]
  have hh := lintegral_mono_ae (μ := volume.restrict (Set.Icc (0:ℝ) S))
    (show ∀ᵐ t ∂volume.restrict (Set.Icc (0:ℝ) S),
      (∫⁻ z : Phase, ENNReal.ofReal ((exteriorActive_revised Z S R).indicator f₀ z)*stoppedForce_revised Z S R hS (t,z)) ≤
        ENNReal.ofReal (d*D)*(∫⁻ z in activeLabels Z S R, ENNReal.ofReal (f₀ z)) from by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact hb t ht)
  apply hh.trans_eq
  rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero]
  rw [ENNReal.ofReal_mul (mul_nonneg hd hD)]
  ring

theorem stopped_work_mass_lower_revised {W T f₀ f}
    (h₀ : InitialData W f₀) (hf : LocalClassical W .nonrelativistic f₀ T f)
    (Z : Characteristics .nonrelativistic T f₀ f) (S R B : ℝ)
    (hS : 0 ≤ S) (hST : S < T) (hB : 0 ≤ B) (hsmall : B*S ≤ 1/4)
    (hrem : ∀ t ∈ Set.Icc (0:ℝ) S, ∀ x,
      ‖electricField (population Z (activeLabels Z S R)ᶜ) t x‖ ≤ B) :
    ENNReal.ofReal (3/4:ℝ)*(∫⁻ z in exteriorActive_revised Z S R, ENNReal.ofReal (f₀ z)) ≤
      ∫⁻ z : Phase, ENNReal.ofReal ((exteriorActive_revised Z S R).indicator f₀ z)*stoppedLabelWork_revised Z S R z := by
  have hA := active_labels_measurable_revised Z S R hS hST
  have hE := exteriorActive_measurable_revised Z S R hS hST
  rw [← lintegral_indicator hE,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ exteriorActive_revised Z S R
  · have hlower := stopped_label_work_lower_revised h₀ hf Z S R B hS hST hB hsmall hA hrem z hz.1 hz.2
    simp only [Set.indicator_of_mem hz]
    calc
      ENNReal.ofReal (3/4:ℝ)*ENNReal.ofReal (f₀ z) = ENNReal.ofReal (f₀ z)*ENNReal.ofReal (3/4:ℝ) := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hlower zero_le
  · simp [hz]

theorem active_mass_absorption_revised (V : Weights) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {W T f₀ f}
    (h₀ : InitialData W f₀) (hf : LocalClassical W .nonrelativistic f₀ T f)
    (Z : Characteristics .nonrelativistic T f₀ f) (S R d B : ℝ),
    0 ≤ S → S < T → 0 ≤ d → 0 ≤ B → B*S ≤ 1/4 → d*D*S ≤ 3/8 →
    (∫⁻ z : Phase, ENNReal.ofReal (f₀ z)) < ⊤ →
    (∀ t ∈ Set.Icc (0:ℝ) S, ∀ x,
      density (population Z (stoppedLabels_revised Z S R t)) t x ≤ d*spatialWeight V x) →
    (∀ t ∈ Set.Icc (0:ℝ) S, ∀ x,
      ‖electricField (population Z (activeLabels Z S R)ᶜ) t x‖ ≤ B) →
    (∫⁻ z in activeLabels Z S R, ENNReal.ofReal (f₀ z)) ≤
      2*(∫⁻ z in {z : Phase | ‖z.1‖ ≤ R}, ENNReal.ofReal (f₀ z)) := by
  obtain ⟨D,hD,hupper⟩ := stopped_work_upper_revised V
  refine ⟨D,hD,?_⟩
  intro W T f₀ f h₀ hf Z S R d B hS hST hd hB hBS hdS hfinite hρ hrem
  have hu := hupper h₀ hf Z S R d hS hST hd hρ
  have hl := stopped_work_mass_lower_revised h₀ hf Z S R B hS hST hB hBS hrem
  have hb := hl.trans hu
  have hc : ENNReal.ofReal (d*D*S) ≤ ENNReal.ofReal (3/8:ℝ) := ENNReal.ofReal_le_ofReal hdS
  have hbound := hb.trans (mul_le_mul_of_nonneg_right hc
    (show (0:ℝ≥0∞) ≤ (∫⁻ z in activeLabels Z S R, ENNReal.ofReal (f₀ z)) from zero_le))
  have hm : (∫⁻ z in activeLabels Z S R, ENNReal.ofReal (f₀ z)) ≠ ⊤ := by
    exact ne_of_lt ((lintegral_mono' Measure.restrict_le_self (le_refl _)).trans_lt hfinite)
  exact finite_ennreal_mass_absorption_revised _ _ _ hm (active_mass_partition_revised Z S R hS hST) hbound

theorem radial_c1_revised (χ : Cutoff) (hc : ContDiff ℝ 1 χ.chi) (R : ℝ) (hR : 0 < R) :
    ContDiff ℝ 1 (fun z : Phase => χ.chi (‖z.1‖ / R)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z.1 = 0
  · have he : (fun q : Phase => χ.chi (‖q.1‖ / R)) =ᶠ[𝓝 z] (fun _ => (1 : ℝ)) := by
      have hev : ∀ᶠ q : Phase in 𝓝 z, ‖q.1‖ < R := by
        exact (continuous_norm.comp continuous_fst).continuousAt.eventually_lt_const
          (by simpa [hz] using hR)
      filter_upwards [hev] with q hq
      exact χ.one _ ⟨div_nonneg (norm_nonneg _) hR.le,
        (div_le_one hR).2 hq.le⟩
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact hc.contDiffAt.comp z ((contDiffAt_fst.norm ℝ hz).div_const R)

theorem size_add_revised (f g : Phase → ℝ) (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (z : Phase) :
    firstOrderSize (fun q => f q + g q) z ≤ firstOrderSize f z + firstOrderSize g z := by
  have hd : fderiv ℝ (fun q => f q + g q) z = fderiv ℝ f z + fderiv ℝ g z :=
    fderiv_add (hf.differentiable (by norm_num)).differentiableAt
      (hg.differentiable (by norm_num)).differentiableAt
  have h1 : (∑ i : Fin 3, |fderiv ℝ (fun q => f q + g q) z (basis i, 0)|) ≤
      (∑ i : Fin 3, |fderiv ℝ f z (basis i, 0)|) +
      (∑ i : Fin 3, |fderiv ℝ g z (basis i, 0)|) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => by simpa [hd] using abs_add_le (fderiv ℝ f z (basis i, 0)) (fderiv ℝ g z (basis i, 0)))
  have h2 : (∑ i : Fin 3, |fderiv ℝ (fun q => f q + g q) z (0, basis i)|) ≤
      (∑ i : Fin 3, |fderiv ℝ f z (0, basis i)|) +
      (∑ i : Fin 3, |fderiv ℝ g z (0, basis i)|) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => by simpa [hd] using abs_add_le (fderiv ℝ f z (0, basis i)) (fderiv ℝ g z (0, basis i)))
  dsimp [firstOrderSize]
  linarith [abs_add_le (f z) (g z)]

theorem cutoff_initial_real_revised (W : Weights) (χ : Cutoff) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀) (N : ℝ) (hN : 1 ≤ N) :
    InitialData W (truncatedData χ f₀ N) := by
  obtain ⟨C,hC,hbound⟩ := h₀.2.2
  obtain ⟨A,hA,herr⟩ := HFM.Evolution.radial_cutoff_error_firstOrder_tail W χ f₀ h₀
  have hc : ContDiff ℝ 1 χ.chi := χ.smooth.of_le (by simp)
  have hNp : 0 < N := by linarith
  have htr : ContDiff ℝ 1 (truncatedData χ f₀ N) :=
    (radial_c1_revised χ hc N hNp).mul h₀.1
  have hnon : ∀ z, 0 ≤ truncatedData χ f₀ N z := fun z =>
    mul_nonneg (χ.nonneg _ (div_nonneg (norm_nonneg _) hNp.le)) (h₀.2.1 z)
  refine ⟨htr,hnon,A+C,add_nonneg hA hC,?_⟩
  intro z
  have hs := size_add_revised (fun q => truncatedData χ f₀ N q-f₀ q) f₀ (htr.sub h₀.1) h₀.1 z
  simp only [sub_add_cancel] at hs
  have he := herr N hN z
  have he' : firstOrderSize (fun q => truncatedData χ f₀ N q-f₀ q) z ≤
      A*spatialWeight W z.1*momentumWeight W z.2 := by
    apply he.trans
    split_ifs
    · have hp : 0 < HFM.F05WeightLogDisplacement.phaseWeight W z :=
        (HFM.F05WeightLogDisplacement.phaseWeight_positive_contDiff W).2 z
      change 0 ≤ A*spatialWeight W z.1*momentumWeight W z.2
      simpa [HFM.F05WeightLogDisplacement.phaseWeight,mul_assoc] using mul_nonneg hA hp.le
    · exact le_rfl
  calc
    _ ≤ firstOrderSize (fun q => truncatedData χ f₀ N q-f₀ q) z+firstOrderSize f₀ z := hs
    _ ≤ A*spatialWeight W z.1*momentumWeight W z.2+C*spatialWeight W z.1*momentumWeight W z.2 :=
      add_le_add he' (hbound z)
    _ = _ := by ring

theorem mass_and_remainder_uniform_revised (W : Weights) (χ : Cutoff) (B S : ℝ)
    (hB : 0 ≤ B) (hS : 0 ≤ S) :
    ∃ R E : ℝ, 1 ≤ R ∧ 0 ≤ E ∧ ∀ f₀ : Phase → ℝ,
      InitialData W f₀ →
      (∀ z, |f₀ z| ≤ B * spatialWeight W z.1*momentumWeight W z.2) →
      ∀ N : ℝ, 1 ≤ N → ∀ T : ℝ, S < T → ∀ f : Distribution,
      LocalClassical W .nonrelativistic (truncatedData χ f₀ N) T f →
      ∀ Z : Characteristics .nonrelativistic T (truncatedData χ f₀ N) f,
      (∫⁻ z in activeLabels Z S R, ENNReal.ofReal (truncatedData χ f₀ N z)) ≤
        2*(∫⁻ z in {z : Phase | ‖z.1‖ ≤ R}, ENNReal.ofReal (f₀ z)) ∧
      (∀ t ∈ Set.Icc (0:ℝ) S, ∀ x,
        ‖electricField (population Z (activeLabels Z S R)ᶜ) t x‖ ≤ E) := by
  let α := (W.a+1)/2
  have hα : 1 < α := by dsimp [α]; linarith [W.a_gt]
  have hαa : α < W.a := by dsimp [α]; linarith [W.a_gt]
  obtain ⟨V,Cρ,CF,hCρ,hCF,henv⟩ := exterior_population_bounds_revised W χ α S hα hαa hS
  obtain ⟨D,hD,habs⟩ := active_mass_absorption_revised V
  let K := S*B*(CF+Cρ*D)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨R,hR,hsmall⟩ := choose_small_exterior_radius_revised W.a α K hαa hK
  let δ := R^(α-W.a)
  have hδ : 0 ≤ δ := Real.rpow_nonneg (by linarith : 0 ≤ R) _
  have hremS : (CF*B*δ)*S ≤ 1/4 := by
    have hother : 0 ≤ Cρ*D*B*δ*S := by positivity
    dsimp [K,δ] at hsmall ⊢
    nlinarith
  have hdenS : (Cρ*B*δ)*D*S ≤ 3/8 := by
    have hother : 0 ≤ CF*B*δ*S := by positivity
    dsimp [K,δ] at hsmall ⊢
    nlinarith
  refine ⟨R,CF*B*δ,hR,by positivity,?_⟩
  intro f₀ h₀ he N hN T hST f hf Z
  have h₀N := cutoff_initial_real_revised W χ f₀ h₀ N hN
  have hL := active_labels_measurable_revised Z S R hS hST
  have hrem : ∀ t ∈ Set.Icc (0:ℝ) S, ∀ x,
      ‖electricField (population Z (activeLabels Z S R)ᶜ) t x‖ ≤ CF*B*δ := by
    intro t ht
    apply (henv f₀ B R N T f h₀ hB hR hN he Z t
      ⟨ht.1,ht.2.trans_lt hST⟩ ht.2 _ hL.compl ?_).2
    intro z hz
    obtain ⟨hext,hhist⟩ := inactive_increment_revised Z S R z hz
    exact ⟨hext,fun s hs => hhist s ⟨hs.1,hs.2.trans ht.2⟩⟩
  refine ⟨?_,hrem⟩
  have hρ : ∀ t ∈ Set.Icc (0:ℝ) S, ∀ x,
      density (population Z (stoppedLabels_revised Z S R t)) t x ≤ (Cρ*B*δ)*spatialWeight V x := by
    intro t ht x
    have hh := (henv f₀ B R N T f h₀ hB hR hN he Z t
      ⟨ht.1,ht.2.trans_lt hST⟩ ht.2 _
      (stoppedLabels_measurable_revised Z S R t hS hST ht)
      (stoppedLabels_history_revised Z S R t ht.1)).1 x
    exact (le_abs_self _).trans hh
  have hb := habs h₀N hf Z S R (Cρ*B*δ) (CF*B*δ) hS hST
    (by positivity) (by positivity) hremS hdenS
    (truncated_total_mass_finite_revised W χ f₀ h₀ B N hB hN he) hρ hrem
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ zero_le
  apply lintegral_mono
  intro z
  apply ENNReal.ofReal_le_ofReal
  change χ.chi (‖z.1‖/N)*f₀ z ≤ f₀ z
  exact mul_le_of_le_one_left (h₀.2.1 z)
    (χ.le_one _ (div_nonneg (norm_nonneg _) (by linarith)))

open HFM.Evolution.CrossingScalar
theorem finite_first_hit_revised {ι : Type*} [Nonempty ι]
    (a : ι → ℝ → ℝ) (T : ℝ) (ha : CompactLipschitzFamily a T)
    (H : Set.Ico (0 : ℝ) T) (q : ℝ) (hq : 0 < q)
    (hHq : ENNReal.ofReal q < extendedRunning a H) :
    ∃ h : ℝ, h ∈ Set.Ioo (0 : ℝ) T ∧ h ≤ H ∧
      running a h = q ∧ instantaneous a h = q ∧
      (∀ s ∈ Set.Ico (0 : ℝ) h, running a s < q) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) h, running a s ≤ q) ∧
      (∀ c : ℝ, c < q → ∃ z : ι, c < a z h) := by
  obtain ⟨hi0,hr0,K,hLi,hLr,hcontrol⟩ :=
    compact_supremum_control a T ha H H.property.1 H.property.2
  have hcont : ContinuousOn (running a) (Set.Icc (0 : ℝ) H) := hLr.continuousOn
  have hqH : q < running a H := by
    rw [← (hcontrol H ⟨H.property.1,le_rfl⟩).2.2.2.2.2.2.2] at hHq
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hq.le).mp hHq
  have hhit : ∃ s ∈ Set.Icc (0 : ℝ) H, running a s = q := by
    exact intermediate_value_Icc H.property.1 hcont ⟨by rw [hr0]; exact hq.le,hqH.le⟩
  let F : Set ℝ := Set.Icc (0 : ℝ) H ∩ (running a) ⁻¹' {q}
  have hFc : IsCompact F := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) Set.inter_subset_left
  have hFn : F.Nonempty := by
    obtain ⟨s,hs,he⟩ := hhit
    exact ⟨s,hs,he⟩
  obtain ⟨h,hh,hmin⟩ := hFc.exists_isMinOn hFn continuousOn_id
  have hhI : h ∈ Set.Icc (0 : ℝ) H := hh.1
  have hhq : running a h = q := hh.2
  have hhpos : 0 < h := by
    by_contra! hn
    have hz : h=0 := le_antisymm hn hhI.1
    rw [hz,hr0] at hhq
    linarith
  have hhT : h < T := hhI.2.trans_lt H.property.2
  have hmono := running_monotone a T ha
  have hle (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) h) : running a s ≤ q := by
    rw [← hhq]
    exact hmono ⟨hs.1,hs.2.trans_lt hhT⟩ ⟨hhI.1,hhT⟩ hs.2
  have hbefore (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) h) : running a s < q := by
    refine lt_of_le_of_ne (hle s ⟨hs.1,hs.2.le⟩) ?_
    intro he
    have hsh : h ≤ s := hmin ⟨⟨hs.1,hs.2.le.trans hhI.2⟩,he⟩
    exact (not_le_of_gt hs.2) hsh
  have hicont : ContinuousOn (instantaneous a) (Set.Icc (0 : ℝ) h) :=
    hLi.continuousOn.mono (Set.Icc_subset_Icc_right hhI.2)
  obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,le_rfl,hhpos.le⟩ hicont
  have hmH : m ∈ Set.Icc (0 : ℝ) H := ⟨hm.1,hm.2.trans hhI.2⟩
  have hrmax : running a h ≤ instantaneous a m := by
    apply csSup_le (hcontrol h hhI).2.2.1
    rintro v ⟨s,hs,z,rfl⟩
    exact (le_csSup (hcontrol s ⟨hs.1,hs.2.trans hhI.2⟩).2.1
      (Set.mem_range_self z)).trans (hmax hs)
  have hmval : instantaneous a m = q := le_antisymm
    (((hcontrol m hmH).2.2.2.2.2.1).trans (hle m hm)) (by rw [← hhq]; exact hrmax)
  have hmh : m=h := by
    by_contra hn
    have hml : m<h := lt_of_le_of_ne hm.2 hn
    have hh' := (hcontrol m hmH).2.2.2.2.2.1
    rw [hmval] at hh'
    exact (not_le_of_gt (hbefore m ⟨hm.1,hml⟩)) hh'
  have hiq : instantaneous a h = q := by simpa only [hmh] using hmval
  refine ⟨h,⟨hhpos,hhT⟩,hhI.2,hhq,hiq,hbefore,hle,?_⟩
  intro c hc
  have hh' : c < instantaneous a h := by rwa [hiq]
  obtain ⟨v,⟨z,rfl⟩,hz⟩ := (lt_csSup_iff (hcontrol h hhI).2.1
    (hcontrol h hhI).1).mp hh'
  exact ⟨z,hz⟩


def dyadic_revised (R : ℝ) (n : ℕ) : ℝ := (2:ℝ)^n*R
theorem reciprocal_log_dyadic_diverges_revised (R c : ℝ) (hR : 2 ≤ R) (hc : 0 < c) :
    ∀ B : ℝ, ∃ N : ℕ,
      B < ∑ i ∈ Finset.range N, c / logWeight (dyadic_revised R (i+1)) := by
  have hRpos : 0 < R := by linarith
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  let K : ℝ := 1 + Real.log R + Real.log 2
  have hK : 0 < K := by dsimp [K]; positivity
  have hcomp (i : ℕ) :
      (c / K) * (1 / ((i : ℝ) + 1)) ≤ c / logWeight (dyadic_revised R (i+1)) := by
    have hi : 1 ≤ (i : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) i; linarith
    have heq : logWeight (dyadic_revised R (i+1)) =
        1 + (((i : ℝ) + 1) * Real.log 2 + Real.log R) := by
      simp [logWeight, dyadic_revised, Real.log_mul (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)) (ne_of_gt hRpos), Real.log_pow, Nat.cast_add, Nat.cast_one]
    have hden : 0 < logWeight (dyadic_revised R (i+1)) := by rw [heq]; positivity
    have hbound : logWeight (dyadic_revised R (i+1)) ≤ K * ((i : ℝ) + 1) := by
      rw [heq]; dsimp [K]; nlinarith [mul_nonneg (show 0 ≤ (i : ℝ) by positivity) hlogR]
    calc
      (c / K) * (1 / ((i : ℝ) + 1)) = c / (K * ((i : ℝ) + 1)) := by rw [div_mul_div_comm]; simp
      _ ≤ c / logWeight (dyadic_revised R (i+1)) := div_le_div_of_nonneg_left (le_of_lt hc) hden hbound
  have ht := Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (div_pos hc hK)
  intro B
  obtain ⟨N, _, hN⟩ := exists_lt_of_tendsto_atTop ht 0 B
  refine ⟨N, hN.trans_le ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => hcomp i)


theorem family_revised {W f₀ T f}
    (hf : LocalClassical W .nonrelativistic f₀ T f)
    (Z : Characteristics .nonrelativistic T f₀ f) :
    CompactLipschitzFamily (fun z t => ‖(Z.flow t z).2-z.2‖) T :=
by
    refine ⟨hf.positive_time, ?_, ?_, ?_⟩
    · intro z
      simp [Z.initial]
    · intro z t ht
      exact norm_nonneg _
    · intro H hH hHT
      obtain ⟨B,hB⟩ := hf.field_bounded H ⟨hH,hHT⟩
      let K : NNReal := ⟨max B 0, le_max_right _ _⟩
      refine ⟨K,?_⟩
      intro z
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      have hODE (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) H) :=
        (Z.momentum u ⟨hu.1,hu.2.trans_lt hHT⟩ z).mono (fun v (hv : v ∈ Set.Icc (0 : ℝ) H) => hv.1)
      have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        hODE (fun u hu => ((hB u hu (Z.flow u z).1).1).trans (le_max_left B 0))
        (convex_Icc (0 : ℝ) H) hy hx
      change dist ‖(Z.flow x z).2-z.2‖ ‖(Z.flow y z).2-z.2‖ ≤ _
      rw [Real.dist_eq]
      have hn := abs_norm_sub_norm_le ((Z.flow x z).2-z.2) ((Z.flow y z).2-z.2)
      rw [sub_sub_sub_cancel_right] at hn
      apply hn.trans
      change ‖(Z.flow x z).2 - (Z.flow y z).2‖ ≤ max B 0 * |x-y|
      simpa only [Real.norm_eq_abs] using hh

theorem telescope_revised (hit : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, (hit (i+1)-hit i)) = hit N-hit 0 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

theorem finite_bound_revised {W f₀ T f}
    (hf : LocalClassical W .nonrelativistic f₀ T f)
    (Z : Characteristics .nonrelativistic T f₀ f) (S ε : ℝ)
    (hS : 0 ≤ S) (hST : S < T) (hε : 0 < ε)
    (himp : ∀ P : ℝ, 2 ≤ P → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t < T →
      (∀ τ ∈ Set.Icc s t, momentumIncrement Z τ ≤ ENNReal.ofReal P) →
      t-s ≤ ε/logWeight P → ∀ z : Phase,
        (∫⁻ τ in Set.Icc s t, ENNReal.ofReal ‖electricField f τ (Z.flow τ z).1‖)
          < ENNReal.ofReal (P/8))
    (N : ℕ) (hN : S < ∑ i ∈ Finset.range N, ε/logWeight (dyadic_revised 4 (i+1))) :
    momentumIncrement Z S ≤ ENNReal.ofReal (dyadic_revised 4 N) := by
  classical
  let a : Phase → ℝ → ℝ := fun z t => ‖(Z.flow t z).2-z.2‖
  have ha : CompactLipschitzFamily a T := family_revised hf Z
  have hpos (n : ℕ) : 0 < dyadic_revised 4 n := by dsimp [dyadic_revised]; positivity
  have htwo (n : ℕ) : dyadic_revised 4 (n+1) = 2*dyadic_revised 4 n := by
    dsimp [dyadic_revised]; rw [pow_succ]; ring
  have hmono (i j : ℕ) (hij : i ≤ j) : dyadic_revised 4 i ≤ dyadic_revised 4 j := by
    dsimp [dyadic_revised]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hij) (by norm_num)
  by_contra hn
  have hlarge : ENNReal.ofReal (dyadic_revised 4 N) < extendedRunning a S := lt_of_not_ge hn
  have hex (n : ℕ) (hn : n ≤ N) := finite_first_hit_revised a T ha
    (⟨S,hS,hST⟩ : Set.Ico (0:ℝ) T) (dyadic_revised 4 n) (hpos n)
    ((ENNReal.ofReal_le_ofReal (hmono n N hn)).trans_lt hlarge)
  let hit : ℕ → ℝ := fun n => if hn : n ≤ N then Classical.choose (hex n hn) else S
  have hh (n : ℕ) (hn : n ≤ N) :
      hit n ∈ Set.Ioo (0:ℝ) T ∧ hit n ≤ S ∧
      running a (hit n) = dyadic_revised 4 n ∧ instantaneous a (hit n) = dyadic_revised 4 n ∧
      (∀ s ∈ Set.Ico (0:ℝ) (hit n), running a s < dyadic_revised 4 n) ∧
      (∀ s ∈ Set.Icc (0:ℝ) (hit n), running a s ≤ dyadic_revised 4 n) ∧
      (∀ c : ℝ, c < dyadic_revised 4 n → ∃ z : Phase, c < a z (hit n)) := by
    simpa only [hit, dif_pos hn] using Classical.choose_spec (hex n hn)
  have hhitmono (n : ℕ) (hn : n+1 ≤ N) : hit n ≤ hit (n+1) := by
    by_contra hnot
    have hs := (hh n (by omega)).2.2.2.2.1 (hit (n+1))
      ⟨(hh (n+1) hn).1.1.le,lt_of_not_ge hnot⟩
    rw [(hh (n+1) hn).2.2.1,htwo n] at hs
    linarith [hpos n]
  have hgap (n : ℕ) (hn : n+1 ≤ N) :
      ε/logWeight (dyadic_revised 4 (n+1)) < hit (n+1)-hit n := by
    have hn0 : n ≤ N := by omega
    obtain ⟨z,hz⟩ := (hh (n+1) hn).2.2.2.2.2.2 _
      (show 3*dyadic_revised 4 (n+1)/4 < dyadic_revised 4 (n+1) by linarith [hpos (n+1)])
    obtain ⟨_,_,K,hKi,hKr,hbounds⟩ := compact_supremum_control a T ha S hS hST
    have hp : a z (hit n) ≤ dyadic_revised 4 n := by
      have hi : a z (hit n) ≤ instantaneous a (hit n) :=
        le_csSup (hbounds (hit n) ⟨(hh n hn0).1.1.le,(hh n hn0).2.1⟩).2.1
          (Set.mem_range_self z)
      rwa [(hh n hn0).2.2.2.1] at hi
    have hgain : dyadic_revised 4 (n+1)/4 <
        ‖(Z.flow (hit (n+1)) z).2-(Z.flow (hit n) z).2‖ := by
      have ht := norm_sub_le_norm_sub_add_norm_sub
        (Z.flow (hit (n+1)) z).2 (Z.flow (hit n) z).2 z.2
      dsimp [a] at hp hz
      rw [htwo n] at hz ⊢
      linarith
    have hP : 2 ≤ dyadic_revised 4 (n+1) := by
      have hm := hmono 0 (n+1) (Nat.zero_le _)
      norm_num [dyadic_revised] at hm ⊢
      linarith
    by_contra hnot
    have hQ : ∀ τ ∈ Set.Icc (hit n) (hit (n+1)),
        momentumIncrement Z τ ≤ ENNReal.ofReal (dyadic_revised 4 (n+1)) := by
      intro τ hτ
      have hτ0 : 0 ≤ τ := (hh n hn0).1.1.le.trans hτ.1
      have hτS : τ ≤ S := hτ.2.trans (hh (n+1) hn).2.1
      have he := (hbounds τ ⟨hτ0,hτS⟩).2.2.2.2.2.2.2
      change extendedRunning a τ ≤ _
      rw [← he]
      exact ENNReal.ofReal_le_ofReal ((hh (n+1) hn).2.2.2.2.2.1 τ ⟨hτ0,hτ.2⟩)
    have hi := himp _ hP _ _ (hh n hn0).1.1.le (hhitmono n hn)
      (hh (n+1) hn).1.2 hQ (le_of_not_gt hnot) z
    have hv := nr_characteristic_variation_revised hf Z (hit n) (hit (n+1))
      (hh n hn0).1.1.le (hhitmono n hn) (hh (n+1) hn).1.2 z
    have hg : ENNReal.ofReal (dyadic_revised 4 (n+1)/8) <
        ENNReal.ofReal ‖(Z.flow (hit (n+1)) z).2-(Z.flow (hit n) z).2‖ :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith [hpos (n+1)])).2 (by linarith [hpos (n+1)])
    exact (not_lt_of_ge (hg.le.trans hv)) hi
  have hsum : (∑ i ∈ Finset.range N, ε/logWeight (dyadic_revised 4 (i+1))) ≤
      ∑ i ∈ Finset.range N, (hit (i+1)-hit i) := by
    exact Finset.sum_le_sum (fun i hi => (hgap i (by have := Finset.mem_range.mp hi; omega)).le)
  have htel : (∑ i ∈ Finset.range N, (hit (i+1)-hit i)) = hit N-hit 0 := by
    exact telescope_revised hit N
  rw [htel] at hsum
  have hz := (hh 0 (Nat.zero_le N)).1.1.le
  have hend := (hh N le_rfl).2.1
  linarith


theorem momentum_endpoint_revised {T f₀ f}
    (Z : Characteristics .nonrelativistic T f₀ f) (S C : ℝ)
    (hS : 0 ≤ S) (hST : S < T) (hC : 0 ≤ C)
    (hb : ∀ r ∈ Set.Ico (0:ℝ) S, momentumIncrement Z r ≤ ENNReal.ofReal C) :
    momentumIncrement Z S ≤ ENNReal.ofReal C := by
  by_cases hz : S = 0
  · subst S
    apply iSup_le
    intro z
    apply iSup_le
    intro t
    have ht : (t : ℝ) = 0 := by have hh := t.property; linarith [hh.1,hh.2]
    simp only [ht,Z.initial,sub_self,norm_zero,ENNReal.ofReal_zero]
    exact zero_le
  have hp : 0 < S := lt_of_le_of_ne hS (Ne.symm hz)
  have hcl : closure (Set.Ico (0:ℝ) S) = Set.Icc (0:ℝ) S := closure_Ico (ne_of_lt hp)
  apply iSup_le
  intro z
  apply iSup_le
  intro t
  apply ENNReal.ofReal_le_ofReal
  have hall : ∀ r ∈ Set.Ico (0:ℝ) S, ‖(Z.flow r z).2-z.2‖ ≤ C := by
    intro r hr
    have hh := (le_iSup_of_le z (le_iSup_of_le (⟨r,⟨hr.1,le_rfl⟩⟩ : Set.Icc (0:ℝ) r) le_rfl)).trans (hb r hr)
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp hh
  have hc : ContinuousOn (fun r => ‖(Z.flow r z).2-z.2‖) (closure (Set.Ico (0:ℝ) S)) := by
    rw [hcl]
    intro r hr
    exact (((Z.momentum r ⟨hr.1,hr.2.trans_lt hST⟩ z).mono
      (fun u hu => hu.1)).continuousWithinAt.sub_const z.2).norm
  exact le_on_closure hall hc continuousOn_const (by rw [hcl]; exact t.property)

theorem local_restrict_revised {W d f₀ T f} (hf : LocalClassical W d f₀ T f)
    (S : ℝ) (hS : 0 < S) (hST : S ≤ T) : LocalClassical W d f₀ S f := by
  have hsub : times S ⊆ times T := fun _ ht => ⟨ht.1, lt_of_lt_of_le ht.2 hST⟩
  exact {
    positive_time := hS
    c1 := hf.c1.mono (fun _ hq => hsub hq)
    nonneg := fun t ht => hf.nonneg t (hsub ht)
    initial := hf.initial
    density_integrable := fun t ht => hf.density_integrable t (hsub ht)
    field_integrable := fun t ht => hf.field_integrable t (hsub ht)
    field_differentiable := fun t ht => hf.field_differentiable t (hsub ht)
    vlasov := fun t ht => hf.vlasov t (hsub ht)
    weighted := fun R hR => hf.weighted R (hsub hR)
    field_continuous := fun R hR => hf.field_continuous R (hsub hR)
    derivative_continuous := fun R hR => hf.derivative_continuous R (hsub hR)
    field_bounded := fun R hR => hf.field_bounded R (hsub hR)
  }

def characteristics_restrict_revised {d T f₀ f} (Z : Characteristics d T f₀ f)
    (U : ℝ) (hUT : U ≤ T) : Characteristics d U f₀ f where
  flow := Z.flow
  initial := Z.initial
  preserve := fun t ht => Z.preserve t ⟨ht.1,ht.2.trans_le hUT⟩
  position := fun t ht => Z.position t ⟨ht.1,ht.2.trans_le hUT⟩
  momentum := fun t ht => Z.momentum t ⟨ht.1,ht.2.trans_le hUT⟩
  transport := fun t ht => Z.transport t ⟨ht.1,ht.2.trans_le hUT⟩

theorem compact_active_momentum_revised (b : ℝ) (hb : 3 < b) (C₀ F M B₀ S : ℝ)
    (hC₀ : 0 ≤ C₀) (hF : 0 ≤ F) (hM : 0 ≤ M) (hB : 0 ≤ B₀) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : Weights, W.b = b → ∀ f₀ T f,
      InitialData W f₀ → LocalClassical W .nonrelativistic f₀ T f → S < T →
      ∀ Z : Characteristics .nonrelativistic T f₀ f, ∀ L : Set Phase,
      MeasurableSet L →
      (∀ z, L.indicator f₀ z ≤ C₀*momentumWeight W z.2) →
      (∀ z, f₀ z ≤ F) →
      (∫⁻ z : Phase, ENNReal.ofReal (L.indicator f₀ z)) ≤ ENNReal.ofReal M →
      (∀ t ∈ Set.Icc (0:ℝ) S, ∀ x,
        ‖electricField f t x-electricField (population Z L) t x‖ ≤ B₀) →
      momentumIncrement Z S ≤ ENNReal.ofReal C := by
  obtain ⟨ε,hε,himp⟩ := HFM.Evolution.Remaining.NRAssembly.Impulse.lemma_6_3_impulse_candidate b hb C₀ F M B₀ hC₀ hF hM hB
  obtain ⟨N,hN⟩ := reciprocal_log_dyadic_diverges_revised 4 ε (by norm_num) hε S
  refine ⟨dyadic_revised 4 N,by dsimp [dyadic_revised]; positivity,?_⟩
  intro W hW f₀ T f h₀ hf hST Z L hL henv hbound hmass hrem
  apply momentum_endpoint_revised Z S (dyadic_revised 4 N) hS hST (by dsimp [dyadic_revised]; positivity)
  intro r hr
  let U := (r+S)/2
  have hU : 0 < U := by dsimp [U]; linarith [hr.1,hr.2]
  have hrU : r < U := by dsimp [U]; linarith [hr.2]
  have hUS : U ≤ S := by dsimp [U]; linarith [hr.2]
  have hUT : U ≤ T := hUS.trans hST.le
  let ZU := characteristics_restrict_revised Z U hUT
  have hfU := local_restrict_revised hf U hU hUT
  let A : ActivePopulation W f₀ U f ZU C₀ F M B₀ := {
    labels := L
    measurable := hL
    initial_envelope := henv
    initial_bound := hbound
    mass_bound := hmass
    remainder_bound := fun t ht x => hrem t ⟨ht.1,ht.2.le.trans hUS⟩ x }
  have hh := finite_bound_revised hfU ZU r ε hr.1 hrU hε
    (himp W hW f₀ U f h₀ hfU ZU A) N (hr.2.trans hN)
  exact hh

theorem lemma_6_4_candidate_value (W : Weights) (χ : Cutoff) (B : ℝ) (hB : 0 ≤ B)
    (S : ℝ) (hS : 0 ≤ S) :
    ∃ R₀ C : ℝ, 1 ≤ R₀ ∧ 0 ≤ C ∧ ∀ f₀ : Phase → ℝ,
      InitialData W f₀ →
      (∀ z, |f₀ z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
      (2 * ∫⁻ z in {z : Phase | ‖z.1‖ ≤ R₀}, ENNReal.ofReal (f₀ z)) < ⊤ ∧
      ∀ N : ℝ, 1 ≤ N → ∀ T : ℝ, S < T → ∀ f : Distribution,
      LocalClassical W .nonrelativistic (truncatedData χ f₀ N) T f →
      ∀ Z : Characteristics .nonrelativistic T (truncatedData χ f₀ N) f,
        (∫⁻ z in activeLabels Z S R₀, ENNReal.ofReal (truncatedData χ f₀ N z)) ≤
          2 * ∫⁻ z in {z : Phase | ‖z.1‖ ≤ R₀}, ENNReal.ofReal (f₀ z) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) S, ∀ x,
          ‖electricField (population Z (activeLabels Z S R₀)ᶜ) t x‖ ≤ C) ∧
        momentumIncrement Z S ≤ ENNReal.ofReal C := by
  obtain ⟨R,E,hR,hE,hmass⟩ := mass_and_remainder_uniform_revised W χ B S hB hS
  obtain ⟨M,hM,hcore⟩ := uniform_core_mass_value W B R hB
  obtain ⟨C,hC,hQ⟩ := compact_active_momentum_revised W.b W.b_gt B B M E S hB hB hM hE hS
  refine ⟨R,max C E,hR,le_trans hC (le_max_left _ _),?_⟩
  intro f₀ h₀ he
  refine ⟨core_mass_finite_revised W f₀ h₀ B R hB he,?_⟩
  intro N hN T hST f hf Z
  obtain ⟨hm,hr⟩ := hmass f₀ h₀ he N hN T hST f hf Z
  have hL := active_labels_measurable_revised Z S R hS hST
  have h₀N := cutoff_initial_real_revised W χ f₀ h₀ N hN
  have hf0 (z : Phase) : truncatedData χ f₀ N z ≤ f₀ z := by
    exact mul_le_of_le_one_left (h₀.2.1 z)
      (χ.le_one _ (div_nonneg (norm_nonneg _) (by linarith)))
  have hen (z : Phase) : truncatedData χ f₀ N z ≤ B*momentumWeight W z.2 := by
    have hp : 0 ≤ momentumWeight W z.2 := Real.rpow_nonneg (by unfold gamma bracket; positivity) _
    exact ((hf0 z).trans ((le_abs_self _).trans (he z))).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hB (spatial_weight_le_one_revised W z.1)) hp)
  have hi (z : Phase) : (activeLabels Z S R).indicator (truncatedData χ f₀ N) z ≤ B*momentumWeight W z.2 := by
    by_cases hz : z ∈ activeLabels Z S R
    · simpa only [Set.indicator_of_mem hz] using hen z
    · simp only [Set.indicator_of_notMem hz]
      exact mul_nonneg hB (Real.rpow_nonneg (by unfold gamma bracket; positivity) _)
  have hb (z : Phase) : truncatedData χ f₀ N z ≤ B := by
    apply (hen z).trans
    apply mul_le_of_le_one_right hB
    exact Real.rpow_le_one_of_one_le_of_nonpos (by
      change 1 ≤ bracket z.2
      unfold bracket
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith [sq_nonneg ‖z.2‖]) (by linarith [W.b_gt])
  have hmi : (∫⁻ z : Phase, ENNReal.ofReal ((activeLabels Z S R).indicator (truncatedData χ f₀ N) z)) ≤ ENNReal.ofReal M := by
    have heq : (∫⁻ z : Phase, ENNReal.ofReal ((activeLabels Z S R).indicator (truncatedData χ f₀ N) z)) =
        ∫⁻ z in activeLabels Z S R, ENNReal.ofReal (truncatedData χ f₀ N z) := by
      rw [← lintegral_indicator hL]
      apply lintegral_congr
      intro z
      by_cases hz : z ∈ activeLabels Z S R <;> simp [hz]
    rw [heq]
    exact hm.trans (hcore f₀ h₀ he)
  have hrem : ∀ t ∈ Set.Icc (0:ℝ) S, ∀ x,
      ‖electricField f t x-electricField (population Z (activeLabels Z S R)) t x‖ ≤ E := by
    intro t ht x
    rw [population_field_split_revised h₀N hf Z _ hL t ⟨ht.1,ht.2.trans_lt hST⟩ x]
    simpa only [add_sub_cancel_left] using hr t ht x
  have hq := hQ W rfl _ T f h₀N hf hST Z _ hL hi hb hmi hrem
  refine ⟨hm,?_,hq.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩
  intro t ht x
  exact (hr t ht x).trans (le_max_right _ _)


end HFM.Evolution.Remaining.NRAssembly.Active64
