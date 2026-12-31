import HFM.Framework.LocalConstructionSupport
noncomputable section
open MeasureTheory
namespace HFM.Revised
theorem coulomb_difference_on_ball (x y : Space) (r : ℝ)
    (hr : 0 < r) (hx : 2*r ≤ ‖x‖) (hy : ‖y-x‖ < r) :
    ‖coulomb y - coulomb x‖ ≤ (4 * (r^3)⁻¹) * ‖y-x‖ := by
  have hd (z : Space) (hz : z ∈ Metric.ball x r) : r < ‖z‖ := by
    have hh := norm_sub_le x z
    have he : ‖x-z‖ < r := by simpa [Metric.mem_ball,dist_eq_norm,norm_sub_rev] using hz
    have ht : ‖x‖ ≤ ‖z‖ + ‖x-z‖ := by simpa [norm_sub_rev] using norm_le_insert z x
    linarith
  have hdiff (z : Space) (hz : z ∈ Metric.ball x r) : DifferentiableAt ℝ coulomb z :=
    (HFM.F03Kernel.hasFDerivAt_coulomb z (norm_pos_iff.mp (hr.trans (hd z hz)))).differentiableAt
  have hbound (z : Space) (hz : z ∈ Metric.ball x r) :
      ‖fderiv ℝ coulomb z‖ ≤ 4 * (r^3)⁻¹ := by
    rw [(HFM.F03Kernel.hasFDerivAt_coulomb z (norm_pos_iff.mp (hr.trans (hd z hz)))).fderiv]
    apply (HFM.F03Kernel.norm_coulombDerivative_le z (norm_pos_iff.mp (hr.trans (hd z hz)))).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (inv_le_inv₀ (pow_pos (hr.trans (hd z hz)) 3) (pow_pos hr 3)).2 (pow_le_pow_left₀ hr.le (hd z hz).le 3)
  exact (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hdiff z hz)) hbound
    (Metric.mem_ball_self hr) (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
theorem coulomb_near_radial_integral (r : ℝ) (hr : 0 < r) :
      Integrable (fun z : Space => (Set.Icc 0 r).indicator (fun _ : ℝ => (1:ℝ)) ‖z‖ / ‖z‖ ^ 2) ∧
      (∫ z : Space, (Set.Icc 0 r).indicator (fun _ : ℝ => (1:ℝ)) ‖z‖ / ‖z‖ ^ 2) = 4 * Real.pi * r := by
    let F : ℝ → ℝ := (Set.Icc 0 r).indicator (fun _ => 1)
    have hi : Integrable F := by
      apply (integrable_indicator_iff measurableSet_Icc).2
      exact (continuous_const : Continuous (fun _ : ℝ => (1:ℝ))).integrableOn_Icc
    refine ⟨radial_kernel_integrable F hi.integrableOn, ?_⟩
    rw [radial_kernel_integral F, setIntegral_indicator measurableSet_Icc]
    have he : Set.Ici (0:ℝ) ∩ Set.Icc 0 r = Set.Icc 0 r := Set.inter_eq_right.mpr (fun _ h => h.1)
    rw [he]
    simp [Real.volume_Icc, Measure.real, hr.le]

theorem coulomb_middle_radial_integral (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
      Integrable (fun z : Space => (Set.Icc r 1).indicator (fun t : ℝ => t⁻¹) ‖z‖ / ‖z‖ ^ 2) ∧
      (∫ z : Space, (Set.Icc r 1).indicator (fun t : ℝ => t⁻¹) ‖z‖ / ‖z‖ ^ 2) = 4 * Real.pi * |Real.log r| := by
    let F : ℝ → ℝ := (Set.Icc r 1).indicator (fun t : ℝ => t⁻¹)
    have hic : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Icc r 1) :=
      (continuousOn_id.inv₀ (fun t ht => ne_of_gt (hr.trans_le ht.1))).integrableOn_Icc
    have hi : Integrable F := (integrable_indicator_iff measurableSet_Icc).2 hic
    refine ⟨radial_kernel_integrable F hi.integrableOn, ?_⟩
    rw [radial_kernel_integral F, setIntegral_indicator measurableSet_Icc]
    have he : Set.Ici (0:ℝ) ∩ Set.Icc r 1 = Set.Icc r 1 :=
      Set.inter_eq_right.mpr (fun _ h => le_trans hr.le h.1)
    rw [he, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr1,
      integral_inv_of_pos hr (by norm_num)]
    rw [one_div, Real.log_inv, abs_of_nonpos (Real.log_nonpos hr.le hr1)]

theorem coulomb_far_difference (x y : Space) (δ : ℝ)
    (hδ : 0 < δ) (hx : 4*δ < ‖x‖) (hy : ‖y-x‖ ≤ 2*δ) :
    ‖coulomb y - coulomb x‖ ≤ 64 * δ * (‖x‖^3)⁻¹ := by
  have hx0 : 0 < ‖x‖ := by linarith
  have hh := coulomb_difference_on_ball x y (‖x‖/2) (by positivity)
    (by linarith) (by linarith)
  have he : 4 * ((‖x‖/2)^3)⁻¹ * (2*δ) = 64*δ*(‖x‖^3)⁻¹ := by
    field_simp
    <;> ring
  exact hh.trans ((mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq he)
def nearWeight (r : ℝ) (x : Space) : ℝ :=
  (Set.Icc 0 r).indicator (fun _ : ℝ => (1:ℝ)) ‖x‖ / ‖x‖^2
def middleWeight (r : ℝ) (x : Space) : ℝ :=
  (Set.Icc r 1).indicator (fun t : ℝ => t⁻¹) ‖x‖ / ‖x‖^2

theorem kernel_split_majorant (x y : Space) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ < 1/8) (hxy : ‖y-x‖ ≤ 2*δ) :
    ‖coulomb x - coulomb y‖ ≤
      nearWeight (6*δ) x + nearWeight (6*δ) y +
      64*δ*middleWeight (4*δ) x + 64*δ*‖coulomb x‖ := by
  have hn (z : Space) : 0 ≤ nearWeight (6*δ) z := by
    unfold nearWeight
    exact div_nonneg (Set.indicator_nonneg (fun _ _ => by norm_num) _) (sq_nonneg _)
  have hm : 0 ≤ middleWeight (4*δ) x := by
    unfold middleWeight
    exact div_nonneg (Set.indicator_nonneg (fun t ht => inv_nonneg.mpr (by have := ht.1; linarith)) _) (sq_nonneg _)
  have hx0 := norm_nonneg x
  by_cases hx : ‖x‖ ≤ 4*δ
  · have hy : ‖y‖ ≤ 6*δ := by
      have hh : ‖y‖ ≤ ‖x‖ + ‖y-x‖ := by simpa [norm_sub_rev] using norm_le_insert x y
      linarith
    have hnx : nearWeight (6*δ) x = ‖coulomb x‖ := by
      rw [nearWeight, Set.indicator_of_mem (show ‖x‖ ∈ Set.Icc 0 (6*δ) by constructor <;> linarith),
        HFM.F03Kernel.norm_coulomb, one_div]
    have hny : nearWeight (6*δ) y = ‖coulomb y‖ := by
      rw [nearWeight, Set.indicator_of_mem (show ‖y‖ ∈ Set.Icc 0 (6*δ) from ⟨norm_nonneg _,hy⟩),
        HFM.F03Kernel.norm_coulomb, one_div]
    rw [hnx,hny]
    have hh := norm_sub_le (coulomb x) (coulomb y)
    nlinarith [mul_nonneg (by positivity : 0 ≤ 64*δ) hm,
      mul_nonneg (by positivity : 0 ≤ 64*δ) (norm_nonneg (coulomb x))]
  · have hh := coulomb_far_difference x y δ hδ (lt_of_not_ge hx) hxy
    rw [norm_sub_rev] at hh
    by_cases hx1 : ‖x‖ ≤ 1
    · have he : middleWeight (4*δ) x = (‖x‖^3)⁻¹ := by
        rw [middleWeight, Set.indicator_of_mem (show ‖x‖ ∈ Set.Icc (4*δ) 1 from ⟨(lt_of_not_ge hx).le,hx1⟩)]
        field_simp
        <;> ring
      rw [he]
      nlinarith [hn x,hn y,mul_nonneg (by positivity : 0 ≤ 64*δ) (norm_nonneg (coulomb x))]
    · have hxpos : 0 < ‖x‖ := by linarith
      have hp : (‖x‖^3)⁻¹ ≤ (‖x‖^2)⁻¹ :=
        (inv_le_inv₀ (by positivity) (by positivity)).2 (by nlinarith [sq_nonneg ‖x‖])
      have hc : ‖coulomb x - coulomb y‖ ≤ 64*δ*‖coulomb x‖ := by
        rw [HFM.F03Kernel.norm_coulomb]
        exact hh.trans (mul_le_mul_of_nonneg_left hp (by positivity))
      nlinarith [hn x,hn y,mul_nonneg (by positivity : 0 ≤ 64*δ) hm]
theorem nearWeight_measurable (r : ℝ) : Measurable (nearWeight r) := by
  have hm : MeasurableSet (Set.Icc (0:ℝ) r) := measurableSet_Icc
  unfold nearWeight
  fun_prop
theorem nearWeight_nonneg (r : ℝ) (x : Space) : 0 ≤ nearWeight r x :=
  div_nonneg (Set.indicator_nonneg (fun _ _ => by norm_num) _) (sq_nonneg _)
theorem middleWeight_measurable (r : ℝ) : Measurable (middleWeight r) := by
  have hm : MeasurableSet (Set.Icc r (1:ℝ)) := measurableSet_Icc
  unfold middleWeight
  fun_prop
theorem middleWeight_nonneg (r : ℝ) (hr : 0 ≤ r) (x : Space) : 0 ≤ middleWeight r x :=
  div_nonneg (Set.indicator_nonneg (fun t ht => inv_nonneg.mpr (hr.trans ht.1)) _) (sq_nonneg _)



theorem phase_coulomb_integrable (u : Phase → ℝ) (x : Space)
    (hu : Continuous u) (hn : ∀ z, 0 ≤ u z)
    (hi : ∀ y, Integrable (fun p : Space => u (y,p)))
    (ha : Integrable (fun y : Space => ‖(∫ p : Space, u (y,p)) • coulomb (x-y)‖)) :
    Integrable (fun z : Phase => u z • coulomb (x-z.1)) := by
  have hm : Measurable (fun z : Phase => u z • coulomb (x-z.1)) := by
    unfold coulomb
    fun_prop
  change Integrable (fun z : Space × Space => u z • coulomb (x-z.1)) ((volume : Measure Space).prod volume)
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  refine ⟨ae_of_all _ (fun y => (hi y).smul_const (coulomb (x-y))), ?_⟩
  apply ha.congr
  filter_upwards [] with y
  symm
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hn _)]
  rw [integral_mul_const,
    abs_of_nonneg (integral_nonneg (fun p => hn (y,p)))]
theorem phase_coulomb_representation (u : Phase → ℝ) (x : Space)
    (hu : Continuous u) (hn : ∀ z, 0 ≤ u z)
    (hi : ∀ y, Integrable (fun p : Space => u (y,p)))
    (ha : Integrable (fun y : Space => ‖(∫ p : Space, u (y,p)) • coulomb (x-y)‖)) :
    (∫ z : Phase, u z • coulomb (x-z.1)) =
      ∫ y : Space, (∫ p : Space, u (y,p)) • coulomb (x-y) := by
  have hp := phase_coulomb_integrable u x hu hn hi ha
  change Integrable _ ((volume : Measure Space).prod volume) at hp
  change (∫ z : Phase, u z • coulomb (x-z.1) ∂((volume : Measure Space).prod volume)) = _
  rw [integral_prod _ hp]
  congr 1
  funext y
  exact integral_smul_const (fun p : Space => u (y,p)) (coulomb (x-y))
theorem coulomb_pushforward (u u₀ : Phase → ℝ) (X : Phase ≃ᵐ Phase)
    (hX : MeasurePreserving X (volume : Measure Phase) volume)
    (htransport : ∀ z, u (X z) = u₀ z) (x : Space) :
    (∫ z : Phase, u z • coulomb (x-z.1)) =
      ∫ z : Phase, u₀ z • coulomb (x-(X z).1) := by
  rw [← hX.integral_comp' (fun z : Phase => u z • coulomb (x-z.1))]
  simp only [htransport]
theorem phase_nonnegative_test_integral (u : Phase → ℝ) (k : Space → ℝ)
    (hu : Continuous u) (hn : ∀ z, 0 ≤ u z) (hk : Measurable k)
    (hkn : ∀ y, 0 ≤ k y)
    (hi : ∀ y, Integrable (fun p : Space => u (y,p)))
    (ha : Integrable (fun y : Space => (∫ p : Space, u (y,p)) * k y)) :
    Integrable (fun z : Phase => u z * k z.1) ∧
      (∫ z : Phase, u z * k z.1) =
        ∫ y : Space, (∫ p : Space, u (y,p)) * k y := by
  have hm : Measurable (fun z : Phase => u z * k z.1) :=
    hu.measurable.mul (hk.comp measurable_fst)
  have hp : Integrable (fun z : Phase => u z * k z.1) := by
    change Integrable _ ((volume : Measure Space).prod volume)
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    refine ⟨ae_of_all _ (fun y => (hi y).mul_const (k y)), ?_⟩
    apply ha.congr
    filter_upwards [] with y
    simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hn _) (hkn _)),
      integral_mul_const]
  refine ⟨hp, ?_⟩
  change Integrable _ ((volume : Measure Space).prod volume) at hp
  change (∫ z : Phase, u z * k z.1 ∂((volume : Measure Space).prod volume)) = _
  rw [integral_prod _ hp]
  simp only [integral_mul_const]
theorem nonnegative_test_pushforward (u u₀ : Phase → ℝ) (X : Phase ≃ᵐ Phase)
    (hX : MeasurePreserving X (volume : Measure Phase) volume)
    (htransport : ∀ z, u (X z) = u₀ z) (k : Space → ℝ) :
    (∫ z : Phase, u z * k z.1) =
      ∫ z : Phase, u₀ z * k (X z).1 := by
  rw [← hX.integral_comp' (fun z : Phase => u z * k z.1)]
  simp only [htransport]
theorem test_pushforward_integrable (u u₀ : Phase → ℝ) (X : Phase ≃ᵐ Phase)
    (hX : MeasurePreserving X (volume : Measure Phase) volume)
    (htransport : ∀ z, u (X z) = u₀ z) (k : Space → ℝ)
    (hi : Integrable (fun z : Phase => u z * k z.1)) :
    Integrable (fun z : Phase => u₀ z * k (X z).1) := by
  have hh := (hX.integrable_comp_emb X.measurableEmbedding).mpr hi
  change Integrable (fun z : Phase => u (X z) * k (X z).1) at hh
  simpa only [Function.comp_apply, htransport] using hh



theorem density_test_integral_bound (u : Phase → ℝ) (k : Space → ℝ) (B : ℝ)
    (hu : Continuous u) (hn : ∀ z, 0 ≤ u z)
    (hi : ∀ y, Integrable (fun p : Space => u (y,p)))
    (hb : ∀ y, (∫ p : Space, u (y,p)) ≤ B)
    (hk : Integrable k) (hkn : ∀ y, 0 ≤ k y) :
    Integrable (fun y => (∫ p : Space, u (y,p)) * k y) ∧
      (∫ y, (∫ p : Space, u (y,p)) * k y) ≤ B * ∫ y, k y := by
  have hρn (y : Space) : 0 ≤ ∫ p : Space, u (y,p) :=
    integral_nonneg (fun p => hn (y,p))
  have hB : 0 ≤ B := (hρn 0).trans (hb 0)
  have hm : AEStronglyMeasurable (fun y => ∫ p : Space, u (y,p)) volume :=
    hu.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hh : Integrable (fun y => (∫ p : Space, u (y,p)) * k y) := by
    apply (hk.const_mul B).mono' (hm.mul hk.aestronglyMeasurable)
    filter_upwards [] with y
    change ‖(∫ p : Space, u (y,p)) * k y‖ ≤ B * k y
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hρn _) (hkn _))]
    exact mul_le_mul_of_nonneg_right (hb _) (hkn _)
  refine ⟨hh, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono hh (hk.const_mul B) (fun y => mul_le_mul_of_nonneg_right (hb _) (hkn _))
theorem translated_density_test_bound (u : Phase → ℝ) (k : Space → ℝ) (B : ℝ)
    (hu : Continuous u) (hn : ∀ z, 0 ≤ u z)
    (hi : ∀ y, Integrable (fun p : Space => u (y,p)))
    (hb : ∀ y, (∫ p : Space, u (y,p)) ≤ B)
    (hk : Integrable k) (hkn : ∀ y, 0 ≤ k y) (x : Space) :
    Integrable (fun y => (∫ p : Space, u (y,p)) * k (x-y)) ∧
      (∫ y, (∫ p : Space, u (y,p)) * k (x-y)) ≤ B * ∫ y, k y := by
  have hh := density_test_integral_bound u (fun y => k (x-y)) B hu hn hi hb
    (hk.comp_sub_left x) (fun y => hkn _)
  rw [integral_sub_left_eq_self k volume x] at hh
  exact hh
theorem transported_test_bound (u u₀ : Phase → ℝ) (X : Phase ≃ᵐ Phase)
    (hX : MeasurePreserving X (volume : Measure Phase) volume)
    (htransport : ∀ z, u (X z) = u₀ z)
    (hu : Continuous u) (hn : ∀ z, 0 ≤ u z)
    (hi : ∀ y, Integrable (fun p : Space => u (y,p)))
    (B : ℝ) (hb : ∀ y, (∫ p : Space, u (y,p)) ≤ B)
    (k : Space → ℝ) (hk : Integrable k) (hkm : Measurable k)
    (hkn : ∀ y, 0 ≤ k y) (x : Space) :
    Integrable (fun z : Phase => u₀ z * k (x-(X z).1)) ∧
      (∫ z : Phase, u₀ z * k (x-(X z).1)) ≤ B * ∫ y, k y := by
  have hd := translated_density_test_bound u k B hu hn hi hb hk hkn x
  have hp := phase_nonnegative_test_integral u (fun y => k (x-y)) hu hn
    (hkm.comp (measurable_const.sub measurable_id)) (fun y => hkn _) hi hd.1
  refine ⟨test_pushforward_integrable u u₀ X hX htransport (fun y => k (x-y)) hp.1, ?_⟩
  rw [← nonnegative_test_pushforward u u₀ X hX htransport (fun y => k (x-y)), hp.2]
  exact hd.2
theorem transported_near_bound (u u₀ : Phase → ℝ) (X : Phase ≃ᵐ Phase)
    (hX : MeasurePreserving X (volume : Measure Phase) volume)
    (htransport : ∀ z, u (X z) = u₀ z)
    (hu : Continuous u) (hn : ∀ z, 0 ≤ u z)
    (hi : ∀ y, Integrable (fun p : Space => u (y,p)))
    (B : ℝ) (hb : ∀ y, (∫ p : Space, u (y,p)) ≤ B)
    (r : ℝ) (hr : 0 < r) (x : Space) :
    Integrable (fun z : Phase => u₀ z * nearWeight r (x-(X z).1)) ∧
      (∫ z : Phase, u₀ z * nearWeight r (x-(X z).1)) ≤ B*(4*Real.pi*r) := by
  have hh := transported_test_bound u u₀ X hX htransport hu hn hi B hb
    (nearWeight r) (coulomb_near_radial_integral r hr).1
    (nearWeight_measurable r) (nearWeight_nonneg r) x
  simpa only [nearWeight, (coulomb_near_radial_integral r hr).2] using hh

theorem transported_middle_bound (u u₀ : Phase → ℝ) (X : Phase ≃ᵐ Phase)
    (hX : MeasurePreserving X (volume : Measure Phase) volume)
    (htransport : ∀ z, u (X z) = u₀ z)
    (hu : Continuous u) (hn : ∀ z, 0 ≤ u z)
    (hi : ∀ y, Integrable (fun p : Space => u (y,p)))
    (B : ℝ) (hb : ∀ y, (∫ p : Space, u (y,p)) ≤ B)
    (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (x : Space) :
    Integrable (fun z : Phase => u₀ z * middleWeight r (x-(X z).1)) ∧
      (∫ z : Phase, u₀ z * middleWeight r (x-(X z).1)) ≤ B*(4*Real.pi*|Real.log r|) := by
  have hh := transported_test_bound u u₀ X hX htransport hu hn hi B hb
    (middleWeight r) (coulomb_middle_radial_integral r hr hr1).1
    (middleWeight_measurable r) (middleWeight_nonneg r hr.le) x
  simpa only [middleWeight, (coulomb_middle_radial_integral r hr hr1).2] using hh
theorem transported_coulomb_norm_bound (u u₀ : Phase → ℝ) (X : Phase ≃ᵐ Phase)
    (hX : MeasurePreserving X (volume : Measure Phase) volume)
    (htransport : ∀ z, u (X z) = u₀ z)
    (hu : Continuous u) (hn : ∀ z, 0 ≤ u z)
    (hi : ∀ y, Integrable (fun p : Space => u (y,p)))
    (x : Space) (B : ℝ)
    (ha : Integrable (fun y : Space => ‖(∫ p : Space, u (y,p)) • coulomb (x-y)‖))
    (hb : (∫ y : Space, ‖(∫ p : Space, u (y,p)) • coulomb (x-y)‖) ≤ B) :
    Integrable (fun z : Phase => u₀ z * ‖coulomb (x-(X z).1)‖) ∧
      (∫ z : Phase, u₀ z * ‖coulomb (x-(X z).1)‖) ≤ B := by
  have he : (fun y : Space => (∫ p : Space, u (y,p)) * ‖coulomb (x-y)‖) =
      (fun y : Space => ‖(∫ p : Space, u (y,p)) • coulomb (x-y)‖) := by
    funext y
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun p => hn (y,p)))]
  have hp := phase_nonnegative_test_integral u (fun y => ‖coulomb (x-y)‖) hu hn
    (by unfold coulomb; fun_prop) (fun y => norm_nonneg _) hi (by rw [he]; exact ha)
  refine ⟨test_pushforward_integrable u u₀ X hX htransport (fun y => ‖coulomb (x-y)‖) hp.1, ?_⟩
  rw [← nonnegative_test_pushforward u u₀ X hX htransport (fun y => ‖coulomb (x-y)‖), hp.2, he]
  exact hb
theorem integral_coupling_majorant (u₀ : Phase → ℝ) (X Y : Phase → Space)
    (x y : Space) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1/8)
    (hn : ∀ z, 0 ≤ u₀ z) (hdisp : ∀ z, ‖(y-Y z)-(x-X z)‖ ≤ 2*δ)
    (hI : Integrable (fun z => u₀ z • coulomb (x-X z)))
    (hJ : Integrable (fun z => u₀ z • coulomb (y-Y z)))
    (hN : Integrable (fun z => u₀ z * nearWeight (6*δ) (x-X z)))
    (hM : Integrable (fun z => u₀ z * nearWeight (6*δ) (y-Y z)))
    (hL : Integrable (fun z => u₀ z * middleWeight (4*δ) (x-X z)))
    (hF : Integrable (fun z => u₀ z * ‖coulomb (x-X z)‖)) :
    ‖(∫ z, u₀ z • coulomb (x-X z)) - ∫ z, u₀ z • coulomb (y-Y z)‖ ≤
      (∫ z, u₀ z * nearWeight (6*δ) (x-X z)) +
      (∫ z, u₀ z * nearWeight (6*δ) (y-Y z)) +
      64*δ*(∫ z, u₀ z * middleWeight (4*δ) (x-X z)) +
      64*δ*(∫ z, u₀ z * ‖coulomb (x-X z)‖) := by
  rw [← integral_sub hI hJ]
  have hmaj := ((hN.add hM).add (hL.const_mul (64*δ))).add (hF.const_mul (64*δ))
  calc
    _ ≤ ∫ z, ‖u₀ z • coulomb (x-X z) - u₀ z • coulomb (y-Y z)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, (u₀ z * nearWeight (6*δ) (x-X z) +
        u₀ z * nearWeight (6*δ) (y-Y z) +
        64*δ*(u₀ z * middleWeight (4*δ) (x-X z)) +
        64*δ*(u₀ z * ‖coulomb (x-X z)‖)) := by
      apply integral_mono (hI.sub hJ).norm hmaj
      intro z
      simp only [Pi.add_apply, Pi.sub_apply] at *
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hn z)]
      have hh := mul_le_mul_of_nonneg_left
        (kernel_split_majorant (x-X z) (y-Y z) δ hδ hδ1 (hdisp z)) (hn z)
      nlinarith [hh]
    _ = _ := by
      change (∫ z, (((fun z => u₀ z * nearWeight (6*δ) (x-X z)) + (fun z => u₀ z * nearWeight (6*δ) (y-Y z))) + (fun z => 64*δ*(u₀ z * middleWeight (4*δ) (x-X z)))) z + (fun z => 64*δ*(u₀ z * ‖coulomb (x-X z)‖)) z) = _
      rw [integral_add ((hN.add hM).add (hL.const_mul (64*δ))) (hF.const_mul (64*δ))]
      congr 1
      · change (∫ z, ((fun z => u₀ z * nearWeight (6*δ) (x-X z)) + (fun z => u₀ z * nearWeight (6*δ) (y-Y z))) z + (fun z => 64*δ*(u₀ z * middleWeight (4*δ) (x-X z))) z) = _
        rw [integral_add (hN.add hM) (hL.const_mul (64*δ)), integral_const_mul]
        congr 1
        simpa only [Pi.add_apply] using integral_add hN hM
      · exact integral_const_mul _ _
end HFM.Revised
