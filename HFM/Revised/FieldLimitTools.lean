import HFM.Revised.LimitIdentification
import HFM.Revised
import HFM.Revised.HolderField
import HFM.Revised.FieldCompact

noncomputable section
open MeasureTheory
namespace HFM.Revised

open scoped Topology
open Filter

private theorem small_power_coefficient (K p eta : ℝ) (hp : 0 < p) (he : 0 < eta) :
    ∃ delta : ℝ, 0 < delta ∧ K * delta ^ p < eta := by
  have hc : ContinuousAt (fun d : ℝ => K * d ^ p) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 p (Or.inr hp.le))
  have ht : Tendsto (fun d : ℝ => K * d ^ p) (nhds 0) (nhds 0) := by
    simpa only [ContinuousAt, Real.zero_rpow hp.ne', mul_zero] using hc
  have hh := (Metric.tendsto_nhds.mp ht eta he)
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨r/2, by positivity, ?_⟩
  have hd : dist (r/2) (0:ℝ) < r := by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith
  have := hh hd
  exact (le_abs_self _).trans_lt (by simpa [Real.dist_eq,sub_zero] using this)

private def lowerWeights (W : Exponents) : Weights :=
  ⟨(1+W.a)/2, W.b, 0, by linarith [W.a_gt], W.b_gt, le_refl 0⟩

private theorem difference_envelope (W : Exponents) (M delta : ℝ)
    (hM : 0 ≤ M) (hd : 0 ≤ delta)
    (rho sigma : Space → ℝ)
    (hr : F03Field.DensityControl W.legacy M rho)
    (hs : F03Field.DensityControl W.legacy M sigma)
    (hdiff : ∀ x, |rho x-sigma x| ≤ delta) :
    ∀ x, |rho x-sigma x| ≤
      (2*M)^(((1+W.a)/2)/W.a) * delta^(1-((1+W.a)/2)/W.a) *
        HFM.spatialWeight (lowerWeights W) x := by
  have ha : 0 < W.a := by linarith [W.a_gt]
  have ht : 0 < ((1+W.a)/2)/W.a := div_pos (by linarith [W.a_gt]) ha
  have ht1 : ((1+W.a)/2)/W.a < 1 := (div_lt_one ha).2 (by linarith [W.a_gt])
  have he (x : Space) : |rho x-sigma x| ≤ (2*M)*bracket x^(-W.a) := by
    have h := abs_sub (rho x) (sigma x)
    have h1 := hr.envelope x
    have h2 := hs.envelope x
    simp [HFM.spatialWeight, Exponents.legacy] at h1 h2
    linarith
  have hh := density_envelope_interpolation W.a _ (2*M) delta
    (fun x => rho x-sigma x) ha ht ht1 (by positivity) hd he hdiff
  intro x
  have ex : ((1+W.a)/2)/W.a*W.a = (1+W.a)/2 := div_mul_cancel₀ _ ha.ne'
  simpa [HFM.spatialWeight,lowerWeights,ex] using hh x

private theorem difference_control (W : Weights) (M : ℝ) (hM : 0 ≤ M)
    (W₀ : Weights) (M₀ : ℝ) (rho sigma : Space → ℝ)
    (hr : F03Field.DensityControl W₀ M₀ rho)
    (hs : F03Field.DensityControl W₀ M₀ sigma)
    (he : ∀ x, |rho x-sigma x| ≤ M*HFM.spatialWeight W x) :
    F03Field.DensityControl W M (fun x => rho x-sigma x) := by
  obtain ⟨A,hA⟩ := hr.gradient_bounded
  obtain ⟨B,hB⟩ := hs.gradient_bounded
  refine ⟨hM,hr.c1.sub hs.c1,he,⟨A+B,?_⟩⟩
  rintro _ ⟨x,rfl⟩
  change ‖fderiv ℝ (rho-sigma) x‖ ≤ A+B
  rw [fderiv_sub (hr.c1.differentiable (by norm_num) x) (hs.c1.differentiable (by norm_num) x)]
  exact (norm_sub_le _ _).trans (add_le_add (hA ⟨x,rfl⟩) (hB ⟨x,rfl⟩))

private theorem field_sub_identity (W : Weights) (M : ℝ) (rho sigma : Space → ℝ)
    (hr : F03Field.DensityControl W M rho)
    (hs : F03Field.DensityControl W M sigma) :
    F03Field.field (fun x => rho x-sigma x) =
      fun x => F03Field.field rho x-F03Field.field sigma x := by
  funext x
  rw [F03Field.field,F03Field.field,F03Field.field, ← integral_sub
    (F03Field.field_absolute_convergence W M rho hr x)
    (F03Field.field_absolute_convergence W M sigma hs x)]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [sub_smul]


theorem measurable_field_value_uniform_modulus
    (W : Exponents) (M : ℝ) (hM : 0 ≤ M) :
    ∀ eta : ℝ, 0 < eta → ∃ delta : ℝ, 0 < delta ∧
      ∀ rho sigma : Space → ℝ,
        Measurable rho → Measurable sigma →
        (∀ x, |rho x| ≤ M * HFM.spatialWeight W.legacy x) →
        (∀ x, |sigma x| ≤ M * HFM.spatialWeight W.legacy x) →
        (∀ x, |rho x - sigma x| ≤ delta) →
        ∀ x, ‖F03Field.field rho x - F03Field.field sigma x‖ ≤ eta := by
  intro eta heta
  let V := lowerWeights W
  let theta := ((1+W.a)/2)/W.a
  let J := 8*Real.pi*∫ r in Set.Ici (0:ℝ), HFM.spatialProfile V r
  have ha : 0 < W.a := by linarith [W.a_gt]
  have ht : 0 < 1-theta := by dsimp [theta]; have := (div_lt_one ha).2 (by linarith [W.a_gt] : (1+W.a)/2 < W.a); linarith
  obtain ⟨delta,hd,hsmall⟩ := small_power_coefficient ((2*M)^theta*J) (1-theta) eta ht heta
  refine ⟨delta,hd,?_⟩
  intro rho sigma hmr hms hr hs hdif x
  let d := (2*M)^theta*delta^(1-theta)
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have ha0 : 0 < W.a := ha
  have ht0 : 0 < theta := div_pos (by linarith [W.a_gt]) ha
  have ht1 : theta < 1 := by linarith
  have henv (y : Space) : |rho y-sigma y| ≤ (2*M)*bracket y^(-W.a) := by
    have h1 := hr y
    have h2 := hs y
    simp only [HFM.spatialWeight,Exponents.legacy,neg_zero,Real.rpow_zero,mul_one] at h1 h2
    linarith [abs_sub (rho y) (sigma y)]
  have hint := density_envelope_interpolation W.a theta (2*M) delta (fun y => rho y-sigma y)
    ha ht0 ht1 (by positivity) hd.le henv hdif
  have he (y : Space) : |rho y-sigma y| ≤ d*HFM.spatialWeight V y := by
    have hex : theta*W.a = (1+W.a)/2 := div_mul_cancel₀ _ ha.ne'
    simpa [d,HFM.spatialWeight,V,lowerWeights,hex] using hint y
  have habs (u : Space → ℝ) (hmu : Measurable u)
      (hu : ∀ y, |u y| ≤ M*HFM.spatialWeight W.legacy y) :
      Integrable (fun y => u y • coulomb (x-y)) := by
    have hh := HFM.spatialWeight_coulomb_majorant W.legacy x
    apply (hh.1.const_mul M).mono'
      ((hmu.smul (by unfold coulomb; fun_prop)).aestronglyMeasurable)
    filter_upwards [] with y
    change ‖u y • coulomb (x-y)‖ ≤ M * (HFM.spatialWeight W.legacy y / ‖x-y‖^2)
    rw [norm_smul,Real.norm_eq_abs,HFM.F03Kernel.norm_coulomb]
    exact (mul_le_mul_of_nonneg_right (hu y) (by positivity)).trans_eq (by ring)
  have hid : F03Field.field (fun y => rho y-sigma y) x =
      F03Field.field rho x-F03Field.field sigma x := by
    rw [F03Field.field,F03Field.field,F03Field.field,← integral_sub (habs rho hmr hr) (habs sigma hms hs)]
    apply integral_congr_ae
    filter_upwards [] with y
    simp only [sub_smul]
  rw [← hid]
  have hm := HFM.spatialWeight_coulomb_majorant V x
  have hpoint (y : Space) :
      ‖(rho y-sigma y) • coulomb (x-y)‖ ≤ d*(HFM.spatialWeight V y/‖x-y‖^2) := by
    rw [norm_smul,Real.norm_eq_abs,HFM.F03Kernel.norm_coulomb]
    have hh := mul_le_mul_of_nonneg_right (he y) (inv_nonneg.mpr (sq_nonneg ‖x-y‖))
    change |rho y-sigma y| * (‖x-y‖^2)⁻¹ ≤ d*(HFM.spatialWeight V y/‖x-y‖^2)
    calc
      _ ≤ (d*HFM.spatialWeight V y) * (‖x-y‖^2)⁻¹ := hh
      _ = _ := by ring
  have hb : ‖F03Field.field (fun y => rho y-sigma y) x‖ ≤ d*J := by
    apply le_trans (norm_integral_le_of_norm_le (hm.1.const_mul d) (Filter.Eventually.of_forall hpoint))
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hm.2 hd0
  apply hb.trans
  have hh : d*J < eta := by dsimp [d]; nlinarith [hsmall]
  exact hh.le



theorem uniform_coulomb_convergence (W : Exponents) (M R : ℝ) (hM : 0 ≤ M)
    (rho : ℕ → ℝ → Space → ℝ) (r : ℝ → Space → ℝ)
    (hm : ∀ n t, t ∈ Set.Icc 0 R → Measurable (rho n t))
    (hml : ∀ t ∈ Set.Icc 0 R, Measurable (r t))
    (he : ∀ n t, t ∈ Set.Icc 0 R → ∀ x, |rho n t x| ≤ M*HFM.spatialWeight W.legacy x)
    (hel : ∀ t ∈ Set.Icc 0 R, ∀ x, |r t x| ≤ M*HFM.spatialWeight W.legacy x)
    (hu : TendstoUniformlyOn (fun n (q : ℝ × Space) => rho n q.1 q.2)
      (fun q => r q.1 q.2) atTop (slab R)) :
    TendstoUniformlyOn (fun n (q : ℝ × Space) => F03Field.field (rho n q.1) q.2)
      (fun q => F03Field.field (r q.1) q.2) atTop (slab R) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro eta heta
  obtain ⟨delta,hd,hmod⟩ := measurable_field_value_uniform_modulus W M hM (eta/2) (by positivity)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu delta hd] with n hn q hq
  have hh := hmod (rho n q.1) (r q.1) (hm n q.1 hq) (hml q.1 hq)
    (he n q.1 hq) (hel q.1 hq)
    (fun x => by simpa [Real.dist_eq,abs_sub_comm] using (hn (q.1,x) hq).le) q.2
  rw [dist_eq_norm, norm_sub_rev]
  exact hh.trans_lt (by linarith)

theorem density_convergence_field_gradient_cauchy (W : Exponents)
    (beta M H R : ℝ) (hb0 : 0 < beta) (hb1 : beta < 1)
    (hM : 0 ≤ M) (hH : 0 ≤ H)
    (rho : ℕ → ℝ → Space → ℝ) (r : ℝ → Space → ℝ)
    (hc : ∀ n t, t ∈ Set.Icc 0 R → F03Field.DensityControl W.legacy M (rho n t))
    (hh : ∀ n t, t ∈ Set.Icc 0 R → F03Field.HolderControl beta H (rho n t))
    (hu : TendstoUniformlyOn (fun n (q : ℝ × Space) => rho n q.1 q.2)
      (fun q => r q.1 q.2) atTop (slab R)) :
    ∀ eta : ℝ, 0 < eta → ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n →
      ∀ q ∈ slab R, ‖fderiv ℝ (F03Field.field (rho m q.1)) q.2 -
        fderiv ℝ (F03Field.field (rho n q.1)) q.2‖ < eta := by
  intro eta heta
  obtain ⟨delta,hd,hmod⟩ := field_gradient_uniform_modulus W beta M H hb0 hb1 hM hH (eta/2) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hu (delta/2) (by positivity))
  refine ⟨N,?_⟩
  intro m n hm hn q hq
  have hdiff (x : Space) : |rho m q.1 x-rho n q.1 x| ≤ delta := by
    have h1 := hN m hm (q.1,x) hq
    have h2 := hN n hn (q.1,x) hq
    rw [Real.dist_eq] at h1 h2
    have h3 := abs_sub_le (rho m q.1 x) (r q.1 x) (rho n q.1 x)
    simp only [Prod.fst,Prod.snd] at h1 h2
    have h1a : |rho m q.1 x-r q.1 x| < delta/2 := by simpa only [abs_sub_comm] using h1
    linarith
  exact (hmod (rho m q.1) (rho n q.1) (hc m q.1 hq) (hc n q.1 hq)
    (hh m q.1 hq) (hh n q.1 hq) hdiff q.2).trans_lt (by linarith)

theorem prescribed_limit_field (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (f : ℕ → Distribution) (g : Distribution)
    (hc : ∀ n, ContinuousOn (fun q : ℝ × Space => electricField (f n) q.1 q.2) (slab R))
    (hd : ∀ n t, t ∈ Set.Icc 0 R → Differentiable ℝ (electricField (f n) t))
    (hDc : ∀ n, ContinuousOn
      (fun q : ℝ × Space => spatialFieldDerivative (f n) q.1 q.2) (slab R))
    (hb : ∀ n t, t ∈ Set.Icc 0 R → ∀ x,
      ‖electricField (f n) t x‖ ≤ C ∧ ‖spatialFieldDerivative (f n) t x‖ ≤ C)
    (hu : TendstoUniformlyOn (fun n (q : ℝ × Space) => electricField (f n) q.1 q.2)
      (fun q => electricField g q.1 q.2) atTop (slab R))
    (hDu : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n →
      ∀ q ∈ slab R, ‖spatialFieldDerivative (f m) q.1 q.2 -
        spatialFieldDerivative (f n) q.1 q.2‖ < ε) :
    HFM.F04PhaseClamp.PrescribedSlab R (electricField g) ⟨C,hC⟩ ⟨C,hC⟩ := by
  obtain ⟨hC1,hjoint,hconv,hbound⟩ := field_C1_limit R C hR hC
    (fun n => electricField (f n)) (electricField g) hc hd hDc
    (fun n t ht x => (hb n t ht x).2) hu hDu
  refine ⟨hR,hu.continuousOn (Eventually.frequently (Eventually.of_forall hc)),?_,hjoint,?_,hbound⟩
  · intro t ht
    exact (hC1 t ht).differentiable (by norm_num)
  · intro t ht x
    exact le_of_tendsto (hu.tendsto_at (show (t,x) ∈ slab R from ht)).norm
      (Eventually.of_forall (fun n => (hb n t ht x).1))


end HFM.Revised
