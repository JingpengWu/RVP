import HFM.Revised
import HFM.Revised.HolderField

noncomputable section
open MeasureTheory
namespace HFM.Revised

/-- Interpolation of a uniform smallness bound and a common decaying envelope.
The exponent on the new spatial envelope is theta * alpha. -/
theorem density_envelope_interpolation
    (alpha theta M delta : ℝ) (rho : Space → ℝ)
    (ha : 0 < alpha) (ht0 : 0 < theta) (ht1 : theta < 1)
    (hM : 0 ≤ M) (hd : 0 ≤ delta)
    (henv : ∀ x, |rho x| ≤ M * bracket x ^ (-alpha))
    (hsmall : ∀ x, |rho x| ≤ delta) :
    ∀ x, |rho x| ≤
      M ^ theta * delta ^ (1 - theta) * bracket x ^ (-(theta * alpha)) := by
  intro x
  have hx : 0 ≤ |rho x| := abs_nonneg _
  have hb : 0 ≤ bracket x := Real.sqrt_nonneg _
  have hp := mul_le_mul (Real.rpow_le_rpow hx (henv x) ht0.le)
    (Real.rpow_le_rpow hx (hsmall x) (by linarith : 0 ≤ 1-theta))
    (Real.rpow_nonneg hx _) (by positivity : 0 ≤ (M * bracket x ^ (-alpha)) ^ theta)
  have he : |rho x| ^ theta * |rho x| ^ (1-theta) = |rho x| := by
    rw [← Real.rpow_add' hx (by linarith : theta + (1-theta) ≠ 0)]
    simp
  rw [he] at hp
  rw [Real.mul_rpow hM (Real.rpow_nonneg hb _), ← Real.rpow_mul hb] at hp
  have hex : -alpha * theta = -(theta * alpha) := by ring
  rw [hex] at hp
  nlinarith [hp]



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


theorem field_value_uniform_modulus
    (W : Exponents) (M : ℝ) (hM : 0 ≤ M) :
    ∀ eta : ℝ, 0 < eta → ∃ delta : ℝ, 0 < delta ∧
      ∀ rho sigma : Space → ℝ,
        F03Field.DensityControl W.legacy M rho →
        F03Field.DensityControl W.legacy M sigma →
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
  intro rho sigma hr hs hdif x
  let d := (2*M)^theta*delta^(1-theta)
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have he := difference_envelope W M delta hM hd.le rho sigma hr hs hdif
  have hc := difference_control V d hd0 W.legacy M rho sigma hr hs he
  change ‖(fun x => F03Field.field rho x - F03Field.field sigma x) x‖ ≤ eta
  rw [← field_sub_identity W.legacy M rho sigma hr hs]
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



theorem field_gradient_uniform_modulus
    (W : Exponents) (beta M H : ℝ)
    (hb0 : 0 < beta) (hb1 : beta < 1) (hM : 0 ≤ M) (hH : 0 ≤ H) :
    ∀ eta : ℝ, 0 < eta → ∃ delta : ℝ, 0 < delta ∧
      ∀ rho sigma : Space → ℝ,
        F03Field.DensityControl W.legacy M rho →
        F03Field.DensityControl W.legacy M sigma →
        F03Field.HolderControl beta H rho →
        F03Field.HolderControl beta H sigma →
        (∀ x, |rho x - sigma x| ≤ delta) →
        ∀ x, ‖fderiv ℝ (F03Field.field rho) x -
          fderiv ℝ (F03Field.field sigma) x‖ ≤ eta := by
  intro eta heta
  let V := lowerWeights W
  let theta := ((1+W.a)/2)/W.a
  have ha : 0 < W.a := by linarith [W.a_gt]
  have ht : 0 < 1-theta := by dsimp [theta]; have := (div_lt_one ha).2 (by linarith [W.a_gt] : (1+W.a)/2 < W.a); linarith
  obtain ⟨C,hC,hbound⟩ := F03Field.field_gradient_holder_epsilon_bound V beta hb0 hb1
  obtain ⟨e,he,hebound⟩ := small_power_coefficient (C*(2*H)) beta (eta/2) hb0 (by positivity)
  let eps := min e 1
  have heps : 0 < eps := lt_min he zero_lt_one
  have heps1 : eps ≤ 1 := min_le_right _ _
  have hnear : C*(2*H)*eps^beta < eta/2 := by
    have hh := Real.rpow_le_rpow heps.le (min_le_left e 1) hb0.le
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_lt hebound
  obtain ⟨delta,hd,hsmall⟩ := small_power_coefficient
    (C*(2*M)^theta*(1+|Real.log eps|)) (1-theta) (eta/2) ht (by positivity)
  refine ⟨delta,hd,?_⟩
  intro rho sigma hr hs hhr hhs hdif x
  let d := (2*M)^theta*delta^(1-theta)
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have he := difference_envelope W M delta hM hd.le rho sigma hr hs hdif
  have hc := difference_control V d hd0 W.legacy M rho sigma hr hs he
  have hh : F03Field.HolderControl beta (2*H) (fun y => rho y-sigma y) := by
    refine ⟨by positivity,?_⟩
    intro y z
    have h1 := hhr.2 y z
    have h2 := hhs.2 y z
    have h3 := abs_sub (rho y-rho z) (sigma y-sigma z)
    have eq : rho y-sigma y-(rho z-sigma z) = (rho y-rho z)-(sigma y-sigma z) := by ring
    rw [eq]
    linarith
  have heq := field_sub_identity W.legacy M rho sigma hr hs
  have hdereq : fderiv ℝ (F03Field.field (fun y => rho y-sigma y)) x =
      fderiv ℝ (F03Field.field rho) x-fderiv ℝ (F03Field.field sigma) x := by
    rw [heq]
    exact fderiv_sub ((F03Field.field_principal_value W.legacy M rho hr).1.differentiable (by norm_num) x)
      ((F03Field.field_principal_value W.legacy M sigma hs).1.differentiable (by norm_num) x)
  rw [← hdereq]
  have hb := hbound d (2*H) (fun y => rho y-sigma y) hc hh eps heps heps1 x
  have hfar : C*d*(1+|Real.log eps|) < eta/2 := by dsimp [d]; nlinarith [hsmall]
  nlinarith [hb,hnear,hfar]



end HFM.Revised
