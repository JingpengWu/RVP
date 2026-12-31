import HFM.Framework.Remaining
import HFM.Framework.LocalConstructionSupport
import HFM.Revised.Open
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Analytic tools for equation (5.16)

Elementary identities for the radial gradient below reuse the proofs
in HFM/Framework/Estimates.lean, Lemma45Candidate. The anchored difference
estimate allows the true distance multiplier, with its singularity, under
the phase integral. No uniform derivative bound at the center is needed.
-/
noncomputable section
open MeasureTheory Set Filter HFM HFM.Evolution HFM.Evolution.Remaining
open scoped ENNReal Topology
namespace ArXivV3.Action
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

private theorem distance_core (χ : Cutoff) (x : Space) (hx : ‖x‖ ≤ 4) :
    distanceMultiplier χ x = ‖x‖ := by
  unfold distanceMultiplier
  calc
    _ = ∫ _r in Set.Icc (0 : ℝ) ‖x‖, (1 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro r hr
      exact χ.one (r/4) ⟨by linarith [hr.1],by linarith [hr.2]⟩
    _ = ‖x‖ := by simp

private theorem distance_core_fderiv (χ : Cutoff) (x : Space) (hx : ‖x‖ < 4) :
    fderiv ℝ (distanceMultiplier χ) x = fderiv ℝ (norm : Space → ℝ) x := by
  apply Filter.EventuallyEq.fderiv_eq
  have hn : {y : Space | ‖y‖ < 4} ∈ nhds x :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hx
  exact Filter.mem_of_superset hn (fun y hy => distance_core χ y hy.le)


private theorem radial_primitive (χ : Cutoff) (x : Space) :
    distanceMultiplier χ x = ∫ r in (0 : ℝ)..‖x‖, χ.chi (r/4) := by
  rw [intervalIntegral.integral_of_le (norm_nonneg x)]
  exact integral_Icc_eq_integral_Ioc

private theorem radial_primitive_derivative (χ : Cutoff) (s : ℝ) :
    HasDerivAt (fun u => ∫ r in (0 : ℝ)..u, χ.chi (r/4)) (χ.chi (s/4)) s := by
  have hc : Continuous (fun r : ℝ => χ.chi (r/4)) :=
    χ.smooth.continuous.comp (continuous_id.div_const 4)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private theorem radial_norm_fderiv_apply (x y : Space) (hx : x ≠ 0) :
    fderiv ℝ (norm : Space → ℝ) x y = inner ℝ x y / ‖x‖ := by
  have hn : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hs := fderiv_sqrt (f := fun z : Space => ‖z‖ ^ 2)
    (((hasFDerivAt_id x).norm_sq).differentiableAt) hn
  have heq : (fun z : Space => Real.sqrt (‖z‖ ^ 2)) = norm := by
    funext z; exact Real.sqrt_sq (norm_nonneg z)
  rw [heq] at hs
  rw [hs, fderiv_norm_sq_apply]
  simp only [Real.sqrt_sq (norm_nonneg x), smul_apply,
    innerSL_apply_apply, smul_eq_mul]
  field_simp
  ring

private theorem radial_gradient_off_zero (χ : Cutoff) (x : Space) (hx : x ≠ 0) :
    gradDistance χ x = χ.chi (‖x‖/4) • unit x := by
  have hn : DifferentiableAt ℝ (norm : Space → ℝ) x := differentiableAt_id.norm ℝ hx
  have hd := (radial_primitive_derivative χ ‖x‖).comp_hasFDerivAt x hn.hasFDerivAt
  have heq : distanceMultiplier χ = (fun u => ∫ r in (0 : ℝ)..u, χ.chi (r/4)) ∘ norm := by
    funext y
    exact radial_primitive χ y
  rw [← heq] at hd
  ext i
  simp only [gradDistance, PiLp.toLp_apply]
  rw [hd.fderiv]
  simp only [smul_apply, smul_eq_mul]
  rw [radial_norm_fderiv_apply x (basis i) hx]
  simp [basis, unit, HFM.Static.unit, EuclideanSpace.inner_single_right,
    div_eq_mul_inv, mul_comm]


private theorem radial_gradient_zero (χ : Cutoff) : gradDistance χ 0 = 0 := by
  have hcore := distance_core_fderiv χ (0 : Space) (by simp)
  have hn := fderiv_zero_of_not_differentiableAt (not_differentiableAt_norm_zero Space)
  ext i
  simp only [gradDistance, PiLp.toLp_apply]
  rw [hcore, hn]
  simp

theorem radial_gradient_norm (χ : Cutoff) (x : Space) : ‖gradDistance χ x‖ ≤ 1 := by
  by_cases hx : x = 0
  · subst x
    rw [radial_gradient_zero]
    simp
  · rw [radial_gradient_off_zero χ x hx, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (χ.nonneg _ (by positivity))]
    have hu : ‖unit x‖ = 1 := by
      simp [unit,HFM.Static.unit,norm_smul,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    rw [hu,mul_one]
    exact χ.le_one _ (by positivity)

theorem radial_gradient_support (χ : Cutoff) (x : Space) (hx : 8 ≤ ‖x‖) :
    gradDistance χ x = 0 := by
  have hn : x ≠ 0 := by intro h; subst x; norm_num at hx
  rw [radial_gradient_off_zero χ x hn,χ.zero _ (by linarith),zero_smul]


private theorem unit_norm_le (x : Space) : ‖unit x‖ ≤ 1 := by
  by_cases hx : x = 0
  · subst x; simp [unit,HFM.Static.unit]
  · simp [unit,HFM.Static.unit,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]


theorem radial_gradient_formula (χ : Cutoff) (x : Space) :
    gradDistance χ x = χ.chi (‖x‖/4) • unit x := by
  by_cases hx : x = 0
  · subst x; rw [radial_gradient_zero]; simp [unit,HFM.Static.unit]
  · exact radial_gradient_off_zero χ x hx


private theorem cutoff_lipschitz_nonneg (χ : Cutoff) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
      |χ.chi r-χ.chi s| ≤ L*|r-s| := by
  have hc : Continuous (fun r : ℝ => ‖deriv χ.chi r‖) :=
    (χ.smooth.continuous_deriv (by simp)).norm
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image (K := Set.Icc (0 : ℝ) 2) hc.continuousOn
  have hb : ∀ r ∈ Set.Ici (0 : ℝ), ‖deriv χ.chi r‖ ≤ max 0 C := by
    intro r hr
    by_cases hr2 : r ≤ 2
    · exact (hC (Set.mem_image_of_mem _ ⟨hr,hr2⟩)).trans (le_max_right _ _)
    · have he : χ.chi =ᶠ[nhds r] (fun _ : ℝ => (0 : ℝ)) := by
        filter_upwards [lt_mem_nhds (show (2 : ℝ) < r by exact lt_of_not_ge hr2)] with u hu
        exact χ.zero u hu.le
      rw [he.deriv_eq,deriv_const]
      simp
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro r s hr hs
  have hh := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => χ.smooth.differentiable (by simp) x) hb hs hr
  simpa only [Real.norm_eq_abs] using hh

theorem radial_gradient_measurable (χ : Cutoff) : Measurable (gradDistance χ) := by
  unfold gradDistance
  exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _
    (fun i => measurable_fderiv_apply_const ℝ (distanceMultiplier χ) (basis i)))



theorem smooth_gradient (χ : Cutoff) (x : Space) (hx : x ≠ 0) :
    DifferentiableAt ℝ (gradDistance χ) x := by
  rw [funext (radial_gradient_formula χ)]
  have hn : DifferentiableAt ℝ (norm : Space → ℝ) x := differentiableAt_id.norm ℝ hx
  have hd := ((χ.smooth.differentiable (by norm_num) (‖x‖/4)).hasDerivAt.comp
    ‖x‖ ((hasDerivAt_id ‖x‖).div_const 4)).comp_hasFDerivAt x hn.hasFDerivAt
  exact hd.differentiableAt.smul ((hn.inv (norm_ne_zero_iff.mpr hx)).smul (differentiableAt_id))

private theorem norm_unit (x : Space) : ‖x‖ • unit x = x := by
  by_cases hx : x = 0
  · simp [hx]
  simp [unit,Static.unit,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)]

private theorem unit_difference (x y : Space) (hy : y ≠ 0) :
    ‖unit x - unit y‖ ≤ (2/‖y‖)*‖x-y‖ := by
  have h : ‖y‖ • (unit x-unit y) = (‖y‖-‖x‖) • unit x + (x-y) := by
    rw [smul_sub,sub_smul,norm_unit,norm_unit]
    abel
  have hs := norm_add_le ((‖y‖-‖x‖) • unit x) (x-y)
  rw [← h,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg y),
    norm_smul,Real.norm_eq_abs] at hs
  have h1 := (mul_le_of_le_one_right (abs_nonneg _) (unit_norm_le x)).trans
    (abs_norm_sub_norm_le y x)
  rw [norm_sub_rev y x] at h1
  rw [div_mul_eq_mul_div,le_div_iff₀ (norm_pos_iff.mpr hy)]
  nlinarith

theorem gradient_difference (χ : Cutoff) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : Space, y ≠ 0 →
      ‖gradDistance χ x - gradDistance χ y‖ ≤ (L+2/‖y‖)*‖x-y‖ := by
  obtain ⟨K,hK,hχ⟩ := cutoff_lipschitz_nonneg χ
  refine ⟨K/4,by positivity,?_⟩
  intro x y hy
  have hL : |χ.chi (‖x‖/4) - χ.chi (‖y‖/4)| ≤ (K/4)*‖x-y‖ := by
    have h := hχ (‖x‖/4) (‖y‖/4) (by positivity) (by positivity)
    rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)] at h
    nlinarith [mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) hK]
  rw [radial_gradient_formula,radial_gradient_formula,add_mul]
  have he (a b : ℝ) : a • unit x-b • unit y =
      (a-b) • unit x + b • (unit x-unit y) := by rw [sub_smul,smul_sub]; abel
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (χ.nonneg _ (by positivity))]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (unit_norm_le x)).trans hL)
    ((mul_le_of_le_one_left (norm_nonneg _) (χ.le_one _ (by positivity))).trans
      (unit_difference x y hy))

private theorem gradient_odd (χ : Cutoff) (x : Space) :
    gradDistance χ (-x) = -gradDistance χ x := by
  simp [radial_gradient_formula,unit,HFM.Static.unit]

theorem even_derivative (χ : Cutoff) (x : Space) (hx : x ≠ 0) :
    fderiv ℝ (gradDistance χ) (-x) = fderiv ℝ (gradDistance χ) x := by
  have h := (smooth_gradient χ (-x) (neg_ne_zero.mpr hx)).hasFDerivAt.comp
    x (hasFDerivAt_id x).neg
  have hg := (smooth_gradient χ x hx).hasFDerivAt.neg
  have he : (gradDistance χ ∘ Neg.neg) = fun y => -gradDistance χ y := funext (gradient_odd χ)
  rw [he] at h
  have hh := h.unique hg
  ext v i
  have ha := DFunLike.congr_fun hh v
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply,map_neg, neg_inj] at ha
  exact congrArg (fun z : Space => z i) ha

theorem tensor_apply (L : Space →L[ℝ] Space) (w : Space) :
    contract (outer w w) (fun i j => (L (basis j)) i) = inner ℝ w (L w) := by
  have he : w = ∑ j : Fin 3, w j • basis j := by
    ext i
    simp [basis,Pi.single_apply]
  have hn (i : Fin 3) : (L w) i = ∑ j : Fin 3, w j * (L (basis j)) i := by
    calc
      _ = (L (∑ j : Fin 3, w j • basis j)) i := by rw [← he]
      _ = _ := by simp [map_sum]
  simp only [contract,outer,Static.contract,Static.outer,PiLp.inner_apply,
    RCLike.inner_apply,conj_trivial]
  apply Finset.sum_congr rfl
  intro i _
  rw [hn,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intros
  ring

/-- A scalar derivative under the integral with a majorant for secants
anchored at one time. This is the scalar instance of Mathlib's primed
Fréchet derivative lemma. -/
theorem anchored_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F : ℝ → α → ℝ) (D b : α → ℝ) (s : Set ℝ) (t : ℝ) (hs : s ∈ 𝓝 t)
    (hmeas : ∀ r ∈ s, AEStronglyMeasurable (F r) μ) (hi : Integrable (F t) μ)
    (hdm : AEStronglyMeasurable D μ)
    (hsec : ∀ᵐ a ∂μ, ∀ r ∈ s, ‖F r a - F t a‖ ≤ b a * ‖r-t‖)
    (hb : Integrable b μ) (hd : ∀ᵐ a ∂μ, HasDerivAt (fun r => F r a) (D a) t) :
    Integrable D μ ∧ HasDerivAt (fun r => ∫ a, F r a ∂μ) (∫ a, D a ∂μ) t := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1
  have hf : ∀ᵐ a ∂μ, HasFDerivAt (F · a) (L (D a)) t :=
    hd.mono fun _ h => h.hasFDerivAt
  have hm : AEStronglyMeasurable (L ∘ D) μ := L.continuous.comp_aestronglyMeasurable hdm
  obtain ⟨hint,hder⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip' hs hmeas hi hm hsec hb hf
  have hint' : Integrable D μ := by
    rw [← integrable_norm_iff hm] at hint
    rw [← integrable_norm_iff hdm]
    simpa [L, (· ∘ ·)] using! hint
  refine ⟨hint',?_⟩
  simp_rw [hasDerivAt_iff_hasFDerivAt]
  simpa only [(· ∘ ·), ContinuousLinearMap.integral_comp_comm _ hint'] using! hder

/-- Absolute integrability of the three-dimensional 1/r singularity. -/
theorem singular_integrable (X : Space) (R : ℝ) :
    IntegrableOn (fun x : Space => ‖x-X‖⁻¹) (Metric.ball X R) := by
  have h : IntegrableOn (fun x : Space => ‖x‖⁻¹) (Metric.ball 0 R) := by
    apply integrableOn_ball_of_norm_le_rpow (C:=1) (α:=1) (by simp [Space]) (by norm_num [Space])
    · filter_upwards [] with x
      simp [Real.rpow_neg_one]
    · exact measurable_norm.inv.aestronglyMeasurable
  have hi := (integrable_indicator_iff measurableSet_ball).2 h
  apply (integrable_indicator_iff measurableSet_ball).1
  have he : (Metric.ball X R).indicator (fun x : Space => ‖x-X‖⁻¹) =
      (fun x : Space => (Metric.ball (0 : Space) R).indicator (fun y => ‖y‖⁻¹) (x-X)) := by
    funext x
    by_cases hx : x ∈ Metric.ball X R
    · have h' : x-X ∈ Metric.ball (0:Space) R := by
        simpa [Metric.mem_ball,dist_eq_norm] using hx
      simp [hx,h']
    · have h' : x-X ∉ Metric.ball (0:Space) R := by
        simpa [Metric.mem_ball,dist_eq_norm] using hx
      simp [hx,h']
  
  rw [he]
  exact hi.comp_sub_right X

/-- A right derivative at time zero is included. For this endpoint extend
F to negative time by odd reflection about its value at zero. This step
only concerns the integral, with no extension of the physical solution. -/
theorem anchored_integral_on {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F : ℝ → α → ℝ) (D b : α → ℝ) (S t : ℝ) (ht : t ∈ Ico 0 S)
    (hmeas : ∀ r ∈ Icc 0 S, AEStronglyMeasurable (F r) μ) (hi : Integrable (F t) μ)
    (hdm : AEStronglyMeasurable D μ)
    (hsec : ∀ᵐ a ∂μ, ∀ r ∈ Icc 0 S, ‖F r a - F t a‖ ≤ b a * ‖r-t‖)
    (hb : Integrable b μ) (hd : ∀ᵐ a ∂μ, HasDerivWithinAt (fun r => F r a) (D a) (Ici 0) t) :
    Integrable D μ ∧ HasDerivWithinAt (fun r => ∫ a, F r a ∂μ) (∫ a, D a ∂μ) (Ici 0) t := by
  rcases ht.1.eq_or_lt with he|hpos
  · subst t
    have hS : 0 < S := ht.2
    let G (r : ℝ) (a : α) := if 0 ≤ r then F r a else 2 * F 0 a - F (-r) a
    have hg (r : ℝ) (hr : 0 ≤ r) : G r = F r := by funext; simp only [G,if_pos hr]
    have hn (r : ℝ) (hr : r ≤ 0) : G r = fun a => 2 * F 0 a - F (-r) a := by
      funext a
      rcases hr.eq_or_lt with he'|hlt
      · subst r
        simp only [G,ite_true,le_refl,neg_zero]; ring
      · simp only [G,if_neg hlt.not_ge]
    have hme (r : ℝ) (hr : r ∈ Icc (-S) S) : AEStronglyMeasurable (G r) μ := by
      rcases le_total 0 r with h|h
      · rw [hg _ h]; exact hmeas r ⟨h,hr.2⟩
      rw [hn _ h]
      exact (hi.aestronglyMeasurable.const_mul _).sub
        (hmeas _ ⟨neg_nonneg.mpr h,by linarith [hr.1]⟩)
    have hs : ∀ᵐ a ∂μ, ∀ r ∈ Icc (-S) S, ‖G r a - G 0 a‖ ≤ b a * ‖r-0‖ := by
      filter_upwards [hsec] with a ha
      intro r hr
      rw [hg 0 le_rfl]
      rcases le_total 0 r with h|h
      · rw [hg _ h]; exact ha r ⟨h,hr.2⟩
      rw [hn _ h,show 2 * F 0 a - F (-r) a - F 0 a = -(F (-r) a - F 0 a) by ring,norm_neg]
      simpa only [sub_zero,norm_neg] using ha (-r) ⟨neg_nonneg.mpr h,by linarith [hr.1]⟩
    have hdr : ∀ᵐ a ∂μ, HasDerivAt (fun r => G r a) (D a) 0 := by
      filter_upwards [hd] with a ha
      have hright : HasDerivWithinAt (fun r => G r a) (D a) (Ici 0) 0 :=
        ha.congr (fun r hr => congrFun (hg r hr) a) (congrFun (hg 0 le_rfl) a)
      have hneg : HasDerivWithinAt (fun r : ℝ => -r) (-1) (Iic 0) 0 :=
        (hasDerivAt_id' (0:ℝ)).neg.hasDerivWithinAt
      have hh := ha.comp_of_eq (0:ℝ) hneg (fun {x} h => show 0 ≤ -x from neg_nonneg.mpr (show x ≤ 0 from h)) (neg_zero : -(0:ℝ) = 0).symm
      have hleft : HasDerivWithinAt (fun r => G r a) (D a) (Iic 0) 0 := by
        have h' := hh.const_sub (2 * F 0 a)
        rw [mul_neg_one,neg_neg] at h'
        exact h'.congr (fun r hr => congrFun (hn r hr) a) (congrFun (hn 0 le_rfl) a)
      exact (hright.union hleft).hasDerivAt (by rw [Ici_union_Iic]; exact univ_mem)
    obtain ⟨h1,h2⟩ := anchored_integral G D b _ 0 (Icc_mem_nhds (neg_neg_of_pos hS) hS)
      hme (by rwa [hg _ le_rfl]) hdm hs hb hdr
    refine ⟨h1,h2.hasDerivWithinAt.congr ?_ ?_⟩
    · intro r hr; rw [hg r hr]
    · rw [hg 0 le_rfl]
  · obtain ⟨h1,h2⟩ := anchored_integral F D b _ t (Icc_mem_nhds hpos ht.2)
      hmeas hi hdm hsec hb (hd.mono fun _ h => h.hasDerivAt (Ici_mem_nhds hpos))
    exact ⟨h1,h2.hasDerivWithinAt⟩

end ArXivV3.Action
