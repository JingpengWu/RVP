import HFM.Framework.StaticProposition35
import HFM.Framework.Core
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Normed.Operator.Basic
import HFM.Framework.Evolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

noncomputable section

section replay_0
-- MODULE HFM.F01Log

end replay_0

section replay_1
-- MODULE HFM.F01Tails

end replay_1

section replay_2
-- MODULE HFM.F02Profile


open MeasureTheory
namespace HFM

def spatialProfile (W : Weights) (r : ℝ) : ℝ :=
  (Real.sqrt (1 + r ^ 2)) ^ (-W.a) *
    (logWeight (Real.sqrt (1 + r ^ 2))) ^ (-W.sigma)

theorem spatialProfile_properties (W : Weights) :
    Measurable (fun r : Set.Ici (0 : ℝ) => spatialProfile W r) ∧
    (∀ r ∈ Set.Ici 0, 0 ≤ spatialProfile W r) ∧
    AntitoneOn (spatialProfile W) (Set.Ici 0) ∧
    IntegrableOn (spatialProfile W) (Set.Ici 0) ∧
    (∀ y : Space, spatialProfile W ‖y‖ = spatialWeight W y) := by
  have hs (r : ℝ) : 1 ≤ Real.sqrt (1 + r ^ 2) := by
    have := Real.sq_sqrt (show 0 ≤ 1 + r ^ 2 by positivity)
    have := Real.sqrt_nonneg (1 + r ^ 2)
    nlinarith [sq_nonneg r]
  have hl (r : ℝ) : 1 ≤ logWeight (Real.sqrt (1 + r ^ 2)) := by
    unfold logWeight
    linarith [Real.log_nonneg (hs r)]
  have hp (r : ℝ) : 0 ≤ spatialProfile W r := by
    exact mul_nonneg (Real.rpow_nonneg (by linarith [hs r]) _) (Real.rpow_nonneg (by linarith [hl r]) _)
  have hm : Measurable (spatialProfile W) := by
    unfold spatialProfile logWeight
    fun_prop
  refine ⟨hm.comp measurable_subtype_coe, ?_, ?_, ?_, ?_⟩
  · intro r hr
    exact hp r
  · intro r hr s hs' hrs
    change 0 ≤ r at hr
    change 0 ≤ s at hs'
    have hsq : Real.sqrt (1 + r ^ 2) ≤ Real.sqrt (1 + s ^ 2) := by
      apply Real.sqrt_le_sqrt
      nlinarith [hr, hs']
    have hlog : logWeight (Real.sqrt (1 + r ^ 2)) ≤
        logWeight (Real.sqrt (1 + s ^ 2)) := by
      unfold logWeight
      linarith [Real.log_le_log (by linarith [hs r]) hsq]
    unfold spatialProfile
    apply mul_le_mul
    · exact Real.rpow_le_rpow_of_nonpos (by linarith [hs r]) hsq (by linarith [W.a_gt])
    · exact Real.rpow_le_rpow_of_nonpos (by linarith [hl r]) hlog (neg_nonpos.mpr W.sigma_nonneg)
    · exact Real.rpow_nonneg (by linarith [hl s]) _
    · exact Real.rpow_nonneg (by linarith [hs r]) _
  · have hint : Integrable (fun r : ℝ => (Real.sqrt (1 + r ^ 2)) ^ (-W.a)) := by
      have hdim : (Module.finrank ℝ ℝ : ℝ) < W.a := by simpa using W.a_gt
      have h := integrable_rpow_neg_one_add_norm_sq (μ := volume) hdim
      convert h using 1
      funext r
      rw [Real.norm_eq_abs, sq_abs]
      exact (Real.rpow_div_two_eq_sqrt (-W.a) (by positivity)).symm
    apply (hint.mono' hm.aestronglyMeasurable ?_).integrableOn
    filter_upwards [] with r
    rw [Real.norm_eq_abs, abs_of_nonneg (hp r)]
    unfold spatialProfile
    exact mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (hl r) (neg_nonpos.mpr W.sigma_nonneg))
  · intro y
    rfl

end HFM

end replay_2

section replay_3
-- MODULE HFM.F02Radial


open MeasureTheory
namespace HFM

lemma radial_kernel_integrable (R : ℝ → ℝ)
    (hi : IntegrableOn R (Set.Ici 0)) :
    Integrable (fun y : Space => R ‖y‖ / ‖y‖ ^ 2) := by
  apply (integrable_fun_norm_addHaar (volume : Measure Space) (f := fun r : ℝ => R r / r ^ 2)).2
  have h := hi.mono_set Set.Ioi_subset_Ici_self
  apply h.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hp : 0 < r := hr
  simp [Space, smul_eq_mul, ne_of_gt hp, mul_div_cancel₀]

lemma radial_kernel_integral (R : ℝ → ℝ) :
    (∫ y : Space, R ‖y‖ / ‖y‖ ^ 2) =
      4 * Real.pi * ∫ r in Set.Ici (0 : ℝ), R r := by
  rw [integral_fun_norm_addHaar (volume : Measure Space) (fun r : ℝ => R r / r ^ 2)]
  have h : (∫ r in Set.Ioi (0 : ℝ), r ^ (Module.finrank ℝ Space - 1) • (R r / r ^ 2)) =
      ∫ r in Set.Ioi (0 : ℝ), R r := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hp : 0 < r := hr
    simp [Space, smul_eq_mul, ne_of_gt hp, mul_div_cancel₀]
  rw [h, integral_Ici_eq_integral_Ioi]
  simp [Space, Measure.real, EuclideanSpace.volume_ball_fin_three, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  ring

theorem radial_coulomb_majorant (R : ℝ → ℝ)
    (hR_meas : Measurable (fun r : Set.Ici (0 : ℝ) => R r))
    (hR_nonneg : ∀ r ∈ Set.Ici 0, 0 ≤ R r)
    (hR_decreasing : AntitoneOn R (Set.Ici 0))
    (hR_integrable : IntegrableOn R (Set.Ici 0)) :
    ∀ x : Space,
      Integrable (fun y : Space => R ‖y‖ / ‖x - y‖ ^ 2) ∧
      (∫ y : Space, R ‖y‖ / ‖x - y‖ ^ 2) ≤
        8 * Real.pi * ∫ r in Set.Ici (0 : ℝ), R r := by
  intro x
  let k : Space → ℝ := fun y => R ‖y‖ / ‖y‖ ^ 2
  have hk : Integrable k := radial_kernel_integrable R hR_integrable
  have hkt : Integrable (fun y => k (x - y)) := hk.comp_sub_left x
  have hn (y : Space) : 0 ≤ k y := div_nonneg (hR_nonneg _ (norm_nonneg _)) (sq_nonneg _)
  have hmeas : Measurable (fun y : Space => R ‖y‖) :=
    hR_meas.comp (measurable_norm.subtype_mk (h := fun y => norm_nonneg y))
  have hfmeas : AEStronglyMeasurable (fun y : Space => R ‖y‖ / ‖x - y‖ ^ 2) volume :=
    (hmeas.div ((measurable_const.sub measurable_id).norm.pow_const 2)).aestronglyMeasurable
  have hbound : ∀ᵐ y : Space, R ‖y‖ / ‖x - y‖ ^ 2 ≤ k y + k (x-y) := by
    filter_upwards [volume.ae_ne (0 : Space)] with y hy
    by_cases h : ‖x-y‖ ≤ ‖y‖
    · have hR := hR_decreasing (norm_nonneg (x-y)) (norm_nonneg y) h
      have hd := div_le_div_of_nonneg_right hR (sq_nonneg ‖x-y‖)
      exact hd.trans (le_add_of_nonneg_left (hn y))
    · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hd : R ‖y‖ / ‖x-y‖ ^ 2 ≤ k y := by
        apply div_le_div_of_nonneg_left (hR_nonneg _ (norm_nonneg _)) (sq_pos_of_pos hpos)
        exact (sq_le_sq₀ (norm_nonneg y) (norm_nonneg (x-y))).2 (le_of_lt (lt_of_not_ge h))
      exact hd.trans (le_add_of_nonneg_right (hn (x-y)))
  have hf : Integrable (fun y : Space => R ‖y‖ / ‖x-y‖ ^ 2) := by
    apply (hk.add hkt).mono' hfmeas
    filter_upwards [hbound] with y hy
    simpa only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hR_nonneg _ (norm_nonneg _)) (sq_nonneg _))] using hy
  refine ⟨hf, ?_⟩
  calc
    _ ≤ ∫ y : Space, k y + k (x-y) := integral_mono_ae hf (hk.add hkt) hbound
    _ = (∫ y : Space, k y) + ∫ y : Space, k (x-y) := integral_add hk hkt
    _ = 2 * ∫ y : Space, k y := by
      rw [integral_sub_left_eq_self k volume x]
      ring
    _ = _ := by rw [radial_kernel_integral R]; ring

theorem spatialWeight_coulomb_majorant (W : Weights) :
    ∀ x : Space,
      Integrable (fun y : Space => spatialWeight W y / ‖x - y‖ ^ 2) ∧
      (∫ y : Space, spatialWeight W y / ‖x - y‖ ^ 2) ≤
        8 * Real.pi * ∫ r in Set.Ici (0 : ℝ), spatialProfile W r := by
  obtain ⟨hm, hn, hd, hi, heq⟩ := spatialProfile_properties W
  simpa only [heq] using radial_coulomb_majorant (spatialProfile W) hm hn hd hi

end HFM

end replay_3

section replay_4
-- MODULE HFM.F03WeightedRankOne


open MeasureTheory
namespace HFM.F03Field


def weightedRankOneBall (z : Space) : Space →L[ℝ] Space :=
  (Metric.ball (0 : Space) 1).indicator (fun y : Space =>
    (-4 * (1 - ‖y‖ ^ 2) * (‖y‖ ^ 3)⁻¹) •
      InnerProductSpace.rankOne ℝ y y) z


theorem weighted_rankOne_ball_moment :
    Integrable weightedRankOneBall ∧
    (∫ z : Space, weightedRankOneBall z) =
      -(4 * Real.pi / 3) • ContinuousLinearMap.id ℝ Space := by
  have hck : Continuous (fun z : Space => InnerProductSpace.rankOne ℝ z z) := by
    simp_rw [InnerProductSpace.rankOne_def]
    exact (ContinuousLinearMap.smulRightL ℝ Space Space).continuous₂.comp₂
      (innerSL ℝ).continuous continuous_id
  have hm : AEStronglyMeasurable weightedRankOneBall volume := by
    unfold weightedRankOneBall
    exact (((measurable_const.mul (measurable_const.sub (measurable_norm.pow_const 2))).mul
      (measurable_norm.pow_const 3).inv).smul hck.measurable).aestronglyMeasurable.indicator measurableSet_ball
  have hi : Integrable weightedRankOneBall := by
    have hl : IntegrableOn (fun z : Space => 4 * ‖z‖ ^ (-(1 : ℝ))) (Metric.ball 0 1) :=
      (HFM.Static.local_inverse_power_integrable 1 (by norm_num) (by norm_num) 1).const_mul 4
    apply (hl.integrable_indicator measurableSet_ball).mono' hm
    apply Filter.Eventually.of_forall
    intro z
    by_cases hz : z ∈ Metric.ball (0 : Space) 1
    · simp only [weightedRankOneBall, Set.indicator_of_mem hz]
      have hlt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hs : 0 ≤ 1 - ‖z‖^2 := by nlinarith [norm_nonneg z]
      rw [norm_smul, Real.norm_eq_abs, InnerProductSpace.norm_rankOne]
      have ha : |-4 * (1 - ‖z‖^2) * (‖z‖^3)⁻¹| = 4 * (1 - ‖z‖^2) * (‖z‖^3)⁻¹ := by
        rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hs) (by positivity))]
        ring
      rw [ha]
      by_cases hz0 : z = 0
      · subst z; simp
      have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
      rw [Real.rpow_neg_one]
      field_simp
      nlinarith [sq_nonneg ‖z‖, norm_nonneg z]
    · simp [weightedRankOneBall, hz]
  refine ⟨hi, ?_⟩
  let R : ℝ → ℝ := (Set.Ioo (0 : ℝ) 1).indicator (fun r => -4 * (r - r^3))
  have hscalar : (∫ z : Space, R ‖z‖ / ‖z‖ ^ 2) = -(4 * Real.pi) := by
    rw [HFM.radial_kernel_integral]
    have hR : (∫ r in Set.Ici (0 : ℝ), R r) = -1 := by
      rw [show R = (Set.Ioo (0 : ℝ) 1).indicator (fun r => -4 * (r - r^3)) from rfl,
        integral_indicator measurableSet_Ioo]
      rw [Measure.restrict_restrict measurableSet_Ioo]
      have he : Set.Ioo (0 : ℝ) 1 ∩ Set.Ici 0 = Set.Ioo 0 1 := by ext r; simp; intro h _; exact h.le
      rw [he, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      norm_num [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
        integral_id, integral_pow]
    rw [hR]
    ring
  have hInv (e : Space ≃ₗᵢ[ℝ] Space) (f : Space → ℝ) :
      (∫ z, f (e z)) = ∫ z, f z := by
    exact e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding f
  let D (z : Space) (i j : Fin 3) : ℝ := (weightedRankOneBall z (basis j)) i
  let I (i j : Fin 3) : ℝ := ∫ z, D z i j
  let ev (i j : Fin 3) : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
    (innerSL ℝ (basis i)).comp (ContinuousLinearMap.apply ℝ Space (basis j))
  have hev (i j : Fin 3) (L : Space →L[ℝ] Space) : ev i j L = (L (basis j)) i := by
    simp [ev, basis, EuclideanSpace.inner_single_left]
  have hInt (i j : Fin 3) : Integrable (fun z => D z i j) := by
    simpa only [hev, D] using (ev i j).integrable_comp hi
  have hI (i j : Fin 3) :
      ((∫ z, weightedRankOneBall z) (basis j)) i = I i j := by
    simpa only [hev, I, D] using ((ev i j).integral_comp_comm hi).symm
  let c (z : Space) : ℝ := (Metric.ball (0 : Space) 1).indicator
    (fun y : Space => -4 * (1 - ‖y‖^2) * (‖y‖^3)⁻¹) z
  have hc (e : Space ≃ₗᵢ[ℝ] Space) (z : Space) : c (e z) = c z := by
    unfold c Set.indicator
    simp only [Metric.mem_ball, dist_zero_right, e.norm_map]
  have hD (z : Space) (i j : Fin 3) : D z i j = c z * z j * z i := by
    by_cases hz : z ∈ Metric.ball (0 : Space) 1
    · simp [D, c, weightedRankOneBall, hz, InnerProductSpace.rankOne_apply,
        basis, EuclideanSpace.inner_single_right, mul_assoc]
    · simp [D, c, weightedRankOneBall, hz]
  have hdiag (i j : Fin 3) : I i i = I j j := by
    let e : Space ≃ₗᵢ[ℝ] Space :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
    have he (z : Space) : D (e z) i i = D z j j := by
      simp only [hD, hc]
      simp [e, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
    have ht := hInv e (fun z => D z i i)
    simp_rw [he] at ht
    exact ht.symm
  have hoff (i j : Fin 3) (hij : i ≠ j) : I i j = 0 := by
    let e : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.piLpCongrRight 2
      (fun k : Fin 3 => if k = i then LinearIsometryEquiv.neg ℝ else .refl ℝ ℝ)
    have he (z : Space) : D (e z) i j = - D z i j := by
      simp only [hD, hc]
      simp [e, LinearIsometryEquiv.piLpCongrRight_apply, hij.symm]
    have ht := hInv e (fun z => D z i j)
    simp_rw [he] at ht
    rw [integral_neg] at ht
    dsimp [I] at *
    linarith
  have hT (z : Space) : (∑ i : Fin 3, D z i i) = R ‖z‖ / ‖z‖^2 := by
    have hn : ∑ i : Fin 3, (z i)^2 = ‖z‖^2 := by
      simpa [Real.norm_eq_abs, sq_abs] using (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) z).symm
    simp_rw [hD, mul_assoc, ← pow_two]
    rw [← Finset.mul_sum, hn]
    by_cases hz0 : z = 0
    · subst z; simp [c, R]
    have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    by_cases hz : ‖z‖ < 1
    · simp only [c, R, Metric.mem_ball, dist_zero_right, Set.mem_Ioo, hp,
        hz, and_self, Set.indicator_of_mem]
      field_simp
    · simp [c, R, Metric.mem_ball, dist_zero_right, hz]
  have htrace : ∑ i : Fin 3, I i i = -(4 * Real.pi) := by
    calc
      ∑ i : Fin 3, I i i = ∫ z, ∑ i : Fin 3, D z i i :=
        (integral_finsetSum _ (fun i _ => hInt i i)).symm
      _ = ∫ z : Space, R ‖z‖ / ‖z‖^2 := integral_congr_ae (Filter.Eventually.of_forall hT)
      _ = _ := hscalar
  have hzero (i j : Fin 3) : I i j = if i = j then -(4 * Real.pi / 3) else 0 := by
    by_cases hij : i = j
    · subst j
      simp_rw [hdiag _ i] at htrace
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at htrace
      simp only [ite_true]
      norm_num at htrace
      linarith
    · simpa [hij] using hoff i j hij
  have heq : (∫ z, weightedRankOneBall z).toLinearMap =
      (-(4 * Real.pi / 3) • ContinuousLinearMap.id ℝ Space).toLinearMap := by
    apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
    intro j
    ext i
    by_cases hij : i = j <;> simpa [basis, hij] using (hI i j).trans (hzero i j)
  exact ContinuousLinearMap.ext (fun v => LinearMap.congr_fun heq v)

end HFM.F03Field

end replay_4

section replay_5
-- MODULE HFM.F03Kernel


open scoped BigOperators
namespace HFM.F03Kernel

def coulombDerivative (x : Space) : Space →L[ℝ] Space :=
  (‖x‖ ^ 3)⁻¹ • ContinuousLinearMap.id ℝ Space -
    (3 * (‖x‖ ^ 5)⁻¹) • InnerProductSpace.rankOne ℝ x x

theorem hasFDerivAt_coulomb (x : Space) (hx : x ≠ 0) :
    HasFDerivAt coulomb (coulombDerivative x) x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hp : HasFDerivAt (fun y : Space => ‖y‖ ^ (3 : ℕ))
      ((3 * ‖x‖) • innerSL ℝ x) x := by
    simpa [show (3 : ℝ) - 2 = 1 by norm_num] using (hasFDerivAt_norm_rpow x (p := 3) (by norm_num))
  have hi := (hasDerivAt_inv (pow_ne_zero 3 hn)).comp_hasFDerivAt x hp
  have hd := hi.smul (hasFDerivAt_id x)
  change HasFDerivAt coulomb _ x at hd
  apply hd.congr_fderiv
  ext h
  simp [coulombDerivative, InnerProductSpace.rankOne_apply, smul_smul]
  field_simp
  ring

theorem norm_coulomb (x : Space) : ‖coulomb x‖ = (‖x‖ ^ 2)⁻¹ := by
  by_cases hx : x = 0
  · subst x
    simp [coulomb]
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    rw [coulomb, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    field_simp

theorem norm_coulombDerivative_le (x : Space) (hx : x ≠ 0) :
    ‖coulombDerivative x‖ ≤ 4 * (‖x‖ ^ 3)⁻¹ := by
  calc
    ‖coulombDerivative x‖ ≤
        ‖(‖x‖ ^ 3)⁻¹ • ContinuousLinearMap.id ℝ Space‖ +
        ‖(3 * (‖x‖ ^ 5)⁻¹) • InnerProductSpace.rankOne ℝ x x‖ :=
      norm_sub_le _ _
    _ = (‖x‖ ^ 3)⁻¹ + (3 * (‖x‖ ^ 5)⁻¹) * (‖x‖ * ‖x‖) := by
      simp [norm_smul]
    _ = 4 * (‖x‖ ^ 3)⁻¹ := by
      field_simp
      ring

theorem coulombDerivative_trace_zero (x : Space) (hx : x ≠ 0) :
    (∑ i : Fin 3, (coulombDerivative x (basis i)) i) = 0 := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hs : ∑ i : Fin 3, (x i) ^ 2 = ‖x‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x).symm
  have hd (i : Fin 3) : (coulombDerivative x (basis i)) i =
      (‖x‖ ^ 3)⁻¹ - (3 * (‖x‖ ^ 5)⁻¹) * (x i)^2 := by
    simp [coulombDerivative, InnerProductSpace.rankOne_apply, basis,
      EuclideanSpace.inner_single_right, pow_two, mul_assoc]
  simp_rw [hd]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp
  ring

end HFM.F03Kernel

end replay_5

section replay_6
-- MODULE HFM.F03TestKernelDefs


namespace HFM.F03Field

def normalizationBump (z : Space) : ℝ := (max 0 (1 - ‖z‖ ^ 2)) ^ 2

def renormalizedTestKernel (φ : Space → ℝ) (z : Space) : Space →L[ℝ] Space :=
  (φ z - φ 0) • F03Kernel.coulombDerivative z

end HFM.F03Field

end replay_6

section replay_7
-- MODULE F03BumpPairing

open MeasureTheory Filter
open scoped Topology
namespace HFM.F03Field
open F03Kernel
def testKernelPairing (φ : Space → ℝ) (z : Space) : Space →L[ℝ] Space :=
  (fderiv ℝ φ z).smulRight (coulomb z)
theorem normalizationBump_pairing :
    Integrable (testKernelPairing normalizationBump) ∧
    (∫ z : Space, testKernelPairing normalizationBump z) =
      -(4 * Real.pi / 3) • ContinuousLinearMap.id ℝ Space := by
  have hinside (z : Space) (hz : ‖z‖ < 1) :
      fderiv ℝ normalizationBump z =
        (-4 * (1 - ‖z‖ ^ 2)) • innerSL ℝ z := by
    have he : normalizationBump =ᶠ[nhds z] (fun y : Space => (1 - ‖y‖ ^ 2) ^ 2) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with y hy
      unfold normalizationBump
      rw [max_eq_right (by nlinarith [norm_nonneg y])]
    have hd := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_sub 1).pow 2
    rw [he.fderiv_eq, hd.fderiv]
    apply ContinuousLinearMap.ext
    intro h
    simp
    ring
  have houtside (z : Space) (hz : 1 < ‖z‖) :
      fderiv ℝ normalizationBump z = 0 := by
    have he : normalizationBump =ᶠ[nhds z] (fun _ : Space => (0 : ℝ)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with y hy
      unfold normalizationBump
      rw [max_eq_left (by nlinarith [norm_nonneg y])]
      norm_num
    rw [he.fderiv_eq]
    simp
  have heq : testKernelPairing normalizationBump =ᵐ[volume] weightedRankOneBall := by
    have hsphere : ∀ᵐ z : Space, z ∉ Metric.sphere (0 : Space) 1 := by
      apply ae_iff.mpr
      simpa only [not_not, Set.ofPred_mem_eq] using Measure.addHaar_sphere (volume : Measure Space) (0 : Space) 1
    filter_upwards [hsphere] with z hz
    have hne : ‖z‖ ≠ 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
    by_cases hi : ‖z‖ < 1
    · rw [testKernelPairing, hinside z hi, weightedRankOneBall, Set.indicator_of_mem (by simpa using hi)]
      apply ContinuousLinearMap.ext
      intro h
      simp only [coulomb, ContinuousLinearMap.smulRight_apply, smul_apply,
        InnerProductSpace.rankOne_apply, innerSL_apply_apply, smul_smul]
      congr 1; ring
    · have ho : 1 < ‖z‖ := lt_of_le_of_ne (le_of_not_gt hi) hne.symm
      rw [testKernelPairing, houtside z ho, weightedRankOneBall,
        Set.indicator_of_notMem (by simpa using hi)]
      simp
  refine ⟨weighted_rankOne_ball_moment.1.congr heq.symm, ?_⟩
  rw [integral_congr_ae heq]
  exact weighted_rankOne_ball_moment.2

end HFM.F03Field

end replay_7

section replay_8
-- MODULE HFM.F03CompactJacobian


open MeasureTheory Filter
open scoped Topology
namespace HFM.F03Field

theorem integral_compact_jacobian_off_origin
    (F : Space → Space) (F' : Space → Space →L[ℝ] Space)
    (hcompact : HasCompactSupport F)
    (hderiv : ∀ x : Space, x ≠ 0 → HasFDerivAt F (F' x) x)
    (hint : Integrable F') :
    (∫ x : Space, F' x) = 0 := by
  classical
  have hb (i : Fin 3) : (∫ x : Space, F' x) (basis i) = 0 := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i
    let T : ℝ × (Fin 2 → ℝ) → Space := fun q => WithLp.toLp 2 (i.insertNth q.1 q.2)
    have hT : MeasurePreserving T :=
      (PiLp.volume_preserving_toLp (Fin 3)).comp ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm)
    have hTint : Integrable (fun q => F' (T q) (basis i)) := by
      exact hT.integrable_comp_of_integrable ((ContinuousLinearMap.apply ℝ Space (basis i)).integrable_comp hint)
    have hslice : ∀ᵐ y : Fin 2 → ℝ, (∫ t : ℝ, F' (T (t,y)) (basis i)) = 0 := by
      filter_upwards [hTint.prod_left_ae, volume.ae_ne (0 : Fin 2 → ℝ)] with y hy hy0
      have hT0 (t : ℝ) : T (t,y) ≠ 0 := by
        intro h
        apply hy0
        ext j
        have hj := congrArg (fun z : Space => z (i.succAbove j)) h
        simpa [T] using hj
      have heq (t : ℝ) : T (t,y) = T (0,y) + t • basis i := by
        ext j
        refine Fin.succAboveCases i ?_ ?_ j
        · simp [T,basis]
        · intro k
          simp [T,basis,Fin.succAbove_ne]
      have hline (t : ℝ) : HasDerivAt (fun s : ℝ => T (s,y)) (basis i) t := by
        have heqfun : (fun s : ℝ => T (s,y)) = (fun s : ℝ => T (0,y) + s • basis i) := funext heq
        rw [heqfun]
        have h := (hasDerivAt_const t (T (0,y))).add ((hasDerivAt_id t).smul_const (basis i))
        convert h using 1 <;> first | rfl | simp only [zero_add, one_smul]
      have hFD (t : ℝ) : HasDerivAt (fun s : ℝ => F (T (s,y))) (F' (T (t,y)) (basis i)) t :=
        (hderiv _ (hT0 t)).comp_hasDerivAt t (hline t)
      obtain ⟨R, hR, hbound⟩ := hcompact.isCompact.isBounded.exists_pos_norm_lt
      have hzero (t : ℝ) (ht : R ≤ |t|) : F (T (t,y)) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hs
        have hb := hbound _ hs
        have hc := PiLp.norm_apply_le (T (t,y)) i
        have hi : (T (t,y)) i = t := by simp [T]
        rw [hi,Real.norm_eq_abs] at hc
        linarith
      have htop : Tendsto (fun t : ℝ => F (T (t,y))) atTop (𝓝 0) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop R] with t ht
        exact hzero t (ht.trans (le_abs_self t)) |>.symm
      have hbot : Tendsto (fun t : ℝ => F (T (t,y))) atBot (𝓝 0) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_le_atBot (-R)] with t ht
        exact hzero t (by linarith [neg_le_abs t]) |>.symm
      simpa using integral_of_hasDerivAt_of_tendsto hFD hy hbot htop
    rw [ContinuousLinearMap.integral_apply hint]
    calc
      _ = ∫ q : ℝ × (Fin 2 → ℝ), F' (T q) (basis i) :=
        (hT.integral_comp ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding.comp e.symm.measurableEmbedding) _).symm
      _ = ∫ y : Fin 2 → ℝ, ∫ t : ℝ, F' (T (t,y)) (basis i) := integral_prod_symm _ hTint
      _ = 0 := by rw [integral_congr_ae hslice]; simp
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
  intro i
  simpa [EuclideanSpace.basisFun_apply,basis] using hb i

end HFM.F03Field

end replay_8

section replay_9
-- MODULE HFM.F03Bump


open MeasureTheory Filter
open scoped Topology
namespace HFM.F03Field


theorem normalizationBump_properties :
    ContDiff ℝ 1 normalizationBump ∧
    HasCompactSupport normalizationBump ∧
    normalizationBump 0 = 1 ∧
    (∀ z : Space, 0 ≤ normalizationBump z) ∧
    (∀ z : Space, 1 ≤ ‖z‖ → normalizationBump z = 0) := by
  let f : ℝ → ℝ := fun x => (max 0 x)^2
  have hd (x : ℝ) : HasDerivAt f (2 * max 0 x) x := by
    rcases lt_trichotomy x 0 with hx | hx | hx
    · have he : f =ᶠ[nhds x] (fun _ => 0) := by
        filter_upwards [eventually_lt_nhds hx] with y hy
        simp [f, max_eq_left hy.le]
      simpa [max_eq_left hx.le] using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq he
    · subst x
      have hleft : HasDerivWithinAt f 0 (Set.Iic 0) 0 := by
        apply (hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt.congr_of_mem
        · intro y hy; simp [f, max_eq_left (show y ≤ 0 from hy)]
        · simp
      have hright : HasDerivWithinAt f 0 (Set.Ici 0) 0 := by
        have hp : HasDerivAt (fun y : ℝ => y ^ 2) 0 0 := by
          simpa using (hasDerivAt_pow 2 (0 : ℝ))
        apply hp.hasDerivWithinAt.congr_of_mem
        · intro y hy; simp [f, max_eq_right (show 0 ≤ y from hy)]
        · simp
      simpa [Set.Iic_union_Ici, max_self] using hleft.union hright
    · have he : f =ᶠ[nhds x] (fun y => y^2) := by
        filter_upwards [eventually_gt_nhds hx] with y hy
        simp [f, max_eq_right hy.le]
      simpa [max_eq_right hx.le] using ((hasDerivAt_id x).pow 2).congr_of_eventuallyEq he
  have hf : ContDiff ℝ 1 f := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun x => (hd x).differentiableAt, ?_⟩
    have he : deriv f = fun x => 2 * max 0 x := funext fun x => (hd x).deriv
    rw [he]
    fun_prop
  have hv (z : Space) (hz : 1 ≤ ‖z‖) : normalizationBump z = 0 := by
    have h : 1 - ‖z‖ ^ 2 ≤ 0 := by nlinarith
    simp [normalizationBump, max_eq_left h]
  refine ⟨?_, ?_, ?_, ?_, hv⟩
  · exact hf.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) 1)
    intro z hz
    have hn : ‖z‖ ≤ 1 := by
      by_contra hn
      exact hz (hv z (le_of_lt (lt_of_not_ge hn)))
    simpa [Metric.mem_closedBall, dist_zero_right] using hn
  · simp [normalizationBump]
  · intro z; exact sq_nonneg _

end HFM.F03Field

end replay_9

section replay_10
-- MODULE HFM.F03BumpMeans


open MeasureTheory Filter
open scoped Topology
namespace HFM.F03Field



set_option backward.isDefEq.respectTransparency false in
theorem normalizationBump_kernel_means :
    IntegrableOn (renormalizedTestKernel normalizationBump) {z : Space | ‖z‖ < 1} ∧
    (∫ z : Space in {z : Space | ‖z‖ < 1},
      renormalizedTestKernel normalizationBump z) = 0 ∧
    IntegrableOn (fun z : Space => normalizationBump z • F03Kernel.coulombDerivative z)
      {z : Space | 1 ≤ ‖z‖} ∧
    (∫ z : Space in {z : Space | 1 ≤ ‖z‖},
      normalizationBump z • F03Kernel.coulombDerivative z) = 0 := by
  let A : Set Space := {z | ‖z‖ < 1}
  have hv (z : Space) (hz : 1 ≤ ‖z‖) : normalizationBump z = 0 := by
    have h : 1 - ‖z‖ ^ 2 ≤ 0 := by nlinarith
    simp [normalizationBump, max_eq_left h]
  have hfar : Set.EqOn (fun z : Space => normalizationBump z • F03Kernel.coulombDerivative z)
      0 {z : Space | 1 ≤ ‖z‖} := by
    intro z hz
    change normalizationBump z • F03Kernel.coulombDerivative z = (0 : Space →L[ℝ] Space)
    rw [hv z hz]
    ext h i
    simp
  have hfm : IntegrableOn (fun z : Space => normalizationBump z • F03Kernel.coulombDerivative z)
      {z : Space | 1 ≤ ‖z‖} := by
    have hz : IntegrableOn (fun _ : Space => (0 : Space →L[ℝ] Space)) {z : Space | 1 ≤ ‖z‖} := by
      refine ⟨aestronglyMeasurable_const, ?_⟩
      unfold HasFiniteIntegral
      have he : ‖(0 : Space →L[ℝ] Space)‖ₑ = 0 := by
        change (‖(0 : Space →L[ℝ] Space)‖₊ : ENNReal) = 0
        simp
      simp only [he, lintegral_const, zero_mul, ENNReal.zero_lt_top]
    exact hz.congr_fun hfar.symm (isClosed_le continuous_const continuous_norm).measurableSet
  have hfi : (∫ z : Space in {z | 1 ≤ ‖z‖}, normalizationBump z • F03Kernel.coulombDerivative z) = 0 := by
    rw [setIntegral_congr_fun (isClosed_le continuous_const continuous_norm).measurableSet hfar]
    simp
  have hcb : Continuous normalizationBump := by unfold normalizationBump; fun_prop
  have hck : Continuous (fun z : Space => InnerProductSpace.rankOne ℝ z z) := by
    simp_rw [InnerProductSpace.rankOne_def]
    exact (ContinuousLinearMap.smulRightL ℝ Space Space).continuous₂.comp₂
      (innerSL ℝ).continuous continuous_id
  have hmk : Measurable F03Kernel.coulombDerivative := by
    unfold F03Kernel.coulombDerivative
    exact ((measurable_norm.pow_const 3).inv.smul measurable_const).sub
      ((measurable_const.mul (measurable_norm.pow_const 5).inv).smul hck.measurable)
  have hm : AEStronglyMeasurable (renormalizedTestKernel normalizationBump) volume :=
    ((hcb.measurable.sub measurable_const).smul hmk).aestronglyMeasurable
  have hi : IntegrableOn (renormalizedTestKernel normalizationBump) A := by
    have hlocal : IntegrableOn (fun z : Space => 8 * ‖z‖ ^ (-(1 : ℝ))) A := by
      convert (HFM.Static.local_inverse_power_integrable 1 (by norm_num) (by norm_num) 1).const_mul 8 using 1
      simp [IntegrableOn, A, Metric.ball, dist_zero_right]
    apply hlocal.mono' hm.restrict
    filter_upwards [ae_restrict_mem (isOpen_lt continuous_norm continuous_const).measurableSet] with z hz
    by_cases hz0 : z = 0
    · subst z
      change ‖(normalizationBump 0 - normalizationBump 0) • F03Kernel.coulombDerivative 0‖ ≤ _
      simp only [sub_self]
      have he : (0 : ℝ) • F03Kernel.coulombDerivative 0 = 0 := by ext h i; simp
      rw [he, norm_zero]
      positivity
    have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hlt : ‖z‖ < 1 := hz
    have hb : |normalizationBump z - normalizationBump 0| ≤ 2 * ‖z‖ ^ 2 := by
      have hs : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith
      simp only [normalizationBump, norm_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero,
        max_eq_right zero_le_one, one_pow, max_eq_right hs]
      rw [abs_of_nonpos (by nlinarith [sq_nonneg (‖z‖^2)])]
      nlinarith [sq_nonneg (‖z‖^2)]
    rw [renormalizedTestKernel, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ (2 * ‖z‖ ^ 2) * (4 * (‖z‖ ^ 3)⁻¹) :=
        mul_le_mul hb (F03Kernel.norm_coulombDerivative_le z hz0) (norm_nonneg _) (by positivity)
      _ = 8 * ‖z‖ ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg_one]
        field_simp
        ring
  refine ⟨hi, ?_, hfm, hfi⟩
  have hInv (e : Space ≃ₗᵢ[ℝ] Space) (f : Space → ℝ) :
      (∫ z in A, f (e z)) = ∫ z in A, f z := by
    have hp : e ⁻¹' A = A := by ext z; simp [A]
    simpa only [hp] using e.measurePreserving.setIntegral_preimage_emb
      e.toHomeomorph.measurableEmbedding f A
  let D (z : Space) (i j : Fin 3) : ℝ := (renormalizedTestKernel normalizationBump z (basis j)) i
  let I (i j : Fin 3) : ℝ := ∫ z in A, D z i j
  let ev (i j : Fin 3) : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
    (innerSL ℝ (basis i)).comp (ContinuousLinearMap.apply ℝ Space (basis j))
  have hev (i j : Fin 3) (L : Space →L[ℝ] Space) : ev i j L = (L (basis j)) i := by
    simp [ev, basis, EuclideanSpace.inner_single_left]
  have hInt (i j : Fin 3) : IntegrableOn (fun z => D z i j) A := by
    simpa only [hev, IntegrableOn, D] using (ev i j).integrable_comp hi
  have hI (i j : Fin 3) :
      ((∫ z in A, renormalizedTestKernel normalizationBump z) (basis j)) i = I i j := by
    simpa only [hev, I, D] using ((ev i j).integral_comp_comm hi).symm
  let w (z : Space) : ℝ := normalizationBump z - normalizationBump 0
  have hw (e : Space ≃ₗᵢ[ℝ] Space) (z : Space) : w (e z) = w z := by
    simp [w, normalizationBump]
  have hD (z : Space) (i j : Fin 3) : D z i j = w z *
      ((‖z‖ ^ 3)⁻¹ * (if i = j then 1 else 0) -
        (3 * (‖z‖ ^ 5)⁻¹) * z j * z i) := by
    simp [D, w, renormalizedTestKernel, F03Kernel.coulombDerivative, InnerProductSpace.rankOne_apply,
      basis, EuclideanSpace.inner_single_right, mul_assoc, mul_sub]
  have hdiag (i j : Fin 3) : I i i = I j j := by
    let e : Space ≃ₗᵢ[ℝ] Space :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
    have he (z : Space) : D (e z) i i = D z j j := by
      simp only [hD, hw, e.norm_map]
      simp [e, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
    have ht := hInv e (fun z => D z i i)
    simp_rw [he] at ht
    exact ht.symm
  have hoff (i j : Fin 3) (hij : i ≠ j) : I i j = 0 := by
    let e : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.piLpCongrRight 2
      (fun k : Fin 3 => if k = i then LinearIsometryEquiv.neg ℝ else .refl ℝ ℝ)
    have he (z : Space) : D (e z) i j = - D z i j := by
      simp only [hD, hw, e.norm_map]
      simp [e, LinearIsometryEquiv.piLpCongrRight_apply, hij, hij.symm]
    have ht := hInv e (fun z => D z i j)
    simp_rw [he] at ht
    rw [integral_neg] at ht
    dsimp [I] at *
    linarith
  have hA : MeasurableSet A :=
    (isOpen_lt continuous_norm continuous_const).measurableSet
  have htrace : ∑ i : Fin 3, I i i = 0 := by
    calc
      ∑ i : Fin 3, I i i = ∫ z in A, ∑ i : Fin 3, D z i i := by
        exact (integral_finsetSum _ (fun i _ => hInt i i)).symm
      _ = ∫ z in A, (0 : ℝ) := by
        apply setIntegral_congr_fun hA
        intro z hz
        have ht : (∑ i : Fin 3, (F03Kernel.coulombDerivative z (basis i)) i) = 0 := by
          by_cases hz0 : z = 0
          · simp [hz0, F03Kernel.coulombDerivative]
          · exact F03Kernel.coulombDerivative_trace_zero z hz0
        have he (i : Fin 3) : D z i i = w z * (F03Kernel.coulombDerivative z (basis i)) i := by
          simp [D, w, renormalizedTestKernel]
        simp_rw [he]
        rw [← Finset.mul_sum, ht, mul_zero]
      _ = 0 := integral_zero _ _
  have hzero (i j : Fin 3) : I i j = 0 := by
    by_cases hij : i = j
    · subst j
      simp_rw [hdiag _ i] at htrace
      simpa using htrace
    · exact hoff i j hij
  change (∫ z in A, renormalizedTestKernel normalizationBump z) = 0
  have heq : (∫ z in A, renormalizedTestKernel normalizationBump z).toLinearMap =
      (0 : Space →L[ℝ] Space).toLinearMap := by
    apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
    intro j
    ext i
    simpa [basis] using (hI i j).trans (hzero i j)
  exact ContinuousLinearMap.ext (fun v => LinearMap.congr_fun heq v)

end HFM.F03Field

end replay_10

section replay_11
-- MODULE HFM.F03Annulus


open MeasureTheory Filter
open scoped Topology
namespace HFM.F03Field

theorem kernel_annulus_cancellation (r R : ℝ) (hr : 0 < r) (hR : r < R) :
    IntegrableOn F03Kernel.coulombDerivative {z : Space | r < ‖z‖ ∧ ‖z‖ < R} ∧
      (∫ z : Space in {z | r < ‖z‖ ∧ ‖z‖ < R}, F03Kernel.coulombDerivative z) = 0 := by
  let A : Set Space := {z | r < ‖z‖ ∧ ‖z‖ < R}
  let C : Set Space := {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ R}
  have hC : IsCompact C := by
    apply (isCompact_closedBall (0 : Space) R).of_isClosed_subset
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · intro z hz
      simpa [Metric.mem_closedBall, dist_zero_right] using hz.2
  have hAC : A ⊆ C := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hn (z : Space) (hz : z ∈ C) : ‖z‖ ≠ 0 := ne_of_gt (hr.trans_le hz.1)
  have hc : ContinuousOn F03Kernel.coulombDerivative C := by
    have h3 : ContinuousOn (fun z : Space => (‖z‖ ^ 3)⁻¹) C :=
      (continuous_norm.continuousOn.pow 3).inv₀ (fun z hz => pow_ne_zero _ (hn z hz))
    have h5 : ContinuousOn (fun z : Space => (‖z‖ ^ 5)⁻¹) C :=
      (continuous_norm.continuousOn.pow 5).inv₀ (fun z hz => pow_ne_zero _ (hn z hz))
    have hk : Continuous (fun z : Space => InnerProductSpace.rankOne ℝ z z) :=
      by
        simp_rw [InnerProductSpace.rankOne_def]
        exact (ContinuousLinearMap.smulRightL ℝ Space Space).continuous₂.comp₂
          (innerSL ℝ).continuous continuous_id
    exact (h3.smul continuousOn_const).sub ((continuousOn_const.mul h5).smul hk.continuousOn)
  have hi : IntegrableOn F03Kernel.coulombDerivative A :=
    (hc.integrableOn_compact hC).mono_set hAC
  refine ⟨hi, ?_⟩
  have hInv (e : Space ≃ₗᵢ[ℝ] Space) (f : Space → ℝ) :
      (∫ z in A, f (e z)) = ∫ z in A, f z := by
    have hp : e ⁻¹' A = A := by ext z; simp [A]
    simpa only [hp] using e.measurePreserving.setIntegral_preimage_emb
      e.toHomeomorph.measurableEmbedding f A
  let D (z : Space) (i j : Fin 3) : ℝ := (F03Kernel.coulombDerivative z (basis j)) i
  let I (i j : Fin 3) : ℝ := ∫ z in A, D z i j
  let ev (i j : Fin 3) : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
    (innerSL ℝ (basis i)).comp (ContinuousLinearMap.apply ℝ Space (basis j))
  have hev (i j : Fin 3) (L : Space →L[ℝ] Space) : ev i j L = (L (basis j)) i := by
    simp [ev, basis, EuclideanSpace.inner_single_left]
  have hInt (i j : Fin 3) : IntegrableOn (fun z => D z i j) A := by
    simpa only [hev, IntegrableOn, D] using (ev i j).integrable_comp hi
  have hI (i j : Fin 3) :
      ((∫ z in A, F03Kernel.coulombDerivative z) (basis j)) i = I i j := by
    simpa only [hev, I, D] using ((ev i j).integral_comp_comm hi).symm
  have hD (z : Space) (i j : Fin 3) : D z i j =
      (‖z‖ ^ 3)⁻¹ * (if i = j then 1 else 0) -
        (3 * (‖z‖ ^ 5)⁻¹) * z j * z i := by
    simp [D, F03Kernel.coulombDerivative, InnerProductSpace.rankOne_apply,
      basis, EuclideanSpace.inner_single_right, mul_assoc]
  have hdiag (i j : Fin 3) : I i i = I j j := by
    let e : Space ≃ₗᵢ[ℝ] Space :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
    have he (z : Space) : D (e z) i i = D z j j := by
      simp [hD, e, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
    have ht := hInv e (fun z => D z i i)
    simp_rw [he] at ht
    exact ht.symm
  have hoff (i j : Fin 3) (hij : i ≠ j) : I i j = 0 := by
    let e : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.piLpCongrRight 2
      (fun k : Fin 3 => if k = i then LinearIsometryEquiv.neg ℝ else .refl ℝ ℝ)
    have he (z : Space) : D (e z) i j = - D z i j := by
      simp only [hD, e.norm_map]
      simp [e, LinearIsometryEquiv.piLpCongrRight_apply, hij, hij.symm]
    have ht := hInv e (fun z => D z i j)
    simp_rw [he] at ht
    rw [integral_neg] at ht
    dsimp [I] at *
    linarith
  have hA : MeasurableSet A :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have htrace : ∑ i : Fin 3, I i i = 0 := by
    calc
      ∑ i : Fin 3, I i i = ∫ z in A, ∑ i : Fin 3, D z i i := by
        exact (integral_finsetSum _ (fun i _ => hInt i i)).symm
      _ = ∫ z in A, (0 : ℝ) := by
        apply setIntegral_congr_fun hA
        intro z hz
        exact F03Kernel.coulombDerivative_trace_zero z
          (norm_ne_zero_iff.mp (ne_of_gt (hr.trans hz.1)))
      _ = 0 := integral_zero _ _
  have hzero (i j : Fin 3) : I i j = 0 := by
    by_cases hij : i = j
    · subst j
      simp_rw [hdiag _ i] at htrace
      simpa using htrace
    · exact hoff i j hij
  change (∫ z in A, F03Kernel.coulombDerivative z) = 0
  have heq : (∫ z in A, F03Kernel.coulombDerivative z).toLinearMap =
      (0 : Space →L[ℝ] Space).toLinearMap := by
    apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
    intro j
    ext i
    simpa [basis] using (hI i j).trans (hzero i j)
  exact ContinuousLinearMap.ext (fun v => LinearMap.congr_fun heq v)

end HFM.F03Field

end replay_11

section replay_12
-- MODULE HFM.F03FieldConvergence


open MeasureTheory
namespace HFM.F03Field

structure DensityControl (W : Weights) (M : ℝ) (ρ : Space → ℝ) : Prop where
  mass_nonneg : 0 ≤ M
  c1 : ContDiff ℝ 1 ρ
  envelope : ∀ x, |ρ x| ≤ M * spatialWeight W x
  gradient_bounded : BddAbove (Set.range (fun x : Space => ‖fderiv ℝ ρ x‖))

theorem field_absolute_convergence (W : Weights) (M : ℝ) (ρ : Space → ℝ)
    (hρ : DensityControl W M ρ) :
    ∀ x : Space, Integrable (fun y : Space => ρ y • coulomb (x - y)) := by
  intro x
  have hmeas : Measurable coulomb := by unfold coulomb; fun_prop
  have hrmeas : Measurable ρ := hρ.c1.continuous.measurable
  apply ((spatialWeight_coulomb_majorant W x).1.const_mul M).mono'
    (hrmeas.smul (hmeas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  apply ae_of_all
  intro y
  change ‖ρ y • coulomb (x-y)‖ ≤ M * (spatialWeight W y / ‖x-y‖ ^ 2)
  rw [norm_smul, Real.norm_eq_abs, F03Kernel.norm_coulomb]
  calc
    _ ≤ (M * spatialWeight W y) * (‖x-y‖ ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_right (hρ.envelope y) (by positivity)
    _ = _ := by ring

end HFM.F03Field

end replay_12

section replay_13
-- MODULE F03Distribution


open MeasureTheory
namespace HFM.F03Field

set_option maxHeartbeats 600000

/-- Distributional derivative of the repulsive Coulomb kernel (PDF p.7 before
(2.4)), tested against an arbitrary compactly supported C1 scalar function.
The positive delta term belongs to DK; integration by parts puts a minus sign
in front of the entire right-hand side of the test-derivative pairing. -/
theorem coulomb_distributional_derivative (φ : Space → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hcompact : HasCompactSupport φ) :
    Integrable (testKernelPairing φ) ∧
    IntegrableOn (renormalizedTestKernel φ) {z : Space | ‖z‖ < 1} ∧
    IntegrableOn (fun z : Space => φ z • F03Kernel.coulombDerivative z)
      {z : Space | 1 ≤ ‖z‖} ∧
    (∫ z : Space, testKernelPairing φ z) =
      -((∫ z : Space in {z : Space | ‖z‖ < 1}, renormalizedTestKernel φ z) +
        (∫ z : Space in {z : Space | 1 ≤ ‖z‖}, φ z • F03Kernel.coulombDerivative z) +
        ((4 * Real.pi / 3) * φ 0) • ContinuousLinearMap.id ℝ Space) := by
  have hmK : Measurable coulomb := by unfold coulomb; fun_prop
  have hk : Continuous (fun z : Space => InnerProductSpace.rankOne ℝ z z) := by
    simp_rw [InnerProductSpace.rankOne_def]
    exact (ContinuousLinearMap.smulRightL ℝ Space Space).continuous₂.comp₂
      (innerSL ℝ).continuous continuous_id
  have hmD : Measurable F03Kernel.coulombDerivative := by
    unfold F03Kernel.coulombDerivative
    exact ((measurable_norm.pow_const 3).inv.smul measurable_const).sub
      ((measurable_const.mul (measurable_norm.pow_const 5).inv).smul hk.measurable)
  have hcD : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by norm_num)
  obtain ⟨C, hC⟩ := (hcompact.fderiv ℝ).exists_bound_of_continuous hcD
  have hC0 : 0 ≤ C := (norm_nonneg (fderiv ℝ φ 0)).trans (hC 0)
  have hdif (z : Space) : ‖φ z - φ 0‖ ≤ C * ‖z‖ := by
    have h := (convex_univ : Convex ℝ (Set.univ : Set Space)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (hφ.differentiable (by norm_num)) x) (fun x _ => hC x)
      (Set.mem_univ (0 : Space)) (Set.mem_univ z)
    simpa only [sub_zero] using h
  have hn : IntegrableOn (renormalizedTestKernel φ) {z : Space | ‖z‖ < 1} := by
    have heq : {z : Space | ‖z‖ < 1} = Metric.ball 0 1 := by ext z; simp
    rw [heq]
    refine integrableOn_ball_of_norm_le_rpow (C := 4*C) (α := 2) (by simp [Space]) (by norm_num [Space]) ?_ ?_
    · filter_upwards [] with z
      rw [renormalizedTestKernel, norm_smul, Real.norm_eq_abs]
      by_cases hz : z = 0
      · subst z; simp
      · have hp := norm_pos_iff.mpr hz
        calc
          _ ≤ (C * ‖z‖) * (4 * (‖z‖ ^ 3)⁻¹) :=
            mul_le_mul (hdif z) (F03Kernel.norm_coulombDerivative_le z hz)
              (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))
          _ = _ := by
            rw [Real.rpow_neg (norm_nonneg z), Real.rpow_two]
            field_simp

    · exact ((hφ.continuous.measurable.sub measurable_const).smul hmD).aestronglyMeasurable
  have hf : IntegrableOn (fun z : Space => φ z • F03Kernel.coulombDerivative z)
      {z : Space | 1 ≤ ‖z‖} := by
    apply (((hφ.continuous.integrable_of_hasCompactSupport hcompact).norm).const_mul 4).integrableOn.mono'
      (hφ.continuous.measurable.smul hmD).aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem (isClosed_le continuous_const continuous_norm).measurableSet] with z hz
    change ‖φ z • F03Kernel.coulombDerivative z‖ ≤ 4 * ‖φ z‖
    have hp : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hz
    have hk4 : ‖F03Kernel.coulombDerivative z‖ ≤ 4 := by
      apply (F03Kernel.norm_coulombDerivative_le z (norm_pos_iff.mp hp)).trans
      have : 1 ≤ ‖z‖ ^ 3 := one_le_pow₀ hz
      have hi : (‖z‖ ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
      linarith
    rw [norm_smul]
    calc
      _ ≤ ‖φ z‖ * 4 := mul_le_mul_of_nonneg_left hk4 (norm_nonneg _)
      _ = _ := by ring
  have hp : Integrable (testKernelPairing φ) := by
    obtain ⟨R, hR, hsupp⟩ := (hcompact.fderiv ℝ).isCompact.isBounded.exists_pos_norm_lt
    have hloc : IntegrableOn (testKernelPairing φ) (Metric.ball 0 R) := by
      refine integrableOn_ball_of_norm_le_rpow (C := C) (α := 2) (by simp [Space]) (by norm_num [Space]) ?_ ?_
      · filter_upwards [] with z
        rw [testKernelPairing, ContinuousLinearMap.norm_smulRight_apply, F03Kernel.norm_coulomb]
        rw [Real.rpow_neg (norm_nonneg z), Real.rpow_two]
        exact mul_le_mul_of_nonneg_right (hC z) (by positivity)
      · have hms : Measurable (testKernelPairing φ) := by
          unfold testKernelPairing
          exact ((ContinuousLinearMap.smulRightL ℝ Space Space).continuous₂.measurable).comp
            (hcD.measurable.prodMk hmK)
        exact hms.aestronglyMeasurable
    apply ((integrable_indicator_iff (ε' := Space →L[ℝ] Space) (f := testKernelPairing φ) measurableSet_ball).2 hloc).congr
    apply ae_of_all
    intro z
    by_cases hz : z ∈ Metric.ball (0 : Space) R
    · simp [Set.indicator_of_mem hz]
    rw [Set.indicator_of_notMem hz]
    symm
    have hnD : z ∉ tsupport (fderiv ℝ φ) := by
      intro h
      apply hz
      simpa only [Metric.mem_ball, dist_zero_right] using hsupp z h
    have hd0 : fderiv ℝ φ z = 0 := image_eq_zero_of_notMem_tsupport hnD
    simp [testKernelPairing, hd0]
  refine ⟨hp, hn, hf, ?_⟩
  let N : Set Space := {z | ‖z‖ < 1}
  let O : Set Space := {z | 1 ≤ ‖z‖}
  have hN : MeasurableSet N := (isOpen_lt continuous_norm continuous_const).measurableSet
  have hO : MeasurableSet O := (isClosed_le continuous_const continuous_norm).measurableSet
  let B := normalizationBump
  have hB := normalizationBump_properties
  have hM := normalizationBump_kernel_means
  let A : Space → Space →L[ℝ] Space := fun z =>
    N.indicator (renormalizedTestKernel φ) z +
    O.indicator (fun y => φ y • F03Kernel.coulombDerivative y) z -
    φ 0 • (N.indicator (renormalizedTestKernel B) z +
      O.indicator (fun y => B y • F03Kernel.coulombDerivative y) z)
  have hni := (integrable_indicator_iff (ε' := Space →L[ℝ] Space) hN).2 hn
  have hfi := (integrable_indicator_iff (ε' := Space →L[ℝ] Space) hO).2 hf
  have hbni := (integrable_indicator_iff (ε' := Space →L[ℝ] Space) hN).2 hM.1
  have hbfi := (integrable_indicator_iff (ε' := Space →L[ℝ] Space) hO).2 hM.2.2.1
  have ha : Integrable A := (hni.add hfi).sub ((hbni.add hbfi).smul (φ 0))
  have hai : (∫ z, A z) = (∫ z in N, renormalizedTestKernel φ z) +
      (∫ z in O, φ z • F03Kernel.coulombDerivative z) := by
    dsimp [A, B]
    rw [integral_sub (f := fun z => N.indicator (renormalizedTestKernel φ) z + O.indicator (fun y => φ y • F03Kernel.coulombDerivative y) z) (g := fun z => φ 0 • (N.indicator (renormalizedTestKernel normalizationBump) z + O.indicator (fun y => normalizationBump y • F03Kernel.coulombDerivative y) z)) (hni.add hfi) ((hbni.add hbfi).smul (φ 0)),
      integral_add (f := fun z => N.indicator (renormalizedTestKernel φ) z) (g := fun z => O.indicator (fun y => φ y • F03Kernel.coulombDerivative y) z) hni hfi, integral_smul, integral_add (f := fun z => N.indicator (renormalizedTestKernel normalizationBump) z) (g := fun z => O.indicator (fun y => normalizationBump y • F03Kernel.coulombDerivative y) z) hbni hbfi]
    simp only [integral_indicator hN, integral_indicator hO]
    rw [hM.2.1, hM.2.2.2]
    simp
  let ψ : Space → ℝ := fun z => φ z - φ 0 * B z
  let F : Space → Space := fun z => ψ z • coulomb z
  let J : Space → Space →L[ℝ] Space := fun z =>
    A z + testKernelPairing φ z - φ 0 • testKernelPairing B z
  have hj : Integrable J := (ha.add hp).sub (normalizationBump_pairing.1.smul (φ 0))
  have hψ : ContDiff ℝ 1 ψ := hφ.sub (contDiff_const.mul hB.1)
  have hψc : HasCompactSupport ψ := hcompact.sub (hB.2.1.mul_left (f := fun _ : Space => φ 0))
  have hFc : HasCompactSupport F := hψc.smul_right
  have hAz (z : Space) : A z = ψ z • F03Kernel.coulombDerivative z := by
    by_cases hz : ‖z‖ < 1
    · have hzN : z ∈ N := hz
      have hzO : z ∉ O := not_le.mpr hz
      simp [A, Set.indicator_of_mem hzN, Set.indicator_of_notMem hzO,
        renormalizedTestKernel, ψ, B, hB.2.2.1]
      module
    · have hzN : z ∉ N := hz
      have hzO : z ∈ O := le_of_not_gt hz
      simp [A, Set.indicator_of_notMem hzN, Set.indicator_of_mem hzO, ψ]
      module
  have hd (z : Space) (hz : z ≠ 0) : HasFDerivAt F (J z) z := by
    have ht := ((hψ.differentiable (by norm_num)) z).hasFDerivAt.smul
      (F03Kernel.hasFDerivAt_coulomb z hz)
    have he : J z = ψ z • F03Kernel.coulombDerivative z +
        (fderiv ℝ ψ z).smulRight (coulomb z) := by
      apply ContinuousLinearMap.ext
      intro v
      rw [show J z = A z + testKernelPairing φ z - φ 0 • testKernelPairing B z from rfl, hAz]
      dsimp [testKernelPairing]
      rw [show ψ = φ - (fun z => φ 0 * B z) from rfl,
        fderiv_sub ((hφ.differentiable (by norm_num)) z)
          ((contDiff_const.mul hB.1).differentiable (by norm_num) z),
        fderiv_const_mul ((hB.1.differentiable (by norm_num)) z) (φ 0)]
      simp
      module
    rw [he]
    exact ht
  have hz := integral_compact_jacobian_off_origin F J hFc hd hj
  have hiJ : (∫ z, J z) = (∫ z, A z) + (∫ z, testKernelPairing φ z) -
      φ 0 • (∫ z, testKernelPairing B z) := by
    exact (integral_sub (ha.add hp) (normalizationBump_pairing.1.smul (φ 0))).trans
      (by rw [integral_add ha hp]; simp only [Pi.smul_apply]; rw [integral_smul])
  rw [hiJ, hai, normalizationBump_pairing.2] at hz
  dsimp [N, O] at hz
  have hs : φ 0 • (-(4 * Real.pi / 3) • ContinuousLinearMap.id ℝ Space) =
      -(((4 * Real.pi / 3) * φ 0) • ContinuousLinearMap.id ℝ Space) := by
    module
  rw [hs] at hz
  exact eq_neg_of_add_eq_zero_left (by simpa only [sub_neg_eq_add, add_assoc, add_comm, add_left_comm] using hz)

end HFM.F03Field

end replay_13

section replay_14
-- MODULE F03FarTail


open MeasureTheory
namespace HFM.F03Field

/-- Actual signed Coulomb field; identical to the reviewed parent definition. -/
def field (ρ : Space → ℝ) (x : Space) : Space :=
  ∫ y : Space, ρ y • coulomb (x - y)

/-- Far-field differentiation bridge for the Coulomb regularity argument.
The density is merely measurable and vanishes pointwise in the specified ball.
The only decay assumption is absolute Coulomb integrability at its center. -/
theorem far_tail_regular (g : Space → ℝ) (a : Space) (R : ℝ)
    (hR : 0 < R) (hg : Measurable g)
    (hzero : ∀ y ∈ Metric.ball a R, g y = 0)
    (habs : Integrable (fun y : Space => |g y| / ‖a - y‖ ^ 2)) :
    ContDiffOn ℝ 1 (field g) (Metric.ball a (R / 2)) ∧
      ∀ x ∈ Metric.ball a (R / 2),
        Integrable (fun y : Space => g y • F03Kernel.coulombDerivative (x - y)) ∧
        HasFDerivAt (field g)
          (∫ y : Space, g y • F03Kernel.coulombDerivative (x - y)) x := by
  let S := Metric.ball a (R / 2)
  let Q : Space → ℝ := fun y => |g y| / ‖a-y‖ ^ 2
  let D : Space → Space → Space →L[ℝ] Space :=
    fun x y => g y • F03Kernel.coulombDerivative (x-y)
  have hgeom (x : Space) (hx : x ∈ S) (y : Space) (hy : g y ≠ 0) :
      R ≤ ‖a-y‖ ∧ ‖a-y‖ / 2 ≤ ‖x-y‖ ∧ 0 < ‖x-y‖ := by
    have hAy : R ≤ ‖a-y‖ := by
      by_contra! h
      apply hy
      exact hzero y (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using h)
    have hAx : ‖a-x‖ < R/2 := by
      simpa [S, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hx
    have ht := norm_sub_le_norm_sub_add_norm_sub (a : Space) x y
    exact ⟨hAy, by linarith, by linarith⟩
  have hDKmeas : Measurable F03Kernel.coulombDerivative := by
    have hk : Continuous (fun z : Space => InnerProductSpace.rankOne ℝ z z) := by
      simp_rw [InnerProductSpace.rankOne_def]
      exact (ContinuousLinearMap.smulRightL ℝ Space Space).continuous₂.comp₂
        (innerSL ℝ).continuous continuous_id
    unfold F03Kernel.coulombDerivative
    exact ((measurable_norm.pow_const 3).inv.smul measurable_const).sub
      ((measurable_const.mul (measurable_norm.pow_const 5).inv).smul hk.measurable)
  have hDm (x : Space) : AEStronglyMeasurable (D x) :=
    (hg.smul (hDKmeas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  have hKm (x : Space) : AEStronglyMeasurable (fun y => g y • coulomb (x-y)) := by
    have hk : Measurable coulomb := by unfold coulomb; fun_prop
    exact (hg.smul (hk.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  have hzs (z : Space) : (0 : ℝ) • F03Kernel.coulombDerivative z = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    change (0 : ℝ) • (F03Kernel.coulombDerivative z v) = 0
    exact zero_smul ℝ _
  have hbd (x : Space) (hx : x ∈ S) (y : Space) :
      ‖D x y‖ ≤ (32/R) * Q y := by
    by_cases hy : g y = 0
    · simp only [D, Q, hy, abs_zero, zero_div, mul_zero, hzs, norm_zero, le_refl]
    obtain ⟨hAy, hdy, hp⟩ := hgeom x hx y hy
    have hA : 0 < ‖a-y‖ := hR.trans_le hAy
    have hcube : R * ‖a-y‖ ^ 2 / 8 ≤ ‖x-y‖ ^ 3 := by
      calc
        _ ≤ (‖a-y‖ / 2) ^ 3 := by nlinarith [mul_le_mul_of_nonneg_right hAy (sq_nonneg ‖a-y‖)]
        _ ≤ ‖x-y‖ ^ 3 := by gcongr
    dsimp only [D]
    rw [norm_smul, Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left (F03Kernel.norm_coulombDerivative_le _ (norm_pos_iff.mp hp)) (abs_nonneg _)).trans
    have hdiv : 4 * (‖x-y‖ ^ 3)⁻¹ ≤ (32/R) / ‖a-y‖ ^ 2 := by
      rw [div_div]
      apply (le_div_iff₀ (mul_pos hR (pow_pos hA 2))).2
      apply (le_of_eq_of_le (by ring : 4 * (‖x-y‖ ^ 3)⁻¹ * (R * ‖a-y‖ ^ 2) =
        4 * (R * ‖a-y‖ ^ 2) / ‖x-y‖ ^ 3))
      apply (div_le_iff₀ (pow_pos hp 3)).2
      nlinarith
    calc
      _ ≤ |g y| * ((32/R) / ‖a-y‖ ^ 2) := mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)
      _ = _ := by dsimp [Q]; ring
  have hbk (x : Space) (hx : x ∈ S) (y : Space) :
      ‖g y • coulomb (x-y)‖ ≤ 4 * Q y := by
    by_cases hy : g y = 0
    · simp [Q, hy]
    obtain ⟨hAy, hdy, hp⟩ := hgeom x hx y hy
    have hA : 0 < ‖a-y‖ := hR.trans_le hAy
    have hs : ‖a-y‖ ^ 2 ≤ 4 * ‖x-y‖ ^ 2 := by nlinarith [sq_nonneg (‖x-y‖ - ‖a-y‖/2)]
    rw [norm_smul, Real.norm_eq_abs, F03Kernel.norm_coulomb]
    have hi : (‖x-y‖ ^ 2)⁻¹ ≤ 4 / ‖a-y‖ ^ 2 := by
      rw [inv_eq_one_div]
      exact (div_le_div_iff₀ (pow_pos hp 2) (pow_pos hA 2)).2 (by simpa using hs)
    calc
      _ ≤ |g y| * (4 / ‖a-y‖ ^ 2) := mul_le_mul_of_nonneg_left hi (abs_nonneg _)
      _ = _ := by dsimp [Q]; ring
  have hdi (x : Space) (hx : x ∈ S) : Integrable (D x) :=
    (habs.const_mul (32/R)).mono' (hDm x) (Filter.Eventually.of_forall (hbd x hx))
  have hki (x : Space) (hx : x ∈ S) : Integrable (fun y => g y • coulomb (x-y)) :=
    (habs.const_mul 4).mono' (hKm x) (Filter.Eventually.of_forall (hbk x hx))
  have hdiff (y x : Space) (hx : x ∈ S) :
      HasFDerivAt (fun x => g y • coulomb (x-y)) (D x y) x := by
    by_cases hy : g y = 0
    · simpa only [D, hy, hzs, zero_smul] using hasFDerivAt_const (0 : Space) x
    have hp := (hgeom x hx y hy).2.2
    have ht := (F03Kernel.hasFDerivAt_coulomb (x-y) (norm_pos_iff.mp hp)).comp x
      ((hasFDerivAt_id x).sub_const y)
    have ht' := ht.const_smul (g y)
    convert ht' using 1 <;> rfl
  have hder (x : Space) (hx : x ∈ S) :
      HasFDerivAt (field g) (∫ y, D x y) x := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (Metric.isOpen_ball.mem_nhds hx) (Filter.Eventually.of_forall hKm) (hki x hx) (hDm x)
      (bound := fun y => (32/R) * Q y)
    · exact Filter.Eventually.of_forall (fun y x hx => hbd x hx y)
    · exact habs.const_mul (32/R)
    · exact Filter.Eventually.of_forall (fun y x hx => hdiff y x hx)
  have hDc (y : Space) : ContinuousOn (fun x => D x y) S := by
    intro x hx
    by_cases hy : g y = 0
    · simpa only [D, hy, hzs, zero_smul] using (continuousWithinAt_const : ContinuousWithinAt (fun _ : Space => (0 : Space →L[ℝ] Space)) S x)
    have hp := (hgeom x hx y hy).2.2
    have hn : ‖x-y‖ ≠ 0 := ne_of_gt hp
    have hk : Continuous (fun z : Space => InnerProductSpace.rankOne ℝ z z) := by
      simp_rw [InnerProductSpace.rankOne_def]
      exact (ContinuousLinearMap.smulRightL ℝ Space Space).continuous₂.comp₂
        (innerSL ℝ).continuous continuous_id
    have ht : ContinuousAt (fun x : Space => F03Kernel.coulombDerivative (x-y)) x := by
      unfold F03Kernel.coulombDerivative
      have hc : ContinuousAt (fun x : Space => ‖x-y‖) x := continuous_norm.continuousAt.comp (continuousAt_id.sub continuousAt_const)
      exact (((hc.pow 3).inv₀ (pow_ne_zero 3 hn)).smul continuousAt_const).sub
        ((continuousAt_const.mul ((hc.pow 5).inv₀ (pow_ne_zero 5 hn))).smul
          (hk.continuousAt.comp (continuousAt_id.sub continuousAt_const)))
    exact (ht.const_smul (g y)).continuousWithinAt
  have hcont : ContinuousOn (fun x => ∫ y, D x y) S := by
    apply continuousOn_of_dominated (fun x _ => hDm x)
      (fun x hx => Filter.Eventually.of_forall (hbd x hx)) (habs.const_mul (32/R))
    exact Filter.Eventually.of_forall hDc
  refine ⟨?_, fun x hx => ⟨hdi x hx, hder x hx⟩⟩
  apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 0)
    (Metric.isOpen_ball.uniqueDiffOn)).2
  refine ⟨by simp, fun x => ∫ y, D x y, ?_, fun x hx => (hder x hx).hasFDerivWithinAt⟩
  exact contDiffOn_zero.mpr hcont

end HFM.F03Field

end replay_14

section replay_15
-- MODULE F03FieldPV


open MeasureTheory Filter
open scoped Topology
namespace HFM.F03Field

def truncatedGradient (ρ : Space → ℝ) (δ : ℝ) (x : Space) : Space →L[ℝ] Space :=
  ∫ z : Space in {z | δ < ‖z‖}, ρ (x - z) • F03Kernel.coulombDerivative z

def localTerm (ρ : Space → ℝ) (x : Space) : Space →L[ℝ] Space :=
  ((4 * Real.pi / 3) * ρ x) • ContinuousLinearMap.id ℝ Space

set_option maxHeartbeats 600000 in
theorem field_principal_value (W : Weights) (M : ℝ) (ρ : Space → ℝ)
    (hρ : DensityControl W M ρ) :
    ContDiff ℝ 1 (field ρ) ∧
      (∀ x : Space, ∀ δ : ℝ, 0 < δ →
        IntegrableOn (fun z : Space => ρ (x - z) • F03Kernel.coulombDerivative z)
          {z | δ < ‖z‖}) ∧
      (∀ x : Space, Tendsto (fun δ : ℝ => truncatedGradient ρ δ x + localTerm ρ x)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (fderiv ℝ (field ρ) x))) := by
  have hKlocal : LocallyIntegrable coulomb := by
    apply locallyIntegrable_iff.mpr
    intro k hk
    obtain ⟨R, hR, hbound⟩ := hk.isBounded.exists_pos_norm_lt
    have hi : IntegrableOn coulomb (Metric.ball (0 : Space) R) := by
      refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2)
        (by simp [Space]) (by norm_num [Space]) ?_ ?_
      · filter_upwards [] with z
        rw [F03Kernel.norm_coulomb, Real.rpow_neg (norm_nonneg z), Real.rpow_two]
        simp
      · have hm : Measurable coulomb := by unfold coulomb; fun_prop
        exact hm.aestronglyMeasurable
    exact hi.mono_set (fun z hz => by simpa using hbound z hz)
  have hcompactC1 (φ : Space → ℝ) (hφ : ContDiff ℝ 1 φ)
      (hc : HasCompactSupport φ) : ContDiff ℝ 1 (field φ) := by
    have h := hc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hφ hKlocal
    convert h using 1 <;> rfl
  have hcompactFormula (φ : Space → ℝ) (hφ : ContDiff ℝ 1 φ)
      (hc : HasCompactSupport φ) (x : Space) :
      fderiv ℝ (field φ) x =
        (∫ z : Space in {z | ‖z‖ < 1}, renormalizedTestKernel (fun z => φ (x-z)) z) +
        (∫ z : Space in {z | 1 ≤ ‖z‖}, φ (x-z) • F03Kernel.coulombDerivative z) +
        ((4 * Real.pi / 3) * φ x) • ContinuousLinearMap.id ℝ Space := by
    let τ : Space → ℝ := fun z => φ (x-z)
    have hτ : ContDiff ℝ 1 τ := hφ.comp (contDiff_const.sub contDiff_id)
    have hτc : HasCompactSupport τ := hc.comp_homeomorph (Homeomorph.subLeft x)
    have ht (z : Space) : fderiv ℝ τ z = -(fderiv ℝ φ (x-z)) := by
      have hd := ((hφ.differentiable (by norm_num)) (x-z)).hasFDerivAt.comp z
        ((hasFDerivAt_const x z).sub (hasFDerivAt_id z))
      have he : fderiv ℝ τ z = (fderiv ℝ φ (x-z)).comp
          (0 - ContinuousLinearMap.id ℝ Space) := hd.fderiv
      rw [he]
      ext v
      simp
    have hf : HasFDerivAt (field φ)
        (∫ y : Space, (fderiv ℝ φ y).smulRight (coulomb (x-y))) x := by
      have hd := hc.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hφ hKlocal x
      convert hd using 1 <;> rfl
    have he : (∫ z : Space, testKernelPairing τ z) = -(fderiv ℝ (field φ) x) := by
      rw [hf.fderiv, ← integral_neg]
      rw [← integral_sub_left_eq_self
        (fun y : Space => -((fderiv ℝ φ y).smulRight (coulomb (x-y)))) volume x]
      apply integral_congr_ae
      filter_upwards [] with z
      rw [testKernelPairing, ht]
      ext v
      simp
    have hd := (coulomb_distributional_derivative τ hτ hτc).2.2.2
    have hh := neg_inj.mp (he.symm.trans hd)
    simpa only [τ, sub_zero] using hh
  have hcompactPV (φ : Space → ℝ) (hφ : ContDiff ℝ 1 φ)
      (hc : HasCompactSupport φ) (x : Space) :
      Tendsto (fun δ : ℝ => truncatedGradient φ δ x + localTerm φ x)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (fderiv ℝ (field φ) x)) := by
    let τ : Space → ℝ := fun z => φ (x-z)
    let N : Set Space := {z | ‖z‖ < 1}
    let O : Set Space := {z | 1 ≤ ‖z‖}
    let T : ℝ → Set Space := fun δ => {z | δ < ‖z‖}
    let A : ℝ → Set Space := fun δ => {z : Space | δ < ‖z‖ ∧ ‖z‖ < 1}
    have hτ : ContDiff ℝ 1 τ := hφ.comp (contDiff_const.sub contDiff_id)
    have hτc : HasCompactSupport τ := hc.comp_homeomorph (Homeomorph.subLeft x)
    have hd := coulomb_distributional_derivative τ hτ hτc
    have hn : IntegrableOn (renormalizedTestKernel τ) N := hd.2.1
    have ho : IntegrableOn (fun z => τ z • F03Kernel.coulombDerivative z) O := hd.2.2.1
    have hO : MeasurableSet O := (isClosed_le continuous_const continuous_norm).measurableSet
    have hT (δ : ℝ) : MeasurableSet (T δ) := (isOpen_lt continuous_const continuous_norm).measurableSet
    have hAi (δ : ℝ) : IntegrableOn (renormalizedTestKernel τ) (A δ) :=
      hn.mono_set (fun _ h => h.2)
    have hid (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
        truncatedGradient φ δ x =
          (∫ z in A δ, renormalizedTestKernel τ z) +
          (∫ z in O, τ z • F03Kernel.coulombDerivative z) := by
      have hcan := kernel_annulus_cancellation δ 1 hδ hδ1
      have ha : IntegrableOn (fun z => τ z • F03Kernel.coulombDerivative z) (A δ) := by
        apply ((hAi δ).add (hcan.1.smul (τ 0))).congr
        filter_upwards [] with z
        simp only [Pi.add_apply, Pi.smul_apply, renormalizedTestKernel]
        apply ContinuousLinearMap.ext
        intro v
        change (τ z - τ 0) • (F03Kernel.coulombDerivative z v) +
          τ 0 • (F03Kernel.coulombDerivative z v) = τ z • (F03Kernel.coulombDerivative z v)
        module
      have he : (∫ z in A δ, τ z • F03Kernel.coulombDerivative z) =
          ∫ z in A δ, renormalizedTestKernel τ z := by
        calc
          _ = ∫ z in A δ, renormalizedTestKernel τ z + τ 0 • F03Kernel.coulombDerivative z := by
            apply integral_congr_ae
            filter_upwards [] with z
            rw [renormalizedTestKernel]
            apply ContinuousLinearMap.ext
            intro v
            change τ z • (F03Kernel.coulombDerivative z v) =
              (τ z - τ 0) • (F03Kernel.coulombDerivative z v) + τ 0 • (F03Kernel.coulombDerivative z v)
            module
          _ = _ := by
            rw [integral_add (f := renormalizedTestKernel τ) (g := fun z => τ 0 • F03Kernel.coulombDerivative z) (hAi δ) (hcan.1.smul (τ 0)), integral_smul, hcan.2]
            simp
      have heT : T δ = A δ ∪ O := by
        ext z
        dsimp [T, A, O]
        constructor
        · intro hz
          by_cases hz1 : ‖z‖ < 1
          · exact Or.inl ⟨hz, hz1⟩
          · exact Or.inr (le_of_not_gt hz1)
        · rintro (h | h)
          · exact h.1
          · exact hδ1.trans_le h
      have hdis : Disjoint (A δ) O := by
        apply Set.disjoint_left.mpr
        intro z hz hzO
        exact (not_lt_of_ge hzO) hz.2
      change (∫ z in T δ, τ z • F03Kernel.coulombDerivative z) = _
      rw [heT, setIntegral_union hdis hO ha ho, he]
    have hnear : Tendsto (fun δ : ℝ => ∫ z in A δ, renormalizedTestKernel τ z)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (∫ z in N, renormalizedTestKernel τ z)) := by
      have hh := tendsto_integral_filter_of_dominated_convergence
        (l := nhdsWithin 0 (Set.Ioi 0)) (μ := volume.restrict N) (fun z => ‖renormalizedTestKernel τ z‖)
        (F := fun δ : ℝ => (T δ).indicator (renormalizedTestKernel τ))
        (f := renormalizedTestKernel τ)
        (Filter.Eventually.of_forall (fun δ => hn.aestronglyMeasurable.indicator (hT δ)))
        (Filter.Eventually.of_forall (fun δ => Filter.Eventually.of_forall (fun z =>
          norm_indicator_le_norm_self _ _))) hn.norm
        (by
          filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : Space))] with z hz
          have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
          apply tendsto_const_nhds.congr'
          filter_upwards [(eventually_lt_nhds hp).filter_mono nhdsWithin_le_nhds] with δ hδ
          rw [Set.indicator_of_mem (show z ∈ T δ from hδ)])
      have he (δ : ℝ) : N ∩ T δ = A δ := by
        ext z
        exact and_comm
      simp_rw [setIntegral_indicator (hT _), he] at hh
      exact hh
    rw [hcompactFormula φ hφ hc x]
    apply ((hnear.add_const (∫ z in O, τ z • F03Kernel.coulombDerivative z)).add_const
      (((4 * Real.pi / 3) * φ x) • ContinuousLinearMap.id ℝ Space)).congr'
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with δ hδ hδ1
    rw [hid δ hδ hδ1]
    rfl
  have htrunc : ∀ x : Space, ∀ δ : ℝ, 0 < δ →
      IntegrableOn (fun z : Space => ρ (x-z) • F03Kernel.coulombDerivative z)
        {z | δ < ‖z‖} := by
    intro x δ hδ
    have hw : Integrable (fun z : Space => spatialWeight W (x-z) / ‖z‖ ^ 2) := by
      simpa only [sub_sub_cancel] using (spatialWeight_coulomb_majorant W x).1.comp_sub_left x
    have hmρ : Measurable ρ := hρ.c1.continuous.measurable
    have hmD : Measurable F03Kernel.coulombDerivative := by
      unfold F03Kernel.coulombDerivative
      have hk : Continuous (fun z : Space => InnerProductSpace.rankOne ℝ z z) := by
        simp_rw [InnerProductSpace.rankOne_def]
        exact (ContinuousLinearMap.smulRightL ℝ Space Space).continuous₂.comp₂
          (innerSL ℝ).continuous continuous_id
      exact ((measurable_norm.pow_const 3).inv.smul measurable_const).sub
        ((measurable_const.mul (measurable_norm.pow_const 5).inv).smul hk.measurable)
    apply (hw.const_mul (4*M/δ)).integrableOn.mono'
      ((hmρ.comp (measurable_const.sub measurable_id)).smul hmD).aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem (isOpen_lt continuous_const continuous_norm).measurableSet] with z hz
    change ‖ρ (x-z) • F03Kernel.coulombDerivative z‖ ≤
      (4*M/δ) * (spatialWeight W (x-z) / ‖z‖ ^ 2)
    have hp : 0 < ‖z‖ := hδ.trans hz
    have hnz : z ≠ 0 := norm_pos_iff.mp hp
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ (M * spatialWeight W (x-z)) * (4 * (‖z‖ ^ 3)⁻¹) :=
        mul_le_mul (hρ.envelope _) (F03Kernel.norm_coulombDerivative_le z hnz)
          (norm_nonneg _) (mul_nonneg hρ.mass_nonneg (by
            obtain ⟨_, hn, _, _, heq⟩ := spatialProfile_properties W
            rw [← heq]; exact hn _ (norm_nonneg _)))
      _ ≤ _ := by
        have hw0 : 0 ≤ spatialWeight W (x-z) := by
          obtain ⟨_, hn, _, _, heq⟩ := spatialProfile_properties W
          rw [← heq]; exact hn _ (norm_nonneg _)
        have heq1 : M * spatialWeight W (x-z) * (4 * (‖z‖ ^ 3)⁻¹) =
            (4*M*spatialWeight W (x-z)) / ‖z‖ ^ 3 := by ring
        have heq2 : 4*M/δ * (spatialWeight W (x-z) / ‖z‖ ^ 2) =
            (4*M*spatialWeight W (x-z)) / (δ * ‖z‖ ^ 2) := by ring
        rw [heq1, heq2]
        apply (div_le_div_iff₀ (pow_pos hp 3) (mul_pos hδ (pow_pos hp 2)) ).2
        have hnon : 0 ≤ 4*M*spatialWeight W (x-z) := mul_nonneg (mul_nonneg (by norm_num) hρ.mass_nonneg) hw0
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hz.le (sq_nonneg ‖z‖)) hnon |>.trans_eq (by ring)
  refine ⟨?_, htrunc, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro a
    let η : ContDiffBump a := ⟨1, 2, by norm_num, by norm_num⟩
    let φ : Space → ℝ := fun y => η y * ρ y
    let g : Space → ℝ := fun y => (1 - η y) * ρ y
    have hφ : ContDiff ℝ 1 φ := η.contDiff.mul hρ.c1
    have hφc : HasCompactSupport φ := η.hasCompactSupport.mul_right
    have hg : Measurable g := (measurable_const.sub η.continuous.measurable).mul hρ.c1.continuous.measurable
    have hz : ∀ y ∈ Metric.ball a 1, g y = 0 := by
      intro y hy
      have he : η y = 1 := η.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      simp [g, he]
    have hbφ (y : Space) : |φ y| ≤ |ρ y| := by
      dsimp [φ]
      rw [abs_mul, abs_of_nonneg η.nonneg]
      exact mul_le_of_le_one_left (abs_nonneg _) η.le_one
    have hbg (y : Space) : |g y| ≤ |ρ y| := by
      dsimp [g]
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr η.le_one)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [η.nonneg (x := y)])
    have hbase (x : Space) := field_absolute_convergence W M ρ hρ x
    have hgabs : Integrable (fun y : Space => |g y| / ‖a-y‖ ^ 2) := by
      apply (hbase a).norm.mono' (by convert ((hg.norm.div ((measurable_const.sub measurable_id).norm.pow_const 2)).aestronglyMeasurable) using 1 <;> rfl)
      exact Filter.Eventually.of_forall (fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) (sq_nonneg _)),
          norm_smul, Real.norm_eq_abs, F03Kernel.norm_coulomb]
        exact div_le_div_of_nonneg_right (hbg y) (sq_nonneg _))
    have hfar := far_tail_regular g a 1 (by norm_num) hg hz hgabs
    have hφi (x : Space) : Integrable (fun y : Space => φ y • coulomb (x-y)) := by
      apply (hbase x).norm.mono'
        ((hφ.continuous.measurable.smul (by unfold coulomb; fun_prop)).aestronglyMeasurable)
      exact Filter.Eventually.of_forall (fun y => by
        change ‖φ y • coulomb (x-y)‖ ≤ ‖ρ y • coulomb (x-y)‖
        rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hbφ y) (norm_nonneg _))
    have hgi (x : Space) : Integrable (fun y : Space => g y • coulomb (x-y)) := by
      apply (hbase x).norm.mono' ((hg.smul (by unfold coulomb; fun_prop)).aestronglyMeasurable)
      exact Filter.Eventually.of_forall (fun y => by
        change ‖g y • coulomb (x-y)‖ ≤ ‖ρ y • coulomb (x-y)‖
        rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hbg y) (norm_nonneg _))
    have heq : field ρ = fun x => field φ x + field g x := by
      funext x
      rw [field, field, field, ← integral_add (hφi x) (hgi x)]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => by
        dsimp [φ, g]
        rw [← add_smul]
        congr 1
        ring)
    rw [heq]
    exact (hcompactC1 φ hφ hφc).contDiffAt.add
      (hfar.1.contDiffAt (Metric.isOpen_ball.mem_nhds (by simp)))
  ·
    intro a
    let η : ContDiffBump a := ⟨1, 2, by norm_num, by norm_num⟩
    let φ : Space → ℝ := fun y => η y * ρ y
    let g : Space → ℝ := fun y => (1 - η y) * ρ y
    have hφ : ContDiff ℝ 1 φ := η.contDiff.mul hρ.c1
    have hφc : HasCompactSupport φ := η.hasCompactSupport.mul_right
    have hg : Measurable g := (measurable_const.sub η.continuous.measurable).mul hρ.c1.continuous.measurable
    have hz : ∀ y ∈ Metric.ball a 1, g y = 0 := by
      intro y hy
      have he : η y = 1 := η.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      simp [g, he]
    have hbφ (y : Space) : |φ y| ≤ |ρ y| := by
      dsimp [φ]
      rw [abs_mul, abs_of_nonneg η.nonneg]
      exact mul_le_of_le_one_left (abs_nonneg _) η.le_one
    have hbg (y : Space) : |g y| ≤ |ρ y| := by
      dsimp [g]
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr η.le_one)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [η.nonneg (x := y)])
    have hbase (x : Space) := field_absolute_convergence W M ρ hρ x
    have hgabs : Integrable (fun y : Space => |g y| / ‖a-y‖ ^ 2) := by
      apply (hbase a).norm.mono' (by convert ((hg.norm.div ((measurable_const.sub measurable_id).norm.pow_const 2)).aestronglyMeasurable) using 1 <;> rfl)
      exact Filter.Eventually.of_forall (fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) (sq_nonneg _)),
          norm_smul, Real.norm_eq_abs, F03Kernel.norm_coulomb]
        exact div_le_div_of_nonneg_right (hbg y) (sq_nonneg _))
    have hfar := far_tail_regular g a 1 (by norm_num) hg hz hgabs
    have hφi (x : Space) : Integrable (fun y : Space => φ y • coulomb (x-y)) := by
      apply (hbase x).norm.mono'
        ((hφ.continuous.measurable.smul (by unfold coulomb; fun_prop)).aestronglyMeasurable)
      exact Filter.Eventually.of_forall (fun y => by
        change ‖φ y • coulomb (x-y)‖ ≤ ‖ρ y • coulomb (x-y)‖
        rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hbφ y) (norm_nonneg _))
    have hgi (x : Space) : Integrable (fun y : Space => g y • coulomb (x-y)) := by
      apply (hbase x).norm.mono' ((hg.smul (by unfold coulomb; fun_prop)).aestronglyMeasurable)
      exact Filter.Eventually.of_forall (fun y => by
        change ‖g y • coulomb (x-y)‖ ≤ ‖ρ y • coulomb (x-y)‖
        rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hbg y) (norm_nonneg _))
    have heq : field ρ = fun x => field φ x + field g x := by
      funext x
      rw [field, field, field, ← integral_add (hφi x) (hgi x)]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => by
        dsimp [φ, g]
        rw [← add_smul]
        congr 1
        ring)
    have hfa := hfar.2 a (by simp)
    have hder : fderiv ℝ (field ρ) a = fderiv ℝ (field φ) a +
        (∫ y : Space, g y • F03Kernel.coulombDerivative (a-y)) := by
      rw [heq]
      exact (((hcompactC1 φ hφ hφc).differentiable (by norm_num) a).hasFDerivAt.add hfa.2).fderiv
    have hgz : Integrable (fun z : Space => g (a-z) • F03Kernel.coulombDerivative z) := by
      simpa only [sub_sub_cancel] using hfa.1.comp_sub_left a
    have hge : (∫ z : Space, g (a-z) • F03Kernel.coulombDerivative z) =
        ∫ y : Space, g y • F03Kernel.coulombDerivative (a-y) := by
      simpa only [sub_sub_cancel] using integral_sub_left_eq_self
        (fun y : Space => g y • F03Kernel.coulombDerivative (a-y)) volume a
    have hgt (δ : ℝ) (hδ1 : δ < 1) : truncatedGradient g δ a =
        ∫ y : Space, g y • F03Kernel.coulombDerivative (a-y) := by
      rw [truncatedGradient, ← hge]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hzδ
      have hzn : ‖z‖ < 1 := lt_of_le_of_lt (le_of_not_gt hzδ) hδ1
      have hgz0 : g (a-z) = 0 := hz (a-z) (by
        simpa [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg] using hzn)
      apply ContinuousLinearMap.ext
      intro v
      change g (a-z) • (F03Kernel.coulombDerivative z v) = 0
      rw [hgz0, zero_smul]
    have hφt (δ : ℝ) (hδ : 0 < δ) :
        IntegrableOn (fun z : Space => φ (a-z) • F03Kernel.coulombDerivative z) {z | δ < ‖z‖} := by
      have hmD : Measurable F03Kernel.coulombDerivative := by
        unfold F03Kernel.coulombDerivative
        have hk : Continuous (fun z : Space => InnerProductSpace.rankOne ℝ z z) := by
          simp_rw [InnerProductSpace.rankOne_def]
          exact (ContinuousLinearMap.smulRightL ℝ Space Space).continuous₂.comp₂
            (innerSL ℝ).continuous continuous_id
        exact ((measurable_norm.pow_const 3).inv.smul measurable_const).sub
          ((measurable_const.mul (measurable_norm.pow_const 5).inv).smul hk.measurable)
      apply (htrunc a δ hδ).norm.mono'
        (((hφ.continuous.measurable.comp (measurable_const.sub measurable_id)).smul hmD).aestronglyMeasurable.restrict)
      filter_upwards [] with z
      change ‖φ (a-z) • F03Kernel.coulombDerivative z‖ ≤ ‖ρ (a-z) • F03Kernel.coulombDerivative z‖
      rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hbφ _) (norm_nonneg _)
    have hsplit (δ : ℝ) (hδ : 0 < δ) :
        truncatedGradient ρ δ a = truncatedGradient φ δ a + truncatedGradient g δ a := by
      unfold truncatedGradient
      rw [← integral_add (hφt δ hδ) hgz.integrableOn]
      apply integral_congr_ae
      filter_upwards [] with z
      apply ContinuousLinearMap.ext
      intro v
      change ρ (a-z) • (F03Kernel.coulombDerivative z v) =
        φ (a-z) • (F03Kernel.coulombDerivative z v) + g (a-z) • (F03Kernel.coulombDerivative z v)
      dsimp [φ, g]
      module
    have hlocal : localTerm ρ a = localTerm φ a := by
      have he : η a = 1 := η.one_of_mem_closedBall (by simp [η])
      simp only [localTerm, φ, he, one_mul]
    rw [hder]
    apply ((hcompactPV φ hφ hφc a).add_const
      (∫ y : Space, g y • F03Kernel.coulombDerivative (a-y))).congr'
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with δ hδ hδ1
    rw [hsplit δ hδ, hgt δ hδ1, hlocal]
    abel

end HFM.F03Field

end replay_15

section replay_16
-- MODULE F03GradientEpsilon

open MeasureTheory Filter
open scoped Topology
namespace HFM.F03Field
def gradientNorm (ρ : Space → ℝ) : ℝ :=
  sSup (Set.range (fun x : Space => ‖fderiv ℝ ρ x‖))
theorem field_gradient_epsilon_bound (W : Weights) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ) (ρ : Space → ℝ), DensityControl W M ρ →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x : Space,
        ‖fderiv ℝ (field ρ) x‖ ≤
          C * ε * gradientNorm ρ + C * M * (1 + |Real.log ε|) := by
  have hball (r : ℝ) (hr : 0 < r) :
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
  have hmid (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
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
  let P : ℝ := |spatialProfile W 0|
  let B : ℝ := 8 * Real.pi * |∫ r in Set.Ici (0:ℝ), spatialProfile W r|
  let C : ℝ := 1 + 16 * Real.pi + 16 * Real.pi * P + 4 * B + (4 * Real.pi / 3) * P
  have hP : 0 ≤ P := abs_nonneg _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le hP]
  refine ⟨C, hC, ?_⟩
  intro M ρ hρ ε hε hε1 x
  have hM : 0 ≤ M := hρ.mass_nonneg
  have hprof := spatialProfile_properties W
  have hweight (y : Space) : spatialWeight W y ≤ P := by
    rw [← hprof.2.2.2.2 y]
    exact (hprof.2.2.1 (by simp) (norm_nonneg y) (norm_nonneg y)).trans (le_abs_self _)
  have hρP (y : Space) : |ρ y| ≤ M * P :=
    (hρ.envelope y).trans (mul_le_mul_of_nonneg_left (hweight y) hρ.mass_nonneg)
  have hG (y : Space) : ‖fderiv ℝ ρ y‖ ≤ gradientNorm ρ :=
    le_csSup hρ.gradient_bounded ⟨y, rfl⟩
  have hG0 : 0 ≤ gradientNorm ρ := (norm_nonneg (fderiv ℝ ρ 0)).trans (hG 0)
  have hdif (z : Space) : |ρ (x-z) - ρ x| ≤ gradientNorm ρ * ‖z‖ := by
    have h := (convex_univ : Convex ℝ (Set.univ : Set Space)).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hρ.c1.differentiable (by norm_num) y) (fun y _ => hG y)
      (Set.mem_univ x) (Set.mem_univ (x-z))
    simpa only [Real.norm_eq_abs, sub_sub_cancel_left, norm_neg] using h
  have hmD : Measurable F03Kernel.coulombDerivative := by
    have hk : Continuous (fun z : Space => InnerProductSpace.rankOne ℝ z z) := by
      simp_rw [InnerProductSpace.rankOne_def]
      exact (ContinuousLinearMap.smulRightL ℝ Space Space).continuous₂.comp₂
        (innerSL ℝ).continuous continuous_id
    unfold F03Kernel.coulombDerivative
    exact ((measurable_norm.pow_const 3).inv.smul measurable_const).sub
      ((measurable_const.mul (measurable_norm.pow_const 5).inv).smul hk.measurable)
  let b : Space → ℝ := fun z => (Set.Icc 0 ε).indicator (fun _ : ℝ => (1:ℝ)) ‖z‖ / ‖z‖ ^ 2
  let m : Space → ℝ := fun z => (Set.Icc ε 1).indicator (fun t : ℝ => t⁻¹) ‖z‖ / ‖z‖ ^ 2
  let w : Space → ℝ := fun z => spatialWeight W (x-z) / ‖z‖ ^ 2
  have hb := hball ε hε
  have hm := hmid ε hε hε1
  have hw : Integrable w := by
    simpa only [sub_sub_cancel] using (spatialWeight_coulomb_majorant W x).1.comp_sub_left x
  have hwi : (∫ z, w z) ≤ B := by
    have he : (∫ z, w z) = ∫ y : Space, spatialWeight W y / ‖x-y‖ ^ 2 := by
      simpa only [sub_sub_cancel] using integral_sub_left_eq_self
        (fun y : Space => spatialWeight W y / ‖x-y‖ ^ 2) volume x
    rw [he]
    exact (spatialWeight_coulomb_majorant W x).2.trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  have hb0 (z : Space) : 0 ≤ b z := by
    apply div_nonneg _ (sq_nonneg _)
    exact Set.indicator_nonneg (fun _ _ => by norm_num) _
  have hm0 (z : Space) : 0 ≤ m z := by
    apply div_nonneg _ (sq_nonneg _)
    apply Set.indicator_nonneg
    intro r hr
    exact inv_nonneg.mpr (hε.le.trans hr.1)
  have hw0 (z : Space) : 0 ≤ w z := by
    apply div_nonneg _ (sq_nonneg _)
    rw [← hprof.2.2.2.2]
    exact hprof.2.1 _ (norm_nonneg _)
  let T : Set Space := {z | ε ≤ ‖z‖}
  let A : ℝ → Set Space := fun δ => {z | δ < ‖z‖ ∧ ‖z‖ < ε}
  have hT : MeasurableSet T := (isClosed_le continuous_const continuous_norm).measurableSet
  have hnear (δ : ℝ) (hδ : 0 < δ) :
      ‖∫ z in A δ, (ρ (x-z)-ρ x) • F03Kernel.coulombDerivative z‖ ≤
        16 * Real.pi * ε * gradientNorm ρ := by
    have hd (z : Space) (hz : z ∈ A δ) :
        ‖(ρ (x-z)-ρ x) • F03Kernel.coulombDerivative z‖ ≤ (4 * gradientNorm ρ) * b z := by
      have hp : 0 < ‖z‖ := hδ.trans hz.1
      have hmem : ‖z‖ ∈ Set.Icc 0 ε := ⟨(norm_nonneg _), hz.2.le⟩
      rw [norm_smul, Real.norm_eq_abs]
      calc
        _ ≤ (gradientNorm ρ * ‖z‖) * (4 * (‖z‖ ^ 3)⁻¹) :=
          mul_le_mul (hdif z) (F03Kernel.norm_coulombDerivative_le z (norm_pos_iff.mp hp))
            (norm_nonneg _) (mul_nonneg hG0 (norm_nonneg _))
        _ = _ := by
          dsimp [b]
          rw [Set.indicator_of_mem hmem]
          field_simp
    have hi : IntegrableOn (fun z => (4 * gradientNorm ρ) * b z) (A δ) := (hb.1.const_mul (4 * gradientNorm ρ)).integrableOn
    have hi0 : Integrable (fun z => (4 * gradientNorm ρ) * b z) := hb.1.const_mul _
    have hnn : ∀ z, 0 ≤ (4 * gradientNorm ρ) * b z := fun z => mul_nonneg (by positivity) (hb0 z)
    calc
      _ ≤ ∫ z in A δ, (4 * gradientNorm ρ) * b z := norm_integral_le_of_norm_le hi
        (by filter_upwards [ae_restrict_mem (show MeasurableSet (A δ) from
          (isOpen_lt continuous_const continuous_norm).measurableSet.inter
            (isOpen_lt continuous_norm continuous_const).measurableSet)] with z hz; exact hd z hz)
      _ ≤ ∫ z, (4 * gradientNorm ρ) * b z := integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall hnn) hi0
      _ = _ := by rw [integral_const_mul, hb.2]; ring
  let H : Space → ℝ := fun z => (4 * M * P) * m z + (4 * M) * w z
  have hHi : Integrable H := (hm.1.const_mul (4*M*P)).add (hw.const_mul (4*M))
  have hH0 (z : Space) : 0 ≤ H z := add_nonneg
    (mul_nonneg (by positivity) (hm0 z)) (mul_nonneg (by positivity) (hw0 z))
  have htail : ‖∫ z in T, ρ (x-z) • F03Kernel.coulombDerivative z‖ ≤
      16 * Real.pi * M * P * |Real.log ε| + 4 * M * B := by
    have hd (z : Space) (hz : z ∈ T) :
        ‖ρ (x-z) • F03Kernel.coulombDerivative z‖ ≤ H z := by
      have hp : 0 < ‖z‖ := hε.trans_le hz
      rw [norm_smul, Real.norm_eq_abs]
      by_cases hz1 : ‖z‖ ≤ 1
      · have hmem : ‖z‖ ∈ Set.Icc ε 1 := ⟨hz, hz1⟩
        have he : (M*P) * (4 * (‖z‖ ^ 3)⁻¹) = (4*M*P) * m z := by
          dsimp [m]
          rw [Set.indicator_of_mem hmem]
          field_simp
        apply (mul_le_mul (hρP _) (F03Kernel.norm_coulombDerivative_le z (norm_pos_iff.mp hp))
          (norm_nonneg _) (mul_nonneg hρ.mass_nonneg hP)).trans
        rw [he]
        exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hw0 z))
      · have hn1 : 1 ≤ ‖z‖ := (lt_of_not_ge hz1).le
        have hwz : 0 ≤ spatialWeight W (x-z) := by
          rw [← hprof.2.2.2.2]
          exact hprof.2.1 _ (norm_nonneg _)
        have hdiv : 4 * (‖z‖ ^ 3)⁻¹ ≤ 4 / ‖z‖ ^ 2 := by
          rw [← div_eq_mul_inv]
          apply div_le_div_of_nonneg_left (by norm_num) (pow_pos hp 2)
          nlinarith [mul_le_mul_of_nonneg_right hn1 (sq_nonneg ‖z‖)]
        calc
          _ ≤ (M * spatialWeight W (x-z)) * (4 / ‖z‖ ^ 2) :=
            mul_le_mul (hρ.envelope _) ((F03Kernel.norm_coulombDerivative_le z (norm_pos_iff.mp hp)).trans hdiv)
              (norm_nonneg _) (mul_nonneg hρ.mass_nonneg hwz)
          _ = (4*M) * w z := by dsimp [w]; ring
          _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (by positivity) (hm0 z))
    calc
      _ ≤ ∫ z in T, H z := norm_integral_le_of_norm_le hHi.integrableOn
        (by filter_upwards [ae_restrict_mem hT] with z hz; exact hd z hz)
      _ ≤ ∫ z, H z := integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall hH0) hHi
      _ = (4*M*P) * (4*Real.pi*|Real.log ε|) + (4*M) * (∫ z, w z) := by
        rw [integral_add (hm.1.const_mul (4*M*P)) (hw.const_mul (4*M)),
          integral_const_mul, integral_const_mul, hm.2]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hwi (show 0 ≤ 4*M by positivity)]
  have hlocal : ‖localTerm ρ x‖ ≤ (4 * Real.pi / 3) * M * P := by
    calc
      _ = (4 * Real.pi / 3) * |ρ x| := by
        rw [localTerm, norm_smul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (show 0 ≤ 4 * Real.pi / 3 by positivity)]
        simp
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (hρP x) (show 0 ≤ 4 * Real.pi / 3 by positivity)]
  have hpv := field_principal_value W M ρ hρ
  have htr (δ : ℝ) (hδ : 0 < δ) (hδε : δ < ε) :
      ‖truncatedGradient ρ δ x + localTerm ρ x‖ ≤
        16 * Real.pi * ε * gradientNorm ρ +
        16 * Real.pi * M * P * |Real.log ε| + 4 * M * B + (4 * Real.pi / 3) * M * P := by
    have hcan := kernel_annulus_cancellation δ ε hδ hδε
    have hA : MeasurableSet (A δ) := (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
    have hraw : IntegrableOn (fun z => ρ (x-z) • F03Kernel.coulombDerivative z) (A δ) :=
      (hpv.2.1 x δ hδ).mono_set (fun _ h => h.1)
    have hTi : IntegrableOn (fun z => ρ (x-z) • F03Kernel.coulombDerivative z) T :=
      (hpv.2.1 x δ hδ).mono_set (fun _ h => lt_of_lt_of_le hδε h)
    have hdiff : IntegrableOn (fun z => (ρ (x-z)-ρ x) • F03Kernel.coulombDerivative z) (A δ) := by
      apply (hraw.sub (hcan.1.smul (ρ x))).congr
      filter_upwards [] with z
      apply ContinuousLinearMap.ext
      intro v
      change ρ (x-z) • (F03Kernel.coulombDerivative z v) - ρ x • (F03Kernel.coulombDerivative z v) =
        (ρ (x-z)-ρ x) • (F03Kernel.coulombDerivative z v)
      module
    have heA : (∫ z in A δ, ρ (x-z) • F03Kernel.coulombDerivative z) =
        ∫ z in A δ, (ρ (x-z)-ρ x) • F03Kernel.coulombDerivative z := by
      have he : (fun z : Space => ρ (x-z) • F03Kernel.coulombDerivative z) =
          fun z => (ρ (x-z)-ρ x) • F03Kernel.coulombDerivative z + ρ x • F03Kernel.coulombDerivative z := by
        funext z
        apply ContinuousLinearMap.ext
        intro v
        change ρ (x-z) • (F03Kernel.coulombDerivative z v) =
          (ρ (x-z)-ρ x) • (F03Kernel.coulombDerivative z v) + ρ x • (F03Kernel.coulombDerivative z v)
        module
      rw [he, integral_add (f := fun z => (ρ (x-z)-ρ x) • F03Kernel.coulombDerivative z)
        (g := fun z => ρ x • F03Kernel.coulombDerivative z) hdiff (hcan.1.smul (ρ x)), integral_smul, hcan.2]
      simp
    have heS : {z : Space | δ < ‖z‖} = A δ ∪ T := by
      ext z
      constructor
      · intro hz
        by_cases h : ‖z‖ < ε
        · exact Or.inl ⟨hz,h⟩
        · exact Or.inr (le_of_not_gt h)
      · rintro (h | h)
        · exact h.1
        · exact hδε.trans_le h
    have hdis : Disjoint (A δ) T := Set.disjoint_left.mpr (fun z hA hT => not_lt_of_ge hT hA.2)
    have hetr : truncatedGradient ρ δ x =
        (∫ z in A δ, (ρ (x-z)-ρ x) • F03Kernel.coulombDerivative z) +
        (∫ z in T, ρ (x-z) • F03Kernel.coulombDerivative z) := by
      rw [truncatedGradient, heS, setIntegral_union hdis hT hraw hTi, heA]
    rw [hetr]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (hnear δ hδ) htail)) hlocal) |>.trans_eq (by ring)
  have hlim := (hpv.2.2 x).norm
  have hbound : ‖fderiv ℝ (field ρ) x‖ ≤
      16 * Real.pi * ε * gradientNorm ρ +
      16 * Real.pi * M * P * |Real.log ε| + 4 * M * B + (4 * Real.pi / 3) * M * P := by
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds] with δ hδ hδε
    exact htr δ hδ hδε
  have hC1 : 16 * Real.pi ≤ C := by dsimp [C]; nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le hP]
  have hC2 : 16 * Real.pi * P ≤ C := by dsimp [C]; nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le hP]
  have hC3 : 4 * B + (4 * Real.pi / 3) * P ≤ C := by dsimp [C]; nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le hP]
  apply hbound.trans
  nlinarith [mul_le_mul_of_nonneg_right hC1 (mul_nonneg hε.le hG0),
    mul_le_mul_of_nonneg_right hC2 (mul_nonneg hρ.mass_nonneg (abs_nonneg (Real.log ε))),
    mul_le_mul_of_nonneg_right hC3 hρ.mass_nonneg]

end HFM.F03Field

end replay_16

section replay_17
-- MODULE F03GradientDifference

open MeasureTheory
namespace HFM.F03Field
theorem field_gradient_difference_bound (W : Weights) (G : ℝ) (hG : 0 ≤ G) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M₁ M₂ : ℝ) (ρ₁ ρ₂ : Space → ℝ),
      DensityControl W M₁ ρ₁ → DensityControl W M₂ ρ₂ →
      gradientNorm ρ₁ ≤ G → gradientNorm ρ₂ ≤ G →
      ∀ d : ℝ, 0 ≤ d → (∀ x, |ρ₁ x - ρ₂ x| ≤ d * spatialWeight W x) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x : Space,
        ‖fderiv ℝ (field ρ₁) x - fderiv ℝ (field ρ₂) x‖ ≤
          C * ε + C * (1 + |Real.log ε|) * d := by
  obtain ⟨A, hA, hεbound⟩ := field_gradient_epsilon_bound W
  let C : ℝ := A * (1 + 2 * G)
  have hC : 0 < C := mul_pos hA (by linarith)
  refine ⟨C, hC, ?_⟩
  intro M₁ M₂ ρ₁ ρ₂ h₁ h₂ hG₁ hG₂ d hd hdiff ε hε hε1 x
  let σ : Space → ℝ := fun y => ρ₁ y - ρ₂ y
  have hf (y : Space) : fderiv ℝ σ y = fderiv ℝ ρ₁ y - fderiv ℝ ρ₂ y :=
    fderiv_sub (h₁.c1.differentiable (by norm_num) y) (h₂.c1.differentiable (by norm_num) y)
  have hgn (y : Space) : ‖fderiv ℝ σ y‖ ≤ 2 * G := by
    rw [hf]
    apply (norm_sub_le _ _).trans
    have h1 : ‖fderiv ℝ ρ₁ y‖ ≤ G := (le_csSup h₁.gradient_bounded ⟨y,rfl⟩).trans hG₁
    have h2 : ‖fderiv ℝ ρ₂ y‖ ≤ G := (le_csSup h₂.gradient_bounded ⟨y,rfl⟩).trans hG₂
    linarith
  have hσ : DensityControl W d σ := {
    mass_nonneg := hd
    c1 := h₁.c1.sub h₂.c1
    envelope := hdiff
    gradient_bounded := ⟨2*G, by rintro _ ⟨y,rfl⟩; exact hgn y⟩ }
  have hσG : gradientNorm σ ≤ 2*G := csSup_le (Set.range_nonempty _) (by
    rintro _ ⟨y,rfl⟩
    exact hgn y)
  have heq : field σ = fun y => field ρ₁ y - field ρ₂ y := by
    funext y
    rw [field, field, field, ← integral_sub
      (field_absolute_convergence W M₁ ρ₁ h₁ y) (field_absolute_convergence W M₂ ρ₂ h₂ y)]
    apply integral_congr_ae
    filter_upwards [] with z
    change (ρ₁ z - ρ₂ z) • coulomb (y-z) = ρ₁ z • coulomb (y-z) - ρ₂ z • coulomb (y-z)
    module
  have hder : fderiv ℝ (field σ) x =
      fderiv ℝ (field ρ₁) x - fderiv ℝ (field ρ₂) x := by
    rw [heq]
    exact fderiv_sub ((field_principal_value W M₁ ρ₁ h₁).1.differentiable (by norm_num) x)
      ((field_principal_value W M₂ ρ₂ h₂).1.differentiable (by norm_num) x)
  rw [← hder]
  apply (hεbound d σ hσ ε hε hε1 x).trans
  have hA0 : 0 ≤ A := hA.le
  have hC1 : A * (2 * G) ≤ C := by dsimp [C]; nlinarith
  have hC2 : A ≤ C := by dsimp [C]; nlinarith
  have hlog : 0 ≤ 1 + |Real.log ε| := by positivity
  have hfirst : A * ε * gradientNorm σ ≤ C * ε := by
    calc
      _ ≤ A * ε * (2*G) := mul_le_mul_of_nonneg_left hσG (mul_nonneg hA0 hε.le)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hC1 hε.le]
  have hsecond : A * d * (1 + |Real.log ε|) ≤ C * (1 + |Real.log ε|) * d := by
    nlinarith [mul_le_mul_of_nonneg_right hC2 (mul_nonneg hd hlog)]
  exact add_le_add hfirst hsecond

end HFM.F03Field

end replay_17

section replay_18
-- MODULE F03GradientLog


open MeasureTheory Filter
open scoped Topology
namespace HFM.F03Field

theorem field_gradient_log_bound (W : Weights) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Space → ℝ, DensityControl W M ρ → ∀ x : Space,
      ‖fderiv ℝ (field ρ) x‖ ≤ C * (1 + Real.log (1 + gradientNorm ρ)) := by
  obtain ⟨A, hA, hepsilon⟩ := field_gradient_epsilon_bound W
  refine ⟨A*(1+M), by positivity, ?_⟩
  intro ρ hρ x
  have hG (y : Space) : ‖fderiv ℝ ρ y‖ ≤ gradientNorm ρ :=
    le_csSup hρ.gradient_bounded ⟨y, rfl⟩
  have hG0 : 0 ≤ gradientNorm ρ := (norm_nonneg (fderiv ℝ ρ 0)).trans (hG 0)
  have ht : 0 < 1+gradientNorm ρ := by linarith
  have hε : 0 < (1+gradientNorm ρ)⁻¹ := inv_pos.mpr ht
  have hε1 : (1+gradientNorm ρ)⁻¹ ≤ 1 := (inv_le_one₀ ht).mpr (by linarith)
  have hsmall : (1+gradientNorm ρ)⁻¹ * gradientNorm ρ ≤ 1 :=
    (inv_mul_le_one₀ ht).mpr (by linarith)
  have hlog : 0 ≤ Real.log (1+gradientNorm ρ) := Real.log_nonneg (by linarith)
  have he := hepsilon M ρ hρ _ hε hε1 x
  rw [Real.log_inv, abs_neg, abs_of_nonneg hlog] at he
  calc
    _ ≤ A*(1+gradientNorm ρ)⁻¹*gradientNorm ρ + A*M*(1+Real.log (1+gradientNorm ρ)) := he
    _ ≤ A+A*M*(1+Real.log (1+gradientNorm ρ)) := by
      apply add_le_add _ le_rfl
      nlinarith only [mul_le_mul_of_nonneg_left hsmall hA.le]
    _ ≤ _ := by nlinarith only [mul_nonneg hA.le hlog]

end HFM.F03Field

end replay_18

section replay_19
-- MODULE HFM.F04Generic

open Set Metric Filter Topology


namespace HFM.F04Generic

/-- Generic Banach-space version of the prescribed global IVP adapter.
This also applies to continuous-linear-operator-valued variational equations.
C¹ refers only to the trajectory's time variable. -/
theorem prescribed_global_IVP
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℝ → E → E)
    (hF : Continuous (fun q : ℝ × E => F q.1 q.2))
    (K : NNReal) (hK : ∀ t : ℝ, LipschitzWith K (F t))
    (t₀ : ℝ) (z₀ : E) :
    ∃ sol : ℝ → E,
      ContDiff ℝ 1 sol ∧ sol t₀ = z₀ ∧
      (∀ t : ℝ, HasDerivAt sol (F t (sol t)) t) ∧
      ∀ other : ℝ → E,
        other t₀ = z₀ →
        (∀ t : ℝ, HasDerivAt other (F t (other t)) t) → other = sol := by
  classical
  have internal_reconstruction (F : ℝ → E → E)
      (hF : Continuous (fun q : ℝ × E => F q.1 q.2))
      (K : NNReal) (hK : ∀ t : ℝ, LipschitzWith K (F t))
      (t₀ : ℝ) (z₀ : E)
      (hex : ∃ sol : ℝ → E, sol t₀ = z₀ ∧
        ∀ t, HasDerivAt sol (F t (sol t)) t) :
      ∃ sol : ℝ → E,
        ContDiff ℝ 1 sol ∧ sol t₀ = z₀ ∧
        (∀ t : ℝ, HasDerivAt sol (F t (sol t)) t) ∧
        ∀ other : ℝ → E, other t₀ = z₀ →
          (∀ t : ℝ, HasDerivAt other (F t (other t)) t) → other = sol := by
    obtain ⟨sol, hinit, hsol⟩ := hex
    have hd : Differentiable ℝ sol := fun t => (hsol t).differentiableAt
    have hc : Continuous (fun t => F t (sol t)) :=
      hF.comp (continuous_id.prodMk hd.continuous)
    have hder : deriv sol = fun t => F t (sol t) := funext fun t => (hsol t).deriv
    refine ⟨sol, contDiff_one_iff_deriv.mpr ⟨hd, hder ▸ hc⟩, hinit, hsol, ?_⟩
    intro other hother hother'
    exact ODE_solution_unique_univ (s := fun _ => univ)
      (fun t => (hK t).lipschitzOnWith)
      (fun t => ⟨hother' t, mem_univ _⟩)
      (fun t => ⟨hsol t, mem_univ _⟩) (hother.trans hinit.symm)
  have internal_uniform_local_exists (F : ℝ → E → E)
      (hF : Continuous (fun q : ℝ × E => F q.1 q.2))
      (K : NNReal) (hK : ∀ t : ℝ, LipschitzWith K (F t))
      (s : ℝ) (x : E) :
      ∃ sol : ℝ → E, sol s = x ∧
        ∀ t ∈ Icc (s - ((K : ℝ) + 1)⁻¹) (s + ((K : ℝ) + 1)⁻¹),
          HasDerivWithinAt sol (F t (sol t))
            (Icc (s - ((K : ℝ) + 1)⁻¹) (s + ((K : ℝ) + 1)⁻¹)) t := by
    have hc : Continuous (fun t : ℝ => F t 0) :=
      hF.comp (continuous_id.prodMk continuous_const)
    obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hc.continuousOn : ContinuousOn (fun t : ℝ => F t 0)
        (Icc (s - ((K : ℝ) + 1)⁻¹) (s + ((K : ℝ) + 1)⁻¹)))
    let B : NNReal := ⟨max b 0, le_max_right _ _⟩
    have hB : ∀ t ∈ Icc (s - ((K : ℝ) + 1)⁻¹) (s + ((K : ℝ) + 1)⁻¹),
        ‖F t 0‖ ≤ B := fun t ht => (hb t ht).trans (le_max_left _ _)
    let A : NNReal := B + K * ‖x‖₊ + 1
    let L : NNReal := (K + 1) * A
    let d : ℝ := ((K : ℝ) + 1)⁻¹
    have hd : 0 < d := inv_pos.mpr (by positivity)
    let st : Icc (s - d) (s + d) := ⟨s, by constructor <;> linarith⟩
    have hp : IsPicardLindelof F st x A 0 L K := by
      refine ⟨fun t _ => (hK t).lipschitzOnWith, ?_, ?_, ?_⟩
      · intro y _
        exact (hF.comp (continuous_id.prodMk continuous_const)).continuousOn
      · intro t ht y hy
        have hy' : dist y x ≤ (A : ℝ) := hy
        have hn : ‖y‖ ≤ ‖x‖ + (A : ℝ) := by
          have := norm_le_norm_add_norm_sub x y
          rw [← dist_eq_norm, dist_comm x y] at this
          linarith
        have hdiff := (hK t).dist_le_mul y 0
        simp only [dist_eq_norm, sub_zero] at hdiff
        have hh := norm_le_norm_add_norm_sub (F t 0) (F t y)
        rw [norm_sub_rev] at hh
        have hzero := hB t ht
        have hA : (A : ℝ) = (B : ℝ) + (K : ℝ) * ‖x‖ + 1 := by simp [A]
        have hL : (L : ℝ) = ((K : ℝ) + 1) * (A : ℝ) := by simp [L]
        rw [hL]
        nlinarith [mul_le_mul_of_nonneg_left hn K.coe_nonneg]
      · change (L : ℝ) * max ((s + d) - s) (s - (s - d)) ≤ (A : ℝ) - 0
        simp only [add_sub_cancel_left, sub_sub_cancel, max_self, sub_zero]
        have hne : (K : ℝ) + 1 ≠ 0 := by positivity
        dsimp [L, d]
        field_simp
        exact le_rfl
    exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have internal_patch_horizons (F : ℝ → E → E)
      (K : NNReal) (hK : ∀ t : ℝ, LipschitzWith K (F t))
      (s : ℝ) (x : E)
      (hex : ∀ n : ℕ, ∃ sol : ℝ → E, sol s = x ∧
        ∀ t ∈ Ioo (s - (n + 1 : ℝ)) (s + (n + 1 : ℝ)),
          HasDerivAt sol (F t (sol t)) t) :
      ∃ sol : ℝ → E, sol s = x ∧ ∀ t, HasDerivAt sol (F t (sol t)) t := by
    classical
    choose α hα0 hα using hex
    let J (n : ℕ) := Ioo (s - (n + 1 : ℝ)) (s + (n + 1 : ℝ))
    have hs (n : ℕ) : s ∈ J n := by
      have hn : (0 : ℝ) < n + 1 := by positivity
      dsimp [J]
      constructor <;> linarith
    have hcover (t : ℝ) : ∃ n, t ∈ J n := by
      obtain ⟨n, hn⟩ := exists_nat_gt |t - s|
      refine ⟨n, ?_⟩
      dsimp [J]
      constructor <;> linarith [le_abs_self (t - s), neg_abs_le (t - s)]
    have hcompat (n m : ℕ) : EqOn (α n) (α m) (J n ∩ J m) := by
      intro t ht
      let a := max (s - (n + 1 : ℝ)) (s - (m + 1 : ℝ))
      let b := min (s + (n + 1 : ℝ)) (s + (m + 1 : ℝ))
      have hJ : Ioo a b = J n ∩ J m := by
        ext u
        simp only [a, b, J, mem_Ioo, max_lt_iff, lt_min_iff, mem_inter_iff]
        tauto
      have hss : s ∈ Ioo a b := hJ.symm ▸ ⟨hs n, hs m⟩
      have htt : t ∈ Ioo a b := hJ.symm ▸ ht
      apply ODE_solution_unique_of_mem_Ioo (s := fun _ => univ)
        (fun u _ => (hK u).lipschitzOnWith) hss
        (fun u hu => ⟨hα n u ((hJ ▸ hu).1), mem_univ _⟩)
        (fun u hu => ⟨hα m u ((hJ ▸ hu).2), mem_univ _⟩)
        ((hα0 n).trans (hα0 m).symm) htt
    let pick (t : ℝ) : ℕ := (hcover t).choose
    have hpick (t : ℝ) : t ∈ J (pick t) := (hcover t).choose_spec
    let sol (t : ℝ) := α (pick t) t
    have heq (n : ℕ) : EqOn sol (α n) (J n) :=
      fun t ht => hcompat (pick t) n ⟨hpick t, ht⟩
    refine ⟨sol, ?_, ?_⟩
    · exact (heq 0 (hs 0)).trans (hα0 0)
    · intro t
      let n := pick t
      have hnh : J n ∈ nhds t := isOpen_Ioo.mem_nhds (hpick t)
      have hevent : sol =ᶠ[nhds t] α n := Filter.eventually_of_mem hnh (heq n)
      have hval : sol t = α n t := heq n (hpick t)
      rw [hval]
      exact (hα n t (hpick t)).congr_of_eventuallyEq hevent
  have mesh
      (F : ℝ → E → E) (d : ℝ) (hd : 0 < d)
      (hlocal : ∀ s : ℝ, ∀ x : E,
        ∃ sol : ℝ → E, sol s = x ∧
          ∀ t ∈ Set.Ioo (s - d) (s + d), HasDerivAt sol (F t (sol t)) t)
      (s : ℝ) (x : E) :
      ∀ n : ℕ, ∃ sol : ℝ → E, sol s = x ∧
        ∀ t ∈ Set.Ioo (s - (n + 1 : ℝ)) (s + (n + 1 : ℝ)),
          HasDerivAt sol (F t (sol t)) t := by
    classical
    have hcut
        (f g : ℝ → E)
        (a b a' b' c : ℝ)
        (hc : c ∈ Ioo a b) (hc' : c ∈ Ioo a' b')
        (heq : f c = g c)
        (hf : ∀ t ∈ Ioo a b, HasDerivAt f (F t (f t)) t)
        (hg : ∀ t ∈ Ioo a' b', HasDerivAt g (F t (g t)) t) :
        ∀ t ∈ Ioo a b', HasDerivAt (fun u => if u ≤ c then f u else g u)
          (F t (if t ≤ c then f t else g t)) t := by
      intro t ht
      rcases lt_trichotomy t c with hlt | he | hgt
      · have hevent : (fun u => if u ≤ c then f u else g u) =ᶠ[𝓝 t] f := by
          filter_upwards [eventually_lt_nhds hlt] with u hu
          exact if_pos hu.le
        simpa only [if_pos hlt.le] using
          (hf t ⟨ht.1, hlt.trans hc.2⟩).congr_of_eventuallyEq hevent
      · subst t
        have hleft : HasDerivWithinAt (fun u => if u ≤ c then f u else g u)
            (F c (f c)) (Iic c) c :=
          (hf c hc).hasDerivWithinAt.congr (fun u hu => if_pos hu) (if_pos le_rfl)
        have hright : HasDerivWithinAt (fun u => if u ≤ c then f u else g u)
            (F c (f c)) (Ici c) c := by
          have hh := (hg c hc').hasDerivWithinAt (s := Ici c)
          rw [← heq] at hh
          apply hh.congr
          · intro u hu
            by_cases h : u ≤ c
            · have huc : u = c := le_antisymm h hu
              subst u
              simpa using heq
            · exact if_neg h
          · simpa using heq
        have hh := hleft.union hright
        rw [Iic_union_Ici, hasDerivWithinAt_univ] at hh
        simpa only [if_pos le_rfl] using hh
      · have hevent : (fun u => if u ≤ c then f u else g u) =ᶠ[𝓝 t] g := by
          filter_upwards [eventually_gt_nhds hgt] with u hu
          exact if_neg (not_le_of_gt hu)
        simpa only [if_neg (not_le_of_gt hgt)] using
          (hg t ⟨hc'.1.trans hgt, ht.2⟩).congr_of_eventuallyEq hevent
    let h : ℝ := d / 2
    have hh : 0 < h := by dsimp [h]; positivity
    have hd' : d = 2 * h := by dsimp [h]; ring
    have hfinite : ∀ m : ℕ, ∃ f : ℝ → E, f s = x ∧
        ∀ t ∈ Set.Ioo (s - ((m : ℝ) + 1) * h) (s + ((m : ℝ) + 1) * h),
          HasDerivAt f (F t (f t)) t := by
      intro m
      induction m with
      | zero =>
          obtain ⟨f, hf0, hf⟩ := hlocal s x
          refine ⟨f, hf0, fun t ht => hf t ?_⟩
          rcases ht with ⟨hta, htb⟩
          simp only [Nat.cast_zero, zero_add, one_mul] at hta htb
          constructor <;> linarith
      | succ m ih =>
          obtain ⟨f, hf0, hf⟩ := ih
          let a : ℝ := s - ((m : ℝ) + 1) * h
          let b : ℝ := s + ((m : ℝ) + 1) * h
          let cR : ℝ := s + ((m : ℝ) + 1 / 2) * h
          let cL : ℝ := s - ((m : ℝ) + 1 / 2) * h
          have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          have hrad : 0 < ((m : ℝ) + 1 / 2) * h := by positivity
          have hR : cR ∈ Set.Ioo a b := by
            dsimp [cR, a, b]
            constructor <;> nlinarith
          obtain ⟨gR, hgR0, hgR⟩ := hlocal cR (f cR)
          have hcR : cR ∈ Set.Ioo (cR - d) (cR + d) := by
            constructor <;> linarith
          let p : ℝ → E := fun t => if t ≤ cR then f t else gR t
          have hp : ∀ t ∈ Set.Ioo a (cR + d), HasDerivAt p (F t (p t)) t :=
            hcut f gR a b (cR - d) (cR + d) cR hR hcR hgR0.symm hf hgR
          have hcL : cL ∈ Set.Ioo (cL - d) (cL + d) := by
            constructor <;> linarith
          have hcLp : cL ∈ Set.Ioo a (cR + d) := by
            dsimp [cL, a, cR]
            constructor <;> nlinarith
          have hLR : cL ≤ cR := by dsimp [cL, cR]; linarith
          have hpL : p cL = f cL := if_pos hLR
          obtain ⟨gL, hgL0, hgL⟩ := hlocal cL (f cL)
          let q : ℝ → E := fun t => if t ≤ cL then gL t else p t
          have hq : ∀ t ∈ Set.Ioo (cL - d) (cR + d),
              HasDerivAt q (F t (q t)) t :=
            hcut gL p (cL - d) (cL + d) a (cR + d) cL hcL hcLp
              (hgL0.trans hpL.symm) hgL hp
          refine ⟨q, ?_, fun t ht => hq t ?_⟩
          · have hsL : ¬s ≤ cL := by dsimp [cL]; linarith
            have hsR : s ≤ cR := by dsimp [cR]; linarith
            simpa only [q, p, if_neg hsL, if_pos hsR] using hf0
          · dsimp [cL, cR]
            simp only [Nat.cast_add, Nat.cast_one] at ht
            constructor <;> nlinarith [ht.1, ht.2]
    intro n
    obtain ⟨m, hm⟩ := exists_nat_gt (((n : ℝ) + 1) / h)
    have hnm : (n : ℝ) + 1 < (m : ℝ) * h := (div_lt_iff₀ hh).mp hm
    obtain ⟨f, hf0, hf⟩ := hfinite m
    refine ⟨f, hf0, fun t ht => hf t ?_⟩
    constructor <;> nlinarith [ht.1, ht.2]
  apply internal_reconstruction F hF K hK t₀ z₀
  apply internal_patch_horizons F K hK t₀ z₀
  let d : ℝ := ((K : ℝ) + 1)⁻¹
  apply mesh F d (by dsimp [d]; positivity) ?_ t₀ z₀
  intro s x
  obtain ⟨sol, hinit, hsol⟩ := internal_uniform_local_exists F hF K hK s x
  refine ⟨sol, hinit, fun t ht => ?_⟩
  exact (hsol t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

end HFM.F04Generic

end replay_19

section replay_20
-- MODULE HFM.F04Flow


namespace HFM.F04Flow

/-- Prescribed time-continuous field with one global spatial Lipschitz constant. -/
structure GlobalField (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E → E
  continuous : Continuous (fun q : ℝ × E => toFun q.1 q.2)
  K : NNReal
  lipschitz : ∀ t : ℝ, LipschitzWith K (toFun t)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Actual trajectory chosen from the proved Banach-space global IVP theorem.
Arguments are final time, base time, and base state, in that order. -/
def flow (F : GlobalField E) (t s : ℝ) (z : E) : E :=
  (Classical.choose (F04Generic.prescribed_global_IVP
    F.toFun F.continuous F.K F.lipschitz s z)) t

theorem flow_trajectory (F : GlobalField E) (s : ℝ) (z : E) :
    ContDiff ℝ 1 (fun t : ℝ => flow F t s z) ∧
      ∀ t : ℝ, HasDerivAt (fun u : ℝ => flow F u s z)
        (F.toFun t (flow F t s z)) t := by
  have h := Classical.choose_spec (F04Generic.prescribed_global_IVP
    F.toFun F.continuous F.K F.lipschitz s z)
  exact ⟨h.1, h.2.2.1⟩

end HFM.F04Flow

end replay_20

section replay_21
-- MODULE HFM.F04Variation


namespace HFM.F04Variation

/-- A08: the genuine operator-valued IVP for a continuous bounded coefficient.
The coefficient is actual CLM data; no flow derivative or Liouville property
is assumed. Uniqueness ranges over all differentiable competing paths. -/
theorem linear_variational_IVP
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : ℝ → E →L[ℝ] E) (hA : Continuous A)
    (K : NNReal) (hK : ∀ t : ℝ, ‖A t‖ ≤ (K : ℝ)) (s : ℝ) :
    ∃ U : ℝ → E →L[ℝ] E,
      ContDiff ℝ 1 U ∧ U s = ContinuousLinearMap.id ℝ E ∧
      (∀ t : ℝ, HasDerivAt U ((A t).comp (U t)) t) ∧
      (∀ t : ℝ, ‖U t‖ ≤ Real.exp ((K : ℝ) * |t - s|)) ∧
      ∀ V : ℝ → E →L[ℝ] E,
        V s = ContinuousLinearMap.id ℝ E →
        (∀ t : ℝ, HasDerivAt V ((A t).comp (V t)) t) → V = U := by
  have hc : Continuous (fun q : ℝ × (E →L[ℝ] E) => (A q.1).comp q.2) :=
    (hA.comp continuous_fst).clm_comp continuous_snd
  have hl (t : ℝ) : LipschitzWith K (fun B : E →L[ℝ] E => (A t).comp B) := by
    apply LipschitzWith.of_dist_le_mul
    intro B C
    rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hK t) (norm_nonneg _))
  obtain ⟨U, hUc, hUs, hU, huniq⟩ := HFM.F04Generic.prescribed_global_IVP
    (fun t B => (A t).comp B) hc K hl s (ContinuousLinearMap.id ℝ E)
  refine ⟨U, hUc, hUs, hU, ?_, huniq⟩
  have hb (t : ℝ) : ‖(A t).comp (U t)‖ ≤ (K : ℝ) * ‖U t‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hK t) (norm_nonneg _))
  have hinit : ‖U s‖ ≤ 1 := by rw [hUs]; exact ContinuousLinearMap.norm_id_le
  intro t
  by_cases ht : s ≤ t
  · have hg := norm_le_gronwallBound_of_norm_deriv_right_le (K := (K : ℝ)) (ε := 0) (δ := 1)
      (hUc.continuous.continuousOn : ContinuousOn U (Set.Icc s t))
      (fun u _ => (hU u).hasDerivWithinAt) hinit
      (fun u _ => by simpa using hb u) t (show t ∈ Set.Icc s t from ⟨ht, le_rfl⟩)
    simpa [gronwallBound_ε0, abs_of_nonneg (sub_nonneg.mpr ht)] using hg
  · have hf (u : ℝ) : HasDerivAt (fun u => U (-u)) (-((A (-u)).comp (U (-u)))) u := by
      simpa only [Function.comp_def, neg_one_smul] using (hU (-u)).scomp u (hasDerivAt_neg u)
    have hg := norm_le_gronwallBound_of_norm_deriv_right_le (K := (K : ℝ)) (ε := 0) (δ := 1)
      ((hUc.continuous.comp continuous_neg).continuousOn :
        ContinuousOn (fun u => U (-u)) (Set.Icc (-s) (-t)))
      (fun u _ => (hf u).hasDerivWithinAt)
      (by simpa using hinit)
      (fun u _ => by simpa using hb (-u)) (-t)
      (show -t ∈ Set.Icc (-s) (-t) from ⟨by linarith, le_rfl⟩)
    rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge ht))]
    simpa [gronwallBound_ε0, sub_eq_add_neg, add_comm] using hg

end HFM.F04Variation

end replay_21

section replay_22
-- MODULE HFM.F04InitialDefinitions


namespace HFM.F04InitialDerivative
open F04Flow

def coefficient (F : GlobalField Phase) (s : ℝ) (z : Phase) (t : ℝ) :
    Phase →L[ℝ] Phase :=
  fderiv ℝ (F.toFun t) (flow F t s z)

def variational (F : GlobalField Phase) (s : ℝ) (L : NNReal)
    (hA : ∀ z : Phase, Continuous (coefficient F s z))
    (hL : ∀ t : ℝ, ∀ y : Phase, ‖fderiv ℝ (F.toFun t) y‖ ≤ (L : ℝ))
    (t : ℝ) (z : Phase) : Phase →L[ℝ] Phase :=
  (Classical.choose (F04Variation.linear_variational_IVP (coefficient F s z)
    (hA z) L (fun u => hL u (flow F u s z)) s)) t

end HFM.F04InitialDerivative

end replay_22

section replay_23
-- MODULE HFM.F04FlowCore


namespace HFM.F04Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem flow_initial (F : GlobalField E) (s : ℝ) (z : E) :
    flow F s s z = z := by
  exact (Classical.choose_spec (F04Generic.prescribed_global_IVP
    F.toFun F.continuous F.K F.lipschitz s z)).2.1

theorem flow_evolution (F : GlobalField E) (t r s : ℝ) (z : E) :
    flow F t r (flow F r s z) = flow F t s z := by
  have hbase := Classical.choose_spec (F04Generic.prescribed_global_IVP
    F.toFun F.continuous F.K F.lipschitz s z)
  have hnew := Classical.choose_spec (F04Generic.prescribed_global_IVP
    F.toFun F.continuous F.K F.lipschitz r (flow F r s z))
  have heq : (fun u : ℝ => flow F u s z) =
      Classical.choose (F04Generic.prescribed_global_IVP
        F.toFun F.continuous F.K F.lipschitz r (flow F r s z)) :=
    hnew.2.2.2 _ rfl hbase.2.2.1
  exact (congrFun heq t).symm

theorem flow_stability (F : GlobalField E) (t s : ℝ) (z z' : E) :
    ‖flow F t s z - flow F t s z'‖ ≤
      Real.exp ((F.K : ℝ) * |t - s|) * ‖z - z'‖ := by
  have hz := Classical.choose_spec (F04Generic.prescribed_global_IVP
    F.toFun F.continuous F.K F.lipschitz s z)
  have hz' := Classical.choose_spec (F04Generic.prescribed_global_IVP
    F.toFun F.continuous F.K F.lipschitz s z')
  have hc : Continuous (fun u : ℝ => flow F u s z - flow F u s z') :=
    hz.1.continuous.sub hz'.1.continuous
  have hd (u : ℝ) : HasDerivAt (fun u => flow F u s z - flow F u s z')
      (F.toFun u (flow F u s z) - F.toFun u (flow F u s z')) u :=
    (hz.2.2.1 u).sub (hz'.2.2.1 u)
  have hb (u : ℝ) :
      ‖F.toFun u (flow F u s z) - F.toFun u (flow F u s z')‖ ≤
        (F.K : ℝ) * ‖flow F u s z - flow F u s z'‖ := by
    simpa only [dist_eq_norm] using
      (F.lipschitz u).dist_le_mul (flow F u s z) (flow F u s z')
  have hi : ‖flow F s s z - flow F s s z'‖ ≤ ‖z - z'‖ := by
    have h0 : flow F s s z = z := hz.2.1
    have h0' : flow F s s z' = z' := hz'.2.1
    rw [h0, h0']
  by_cases ht : s ≤ t
  · have hg := norm_le_gronwallBound_of_norm_deriv_right_le
      (K := (F.K : ℝ)) (ε := 0) (δ := ‖z - z'‖)
      (hc.continuousOn : ContinuousOn (fun u => flow F u s z - flow F u s z') (Set.Icc s t))
      (fun u _ => (hd u).hasDerivWithinAt) hi
      (fun u _ => by simpa using hb u) t (show t ∈ Set.Icc s t from ⟨ht, le_rfl⟩)
    simpa [gronwallBound_ε0, abs_of_nonneg (sub_nonneg.mpr ht), mul_comm] using hg
  · have hr (u : ℝ) : HasDerivAt
        (fun u => flow F (-u) s z - flow F (-u) s z')
        (-(F.toFun (-u) (flow F (-u) s z) - F.toFun (-u) (flow F (-u) s z'))) u := by
      simpa only [Function.comp_def, neg_one_smul] using
        (hd (-u)).scomp u (hasDerivAt_neg u)
    have hg := norm_le_gronwallBound_of_norm_deriv_right_le
      (K := (F.K : ℝ)) (ε := 0) (δ := ‖z - z'‖)
      ((hc.comp continuous_neg).continuousOn : ContinuousOn
        (fun u => flow F (-u) s z - flow F (-u) s z') (Set.Icc (-s) (-t)))
      (fun u _ => (hr u).hasDerivWithinAt)
      (by simpa using hi)
      (fun u _ => by simpa only [Function.comp_def, norm_neg, add_zero] using hb (-u)) (-t)
      (show -t ∈ Set.Icc (-s) (-t) from ⟨by linarith, le_rfl⟩)
    rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge ht))]
    simpa [gronwallBound_ε0, sub_eq_add_neg, add_comm, mul_comm] using hg

end HFM.F04Flow

end replay_23

section replay_24
-- MODULE HFM.F04UniformTaylor


namespace HFM.F04UniformTaylor

/-- A09: uniform spatial first-order remainder on a compact tube inside an open
spatial neighborhood. Only continuity in time is required. The derivative in
both hypotheses and conclusion is the actual spatial Fréchet derivative. -/
theorem uniform_spatial_first_order_remainder
    (F : ℝ → Phase → Phase) (a b : ℝ) (hab : a ≤ b)
    (S U : Set Phase) (hS : IsCompact S) (hU : IsOpen U) (hSU : S ⊆ U)
    (hF : ContinuousOn (fun q : ℝ × Phase => F q.1 q.2) (Set.Icc a b ×ˢ U))
    (hdF : ∀ t ∈ Set.Icc a b, ∀ y ∈ U, DifferentiableAt ℝ (F t) y)
    (hDF : ContinuousOn (fun q : ℝ × Phase => fderiv ℝ (F q.1) q.2)
      (Set.Icc a b ×ˢ U)) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t ∈ Set.Icc a b, ∀ y ∈ S, ∀ h : Phase, ‖h‖ < δ →
        y + h ∈ U ∧
        ‖F t (y + h) - F t y - fderiv ℝ (F t) y h‖ ≤ ε * ‖h‖ := by
  obtain ⟨r, hr, hsub⟩ := hS.exists_cthickening_subset_open hU hSU
  have hcomp : IsCompact (Set.Icc a b ×ˢ Metric.cthickening r S) :=
    isCompact_Icc.prod hS.cthickening
  have hcont := hDF.mono (Set.prod_mono (Set.Subset.refl _) hsub)
  have huni := hcomp.uniformContinuousOn_of_continuous hcont
  intro ε hε
  obtain ⟨η, hη, hηbound⟩ := Metric.uniformContinuousOn_iff.mp huni ε hε
  let δ : ℝ := min r η
  have hδ : 0 < δ := lt_min hr hη
  refine ⟨δ, hδ, ?_⟩
  intro t ht y hy h hh
  have hballU : Metric.ball y δ ⊆ U := by
    intro w hw
    exact hsub (Metric.mem_cthickening_of_dist_le w y r S hy
      ((Metric.mem_ball.mp hw).le.trans (min_le_left r η)))
  have hyball : y ∈ Metric.ball y δ := Metric.mem_ball_self hδ
  have hyhball : y + h ∈ Metric.ball y δ := by
    simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using hh
  refine ⟨hballU hyhball, ?_⟩
  let A : Phase →L[ℝ] Phase := fderiv ℝ (F t) y
  have hb (w : Phase) (hw : w ∈ Metric.ball y δ) :
      ‖fderiv ℝ (F t) w - A‖ ≤ ε := by
    have hwr : w ∈ Metric.cthickening r S :=
      Metric.mem_cthickening_of_dist_le w y r S hy
        ((Metric.mem_ball.mp hw).le.trans (min_le_left r η))
    have hyr : y ∈ Metric.cthickening r S := Metric.self_subset_cthickening S hy
    have hdist : dist (t, w) (t, y) < η := by
      change max (dist t t) (dist w y) < η
      rw [dist_self, max_eq_right dist_nonneg]
      exact lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right r η)
    simpa only [dist_eq_norm, A] using
      (hηbound (t, w) ⟨ht, hwr⟩ (t, y) ⟨ht, hyr⟩ hdist).le
  have hder (w : Phase) (hw : w ∈ Metric.ball y δ) :
      HasFDerivWithinAt (fun w => F t w - A w)
        (fderiv ℝ (F t) w - A) (Metric.ball y δ) w :=
    ((hdF t ht w (hballU hw)).hasFDerivAt.sub A.hasFDerivAt).hasFDerivWithinAt
  have hm := (convex_ball y δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hder hb hyball hyhball
  simpa [A, map_add, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hm

end HFM.F04UniformTaylor

end replay_24

section replay_25
-- MODULE HFM.F04InitialDerivative

namespace HFM.F04InitialDerivative
open F04Flow




theorem hasFDerivAt_flow_initial (F : GlobalField Phase)
    (hdF : ∀ t : ℝ, Differentiable ℝ (F.toFun t))
    (hDF : Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2))
    (L : NNReal)
    (hL : ∀ t : ℝ, ∀ y : Phase, ‖fderiv ℝ (F.toFun t) y‖ ≤ (L : ℝ))
    (s : ℝ) :
    ∃ hA : ∀ z : Phase, Continuous (coefficient F s z),
      ∀ (t : ℝ) (z : Phase), HasFDerivAt (fun y : Phase => flow F t s y)
        (variational F s L hA hL t z) z := by
  have hA : ∀ z : Phase, Continuous (coefficient F s z) := by
    intro z
    exact hDF.comp (continuous_id.prodMk (flow_trajectory F s z).1.continuous)
  refine ⟨hA, ?_⟩
  let U := variational F s L hA hL
  have hU (z : Phase) :
      ContDiff ℝ 1 (fun t => U t z) ∧
      U s z = ContinuousLinearMap.id ℝ Phase ∧
      (∀ t, HasDerivAt (fun u => U u z) ((coefficient F s z t).comp (U t z)) t) ∧
      (∀ t, ‖U t z‖ ≤ Real.exp ((L : ℝ) * |t-s|)) := by
    have hh := Classical.choose_spec (F04Variation.linear_variational_IVP
      (coefficient F s z) (hA z) L (fun u => hL u (flow F u s z)) s)
    exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1⟩
  intro t z
  let R (h : Phase) (u : ℝ) := flow F u s (z+h) - flow F u s z - U u z h
  let D (h : Phase) (u : ℝ) :=
    F.toFun u (flow F u s (z+h)) - F.toFun u (flow F u s z) -
      coefficient F s z u (U u z h)
  have hRder (h : Phase) (u : ℝ) : HasDerivAt (R h) (D h u) u := by
    have hu := ((hU z).2.2.1 u).clm_apply (hasDerivAt_const u h)
    convert! (((flow_trajectory F s (z+h)).2 u).sub ((flow_trajectory F s z).2 u)).sub hu using 1
    simp [D, ContinuousLinearMap.comp_apply]
  have hRzero (h : Phase) : R h s = 0 := by
    simp [R, flow_initial, (hU z).2.1]
  have hRcont (h : Phase) : Continuous (R h) :=
    continuous_iff_continuousAt.mpr (fun u => (hRder h u).continuousAt)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  change (fun h : Phase => R h t) =o[nhds 0] (fun h => h)
  apply Asymptotics.isLittleO_iff.2
  intro ε hε
  let a := min s t
  let b := max s t
  let T := |t-s|
  let C := Real.exp ((F.K : ℝ)*T)
  let M : ℝ := (L : ℝ)+1
  let B := C / M * (Real.exp (M*T)-1)
  have hT : 0 ≤ T := abs_nonneg _
  have hC : 0 < C := Real.exp_pos _
  have hM : 0 < M := by dsimp [M]; positivity
  have hB : 0 ≤ B := by
    exact mul_nonneg (div_nonneg hC.le hM.le)
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hM.le hT)))
  let η := ε / (B+1)
  have hη : 0 < η := div_pos hε (by linarith)
  have hηB : η*B ≤ ε := by
    have he : η*(B+1)=ε := by dsimp [η]; field_simp
    nlinarith
  have hab : a ≤ b := min_le_max
  let S := (fun u : ℝ => flow F u s z) '' Set.Icc a b
  have hS : IsCompact S := isCompact_Icc.image (flow_trajectory F s z).1.continuous
  obtain ⟨δ, hδ, hrem⟩ := F04UniformTaylor.uniform_spatial_first_order_remainder
    F.toFun a b hab S Set.univ hS isOpen_univ (Set.subset_univ _)
    F.continuous.continuousOn (fun u _ y _ => hdF u y) hDF.continuousOn η hη
  have htime (u : ℝ) (hu : u ∈ Set.Icc a b) : |u-s| ≤ T := by
    dsimp [a,b,T] at *
    by_cases hst : s ≤ t
    · rw [min_eq_left hst, max_eq_right hst] at hu
      rw [abs_of_nonneg (sub_nonneg.mpr hu.1), abs_of_nonneg (sub_nonneg.mpr hst)]
      linarith [hu.2]
    · have hts := le_of_not_ge hst
      rw [min_eq_right hts, max_eq_left hts] at hu
      rw [abs_of_nonpos (sub_nonpos.mpr hu.2), abs_of_nonpos (sub_nonpos.mpr hts)]
      linarith [hu.1]
  have hΔ (h : Phase) (u : ℝ) (hu : u ∈ Set.Icc a b) :
      ‖flow F u s (z+h)-flow F u s z‖ ≤ C*‖h‖ := by
    have hh := flow_stability F u s (z+h) z
    simp only [add_sub_cancel_left] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (htime u hu) F.K.coe_nonneg))
      (norm_nonneg h))
  filter_upwards [Metric.ball_mem_nhds (0 : Phase) (div_pos hδ hC)] with h hh
  have hhsmall : ‖h‖ < δ/C := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have hsmall : C*‖h‖ < δ := by nlinarith [(lt_div_iff₀ hC).mp hhsmall]
  have hforce (u : ℝ) (hu : u ∈ Set.Icc a b) :
      ‖D h u‖ ≤ M*‖R h u‖ + η*C*‖h‖ := by
    let Δ := flow F u s (z+h)-flow F u s z
    have hΔsmall : ‖Δ‖ < δ := (hΔ h u hu).trans_lt hsmall
    have hb := (hrem u hu (flow F u s z) ⟨u, hu, rfl⟩ Δ hΔsmall).2
    have hnorm : ‖F.toFun u (flow F u s (z+h)) - F.toFun u (flow F u s z) -
        coefficient F s z u Δ‖ ≤ η*‖Δ‖ := by
      simpa [Δ, coefficient, add_sub_cancel] using hb
    have hid : D h u = coefficient F s z u (R h u) +
        (F.toFun u (flow F u s (z+h)) - F.toFun u (flow F u s z) -
          coefficient F s z u Δ) := by
      simp only [D, R, map_sub, Δ]
      abel
    rw [hid]
    calc
      ‖_ + _‖ ≤ ‖coefficient F s z u (R h u)‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (L : ℝ)*‖R h u‖ + η*‖Δ‖ := by
        apply add_le_add _ hnorm
        exact ((coefficient F s z u).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hL u _) (norm_nonneg _))
      _ ≤ M*‖R h u‖ + η*C*‖h‖ := by
        have hd := mul_le_mul_of_nonneg_left (hΔ h u hu) hη.le
        dsimp [M]
        dsimp [Δ] at *
        nlinarith [norm_nonneg (R h u)]
  have hbound : ‖R h t‖ ≤ η*B*‖h‖ := by
    by_cases hst : s ≤ t
    · have hg := norm_le_gronwallBound_of_norm_deriv_right_le
        (K := M) (ε := η*C*‖h‖) (δ := 0)
        ((hRcont h).continuousOn : ContinuousOn (R h) (Set.Icc s t))
        (fun u _ => (hRder h u).hasDerivWithinAt)
        (by simp [hRzero])
        (fun u hu => hforce u (by simpa [a,b,min_eq_left hst,max_eq_right hst] using
          (show u ∈ Set.Icc s t from ⟨hu.1,hu.2.le⟩)))
        t (show t ∈ Set.Icc s t from ⟨hst,le_rfl⟩)
      calc
        ‖R h t‖ ≤ gronwallBound 0 M (η*C*‖h‖) (t-s) := hg
        _ = η*B*‖h‖ := by
          rw [gronwallBound_of_K_ne_0 (ne_of_gt hM)]
          dsimp [B,T]
          rw [abs_of_nonneg (sub_nonneg.mpr hst)]
          ring
    · have hts := le_of_not_ge hst
      have hdneg (u : ℝ) : HasDerivAt (fun u => R h (-u)) (-D h (-u)) u := by
        simpa only [Function.comp_def, neg_one_smul] using
          (hRder h (-u)).scomp u (hasDerivAt_neg u)
      have hg := norm_le_gronwallBound_of_norm_deriv_right_le
        (K := M) (ε := η*C*‖h‖) (δ := 0)
        (((hRcont h).comp continuous_neg).continuousOn :
          ContinuousOn (fun u => R h (-u)) (Set.Icc (-s) (-t)))
        (fun u _ => (hdneg u).hasDerivWithinAt)
        (by simp [hRzero])
        (fun u hu => by
          rw [norm_neg]
          apply hforce
          dsimp [a,b]
          rw [min_eq_right hts,max_eq_left hts]
          constructor <;> linarith [hu.1,hu.2])
        (-t) (show -t ∈ Set.Icc (-s) (-t) from ⟨by linarith,le_rfl⟩)
      calc
        ‖R h t‖ = ‖R h (-(-t))‖ := by simp
        _ ≤ gronwallBound 0 M (η*C*‖h‖) (-t-(-s)) := hg
        _ = η*B*‖h‖ := by
          rw [gronwallBound_of_K_ne_0 (ne_of_gt hM)]
          dsimp [B,T]
          rw [abs_of_nonpos (sub_nonpos.mpr hts)]
          ring
  exact hbound.trans (mul_le_mul_of_nonneg_right hηB (norm_nonneg h))

end HFM.F04InitialDerivative

end replay_25

section replay_26
-- MODULE HFM.F04VariationJoint

namespace HFM.F04InitialDerivative
open F04Flow Filter




theorem variational_joint_continuous (F : GlobalField Phase)
    (hdF : ∀ t : ℝ, Differentiable ℝ (F.toFun t))
    (hDF : Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2))
    (L : NNReal)
    (hL : ∀ t : ℝ, ∀ y : Phase, ‖fderiv ℝ (F.toFun t) y‖ ≤ (L : ℝ))
    (s : ℝ) :
    ∃ hA : ∀ z : Phase, Continuous (coefficient F s z),
      Continuous (fun q : ℝ × Phase => variational F s L hA hL q.1 q.2) := by
  have hflow : Continuous (fun q : ℝ × Phase => flow F q.1 s q.2) := by
    apply continuous_iff_continuousAt.2
    intro q
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have hmajor : Tendsto (fun p : ℝ × Phase =>
        Real.exp ((F.K : ℝ)*|p.1-s|)*‖p.2-q.2‖ +
          ‖flow F p.1 s q.2-flow F q.1 s q.2‖) (nhds q) (nhds 0) := by
      have hc : Continuous (fun p : ℝ × Phase =>
          Real.exp ((F.K : ℝ)*|p.1-s|)*‖p.2-q.2‖ +
            ‖flow F p.1 s q.2-flow F q.1 s q.2‖) := by
        have htime := (flow_trajectory F s q.2).1.continuous
        fun_prop
      simpa using (hc.continuousAt (x := q)).tendsto
    apply squeeze_zero' (Filter.Eventually.of_forall (fun p => norm_nonneg _))
      (Filter.Eventually.of_forall ?_) hmajor
    intro p
    exact (show ‖flow F p.1 s p.2-flow F q.1 s q.2‖ ≤ ‖flow F p.1 s p.2-flow F p.1 s q.2‖+‖flow F p.1 s q.2-flow F q.1 s q.2‖ from by simpa only [dist_eq_norm] using dist_triangle (flow F p.1 s p.2) (flow F p.1 s q.2) (flow F q.1 s q.2)).trans
      (add_le_add (flow_stability F p.1 s p.2 q.2) le_rfl)
  have hAJ : Continuous (fun q : ℝ × Phase => coefficient F s q.2 q.1) :=
    hDF.comp (continuous_fst.prodMk hflow)
  have hA : ∀ z : Phase, Continuous (coefficient F s z) := by
    intro z
    exact hDF.comp (continuous_id.prodMk (flow_trajectory F s z).1.continuous)
  refine ⟨hA, ?_⟩
  let U := variational F s L hA hL
  have hU (z : Phase) :
      ContDiff ℝ 1 (fun t => U t z) ∧
      U s z = ContinuousLinearMap.id ℝ Phase ∧
      (∀ t, HasDerivAt (fun u => U u z) ((coefficient F s z t).comp (U t z)) t) ∧
      (∀ t, ‖U t z‖ ≤ Real.exp ((L : ℝ)*|t-s|)) := by
    have hh := Classical.choose_spec (F04Variation.linear_variational_IVP
      (coefficient F s z) (hA z) L (fun u => hL u (flow F u s z)) s)
    exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1⟩
  have hparam (z : Phase) (T : ℝ) (hT : 0 < T) (ε : ℝ) (hε : 0 < ε) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ w : Phase, dist w z < δ →
        ∀ u ∈ Set.Icc (s-T) (s+T), ‖U u w-U u z‖ ≤ ε := by
    let C := Real.exp ((L : ℝ)*T)
    let M : ℝ := (L : ℝ)+1
    let B := C/M*(Real.exp (M*T)-1)
    have hC : 0 < C := Real.exp_pos _
    have hM : 0 < M := by dsimp [M]; positivity
    have hB : 0 ≤ B := mul_nonneg (div_nonneg hC.le hM.le)
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hM.le hT.le)))
    let η := ε/(B+1)
    have hη : 0 < η := div_pos hε (by linarith)
    have hηB : η*B ≤ ε := by
      have he : η*(B+1)=ε := by dsimp [η]; field_simp
      nlinarith
    have hcpt : IsCompact (Set.Icc (s-T) (s+T) ×ˢ Metric.closedBall z 1) :=
      isCompact_Icc.prod (isCompact_closedBall z 1)
    obtain ⟨ρ, hρ, hrho⟩ := Metric.uniformContinuousOn_iff.mp
      (hcpt.uniformContinuousOn_of_continuous hAJ.continuousOn) η hη
    refine ⟨min 1 ρ, lt_min zero_lt_one hρ, ?_⟩
    intro w hw
    have hcoeff (v : ℝ) (hv : v ∈ Set.Icc (s-T) (s+T)) :
        ‖coefficient F s w v-coefficient F s z v‖ ≤ η := by
      have hwball : w ∈ Metric.closedBall z 1 :=
        Metric.mem_closedBall.mpr (hw.le.trans (min_le_left _ _))
      have hdist : dist (v,w) (v,z) < ρ := by
        change max (dist v v) (dist w z) < ρ
        simpa using hw.trans_le (min_le_right _ _)
      simpa only [dist_eq_norm] using (hrho (v,w) ⟨hv,hwball⟩ (v,z)
        ⟨hv,Metric.mem_closedBall_self zero_le_one⟩ hdist).le
    let R (v : ℝ) := U v w-U v z
    let D (v : ℝ) := (coefficient F s w v).comp (U v w)-
      (coefficient F s z v).comp (U v z)
    have hder (v : ℝ) : HasDerivAt R (D v) v := by
      convert! ((hU w).2.2.1 v).sub ((hU z).2.2.1 v) using 1
    have hzero : R s = 0 := by simp [R,(hU w).2.1,(hU z).2.1]
    have hcont : Continuous R := continuous_iff_continuousAt.mpr (fun v => (hder v).continuousAt)
    have hforce (v : ℝ) (hv : v ∈ Set.Icc (s-T) (s+T)) :
        ‖D v‖ ≤ M*‖R v‖+η*C := by
      have hvT : |v-s| ≤ T := abs_le.mpr ⟨by linarith [hv.1],by linarith [hv.2]⟩
      have hUC : ‖U v z‖ ≤ C := ((hU z).2.2.2 v).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hvT L.coe_nonneg))
      have hid : D v = (coefficient F s w v).comp (R v) +
          (coefficient F s w v-coefficient F s z v).comp (U v z) := by
        simp only [D,R,ContinuousLinearMap.comp_sub,ContinuousLinearMap.sub_comp]
        abel
      rw [hid]
      calc
        ‖_ + _‖ ≤ ‖(coefficient F s w v).comp (R v)‖ + ‖_‖ := norm_add_le _ _
        _ ≤ (L : ℝ)*‖R v‖+η*C := by
          apply add_le_add
          · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_right (hL v _) (norm_nonneg _))
          · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul (hcoeff v hv) hUC (norm_nonneg _) hη.le)
        _ ≤ M*‖R v‖+η*C := by dsimp [M]; nlinarith [norm_nonneg (R v)]
    intro u hu
    have hb : ‖R u‖ ≤ gronwallBound 0 M (η*C) T := by
      by_cases hsu : s ≤ u
      · have hg := norm_le_gronwallBound_of_norm_deriv_right_le
          (K := M) (ε := η*C) (δ := 0)
          (hcont.continuousOn : ContinuousOn R (Set.Icc s u))
          (fun v _ => (hder v).hasDerivWithinAt) (by simp [hzero])
          (fun v hv => hforce v ⟨by linarith [hv.1],by linarith [hv.2,hu.2]⟩)
          u (show u ∈ Set.Icc s u from ⟨hsu,le_rfl⟩)
        exact hg.trans ((gronwallBound_mono (δ := 0) (K := M) (ε := η*C)
          (by norm_num) (mul_pos hη hC).le hM.le) (by linarith [hu.2]))
      · have hdneg (v : ℝ) : HasDerivAt (fun v => R (-v)) (-D (-v)) v := by
          simpa only [Function.comp_def,neg_one_smul] using
            (hder (-v)).scomp v (hasDerivAt_neg v)
        have hg := norm_le_gronwallBound_of_norm_deriv_right_le
          (K := M) (ε := η*C) (δ := 0)
          ((hcont.comp continuous_neg).continuousOn : ContinuousOn (fun v => R (-v)) (Set.Icc (-s) (-u)))
          (fun v _ => (hdneg v).hasDerivWithinAt) (by simp [hzero])
          (fun v hv => by
            rw [norm_neg]
            apply hforce
            constructor <;> linarith [hv.1,hv.2,hu.1])
          (-u) (show -u ∈ Set.Icc (-s) (-u) from ⟨by linarith,le_rfl⟩)
        simp only [Function.comp_def, neg_neg] at hg
        exact hg.trans ((gronwallBound_mono (δ := 0) (K := M) (ε := η*C)
          (by norm_num) (mul_pos hη hC).le hM.le) (by linarith [hu.1]))
    calc
      ‖U u w-U u z‖ = ‖R u‖ := rfl
      _ ≤ gronwallBound 0 M (η*C) T := hb
      _ = η*B := by rw [gronwallBound_of_K_ne_0 (ne_of_gt hM)]; dsimp [B]; ring
      _ ≤ ε := hηB
  apply continuous_iff_continuousAt.2
  intro q
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hp⟩ := hparam q.2 (|q.1-s|+1) (by positivity) (ε/2) (by positivity)
  obtain ⟨ρ, hρ, ht⟩ := Metric.continuousAt_iff.1 ((hU q.2).1.continuous.continuousAt)
    (ε/2) (by positivity)
  refine ⟨min δ (min ρ 1), lt_min hδ (lt_min hρ zero_lt_one), ?_⟩
  intro p hpd
  have hd1 : dist p.1 q.1 < min ρ 1 := lt_of_le_of_lt (show dist p.1 q.1 ≤ dist p q from le_max_left _ _)
    (lt_of_lt_of_le hpd (min_le_right _ _))
  have hd2 : dist p.2 q.2 < δ := lt_of_le_of_lt (show dist p.2 q.2 ≤ dist p q from le_max_right _ _)
    (lt_of_lt_of_le hpd (min_le_left _ _))
  have hu : p.1 ∈ Set.Icc (s-(|q.1-s|+1)) (s+(|q.1-s|+1)) := by
    have hdabs : |p.1-q.1| < 1 := by simpa [Real.dist_eq] using hd1.trans_le (min_le_right _ _)
    have hlo := neg_le_abs (q.1-s)
    have hhi := le_abs_self (q.1-s)
    rcases abs_lt.mp hdabs with ⟨hl,hr⟩
    constructor <;> linarith
  have hh := hp p.2 hd2 p.1 hu
  have hh' := ht (lt_of_lt_of_le hd1 (min_le_left _ _))
  rw [dist_eq_norm] at *
  change ‖U p.1 p.2-U q.1 q.2‖ < ε
  exact lt_of_le_of_lt (show ‖U p.1 p.2-U q.1 q.2‖ ≤ ‖U p.1 p.2-U p.1 q.2‖+‖U p.1 q.2-U q.1 q.2‖ from by simpa only [dist_eq_norm] using dist_triangle (U p.1 p.2) (U p.1 q.2) (U q.1 q.2))
    (by linarith)

end HFM.F04InitialDerivative

end replay_26

section replay_27
-- MODULE HFM.F04FlowDerivativeJoint

namespace HFM.F04InitialDerivative
open F04Flow

theorem fderiv_flow_joint_continuous (F : GlobalField Phase)
    (hdF : ∀ t : ℝ, Differentiable ℝ (F.toFun t))
    (hDF : Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2))
    (L : NNReal)
    (hL : ∀ t : ℝ, ∀ y : Phase, ‖fderiv ℝ (F.toFun t) y‖ ≤ (L : ℝ))
    (s : ℝ) :
    Continuous (fun q : ℝ × Phase => fderiv ℝ (fun y : Phase => flow F q.1 s y) q.2) := by
  obtain ⟨hA, hd⟩ := hasFDerivAt_flow_initial F hdF hDF L hL s
  obtain ⟨hA', hc⟩ := variational_joint_continuous F hdF hDF L hL s
  have hproof : hA' = hA := Subsingleton.elim _ _
  subst hA'
  have heq : (fun q : ℝ × Phase => fderiv ℝ (fun y : Phase => flow F q.1 s y) q.2) =
      (fun q : ℝ × Phase => variational F s L hA hL q.1 q.2) := by
    funext q
    exact (hd q.1 q.2).fderiv
  rw [heq]
  exact hc

end HFM.F04InitialDerivative

end replay_27

section replay_28
-- MODULE HFM.F04FlowInverse

namespace HFM.F04Flow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem flow_inverse (F : GlobalField E) (t s : ℝ) :
    Function.LeftInverse (fun z : E => flow F s t z) (fun z : E => flow F t s z) ∧
    Function.RightInverse (fun z : E => flow F s t z) (fun z : E => flow F t s z) := by
  constructor
  · intro z
    change flow F s t (flow F t s z) = z
    rw [flow_evolution, flow_initial]
  · intro z
    change flow F t s (flow F s t z) = z
    rw [flow_evolution, flow_initial]

end HFM.F04Flow

end replay_28

section replay_29
-- MODULE HFM.F04FlowJoint

namespace HFM.F04Flow
open Filter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem flow_joint_continuous (F : GlobalField E) (s : ℝ) :
    Continuous (fun q : ℝ × E => flow F q.1 s q.2) := by
  apply continuous_iff_continuousAt.2
  intro q
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hmajor : Tendsto (fun p : ℝ × E =>
      Real.exp ((F.K : ℝ)*|p.1-s|)*‖p.2-q.2‖ +
        ‖flow F p.1 s q.2-flow F q.1 s q.2‖) (nhds q) (nhds 0) := by
    have hc : Continuous (fun p : ℝ × E =>
        Real.exp ((F.K : ℝ)*|p.1-s|)*‖p.2-q.2‖ +
          ‖flow F p.1 s q.2-flow F q.1 s q.2‖) := by
      have htime := (flow_trajectory F s q.2).1.continuous
      fun_prop
    simpa using (hc.continuousAt (x := q)).tendsto
  apply squeeze_zero' (Filter.Eventually.of_forall (fun p => norm_nonneg _))
    (Filter.Eventually.of_forall ?_) hmajor
  intro p
  exact (show ‖flow F p.1 s p.2-flow F q.1 s q.2‖ ≤ ‖flow F p.1 s p.2-flow F p.1 s q.2‖+‖flow F p.1 s q.2-flow F q.1 s q.2‖ from by simpa only [dist_eq_norm] using dist_triangle (flow F p.1 s p.2) (flow F p.1 s q.2) (flow F q.1 s q.2)).trans
    (add_le_add (flow_stability F p.1 s p.2 q.2) le_rfl)

end HFM.F04Flow

end replay_29

section replay_30
-- MODULE F04BackwardBaseDerivative


set_option backward.isDefEq.respectTransparency false
namespace HFM.F04BackwardFlow
open F04Flow Filter
open scoped Topology

theorem hasDerivAt_flow_base_time (F : GlobalField Phase)
    (hdF : ∀ t : ℝ, Differentiable ℝ (F.toFun t))
    (hDF : Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2))
    (L : NNReal)
    (hL : ∀ t : ℝ, ∀ y : Phase, ‖fderiv ℝ (F.toFun t) y‖ ≤ (L : ℝ))
    (t : ℝ) (z : Phase) :
    HasDerivAt (fun r : ℝ => flow F 0 r z)
      (-(fderiv ℝ (fun y : Phase => flow F 0 t y) z) (F.toFun t z)) t := by
  obtain ⟨hA, hspace⟩ := F04InitialDerivative.hasFDerivAt_flow_initial F hdF hDF L hL t
  have hsp (r : ℝ) (y : Phase) : HasFDerivAt (fun w => flow F r t w)
      (fderiv ℝ (fun w => flow F r t w) y) y :=
    (hspace r y).differentiableAt.hasFDerivAt
  have hcspace := F04InitialDerivative.fderiv_flow_joint_continuous F hdF hDF L hL t
  have htimecont : Continuous (fun q : ℝ × Phase => F.toFun q.1 (flow F q.1 t q.2)) :=
    F.continuous.comp (continuous_fst.prodMk (flow_joint_continuous F t))
  have hjoint : HasFDerivAt (fun q : ℝ × Phase => flow F q.1 t q.2)
      (((1 : ℝ →L[ℝ] ℝ).smulRight (F.toFun t z)).coprod
        (ContinuousLinearMap.id ℝ Phase)) (t,z) := by
    have hh := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (t,z))
      (f := fun r y => flow F r t y)
      (f₁ := fun r y => (1 : ℝ →L[ℝ] ℝ).smulRight (F.toFun r (flow F r t y)))
      (f₂ := fun r y => fderiv ℝ (fun w => flow F r t w) y)
      (Filter.Eventually.of_forall (fun q => ((flow_trajectory F t q.2).2 q.1).hasFDerivAt))
      (Filter.Eventually.of_forall (fun q => hsp q.1 q.2))
      ((ContinuousLinearMap.smulRightL ℝ ℝ Phase 1).continuous.comp htimecont).continuousAt
      hcspace.continuousAt
    have heq : (fun w : Phase => flow F t t w) = id := funext (flow_initial F t)
    have hh' : HasFDerivAt (fun q : ℝ × Phase => flow F q.1 t q.2)
        (((1 : ℝ →L[ℝ] ℝ).smulRight (F.toFun t (flow F t t z))).coprod
          (fderiv ℝ (fun w => flow F t t w) z)) (t,z) := hh.hasFDerivAt
    simpa only [flow_initial, heq, fderiv_id, fderiv_fun_id] using hh' 

  let A : (ℝ × Phase) ≃L[ℝ] (ℝ × Phase) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).skewProd (ContinuousLinearEquiv.refl ℝ Phase)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (F.toFun t z))
  let G (q : ℝ × Phase) := (q.1, flow F q.1 t q.2)
  let B (q : ℝ × Phase) := (q.1, flow F t q.1 q.2)
  have hG : HasFDerivAt G (A : (ℝ × Phase) →L[ℝ] (ℝ × Phase)) (t,z) := by
    have heq : (ContinuousLinearMap.fst ℝ ℝ Phase).prod
        (((1 : ℝ →L[ℝ] ℝ).smulRight (F.toFun t z)).coprod
          (ContinuousLinearMap.id ℝ Phase)) = (A : (ℝ × Phase) →L[ℝ] (ℝ × Phase)) := by
      ext q <;> simp [A, ContinuousLinearEquiv.skewProd_apply, add_comm]
    rw [← heq]
    exact (hasFDerivAt_fst (p := (t,z))).prodMk hjoint
  have hB : ContinuousAt B (t,z) := by
    apply continuousAt_fst.prodMk
    apply tendsto_iff_norm_sub_tendsto_zero.2
    simp only [flow_initial]
    have hmajor : Tendsto (fun q : ℝ × Phase =>
        Real.exp ((F.K : ℝ)*|t-q.1|)*‖q.2-flow F q.1 t z‖) (𝓝 (t,z)) (𝓝 0) := by
      have hc : Continuous (fun q : ℝ × Phase =>
          Real.exp ((F.K : ℝ)*|t-q.1|)*‖q.2-flow F q.1 t z‖) := by
        have htraj := (flow_trajectory F t z).1.continuous
        fun_prop
      simpa only [flow_initial, sub_self, norm_zero, mul_zero] using hc.continuousAt.tendsto (x := (t,z))
    apply squeeze_zero' (Filter.Eventually.of_forall (fun q => norm_nonneg _))
      (Filter.Eventually.of_forall ?_) hmajor
    intro q
    have hh := flow_stability F t q.1 q.2 (flow F q.1 t z)
    simpa only [flow_evolution, flow_initial] using hh
  have hGB : ∀ᶠ q in 𝓝 (t,z), G (B q) = q := by
    filter_upwards [] with q
    simp [G, B, flow_evolution, flow_initial]
  have hBinv : HasFDerivAt B (A.symm : (ℝ × Phase) →L[ℝ] (ℝ × Phase)) (t,z) := by
    apply HasFDerivAt.of_local_left_inverse hB ?_ hGB
    simpa only [B, flow_initial] using hG
  have hb : HasDerivAt (fun r => flow F t r z) (-(F.toFun t z)) t := by
    have hh := hBinv.snd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
    simpa [B, A, ContinuousLinearEquiv.skewProd_symm_apply, Function.comp_def] using hh
  have hevol : (fun r => flow F 0 r z) = (fun r => flow F 0 t (flow F t r z)) := by
    funext r
    exact (flow_evolution F 0 t r z).symm
  rw [hevol]
  obtain ⟨hA0, hspace0⟩ := F04InitialDerivative.hasFDerivAt_flow_initial F hdF hDF L hL t
  have hz : HasDerivAt (fun r => flow F t r z) (-(F.toFun t z)) t := hb
  have hf0 : HasFDerivAt (fun y => flow F 0 t y)
      (fderiv ℝ (fun y => flow F 0 t y) z) (flow F t t z) := by
    simpa only [flow_initial] using (hspace0 0 z).differentiableAt.hasFDerivAt
  have hh := hf0.comp_hasDerivAt (f := fun r => flow F t r z) t hz
  simpa only [map_neg, Function.comp_def] using hh

end HFM.F04BackwardFlow

end replay_30

section replay_31
-- MODULE F04BackwardJointC1


set_option backward.isDefEq.respectTransparency false
namespace HFM.F04BackwardFlow
open F04Flow Filter
open scoped Topology

theorem contDiff_backward_label (F : GlobalField Phase)
    (hdF : ∀ t : ℝ, Differentiable ℝ (F.toFun t))
    (hDF : Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2))
    (L : NNReal)
    (hL : ∀ t : ℝ, ∀ y : Phase, ‖fderiv ℝ (F.toFun t) y‖ ≤ (L : ℝ)) :
    ContDiff ℝ 1 (fun q : ℝ × Phase => flow F 0 q.1 q.2) := by
  have hforward (s : ℝ) : ContDiff ℝ 1 (fun q : ℝ × Phase => flow F q.1 s q.2) := by
    obtain ⟨hA, hspace⟩ := F04InitialDerivative.hasFDerivAt_flow_initial F hdF hDF L hL s
    have hsp (r : ℝ) (y : Phase) : HasFDerivAt (fun w => flow F r s w)
        (fderiv ℝ (fun w => flow F r s w) y) y :=
      (hspace r y).differentiableAt.hasFDerivAt
    have hcspace := F04InitialDerivative.fderiv_flow_joint_continuous F hdF hDF L hL s
    have htimecont : Continuous (fun q : ℝ × Phase => F.toFun q.1 (flow F q.1 s q.2)) :=
      F.continuous.comp (continuous_fst.prodMk (flow_joint_continuous F s))
    have hctime : Continuous (fun q : ℝ × Phase =>
        (1 : ℝ →L[ℝ] ℝ).smulRight (F.toFun q.1 (flow F q.1 s q.2))) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ Phase 1).continuous.comp htimecont
    apply contDiff_one_iff_hasFDerivAt.2
    refine ⟨fun q => ((1 : ℝ →L[ℝ] ℝ).smulRight (F.toFun q.1 (flow F q.1 s q.2))).coprod
      (fderiv ℝ (fun w => flow F q.1 s w) q.2), hctime.continuousLinearMapCoprod hcspace, ?_⟩
    intro q
    exact (hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := q)
      (f := fun r y => flow F r s y)
      (f₁ := fun r y => (1 : ℝ →L[ℝ] ℝ).smulRight (F.toFun r (flow F r s y)))
      (f₂ := fun r y => fderiv ℝ (fun w => flow F r s w) y)
      (Filter.Eventually.of_forall (fun p => ((flow_trajectory F s p.2).2 p.1).hasFDerivAt))
      (Filter.Eventually.of_forall (fun p => hsp p.1 p.2))
      hctime.continuousAt hcspace.continuousAt).hasFDerivAt
  apply contDiff_iff_contDiffAt.2
  intro q
  rcases q with ⟨t,z⟩
  let A : (ℝ × Phase) ≃L[ℝ] (ℝ × Phase) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).skewProd (ContinuousLinearEquiv.refl ℝ Phase)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (F.toFun t z))
  let G (q : ℝ × Phase) := (q.1, flow F q.1 t q.2)
  let B (q : ℝ × Phase) := (q.1, flow F t q.1 q.2)
  have hGc : ContDiff ℝ 1 G := contDiff_fst.prodMk (hforward t)
  have hspace_id : fderiv ℝ (fun w : Phase => flow F t t w) z = ContinuousLinearMap.id ℝ Phase := by
    have heq : (fun w : Phase => flow F t t w) = id := funext (flow_initial F t)
    rw [heq, fderiv_id]
  have hGder : HasFDerivAt G (A : (ℝ × Phase) →L[ℝ] (ℝ × Phase)) (t,z) := by
    obtain ⟨hA, hspace⟩ := F04InitialDerivative.hasFDerivAt_flow_initial F hdF hDF L hL t
    have hcspace := F04InitialDerivative.fderiv_flow_joint_continuous F hdF hDF L hL t
    have htc : Continuous (fun q : ℝ × Phase => F.toFun q.1 (flow F q.1 t q.2)) :=
      F.continuous.comp (continuous_fst.prodMk (flow_joint_continuous F t))
    have hh := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (t,z))
      (f := fun r y => flow F r t y)
      (f₁ := fun r y => (1 : ℝ →L[ℝ] ℝ).smulRight (F.toFun r (flow F r t y)))
      (f₂ := fun r y => fderiv ℝ (fun w => flow F r t w) y)
      (Filter.Eventually.of_forall (fun p => ((flow_trajectory F t p.2).2 p.1).hasFDerivAt))
      (Filter.Eventually.of_forall (fun p => (hspace p.1 p.2).differentiableAt.hasFDerivAt))
      ((ContinuousLinearMap.smulRightL ℝ ℝ Phase 1).continuous.comp htc).continuousAt
      hcspace.continuousAt
    have hh' : HasFDerivAt (fun q : ℝ × Phase => flow F q.1 t q.2)
        (((1 : ℝ →L[ℝ] ℝ).smulRight (F.toFun t z)).coprod
          (ContinuousLinearMap.id ℝ Phase)) (t,z) := by
      have hh0 : HasFDerivAt (fun q : ℝ × Phase => flow F q.1 t q.2)
          (((1 : ℝ →L[ℝ] ℝ).smulRight (F.toFun t (flow F t t z))).coprod
            (fderiv ℝ (fun w => flow F t t w) z)) (t,z) := hh.hasFDerivAt
      simpa only [flow_initial, hspace_id, fderiv_fun_id] using hh0
    have heq : (ContinuousLinearMap.fst ℝ ℝ Phase).prod
        (((1 : ℝ →L[ℝ] ℝ).smulRight (F.toFun t z)).coprod
          (ContinuousLinearMap.id ℝ Phase)) = (A : (ℝ × Phase) →L[ℝ] (ℝ × Phase)) := by
      ext p <;> simp [A, ContinuousLinearEquiv.skewProd_apply, add_comm]
    rw [← heq]
    exact (hasFDerivAt_fst (p := (t,z))).prodMk hh'
  have hleft : ∀ᶠ p in 𝓝 (t,z), B (G p) = p := by
    filter_upwards [] with p
    simp [G, B, flow_evolution, flow_initial]
  have hstrict := hGc.contDiffAt.hasStrictFDerivAt' hGder (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hlocal := hGc.contDiffAt.to_localInverse hGder (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have heq := hstrict.localInverse_unique hleft
  have hBc : ContDiffAt ℝ 1 B (t,z) := by
    have hh := hlocal.congr_of_eventuallyEq heq
    simpa only [G, flow_initial] using hh
  have hslice : ContDiff ℝ 1 (fun y : Phase => flow F 0 t y) := by
    exact (hforward t).comp (contDiff_const.prodMk contDiff_id)
  have hh := hslice.contDiffAt.comp (t,z) hBc.snd
  have hevol : (fun q : ℝ × Phase => flow F 0 q.1 q.2) =
      (fun q => flow F 0 t ((B q).2)) := by
    funext q
    exact (flow_evolution F 0 t q.1 q.2).symm
  rw [hevol]
  exact hh

end HFM.F04BackwardFlow

end replay_31

section replay_32
-- MODULE HFM.F05PhaseWeight

/-! Blueprint F05 L00, source PDF p.7, logarithmic weight gradients. -/

namespace HFM.F05WeightLogDisplacement

/-- The original spatial–momentum product weight, including its logarithmic factor. -/
def phaseWeight (W : Weights) (z : Phase) : ℝ :=
  spatialWeight W z.1 * momentumWeight W z.2


end HFM.F05WeightLogDisplacement

end replay_32

section replay_33
-- MODULE HFM.F05BoundRelations


namespace HFM.F05

/-- Original fixed-coordinate weighted value relation. -/
def Bound0 (W : Weights) (δ : ℝ) (U : Distribution) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ t ∈ Set.Icc 0 δ, ∀ z : Phase,
    |U t z| ≤ M * F05WeightLogDisplacement.phaseWeight W z

/-- Original fixed-coordinate weighted actual first-derivative relation.
Actual C1 regularity is obtained separately from the prescribed transport bridge. -/
def Bound1 (W : Weights) (δ : ℝ) (U : Distribution) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ t ∈ Set.Icc 0 δ, ∀ z : Phase,
    |U t z| + ‖fderiv ℝ (U t) z‖ ≤
      M * F05WeightLogDisplacement.phaseWeight W z

end HFM.F05

end replay_33

section replay_34
-- MODULE HFM.F05Dist0Data

namespace HFM.F05

/-- Original weighted C0 difference relation in fixed coordinates. -/
def Dist0 (W : Weights) (δ : ℝ) (U V : Distribution) (D : ℝ) : Prop :=
  Bound0 W δ (fun t z => U t z - V t z) D


end HFM.F05

end replay_34

section replay_35
-- MODULE HFM.F04ClampTime

namespace HFM.F04PhaseClamp

def clampTime (S t : ℝ) : ℝ := min (max t 0) S

theorem clampTime_properties (S : ℝ) (hS : 0 ≤ S) :
    Continuous (clampTime S) ∧
    (∀ t : ℝ, clampTime S t ∈ Set.Icc 0 S) ∧
    (∀ t ∈ Set.Icc 0 S, clampTime S t = t) := by
  refine ⟨(continuous_id.max continuous_const).min continuous_const, ?_, ?_⟩
  · intro t
    exact ⟨le_min (le_max_right t 0) hS, min_le_right _ _⟩
  · intro t ht
    simp only [clampTime, max_eq_left ht.1, min_eq_left ht.2]

end HFM.F04PhaseClamp

end replay_35

section replay_36
-- MODULE HFM.F04ClampedField


namespace HFM.F04PhaseClamp

def clampedField (E : ℝ → Space → Space) (S t : ℝ) (x : Space) : Space :=
  E (clampTime S t) x

/-- Exactly continuous-in-time, spatial-C1 prescribed data on a finite slab.
The actual spatial derivative is used, rather than an arbitrary assigned map. -/
structure PrescribedSlab (S : ℝ) (E : ℝ → Space → Space) (B L : NNReal) : Prop where
  nonneg : 0 ≤ S
  continuous : ContinuousOn (fun q : ℝ × Space => E q.1 q.2) (slab S)
  spatial_differentiable : ∀ t ∈ Set.Icc 0 S, Differentiable ℝ (E t)
  derivative_continuous :
    ContinuousOn (fun q : ℝ × Space => fderiv ℝ (E q.1) q.2) (slab S)
  field_bound : ∀ t ∈ Set.Icc 0 S, ∀ x, ‖E t x‖ ≤ (B : ℝ)
  derivative_bound : ∀ t ∈ Set.Icc 0 S, ∀ x, ‖fderiv ℝ (E t) x‖ ≤ (L : ℝ)

theorem clampedField_properties (S : ℝ) (E : ℝ → Space → Space)
    (B L : NNReal) (hE : PrescribedSlab S E B L) :
    Continuous (fun q : ℝ × Space => clampedField E S q.1 q.2) ∧
    (∀ t : ℝ, Differentiable ℝ (clampedField E S t)) ∧
    Continuous (fun q : ℝ × Space => fderiv ℝ (clampedField E S q.1) q.2) ∧
    (∀ t x, ‖clampedField E S t x‖ ≤ (B : ℝ)) ∧
    (∀ t x, ‖fderiv ℝ (clampedField E S t) x‖ ≤ (L : ℝ)) ∧
    (∀ t ∈ Set.Icc 0 S, ∀ x, clampedField E S t x = E t x) := by
  have hc := clampTime_properties S hE.nonneg
  have hmap : Continuous (fun q : ℝ × Space => (clampTime S q.1, q.2)) :=
    (hc.1.comp continuous_fst).prodMk continuous_snd
  have hrange : ∀ q : ℝ × Space, (clampTime S q.1, q.2) ∈ slab S := by
    intro q
    exact hc.2.1 q.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hE.continuous.comp_continuous hmap hrange
  · intro t
    exact hE.spatial_differentiable _ (hc.2.1 t)
  · exact hE.derivative_continuous.comp_continuous hmap hrange
  · intro t x
    exact hE.field_bound _ (hc.2.1 t) x
  · intro t x
    exact hE.derivative_bound _ (hc.2.1 t) x
  · intro t ht x
    unfold clampedField
    rw [hc.2.2 t ht]

end HFM.F04PhaseClamp

end replay_36

section replay_37
-- MODULE HFM.F05WeightedTransportData


namespace HFM.F05

def fixedField (d : Dynamics) (E : ℝ → Space → Space) (t : ℝ) (z : Phase) : Phase :=
  match d with
  | .relativistic => (velocity .relativistic z.2, E t z.1)
  | .nonrelativistic =>
      (-t • E t (z.1 + t • z.2), E t (z.1 + t • z.2))

/-- Clamp every occurrence of time in the fixed-coordinate field. -/
def clampedFixedField (d : Dynamics) (E : ℝ → Space → Space)
    (H t : ℝ) (z : Phase) : Phase :=
  fixedField d E (F04PhaseClamp.clampTime H t) z

def prescribedTransport (F : F04Flow.GlobalField Phase) (f₀ : Phase → ℝ) : Distribution :=
  fun t z => f₀ (F04Flow.flow F 0 t z)

end HFM.F05

end replay_37

section replay_38
-- MODULE F05PhaseWeightRegular

/-! Blueprint F05 L00, source PDF p.7, logarithmic weight gradients. -/

namespace HFM.F05WeightLogDisplacement


/-- Actual global C¹ regularity and strict positivity of the original product weight. -/
theorem phaseWeight_positive_contDiff (W : Weights) :
    ContDiff ℝ 1 (phaseWeight W) ∧ ∀ z : Phase, 0 < phaseWeight W z := by
  have hb : ∀ x : Space, 0 < bracket x := by
    intro x
    exact Real.sqrt_pos.2 (by positivity)
  have hb1 : ∀ x : Space, 1 ≤ bracket x := by
    intro x
    exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith [sq_nonneg ‖x‖])
  have hl : ∀ x : Space, 0 < logWeight (bracket x) := by
    intro x
    dsimp [logWeight]
    have := Real.log_nonneg (hb1 x)
    linarith
  have hbc : ContDiff ℝ 1 bracket := by
    unfold bracket
    exact (show ContDiff ℝ 1 (fun x : Space => 1 + ‖x‖ ^ 2) from
      contDiff_const.add (contDiff_norm_sq ℝ)).sqrt (fun x => ne_of_gt (by positivity))
  have hlc : ContDiff ℝ 1 (fun x : Space => logWeight (bracket x)) := by
    unfold logWeight
    exact contDiff_const.add (hbc.log (fun x => ne_of_gt (hb x)))
  constructor
  · unfold phaseWeight spatialWeight momentumWeight gamma
    exact (((hbc.comp contDiff_fst).rpow_const_of_ne (fun z => ne_of_gt (hb z.1))).mul
      ((hlc.comp contDiff_fst).rpow_const_of_ne (fun z => ne_of_gt (hl z.1)))).mul
        ((hbc.comp contDiff_snd).rpow_const_of_ne (fun z => ne_of_gt (hb z.2)))
  · intro z
    unfold phaseWeight spatialWeight momentumWeight gamma
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos (hb z.1) _)
      (Real.rpow_pos_of_pos (hl z.1) _)) (Real.rpow_pos_of_pos (hb z.2) _)

end HFM.F05WeightLogDisplacement

end replay_38

section replay_39
-- MODULE F05LogWeightDerivative

namespace HFM.F05WeightLogDisplacement
theorem log_phaseWeight_fderiv_bounded (W : Weights) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Phase,
      ‖fderiv ℝ (fun q : Phase => Real.log (phaseWeight W q)) z‖ ≤ K := by
  let L : Space → Space →L[ℝ] ℝ := fun x => (1 + ‖x‖^2)⁻¹ • innerSL ℝ x
  have hb : ∀ x : Space, 0 < bracket x := fun x => Real.sqrt_pos.2 (by positivity)
  have hb1 : ∀ x : Space, 1 ≤ bracket x := by
    intro x
    exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith [sq_nonneg ‖x‖])
  have hl1 : ∀ x : Space, 1 ≤ logWeight (bracket x) := by
    intro x
    simpa [logWeight] using Real.log_nonneg (hb1 x)
  have hl : ∀ x : Space, 0 < logWeight (bracket x) := fun x => lt_of_lt_of_le zero_lt_one (hl1 x)
  have hd : ∀ x : Space, HasFDerivAt (fun y : Space => Real.log (bracket y)) (L x) x := by
    intro x
    have h := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1).log
      (by positivity : (1:ℝ) + ‖x‖^2 ≠ 0)).const_mul (1/2 : ℝ)
    have hfun : (fun y : Space => Real.log (bracket y)) =
        (fun y : Space => (1/2:ℝ) * Real.log (1+‖y‖^2)) := by
      funext y
      dsimp [bracket]
      rw [Real.log_sqrt (by positivity)]
      ring
    have hmap : L x = (1/2:ℝ) • ((1+‖x‖^2)⁻¹ • (2 • innerSL ℝ x)) := by
      ext y
      simp [L, smul_smul]
      ring
    rw [hfun, hmap]
    exact h
  have hLn : ∀ x : Space, ‖L x‖ ≤ 1 := by
    intro x
    apply (L x).opNorm_le_bound (by norm_num)
    intro y
    have hx : 0 < 1 + ‖x‖^2 := by positivity
    have hc : (1+‖x‖^2)⁻¹ * ‖x‖ ≤ 1 := by
      rw [inv_mul_le_iff₀ hx]
      nlinarith [sq_nonneg (‖x‖-1)]
    calc
      ‖L x y‖ = (1+‖x‖^2)⁻¹ * ‖inner ℝ x y‖ := by
        simp [L, abs_of_pos hx]
      _ ≤ (1+‖x‖^2)⁻¹ * (‖x‖*‖y‖) := mul_le_mul_of_nonneg_left (norm_inner_le_norm x y) (by positivity)
      _ ≤ 1 * ‖y‖ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc (norm_nonneg y)
  have hld : ∀ x : Space, HasFDerivAt (fun y : Space => Real.log (logWeight (bracket y)))
      ((logWeight (bracket x))⁻¹ • L x) x := by
    intro x
    exact ((hd x).const_add 1).log (ne_of_gt (hl x))
  have hlln : ∀ x : Space, ‖(logWeight (bracket x))⁻¹ • L x‖ ≤ 1 := by
    intro x
    have hx := hl x
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hl x))]
    calc
      _ ≤ (logWeight (bracket x))⁻¹ * 1 := mul_le_mul_of_nonneg_left (hLn x) (by positivity)
      _ ≤ 1 := by simpa using (inv_le_one₀ (hl x)).2 (hl1 x)
  have heq : (fun q : Phase => Real.log (phaseWeight W q)) =
      (fun q : Phase => (-W.a) * Real.log (bracket q.1) +
        (-W.sigma) * Real.log (logWeight (bracket q.1)) + (-W.b) * Real.log (bracket q.2)) := by
    funext q
    have hx := hb q.1
    have hp := hb q.2
    have hh := hl q.1
    unfold phaseWeight spatialWeight momentumWeight gamma
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (hb q.1), Real.log_rpow (hl q.1), Real.log_rpow (hb q.2)]
  refine ⟨|W.a| + |W.sigma| + |W.b|, by positivity, ?_⟩
  intro z
  let P : Phase →L[ℝ] Space := ContinuousLinearMap.fst ℝ Space Space
  let Q : Phase →L[ℝ] Space := ContinuousLinearMap.snd ℝ Space Space
  have hder := (((hd z.1).comp z P.hasFDerivAt).const_mul (-W.a)).add
    (((hld z.1).comp z P.hasFDerivAt).const_mul (-W.sigma))
  have hder2 := hder.add (((hd z.2).comp z Q.hasFDerivAt).const_mul (-W.b))
  rw [heq]
  have hf : fderiv ℝ (fun q : Phase => (-W.a) * Real.log (bracket q.1) +
      (-W.sigma) * Real.log (logWeight (bracket q.1)) + (-W.b) * Real.log (bracket q.2)) z =
      ((-W.a) • L z.1).comp P +
      ((-W.sigma) • ((logWeight (bracket z.1))⁻¹ • L z.1)).comp P +
      ((-W.b) • L z.2).comp Q := hder2.fderiv
  rw [hf]
  simp only [ContinuousLinearMap.smul_comp]
  have hP : ‖P‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ Space Space
  have hQ : ‖Q‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ Space Space
  calc
    _ ≤ ‖(-W.a) • (L z.1).comp P‖ +
        ‖(-W.sigma) • ((logWeight (bracket z.1))⁻¹ • L z.1).comp P‖ +
        ‖(-W.b) • (L z.2).comp Q‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ |W.a| * (1*1) + |W.sigma| * (1*1) + |W.b| * (1*1) := by
      simp only [norm_smul, Real.norm_eq_abs, abs_neg]
      gcongr
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hLn z.1) hP (norm_nonneg _) (by norm_num))
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hlln z.1) hP (norm_nonneg _) (by norm_num))
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hLn z.2) hQ (norm_nonneg _) (by norm_num))
    _ = _ := by ring

end HFM.F05WeightLogDisplacement

end replay_39

section replay_40
-- MODULE F05PhaseWeightDisplacement


namespace HFM.F05WeightLogDisplacement

theorem phaseWeight_displacement (W : Weights) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z z' : Phase,
      phaseWeight W z' ≤ Real.exp (K * ‖z' - z‖) * phaseWeight W z := by
  have hp := phaseWeight_positive_contDiff W
  have hd : Differentiable ℝ (fun q : Phase => Real.log (phaseWeight W q)) :=
    (hp.1.differentiable (by norm_num)).log (fun q => ne_of_gt (hp.2 q))
  obtain ⟨K,hK,hbound⟩ := log_phaseWeight_fderiv_bounded W
  refine ⟨K,hK,?_⟩
  intro z z'
  have hh := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ)
    (fun q _ => hd q) (fun q _ => hbound q) convex_univ (Set.mem_univ z) (Set.mem_univ z')
  have hlog : Real.log (phaseWeight W z') ≤ K * ‖z' - z‖ + Real.log (phaseWeight W z) := by
    have hle := (le_abs_self (Real.log (phaseWeight W z') - Real.log (phaseWeight W z))).trans hh
    linarith
  have he := Real.exp_le_exp.mpr hlog
  simpa only [Real.exp_add, Real.exp_log (hp.2 z'), Real.exp_log (hp.2 z)] using he

end HFM.F05WeightLogDisplacement

end replay_40

section replay_41
-- MODULE HFM.F04Velocity


namespace HFM.F04Velocity

/-- Actual derivative maps for the two velocity choices in (1.1). -/
def velocityDerivative : Dynamics → Space → Space →L[ℝ] Space
  | .relativistic, p =>
      (gamma p)⁻¹ • ContinuousLinearMap.id ℝ Space -
        (gamma p ^ 3)⁻¹ • InnerProductSpace.rankOne ℝ p p
  | .nonrelativistic, _ => ContinuousLinearMap.id ℝ Space

theorem hasFDerivAt_velocity (d : Dynamics) (p : Space) :
    HasFDerivAt (velocity d) (velocityDerivative d p) p := by
  cases d
  · have hpos : 0 < 1 + ‖p‖ ^ 2 := by positivity
    have hgam : gamma p ≠ 0 := by unfold gamma bracket; positivity
    have h := ((hasStrictFDerivAt_norm_sq p).hasFDerivAt.const_add 1).sqrt (ne_of_gt hpos)
    have hi := (hasDerivAt_inv hgam).comp_hasFDerivAt p h
    have hv := hi.smul (hasFDerivAt_id p)
    have hc : -(gamma p ^ 3)⁻¹ = -(gamma p ^ 2)⁻¹ * (1 / (2 * gamma p)) * 2 := by
      field_simp
    have he : velocityDerivative .relativistic p =
        (gamma p)⁻¹ • ContinuousLinearMap.id ℝ Space +
          (-(gamma p ^ 2)⁻¹ • (1 / (2 * gamma p)) • 2 • innerSL ℝ p).smulRight p := by
      apply ContinuousLinearMap.ext
      intro q
      simp only [velocityDerivative, InnerProductSpace.rankOne_apply,
        smul_apply, sub_apply,
        ContinuousLinearMap.id_apply, add_apply,
        ContinuousLinearMap.smulRight_apply, smul_smul]
      simp only [innerSL_apply_apply]
      simp only [sub_eq_add_neg, ← neg_smul, smul_eq_mul, two_smul, ← neg_mul, hc, mul_assoc]
      congr 2; ring
    rw [he]
    exact hv
  · exact hasFDerivAt_id p

theorem norm_velocityDerivative_le_one (d : Dynamics) (p : Space) :
    ‖velocityDerivative d p‖ ≤ 1 := by
  cases d
  · have hg : 1 ≤ gamma p := by
      unfold gamma bracket
      have := Real.sq_sqrt (show 0 ≤ 1 + ‖p‖ ^ 2 by positivity)
      have := Real.sqrt_nonneg (1 + ‖p‖ ^ 2)
      nlinarith [sq_nonneg ‖p‖]
    have hgp : 0 < gamma p := by linarith
    have hgs : gamma p ^ 2 = 1 + ‖p‖ ^ 2 := by
      exact Real.sq_sqrt (by positivity)
    let u : ℝ := (gamma p)⁻¹
    let t : ℝ := (gamma p ^ 3)⁻¹
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hu1 : u ≤ 1 := by dsimp [u]; exact inv_le_one_of_one_le₀ hg
    have htu : t * ‖p‖ ^ 2 ≤ u := by
      dsimp [t, u]
      apply (mul_le_mul_iff_right₀ (show 0 < gamma p ^ 3 by positivity)).mp
      field_simp
      nlinarith
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro h
    change ‖(gamma p)⁻¹ • h - (gamma p ^ 3)⁻¹ • (InnerProductSpace.rankOne ℝ p p h)‖ ≤ 1 * ‖h‖
    rw [InnerProductSpace.rankOne_apply, smul_smul, one_mul]
    change ‖u • h - (t * inner ℝ p h) • p‖ ≤ ‖h‖
    have hc : t ^ 2 * ‖p‖ ^ 2 - 2 * u * t ≤ 0 := by
      have := mul_le_mul_of_nonneg_left htu ht
      nlinarith [mul_nonneg hu ht]
    have he : ‖u • h - (t * inner ℝ p h) • p‖ ^ 2 =
        u ^ 2 * ‖h‖ ^ 2 + (t ^ 2 * ‖p‖ ^ 2 - 2 * u * t) * (inner ℝ p h) ^ 2 := by
      rw [norm_sub_sq_real]
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_smul_left, inner_smul_right, real_inner_comm h p, starRingEnd_apply, star_trivial]
      ring
    have hsq : ‖u • h - (t * inner ℝ p h) • p‖ ^ 2 ≤ ‖h‖ ^ 2 := by
      rw [he]
      have h1 : u ^ 2 ≤ 1 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖h‖)
      have h3 := mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg (inner ℝ p h))
      nlinarith
    nlinarith [norm_nonneg (u • h - (t * inner ℝ p h) • p), norm_nonneg h]
  · simp [velocityDerivative]

theorem contDiff_velocity (d : Dynamics) : ContDiff ℝ ⊤ (velocity d) := by
  cases d with
  | nonrelativistic => exact contDiff_id
  | relativistic =>
    have hg : ContDiff ℝ ⊤ gamma := by
      unfold gamma bracket
      exact (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt (fun p => by positivity)
    have hpos (p : Space) : 0 < gamma p := by
      unfold gamma bracket
      positivity
    exact (hg.inv (fun p => (hpos p).ne')).smul contDiff_id

theorem lipschitzWith_velocity (d : Dynamics) : LipschitzWith 1 (velocity d) := by
  apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
  · intro p
    exact (hasFDerivAt_velocity d p).differentiableAt
  · intro p
    rw [(hasFDerivAt_velocity d p).fderiv]
    exact_mod_cast norm_velocityDerivative_le_one d p

theorem norm_velocity_relativistic_le_one (p : Space) :
    ‖velocity .relativistic p‖ ≤ 1 := by
  have hg : 0 < gamma p := by unfold gamma bracket; positivity
  have hsq : gamma p ^ 2 = 1 + ‖p‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hp : ‖p‖ ≤ gamma p := by nlinarith [norm_nonneg p]
  rw [velocity, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hg)]
  exact (inv_mul_le_one₀ hg).mpr hp

end HFM.F04Velocity

end replay_41

section replay_42
-- MODULE HFM.F04PhaseDerivative


namespace HFM.F04PhaseClamp

def phaseField (d : Dynamics) (E : ℝ → Space → Space) (t : ℝ) (z : Phase) : Phase :=
  (velocity d z.2, E t z.1)

def phaseDerivative (d : Dynamics) (E : ℝ → Space → Space)
    (t : ℝ) (z : Phase) : Phase →L[ℝ] Phase :=
  ((F04Velocity.velocityDerivative d z.2).comp (ContinuousLinearMap.snd ℝ Space Space)).prod
    ((fderiv ℝ (E t) z.1).comp (ContinuousLinearMap.fst ℝ Space Space))

theorem phaseField_hasFDerivAt (d : Dynamics) (E : ℝ → Space → Space)
    (t : ℝ) (hE : Differentiable ℝ (E t)) (z : Phase) :
    HasFDerivAt (phaseField d E t) (phaseDerivative d E t z) z ∧
    fderiv ℝ (phaseField d E t) z = phaseDerivative d E t z := by
  have hv := (F04Velocity.hasFDerivAt_velocity d z.2).comp z hasFDerivAt_snd
  have he := (hE z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have hh : HasFDerivAt (phaseField d E t) (phaseDerivative d E t z) z := by
    exact hv.prodMk he
  exact ⟨hh, hh.fderiv⟩

end HFM.F04PhaseClamp

end replay_42

section replay_43
-- MODULE HFM.F04PhaseContinuity


namespace HFM.F04PhaseClamp

theorem phaseField_joint_continuity (d : Dynamics) (E : ℝ → Space → Space)
    (hE : Continuous (fun q : ℝ × Space => E q.1 q.2))
    (hDE : Continuous (fun q : ℝ × Space => fderiv ℝ (E q.1) q.2)) :
    Continuous (fun q : ℝ × Phase => phaseField d E q.1 q.2) ∧
    Continuous (fun q : ℝ × Phase => phaseDerivative d E q.1 q.2) := by
  have hv : Continuous (velocity d) := (F04Velocity.contDiff_velocity d).continuous
  have hdv : Continuous (F04Velocity.velocityDerivative d) := by
    have heq : F04Velocity.velocityDerivative d = fderiv ℝ (velocity d) :=
      funext fun p => (F04Velocity.hasFDerivAt_velocity d p).fderiv.symm
    rw [heq]
    exact (F04Velocity.contDiff_velocity d).continuous_fderiv (by simp)
  have hproj : Continuous (fun q : ℝ × Phase => (q.1, q.2.1)) :=
    continuous_fst.prodMk continuous_snd.fst
  have hvel : Continuous (fun q : ℝ × Phase => velocity d q.2.2) :=
    hv.comp continuous_snd.snd
  have hblockV : Continuous (fun q : ℝ × Phase =>
      (F04Velocity.velocityDerivative d q.2.2).comp
        (ContinuousLinearMap.snd ℝ Space Space)) :=
    (hdv.comp continuous_snd.snd).clm_comp continuous_const
  have hblockE : Continuous (fun q : ℝ × Phase =>
      (fderiv ℝ (E q.1) q.2.1).comp
        (ContinuousLinearMap.fst ℝ Space Space)) :=
    (hDE.comp hproj).clm_comp continuous_const
  refine ⟨hvel.prodMk (hE.comp hproj), ?_⟩
  exact (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := Phase) (F := Space) (G := Space) ℝ).continuous.comp
    (hblockV.prodMk hblockE)

end HFM.F04PhaseClamp

end replay_43

section replay_44
-- MODULE HFM.F04PhaseLipschitz


namespace HFM.F04PhaseClamp

theorem phaseField_lipschitz (d : Dynamics) (E : ℝ → Space → Space)
    (L : NNReal) (hE : ∀ t : ℝ, Differentiable ℝ (E t))
    (hL : ∀ t x, ‖fderiv ℝ (E t) x‖ ≤ (L : ℝ)) :
    (∀ t z, ‖phaseDerivative d E t z‖ ≤ (max (1 : NNReal) L : ℝ)) ∧
    (∀ t : ℝ, LipschitzWith (max (1 : NNReal) L) (phaseField d E t)) := by
  have hn : ∀ t z, ‖phaseDerivative d E t z‖ ≤ (max (1 : NNReal) L : ℝ) := by
    intro t z
    unfold phaseDerivative
    rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def]
    apply max_le
    · calc
        _ ≤ ‖F04Velocity.velocityDerivative d z.2‖ *
            ‖ContinuousLinearMap.snd ℝ Space Space‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * 1 := mul_le_mul (F04Velocity.norm_velocityDerivative_le_one d z.2)
            (ContinuousLinearMap.norm_snd_le ..) (norm_nonneg _) zero_le_one
        _ ≤ (max (1 : NNReal) L : ℝ) := by simp only [one_mul, NNReal.coe_one]; exact le_max_left _ _
    · calc
        _ ≤ ‖fderiv ℝ (E t) z.1‖ * ‖ContinuousLinearMap.fst ℝ Space Space‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (L : ℝ) * 1 := mul_le_mul (hL t z.1)
            (ContinuousLinearMap.norm_fst_le ..) (norm_nonneg _) L.coe_nonneg
        _ ≤ (max (1 : NNReal) L : ℝ) := by simp only [mul_one, NNReal.coe_one]; exact le_max_right _ _
  refine ⟨hn, fun t => ?_⟩
  apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
  · intro z
    exact (phaseField_hasFDerivAt d E t (hE t) z).1.differentiableAt
  · intro z
    rw [(phaseField_hasFDerivAt d E t (hE t) z).2]
    exact_mod_cast hn t z

end HFM.F04PhaseClamp

end replay_44

section replay_45
-- MODULE F05WeightedFirstOrder


namespace HFM.F05

/-- Original fixed-coordinate weighted value relation. -/
theorem prescribed_transport_weighted_first_order (W : Weights) (H : ℝ) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M₀ : ℝ), 0 ≤ M₀ → ∀ (d : Dynamics) (δ : ℝ), δ ∈ Set.Icc 0 H →
      ∀ (E : ℝ → Space → Space) (B L : NNReal),
        F04PhaseClamp.PrescribedSlab H E B L →
        ∀ F : F04Flow.GlobalField Phase,
          (∀ (t : ℝ) (z : Phase), F.toFun t z = clampedFixedField d E H t z) →
          (∀ t : ℝ, Differentiable ℝ (F.toFun t)) →
          Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) →
          ∀ f₀ : Phase → ℝ, ContDiff ℝ 1 f₀ →
            (∀ z : Phase, |f₀ z| + ‖fderiv ℝ f₀ z‖ ≤
              M₀ * F05WeightLogDisplacement.phaseWeight W z) →
            Bound1 W δ (prescribedTransport F f₀)
              (C * M₀ * Real.exp (C * (1 + (B : ℝ) + (L : ℝ)) * δ)) := by
  obtain ⟨K,hK,hweight⟩ := F05WeightLogDisplacement.phaseWeight_displacement W
  have hreg : ∃ A : ℝ, 0 < A ∧ ∀ (d : Dynamics) (E : ℝ → Space → Space) (B L : NNReal),
      F04PhaseClamp.PrescribedSlab H E B L →
      ∀ F : F04Flow.GlobalField Phase,
        (∀ t z, F.toFun t z = clampedFixedField d E H t z) →
        (∀ t z, ‖fderiv ℝ (F.toFun t) z‖ ≤ A * (1 + (L : ℝ))) ∧
        (∀ t z, ‖F.toFun t z‖ ≤ A * (1 + (B : ℝ))) := by
    have hpackage : ∃ C : ℝ, 0 < C ∧ ∀ (d : Dynamics) (E : ℝ → Space → Space) (B L : NNReal),
      F04PhaseClamp.PrescribedSlab H E B L →
      ∃ F : F04Flow.GlobalField Phase,
        (∀ (t : ℝ) (z : Phase), F.toFun t z = clampedFixedField d E H t z) ∧
        (∀ t ∈ Set.Icc 0 H, ∀ z : Phase, F.toFun t z = fixedField d E t z) ∧
        (∀ t : ℝ, ContDiff ℝ 1 (F.toFun t)) ∧
        Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) ∧
        (∀ (t : ℝ) (z : Phase), ‖fderiv ℝ (F.toFun t) z‖ ≤ C * (1 + (L : ℝ))) ∧
        (F.K : ℝ) ≤ C * (1 + (L : ℝ)) ∧
        (∀ (t : ℝ) (z : Phase), ‖F.toFun t z‖ ≤ C * (1 + (B : ℝ))) := by
      let C : ℝ := (1 + H) ^ 2
      have hC : 1 ≤ C := by dsimp [C]; nlinarith
      refine ⟨C, by linarith, ?_⟩
      intro d E B L hE
      have hc := F04PhaseClamp.clampTime_properties H hH
      have he := F04PhaseClamp.clampedField_properties H E B L hE
      let τ := F04PhaseClamp.clampTime H
      let e := F04PhaseClamp.clampedField E H
      have ht (t : ℝ) : |τ t| ≤ H := by
        rw [abs_of_nonneg (hc.2.1 t).1]
        exact (hc.2.1 t).2
      have hp (f : ℝ → Phase → Phase)
          (hf : Continuous (fun q : ℝ × Phase => f q.1 q.2))
          (hd : ∀ t, Differentiable ℝ (f t))
          (hD : Continuous (fun q : ℝ × Phase => fderiv ℝ (f q.1) q.2))
          (hn : ∀ t z, ‖fderiv ℝ (f t) z‖ ≤ C * (1 + (L : ℝ)))
          (hv : ∀ t z, ‖f t z‖ ≤ C * (1 + (B : ℝ)))
          (heq : ∀ t z, f t z = clampedFixedField d E H t z) :
          ∃ F : F04Flow.GlobalField Phase,
            (∀ t z, F.toFun t z = clampedFixedField d E H t z) ∧
            (∀ t ∈ Set.Icc 0 H, ∀ z, F.toFun t z = fixedField d E t z) ∧
            (∀ t, ContDiff ℝ 1 (F.toFun t)) ∧
            Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) ∧
            (∀ t z, ‖fderiv ℝ (F.toFun t) z‖ ≤ C * (1 + (L : ℝ))) ∧
            (F.K : ℝ) ≤ C * (1 + (L : ℝ)) ∧
            (∀ t z, ‖F.toFun t z‖ ≤ C * (1 + (B : ℝ))) := by
        let K : NNReal := ⟨C * (1 + (L : ℝ)), by positivity⟩
        have hlip (t : ℝ) : LipschitzWith K (f t) := by
          apply lipschitzWith_of_nnnorm_fderiv_le (hd t)
          intro z
          exact_mod_cast hn t z
        refine ⟨⟨f, hf, K, hlip⟩, heq, ?_, ?_, hD, hn, le_rfl, hv⟩
        · intro t htt z
          change f t z = _
          rw [heq, clampedFixedField, hc.2.2 t htt]
        · intro t
          exact contDiff_one_iff_fderiv.mpr ⟨hd t, hD.comp (continuous_const.prodMk continuous_id)⟩
      cases d with
      | relativistic =>
        let f := F04PhaseClamp.phaseField Dynamics.relativistic e
        have hd (t : ℝ) (z : Phase) := F04PhaseClamp.phaseField_hasFDerivAt Dynamics.relativistic e t (he.2.1 t) z
        have hj := F04PhaseClamp.phaseField_joint_continuity Dynamics.relativistic e he.1 he.2.2.1
        have hl := F04PhaseClamp.phaseField_lipschitz Dynamics.relativistic e L he.2.1 he.2.2.2.2.1
        apply hp f hj.1 (fun t z => (hd t z).1.differentiableAt)
        · convert hj.2 using 1
          funext q
          exact (hd q.1 q.2).2
        · intro t z
          rw [(hd t z).2]
          exact (hl.1 t z).trans (by
            change max (1 : ℝ) (L : ℝ) ≤ C * (1 + (L : ℝ))
            apply max_le <;> nlinarith [L.coe_nonneg])
        · intro t z
          apply max_le
          · exact (F04Velocity.norm_velocity_relativistic_le_one z.2).trans (by nlinarith [B.coe_nonneg])
          · exact (he.2.2.2.1 t z.1).trans (by nlinarith [B.coe_nonneg])
        · intro t z; rfl
      | nonrelativistic =>
        let S (t : ℝ) : Phase →L[ℝ] Space :=
          (ContinuousLinearMap.fst ℝ Space Space) + τ t • (ContinuousLinearMap.snd ℝ Space Space)
        let O (t : ℝ) : Space →L[ℝ] Phase :=
          ((-τ t) • ContinuousLinearMap.id ℝ Space).prod (ContinuousLinearMap.id ℝ Space)
        let f (t : ℝ) (z : Phase) : Phase := O t (e t (S t z))
        let D (t : ℝ) (z : Phase) : Phase →L[ℝ] Phase :=
          (O t).comp ((fderiv ℝ (e t) (S t z)).comp (S t))
        have hs : Continuous S := by
          exact continuous_const.add (hc.1.smul continuous_const)
        have ho : Continuous O := by
          exact (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := Space) (F := Space) (G := Space) ℝ).continuous.comp
            ((hc.1.neg.smul continuous_const).prodMk continuous_const)
        have hmap : Continuous (fun q : ℝ × Phase => (q.1, S q.1 q.2)) :=
          continuous_fst.prodMk ((hs.comp continuous_fst).clm_apply continuous_snd)
        have hfc : Continuous (fun q : ℝ × Phase => f q.1 q.2) :=
          (ho.comp continuous_fst).clm_apply (he.1.comp hmap)
        have hfd (t : ℝ) (z : Phase) : HasFDerivAt (f t) (D t z) z :=
          (O t).hasFDerivAt.comp z (((he.2.1 t) (S t z)).hasFDerivAt.comp z (S t).hasFDerivAt)
        have hDc : Continuous (fun q : ℝ × Phase => D q.1 q.2) :=
          (ho.comp continuous_fst).clm_comp ((he.2.2.1.comp hmap).clm_comp (hs.comp continuous_fst))
        have hsn (t : ℝ) : ‖S t‖ ≤ 1 + H := by
          calc
            ‖S t‖ ≤ ‖ContinuousLinearMap.fst ℝ Space Space‖ +
                ‖τ t • ContinuousLinearMap.snd ℝ Space Space‖ := norm_add_le _ _
            _ ≤ 1 + |τ t| * 1 := add_le_add (ContinuousLinearMap.norm_fst_le ..)
              (by
                rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ..) (abs_nonneg _))
            _ ≤ 1 + H := by simpa using ht t
        have hon (t : ℝ) : ‖O t‖ ≤ 1 + H := by
          rw [ContinuousLinearMap.opNorm_prod]
          apply max_le
          · calc
              _ ≤ ‖-τ t‖ * ‖ContinuousLinearMap.id ℝ Space‖ := norm_smul_le _ _
              _ ≤ H * 1 := mul_le_mul (by simpa using ht t) (ContinuousLinearMap.norm_id_le) (norm_nonneg _) hH
              _ ≤ 1 + H := by linarith
          · exact (ContinuousLinearMap.norm_id_le).trans (by linarith)
        apply hp f hfc (fun t z => (hfd t z).differentiableAt)
        · convert hDc using 1
          funext q
          exact (hfd q.1 q.2).fderiv
        · intro t z
          rw [(hfd t z).fderiv]
          calc
            ‖D t z‖ ≤ ‖O t‖ * (‖fderiv ℝ (e t) (S t z)‖ * ‖S t‖) :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
            _ ≤ (1 + H) * ((L : ℝ) * (1 + H)) := mul_le_mul (hon t)
              (mul_le_mul (he.2.2.2.2.1 t (S t z)) (hsn t) (norm_nonneg _) L.coe_nonneg)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
            _ ≤ C * (1 + (L : ℝ)) := by dsimp [C]; nlinarith [sq_nonneg (1 + H)]
        · intro t z
          calc
            ‖f t z‖ ≤ ‖O t‖ * ‖e t (S t z)‖ := (O t).le_opNorm _
            _ ≤ (1 + H) * (B : ℝ) := mul_le_mul (hon t) (he.2.2.2.1 t (S t z)) (norm_nonneg _) (by positivity)
            _ ≤ C * (1 + (B : ℝ)) := by dsimp [C]; nlinarith [B.coe_nonneg, mul_nonneg hH B.coe_nonneg]
        · intro t z
          rfl
    obtain ⟨A,hA,hreg⟩ := hpackage
    refine ⟨A,hA,?_⟩
    intro d E B L hE F hF
    obtain ⟨F',heq,hslab,hc1,hjoint,hder,hK,hval⟩ := hreg d E B L hE
    have hequal : F.toFun = F'.toFun := by
      funext t z
      exact (hF t z).trans (heq t z).symm
    rw [hequal]
    exact ⟨hder,hval⟩
  obtain ⟨A,hA,hbounds⟩ := hreg
  let C : ℝ := (K+1)*A+1
  have hC1 : 1 ≤ C := by dsimp [C]; nlinarith
  have hC : 0 < C := by linarith
  refine ⟨C,hC,?_⟩
  intro M₀ hM₀ d δ hδ E B L hE F hF hdF hDF f₀ hf₀ hinit
  obtain ⟨hD,hV⟩ := hbounds d E B L hE F hF
  let V : ℝ := A*(1+(B : ℝ))
  let J : NNReal := ⟨A*(1+(L : ℝ)), by positivity⟩
  have hJ : ∀ t z, ‖fderiv ℝ (F.toFun t) z‖ ≤ (J : ℝ) := hD
  refine ⟨by positivity, ?_⟩
  intro t ht z
  have ht0 : 0 ≤ t := ht.1
  have htδ : t ≤ δ := ht.2
  have hδ0 : 0 ≤ δ := hδ.1
  have hdisp : ‖F04Flow.flow F 0 t z-z‖ ≤ V*t := by
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Set.univ) (f := fun u => F04Flow.flow F u t z)
      (f' := fun u => F.toFun u (F04Flow.flow F u t z))
      (fun u _ => ((F04Flow.flow_trajectory F t z).2 u).hasDerivWithinAt)
      (fun u _ => hV u _) convex_univ (Set.mem_univ t) (Set.mem_univ 0)
    simpa only [F04Flow.flow_initial, zero_sub, norm_neg, Real.norm_eq_abs,
      abs_of_nonneg ht0] using hh
  have hw := hweight z (F04Flow.flow F 0 t z)
  have hw' : F05WeightLogDisplacement.phaseWeight W (F04Flow.flow F 0 t z) ≤
      Real.exp (K*V*t) * F05WeightLogDisplacement.phaseWeight W z := by
    exact hw.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith))
      ((F05WeightLogDisplacement.phaseWeight_positive_contDiff W).2 z).le)
  obtain ⟨hcoeff,hflow⟩ := F04InitialDerivative.hasFDerivAt_flow_initial F hdF hDF J hJ t
  let D := F04InitialDerivative.variational F t J hcoeff hJ 0 z
  have hd : HasFDerivAt (fun y : Phase => F04Flow.flow F 0 t y) D z := hflow 0 z
  have hn : ‖D‖ ≤ Real.exp ((J : ℝ)*t) := by
    have hh := (Classical.choose_spec (F04Variation.linear_variational_IVP
      (F04InitialDerivative.coefficient F t z) (hcoeff z) J
      (fun u => hJ u (F04Flow.flow F u t z)) t)).2.2.2.1 0
    simpa only [D, F04InitialDerivative.variational, zero_sub, abs_neg, abs_of_nonneg ht0] using hh
  have hchain := ((hf₀.differentiable (by norm_num)) (F04Flow.flow F 0 t z)).hasFDerivAt.comp z hd
  have hchain' : fderiv ℝ (prescribedTransport F f₀ t) z =
      (fderiv ℝ f₀ (F04Flow.flow F 0 t z)).comp D := hchain.fderiv
  have he1 : 1 ≤ Real.exp ((J : ℝ)*t) := Real.one_le_exp_iff.mpr (by positivity)
  have hlocal : |prescribedTransport F f₀ t z| + ‖fderiv ℝ (prescribedTransport F f₀ t) z‖ ≤
      M₀ * F05WeightLogDisplacement.phaseWeight W (F04Flow.flow F 0 t z) *
        Real.exp ((J : ℝ)*t) := by
    rw [hchain']
    change |f₀ (F04Flow.flow F 0 t z)| + ‖_‖ ≤ _
    calc
      _ ≤ |f₀ (F04Flow.flow F 0 t z)| * Real.exp ((J : ℝ)*t) +
          ‖fderiv ℝ f₀ (F04Flow.flow F 0 t z)‖ * Real.exp ((J : ℝ)*t) :=
        add_le_add (le_mul_of_one_le_right (abs_nonneg _) he1)
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left hn (norm_nonneg _)))
      _ = (|f₀ (F04Flow.flow F 0 t z)| + ‖fderiv ℝ f₀ (F04Flow.flow F 0 t z)‖) *
          Real.exp ((J : ℝ)*t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hinit _) (Real.exp_pos _).le
  have hrate : K*V+(J : ℝ) ≤ C*(1+(B : ℝ)+(L : ℝ)) := by
    change K*(A*(1+(B : ℝ)))+A*(1+(L : ℝ)) ≤ ((K+1)*A+1)*(1+(B : ℝ)+(L : ℝ))
    nlinarith [mul_nonneg (mul_nonneg hK hA.le) L.coe_nonneg,
      mul_nonneg hA.le B.coe_nonneg]
  have hexp : Real.exp (K*V*t) * Real.exp ((J : ℝ)*t) ≤
      Real.exp (C*(1+(B : ℝ)+(L : ℝ))*δ) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc
      _ = (K*V+(J : ℝ))*t := by ring
      _ ≤ (C*(1+(B : ℝ)+(L : ℝ)))*t := mul_le_mul_of_nonneg_right hrate ht0
      _ ≤ _ := mul_le_mul_of_nonneg_left htδ (by positivity)
  calc
    _ ≤ M₀ * (Real.exp (K*V*t) * F05WeightLogDisplacement.phaseWeight W z) *
        Real.exp ((J : ℝ)*t) := hlocal.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' hM₀) (Real.exp_pos _).le)
    _ = (M₀ * F05WeightLogDisplacement.phaseWeight W z) *
        (Real.exp (K*V*t)*Real.exp ((J : ℝ)*t)) := by ring
    _ ≤ (M₀ * F05WeightLogDisplacement.phaseWeight W z) *
        Real.exp (C*(1+(B : ℝ)+(L : ℝ))*δ) := mul_le_mul_of_nonneg_left hexp
      (mul_nonneg hM₀ ((F05WeightLogDisplacement.phaseWeight_positive_contDiff W).2 z).le)
    _ ≤ (C*M₀*Real.exp (C*(1+(B : ℝ)+(L : ℝ))*δ)) *
        F05WeightLogDisplacement.phaseWeight W z := by
      have hp := (F05WeightLogDisplacement.phaseWeight_positive_contDiff W).2 z
      have hn0 : 0 ≤ M₀ * F05WeightLogDisplacement.phaseWeight W z *
          Real.exp (C*(1+(B : ℝ)+(L : ℝ))*δ) := by positivity
      nlinarith [mul_nonneg (sub_nonneg.mpr hC1) hn0]

end HFM.F05

end replay_45

section replay_46
-- MODULE HFM.F05DensityExponent


open MeasureTheory
namespace HFM.F05

/-- A strictly admissible slower spatial exponent for both dynamics. -/
def densityExponent (W : Weights) : ℝ := (1 + min W.a 3) / 2


end HFM.F05

end replay_46

section replay_47
-- MODULE HFM.N01Ball


open MeasureTheory
open scoped Pointwise
namespace HFM

/-- Quantitative finite-ball estimate used in the near-region step of (6.1),
PDF p.37. The constant depends only on alpha and works for every R ≥ 1.
Integrability is asserted explicitly, so the bound is not a totalized-integral
statement about a possibly nonintegrable function. -/
theorem radial_polynomial_ball_moment_bound
    (alpha : ℝ) (halpha_pos : 0 < alpha) (halpha_lt : alpha < 3) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R →
      IntegrableOn (fun y : Space => (bracket y) ^ (-alpha)) (Metric.ball 0 R) ∧
      (∫ y in Metric.ball (0 : Space) R, (bracket y) ^ (-alpha)) ≤
        K * R ^ (3 - alpha) := by
  let f : Space → ℝ := fun y => ‖y‖ ^ (-alpha)
  let A : ℝ := ∫ y in Metric.ball (0 : Space) 1, f y
  have hA : 0 ≤ A := setIntegral_nonneg measurableSet_ball (fun y _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hf : ∀ R : ℝ, IntegrableOn f (Metric.ball 0 R) := by
    intro R
    exact Static.local_inverse_power_integrable alpha halpha_pos halpha_lt R
  refine ⟨A + 1, by positivity, ?_⟩
  intro R hR
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hscale : (∫ y in Metric.ball (0 : Space) R, f y) = R ^ (3 - alpha) * A := by
    have hchange := Measure.setIntegral_comp_smul_of_pos volume f (Metric.ball (0 : Space) 1) hRp
    have hball : R • Metric.ball (0 : Space) 1 = Metric.ball 0 R := by
      rw [smul_ball hRp.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hRp, mul_one]
    rw [hball] at hchange
    have hfun : (fun y : Space => f (R • y)) = fun y => R ^ (-alpha) * f y := by
      funext y
      dsimp [f]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hRp, Real.mul_rpow hRp.le (norm_nonneg _)]
    rw [hfun, integral_const_mul] at hchange
    have hdim : Module.finrank ℝ Space = 3 := by simp [Space]
    rw [hdim, smul_eq_mul] at hchange
    change R ^ (-alpha) * A = (R ^ (3 : ℕ))⁻¹ * _ at hchange
    have heq : R ^ (3 : ℕ) * R ^ (-alpha) = R ^ (3 - alpha) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hRp]
      congr 1
    have hh := congrArg (fun q : ℝ => R ^ (3 : ℕ) * q) hchange
    have hn : R ^ (3 : ℕ) ≠ 0 := pow_ne_zero _ hRp.ne'
    field_simp at hh
    nlinarith [heq]
  have hdom : ∀ᵐ y : Space ∂volume, bracket y ^ (-alpha) ≤ f y := by
    filter_upwards [volume.ae_ne (0 : Space)] with y hy
    have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    apply Real.rpow_le_rpow_of_nonpos hn _ (by linarith)
    unfold bracket
    rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
    nlinarith
  have hcont : Continuous (fun y : Space => bracket y ^ (-alpha)) := by
    have hc : Continuous (bracket : Space → ℝ) := by unfold bracket; fun_prop
    apply hc.rpow_const
    intro y
    left
    unfold bracket
    positivity
  have hi : IntegrableOn (fun y : Space => bracket y ^ (-alpha)) (Metric.ball 0 R) := by
    apply (hf R).mono' hcont.aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_of_ae hdom] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by unfold bracket; positivity) _)]
    exact hy
  refine ⟨hi, ?_⟩
  calc
    (∫ y in Metric.ball (0 : Space) R, bracket y ^ (-alpha)) ≤ ∫ y in Metric.ball (0 : Space) R, f y :=
      integral_mono_ae hi (hf R) (ae_restrict_of_ae hdom)
    _ = R ^ (3 - alpha) * A := hscale
    _ ≤ (A + 1) * R ^ (3 - alpha) := by
      nlinarith [Real.rpow_pos_of_pos hRp (3-alpha)]

end HFM

end replay_47

section replay_48
-- MODULE HFM.N01


open MeasureTheory

namespace HFM.N01

/-- The transported polynomial majorant in source equation (6.1). -/
def transportedPolynomial (α b t : ℝ) (x p : Space) : ℝ :=
  bracket (x - t • p) ^ (-α) * bracket p ^ (-b)

/-- Equation (6.1): for fixed exponents and horizon the momentum integral
has a spatial polynomial majorant, uniformly over the entire time interval. -/
theorem transported_polynomial_momentum_integral
    (α b T : ℝ) (hα : 1 < α) (hα3 : α < 3)
    (hb : 3 < b) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc 0 T, ∀ x : Space,
      Integrable (transportedPolynomial α b t x) ∧
      (∫ p : Space, transportedPolynomial α b t x p) ≤ C * bracket x ^ (-α) := by
  have hbr1 : ∀ p : Space, 1 ≤ bracket p := by
    intro p
    unfold bracket
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg ‖p‖]
  have hbrp : ∀ p : Space, 0 < bracket p := fun p => lt_of_lt_of_le zero_lt_one (hbr1 p)
  have hweight : Integrable (fun p : Space => bracket p ^ (-b)) := by
    have hd : (Module.finrank ℝ Space : ℝ) < b := by simpa [Space] using hb
    convert integrable_rpow_neg_one_add_norm_sq (μ := volume) hd using 1
    funext p
    exact (Real.rpow_div_two_eq_sqrt (-b) (by positivity)).symm
  have hall : ∀ t : ℝ, ∀ x : Space, Integrable (transportedPolynomial α b t x) := by
    intro t x
    apply hweight.mono'
    · have hcont : Continuous (transportedPolynomial α b t x) := by
        have hc : Continuous (bracket : Space → ℝ) := by unfold bracket; fun_prop
        change Continuous (fun p : Space => bracket (x - t • p) ^ (-α) * bracket p ^ (-b))
        have hm : Continuous (fun p : Space => x - t • p) :=
          continuous_const.sub (continuous_id.const_smul t)
        have h1 : Continuous (fun p : Space => bracket (x - t • p) ^ (-α)) :=
          (hc.comp hm).rpow_const (fun p => Or.inl (ne_of_gt (hbrp (x - t • p))))
        have h2 : Continuous (fun p : Space => bracket p ^ (-b)) :=
          hc.rpow_const (fun p => Or.inl (ne_of_gt (hbrp p)))
        exact h1.mul h2
      exact hcont.aestronglyMeasurable
    · filter_upwards [] with p
      have hle : bracket (x - t • p) ^ (-α) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (hbr1 _) (by linarith)
      unfold transportedPolynomial
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hbrp _).le _) (Real.rpow_nonneg (hbrp _).le _))]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (hbrp _).le _) hle
  have hzero : ∀ x : Space,
      (∫ p : Space, transportedPolynomial α b 0 x p) =
        bracket x ^ (-α) * ∫ p : Space, bracket p ^ (-b) := by
    intro x
    simp only [transportedPolynomial, zero_smul, sub_zero]
    exact integral_const_mul _ _
  have hkernel : IntegrableOn (fun y : Space => ‖y‖ ^ (-α)) (Metric.ball 0 1) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := α)
      (by simp [Space]) (by simpa [Space] using hα3) ?_ ?_
    · filter_upwards [] with y
      simp [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    · exact (continuous_norm.measurable.pow_const _).aestronglyMeasurable
  have hfar : ∀ t : ℝ, ∀ x p : Space, ‖x‖ ≤ 2 * ‖x - t • p‖ →
      transportedPolynomial α b t x p ≤
        (2 : ℝ) ^ α * bracket x ^ (-α) * bracket p ^ (-b) := by
    intro t x p hp
    have hsq : bracket x ≤ 2 * bracket (x - t • p) := by
      have hx : bracket x ^ 2 = 1 + ‖x‖ ^ 2 := by
        unfold bracket
        exact Real.sq_sqrt (by positivity)
      have hy : bracket (x - t • p) ^ 2 = 1 + ‖x - t • p‖ ^ 2 := by
        unfold bracket
        exact Real.sq_sqrt (by positivity)
      nlinarith [hbrp x, hbrp (x - t • p), norm_nonneg x, norm_nonneg (x - t • p)]
    have hr := Real.rpow_le_rpow_of_nonpos (hbrp x)
      hsq (show -α ≤ 0 by linarith)
    rw [Real.mul_rpow (by norm_num) (hbrp _).le] at hr
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos (by norm_num) _
    have heq : (2 : ℝ) ^ α * (2 : ℝ) ^ (-α) = 1 := by
      rw [← Real.rpow_add (by norm_num)]
      simp
    have hs : bracket (x - t • p) ^ (-α) ≤ (2 : ℝ) ^ α * bracket x ^ (-α) := by
      have := mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) α)
      nlinarith [Real.rpow_pos_of_pos (hbrp (x - t • p)) (-α)]
    exact mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg (hbrp p).le _)
  obtain ⟨K, hK, hKb⟩ := radial_polynomial_ball_moment_bound α (by linarith) hα3
  have hnear : ∀ t : ℝ, 0 < t → ∀ x : Space, 2 < ‖x‖ →
      (∫ p in {p : Space | ‖x - t • p‖ < ‖x‖ / 2}, transportedPolynomial α b t x p) ≤
        K * t ^ (b - 3) * (‖x‖ / 2) ^ (3 - b) * (‖x‖ / 2) ^ (-α) := by
    intro t ht x hx
    let r : ℝ := ‖x‖ / 2
    have hr : 1 ≤ r := by dsimp [r]; linarith
    have hrp : 0 < r := lt_of_lt_of_le zero_lt_one hr
    let s : Set Space := {p | ‖x - t • p‖ < r}
    have hs : MeasurableSet s := by
      change MeasurableSet ((fun p : Space => ‖x - t • p‖) ⁻¹' Set.Iio r)
      exact measurableSet_Iio.preimage (continuous_norm.comp (continuous_const.sub (continuous_id.const_smul t))).measurable
    let φ : Space → ℝ := (Metric.ball (0 : Space) r).indicator (fun y => bracket y ^ (-α))
    have hφ : Integrable φ := (hKb r hr).1.integrable_indicator measurableSet_ball
    have hφc : Integrable (fun p : Space => φ (x - t • p)) := (hφ.comp_sub_left x).comp_smul ht.ne'
    have hφn : ∀ y, 0 ≤ φ y := by
      intro y
      apply Set.indicator_nonneg
      intro y _
      exact Real.rpow_nonneg (hbrp y).le _
    have hφeq : (∫ p : Space, φ (x - t • p)) =
        (t ^ (3 : ℕ))⁻¹ * ∫ y in Metric.ball (0 : Space) r, bracket y ^ (-α) := by
      rw [Measure.integral_comp_smul_of_nonneg volume (fun y : Space => φ (x - y)) t (hR := ht.le)]
      rw [integral_sub_left_eq_self φ volume x, integral_indicator measurableSet_ball]
      simp [Space]
    have hpbound : ∀ p ∈ s, r / t ≤ bracket p := by
      intro p hp
      have hn : ‖x‖ ≤ ‖x - t • p‖ + t * ‖p‖ := by
        have h := norm_add_le (x - t • p) (t • p)
        rw [sub_add_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at h
        exact h
      have hp' : ‖x - t • p‖ < r := hp
      have hrx : ‖x‖ = 2 * r := by dsimp [r]; ring
      have hnorm : ‖p‖ ≤ bracket p := by
        unfold bracket
        rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
        nlinarith
      apply (div_le_iff₀ ht).mpr
      nlinarith
    have hpt : ∀ p, s.indicator (transportedPolynomial α b t x) p ≤
        (r / t) ^ (-b) * φ (x - t • p) := by
      intro p
      by_cases hp : p ∈ s
      · rw [Set.indicator_of_mem hp]
        have hy : x - t • p ∈ Metric.ball (0 : Space) r := by
          simpa only [Metric.mem_ball, dist_zero_right] using (show ‖x - t • p‖ < r from hp)
        dsimp [φ]
        rw [Set.indicator_of_mem hy]
        unfold transportedPolynomial
        have hh := Real.rpow_le_rpow_of_nonpos (div_pos hrp ht) (hpbound p hp) (show -b ≤ 0 by linarith)
        nlinarith [Real.rpow_nonneg (hbrp (x - t • p)).le (-α)]
      · rw [Set.indicator_of_notMem hp]
        exact mul_nonneg (Real.rpow_nonneg (div_pos hrp ht).le _) (hφn _)
    have hi : (∫ p in s, transportedPolynomial α b t x p) ≤
        (r / t) ^ (-b) * ((t ^ (3 : ℕ))⁻¹ *
          ∫ y in Metric.ball (0 : Space) r, bracket y ^ (-α)) := by
      rw [← integral_indicator hs]
      calc
        _ ≤ ∫ p : Space, (r / t) ^ (-b) * φ (x - t • p) :=
          integral_mono ((hall t x).indicator hs) (hφc.const_mul _) hpt
        _ = _ := by rw [integral_const_mul, hφeq]
    have hic : (∫ p in s, transportedPolynomial α b t x p) ≤
        (r / t) ^ (-b) * (t ^ (3 : ℕ))⁻¹ * (K * r ^ (3 - α)) := by
      calc
        _ ≤ (r / t) ^ (-b) * ((t ^ (3 : ℕ))⁻¹ * (K * r ^ (3 - α))) :=
          hi.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hKb r hr).2 (by positivity)) (by positivity))
        _ = _ := by ring
    have halg : (r / t) ^ (-b) * (t ^ (3 : ℕ))⁻¹ * (K * r ^ (3 - α)) =
        K * t ^ (b - 3) * r ^ (3 - b) * r ^ (-α) := by
      rw [Real.div_rpow hrp.le ht.le]
      rw [Real.rpow_sub ht, Real.rpow_sub hrp, Real.rpow_sub hrp]
      simp only [Real.rpow_neg hrp.le, Real.rpow_neg ht.le]
      field_simp
      simp
    change (∫ p in s, transportedPolynomial α b t x p) ≤ _
    exact hic.trans_eq halg
  let M : ℝ := ∫ p : Space, bracket p ^ (-b)
  have hM : 0 ≤ M := integral_nonneg (fun p => Real.rpow_nonneg (hbrp p).le _)
  let B : ℝ := K * (T + 1) ^ (b - 3) * (4 : ℝ) ^ α
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let C : ℝ := (3 : ℝ) ^ α * M + (2 : ℝ) ^ α * M + M + 1 + B
  have hc0 : 0 < C := by dsimp [C]; positivity
  have h2M : 0 ≤ (2 : ℝ) ^ α * M := by positivity
  have h3M : 0 ≤ (3 : ℝ) ^ α * M := by positivity
  have hcM : M ≤ C := by dsimp [C]; linarith
  have hcsmall : (3 : ℝ) ^ α * M ≤ C := by dsimp [C]; linarith
  have hclarge : (2 : ℝ) ^ α * M + B ≤ C := by dsimp [C]; linarith
  have hcomp : ∀ (x : Space) (c r : ℝ), 0 < c → 0 < r → bracket x ≤ c * r →
      r ^ (-α) ≤ c ^ α * bracket x ^ (-α) := by
    intro x c r hc hr hh
    have hp := Real.rpow_le_rpow_of_nonpos (hbrp x) hh (show -α ≤ 0 by linarith)
    rw [Real.mul_rpow hc.le hr.le] at hp
    have heq : c ^ α * c ^ (-α) = 1 := by
      rw [← Real.rpow_add hc]
      simp
    have := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hc.le α)
    nlinarith [Real.rpow_nonneg hr.le (-α)]
  refine ⟨C, hc0, ?_⟩
  intro t ht x
  refine ⟨hall t x, ?_⟩
  by_cases ht0 : t = 0
  · subst t
    rw [hzero]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hcM (Real.rpow_nonneg (hbrp x).le (-α))
  have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  by_cases hx : ‖x‖ ≤ 2
  · have hx3 : bracket x ≤ 3 := by
      unfold bracket
      rw [Real.sqrt_le_iff]
      constructor
      · norm_num
      · nlinarith [norm_nonneg x]
    have h1 : 1 ≤ (3 : ℝ) ^ α * bracket x ^ (-α) := by
      simpa using hcomp x 3 1 (by norm_num) (by norm_num) (by simpa using hx3)
    have hi : (∫ p : Space, transportedPolynomial α b t x p) ≤ M := by
      apply integral_mono (hall t x) hweight
      intro p
      unfold transportedPolynomial
      exact mul_le_of_le_one_left (Real.rpow_nonneg (hbrp p).le _)
        (Real.rpow_le_one_of_one_le_of_nonpos (hbr1 _) (by linarith))
    calc
      _ ≤ M := hi
      _ ≤ ((3 : ℝ) ^ α * M) * bracket x ^ (-α) := by nlinarith
      _ ≤ C * bracket x ^ (-α) := mul_le_mul_of_nonneg_right hcsmall (Real.rpow_nonneg (hbrp x).le _)
  · have hx2 : 2 < ‖x‖ := lt_of_not_ge hx
    let r : ℝ := ‖x‖ / 2
    have hr1 : 1 ≤ r := by dsimp [r]; linarith
    have hrp : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    let s : Set Space := {p | ‖x - t • p‖ < r}
    have hs : MeasurableSet s := by
      change MeasurableSet ((fun p : Space => ‖x - t • p‖) ⁻¹' Set.Iio r)
      exact measurableSet_Iio.preimage (continuous_norm.comp
        (continuous_const.sub (continuous_id.const_smul t))).measurable
    have hx4 : bracket x ≤ 4 * r := by
      have hsq : bracket x ^ 2 = 1 + ‖x‖ ^ 2 := by unfold bracket; exact Real.sq_sqrt (by positivity)
      have heq : ‖x‖ = 2 * r := by dsimp [r]; ring
      nlinarith [hbrp x]
    have hrr := hcomp x 4 r (by norm_num) hrp hx4
    have hrt : t ^ (b - 3) ≤ (T + 1) ^ (b - 3) :=
      Real.rpow_le_rpow htp.le (by linarith [ht.2]) (by linarith)
    have hrrb : r ^ (3 - b) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith)
    have hn : (∫ p in s, transportedPolynomial α b t x p) ≤ B * bracket x ^ (-α) := by
      calc
        _ ≤ K * t ^ (b - 3) * r ^ (3 - b) * r ^ (-α) := hnear t htp x hx2
        _ ≤ K * (T + 1) ^ (b - 3) * 1 * ((4 : ℝ) ^ α * bracket x ^ (-α)) := by
          gcongr
        _ = B * bracket x ^ (-α) := by dsimp [B]; ring
    have hf : (∫ p in sᶜ, transportedPolynomial α b t x p) ≤
        (2 : ℝ) ^ α * bracket x ^ (-α) * M := by
      calc
        _ ≤ ∫ p in sᶜ, (2 : ℝ) ^ α * bracket x ^ (-α) * bracket p ^ (-b) := by
          apply setIntegral_mono_on (hall t x).integrableOn (hweight.const_mul _).integrableOn hs.compl
          intro p hp
          apply hfar
          have hp' : r ≤ ‖x - t • p‖ := le_of_not_gt hp
          dsimp [r] at hp'
          linarith
        _ = ((2 : ℝ) ^ α * bracket x ^ (-α)) * ∫ p in sᶜ, bracket p ^ (-b) := integral_const_mul _ _
        _ ≤ ((2 : ℝ) ^ α * bracket x ^ (-α)) * M := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) α)
            (Real.rpow_nonneg (hbrp x).le (-α)))
          exact setIntegral_le_integral hweight (Filter.Eventually.of_forall
            (fun p => Real.rpow_nonneg (hbrp p).le _))
    rw [← integral_add_compl hs (hall t x)]
    calc
      _ ≤ B * bracket x ^ (-α) + (2 : ℝ) ^ α * bracket x ^ (-α) * M := add_le_add hn hf
      _ = ((2 : ℝ) ^ α * M + B) * bracket x ^ (-α) := by ring
      _ ≤ C * bracket x ^ (-α) := mul_le_mul_of_nonneg_right hclarge (Real.rpow_nonneg (hbrp x).le _)

end HFM.N01

end replay_48

section replay_49
-- MODULE F05DensityMajorant


open MeasureTheory
namespace HFM.F05


theorem transported_density_majorant (W : Weights) (H : ℝ) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : Dynamics) (t : ℝ), t ∈ Set.Icc 0 H →
      ∀ (g : Phase → ℝ) (M : ℝ), Measurable g → 0 ≤ M →
        (∀ z : Phase, |g z| ≤ M * transportedWeight W d t z) →
        ∀ x : Space,
          Integrable (fun p : Space => g (x, p)) ∧
          |density (fun _ => g) t x| ≤ C * M * bracket x ^ (-densityExponent W) := by
  let α := densityExponent W
  have hmin : 1 < min W.a 3 := lt_min W.a_gt (by norm_num)
  have hα : 1 < α := by dsimp [α, densityExponent]; linarith
  have hαmin : α < min W.a 3 := by dsimp [α, densityExponent]; linarith
  have hαa : α ≤ W.a := hαmin.le.trans (min_le_left _ _)
  have hα3 : α < 3 := hαmin.trans_le (min_le_right _ _)
  have hbr1 (x : Space) : 1 ≤ bracket x := by
    unfold bracket
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg ‖x‖]
  have hbrp (x : Space) : 0 < bracket x := lt_of_lt_of_le zero_lt_one (hbr1 x)
  have hbrnorm (x : Space) : ‖x‖ ≤ bracket x := by
    have hs := Real.sq_sqrt (show 0 ≤ 1+‖x‖^2 by positivity)
    have hp := hbrp x
    unfold bracket at hp ⊢
    nlinarith [norm_nonneg x]
  have hbrupper (x : Space) : bracket x ≤ 1+‖x‖ := by
    have hs := Real.sq_sqrt (show 0 ≤ 1+‖x‖^2 by positivity)
    have hp := hbrp x
    unfold bracket at hp ⊢
    nlinarith [norm_nonneg x]
  have hsp (x : Space) : spatialWeight W x ≤ bracket x ^ (-α) := by
    have hlog : 1 ≤ logWeight (bracket x) := by
      dsimp [logWeight]
      linarith [Real.log_nonneg (hbr1 x)]
    have hl : logWeight (bracket x)^(-W.sigma) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hlog (neg_nonpos.mpr W.sigma_nonneg)
    calc
      _ ≤ bracket x ^ (-W.a) * 1 :=
        mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg (hbrp x).le _)
      _ ≤ bracket x ^ (-α) := by
        rw [mul_one]
        exact Real.rpow_le_rpow_of_exponent_le (hbr1 x) (neg_le_neg hαa)
  have hw : Integrable (fun p : Space => bracket p ^ (-W.b)) := by
    have hd : (Module.finrank ℝ Space : ℝ) < W.b := by simpa [Space] using W.b_gt
    convert integrable_rpow_neg_one_add_norm_sq (μ := volume) hd using 1
    funext p
    exact (Real.rpow_div_two_eq_sqrt (-W.b) (by positivity)).symm
  obtain ⟨Cn, hCn, hnr⟩ := N01.transported_polynomial_momentum_integral α W.b H hα hα3 W.b_gt hH
  let I := ∫ p : Space, bracket p ^ (-W.b)
  have hI : 0 ≤ I := integral_nonneg (fun p => Real.rpow_nonneg (hbrp p).le _)
  let Cr := (H+2)^α * I
  have hCr : 0 ≤ Cr := by dsimp [Cr]; positivity
  refine ⟨Cn+Cr+1, by positivity, ?_⟩
  intro d t ht g M hgm hM henv x
  have hslice : AEStronglyMeasurable (fun p : Space => g (x,p)) :=
    (hgm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have habs (p : Space) : |g (x,p)| ≤ M *
      (bracket (x-t • velocity d p)^(-α) * bracket p^(-W.b)) := by
    apply (henv (x,p)).trans
    apply mul_le_mul_of_nonneg_left _ hM
    exact mul_le_mul_of_nonneg_right (hsp _) (Real.rpow_nonneg (hbrp p).le _)
  have hfinish (f : Space → ℝ) (hf : Integrable f)
      (hb : ∀ p, |g (x,p)| ≤ M*f p)
      (hc : (∫ p, f p) ≤ (Cn+Cr+1)*bracket x^(-α)) :
      Integrable (fun p : Space => g (x,p)) ∧
      |density (fun _ => g) t x| ≤ (Cn+Cr+1)*M*bracket x^(-α) := by
    have hi := (hf.const_mul M).mono' hslice (Filter.Eventually.of_forall (fun p => by
      simpa [Real.norm_eq_abs] using hb p))
    refine ⟨hi, ?_⟩
    have hh := norm_integral_le_of_norm_le (f := fun p : Space => g (x,p)) (hf.const_mul M)
      (Filter.Eventually.of_forall (fun p => by simpa [Real.norm_eq_abs] using hb p))
    change |∫ p : Space, g (x,p)| ≤ _
    rw [integral_const_mul] at hh
    calc
      _ ≤ M * ∫ p : Space, f p := by simpa [Real.norm_eq_abs] using hh
      _ ≤ M * ((Cn+Cr+1)*bracket x^(-α)) := mul_le_mul_of_nonneg_left hc hM
      _ = _ := by ring
  cases d with
  | nonrelativistic =>
    apply hfinish (N01.transportedPolynomial α W.b t x) (hnr t ht x).1
    · simpa [velocity, N01.transportedPolynomial] using habs
    · exact (hnr t ht x).2.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (hbrp x).le _))
  | relativistic =>
    have hshift (p : Space) : bracket x ≤ (H+2)*bracket (x-t • velocity .relativistic p) := by
      have hv := F04Velocity.norm_velocity_relativistic_le_one p
      have hs : ‖t • velocity .relativistic p‖ ≤ H := by
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        nlinarith [norm_nonneg (velocity .relativistic p), ht.2]
      have hx : ‖x‖ ≤ ‖x-t • velocity .relativistic p‖+H := by
        have hh := norm_add_le (x-t • velocity .relativistic p) (t • velocity .relativistic p)
        rw [sub_add_cancel] at hh
        linarith
      have hp := hbrnorm (x-t • velocity .relativistic p)
      have hp1 := hbr1 (x-t • velocity .relativistic p)
      have hh := hbrupper x
      nlinarith
    have hpow (p : Space) : bracket (x-t • velocity .relativistic p)^(-α) ≤
        (H+2)^α * bracket x^(-α) := by
      have hh := Real.rpow_le_rpow (hbrp x).le (hshift p) (by linarith : 0 ≤ α)
      rw [Real.mul_rpow (by linarith : 0 ≤ H+2) (hbrp _).le] at hh
      rw [Real.rpow_neg (hbrp _).le, Real.rpow_neg (hbrp x).le]
      have hdiv : 1 / bracket (x-t • velocity .relativistic p)^α ≤
          (H+2)^α / bracket x^α :=
        (div_le_div_iff₀ (Real.rpow_pos_of_pos (hbrp _) α)
          (Real.rpow_pos_of_pos (hbrp x) α)).mpr (by simpa using hh)
      simpa only [one_div, div_eq_mul_inv, one_mul] using hdiv
    apply hfinish (fun p => ((H+2)^α*bracket x^(-α))*bracket p^(-W.b))
      (hw.const_mul _)
    · intro p
      exact (habs p).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hpow p) (Real.rpow_nonneg (hbrp p).le _)) hM)
    · rw [integral_const_mul]
      change ((H+2)^α*bracket x^(-α))*I ≤ _
      have heq : ((H+2)^α*bracket x^(-α))*I = Cr*bracket x^(-α) := by dsimp [Cr]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (hbrp x).le _)

end HFM.F05

end replay_49

section replay_50
-- MODULE HFM.F05FixedDensityDefs


open MeasureTheory
namespace HFM.F05

/-- Closed time slab in fixed phase coordinates. -/
def phaseSlab (H : ℝ) : Set (ℝ × Phase) := {q | q.1 ∈ Set.Icc 0 H}

/-- Recover the physical distribution from the fixed-coordinate distribution. -/
def physicalPull (d : Dynamics) (F : Distribution) (t : ℝ) (z : Phase) : ℝ :=
  match d with
  | .relativistic => F t z
  | .nonrelativistic => F t (z.1 - t • z.2, z.2)

/-- The actual physical x-derivative with momentum held fixed. -/
def physicalSpatialDerivative (d : Dynamics) (F : Distribution)
    (t : ℝ) (x p : Space) : Space →L[ℝ] ℝ :=
  fderiv ℝ (fun y : Space => physicalPull d F t (y, p)) x

/-- Exactly the spatial C1, joint parameter continuity and fixed-weight bound
used to integrate a signed density. No time derivative is part of this bundle. -/
structure FixedDensityControl (W : Weights) (H M : ℝ) (F : Distribution) : Prop where
  mass_nonneg : 0 ≤ M
  c1 : ∀ t ∈ Set.Icc 0 H, ContDiff ℝ 1 (F t)
  continuous : ContinuousOn (fun q : ℝ × Phase => F q.1 q.2) (phaseSlab H)
  derivative_continuous :
    ContinuousOn (fun q : ℝ × Phase => fderiv ℝ (F q.1) q.2) (phaseSlab H)
  bound : ∀ t ∈ Set.Icc 0 H, ∀ z : Phase,
    |F t z| + ‖fderiv ℝ (F t) z‖ ≤
      M * F05WeightLogDisplacement.phaseWeight W z


end HFM.F05

end replay_50

section replay_51
-- MODULE HFM.F01a

open MeasureTheory

namespace HFM

/-- Paper PDF p. 7, §2: the sole momentum-integrability condition is b > 3.
The weight is exactly ν(p) = (sqrt (1 + ‖p‖²))^(-b) from (1.3). -/
theorem momentumWeight_integrable (W : Weights) :
    Integrable (fun p : Space => momentumWeight W p) := by
  have hdim : (Module.finrank ℝ Space : ℝ) < W.b := by
    simpa [Space] using W.b_gt
  have h := integrable_rpow_neg_one_add_norm_sq (μ := volume) hdim
  convert h using 1
  funext p
  unfold momentumWeight gamma bracket
  exact (Real.rpow_div_two_eq_sqrt (-W.b) (by positivity)).symm

end HFM

end replay_51

section replay_52
-- MODULE HFM.F02Field


open MeasureTheory
namespace HFM

def signedDensity (g : Phase → ℝ) (x : Space) : ℝ := ∫ p : Space, g (x, p)
def signedField (g : Phase → ℝ) (x : Space) : Space :=
  ∫ y : Space, signedDensity g y • coulomb (x - y)

theorem dominated_density_field (W : Weights) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (g : Phase → ℝ) (C : ℝ),
      Measurable g → 0 ≤ C →
      (∀ z, |g z| ≤ C * spatialWeight W z.1 * momentumWeight W z.2) →
      (∀ x : Space, Integrable (fun p : Space => g (x, p))) ∧
      (∀ x : Space,
        Integrable (fun y : Space => signedDensity g y • coulomb (x - y))) ∧
      (∀ x : Space, |signedDensity g x| ≤ B * C * spatialWeight W x) ∧
      (∀ x : Space, |signedDensity g x| + ‖signedField g x‖ ≤ B * C) := by
  obtain ⟨hm, hn, hd, hi, heq⟩ := spatialProfile_properties W
  have hw (y : Space) : 0 ≤ spatialWeight W y := by rw [← heq]; exact hn _ (norm_nonneg y)
  have hw1 (y : Space) : spatialWeight W y ≤ 1 := by
    have h := hd (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr (norm_nonneg y)) (norm_nonneg y)
    rw [heq] at h
    simpa [spatialProfile, logWeight] using h
  have hnu (p : Space) : 0 ≤ momentumWeight W p := by unfold momentumWeight gamma bracket; positivity
  let A : ℝ := ∫ p : Space, momentumWeight W p
  let D : ℝ := 8 * Real.pi * ∫ r in Set.Ici (0 : ℝ), spatialProfile W r
  have hA : 0 ≤ A := integral_nonneg hnu
  have hD : 0 ≤ D := by
    apply mul_nonneg (by positivity)
    exact setIntegral_nonneg measurableSet_Ici hn
  have hmajor (x : Space) :
      Integrable (fun y : Space => spatialWeight W y / ‖x-y‖ ^ 2) ∧
      (∫ y : Space, spatialWeight W y / ‖x-y‖ ^ 2) ≤ D := by
    simpa only [heq] using radial_coulomb_majorant (spatialProfile W) hm hn hd hi x
  refine ⟨A * (1+D), mul_nonneg hA (by positivity), ?_⟩
  intro g C hg hC henv
  have hs (x : Space) : Integrable (fun p : Space => g (x,p)) := by
    apply ((momentumWeight_integrable W).const_mul (C * spatialWeight W x)).mono'
      (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    exact ae_of_all _ (fun p => by simpa only [Real.norm_eq_abs, Function.comp_apply, id_eq] using henv (x,p))
  have hr (x : Space) : |signedDensity g x| ≤ C * spatialWeight W x * A := by
    unfold signedDensity
    calc
      _ ≤ ∫ p : Space, |g (x,p)| := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun p : Space => g (x,p))
      _ ≤ ∫ p : Space, C * spatialWeight W x * momentumWeight W p :=
        integral_mono (hs x).abs ((momentumWeight_integrable W).const_mul _) (fun p => henv (x,p))
      _ = _ := integral_const_mul _ _
  have hrmeas : Measurable (signedDensity g) := hg.stronglyMeasurable.integral_prod_right'.measurable
  have hkmeas : Measurable coulomb := by unfold coulomb; fun_prop
  have hfi (x : Space) : Integrable (fun y : Space => signedDensity g y • coulomb (x-y)) := by
    apply ((hmajor x).1.const_mul (C*A)).mono'
      (hrmeas.smul (hkmeas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    apply ae_of_all
    intro y
    change ‖signedDensity g y • coulomb (x-y)‖ ≤ (C*A) * (spatialWeight W y / ‖x-y‖ ^ 2)
    rw [norm_smul, Real.norm_eq_abs, F03Kernel.norm_coulomb]
    calc
      _ ≤ (C * spatialWeight W y * A) * (‖x-y‖ ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right (hr y) (by positivity)
      _ = _ := by ring
  have hf (x : Space) : ‖signedField g x‖ ≤ C*A*D := by
    unfold signedField
    calc
      _ ≤ ∫ y : Space, ‖signedDensity g y • coulomb (x-y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : Space, (C*A) * (spatialWeight W y / ‖x-y‖ ^ 2) := by
        apply integral_mono (hfi x).norm ((hmajor x).1.const_mul _)
        intro y
        change ‖signedDensity g y • coulomb (x-y)‖ ≤ (C*A) * (spatialWeight W y / ‖x-y‖ ^ 2)
        rw [norm_smul, Real.norm_eq_abs, F03Kernel.norm_coulomb]
        calc
          _ ≤ (C * spatialWeight W y * A) * (‖x-y‖ ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (hr y) (by positivity)
          _ = _ := by ring
      _ = (C*A) * ∫ y : Space, spatialWeight W y / ‖x-y‖ ^ 2 := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmajor x).2 (mul_nonneg hC hA)
  refine ⟨hs, hfi, ?_, ?_⟩
  · intro x
    calc
      _ ≤ C * spatialWeight W x * A := hr x
      _ ≤ (A*(1+D))*C*spatialWeight W x := by
        have : 0 ≤ C * spatialWeight W x * A * D :=
          mul_nonneg (mul_nonneg (mul_nonneg hC (hw x)) hA) hD
        nlinarith
  · intro x
    have hr' : |signedDensity g x| ≤ C*A := by
      calc
        _ ≤ C * spatialWeight W x * A := hr x
        _ ≤ C*1*A := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw1 x) hC) hA
        _ = _ := by ring
    nlinarith [hf x]

end HFM

end replay_52

section replay_53
-- MODULE F05ActualFieldDifference


open MeasureTheory
namespace HFM.F05

theorem actual_field_difference_bound (W : Weights) (H : ℝ) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : Dynamics) (δ : ℝ), δ ∈ Set.Icc 0 H →
      ∀ (F G : Distribution) (M₁ M₂ : ℝ),
        (∀ t ∈ Set.Icc 0 δ, Measurable (F t)) →
        (∀ t ∈ Set.Icc 0 δ, Measurable (G t)) →
        Bound0 W δ F M₁ → Bound0 W δ G M₂ →
        ∀ D : ℝ, Dist0 W δ F G D → ∀ t ∈ Set.Icc 0 δ, ∀ x : Space,
          Integrable (fun p : Space => physicalPull d F t (x, p)) ∧
          Integrable (fun p : Space => physicalPull d G t (x, p)) ∧
          Integrable (fun y : Space => density (physicalPull d F) t y • coulomb (x - y)) ∧
          Integrable (fun y : Space => density (physicalPull d G) t y • coulomb (x - y)) ∧
          ‖electricField (physicalPull d F) t x -
            electricField (physicalPull d G) t x‖ ≤ C * D := by
  obtain ⟨C₀,hC₀,hmajor⟩ := transported_density_majorant W H hH
  have hα : 1 < densityExponent W := by
    have hm : 1 < min W.a 3 := lt_min W.a_gt (by norm_num)
    dsimp [densityExponent]
    linarith
  let A : Weights := ⟨densityExponent W,W.b,0,hα,W.b_gt,le_rfl⟩
  let K : ℝ := |8 * Real.pi * ∫ r in Set.Ici (0:ℝ), spatialProfile A r|
  have hK : 0 ≤ K := abs_nonneg _
  let C : ℝ := C₀*(K+1)+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro d δ hδ F G M₁ M₂ hFm hGm hF hG D hDist t ht x
  have htH : t ∈ Set.Icc 0 H := ⟨ht.1,ht.2.trans hδ.2⟩
  have hdata (U : Distribution) (m : ℝ) (hm : 0 ≤ m) (hUm : Measurable (U t))
      (hUb : ∀ z : Phase, |U t z| ≤ m * F05WeightLogDisplacement.phaseWeight W z) :
      (∀ x : Space, Integrable (fun p : Space => physicalPull d U t (x,p))) ∧
      (∀ x : Space, Integrable (fun y : Space => density (physicalPull d U) t y • coulomb (x-y))) ∧
      ∀ x : Space, ‖electricField (physicalPull d U) t x‖ ≤ C₀*m*K := by
    have hpmeas : Measurable (physicalPull d U t) := by
      cases d with
      | relativistic => exact hUm
      | nonrelativistic =>
        exact hUm.comp (show Continuous (fun z : Phase => (z.1-t • z.2,z.2)) by fun_prop).measurable
    let τ : ℝ := match d with
      | .relativistic => 0
      | .nonrelativistic => t
    have hτ : τ ∈ Set.Icc 0 H := by cases d <;> simp only [τ]; exact ⟨le_rfl,hH⟩; exact htH
    have henv (z : Phase) : |physicalPull d U t z| ≤ m * transportedWeight W d τ z := by
      cases d with
      | relativistic => simpa [physicalPull,transportedWeight,τ,F05WeightLogDisplacement.phaseWeight] using hUb z
      | nonrelativistic =>
        simpa [physicalPull,transportedWeight,velocity,τ,F05WeightLogDisplacement.phaseWeight]
          using hUb (z.1-t • z.2,z.2)
    have hρ := hmajor d τ hτ (physicalPull d U t) m hpmeas hm henv
    have hmom (x : Space) : Integrable (fun p : Space => physicalPull d U t (x,p)) := (hρ x).1
    have hden (y : Space) : |density (physicalPull d U) t y| ≤ C₀*m*spatialWeight A y := by
      simpa [density,spatialWeight,A] using (hρ y).2
    have hrmeas : Measurable (density (physicalPull d U) t) :=
      hpmeas.stronglyMeasurable.integral_prod_right'.measurable
    have hkmeas : Measurable coulomb := by unfold coulomb; fun_prop
    have hrad (x : Space) := spatialWeight_coulomb_majorant A x
    have hcoul (x : Space) : Integrable (fun y : Space => density (physicalPull d U) t y • coulomb (x-y)) := by
      apply ((hrad x).1.const_mul (C₀*m)).mono'
        (hrmeas.smul (hkmeas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      apply ae_of_all
      intro y
      change ‖density (physicalPull d U) t y • coulomb (x-y)‖ ≤
        (C₀*m)*(spatialWeight A y / ‖x-y‖^2)
      rw [norm_smul,Real.norm_eq_abs,F03Kernel.norm_coulomb]
      exact (mul_le_mul_of_nonneg_right (hden y) (by positivity)).trans_eq (by ring)
    refine ⟨hmom,hcoul,?_⟩
    intro x
    change ‖∫ y : Space, density (physicalPull d U) t y • coulomb (x-y)‖ ≤ _
    calc
      _ ≤ ∫ y : Space, ‖density (physicalPull d U) t y • coulomb (x-y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : Space, (C₀*m)*(spatialWeight A y / ‖x-y‖^2) := by
        apply integral_mono (hcoul x).norm ((hrad x).1.const_mul _)
        intro y
        change ‖density (physicalPull d U) t y • coulomb (x-y)‖ ≤
          (C₀*m)*(spatialWeight A y / ‖x-y‖^2)
        rw [norm_smul,Real.norm_eq_abs,F03Kernel.norm_coulomb]
        exact (mul_le_mul_of_nonneg_right (hden y) (by positivity)).trans_eq (by ring)
      _ = (C₀*m)*∫ y : Space, spatialWeight A y / ‖x-y‖^2 := integral_const_mul _ _
      _ ≤ (C₀*m)*K := mul_le_mul_of_nonneg_left
        ((hrad x).2.trans (le_abs_self _)) (mul_nonneg hC₀.le hm)
  obtain ⟨hFm₁,hFc,hFn⟩ := hdata F M₁ hF.1 (hFm t ht) (hF.2 t ht)
  obtain ⟨hGm₂,hGc,hGn⟩ := hdata G M₂ hG.1 (hGm t ht) (hG.2 t ht)
  let U : Distribution := fun t z => F t z-G t z
  obtain ⟨hUm,hUc,hUn⟩ := hdata U D hDist.1 ((hFm t ht).sub (hGm t ht)) (hDist.2 t ht)
  have hpull (s : ℝ) (z : Phase) : physicalPull d U s z = physicalPull d F s z-physicalPull d G s z := by
    cases d <;> rfl
  have hρsub (y : Space) : density (physicalPull d U) t y =
      density (physicalPull d F) t y-density (physicalPull d G) t y := by
    simp only [density,hpull]
    exact integral_sub (hFm₁ y) (hGm₂ y)
  have hfieldsub : electricField (physicalPull d U) t x =
      electricField (physicalPull d F) t x-electricField (physicalPull d G) t x := by
    simp only [electricField,hρsub,sub_smul]
    exact integral_sub (hFc x) (hGc x)
  refine ⟨hFm₁ x,hGm₂ x,hFc x,hGc x,?_⟩
  rw [← hfieldsub]
  have hcoef : C₀*K ≤ C := by dsimp [C]; nlinarith
  exact (hUn x).trans (by nlinarith [mul_le_mul_of_nonneg_right hcoef hDist.1])

end HFM.F05

end replay_53

section replay_54
-- MODULE F05DensitySpatialRegular


open MeasureTheory
namespace HFM.F05

/-- Closed time slab in fixed phase coordinates. -/
theorem density_spatial_regular (W : Weights) (H M : ℝ) (hH : 0 ≤ H)
    (d : Dynamics) (F : Distribution) (hF : FixedDensityControl W H M F) :
    ∀ t ∈ Set.Icc 0 H,
      ContDiff ℝ 1 (density (physicalPull d F) t) ∧
      ∀ x : Space,
        Integrable (fun p : Space => physicalPull d F t (x, p)) ∧
        Integrable (fun p : Space => physicalSpatialDerivative d F t x p) ∧
        HasFDerivAt (density (physicalPull d F) t)
          (∫ p : Space, physicalSpatialDerivative d F t x p) x ∧
        fderiv ℝ (density (physicalPull d F) t) x =
          ∫ p : Space, physicalSpatialDerivative d F t x p := by
  have hbr1 (x : Space) : 1 ≤ bracket x := by
    unfold bracket
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg ‖x‖]
  have hbrp (x : Space) : 0 < bracket x := lt_of_lt_of_le zero_lt_one (hbr1 x)
  have hsp (x : Space) : spatialWeight W x ≤ 1 := by
    have hlog : 1 ≤ logWeight (bracket x) := by
      dsimp [logWeight]
      linarith [Real.log_nonneg (hbr1 x)]
    have h1 := Real.rpow_le_one_of_one_le_of_nonpos (hbr1 x)
      (by linarith [W.a_gt] : -W.a ≤ 0)
    have h2 := Real.rpow_le_one_of_one_le_of_nonpos hlog (neg_nonpos.mpr W.sigma_nonneg)
    exact mul_le_one₀ h1 (by positivity) h2
  have hweight (z : Phase) : F05WeightLogDisplacement.phaseWeight W z ≤ bracket z.2^(-W.b) := by
    exact (mul_le_mul_of_nonneg_right (hsp z.1) (Real.rpow_nonneg (hbrp _).le _)).trans_eq (one_mul _)
  have hw : Integrable (fun p : Space => M * bracket p ^ (-W.b)) := by
    have hd : (Module.finrank ℝ Space : ℝ) < W.b := by simpa [Space] using W.b_gt
    have hi : Integrable (fun p : Space => bracket p ^ (-W.b)) := by
      convert integrable_rpow_neg_one_add_norm_sq (μ := volume) hd using 1
      funext p
      exact (Real.rpow_div_two_eq_sqrt (-W.b) (by positivity)).symm
    exact hi.const_mul M
  intro t ht
  let Q : Phase → Phase := fun z => match d with
    | .relativistic => z
    | .nonrelativistic => (z.1-t • z.2,z.2)
  have hQ : Continuous Q := by cases d <;> dsimp [Q] <;> fun_prop
  have hC : ContDiff ℝ 1 (F t) := hF.c1 t ht
  have hG : ContDiff ℝ 1 (physicalPull d F t) := by
    cases d
    · exact hC
    · exact hC.comp (by fun_prop)
  let i := ContinuousLinearMap.inl ℝ Space Space
  have hslice (x p : Space) : HasFDerivAt (fun y : Space => physicalPull d F t (y,p))
      ((fderiv ℝ (F t) (Q (x,p))).comp i) x := by
    have hd : HasFDerivAt (F t) (fderiv ℝ (F t) (Q (x,p))) (Q (x,p)) :=
      (hC.differentiable (by norm_num) _).hasFDerivAt
    have hinner : HasFDerivAt (fun y : Space => Q (y,p)) i x := by
      cases d <;> dsimp [Q]
      · exact (hasFDerivAt_id x).prodMk (hasFDerivAt_const p x)
      · convert ((hasFDerivAt_id x).sub_const (t • p)).prodMk (hasFDerivAt_const p x) using 1
        all_goals rfl
    convert hd.comp x hinner using 1
    all_goals first | rfl | (funext y; cases d <;> rfl)
  have hD (x p : Space) : physicalSpatialDerivative d F t x p =
      (fderiv ℝ (F t) (Q (x,p))).comp i := (hslice x p).fderiv
  have hDcont : Continuous (fun q : Phase => physicalSpatialDerivative d F t q.1 q.2) := by
    simp_rw [hD]
    exact ((contDiff_one_iff_fderiv.mp hC).2.comp hQ).clm_comp continuous_const
  have hval (x p : Space) : ‖physicalPull d F t (x,p)‖ ≤ M*bracket p^(-W.b) := by
    have hh := (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (F t) (Q (x,p))))).trans (hF.bound t ht (Q (x,p)))
    have hq : (Q (x,p)).2 = p := by cases d <;> rfl
    have hv : physicalPull d F t (x,p) = F t (Q (x,p)) := by cases d <;> rfl
    rw [Real.norm_eq_abs, hv]
    exact hh.trans ((mul_le_mul_of_nonneg_left (hweight _) hF.mass_nonneg).trans_eq (by rw [hq]))
  have hnorm (x p : Space) : ‖physicalSpatialDerivative d F t x p‖ ≤ M*bracket p^(-W.b) := by
    rw [hD]
    have hh := (le_add_of_nonneg_left (abs_nonneg (F t (Q (x,p))))).trans (hF.bound t ht (Q (x,p)))
    have hq : (Q (x,p)).2 = p := by cases d <;> rfl
    calc
      _ ≤ ‖fderiv ℝ (F t) (Q (x,p))‖ * ‖i‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ (F t) (Q (x,p))‖ := mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ Space Space)
      _ ≤ M*bracket p^(-W.b) := hh.trans ((mul_le_mul_of_nonneg_left (hweight _) hF.mass_nonneg).trans_eq (by rw [hq]))
  have hmeas (x : Space) : AEStronglyMeasurable (fun p : Space => physicalPull d F t (x,p)) :=
    (hG.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hdmeas (x : Space) : AEStronglyMeasurable (physicalSpatialDerivative d F t x) :=
    (hDcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hvi (x : Space) : Integrable (fun p : Space => physicalPull d F t (x,p)) :=
    hw.mono' (hmeas x) (Filter.Eventually.of_forall (hval x))
  have hdi (x : Space) : Integrable (physicalSpatialDerivative d F t x) :=
    hw.mono' (hdmeas x) (Filter.Eventually.of_forall (hnorm x))
  have hdensity (x : Space) : HasFDerivAt (density (physicalPull d F) t)
      (∫ p : Space, physicalSpatialDerivative d F t x p) x := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) (Filter.univ_mem)
      (Filter.Eventually.of_forall hmeas) (hvi x) (hdmeas x)
      (Filter.Eventually.of_forall (fun p y _ => hnorm y p)) hw
    filter_upwards [] with p y hy
    rw [hD]
    exact hslice y p
  have hci : Continuous (fun x : Space => ∫ p : Space, physicalSpatialDerivative d F t x p) := by
    apply continuous_of_dominated hdmeas
      (fun x => Filter.Eventually.of_forall (hnorm x)) hw
    filter_upwards [] with p
    exact hDcont.comp (continuous_id.prodMk continuous_const)
  constructor
  · apply contDiff_one_iff_fderiv.mpr
    refine ⟨fun x => (hdensity x).differentiableAt, ?_⟩
    have heq : fderiv ℝ (density (physicalPull d F) t) =
        (fun x : Space => ∫ p : Space, physicalSpatialDerivative d F t x p) :=
      funext (fun x => (hdensity x).fderiv)
    rw [heq]
    exact hci
  · intro x
    exact ⟨hvi x, hdi x, hdensity x, (hdensity x).fderiv⟩

end HFM.F05

end replay_54

section replay_55
-- MODULE F05DensityParameterContinuity


open MeasureTheory
namespace HFM.F05

/-- Joint time-parameter continuity and uniform spatial bounds for actual
physical density and its actual derivative, including the closed endpoints. -/
theorem density_parameter_continuity_bound (W : Weights) (H : ℝ) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : Dynamics) (M : ℝ) (F : Distribution),
      FixedDensityControl W H M F →
      ContinuousOn (fun q : ℝ × Space => density (physicalPull d F) q.1 q.2) (slab H) ∧
      ContinuousOn
        (fun q : ℝ × Space => fderiv ℝ (density (physicalPull d F) q.1) q.2) (slab H) ∧
      ∀ t ∈ Set.Icc 0 H, ∀ x : Space,
        ‖fderiv ℝ (density (physicalPull d F) t) x‖ ≤ C * M ∧
        |density (physicalPull d F) t x| ≤ C * M * bracket x ^ (-densityExponent W) := by
  have hweight : ∀ z : Phase, F05WeightLogDisplacement.phaseWeight W z ≤ momentumWeight W z.2 := by
    intro z
    have hb : 1 ≤ bracket z.1 := by
      unfold bracket
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖z.1‖])
    have hl : 1 ≤ logWeight (bracket z.1) := by
      unfold logWeight
      linarith [Real.log_nonneg hb]
    have hsa := Real.rpow_le_one_of_one_le_of_nonpos hb (show -W.a ≤ 0 by linarith [W.a_gt])
    have hsl := Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr W.sigma_nonneg)
    have hsp : spatialWeight W z.1 ≤ 1 := by
      unfold spatialWeight
      nlinarith only [hsa, hsl, Real.rpow_nonneg (show 0 ≤ bracket z.1 by linarith) (-W.a), Real.rpow_nonneg (show 0 ≤ logWeight (bracket z.1) by linarith) (-W.sigma), mul_le_mul hsa hsl (Real.rpow_nonneg (show 0 ≤ logWeight (bracket z.1) by linarith) (-W.sigma)) zero_le_one]
    unfold F05WeightLogDisplacement.phaseWeight
    simpa using mul_le_mul_of_nonneg_right hsp (show 0 ≤ momentumWeight W z.2 by unfold momentumWeight gamma; exact Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have hmom : Integrable (momentumWeight W) := by
    have hd : (Module.finrank ℝ Space : ℝ) < W.b := by simpa [Space] using W.b_gt
    convert integrable_rpow_neg_one_add_norm_sq (μ := volume) hd using 1
    funext p
    unfold momentumWeight gamma
    exact (Real.rpow_div_two_eq_sqrt (-W.b) (by positivity)).symm
  have hlocal : ∀ (d : Dynamics) (M : ℝ) (F : Distribution), FixedDensityControl W H M F →
      ContinuousOn (fun q : ℝ × Space => density (physicalPull d F) q.1 q.2) (slab H) := by
    intro d M F hF
    let Q : (ℝ × Space) → Space → Phase := fun q p => match d with
      | .relativistic => (q.2, p)
      | .nonrelativistic => (q.2 - q.1 • p, p)
    have hQ (p : Space) : Continuous (fun q : ℝ × Space => (q.1, Q q p)) := by
      cases d <;> dsimp [Q] <;> fun_prop
    have hpull (q : ℝ × Space) (p : Space) : physicalPull d F q.1 (q.2, p) = F q.1 (Q q p) := by
      cases d <;> rfl
    have hcp (p : Space) : ContinuousOn (fun q : ℝ × Space => physicalPull d F q.1 (q.2, p)) (slab H) := by
      simp_rw [hpull]
      exact hF.continuous.comp (hQ p).continuousOn (fun q hq => hq)
    have hbound (q : ℝ × Space) (hq : q ∈ slab H) (p : Space) :
        ‖physicalPull d F q.1 (q.2, p)‖ ≤ M * momentumWeight W p := by
      rw [hpull, Real.norm_eq_abs]
      have hh := hF.bound q.1 hq (Q q p)
      have hw : F05WeightLogDisplacement.phaseWeight W (Q q p) ≤ momentumWeight W p := by
        cases d <;> simpa only [Q] using hweight (Q q p)
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hh.trans (mul_le_mul_of_nonneg_left hw hF.mass_nonneg))
    change ContinuousOn (fun q : ℝ × Space => ∫ p : Space, physicalPull d F q.1 (q.2, p)) (slab H)
    apply continuousOn_of_dominated (bound := fun p : Space => M * momentumWeight W p)
    · intro q hq
      have hf := (hF.c1 q.1 hq).continuous
      have hcs : Continuous (fun p : Space => physicalPull d F q.1 (q.2, p)) := by
        cases d <;> dsimp [physicalPull] <;> fun_prop
      exact hcs.aestronglyMeasurable
    · intro q hq
      exact Filter.Eventually.of_forall (hbound q hq)
    · exact hmom.const_mul M
    · exact Filter.Eventually.of_forall hcp
  have hphysical : ∀ (d : Dynamics) (M : ℝ) (F : Distribution), FixedDensityControl W H M F →
      (ContinuousOn (fun q : ℝ × Phase => physicalSpatialDerivative d F q.1 q.2.1 q.2.2) (phaseSlab H)) ∧
      (∀ t ∈ Set.Icc 0 H, ∀ x p : Space, ‖physicalSpatialDerivative d F t x p‖ ≤ M * momentumWeight W p) := by
    intro d M F hF
    let Q : (ℝ × Space) → Space → Phase := fun q p => match d with
      | .relativistic => (q.2, p)
      | .nonrelativistic => (q.2 - q.1 • p, p)
    let j : Space →L[ℝ] Phase := ContinuousLinearMap.inl ℝ Space Space
    have hder (t : ℝ) (ht : t ∈ Set.Icc 0 H) (x p : Space) :
        physicalSpatialDerivative d F t x p = (fderiv ℝ (F t) (Q (t,x) p)).comp j := by
      have hd := ((hF.c1 t ht).differentiable (by norm_num) (Q (t,x) p)).hasFDerivAt
      have hmap : HasFDerivAt (fun y : Space => Q (t,y) p) j x := by
        cases d
        · simpa [Q, j, ContinuousLinearMap.inl] using (hasFDerivAt_id x).prodMk (hasFDerivAt_const p x)
        · simpa [Q, j, ContinuousLinearMap.inl] using ((hasFDerivAt_id x).sub_const (t • p)).prodMk (hasFDerivAt_const p x)
      have hh := (hd.comp x hmap).fderiv
      unfold physicalSpatialDerivative
      convert hh using 1; cases d <;> rfl
    constructor
    · have hQ : Continuous (fun q : ℝ × Phase => (q.1, Q (q.1, q.2.1) q.2.2)) := by
        cases d <;> dsimp [Q] <;> fun_prop
      have hc := hF.derivative_continuous.comp hQ.continuousOn (fun q hq => hq)
      have hccomp : ContinuousOn (fun q : ℝ × Phase => (fderiv ℝ (F q.1) (Q (q.1, q.2.1) q.2.2)).comp j) (phaseSlab H) := by
        exact hc.clm_comp continuousOn_const
      apply hccomp.congr
      intro q hq
      exact hder q.1 hq q.2.1 q.2.2
    · intro t ht x p
      rw [hder t ht x p]
      have hh := hF.bound t ht (Q (t,x) p)
      have hw : F05WeightLogDisplacement.phaseWeight W (Q (t,x) p) ≤ momentumWeight W p := by
        cases d <;> simpa only [Q] using hweight (Q (t,x) p)
      calc
        _ ≤ ‖fderiv ℝ (F t) (Q (t,x) p)‖ * ‖j‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ (F t) (Q (t,x) p)‖ := by
          apply mul_le_of_le_one_right (norm_nonneg _)
          exact ContinuousLinearMap.norm_inl_le_one ℝ Space Space
        _ ≤ M * F05WeightLogDisplacement.phaseWeight W (Q (t,x) p) :=
          (le_add_of_nonneg_left (abs_nonneg _)).trans hh
        _ ≤ M * momentumWeight W p := mul_le_mul_of_nonneg_left hw hF.mass_nonneg
  have hgradInt : ∀ (d : Dynamics) (M : ℝ) (F : Distribution), FixedDensityControl W H M F →
      ContinuousOn (fun q : ℝ × Space => ∫ p : Space, physicalSpatialDerivative d F q.1 q.2 p) (slab H) ∧
      ∀ t ∈ Set.Icc 0 H, ∀ x : Space,
        ‖∫ p : Space, physicalSpatialDerivative d F t x p‖ ≤ M * ∫ p : Space, momentumWeight W p := by
    intro d M F hF
    obtain ⟨hc, hb⟩ := hphysical d M F hF
    have hm (t : ℝ) (ht : t ∈ Set.Icc 0 H) (x : Space) :
        AEStronglyMeasurable (fun p : Space => physicalSpatialDerivative d F t x p) := by
      have hmap : Continuous (fun p : Space => (t, (x, p))) := by fun_prop
      have hc' := hc.comp hmap.continuousOn (show Set.MapsTo (fun p : Space => (t, (x, p))) Set.univ (phaseSlab H) from fun _ _ => ht)
      exact (continuousOn_univ.mp hc').aestronglyMeasurable
    constructor
    · apply continuousOn_of_dominated (bound := fun p : Space => M * momentumWeight W p)
      · intro q hq
        exact hm q.1 hq q.2
      · intro q hq
        exact Filter.Eventually.of_forall (hb q.1 hq q.2)
      · exact hmom.const_mul M
      · apply Filter.Eventually.of_forall
        intro p
        have hmap : Continuous (fun q : ℝ × Space => (q.1, (q.2, p))) := by fun_prop
        exact hc.comp hmap.continuousOn (fun _ hq => hq)
    · intro t ht x
      have hh := norm_integral_le_of_norm_le (f := fun p : Space => physicalSpatialDerivative d F t x p)
        (hmom.const_mul M) (Filter.Eventually.of_forall (hb t ht x))
      simpa only [integral_const_mul] using hh
  have hvaluebound : ∃ Cd : ℝ, 0 < Cd ∧ ∀ (d : Dynamics) (M : ℝ) (F : Distribution),
      FixedDensityControl W H M F → ∀ t ∈ Set.Icc 0 H, ∀ x : Space,
      |density (physicalPull d F) t x| ≤ Cd * M * bracket x ^ (-densityExponent W) := by
    obtain ⟨Cd, hCd, hmajorant⟩ := transported_density_majorant W H hH
    refine ⟨Cd, hCd, ?_⟩
    intro d M F hF t ht x
    let τ : ℝ := match d with
      | .relativistic => 0
      | .nonrelativistic => t
    have hτ : τ ∈ Set.Icc 0 H := by
      cases d <;> simp only [τ]
      · exact ⟨le_rfl, hH⟩
      · exact ht
    have hgm : Measurable (fun z : Phase => physicalPull d F t z) := by
      have hf := (hF.c1 t ht).continuous
      cases d <;> dsimp [physicalPull] <;> fun_prop
    have henv : ∀ z : Phase, |physicalPull d F t z| ≤ M * transportedWeight W d τ z := by
      intro z
      cases d with
      | relativistic =>
        simpa only [physicalPull, τ, transportedWeight, zero_smul, sub_zero,
          F05WeightLogDisplacement.phaseWeight] using
          (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (F t) z))).trans (hF.bound t ht z)
      | nonrelativistic =>
        simpa only [physicalPull, τ, transportedWeight, velocity,
          F05WeightLogDisplacement.phaseWeight] using
          (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (F t) (z.1 - t • z.2, z.2)))).trans
            (hF.bound t ht (z.1 - t • z.2, z.2))
    have hh := (hmajorant d τ hτ (fun z : Phase => physicalPull d F t z) M hgm hF.mass_nonneg henv x).2
    simpa only [density] using hh
  obtain ⟨Cd, hCd, hvalue⟩ := hvaluebound
  let I : ℝ := ∫ p : Space, momentumWeight W p
  let C : ℝ := Cd + |I| + 1
  have hC : 0 < C := by dsimp [C]; linarith [abs_nonneg I]
  have hCdC : Cd ≤ C := by dsimp [C]; linarith [abs_nonneg I]
  have hIC : I ≤ C := by dsimp [C]; linarith [le_abs_self I]
  refine ⟨C, hC, ?_⟩
  intro d M F hF
  have hs := density_spatial_regular W H M hH d F hF
  obtain ⟨hc, hb⟩ := hgradInt d M F hF
  refine ⟨hlocal d M F hF, ?_, ?_⟩
  · apply hc.congr
    intro q hq
    exact (hs q.1 hq).2 q.2 |>.2.2.2
  · intro t ht x
    constructor
    · rw [((hs t ht).2 x).2.2.2]
      calc
        _ ≤ M * I := hb t ht x
        _ ≤ M * C := mul_le_mul_of_nonneg_left hIC hF.mass_nonneg
        _ = C * M := mul_comm _ _
    · exact (hvalue d M F hF t ht x).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCdC hF.mass_nonneg)
          (Real.rpow_nonneg (show 0 ≤ bracket x by unfold bracket; exact Real.sqrt_nonneg _) _))

end HFM.F05

end replay_55

section replay_56
-- MODULE F05FieldParameterRegular


open MeasureTheory Filter
open scoped Topology
namespace HFM.F05
open F03Field

/-- Signed density-family data needed for parameterized Coulomb regularity.
The derivative assumptions concern the density, never the resulting field. -/
structure DensityFamilyControl (W : Weights) (H M G : ℝ)
    (ρ : ℝ → Space → ℝ) : Prop where
  density_control : ∀ t ∈ Set.Icc 0 H, F03Field.DensityControl W M (ρ t)
  continuous : ContinuousOn (fun q : ℝ × Space => ρ q.1 q.2) (slab H)
  derivative_continuous :
    ContinuousOn (fun q : ℝ × Space => fderiv ℝ (ρ q.1) q.2) (slab H)
  gradient_bound : ∀ t ∈ Set.Icc 0 H, ∀ x : Space, ‖fderiv ℝ (ρ t) x‖ ≤ G

/-- Uniform prescribed-slab regularity of the actual signed Coulomb field.
The weights may be the slower auxiliary weights supplied by the density bridge.
No time differentiation, finite mass, or field-gradient continuity is assumed. -/
theorem field_parameter_regular (W : Weights) (H M G : ℝ)
    (hH : 0 ≤ H) (hM : 0 ≤ M) (hG : 0 ≤ G) :
    ∃ B L : NNReal, ∀ ρ : ℝ → Space → ℝ,
      DensityFamilyControl W H M G ρ →
      F04PhaseClamp.PrescribedSlab H (fun t => F03Field.field (ρ t)) B L ∧
      ∀ t ∈ Set.Icc 0 H,
        ContDiff ℝ 1 (F03Field.field (ρ t)) ∧
        ∀ x : Space, Integrable (fun y : Space => ρ t y • coulomb (x - y)) := by
  obtain ⟨A, hA, hlog⟩ := F03Field.field_gradient_log_bound W M hM
  let D : ℝ := 8 * Real.pi * ∫ r in Set.Ici (0 : ℝ), spatialProfile W r
  let B : NNReal := ⟨M * |D|, mul_nonneg hM (abs_nonneg D)⟩
  let L : NNReal := ⟨A * (1 + Real.log (1 + G)), by
    apply mul_nonneg hA.le
    linarith [Real.log_nonneg (show 1 ≤ 1 + G by linarith)]⟩
  refine ⟨B, L, ?_⟩
  intro ρ hρ
  have hspatial (t : ℝ) (ht : t ∈ Set.Icc 0 H) :
      ContDiff ℝ 1 (F03Field.field (ρ t)) :=
    (F03Field.field_principal_value W M (ρ t) (hρ.density_control t ht)).1
  have hbr1 (x : Space) : 1 ≤ bracket x := by
    unfold bracket
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])
  have hbrpos (x : Space) : 0 < bracket x := lt_of_lt_of_le zero_lt_one (hbr1 x)
  have hbrnorm (x : Space) : ‖x‖ ≤ bracket x := by
    unfold bracket
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])
  have hwle (x : Space) : spatialWeight W x ≤ bracket x ^ (-W.a) := by
    have hl : 1 ≤ logWeight (bracket x) := by
      unfold logWeight
      linarith [Real.log_nonneg (hbr1 x)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (hbrpos x).le _)
      (Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr W.sigma_nonneg))
  have hw1 (x : Space) : spatialWeight W x ≤ 1 :=
    (hwle x).trans (Real.rpow_le_one_of_one_le_of_nonpos (hbr1 x) (by linarith [W.a_gt]))
  have hshift (R : ℝ) (hR : 0 ≤ R) (x : Space) (hx : ‖x‖ ≤ R) (z : Space) :
      spatialWeight W (x-z) ≤ (R+2)^W.a * bracket z ^ (-W.a) := by
    have hRp : 0 < R+2 := by linarith
    have hgeom : bracket z ≤ (R+2) * bracket (x-z) := by
      have hb := sqrt_one_add_norm_sq_le z
      have hn := norm_sub_le_norm_sub_add_norm_sub (0 : Space) x z
      simp only [zero_sub, norm_neg] at hn
      have h1 := hbr1 (x-z)
      have h2 := hbrnorm (x-z)
      change bracket z ≤ _ at hb
      nlinarith only [hb, hn, hx, h1, h2, mul_nonneg (show 0 ≤ R+1 by linarith) (show 0 ≤ bracket (x-z)-1 by linarith)]
    have hdiv : bracket z / (R+2) ≤ bracket (x-z) := by
      apply (div_le_iff₀ hRp).mpr
      nlinarith only [hgeom]
    calc
      _ ≤ bracket (x-z)^(-W.a) := hwle _
      _ ≤ (bracket z / (R+2))^(-W.a) :=
        Real.rpow_le_rpow_of_nonpos (div_pos (hbrpos z) hRp) hdiv (by linarith [W.a_gt])
      _ = _ := by
        rw [Real.div_rpow (hbrpos z).le hRp.le, Real.rpow_neg hRp.le, div_inv_eq_mul]
        ring
  have hkinv (z : Space) (hz : 1 ≤ ‖z‖) (k : ℕ) :
      (‖z‖ ^ k)⁻¹ ≤ (2 : ℝ)^k * (bracket z ^ k)⁻¹ := by
    have hn : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz
    have hb : bracket z ≤ 2 * ‖z‖ := by
      have hh := sqrt_one_add_norm_sq_le z
      change bracket z ≤ _ at hh
      linarith only [hh, hz]
    have hp := pow_le_pow_left₀ (hbrpos z).le hb k
    rw [mul_pow] at hp
    have hh : 1 / ‖z‖^k ≤ (2:ℝ)^k / bracket z^k := by
      apply (div_le_div_iff₀ (pow_pos hn k) (pow_pos (hbrpos z) k)).mpr
      simpa using hp
    simpa only [div_eq_mul_inv, one_mul] using hh
  have hKmeas : Measurable coulomb := by unfold coulomb; fun_prop
  have hrhoM (t : ℝ) (ht : t ∈ Set.Icc 0 H) (y : Space) : |ρ t y| ≤ M := by
    exact ((hρ.density_control t ht).envelope y).trans (by nlinarith only [mul_le_mul_of_nonneg_left (hw1 y) hM])
  have hnearKernel : IntegrableOn (fun z : Space => (‖z‖ ^ 2)⁻¹) (Metric.ball 0 1) := by
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2)
      (by simp [Space]) (by norm_num [Space]) ?_ (by fun_prop)
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
      one_mul, Real.rpow_neg (norm_nonneg _), Real.rpow_two]
  have hparameter (z : Space) : ContinuousOn (fun q : ℝ × Space => ρ q.1 (q.2-z)) (slab H) := by
    have hc : Continuous (fun q : ℝ × Space => (q.1, q.2-z)) := by fun_prop
    exact hρ.continuous.comp hc.continuousOn (fun _ hq => hq)
  have hfieldcont : ContinuousOn (fun q : ℝ × Space => F03Field.field (ρ q.1) q.2) (slab H) := by
    let N : Set Space := Metric.ball 0 1
    let O : Set Space := {z | 1 ≤ ‖z‖}
    have hO : MeasurableSet O := (isClosed_le continuous_const continuous_norm).measurableSet
    have hn : ContinuousOn (fun q : ℝ × Space => ∫ z in N, ρ q.1 (q.2-z) • coulomb z) (slab H) := by
      apply continuousOn_of_dominated (bound := fun z : Space => M * (‖z‖^2)⁻¹)
      · intro q hq
        exact (((hρ.density_control q.1 hq).c1.continuous.comp (continuous_const.sub continuous_id)).measurable.smul hKmeas).aestronglyMeasurable
      · intro q hq
        filter_upwards [] with z
        rw [norm_smul, Real.norm_eq_abs, F03Kernel.norm_coulomb]
        exact mul_le_mul_of_nonneg_right (hrhoM q.1 hq (q.2-z)) (inv_nonneg.mpr (sq_nonneg _))
      · exact hnearKernel.const_mul M
      · exact Filter.Eventually.of_forall (fun z => (hparameter z).smul continuousOn_const)
    have hrepr (q : ℝ × Space) (hq : q ∈ slab H) :
        F03Field.field (ρ q.1) q.2 = (∫ z in N, ρ q.1 (q.2-z) • coulomb z) +
          (∫ z in O, ρ q.1 (q.2-z) • coulomb z) := by
      have hi := (F03Field.field_absolute_convergence W M (ρ q.1) (hρ.density_control q.1 hq) q.2).comp_sub_left q.2
      simp only [sub_sub_cancel] at hi
      have he : F03Field.field (ρ q.1) q.2 = ∫ z : Space, ρ q.1 (q.2-z) • coulomb z := by
        simpa only [F03Field.field, sub_sub_cancel] using
          (integral_sub_left_eq_self (fun y : Space => ρ q.1 y • coulomb (q.2-y)) volume q.2).symm
      have heO : O = Nᶜ := by
        ext z
        simp only [O, N, Set.mem_ofPred_eq, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
      rw [he, heO]
      exact (integral_add_compl (show MeasurableSet N from measurableSet_ball) hi).symm
    intro q₀ hq₀
    let R : ℝ := ‖q₀.2‖ + 1
    have hR : 0 ≤ R := by dsimp [R]; positivity
    let S : Set (ℝ × Space) := slab H ∩ {q | ‖q.2‖ < R}
    have hs : S ∈ 𝓝[slab H] q₀ := by
      have hh : {q : ℝ × Space | ‖q.2‖ < R} ∈ 𝓝 q₀ :=
        (isOpen_lt continuous_snd.norm continuous_const).mem_nhds (by dsimp [R]; linarith)
      exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hh)
    have hqS : q₀ ∈ S := ⟨hq₀, by dsimp [R]; linarith⟩
    have hpow : Integrable (fun z : Space => bracket z ^ (-(W.a+2))) := by
      have hd : (Module.finrank ℝ Space : ℝ) < W.a+2 := by simpa [Space] using (show 3 < W.a+2 by linarith [W.a_gt])
      convert integrable_rpow_neg_one_add_norm_sq (μ := volume) hd using 1
      funext z
      exact (Real.rpow_div_two_eq_sqrt (-(W.a+2)) (by positivity)).symm
    have ho : ContinuousOn (fun q : ℝ × Space => ∫ z in O, ρ q.1 (q.2-z) • coulomb z) S := by
      apply continuousOn_of_dominated (bound := fun z : Space => (4*M*(R+2)^W.a) * bracket z^(-(W.a+2)))
      · intro q hq
        exact (((hρ.density_control q.1 hq.1).c1.continuous.comp (continuous_const.sub continuous_id)).measurable.smul hKmeas).aestronglyMeasurable
      · intro q hq
        filter_upwards [ae_restrict_mem hO] with z hz
        rw [norm_smul, Real.norm_eq_abs, F03Kernel.norm_coulomb]
        have henv := ((hρ.density_control q.1 hq.1).envelope (q.2-z)).trans
          (mul_le_mul_of_nonneg_left (hshift R hR q.2 hq.2.le z) hM)
        calc
          _ ≤ (M*((R+2)^W.a * bracket z^(-W.a))) * (4*(bracket z^2)⁻¹) :=
            mul_le_mul henv (by simpa only [show (2:ℝ)^2 = 4 by norm_num] using hkinv z hz 2) (inv_nonneg.mpr (sq_nonneg _))
              (mul_nonneg hM (mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ R+2) _) (Real.rpow_nonneg (hbrpos z).le _)))
          _ = _ := by
            rw [show -(W.a+2) = -W.a + -(2:ℝ) by ring, Real.rpow_add (hbrpos z), Real.rpow_neg (hbrpos z).le (2:ℝ), Real.rpow_two]
            ring
      · exact (hpow.const_mul (4*M*(R+2)^W.a)).integrableOn
      · exact Filter.Eventually.of_forall (fun z => ((hparameter z).mono (Set.inter_subset_left)).smul continuousOn_const)
    have hc := (hn.mono Set.inter_subset_left).add ho
    have hcf : ContinuousOn (fun q : ℝ × Space => F03Field.field (ρ q.1) q.2) S := by
      apply hc.congr
      intro q hq
      exact hrepr q hq.1
    exact (hcf q₀ hqS).mono_of_mem_nhdsWithin hs
  have hDKmeas : Measurable F03Kernel.coulombDerivative := by
    have hk : Continuous (fun z : Space => InnerProductSpace.rankOne ℝ z z) := by
      simp_rw [InnerProductSpace.rankOne_def]
      exact (ContinuousLinearMap.smulRightL ℝ Space Space).continuous₂.comp₂
        (innerSL ℝ).continuous continuous_id
    unfold F03Kernel.coulombDerivative
    exact ((measurable_norm.pow_const 3).inv.smul measurable_const).sub
      ((measurable_const.mul (measurable_norm.pow_const 5).inv).smul hk.measurable)
  have hnearBound (t : ℝ) (ht : t ∈ Set.Icc 0 H) (x z : Space) :
      ‖(ρ t (x-z)-ρ t x) • F03Kernel.coulombDerivative z‖ ≤ (4*G) * (‖z‖^2)⁻¹ := by
    by_cases hz : z = 0
    · simp [hz]
      apply ContinuousLinearMap.ext
      intro v
      change (0 : ℝ) • (F03Kernel.coulombDerivative 0 v) = 0
      exact zero_smul ℝ _
    have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hdif : |ρ t (x-z)-ρ t x| ≤ G * ‖z‖ := by
      have h := (convex_univ : Convex ℝ (Set.univ : Set Space)).norm_image_sub_le_of_norm_fderiv_le
        (fun y _ => (hρ.density_control t ht).c1.differentiable (by norm_num) y)
        (fun y _ => hρ.gradient_bound t ht y) (Set.mem_univ x) (Set.mem_univ (x-z))
      simpa only [Real.norm_eq_abs, sub_sub_cancel_left, norm_neg] using h
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ (G*‖z‖) * (4*(‖z‖^3)⁻¹) := mul_le_mul hdif
        (F03Kernel.norm_coulombDerivative_le z hz) (norm_nonneg _)
        (mul_nonneg hG (norm_nonneg _))
      _ = _ := by field_simp
  have hnearIntegrable (t : ℝ) (ht : t ∈ Set.Icc 0 H) (x : Space) :
      IntegrableOn (fun z : Space => (ρ t (x-z)-ρ t x) • F03Kernel.coulombDerivative z) {z | ‖z‖ < 1} := by
    have hN : {z : Space | ‖z‖ < 1} = Metric.ball 0 1 := by ext z; simp [Metric.mem_ball, dist_zero_right]
    rw [hN]
    apply (hnearKernel.const_mul (4*G)).mono'
    · exact ((((hρ.density_control t ht).c1.continuous.comp (continuous_const.sub continuous_id)).measurable.sub measurable_const).smul hDKmeas).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (hnearBound t ht x)
  have hgradrepr (t : ℝ) (ht : t ∈ Set.Icc 0 H) (x : Space) :
      fderiv ℝ (F03Field.field (ρ t)) x =
        (∫ z : Space in {z | ‖z‖ < 1}, (ρ t (x-z)-ρ t x) • F03Kernel.coulombDerivative z) +
        (∫ z : Space in {z | 1 ≤ ‖z‖}, ρ t (x-z) • F03Kernel.coulombDerivative z) +
        ((4*Real.pi/3)*ρ t x) • ContinuousLinearMap.id ℝ Space := by
    let τ : Space → ℝ := fun z => ρ t (x-z)
    let N : Set Space := {z | ‖z‖ < 1}
    let O : Set Space := {z | 1 ≤ ‖z‖}
    let T : ℝ → Set Space := fun δ => {z | δ < ‖z‖}
    let A : ℝ → Set Space := fun δ => {z : Space | δ < ‖z‖ ∧ ‖z‖ < 1}
    have hpv := F03Field.field_principal_value W M (ρ t) (hρ.density_control t ht)
    have hn : IntegrableOn (renormalizedTestKernel τ) N := by
      change IntegrableOn (fun z => (ρ t (x-z)-ρ t (x-0)) • F03Kernel.coulombDerivative z) N
      simpa only [N, sub_zero] using hnearIntegrable t ht x
    have ho : IntegrableOn (fun z => τ z • F03Kernel.coulombDerivative z) O :=
      (hpv.2.1 x (1/2) (by norm_num)).mono_set (fun z hz => by change (1:ℝ)/2 < ‖z‖; exact lt_of_lt_of_le (by norm_num) hz)
    have hO : MeasurableSet O := (isClosed_le continuous_const continuous_norm).measurableSet
    have hT (δ : ℝ) : MeasurableSet (T δ) := (isOpen_lt continuous_const continuous_norm).measurableSet
    have hAi (δ : ℝ) : IntegrableOn (renormalizedTestKernel τ) (A δ) :=
      hn.mono_set (fun _ h => h.2)
    have hid (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
        truncatedGradient (ρ t) δ x =
          (∫ z in A δ, renormalizedTestKernel τ z) +
          (∫ z in O, τ z • F03Kernel.coulombDerivative z) := by
      have hcan := kernel_annulus_cancellation δ 1 hδ hδ1
      have ha : IntegrableOn (fun z => τ z • F03Kernel.coulombDerivative z) (A δ) := by
        apply ((hAi δ).add (hcan.1.smul (τ 0))).congr
        filter_upwards [] with z
        simp only [Pi.add_apply, Pi.smul_apply, renormalizedTestKernel]
        apply ContinuousLinearMap.ext
        intro v
        change (τ z - τ 0) • (F03Kernel.coulombDerivative z v) +
          τ 0 • (F03Kernel.coulombDerivative z v) = τ z • (F03Kernel.coulombDerivative z v)
        module
      have he : (∫ z in A δ, τ z • F03Kernel.coulombDerivative z) =
          ∫ z in A δ, renormalizedTestKernel τ z := by
        calc
          _ = ∫ z in A δ, renormalizedTestKernel τ z + τ 0 • F03Kernel.coulombDerivative z := by
            apply integral_congr_ae
            filter_upwards [] with z
            rw [renormalizedTestKernel]
            apply ContinuousLinearMap.ext
            intro v
            change τ z • (F03Kernel.coulombDerivative z v) =
              (τ z - τ 0) • (F03Kernel.coulombDerivative z v) + τ 0 • (F03Kernel.coulombDerivative z v)
            module
          _ = _ := by
            rw [integral_add (f := renormalizedTestKernel τ) (g := fun z => τ 0 • F03Kernel.coulombDerivative z) (hAi δ) (hcan.1.smul (τ 0)), integral_smul, hcan.2]
            simp
      have heT : T δ = A δ ∪ O := by
        ext z
        dsimp [T, A, O]
        constructor
        · intro hz
          by_cases hz1 : ‖z‖ < 1
          · exact Or.inl ⟨hz, hz1⟩
          · exact Or.inr (le_of_not_gt hz1)
        · rintro (h | h)
          · exact h.1
          · exact hδ1.trans_le h
      have hdis : Disjoint (A δ) O := by
        apply Set.disjoint_left.mpr
        intro z hz hzO
        exact (not_lt_of_ge hzO) hz.2
      change (∫ z in T δ, τ z • F03Kernel.coulombDerivative z) = _
      rw [heT, setIntegral_union hdis hO ha ho, he]
    have hnear : Tendsto (fun δ : ℝ => ∫ z in A δ, renormalizedTestKernel τ z)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (∫ z in N, renormalizedTestKernel τ z)) := by
      have hh := tendsto_integral_filter_of_dominated_convergence
        (l := nhdsWithin 0 (Set.Ioi 0)) (μ := volume.restrict N) (fun z => ‖renormalizedTestKernel τ z‖)
        (F := fun δ : ℝ => (T δ).indicator (renormalizedTestKernel τ))
        (f := renormalizedTestKernel τ)
        (Filter.Eventually.of_forall (fun δ => hn.aestronglyMeasurable.indicator (hT δ)))
        (Filter.Eventually.of_forall (fun δ => Filter.Eventually.of_forall (fun z =>
          norm_indicator_le_norm_self _ _))) hn.norm
        (by
          filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : Space))] with z hz
          have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
          apply tendsto_const_nhds.congr'
          filter_upwards [(eventually_lt_nhds hp).filter_mono nhdsWithin_le_nhds] with δ hδ
          rw [Set.indicator_of_mem (show z ∈ T δ from hδ)])
      have he (δ : ℝ) : N ∩ T δ = A δ := by
        ext z
        exact and_comm
      simp_rw [setIntegral_indicator (hT _), he] at hh
      exact hh
    have hlim : Tendsto (fun δ : ℝ => truncatedGradient (ρ t) δ x + localTerm (ρ t) x)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((∫ z in N, renormalizedTestKernel τ z) +
          (∫ z in O, τ z • F03Kernel.coulombDerivative z) +
          ((4*Real.pi/3)*ρ t x) • ContinuousLinearMap.id ℝ Space)) := by
      apply ((hnear.add_const (∫ z in O, τ z • F03Kernel.coulombDerivative z)).add_const
        (((4*Real.pi/3)*ρ t x) • ContinuousLinearMap.id ℝ Space)).congr'
      filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with δ hδ hδ1
      rw [hid δ hδ hδ1]
      rfl
    simpa only [N, O, τ, renormalizedTestKernel, sub_zero] using tendsto_nhds_unique (hpv.2.2 x) hlim
  have hgradcont : ContinuousOn (fun q : ℝ × Space => fderiv ℝ (F03Field.field (ρ q.1)) q.2) (slab H) := by
    let N : Set Space := {z | ‖z‖ < 1}
    let O : Set Space := {z | 1 ≤ ‖z‖}
    have hO : MeasurableSet O := (isClosed_le continuous_const continuous_norm).measurableSet
    have hn : ContinuousOn (fun q : ℝ × Space => ∫ z in N,
        (ρ q.1 (q.2-z)-ρ q.1 q.2) • F03Kernel.coulombDerivative z) (slab H) := by
      apply continuousOn_of_dominated (bound := fun z : Space => (4*G) * (‖z‖^2)⁻¹)
      · intro q hq
        exact ((((hρ.density_control q.1 hq).c1.continuous.comp (continuous_const.sub continuous_id)).measurable.sub measurable_const).smul hDKmeas).aestronglyMeasurable
      · intro q hq
        exact Filter.Eventually.of_forall (hnearBound q.1 hq q.2)
      · have hN : N = Metric.ball 0 1 := by ext z; simp [N, Metric.mem_ball, dist_zero_right]
        rw [hN]
        exact hnearKernel.const_mul (4*G)
      · exact Filter.Eventually.of_forall (fun z => ((hparameter z).sub hρ.continuous).smul continuousOn_const)
    have hl : ContinuousOn (fun q : ℝ × Space => ((4*Real.pi/3)*ρ q.1 q.2) •
        ContinuousLinearMap.id ℝ Space) (slab H) :=
      (continuousOn_const.mul hρ.continuous).smul continuousOn_const
    intro q₀ hq₀
    let R : ℝ := ‖q₀.2‖ + 1
    have hR : 0 ≤ R := by dsimp [R]; positivity
    let S : Set (ℝ × Space) := slab H ∩ {q | ‖q.2‖ < R}
    have hs : S ∈ 𝓝[slab H] q₀ := by
      have hh : {q : ℝ × Space | ‖q.2‖ < R} ∈ 𝓝 q₀ :=
        (isOpen_lt continuous_snd.norm continuous_const).mem_nhds (by dsimp [R]; linarith)
      exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hh)
    have hqS : q₀ ∈ S := ⟨hq₀, by dsimp [R]; linarith⟩
    have hpow : Integrable (fun z : Space => bracket z ^ (-(W.a+3))) := by
      have hd : (Module.finrank ℝ Space : ℝ) < W.a+3 := by simpa [Space] using (show 3 < W.a+3 by linarith [W.a_gt])
      convert integrable_rpow_neg_one_add_norm_sq (μ := volume) hd using 1
      funext z
      exact (Real.rpow_div_two_eq_sqrt (-(W.a+3)) (by positivity)).symm
    have ho : ContinuousOn (fun q : ℝ × Space => ∫ z in O, ρ q.1 (q.2-z) • F03Kernel.coulombDerivative z) S := by
      apply continuousOn_of_dominated (bound := fun z : Space => (32*M*(R+2)^W.a) * bracket z^(-(W.a+3)))
      · intro q hq
        exact (((hρ.density_control q.1 hq.1).c1.continuous.comp (continuous_const.sub continuous_id)).measurable.smul hDKmeas).aestronglyMeasurable
      · intro q hq
        filter_upwards [ae_restrict_mem hO] with z hz
        have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hz)
        have hdk : ‖F03Kernel.coulombDerivative z‖ ≤ 32*(bracket z^3)⁻¹ := by
          calc
            _ ≤ 4*(‖z‖^3)⁻¹ := F03Kernel.norm_coulombDerivative_le z hz0
            _ ≤ 4*(8*(bracket z^3)⁻¹) := mul_le_mul_of_nonneg_left
              (by simpa only [show (2:ℝ)^3 = 8 by norm_num] using hkinv z hz 3) (by norm_num)
            _ = _ := by ring
        rw [norm_smul, Real.norm_eq_abs]
        have henv := ((hρ.density_control q.1 hq.1).envelope (q.2-z)).trans
          (mul_le_mul_of_nonneg_left (hshift R hR q.2 hq.2.le z) hM)
        calc
          _ ≤ (M*((R+2)^W.a * bracket z^(-W.a))) * (32*(bracket z^3)⁻¹) :=
            mul_le_mul henv hdk (norm_nonneg _)
              (mul_nonneg hM (mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ R+2) _) (Real.rpow_nonneg (hbrpos z).le _)))
          _ = _ := by
            rw [show -(W.a+3) = -W.a + -(3:ℝ) by ring, Real.rpow_add (hbrpos z), Real.rpow_neg (hbrpos z).le (3:ℝ)]
            rw [Real.rpow_ofNat]
            ring
      · exact (hpow.const_mul (32*M*(R+2)^W.a)).integrableOn
      · exact Filter.Eventually.of_forall (fun z => ((hparameter z).mono (Set.inter_subset_left)).smul continuousOn_const)
    have hc := ((hn.mono Set.inter_subset_left).add ho).add (hl.mono Set.inter_subset_left)
    have hcf : ContinuousOn (fun q : ℝ × Space => fderiv ℝ (F03Field.field (ρ q.1)) q.2) S := by
      apply hc.congr
      intro q hq
      exact hgradrepr q.1 hq.1 q.2
    exact (hcf q₀ hqS).mono_of_mem_nhdsWithin hs
  have hfieldbound (t : ℝ) (ht : t ∈ Set.Icc 0 H) (x : Space) :
      ‖F03Field.field (ρ t) x‖ ≤ (B : ℝ) := by
    have hi := (spatialWeight_coulomb_majorant W x).1.const_mul M
    have hh := norm_integral_le_of_norm_le (f := fun y : Space => ρ t y • coulomb (x-y)) hi
      (Filter.Eventually.of_forall (fun y => by
        rw [norm_smul, Real.norm_eq_abs, F03Kernel.norm_coulomb]
        have hh := mul_le_mul_of_nonneg_right ((hρ.density_control t ht).envelope y)
          (inv_nonneg.mpr (sq_nonneg ‖x-y‖))
        simpa only [div_eq_mul_inv, mul_assoc] using hh))
    change ‖∫ y : Space, ρ t y • coulomb (x-y)‖ ≤ _
    rw [integral_const_mul] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left (spatialWeight_coulomb_majorant W x).2 hM).trans
      (mul_le_mul_of_nonneg_left (le_abs_self D) hM))
  have hgradbound (t : ℝ) (ht : t ∈ Set.Icc 0 H) (x : Space) :
      ‖fderiv ℝ (F03Field.field (ρ t)) x‖ ≤ (L : ℝ) := by
    have hc := hρ.density_control t ht
    have hgn : F03Field.gradientNorm (ρ t) ≤ G := csSup_le (Set.range_nonempty _)
      (by rintro _ ⟨y, rfl⟩; exact hρ.gradient_bound t ht y)
    have hgn0 : 0 ≤ F03Field.gradientNorm (ρ t) :=
      (norm_nonneg (fderiv ℝ (ρ t) 0)).trans (le_csSup hc.gradient_bounded ⟨0, rfl⟩)
    have hl := Real.log_le_log (show 0 < 1 + F03Field.gradientNorm (ρ t) by linarith)
      (show 1 + F03Field.gradientNorm (ρ t) ≤ 1 + G by linarith)
    exact (hlog (ρ t) hc x).trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) hl) hA.le)
  exact ⟨⟨hH, hfieldcont, fun t ht => (hspatial t ht).differentiable (by norm_num),
      hgradcont, hfieldbound, hgradbound⟩,
    fun t ht => ⟨hspatial t ht, F03Field.field_absolute_convergence W M (ρ t) (hρ.density_control t ht)⟩⟩

end HFM.F05

end replay_56

section replay_57
-- MODULE F05SelfFieldPrescribed


open MeasureTheory
namespace HFM.F05

theorem fixed_density_self_field_prescribed (W : Weights) (H M : ℝ)
    (hH : 0 ≤ H) (hM : 0 ≤ M) :
    ∃ B L : NNReal, ∀ (d : Dynamics) (F : Distribution),
      FixedDensityControl W H M F →
      F04PhaseClamp.PrescribedSlab H (electricField (physicalPull d F)) B L ∧
      ∀ t ∈ Set.Icc 0 H,
        ContDiff ℝ 1 (electricField (physicalPull d F) t) ∧
        ∀ x : Space, Integrable (fun y : Space =>
          density (physicalPull d F) t y • coulomb (x - y)) := by
  obtain ⟨C, hC, hbound⟩ := density_parameter_continuity_bound W H hH
  have hα : 1 < densityExponent W := by
    have hmin : 1 < min W.a 3 := lt_min W.a_gt (by norm_num)
    dsimp [densityExponent]
    linarith
  let A : Weights := ⟨densityExponent W, W.b, 0, hα, W.b_gt, le_rfl⟩
  have hCM : 0 ≤ C * M := mul_nonneg hC.le hM
  have hfamily (d : Dynamics) (F : Distribution) (hF : FixedDensityControl W H M F) :
      DensityFamilyControl A H (C*M) (C*M) (density (physicalPull d F)) := by
    have hb := hbound d M F hF
    refine ⟨?_, hb.1, hb.2.1, ?_⟩
    · intro t ht
      refine ⟨hCM, (density_spatial_regular W H M hH d F hF t ht).1, ?_, ?_⟩
      · intro x
        simpa [spatialWeight, A] using (hb.2.2 t ht x).2
      · refine ⟨C*M, ?_⟩
        rintro y ⟨x, rfl⟩
        exact (hb.2.2 t ht x).1
    · intro t ht x
      exact (hb.2.2 t ht x).1
  obtain ⟨B, L, hfield⟩ := field_parameter_regular A H (C*M) (C*M) hH hCM hCM
  refine ⟨B, L, ?_⟩
  intro d F hF
  exact hfield (density (physicalPull d F)) (hfamily d F hF)

end HFM.F05

end replay_57

section replay_58
-- MODULE F05ActualGradientDifference


open MeasureTheory
namespace HFM.F05

theorem actual_field_gradient_difference_bound (W : Weights) (H M : ℝ)
    (hH : 0 ≤ H) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : Dynamics) (δ : ℝ), δ ∈ Set.Icc 0 H →
      ∀ F G : Distribution, FixedDensityControl W δ M F →
        FixedDensityControl W δ M G →
        ∀ D : ℝ, Dist0 W δ F G D →
        (∀ t ∈ Set.Icc 0 δ,
          ContDiff ℝ 1 (electricField (physicalPull d F) t) ∧
          ContDiff ℝ 1 (electricField (physicalPull d G) t) ∧
          ∀ x : Space,
            Integrable (fun p : Space => physicalPull d F t (x, p)) ∧
            Integrable (fun p : Space => physicalPull d G t (x, p)) ∧
            Integrable (fun y : Space => density (physicalPull d F) t y • coulomb (x - y)) ∧
            Integrable (fun y : Space => density (physicalPull d G) t y • coulomb (x - y))) ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t ∈ Set.Icc 0 δ, ∀ x : Space,
          ‖fderiv ℝ (electricField (physicalPull d F) t) x -
            fderiv ℝ (electricField (physicalPull d G) t) x‖ ≤
              C * (ε + (1 + |Real.log ε|) * D) := by
  obtain ⟨Cs, hCs, hs⟩ := density_parameter_continuity_bound W H hH
  obtain ⟨Cd, hCd, hd⟩ := transported_density_majorant W H hH
  have hα : 1 < densityExponent W := by
    have := lt_min W.a_gt (show (1:ℝ) < 3 by norm_num)
    dsimp [densityExponent]; linarith
  let A : Weights := ⟨densityExponent W, W.b, 0, hα, W.b_gt, le_rfl⟩
  have hCM : 0 ≤ Cs*M := mul_nonneg hCs.le hM
  have hc (d : Dynamics) (δ : ℝ) (hδ : δ ∈ Set.Icc 0 H)
      (U : Distribution) (hU : FixedDensityControl W δ M U)
      (t : ℝ) (ht : t ∈ Set.Icc 0 δ) :
      F03Field.DensityControl A (Cs*M) (density (physicalPull d U) t) ∧
      F03Field.gradientNorm (density (physicalPull d U) t) ≤ Cs*M := by
    let τ := F04PhaseClamp.clampTime δ
    have hcl := F04PhaseClamp.clampTime_properties δ hδ.1
    let V : Distribution := fun t z => U (τ t) z
    have hV : FixedDensityControl W H M V := by
      refine ⟨hM, ?_, ?_, ?_, ?_⟩
      · intro s _; exact hU.c1 (τ s) (hcl.2.1 s)
      · apply hU.continuous.comp (hcl.1.prodMap continuous_id).continuousOn
        intro q _; exact hcl.2.1 q.1
      · apply hU.derivative_continuous.comp (hcl.1.prodMap continuous_id).continuousOn
        intro q _; exact hcl.2.1 q.1
      · intro s _ z; exact hU.bound (τ s) (hcl.2.1 s) z
    have heq : density (physicalPull d V) t = density (physicalPull d U) t := by
      have hv : V t = U t := by
        funext z; dsimp [V, τ]; rw [hcl.2.2 t ht]
      funext x
      cases d <;> simp [density, physicalPull, hv]
    have hb := (hs d M V hV).2.2 t ⟨ht.1, ht.2.trans hδ.2⟩
    rw [heq] at hb
    have hbound (x : Space) := (hb x).1
    refine ⟨⟨hCM, (density_spatial_regular W δ M hδ.1 d U hU t ht).1, ?_, ?_⟩, ?_⟩
    · intro x
      simpa [spatialWeight, A] using (hb x).2
    · exact ⟨Cs*M, by rintro _ ⟨x,rfl⟩; exact hbound x⟩
    · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨x,rfl⟩; exact hbound x)
  obtain ⟨J, hJ, hj⟩ := F03Field.field_gradient_difference_bound A (Cs*M) hCM
  refine ⟨J*(1+Cd), mul_pos hJ (by linarith), ?_⟩
  intro d δ hδ F G hF hG D hD
  have hsf := density_spatial_regular W δ M hδ.1 d F hF
  have hsg := density_spatial_regular W δ M hδ.1 d G hG
  obtain ⟨B,L,hself⟩ := fixed_density_self_field_prescribed W δ M hδ.1 hM
  have hf := (hself d F hF).2
  have hg := (hself d G hG).2
  refine ⟨?_, ?_⟩
  · intro t ht
    refine ⟨(hf t ht).1, (hg t ht).1, ?_⟩
    intro x
    exact ⟨(hsf t ht).2 x |>.1, (hsg t ht).2 x |>.1,
      (hf t ht).2 x, (hg t ht).2 x⟩
  · intro ε hε hε1 t ht x
    have hdiff (y : Space) :
        |density (physicalPull d F) t y - density (physicalPull d G) t y| ≤
          (Cd*D)*spatialWeight A y := by
      let τ : ℝ := match d with | .relativistic => 0 | .nonrelativistic => t
      have hτ : τ ∈ Set.Icc 0 H := by
        cases d <;> simp only [τ]
        · exact ⟨le_rfl,hH⟩
        · exact ⟨ht.1,ht.2.trans hδ.2⟩
      let g : Phase → ℝ := fun z => physicalPull d F t z - physicalPull d G t z
      have hgm : Measurable g := by
        have hfc := (hF.c1 t ht).continuous
        have hgc := (hG.c1 t ht).continuous
        apply Continuous.measurable
        cases d <;> dsimp [g,physicalPull]
        · exact hfc.sub hgc
        · exact (hfc.comp (by fun_prop)).sub (hgc.comp (by fun_prop))
      have henv (z : Phase) : |g z| ≤ D*transportedWeight W d τ z := by
        cases d
        · simpa [g, physicalPull, τ, transportedWeight, F05WeightLogDisplacement.phaseWeight]
            using hD.2 t ht z
        · simpa [g, physicalPull, τ, transportedWeight, velocity,
            F05WeightLogDisplacement.phaseWeight] using hD.2 t ht (z.1-t • z.2,z.2)
      have hb := (hd d τ hτ g D hgm hD.1 henv y).2
      have heq : density (fun _ => g) τ y =
          density (physicalPull d F) t y - density (physicalPull d G) t y := by
        exact integral_sub ((hsf t ht).2 y).1 ((hsg t ht).2 y).1
      rw [heq] at hb
      simpa [spatialWeight,A,mul_assoc] using hb
    have hfc := hc d δ hδ F hF t ht
    have hgc := hc d δ hδ G hG t ht
    have hb := hj (Cs*M) (Cs*M) _ _ hfc.1 hgc.1 hfc.2 hgc.2
      (Cd*D) (mul_nonneg hCd.le hD.1) hdiff ε hε hε1 x
    change ‖fderiv ℝ (electricField (physicalPull d F) t) x -
      fderiv ℝ (electricField (physicalPull d G) t) x‖ ≤ _ at hb
    apply hb.trans
    have hp : 0 ≤ 1+|Real.log ε| := by positivity
    have h1 : 0 ≤ J*Cd*ε := by positivity
    have h2 : 0 ≤ J*(1+|Real.log ε|)*D := mul_nonneg (mul_nonneg hJ.le hp) hD.1
    nlinarith

end HFM.F05

end replay_58

section replay_59
-- MODULE F05OperatorNorm


namespace HFM.F05

theorem firstOrderSize_operator_equivalent :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Phase → ℝ), ContDiff ℝ 1 g → ∀ z : Phase,
      firstOrderSize g z ≤ C * (|g z| + ‖fderiv ℝ g z‖) ∧
      |g z| + ‖fderiv ℝ g z‖ ≤ C * firstOrderSize g z := by
  classical
  have hb (i : Fin 3) : ‖basis i‖ = 1 := by simp [basis]
  have hbx (i : Fin 3) : ‖((basis i, 0) : Phase)‖ = 1 := by
    simp [Prod.norm_def, hb]
  have hbp (i : Fin 3) : ‖((0, basis i) : Phase)‖ = 1 := by
    simp [Prod.norm_def, hb]
  have hexp (w : Space) : (∑ i : Fin 3, w i • basis i) = w := by
    ext j
    simp [basis, Pi.single_apply]
  have hphase (w : Phase) :
      (∑ i : Fin 3, w.1 i • ((basis i, 0) : Phase)) +
      (∑ i : Fin 3, w.2 i • ((0, basis i) : Phase)) = w := by
    apply Prod.ext
    · simpa only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Prod.fst_zero, smul_zero, Finset.sum_const_zero, add_zero] using hexp w.1
    · simpa only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Prod.snd_zero, smul_zero, Finset.sum_const_zero, zero_add] using hexp w.2
  have hreverse (L : Phase →L[ℝ] ℝ) : ‖L‖ ≤
      (∑ i : Fin 3, |L (basis i, 0)|) + (∑ i : Fin 3, |L (0, basis i)|) := by
    apply L.opNorm_le_bound (by positivity)
    intro w
    have hx (i : Fin 3) : |w.1 i| ≤ ‖w‖ := by
      exact (PiLp.norm_apply_le w.1 i).trans (norm_fst_le w)
    have hp (i : Fin 3) : |w.2 i| ≤ ‖w‖ := by
      exact (PiLp.norm_apply_le w.2 i).trans (norm_snd_le w)
    have hsumx : ‖∑ i : Fin 3, w.1 i * L (basis i, 0)‖ ≤
        (∑ i : Fin 3, |L (basis i, 0)|) * ‖w‖ := by
      calc
        _ ≤ ∑ i : Fin 3, ‖w.1 i * L (basis i, 0)‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin 3, |L (basis i, 0)| * ‖w‖ := by
          apply Finset.sum_le_sum
          intro i hi
          rw [Real.norm_eq_abs, abs_mul]
          nlinarith only [mul_le_mul_of_nonneg_right (hx i) (abs_nonneg (L (basis i, 0)))]
        _ = _ := by rw [Finset.sum_mul]
    have hsump : ‖∑ i : Fin 3, w.2 i * L (0, basis i)‖ ≤
        (∑ i : Fin 3, |L (0, basis i)|) * ‖w‖ := by
      calc
        _ ≤ ∑ i : Fin 3, ‖w.2 i * L (0, basis i)‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin 3, |L (0, basis i)| * ‖w‖ := by
          apply Finset.sum_le_sum
          intro i hi
          rw [Real.norm_eq_abs, abs_mul]
          nlinarith only [mul_le_mul_of_nonneg_right (hp i) (abs_nonneg (L (0, basis i)))]
        _ = _ := by rw [Finset.sum_mul]
    have heq : L w = (∑ i : Fin 3, w.1 i * L (basis i, 0)) +
        (∑ i : Fin 3, w.2 i * L (0, basis i)) := by
      conv_lhs => rw [← hphase w]
      simp only [map_add, map_sum, map_smul, smul_eq_mul]
    rw [heq]
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add hsumx hsump
      _ = _ := by ring
  refine ⟨7, by norm_num, ?_⟩
  intro g _hg z
  have hx (i : Fin 3) : |fderiv ℝ g z (basis i, 0)| ≤ ‖fderiv ℝ g z‖ := by
    simpa only [Real.norm_eq_abs, hbx i, mul_one] using (fderiv ℝ g z).le_opNorm (basis i, 0)
  have hp (i : Fin 3) : |fderiv ℝ g z (0, basis i)| ≤ ‖fderiv ℝ g z‖ := by
    simpa only [Real.norm_eq_abs, hbp i, mul_one] using (fderiv ℝ g z).le_opNorm (0, basis i)
  have hsx := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => hx i)
  have hsp := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => hp i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsx hsp
  norm_num at hsx hsp
  constructor
  · unfold firstOrderSize
    nlinarith [abs_nonneg (g z), norm_nonneg (fderiv ℝ g z)]
  · have hr := hreverse (fderiv ℝ g z)
    unfold firstOrderSize
    have hnon : 0 ≤ (∑ i : Fin 3, |fderiv ℝ g z (basis i, 0)|) +
        (∑ i : Fin 3, |fderiv ℝ g z (0, basis i)|) := by positivity
    nlinarith [abs_nonneg (g z), norm_nonneg (fderiv ℝ g z)]

end HFM.F05

end replay_59

section replay_60
-- MODULE F05ArbitraryIntervalSource


set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HFM.F05

/-- Uniform interval-source bound for arbitrary actual local classical solutions.
The coefficient is fixed on the compact common lifespan before a,b,D. -/
theorem arbitrary_local_interval_source_bound
    (W : Weights) (d : Dynamics) (f₀ : Phase → ℝ)
    (T S : ℝ) (f g : Distribution)
    (hf : Evolution.LocalClassical W d f₀ T f)
    (hg : Evolution.LocalClassical W d f₀ S g)
    (R : ℝ) (hR : R ∈ Evolution.times (min T S)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ a b D : ℝ, 0 ≤ a → a ≤ b → b ≤ R → 0 ≤ D →
      (∀ z : Phase, f a z = g a z) →
      (∀ t ∈ Set.Icc a b, ∀ x : Space,
        ‖electricField f t x - electricField g t x‖ ≤ D) →
      ∀ t ∈ Set.Icc a b, ∀ z : Phase,
        |(match d with
          | .relativistic => f t z
          | .nonrelativistic => f t (z.1 + t • z.2, z.2)) -
         (match d with
          | .relativistic => g t z
          | .nonrelativistic => g t (z.1 + t • z.2, z.2))| ≤
        C * (b - a) * D * F05WeightLogDisplacement.phaseWeight W z := by
  have hR0 : 0 ≤ R := hR.1
  have hRT : R < T := hR.2.trans_le (min_le_left _ _)
  have hRS : R < S := hR.2.trans_le (min_le_right _ _)
  have htT (r : ℝ) (hr : r ∈ Set.Icc 0 R) : r ∈ Evolution.times T := ⟨hr.1, hr.2.trans_lt hRT⟩
  have htS (r : ℝ) (hr : r ∈ Set.Icc 0 R) : r ∈ Evolution.times S := ⟨hr.1, hr.2.trans_lt hRS⟩
  obtain ⟨M,hM,hbound⟩ := hf.weighted R ⟨hR0,hRT⟩
  obtain ⟨Bg,hBg⟩ := hg.field_bounded R ⟨hR0,hRS⟩
  let B : NNReal := ⟨max 0 Bg, le_max_left _ _⟩
  have hE : F04PhaseClamp.PrescribedSlab R (electricField g) B B := by
    refine ⟨hR0, hg.field_continuous R ⟨hR0,hRS⟩, ?_, ?_, ?_, ?_⟩
    · intro r hr; exact hg.field_differentiable r (htS r hr)
    · exact hg.derivative_continuous R ⟨hR0,hRS⟩
    · intro r hr x; exact (hBg r hr x).1.trans (le_max_right _ _)
    · intro r hr x; exact (hBg r hr x).2.trans (le_max_right _ _)
  have hpackage : ∃ C : ℝ, 0 < C ∧ ∀ (d : Dynamics) (E : ℝ → Space → Space) (B L : NNReal),
    F04PhaseClamp.PrescribedSlab R E B L →
    ∃ F : F04Flow.GlobalField Phase,
      (∀ (t : ℝ) (z : Phase), F.toFun t z = clampedFixedField d E R t z) ∧
      (∀ t ∈ Set.Icc 0 R, ∀ z : Phase, F.toFun t z = fixedField d E t z) ∧
      (∀ t : ℝ, ContDiff ℝ 1 (F.toFun t)) ∧
      Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) ∧
      (∀ (t : ℝ) (z : Phase), ‖fderiv ℝ (F.toFun t) z‖ ≤ C * (1 + (L : ℝ))) ∧
      (F.K : ℝ) ≤ C * (1 + (L : ℝ)) ∧
      (∀ (t : ℝ) (z : Phase), ‖F.toFun t z‖ ≤ C * (1 + (B : ℝ))) := by
    let C : ℝ := (1 + R) ^ 2
    have hC : 1 ≤ C := by dsimp [C]; nlinarith
    refine ⟨C, by linarith, ?_⟩
    intro d E B L hE
    have hc := F04PhaseClamp.clampTime_properties R hR0
    have he := F04PhaseClamp.clampedField_properties R E B L hE
    let τ := F04PhaseClamp.clampTime R
    let e := F04PhaseClamp.clampedField E R
    have ht (t : ℝ) : |τ t| ≤ R := by
      rw [abs_of_nonneg (hc.2.1 t).1]
      exact (hc.2.1 t).2
    have hp (f : ℝ → Phase → Phase)
        (hf : Continuous (fun q : ℝ × Phase => f q.1 q.2))
        (hd : ∀ t, Differentiable ℝ (f t))
        (hD : Continuous (fun q : ℝ × Phase => fderiv ℝ (f q.1) q.2))
        (hn : ∀ t z, ‖fderiv ℝ (f t) z‖ ≤ C * (1 + (L : ℝ)))
        (hv : ∀ t z, ‖f t z‖ ≤ C * (1 + (B : ℝ)))
        (heq : ∀ t z, f t z = clampedFixedField d E R t z) :
        ∃ F : F04Flow.GlobalField Phase,
          (∀ t z, F.toFun t z = clampedFixedField d E R t z) ∧
          (∀ t ∈ Set.Icc 0 R, ∀ z, F.toFun t z = fixedField d E t z) ∧
          (∀ t, ContDiff ℝ 1 (F.toFun t)) ∧
          Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) ∧
          (∀ t z, ‖fderiv ℝ (F.toFun t) z‖ ≤ C * (1 + (L : ℝ))) ∧
          (F.K : ℝ) ≤ C * (1 + (L : ℝ)) ∧
          (∀ t z, ‖F.toFun t z‖ ≤ C * (1 + (B : ℝ))) := by
      let K : NNReal := ⟨C * (1 + (L : ℝ)), by positivity⟩
      have hlip (t : ℝ) : LipschitzWith K (f t) := by
        apply lipschitzWith_of_nnnorm_fderiv_le (hd t)
        intro z
        exact_mod_cast hn t z
      refine ⟨⟨f, hf, K, hlip⟩, heq, ?_, ?_, hD, hn, le_rfl, hv⟩
      · intro t htt z
        change f t z = _
        rw [heq, clampedFixedField, hc.2.2 t htt]
      · intro t
        exact contDiff_one_iff_fderiv.mpr ⟨hd t, hD.comp (continuous_const.prodMk continuous_id)⟩
    cases d with
    | relativistic =>
      let f := F04PhaseClamp.phaseField Dynamics.relativistic e
      have hd (t : ℝ) (z : Phase) := F04PhaseClamp.phaseField_hasFDerivAt Dynamics.relativistic e t (he.2.1 t) z
      have hj := F04PhaseClamp.phaseField_joint_continuity Dynamics.relativistic e he.1 he.2.2.1
      have hl := F04PhaseClamp.phaseField_lipschitz Dynamics.relativistic e L he.2.1 he.2.2.2.2.1
      apply hp f hj.1 (fun t z => (hd t z).1.differentiableAt)
      · convert hj.2 using 1
        funext q
        exact (hd q.1 q.2).2
      · intro t z
        rw [(hd t z).2]
        exact (hl.1 t z).trans (by
          change max (1 : ℝ) (L : ℝ) ≤ C * (1 + (L : ℝ))
          apply max_le <;> nlinarith [L.coe_nonneg])
      · intro t z
        apply max_le
        · exact (F04Velocity.norm_velocity_relativistic_le_one z.2).trans (by nlinarith [B.coe_nonneg])
        · exact (he.2.2.2.1 t z.1).trans (by nlinarith [B.coe_nonneg])
      · intro t z; rfl
    | nonrelativistic =>
      let S (t : ℝ) : Phase →L[ℝ] Space :=
        (ContinuousLinearMap.fst ℝ Space Space) + τ t • (ContinuousLinearMap.snd ℝ Space Space)
      let O (t : ℝ) : Space →L[ℝ] Phase :=
        ((-τ t) • ContinuousLinearMap.id ℝ Space).prod (ContinuousLinearMap.id ℝ Space)
      let f (t : ℝ) (z : Phase) : Phase := O t (e t (S t z))
      let D (t : ℝ) (z : Phase) : Phase →L[ℝ] Phase :=
        (O t).comp ((fderiv ℝ (e t) (S t z)).comp (S t))
      have hs : Continuous S := by
        exact continuous_const.add (hc.1.smul continuous_const)
      have ho : Continuous O := by
        exact (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := Space) (F := Space) (G := Space) ℝ).continuous.comp
          ((hc.1.neg.smul continuous_const).prodMk continuous_const)
      have hmap : Continuous (fun q : ℝ × Phase => (q.1, S q.1 q.2)) :=
        continuous_fst.prodMk ((hs.comp continuous_fst).clm_apply continuous_snd)
      have hfc : Continuous (fun q : ℝ × Phase => f q.1 q.2) :=
        (ho.comp continuous_fst).clm_apply (he.1.comp hmap)
      have hfd (t : ℝ) (z : Phase) : HasFDerivAt (f t) (D t z) z :=
        (O t).hasFDerivAt.comp z (((he.2.1 t) (S t z)).hasFDerivAt.comp z (S t).hasFDerivAt)
      have hDc : Continuous (fun q : ℝ × Phase => D q.1 q.2) :=
        (ho.comp continuous_fst).clm_comp ((he.2.2.1.comp hmap).clm_comp (hs.comp continuous_fst))
      have hsn (t : ℝ) : ‖S t‖ ≤ 1 + R := by
        calc
          ‖S t‖ ≤ ‖ContinuousLinearMap.fst ℝ Space Space‖ +
              ‖τ t • ContinuousLinearMap.snd ℝ Space Space‖ := norm_add_le _ _
          _ ≤ 1 + |τ t| * 1 := add_le_add (ContinuousLinearMap.norm_fst_le ..)
            (by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ..) (abs_nonneg _))
          _ ≤ 1 + R := by simpa using ht t
      have hon (t : ℝ) : ‖O t‖ ≤ 1 + R := by
        rw [ContinuousLinearMap.opNorm_prod]
        apply max_le
        · calc
            _ ≤ ‖-τ t‖ * ‖ContinuousLinearMap.id ℝ Space‖ := norm_smul_le _ _
            _ ≤ R * 1 := mul_le_mul (by simpa using ht t) (ContinuousLinearMap.norm_id_le) (norm_nonneg _) hR0
            _ ≤ 1 + R := by linarith
        · exact (ContinuousLinearMap.norm_id_le).trans (by linarith)
      apply hp f hfc (fun t z => (hfd t z).differentiableAt)
      · convert hDc using 1
        funext q
        exact (hfd q.1 q.2).fderiv
      · intro t z
        rw [(hfd t z).fderiv]
        calc
          ‖D t z‖ ≤ ‖O t‖ * (‖fderiv ℝ (e t) (S t z)‖ * ‖S t‖) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
          _ ≤ (1 + R) * ((L : ℝ) * (1 + R)) := mul_le_mul (hon t)
            (mul_le_mul (he.2.2.2.2.1 t (S t z)) (hsn t) (norm_nonneg _) L.coe_nonneg)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
          _ ≤ C * (1 + (L : ℝ)) := by dsimp [C]; nlinarith [sq_nonneg (1 + R)]
      · intro t z
        calc
          ‖f t z‖ ≤ ‖O t‖ * ‖e t (S t z)‖ := (O t).le_opNorm _
          _ ≤ (1 + R) * (B : ℝ) := mul_le_mul (hon t) (he.2.2.2.1 t (S t z)) (norm_nonneg _) (by positivity)
          _ ≤ C * (1 + (B : ℝ)) := by dsimp [C]; nlinarith [B.coe_nonneg, mul_nonneg hR0 B.coe_nonneg]
      · intro t z
        rfl
  obtain ⟨A,hA,hpack⟩ := hpackage
  obtain ⟨F,hF,hslab,hc1,hjoint,hder,hK,hval⟩ := hpack d (electricField g) B B hE
  obtain ⟨K,hK0,hweight⟩ := F05WeightLogDisplacement.phaseWeight_displacement W
  obtain ⟨c,hc,hsize⟩ := firstOrderSize_operator_equivalent
  let V : ℝ := A * (1 + (B : ℝ))
  let C : ℝ := c * M * Real.exp (K * (V*R+R)) + 1
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hslice (Q : ℝ) (u : Distribution) (hu : Evolution.LocalClassical W d f₀ Q u)
      (r : ℝ) (hr : r ∈ Evolution.times Q) : ContDiff ℝ 1 (u r) := by
    exact hu.c1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => hr)
  have hjointD (Q : ℝ) (u : Distribution) (hu : Evolution.LocalClassical W d f₀ Q u)
      (r : ℝ) (hr0 : 0 < r) (hrQ : r < Q) (z : Phase) :
      DifferentiableAt ℝ (fun q : ℝ × Phase => u q.1 q.2) (r,z) := by
    apply (hu.c1.contDiffAt ?_).differentiableAt (by norm_num)
    exact continuous_fst.continuousAt.preimage_mem_nhds
      (Ico_mem_nhds hr0 hrQ)
  refine ⟨C,hC,?_⟩
  intro a b D ha hab hb hD heq herr t ht z
  have hpz : 0 < F05WeightLogDisplacement.phaseWeight W z := (F05WeightLogDisplacement.phaseWeight_positive_contDiff W).2 z
  have hat : a ≤ t := ht.1
  have htR : t ≤ R := ht.2.trans hb
  have ht0 : 0 ≤ t := ha.trans hat
  have htime (r : ℝ) (hr : r ∈ Set.Icc a t) : r ∈ Set.Icc 0 R :=
    ⟨ha.trans hr.1, hr.2.trans htR⟩
  let Y (r : ℝ) : Phase := F04Flow.flow F r t z
  let P (r : ℝ) : Phase := match d with
    | .relativistic => Y r
    | .nonrelativistic => ((Y r).1 + r • (Y r).2, (Y r).2)
  let q (r : ℝ) := f r (P r) - g r (P r)
  have hY (r : ℝ) : HasDerivAt Y (F.toFun r (Y r)) r :=
    (F04Flow.flow_trajectory F t z).2 r
  have hYc : Continuous Y := continuous_iff_continuousAt.mpr (fun r => (hY r).continuousAt)
  have hPc : Continuous P := by
    cases d with
    | relativistic => exact hYc
    | nonrelativistic => exact (hYc.fst.add (continuous_id.smul hYc.snd)).prodMk hYc.snd
  have hqc : ContinuousOn q (Set.Icc a t) := by
    apply ContinuousOn.sub
    · exact hf.c1.continuousOn.comp (continuous_id.prodMk hPc).continuousOn
        (fun r hr => htT r (htime r hr))
    · exact hg.c1.continuousOn.comp (continuous_id.prodMk hPc).continuousOn
        (fun r hr => htS r (htime r hr))
  have hPd (r : ℝ) (hr : r ∈ Set.Icc a t) :
      HasDerivAt P (velocity d (P r).2, electricField g r (P r).1) r := by
    have hh := hY r
    rw [hslab r (htime r hr)] at hh
    cases d with
    | relativistic => exact hh
    | nonrelativistic =>
      have hx : HasDerivAt (fun s => (Y s).1) (-r • electricField g r ((Y r).1+r • (Y r).2)) r := hh.fst
      have hp : HasDerivAt (fun s => (Y s).2) (electricField g r ((Y r).1+r • (Y r).2)) r := hh.snd
      have hh' : HasDerivAt (fun s => ((Y s).1+s • (Y s).2,(Y s).2))
          (-r • electricField g r ((Y r).1+r • (Y r).2) +
            (r • electricField g r ((Y r).1+r • (Y r).2)+(Y r).2),
            electricField g r ((Y r).1+r • (Y r).2)) r :=
        by
          convert! (hx.add ((hasDerivAt_id r).smul hp)).prodMk hp using 1
          all_goals simp only [one_smul, id_eq]
      convert! hh' using 1
      all_goals simp [P, neg_smul, velocity]
  have hsource (Q : ℝ) (u : Distribution) (hu : Evolution.LocalClassical W d f₀ Q u)
      (r : ℝ) (hr : r ∈ Set.Ioo a t) (hrQ : r < Q) :
      HasDerivAt (fun s => u s (P s))
        ((fderiv ℝ (u r) (P r))
          (0, electricField g r (P r).1 - electricField u r (P r).1)) r := by
    have hr0 : 0 < r := lt_of_le_of_lt ha hr.1
    have hrt : r ∈ Evolution.times Q := ⟨hr0.le,hrQ⟩
    let Tj := fderiv ℝ (fun q : ℝ × Phase => u q.1 q.2) (r,P r)
    let Ds := fderiv ℝ (u r) (P r)
    have hj : HasFDerivAt (fun q : ℝ × Phase => u q.1 q.2) Tj (r,P r) :=
      (hjointD Q u hu r hr0 hrQ (P r)).hasFDerivAt
    have hs : HasFDerivAt (u r) Ds (P r) :=
      (((hslice Q u hu r hrt).differentiable (by norm_num)) (P r)).hasFDerivAt
    have hspace : ∀ v : Phase, Tj (0,v) = Ds v := by
      have hh := (hj.comp (P r) ((hasFDerivAt_const (c := r) (P r)).prodMk (hasFDerivAt_id (P r)))).unique hs
      intro v
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        zero_apply, ContinuousLinearMap.id_apply] using congrArg (fun L => L v) hh
    have htimeD : HasDerivAt (fun s => u s (P r)) (Tj (1,0)) r := by
      convert! hj.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r (P r))) using 1
    have hPDE := hu.vlasov r hrt (P r).1 (P r).2
    change derivWithin (fun s => u s (P r)) (Set.Ici 0) r + Ds (velocity d (P r).2,electricField u r (P r).1) = 0 at hPDE
    rw [htimeD.hasDerivWithinAt.derivWithin ((uniqueDiffWithinAt_Ici r).mono (Set.Ici_subset_Ici.mpr hr0.le))] at hPDE
    have hh := hj.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hPd r ⟨hr.1.le,hr.2.le⟩))
    have calcT : Tj (1, (velocity d (P r).2, electricField g r (P r).1)) =
        Ds (0, electricField g r (P r).1 - electricField u r (P r).1) := by
      have he : ((1 : ℝ), (velocity d (P r).2, electricField g r (P r).1)) =
          (1,0) + (0,(velocity d (P r).2,electricField g r (P r).1)) := by simp
      rw [he, map_add, hspace]
      have he' : ((0 : Space),electricField g r (P r).1-electricField u r (P r).1) =
          (velocity d (P r).2,electricField g r (P r).1) -
          (velocity d (P r).2,electricField u r (P r).1) := by simp
      rw [he',map_sub]
      change Tj (1,0) + Ds (velocity d (P r).2, electricField g r (P r).1) = _
      change Tj (1,0) + Ds (velocity d (P r).2, electricField u r (P r).1) = 0 at hPDE
      linarith
    convert! hh using 1
    exact calcT.symm
  have hqd (r : ℝ) (hr : r ∈ Set.Ioo a t) :
      HasDerivAt q ((fderiv ℝ (f r) (P r))
        (0,electricField g r (P r).1-electricField f r (P r).1)) r := by
    have h1 := hsource T f hf r hr ((hr.2.trans_le htR).trans hRT)
    have h2 := hsource S g hg r hr ((hr.2.trans_le htR).trans hRS)
    simp only [sub_self] at h2
    change HasDerivAt (fun s => g s (P s)) ((fderiv ℝ (g r) (P r)) (0 : Phase)) r at h2
    rw [map_zero] at h2
    exact (h1.sub h2).congr_deriv (sub_zero _)
  have hdisp (r : ℝ) (hr : r ∈ Set.Icc a t) : ‖Y r-z‖ ≤ V*R := by
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Set.univ) (f := Y) (f' := fun s => F.toFun s (Y s))
      (fun s _ => (hY s).hasDerivWithinAt) (fun s _ => hval s _) convex_univ
      (Set.mem_univ t) (Set.mem_univ r)
    have habs : |r-t| ≤ R := by rw [abs_of_nonpos (by linarith [hr.2])]; linarith [(htime r hr).1]
    have hh' : ‖Y r-z‖ ≤ V*|r-t| := by simpa only [Y,F04Flow.flow_initial,Real.norm_eq_abs] using hh
    exact hh'.trans (mul_le_mul_of_nonneg_left habs hV)
  have hweightP (r : ℝ) (hr : r ∈ Set.Icc a t) :
      transportedWeight W d r (P r) ≤ Real.exp (K*(V*R+R)) * F05WeightLogDisplacement.phaseWeight W z := by
    let Z : Phase := ((P r).1-r • velocity d (P r).2,(P r).2)
    have hZY : ‖Z-Y r‖ ≤ R := by
      cases d with
      | relativistic =>
        change max ‖(Y r).1-r • velocity .relativistic (Y r).2-(Y r).1‖ ‖(Y r).2-(Y r).2‖ ≤ R
        simp only [sub_self,norm_zero,max_eq_left (norm_nonneg _)]
        rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (htime r hr).1]
        nlinarith [F04Velocity.norm_velocity_relativistic_le_one (Y r).2,(htime r hr).1,(htime r hr).2]
      | nonrelativistic =>
        have he : Z=Y r := by simp [Z,P,velocity]
        rw [he,sub_self,norm_zero]; exact hR0
    have hz := (F05WeightLogDisplacement.phaseWeight_positive_contDiff W).2 z
    have hZz : ‖Z-z‖ ≤ V*R+R := by
      exact (norm_sub_le_norm_sub_add_norm_sub Z (Y r) z).trans (by linarith [hdisp r hr])
    exact (hweight z Z).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hZz hK0)) hz.le)
  have hqb (r : ℝ) (hr : r ∈ Set.Ioo a t) :
      ‖deriv q r‖ ≤ C * D * F05WeightLogDisplacement.phaseWeight W z := by
    have hrcc : r ∈ Set.Icc a t := ⟨hr.1.le,hr.2.le⟩
    have hrs := htime r hrcc
    have hnorm := (hsize (f r) (hslice T f hf r (htT r hrs)) (P r)).2
    have hnorm' : ‖fderiv ℝ (f r) (P r)‖ ≤ c*M*transportedWeight W d r (P r) := by
      have hh := mul_le_mul_of_nonneg_left (hbound r hrs (P r)) hc.le
      nlinarith [abs_nonneg (f r (P r))]
    have herr' : ‖((0 : Space), electricField g r (P r).1-electricField f r (P r).1)‖ ≤ D := by
      rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),norm_sub_rev]
      exact herr r ⟨hr.1.le,hr.2.le.trans ht.2⟩ (P r).1
    rw [(hqd r hr).deriv]
    calc
      _ ≤ ‖fderiv ℝ (f r) (P r)‖ * ‖((0 : Space),electricField g r (P r).1-electricField f r (P r).1)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (c*M*(Real.exp (K*(V*R+R))*F05WeightLogDisplacement.phaseWeight W z))*D :=
        mul_le_mul (hnorm'.trans (mul_le_mul_of_nonneg_left (hweightP r hrcc) (by positivity))) herr' (norm_nonneg _) (by positivity)
      _ ≤ _ := by dsimp [C]; nlinarith [mul_nonneg hD ((F05WeightLogDisplacement.phaseWeight_positive_contDiff W).2 z).le]
  have hi := norm_sub_le_integral_of_norm_deriv_le_of_le hat hqc
    (fun r hr => (hqd r hr).differentiableAt.differentiableWithinAt)
    (ae_of_all _ (fun r hr => hqb r hr)) (intervalIntegrable_const (μ := volume))
  have hqa : q a = 0 := by dsimp [q]; rw [heq]; exact sub_self _
  have hi' : |q t| ≤ (t-a)*(C*D*F05WeightLogDisplacement.phaseWeight W z) := by
    simpa only [hqa,sub_zero,Real.norm_eq_abs,intervalIntegral.integral_const,smul_eq_mul] using hi
  have hb' : |q t| ≤ C*(b-a)*D*F05WeightLogDisplacement.phaseWeight W z := by
    calc
      _ ≤ (b-a)*(C*D*F05WeightLogDisplacement.phaseWeight W z) :=
        hi'.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a) (by positivity))
      _ = _ := by ring
  cases d <;> simpa only [q,P,Y,F04Flow.flow_initial] using hb'

end HFM.F05

end replay_60

section replay_61
-- MODULE HFM.F05FlowApproximationData


open Filter
namespace HFM.F05

/-- Closed compact time/phase cylinder, using the canonical maximum Phase norm. -/
def flowCylinder (H : ℝ) (S : Set Phase) : Set (ℝ × Phase) :=
  {q | q.1 ∈ Set.Icc 0 H ∧ q.2 ∈ S}

/-- Genuine common global bounds and uniform field convergence on the time slab. -/
structure FlowValueApproximation (H : ℝ) (Fₙ : ℕ → F04Flow.GlobalField Phase)
    (F : F04Flow.GlobalField Phase) (B K : NNReal) : Prop where
  horizon_nonneg : 0 ≤ H
  sequence_value_bound : ∀ n t z, ‖(Fₙ n).toFun t z‖ ≤ (B : ℝ)
  limit_value_bound : ∀ t z, ‖F.toFun t z‖ ≤ (B : ℝ)
  sequence_lipschitz : ∀ n t, LipschitzWith K ((Fₙ n).toFun t)
  limit_lipschitz : ∀ t, LipschitzWith K (F.toFun t)
  value_convergence :
    TendstoUniformlyOn (fun n (q : ℝ × Phase) => (Fₙ n).toFun q.1 q.2)
      (fun q : ℝ × Phase => F.toFun q.1 q.2) atTop
      {q : ℝ × Phase | q.1 ∈ Set.Icc 0 H}

/-- Actual spatial C1 fields and compact-cylinder convergence of their actual derivatives.
No time derivative or common global modulus of the spatial derivative is assumed. -/
structure FlowDerivativeApproximation (H : ℝ) (Fₙ : ℕ → F04Flow.GlobalField Phase)
    (F : F04Flow.GlobalField Phase) (B K : NNReal)
    extends FlowValueApproximation H Fₙ F B K : Prop where
  sequence_c1 : ∀ n t, ContDiff ℝ 1 ((Fₙ n).toFun t)
  limit_c1 : ∀ t, ContDiff ℝ 1 (F.toFun t)
  sequence_derivative_continuous : ∀ n,
    Continuous (fun q : ℝ × Phase => fderiv ℝ ((Fₙ n).toFun q.1) q.2)
  limit_derivative_continuous :
    Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2)
  sequence_derivative_bound : ∀ n t z,
    ‖fderiv ℝ ((Fₙ n).toFun t) z‖ ≤ (K : ℝ)
  limit_derivative_bound : ∀ t z, ‖fderiv ℝ (F.toFun t) z‖ ≤ (K : ℝ)
  derivative_convergence : ∀ S : Set Phase, IsCompact S →
    TendstoUniformlyOn
      (fun n (q : ℝ × Phase) => fderiv ℝ ((Fₙ n).toFun q.1) q.2)
      (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2)
      atTop (flowCylinder H S)

end HFM.F05

end replay_61

section replay_62
-- MODULE F05BackwardLabelDerivativeUniformLimit


open Filter
namespace HFM.F05

/-- Genuine initial-state derivatives exist, and these derivatives converge
uniformly on every compact closed time/label cylinder. -/
theorem backward_label_derivative_tendsto_uniformly
    (H : ℝ) (Fₙ : ℕ → F04Flow.GlobalField Phase) (F : F04Flow.GlobalField Phase)
    (B K : NNReal) (h : FlowDerivativeApproximation H Fₙ F B K) :
    (∀ (n : ℕ) (t : ℝ) (z : Phase),
      HasFDerivAt (fun y : Phase => F04Flow.flow (Fₙ n) 0 t y)
        (fderiv ℝ (fun y : Phase => F04Flow.flow (Fₙ n) 0 t y) z) z) ∧
    (∀ (t : ℝ) (z : Phase),
      HasFDerivAt (fun y : Phase => F04Flow.flow F 0 t y)
        (fderiv ℝ (fun y : Phase => F04Flow.flow F 0 t y) z) z) ∧
    ∀ S : Set Phase, IsCompact S →
      TendstoUniformlyOn
        (fun n (q : ℝ × Phase) =>
          fderiv ℝ (fun y : Phase => F04Flow.flow (Fₙ n) 0 q.1 y) q.2)
        (fun q : ℝ × Phase =>
          fderiv ℝ (fun y : Phase => F04Flow.flow F 0 q.1 y) q.2)
        atTop (flowCylinder H S) := by
  have hdseq (n : ℕ) (t : ℝ) (z : Phase) : HasFDerivAt
      (fun y : Phase => F04Flow.flow (Fₙ n) 0 t y)
      (fderiv ℝ (fun y : Phase => F04Flow.flow (Fₙ n) 0 t y) z) z := by
    obtain ⟨hA, hh⟩ := F04InitialDerivative.hasFDerivAt_flow_initial (Fₙ n)
      (fun r => (h.sequence_c1 n r).differentiable (by norm_num))
      (h.sequence_derivative_continuous n) K (h.sequence_derivative_bound n) t
    exact (hh 0 z).differentiableAt.hasFDerivAt
  have hdlim (t : ℝ) (z : Phase) : HasFDerivAt
      (fun y : Phase => F04Flow.flow F 0 t y)
      (fderiv ℝ (fun y : Phase => F04Flow.flow F 0 t y) z) z := by
    obtain ⟨hA, hh⟩ := F04InitialDerivative.hasFDerivAt_flow_initial F
      (fun r => (h.limit_c1 r).differentiable (by norm_num))
      h.limit_derivative_continuous K h.limit_derivative_bound t
    exact (hh 0 z).differentiableAt.hasFDerivAt
  have hlinear (A D : ℝ → Phase →L[ℝ] Phase)
      (U V : ℝ → Phase →L[ℝ] Phase) (t η : ℝ)
      (ht : t ∈ Set.Icc 0 H) (hη : 0 ≤ η)
      (hU : ∀ r, HasDerivAt U ((A r).comp (U r)) r)
      (hV : ∀ r, HasDerivAt V ((D r).comp (V r)) r)
      (hinit : U t = V t)
      (hA : ∀ r ∈ Set.Icc 0 t, ‖A r‖ ≤ (K : ℝ))
      (hVbound : ∀ r ∈ Set.Icc 0 t, ‖V r‖ ≤ Real.exp ((K : ℝ)*H))
      (hcoeff : ∀ r ∈ Set.Icc 0 t, ‖A r-D r‖ ≤ η) :
      ‖U 0-V 0‖ ≤ η * (Real.exp ((K : ℝ)*H) / ((K : ℝ)+1) *
        (Real.exp (((K : ℝ)+1)*H)-1)) := by
    let C := Real.exp ((K : ℝ)*H)
    let M : ℝ := (K : ℝ)+1
    have hC : 0 < C := Real.exp_pos _
    have hM : 0 < M := by dsimp [M]; positivity
    let R (r : ℝ) := U r-V r
    let E (r : ℝ) := (A r).comp (U r)-(D r).comp (V r)
    have hder (r : ℝ) : HasDerivAt R (E r) r := (hU r).sub (hV r)
    have hzero : R t = 0 := by simp [R,hinit]
    have hcont : Continuous R := continuous_iff_continuousAt.mpr (fun r => (hder r).continuousAt)
    have hforce (r : ℝ) (hr : r ∈ Set.Icc 0 t) : ‖E r‖ ≤ M*‖R r‖+η*C := by
      have hid : E r = (A r).comp (R r)+(A r-D r).comp (V r) := by
        simp only [E,R,ContinuousLinearMap.comp_sub,ContinuousLinearMap.sub_comp]
        abel
      rw [hid]
      calc
        ‖_ + _‖ ≤ ‖(A r).comp (R r)‖ + ‖(A r-D r).comp (V r)‖ := norm_add_le _ _
        _ ≤ (K : ℝ)*‖R r‖+η*C := add_le_add
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (hA r hr) (norm_nonneg _)))
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul (hcoeff r hr) (hVbound r hr) (norm_nonneg _) hη))
        _ ≤ M*‖R r‖+η*C := by dsimp [M]; nlinarith [norm_nonneg (R r)]
    have hdneg (r : ℝ) : HasDerivAt (fun r => R (-r)) (-E (-r)) r := by
      simpa only [Function.comp_def,neg_one_smul] using
        (hder (-r)).scomp r (hasDerivAt_neg r)
    have hg := norm_le_gronwallBound_of_norm_deriv_right_le
      (K := M) (ε := η*C) (δ := 0)
      ((hcont.comp continuous_neg).continuousOn : ContinuousOn (fun r => R (-r)) (Set.Icc (-t) 0))
      (fun r _ => (hdneg r).hasDerivWithinAt)
      (by simpa using (show ‖R t‖ ≤ 0 by rw [hzero]; simp))
      (fun r hr => by
        rw [norm_neg]
        exact hforce (-r) ⟨by linarith [hr.2],by linarith [hr.1]⟩)
      0 (show (0 : ℝ) ∈ Set.Icc (-t) 0 from ⟨by linarith [ht.1],le_rfl⟩)
    simp only [Function.comp_def, neg_zero,zero_sub,neg_neg] at hg
    calc
      ‖U 0-V 0‖ ≤ gronwallBound 0 M (η*C) t := by simpa only [R] using hg
      _ ≤ gronwallBound 0 M (η*C) H :=
        (gronwallBound_mono (δ := 0) (K := M) (ε := η*C)
          (by norm_num) (mul_nonneg hη hC.le) hM.le) ht.2
      _ = _ := by rw [gronwallBound_of_K_ne_0 (ne_of_gt hM)]; dsimp [C,M]; ring
  have hactual (n : ℕ) (t : ℝ) (z : Phase) (η : ℝ)
      (ht : t ∈ Set.Icc 0 H) (hη : 0 ≤ η)
      (hcoeff : ∀ r ∈ Set.Icc 0 t,
        ‖fderiv ℝ ((Fₙ n).toFun r) (F04Flow.flow (Fₙ n) r t z) -
          fderiv ℝ (F.toFun r) (F04Flow.flow F r t z)‖ ≤ η) :
      ‖fderiv ℝ (fun y : Phase => F04Flow.flow (Fₙ n) 0 t y) z -
        fderiv ℝ (fun y : Phase => F04Flow.flow F 0 t y) z‖ ≤
      η * (Real.exp ((K : ℝ)*H) / ((K : ℝ)+1) *
        (Real.exp (((K : ℝ)+1)*H)-1)) := by
    obtain ⟨hAn, hdn⟩ := F04InitialDerivative.hasFDerivAt_flow_initial (Fₙ n)
      (fun r => (h.sequence_c1 n r).differentiable (by norm_num))
      (h.sequence_derivative_continuous n) K (h.sequence_derivative_bound n) t
    obtain ⟨hA, hd⟩ := F04InitialDerivative.hasFDerivAt_flow_initial F
      (fun r => (h.limit_c1 r).differentiable (by norm_num))
      h.limit_derivative_continuous K h.limit_derivative_bound t
    let U := F04InitialDerivative.variational (Fₙ n) t K hAn (h.sequence_derivative_bound n)
    let V := F04InitialDerivative.variational F t K hA h.limit_derivative_bound
    have hUn := Classical.choose_spec (F04Variation.linear_variational_IVP
      (F04InitialDerivative.coefficient (Fₙ n) t z) (hAn z) K
      (fun r => h.sequence_derivative_bound n r (F04Flow.flow (Fₙ n) r t z)) t)
    have hVl := Classical.choose_spec (F04Variation.linear_variational_IVP
      (F04InitialDerivative.coefficient F t z) (hA z) K
      (fun r => h.limit_derivative_bound r (F04Flow.flow F r t z)) t)
    rw [(hdn 0 z).fderiv, (hd 0 z).fderiv]
    refine hlinear (F04InitialDerivative.coefficient (Fₙ n) t z)
      (F04InitialDerivative.coefficient F t z) (fun r => U r z) (fun r => V r z) t η ht hη ?_ ?_ ?_ ?_ ?_ ?_
    · exact hUn.2.2.1
    · exact hVl.2.2.1
    · exact hUn.2.1.trans hVl.2.1.symm
    · intro r hr
      exact h.sequence_derivative_bound n r _
    · intro r hr
      have hh : |r-t| ≤ H := abs_le.mpr ⟨by linarith [ht.2,hr.1],by linarith [hr.2,h.horizon_nonneg]⟩
      exact (hVl.2.2.2.1 r).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh K.coe_nonneg))
    · exact hcoeff
  refine ⟨hdseq, hdlim, ?_⟩
  intro S hS
  have hcoeff_limit : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ t ∈ Set.Icc 0 H, ∀ z ∈ S, ∀ r ∈ Set.Icc 0 t,
        ‖fderiv ℝ ((Fₙ n).toFun r) (F04Flow.flow (Fₙ n) r t z) -
          fderiv ℝ (F.toFun r) (F04Flow.flow F r t z)‖ ≤ ε := by
    have hflow_limit : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
        ∀ t ∈ Set.Icc 0 H, ∀ z : Phase, ∀ r ∈ Set.Icc 0 t,
          ‖F04Flow.flow (Fₙ n) r t z-F04Flow.flow F r t z‖ ≤ δ := by
      intro δ hδ
      let M : ℝ := (K : ℝ)+1
      let D := (Real.exp (M*H)-1)/M
      have hM : 0 < M := by dsimp [M]; positivity
      have hD : 0 ≤ D := div_nonneg
        (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hM.le h.horizon_nonneg))) hM.le
      let μ := δ/(D+1)
      have hμ : 0 < μ := div_pos hδ (by linarith)
      have he := (Metric.tendstoUniformlyOn_iff.1 h.value_convergence) μ hμ
      filter_upwards [he] with n hn
      intro t ht z r hr
      let R (u : ℝ) := F04Flow.flow (Fₙ n) u t z-F04Flow.flow F u t z
      let E (u : ℝ) := (Fₙ n).toFun u (F04Flow.flow (Fₙ n) u t z)-F.toFun u (F04Flow.flow F u t z)
      have hd (u : ℝ) : HasDerivAt R (E u) u :=
        ((F04Flow.flow_trajectory (Fₙ n) t z).2 u).sub ((F04Flow.flow_trajectory F t z).2 u)
      have hzero : R t = 0 := by simp [R,F04Flow.flow_initial]
      have hcont : Continuous R := continuous_iff_continuousAt.mpr (fun u => (hd u).continuousAt)
      have hforce (u : ℝ) (hu : u ∈ Set.Icc 0 t) : ‖E u‖ ≤ M*‖R u‖+μ := by
        have huH : u ∈ Set.Icc 0 H := ⟨hu.1,hu.2.trans ht.2⟩
        have herr : ‖(Fₙ n).toFun u (F04Flow.flow F u t z)-F.toFun u (F04Flow.flow F u t z)‖ ≤ μ := by
          simpa only [dist_eq_norm,norm_sub_rev] using (hn (u,F04Flow.flow F u t z) huH).le
        have hl := (h.sequence_lipschitz n u).norm_sub_le
          (F04Flow.flow (Fₙ n) u t z) (F04Flow.flow F u t z)
        have hb := norm_sub_le_norm_sub_add_norm_sub
          ((Fₙ n).toFun u (F04Flow.flow (Fₙ n) u t z))
          ((Fₙ n).toFun u (F04Flow.flow F u t z)) (F.toFun u (F04Flow.flow F u t z))
        change ‖E u‖ ≤ _ at hb
        dsimp [R,E,M] at *
        nlinarith [norm_nonneg (F04Flow.flow (Fₙ n) u t z-F04Flow.flow F u t z)]
      have hdneg (u : ℝ) : HasDerivAt (fun u => R (-u)) (-E (-u)) u := by
        simpa only [Function.comp_def,neg_one_smul] using (hd (-u)).scomp u (hasDerivAt_neg u)
      have hg := norm_le_gronwallBound_of_norm_deriv_right_le
        (K := M) (ε := μ) (δ := 0)
        ((hcont.comp continuous_neg).continuousOn : ContinuousOn (fun u => R (-u)) (Set.Icc (-t) (-r)))
        (fun u _ => (hdneg u).hasDerivWithinAt)
        (by simpa using (show ‖R t‖ ≤ 0 by rw [hzero]; simp))
        (fun u hu => by rw [norm_neg]; exact hforce (-u) ⟨by linarith [hu.2,hr.1],by linarith [hu.1]⟩)
        (-r) (show -r ∈ Set.Icc (-t) (-r) from ⟨by linarith [hr.2],le_rfl⟩)
      simp only [Function.comp_def,neg_neg] at hg
      have hh : t-r ≤ H := by linarith [ht.2,hr.1]
      calc
        ‖F04Flow.flow (Fₙ n) r t z-F04Flow.flow F r t z‖ ≤ gronwallBound 0 M μ (t-r) := by
          simpa only [R,sub_neg_eq_add,neg_add_eq_sub] using hg
        _ ≤ gronwallBound 0 M μ H := (gronwallBound_mono (δ := 0) (K := M) (ε := μ)
          (by norm_num) hμ.le hM.le) hh
        _ = μ*D := by rw [gronwallBound_of_K_ne_0 hM.ne']; dsimp [D]; ring
        _ ≤ δ := by
          have he : μ*(D+1)=δ := by dsimp [μ]; field_simp
          nlinarith
    obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
    let T := Metric.closedBall (0 : Phase) (R+(B : ℝ)*H)
    have hTc : IsCompact T := isCompact_closedBall _ _
    have htraj (G : F04Flow.GlobalField Phase) (hb : ∀ t z, ‖G.toFun t z‖ ≤ (B : ℝ))
        (t : ℝ) (ht : t ∈ Set.Icc 0 H) (z : Phase) (hz : z ∈ S)
        (r : ℝ) (hr : r ∈ Set.Icc 0 t) : F04Flow.flow G r t z ∈ T := by
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := (Set.univ : Set ℝ))
        (fun u _ => ((F04Flow.flow_trajectory G t z).2 u).hasDerivWithinAt)
        (fun u _ => hb u (F04Flow.flow G u t z)) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
        (Set.mem_univ t) (Set.mem_univ r)
      rw [F04Flow.flow_initial] at hm
      have habs : ‖r-t‖ ≤ H := by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hr.1,ht.2],by linarith [hr.2,h.horizon_nonneg]⟩
      have hb' := norm_le_norm_sub_add (F04Flow.flow G r t z) z
      simp only [T, Metric.mem_closedBall, dist_zero_right]
      have hh := hb'.trans (add_le_add (hm.trans (mul_le_mul_of_nonneg_left habs B.coe_nonneg)) (hR z hz))
      simpa only [add_comm] using hh
    intro ε hε
    have hcpt : IsCompact (Set.Icc 0 H ×ˢ T) := isCompact_Icc.prod hTc
    obtain ⟨δ,hδ,huc⟩ := Metric.uniformContinuousOn_iff.mp
      (hcpt.uniformContinuousOn_of_continuous h.limit_derivative_continuous.continuousOn) (ε/2) (by positivity)
    have hd := Metric.tendstoUniformlyOn_iff.1 (h.derivative_convergence T hTc) (ε/2) (by positivity)
    filter_upwards [hflow_limit (δ/2) (by positivity),hd] with n hn hdn
    intro t ht z hz r hr
    have hrH : r ∈ Set.Icc 0 H := ⟨hr.1,hr.2.trans ht.2⟩
    have hxn := htraj (Fₙ n) (h.sequence_value_bound n) t ht z hz r hr
    have hx := htraj F h.limit_value_bound t ht z hz r hr
    have hdist : dist (r,F04Flow.flow (Fₙ n) r t z) (r,F04Flow.flow F r t z) < δ := by
      change max (dist r r) (dist (F04Flow.flow (Fₙ n) r t z) (F04Flow.flow F r t z)) < δ
      rw [dist_self, max_eq_right dist_nonneg]
      exact (show dist (F04Flow.flow (Fₙ n) r t z) (F04Flow.flow F r t z) ≤ δ/2 by
        simpa only [dist_eq_norm] using hn t ht z r hr).trans_lt (by linarith)
    have h1 := hdn (r,F04Flow.flow (Fₙ n) r t z) ⟨hrH,hxn⟩
    have h2 := huc (r,F04Flow.flow (Fₙ n) r t z) ⟨hrH,hxn⟩ (r,F04Flow.flow F r t z) ⟨hrH,hx⟩ hdist
    rw [dist_eq_norm,norm_sub_rev] at h1
    rw [dist_eq_norm] at h2
    exact (norm_sub_le_norm_sub_add_norm_sub
      (fderiv ℝ ((Fₙ n).toFun r) (F04Flow.flow (Fₙ n) r t z))
      (fderiv ℝ (F.toFun r) (F04Flow.flow (Fₙ n) r t z))
      (fderiv ℝ (F.toFun r) (F04Flow.flow F r t z))).trans (by linarith)
  let C := Real.exp ((K : ℝ)*H) / ((K : ℝ)+1) *
    (Real.exp (((K : ℝ)+1)*H)-1)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr
      (Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) h.horizon_nonneg)))
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  let η := ε/(C+1)
  have hη : 0 < η := div_pos hε (by linarith)
  filter_upwards [hcoeff_limit η hη] with n hn
  intro q hq
  have ht : q.1 ∈ Set.Icc 0 H := hq.1
  have hz : q.2 ∈ S := hq.2
  have hh := hactual n q.1 q.2 η ht hη.le (hn q.1 ht q.2 hz)
  rw [dist_eq_norm, norm_sub_rev]
  have he : η*(C+1)=ε := by dsimp [η]; field_simp
  change ‖fderiv ℝ (fun y : Phase => F04Flow.flow (Fₙ n) 0 q.1 y) q.2 -
      fderiv ℝ (fun y : Phase => F04Flow.flow F 0 q.1 y) q.2‖ < ε
  change _ ≤ η*C at hh
  nlinarith

end HFM.F05

end replay_62

section replay_63
-- MODULE F05FieldLimit


open MeasureTheory Filter
open scoped Topology
namespace HFM.F05

structure UniformIterationData (W : Weights) (d : Dynamics) (δ M : ℝ)
    (B L : NNReal) (f₀ : Phase → ℝ) (U : ℕ → Distribution)
    (G : ℕ → F04Flow.GlobalField Phase) : Prop where
  zeroth : ∀ (t : ℝ) (z : Phase), U 0 t z = f₀ z
  control : ∀ n : ℕ, FixedDensityControl W δ M (U n)
  joint_c1 : ∀ n : ℕ,
    ContDiffOn ℝ 1 (fun q : ℝ × Phase => U n q.1 q.2) (phaseSlab δ)
  nonneg : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 δ, ∀ z : Phase, 0 ≤ U n t z
  initial : ∀ n : ℕ, ∀ z : Phase, U n 0 z = f₀ z
  field_control : ∀ n : ℕ,
    F04PhaseClamp.PrescribedSlab δ (electricField (physicalPull d (U n))) B L
  field_eq : ∀ (n : ℕ) (t : ℝ) (z : Phase), (G n).toFun t z =
    clampedFixedField d (electricField (physicalPull d (U n))) δ t z
  field_c1 : ∀ (n : ℕ) (t : ℝ), ContDiff ℝ 1 ((G n).toFun t)
  field_derivative_continuous : ∀ n : ℕ,
    Continuous (fun q : ℝ × Phase => fderiv ℝ ((G n).toFun q.1) q.2)
  successor : ∀ (n : ℕ) (t : ℝ) (z : Phase),
    U (n + 1) t z = prescribedTransport (G n) f₀ t z


theorem actual_field_limit_identification (W : Weights) (d : Dynamics) (δ τ M : ℝ)
    (B L : NNReal) (hτ : 0 ≤ τ) (hτδ : τ ≤ δ)
    (f₀ : Phase → ℝ) (U : ℕ → Distribution) (G : ℕ → F04Flow.GlobalField Phase)
    (hU : UniformIterationData W d δ M B L f₀ U G)
    (F : Distribution)
    (hc : ContinuousOn (fun q : ℝ × Phase => F q.1 q.2) (phaseSlab τ))
    (hlim : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Dist0 W τ (U n) F ε) :
    F04PhaseClamp.PrescribedSlab τ (electricField (physicalPull d F)) B L ∧
    (∀ t ∈ Set.Icc 0 τ,
      ContDiff ℝ 1 (electricField (physicalPull d F) t) ∧
      ∀ x : Space,
        Integrable (fun p : Space => physicalPull d F t (x, p)) ∧
        Integrable (fun y : Space => density (physicalPull d F) t y • coulomb (x - y)) ∧
        HasFDerivAt (electricField (physicalPull d F) t)
          (fderiv ℝ (electricField (physicalPull d F) t) x) x) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ t ∈ Set.Icc 0 τ, ∀ x : Space,
        ‖electricField (physicalPull d (U n)) t x -
          electricField (physicalPull d F) t x‖ ≤ ε ∧
        ‖fderiv ℝ (electricField (physicalPull d (U n)) t) x -
          fderiv ℝ (electricField (physicalPull d F) t) x‖ ≤ ε := by

  classical
  have hvalue (W : Weights) (H : ℝ) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : Dynamics) (δ : ℝ), δ ∈ Set.Icc 0 H →
      ∀ (F G : Distribution) (M₁ M₂ : ℝ),
        (∀ t ∈ Set.Icc 0 δ, Measurable (F t)) →
        (∀ t ∈ Set.Icc 0 δ, Measurable (G t)) →
        Bound0 W δ F M₁ → Bound0 W δ G M₂ →
        ∀ D : ℝ, Dist0 W δ F G D → ∀ t ∈ Set.Icc 0 δ, ∀ x : Space,
          Integrable (fun p : Space => physicalPull d F t (x, p)) ∧
          Integrable (fun p : Space => physicalPull d G t (x, p)) ∧
          Integrable (fun y : Space => density (physicalPull d F) t y • coulomb (x - y)) ∧
          Integrable (fun y : Space => density (physicalPull d G) t y • coulomb (x - y)) ∧
          ‖electricField (physicalPull d F) t x -
            electricField (physicalPull d G) t x‖ ≤ C * D := by
    obtain ⟨C₀,hC₀,hmajor⟩ := transported_density_majorant W H hH
    have hα : 1 < densityExponent W := by
      have hm : 1 < min W.a 3 := lt_min W.a_gt (by norm_num)
      dsimp [densityExponent]
      linarith
    let A : Weights := ⟨densityExponent W,W.b,0,hα,W.b_gt,le_rfl⟩
    let K : ℝ := |8 * Real.pi * ∫ r in Set.Ici (0:ℝ), spatialProfile A r|
    have hK : 0 ≤ K := abs_nonneg _
    let C : ℝ := C₀*(K+1)+1
    have hC : 0 < C := by dsimp [C]; positivity
    refine ⟨C,hC,?_⟩
    intro d δ hδ F G M₁ M₂ hFm hGm hF hG D hDist t ht x
    have htH : t ∈ Set.Icc 0 H := ⟨ht.1,ht.2.trans hδ.2⟩
    have hdata (U : Distribution) (m : ℝ) (hm : 0 ≤ m) (hUm : Measurable (U t))
        (hUb : ∀ z : Phase, |U t z| ≤ m * F05WeightLogDisplacement.phaseWeight W z) :
        (∀ x : Space, Integrable (fun p : Space => physicalPull d U t (x,p))) ∧
        (∀ x : Space, Integrable (fun y : Space => density (physicalPull d U) t y • coulomb (x-y))) ∧
        ∀ x : Space, ‖electricField (physicalPull d U) t x‖ ≤ C₀*m*K := by
      have hpmeas : Measurable (physicalPull d U t) := by
        cases d with
        | relativistic => exact hUm
        | nonrelativistic =>
          exact hUm.comp (show Continuous (fun z : Phase => (z.1-t • z.2,z.2)) by fun_prop).measurable
      let τ : ℝ := match d with
        | .relativistic => 0
        | .nonrelativistic => t
      have hτ : τ ∈ Set.Icc 0 H := by cases d <;> simp only [τ]; exact ⟨le_rfl,hH⟩; exact htH
      have henv (z : Phase) : |physicalPull d U t z| ≤ m * transportedWeight W d τ z := by
        cases d with
        | relativistic => simpa [physicalPull,transportedWeight,τ,F05WeightLogDisplacement.phaseWeight] using hUb z
        | nonrelativistic =>
          simpa [physicalPull,transportedWeight,velocity,τ,F05WeightLogDisplacement.phaseWeight]
            using hUb (z.1-t • z.2,z.2)
      have hρ := hmajor d τ hτ (physicalPull d U t) m hpmeas hm henv
      have hmom (x : Space) : Integrable (fun p : Space => physicalPull d U t (x,p)) := (hρ x).1
      have hden (y : Space) : |density (physicalPull d U) t y| ≤ C₀*m*spatialWeight A y := by
        simpa [density,spatialWeight,A] using (hρ y).2
      have hrmeas : Measurable (density (physicalPull d U) t) :=
        hpmeas.stronglyMeasurable.integral_prod_right'.measurable
      have hkmeas : Measurable coulomb := by unfold coulomb; fun_prop
      have hrad (x : Space) := spatialWeight_coulomb_majorant A x
      have hcoul (x : Space) : Integrable (fun y : Space => density (physicalPull d U) t y • coulomb (x-y)) := by
        apply ((hrad x).1.const_mul (C₀*m)).mono'
          (hrmeas.smul (hkmeas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
        apply ae_of_all
        intro y
        change ‖density (physicalPull d U) t y • coulomb (x-y)‖ ≤
          (C₀*m)*(spatialWeight A y / ‖x-y‖^2)
        rw [norm_smul,Real.norm_eq_abs,F03Kernel.norm_coulomb]
        exact (mul_le_mul_of_nonneg_right (hden y) (by positivity)).trans_eq (by ring)
      refine ⟨hmom,hcoul,?_⟩
      intro x
      change ‖∫ y : Space, density (physicalPull d U) t y • coulomb (x-y)‖ ≤ _
      calc
        _ ≤ ∫ y : Space, ‖density (physicalPull d U) t y • coulomb (x-y)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y : Space, (C₀*m)*(spatialWeight A y / ‖x-y‖^2) := by
          apply integral_mono (hcoul x).norm ((hrad x).1.const_mul _)
          intro y
          change ‖density (physicalPull d U) t y • coulomb (x-y)‖ ≤
            (C₀*m)*(spatialWeight A y / ‖x-y‖^2)
          rw [norm_smul,Real.norm_eq_abs,F03Kernel.norm_coulomb]
          exact (mul_le_mul_of_nonneg_right (hden y) (by positivity)).trans_eq (by ring)
        _ = (C₀*m)*∫ y : Space, spatialWeight A y / ‖x-y‖^2 := integral_const_mul _ _
        _ ≤ (C₀*m)*K := mul_le_mul_of_nonneg_left
          ((hrad x).2.trans (le_abs_self _)) (mul_nonneg hC₀.le hm)
    obtain ⟨hFm₁,hFc,hFn⟩ := hdata F M₁ hF.1 (hFm t ht) (hF.2 t ht)
    obtain ⟨hGm₂,hGc,hGn⟩ := hdata G M₂ hG.1 (hGm t ht) (hG.2 t ht)
    let U : Distribution := fun t z => F t z-G t z
    obtain ⟨hUm,hUc,hUn⟩ := hdata U D hDist.1 ((hFm t ht).sub (hGm t ht)) (hDist.2 t ht)
    have hpull (s : ℝ) (z : Phase) : physicalPull d U s z = physicalPull d F s z-physicalPull d G s z := by
      cases d <;> rfl
    have hρsub (y : Space) : density (physicalPull d U) t y =
        density (physicalPull d F) t y-density (physicalPull d G) t y := by
      simp only [density,hpull]
      exact integral_sub (hFm₁ y) (hGm₂ y)
    have hfieldsub : electricField (physicalPull d U) t x =
        electricField (physicalPull d F) t x-electricField (physicalPull d G) t x := by
      simp only [electricField,hρsub,sub_smul]
      exact integral_sub (hFc x) (hGc x)
    refine ⟨hFm₁ x,hGm₂ x,hFc x,hGc x,?_⟩
    rw [← hfieldsub]
    have hcoef : C₀*K ≤ C := by dsimp [C]; nlinarith
    exact (hUn x).trans (by nlinarith [mul_le_mul_of_nonneg_right hcoef hDist.1])
  have hM : 0 ≤ M := (hU.control 0).mass_nonneg
  have hsub : phaseSlab τ ⊆ phaseSlab δ := fun q hq => ⟨hq.1,hq.2.trans hτδ⟩
  have hcontrol (n : ℕ) : FixedDensityControl W τ M (U n) :=
    ⟨hM, fun t ht => (hU.control n).c1 t ⟨ht.1,ht.2.trans hτδ⟩,
      (hU.control n).continuous.mono hsub,
      (hU.control n).derivative_continuous.mono hsub,
      fun t ht z => (hU.control n).bound t ⟨ht.1,ht.2.trans hτδ⟩ z⟩
  have hbn (n : ℕ) : Bound0 W τ (U n) M := by
    refine ⟨hM, ?_⟩
    intro t ht z
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans ((hcontrol n).bound t ht z)
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (z : Phase) :
      Tendsto (fun n => U n t z) atTop (𝓝 (F t z)) := by
    apply Metric.tendsto_atTop.mpr
    intro e he
    obtain ⟨N,hN⟩ := hlim (e/(2*(|F05WeightLogDisplacement.phaseWeight W z|+1))) (by positivity)
    refine ⟨N,fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hh := (hN n hn).2 t ht z
    have hdv : e/(2*(|F05WeightLogDisplacement.phaseWeight W z|+1))*
        |F05WeightLogDisplacement.phaseWeight W z| < e := by
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ (by positivity : 0 < 2*(|F05WeightLogDisplacement.phaseWeight W z|+1))).2
      nlinarith [abs_nonneg (F05WeightLogDisplacement.phaseWeight W z)]
    exact (hh.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))).trans_lt hdv
  have hFb : Bound0 W τ F M := by
    refine ⟨hM,fun t ht z => ?_⟩
    exact le_of_tendsto ((hpoint t ht z).abs) (Filter.Eventually.of_forall (fun n => (hbn n).2 t ht z))
  have hFm (t : ℝ) (ht : t ∈ Set.Icc 0 τ) : Measurable (F t) := by
    apply Continuous.measurable
    exact hc.comp_continuous (continuous_const.prodMk continuous_id) (fun z => ht)
  obtain ⟨Cv,hCv,hv⟩ := hvalue W τ hτ
  let E : ℝ → Space → Space := electricField (physicalPull d F)
  let En (n : ℕ) : ℝ → Space → Space := electricField (physicalPull d (U n))
  have hvalues : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ t ∈ Set.Icc 0 τ, ∀ x : Space, ‖En n t x-E t x‖ ≤ e := by
    intro e he
    obtain ⟨N,hN⟩ := hlim (e/Cv) (div_pos he hCv)
    refine ⟨N,fun n hn t ht x => ?_⟩
    have hb := hv d τ ⟨hτ,le_rfl⟩ (U n) F M M
      (fun s hs => (hcontrol n).c1 s hs |>.continuous.measurable) hFm
      (hbn n) hFb (e/Cv) (hN n hn) t ht x
    exact hb.2.2.2.2.trans_eq (by field_simp)
  have hIntegrable (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (x : Space) :
      Integrable (fun p : Space => physicalPull d F t (x,p)) ∧
      Integrable (fun y : Space => density (physicalPull d F) t y • coulomb (x-y)) := by
    obtain ⟨N,hN⟩ := hlim 1 (by norm_num)
    have hb := hv d τ ⟨hτ,le_rfl⟩ (U N) F M M
      (fun s hs => (hcontrol N).c1 s hs |>.continuous.measurable) hFm
      (hbn N) hFb 1 (hN N le_rfl) t ht x
    exact ⟨hb.2.1,hb.2.2.2.1⟩
  have hvc : TendstoUniformlyOn (fun n (q : ℝ × Space) => En n q.1 q.2)
      (fun q => E q.1 q.2) atTop (slab τ) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro e he
    obtain ⟨N,hN⟩ := hvalues (e/2) (by positivity)
    exact Filter.eventually_atTop.mpr ⟨N,fun n hn q hq => by
      rw [dist_comm,dist_eq_norm];exact (hN n hn q.1 hq q.2).trans_lt (by linarith)⟩
  obtain ⟨Cg,hCg,hgrad⟩ := actual_field_gradient_difference_bound W τ M hτ hM
  have hphase (e : ℝ) (he : 0 < e) : ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m →
      Dist0 W τ (U n) (U m) e := by
    obtain ⟨N,hN⟩ := hlim (e/2) (by positivity)
    refine ⟨N,fun n m hn hm => ⟨he.le,?_⟩⟩
    intro t ht z
    calc
      |U n t z-U m t z| ≤ |U n t z-F t z|+|U m t z-F t z| := by
        simpa only [Real.norm_eq_abs,abs_sub_comm (F t z) (U m t z)] using norm_sub_le_norm_sub_add_norm_sub (U n t z) (F t z) (U m t z)
      _ ≤ (e/2)*F05WeightLogDisplacement.phaseWeight W z +
          (e/2)*F05WeightLogDisplacement.phaseWeight W z :=
        add_le_add ((hN n hn).2 t ht z) ((hN m hm).2 t ht z)
      _ = e*F05WeightLogDisplacement.phaseWeight W z := by ring
  have hdc : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m →
      ∀ t ∈ Set.Icc 0 τ, ∀ x : Space,
        ‖fderiv ℝ (En n t) x-fderiv ℝ (En m t) x‖ < e := by
    intro e he
    let η : ℝ := min 1 (e/(4*Cg))
    have hη : 0 < η := lt_min (by norm_num) (by positivity)
    have hη1 : η ≤ 1 := min_le_left _ _
    let a : ℝ := 1+|Real.log η|
    have ha : 0 < a := by dsimp [a]; positivity
    let b : ℝ := e/(4*Cg*a)
    have hb : 0 < b := by dsimp [b]; positivity
    obtain ⟨N,hN⟩ := hphase b hb
    refine ⟨N,fun n m hn hm t ht x => ?_⟩
    have hh := (hgrad d τ ⟨hτ,le_rfl⟩ (U n) (U m) (hcontrol n) (hcontrol m)
      b (hN n m hn hm)).2 η hη hη1 t ht x
    apply hh.trans_lt
    have h1 : Cg*η ≤ e/4 := by
      have := min_le_right (1:ℝ) (e/(4*Cg))
      dsimp [η]
      exact (mul_le_mul_of_nonneg_left this hCg.le).trans_eq (by field_simp)
    have h2 : Cg*a*b = e/4 := by dsimp [b]; field_simp
    calc
      Cg*(η+(1+|Real.log η|)*b) = Cg*η+Cg*a*b := by dsimp [a];ring
      _ ≤ e/4+e/4 := add_le_add h1 h2.le
      _ < e := by linarith
  let Dn (n : ℕ) (q : ℝ × Space) := fderiv ℝ (En n q.1) q.2
  have huc : UniformCauchySeqOn Dn atTop (slab τ) := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro e he
    obtain ⟨N,hN⟩ := hdc e he
    exact ⟨N,fun n hn m hm q hq => by
      rw [dist_eq_norm];exact hN n m hn hm q.1 hq q.2⟩
  have hex (q : slab τ) : ∃ v : Space →L[ℝ] Space, Tendsto (fun n => Dn n q) atTop (𝓝 v) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro e he
    obtain ⟨N,hN⟩ := hdc e he
    exact ⟨N,fun n hn m hm => by rw [dist_eq_norm];exact hN n m hn hm q.1.1 q.2 q.1.2⟩
  choose K hK using hex
  let J (q : ℝ × Space) : Space →L[ℝ] Space := if hq : q ∈ slab τ then K ⟨q,hq⟩ else 0
  have hJ (q : ℝ × Space) (hq : q ∈ slab τ) : Tendsto (fun n => Dn n q) atTop (𝓝 (J q)) := by
    simpa only [J,dif_pos hq] using hK ⟨q,hq⟩
  have hdu : TendstoUniformlyOn Dn J atTop (slab τ) := huc.tendstoUniformlyOn_of_tendsto hJ
  have hcontE : ContinuousOn (fun q : ℝ × Space => E q.1 q.2) (slab τ) :=
    hvc.continuousOn (Filter.Eventually.frequently (Filter.Eventually.of_forall
      (fun n => (hU.field_control n).continuous.mono (fun q hq => ⟨hq.1,hq.2.trans hτδ⟩))))
  have hcontJ : ContinuousOn J (slab τ) :=
    hdu.continuousOn (Filter.Eventually.frequently (Filter.Eventually.of_forall
      (fun n => (hU.field_control n).derivative_continuous.mono (fun q hq => ⟨hq.1,hq.2.trans hτδ⟩))))
  have hder (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (x : Space) : HasFDerivAt (E t) (J (t,x)) x := by
    refine hasFDerivAt_of_tendstoUniformly
      (f := fun n => En n t) (f' := fun n x => Dn n (t,x))
      (l := atTop) (g := E t) (g' := fun y => J (t,y)) ?_ ?_ ?_ x
    · apply Metric.tendstoUniformly_iff.mpr
      intro e he
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hdu e he] with n hn x
      exact hn (t,x) ht
    · intro n y
      exact ((hU.field_control n).spatial_differentiable t ⟨ht.1,ht.2.trans hτδ⟩ y).hasFDerivAt
    · intro y
      exact hvc.tendsto_at (x := (t,y)) ht
  have hdf (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (x : Space) : fderiv ℝ (E t) x = J (t,x) :=
    (hder t ht x).fderiv
  have hjoint : ContinuousOn (fun q : ℝ × Space => fderiv ℝ (E q.1) q.2) (slab τ) :=
    hcontJ.congr (fun q hq => hdf q.1 hq q.2)
  have hC1 (t : ℝ) (ht : t ∈ Set.Icc 0 τ) : ContDiff ℝ 1 (E t) := by
    apply contDiff_one_iff_fderiv.mpr
    refine ⟨fun x => (hder t ht x).differentiableAt, ?_⟩
    exact hjoint.comp_continuous (continuous_const.prodMk continuous_id) (fun x => ht)
  have hfinal : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ t ∈ Set.Icc 0 τ, ∀ x : Space,
        ‖En n t x-E t x‖ ≤ e ∧ ‖fderiv ℝ (En n t) x-fderiv ℝ (E t) x‖ ≤ e := by
    intro e he
    obtain ⟨N,hN⟩ := hvalues e he
    obtain ⟨N',hN'⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hdu e he)
    refine ⟨max N N', fun n hn t ht x => ⟨hN n ((le_max_left _ _).trans hn) t ht x,?_⟩⟩
    rw [hdf t ht x]
    have hh : ‖fderiv ℝ (En n t) x-J (t,x)‖ < e := by
      simpa only [dist_comm,dist_eq_norm] using hN' n ((le_max_right _ _).trans hn) (t,x) ht
    exact hh.le
  refine ⟨⟨hτ,hcontE,fun t ht x => (hder t ht x).differentiableAt,hjoint,?_,?_⟩,?_,hfinal⟩
  · intro t ht x
    exact le_of_tendsto (hvc.tendsto_at (x := (t,x)) ht |>.norm)
      (Filter.Eventually.of_forall (fun n => (hU.field_control n).field_bound t ⟨ht.1,ht.2.trans hτδ⟩ x))
  · intro t ht x
    rw [hdf t ht x]
    exact le_of_tendsto ((hJ (t,x) ht).norm)
      (Filter.Eventually.of_forall (fun n => (hU.field_control n).derivative_bound t ⟨ht.1,ht.2.trans hτδ⟩ x))
  · intro t ht
    refine ⟨hC1 t ht,fun x => ⟨(hIntegrable t ht x).1,(hIntegrable t ht x).2,?_⟩⟩
    rw [hdf t ht x]
    exact hder t ht x

end HFM.F05

end replay_63

section replay_64
-- MODULE F05LimitTransport


open MeasureTheory Filter
open scoped Topology
namespace HFM.F05
open F04PhaseClamp

/-- Precisely the actual field output of reviewed L11; no regularity of F is assumed. -/
structure ActualLimitFieldData (d : Dynamics) (τ : ℝ) (B L : NNReal)
    (U : ℕ → Distribution) (F : Distribution) : Prop where
  field_control : F04PhaseClamp.PrescribedSlab τ (electricField (physicalPull d F)) B L
  regular : ∀ t ∈ Set.Icc 0 τ,
    ContDiff ℝ 1 (electricField (physicalPull d F) t) ∧
    ∀ x : Space,
      Integrable (fun p : Space => physicalPull d F t (x, p)) ∧
      Integrable (fun y : Space => density (physicalPull d F) t y • coulomb (x - y)) ∧
      HasFDerivAt (electricField (physicalPull d F) t)
        (fderiv ℝ (electricField (physicalPull d F) t) x) x
  convergence : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ t ∈ Set.Icc 0 τ, ∀ x : Space,
      ‖electricField (physicalPull d (U n)) t x -
        electricField (physicalPull d F) t x‖ ≤ ε ∧
      ‖fderiv ℝ (electricField (physicalPull d (U n)) t) x -
        fderiv ℝ (electricField (physicalPull d F) t) x‖ ≤ ε


theorem iteration_limit_prescribed_transport_C1
    (W : Weights) (d : Dynamics) (δ τ M : ℝ) (B L : NNReal)
    (hτ : 0 ≤ τ) (hτδ : τ ≤ δ)
    (f₀ : Phase → ℝ) (U : ℕ → Distribution) (G : ℕ → F04Flow.GlobalField Phase)
    (hU : UniformIterationData W d δ M B L f₀ U G)
    (F : Distribution)
    (hc : ContinuousOn (fun q : ℝ × Phase => F q.1 q.2) (phaseSlab τ))
    (hlim : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Dist0 W τ (U n) F ε)
    (hfield : ActualLimitFieldData d τ B L U F) :
    ∃ Glim : F04Flow.GlobalField Phase,
      (∀ (t : ℝ) (z : Phase), Glim.toFun t z =
        clampedFixedField d (electricField (physicalPull d F)) τ t z) ∧
      (∀ t ∈ Set.Icc 0 τ, ∀ z : Phase, F t z = prescribedTransport Glim f₀ t z) ∧
      ContDiff ℝ 1 (fun q : ℝ × Phase => prescribedTransport Glim f₀ q.1 q.2) ∧
      ContDiffOn ℝ 1 (fun q : ℝ × Phase => F q.1 q.2) (phaseSlab τ) ∧
      FixedDensityControl W τ M F ∧ Bound1 W τ F M ∧
      (∀ t ∈ Set.Icc 0 τ, ∀ z : Phase, 0 ≤ F t z) ∧
      (∀ z : Phase, F 0 z = f₀ z) := by
  classical
  have happrox : ∃ (Glim : F04Flow.GlobalField Phase) (A K : NNReal),
      (∀ (t : ℝ) (z : Phase), Glim.toFun t z =
        clampedFixedField d (electricField (physicalPull d F)) τ t z) ∧
      FlowDerivativeApproximation τ G Glim A K := by
    have hclamp (S : ℝ) (hS : 0 ≤ S) :
        Continuous (clampTime S) ∧
        (∀ t : ℝ, clampTime S t ∈ Set.Icc 0 S) ∧
        (∀ t ∈ Set.Icc 0 S, clampTime S t = t) := by
      refine ⟨(continuous_id.max continuous_const).min continuous_const, ?_, ?_⟩
      · intro t
        exact ⟨le_min (le_max_right t 0) hS, min_le_right _ _⟩
      · intro t ht
        simp only [clampTime, max_eq_left ht.1, min_eq_left ht.2]
    let clampedE (E : ℝ → Space → Space) (S t : ℝ) (x : Space) := E (clampTime S t) x
    have hclamped (S : ℝ) (E : ℝ → Space → Space)
        (B L : NNReal) (hE : PrescribedSlab S E B L) :
        Continuous (fun q : ℝ × Space => clampedE E S q.1 q.2) ∧
        (∀ t : ℝ, Differentiable ℝ (clampedE E S t)) ∧
        Continuous (fun q : ℝ × Space => fderiv ℝ (clampedE E S q.1) q.2) ∧
        (∀ t x, ‖clampedE E S t x‖ ≤ (B : ℝ)) ∧
        (∀ t x, ‖fderiv ℝ (clampedE E S t) x‖ ≤ (L : ℝ)) ∧
        (∀ t ∈ Set.Icc 0 S, ∀ x, clampedE E S t x = E t x) := by
      have hc := hclamp S hE.nonneg
      have hmap : Continuous (fun q : ℝ × Space => (clampTime S q.1, q.2)) :=
        (hc.1.comp continuous_fst).prodMk continuous_snd
      have hrange : ∀ q : ℝ × Space, (clampTime S q.1, q.2) ∈ slab S := by
        intro q
        exact hc.2.1 q.1
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hE.continuous.comp_continuous hmap hrange
      · intro t
        exact hE.spatial_differentiable _ (hc.2.1 t)
      · exact hE.derivative_continuous.comp_continuous hmap hrange
      · intro t x
        exact hE.field_bound _ (hc.2.1 t) x
      · intro t x
        exact hE.derivative_bound _ (hc.2.1 t) x
      · intro t ht x
        dsimp only [clampedE]
        rw [hc.2.2 t ht]
    have hglobal (H : ℝ) (hH : 0 ≤ H) :
        ∃ C : ℝ, 0 < C ∧ ∀ (d : Dynamics) (E : ℝ → Space → Space) (B L : NNReal),
          F04PhaseClamp.PrescribedSlab H E B L →
          ∃ F : F04Flow.GlobalField Phase,
            (∀ (t : ℝ) (z : Phase), F.toFun t z = clampedFixedField d E H t z) ∧
            (∀ t ∈ Set.Icc 0 H, ∀ z : Phase, F.toFun t z = fixedField d E t z) ∧
            (∀ t : ℝ, ContDiff ℝ 1 (F.toFun t)) ∧
            Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) ∧
            (∀ (t : ℝ) (z : Phase), ‖fderiv ℝ (F.toFun t) z‖ ≤ C * (1 + (L : ℝ))) ∧
            (F.K : ℝ) ≤ C * (1 + (L : ℝ)) ∧
            (∀ (t : ℝ) (z : Phase), ‖F.toFun t z‖ ≤ C * (1 + (B : ℝ))) := by
      let C : ℝ := (1 + H) ^ 2
      have hC : 1 ≤ C := by dsimp [C]; nlinarith
      refine ⟨C, by linarith, ?_⟩
      intro d E B L hE
      have hc := hclamp H hH
      have he := hclamped H E B L hE
      let τ := F04PhaseClamp.clampTime H
      let e := clampedE E H
      have ht (t : ℝ) : |τ t| ≤ H := by
        rw [abs_of_nonneg (hc.2.1 t).1]
        exact (hc.2.1 t).2
      have hp (f : ℝ → Phase → Phase)
          (hf : Continuous (fun q : ℝ × Phase => f q.1 q.2))
          (hd : ∀ t, Differentiable ℝ (f t))
          (hD : Continuous (fun q : ℝ × Phase => fderiv ℝ (f q.1) q.2))
          (hn : ∀ t z, ‖fderiv ℝ (f t) z‖ ≤ C * (1 + (L : ℝ)))
          (hv : ∀ t z, ‖f t z‖ ≤ C * (1 + (B : ℝ)))
          (heq : ∀ t z, f t z = clampedFixedField d E H t z) :
          ∃ F : F04Flow.GlobalField Phase,
            (∀ t z, F.toFun t z = clampedFixedField d E H t z) ∧
            (∀ t ∈ Set.Icc 0 H, ∀ z, F.toFun t z = fixedField d E t z) ∧
            (∀ t, ContDiff ℝ 1 (F.toFun t)) ∧
            Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) ∧
            (∀ t z, ‖fderiv ℝ (F.toFun t) z‖ ≤ C * (1 + (L : ℝ))) ∧
            (F.K : ℝ) ≤ C * (1 + (L : ℝ)) ∧
            (∀ t z, ‖F.toFun t z‖ ≤ C * (1 + (B : ℝ))) := by
        let K : NNReal := ⟨C * (1 + (L : ℝ)), by positivity⟩
        have hlip (t : ℝ) : LipschitzWith K (f t) := by
          apply lipschitzWith_of_nnnorm_fderiv_le (hd t)
          intro z
          exact_mod_cast hn t z
        refine ⟨⟨f, hf, K, hlip⟩, heq, ?_, ?_, hD, hn, le_rfl, hv⟩
        · intro t htt z
          change f t z = _
          rw [heq, clampedFixedField, hc.2.2 t htt]
        · intro t
          exact contDiff_one_iff_fderiv.mpr ⟨hd t, hD.comp (continuous_const.prodMk continuous_id)⟩
      cases d with
      | relativistic =>
        let f := F04PhaseClamp.phaseField Dynamics.relativistic e
        have hd (t : ℝ) (z : Phase) := F04PhaseClamp.phaseField_hasFDerivAt Dynamics.relativistic e t (he.2.1 t) z
        have hj := F04PhaseClamp.phaseField_joint_continuity Dynamics.relativistic e he.1 he.2.2.1
        have hl := F04PhaseClamp.phaseField_lipschitz Dynamics.relativistic e L he.2.1 he.2.2.2.2.1
        apply hp f hj.1 (fun t z => (hd t z).1.differentiableAt)
        · convert hj.2 using 1
          funext q
          exact (hd q.1 q.2).2
        · intro t z
          rw [(hd t z).2]
          exact (hl.1 t z).trans (by
            change max (1 : ℝ) (L : ℝ) ≤ C * (1 + (L : ℝ))
            apply max_le <;> nlinarith [L.coe_nonneg])
        · intro t z
          apply max_le
          · exact (F04Velocity.norm_velocity_relativistic_le_one z.2).trans (by nlinarith [B.coe_nonneg])
          · exact (he.2.2.2.1 t z.1).trans (by nlinarith [B.coe_nonneg])
        · intro t z; rfl
      | nonrelativistic =>
        let S (t : ℝ) : Phase →L[ℝ] Space :=
          (ContinuousLinearMap.fst ℝ Space Space) + τ t • (ContinuousLinearMap.snd ℝ Space Space)
        let O (t : ℝ) : Space →L[ℝ] Phase :=
          ((-τ t) • ContinuousLinearMap.id ℝ Space).prod (ContinuousLinearMap.id ℝ Space)
        let f (t : ℝ) (z : Phase) : Phase := O t (e t (S t z))
        let D (t : ℝ) (z : Phase) : Phase →L[ℝ] Phase :=
          (O t).comp ((fderiv ℝ (e t) (S t z)).comp (S t))
        have hs : Continuous S := by
          exact continuous_const.add (hc.1.smul continuous_const)
        have ho : Continuous O := by
          exact (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := Space) (F := Space) (G := Space) ℝ).continuous.comp
            ((hc.1.neg.smul continuous_const).prodMk continuous_const)
        have hmap : Continuous (fun q : ℝ × Phase => (q.1, S q.1 q.2)) :=
          continuous_fst.prodMk ((hs.comp continuous_fst).clm_apply continuous_snd)
        have hfc : Continuous (fun q : ℝ × Phase => f q.1 q.2) :=
          (ho.comp continuous_fst).clm_apply (he.1.comp hmap)
        have hfd (t : ℝ) (z : Phase) : HasFDerivAt (f t) (D t z) z :=
          (O t).hasFDerivAt.comp z (((he.2.1 t) (S t z)).hasFDerivAt.comp z (S t).hasFDerivAt)
        have hDc : Continuous (fun q : ℝ × Phase => D q.1 q.2) :=
          (ho.comp continuous_fst).clm_comp ((he.2.2.1.comp hmap).clm_comp (hs.comp continuous_fst))
        have hsn (t : ℝ) : ‖S t‖ ≤ 1 + H := by
          calc
            ‖S t‖ ≤ ‖ContinuousLinearMap.fst ℝ Space Space‖ +
                ‖τ t • ContinuousLinearMap.snd ℝ Space Space‖ := norm_add_le _ _
            _ ≤ 1 + |τ t| * 1 := add_le_add (ContinuousLinearMap.norm_fst_le ..)
              (by
                rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ..) (abs_nonneg _))
            _ ≤ 1 + H := by simpa using ht t
        have hon (t : ℝ) : ‖O t‖ ≤ 1 + H := by
          rw [ContinuousLinearMap.opNorm_prod]
          apply max_le
          · calc
              _ ≤ ‖-τ t‖ * ‖ContinuousLinearMap.id ℝ Space‖ := norm_smul_le _ _
              _ ≤ H * 1 := mul_le_mul (by simpa using ht t) (ContinuousLinearMap.norm_id_le) (norm_nonneg _) hH
              _ ≤ 1 + H := by linarith
          · exact (ContinuousLinearMap.norm_id_le).trans (by linarith)
        apply hp f hfc (fun t z => (hfd t z).differentiableAt)
        · convert hDc using 1
          funext q
          exact (hfd q.1 q.2).fderiv
        · intro t z
          rw [(hfd t z).fderiv]
          calc
            ‖D t z‖ ≤ ‖O t‖ * (‖fderiv ℝ (e t) (S t z)‖ * ‖S t‖) :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
            _ ≤ (1 + H) * ((L : ℝ) * (1 + H)) := mul_le_mul (hon t)
              (mul_le_mul (he.2.2.2.2.1 t (S t z)) (hsn t) (norm_nonneg _) L.coe_nonneg)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
            _ ≤ C * (1 + (L : ℝ)) := by dsimp [C]; nlinarith [sq_nonneg (1 + H)]
        · intro t z
          calc
            ‖f t z‖ ≤ ‖O t‖ * ‖e t (S t z)‖ := (O t).le_opNorm _
            _ ≤ (1 + H) * (B : ℝ) := mul_le_mul (hon t) (he.2.2.2.1 t (S t z)) (norm_nonneg _) (by positivity)
            _ ≤ C * (1 + (B : ℝ)) := by dsimp [C]; nlinarith [B.coe_nonneg, mul_nonneg hH B.coe_nonneg]
        · intro t z
          rfl
    have hδ : 0 ≤ δ := hτ.trans hτδ
    obtain ⟨Cδ, hCδ, hδreg⟩ := hglobal δ hδ
    obtain ⟨Cτ, hCτ, hτreg⟩ := hglobal τ hτ
    obtain ⟨Glim, heq, hslab, hc1, hDc, hDn, hK, hv⟩ :=
      hτreg d _ B L hfield.field_control
    have hseq : ∀ n, (∀ t z, ‖(G n).toFun t z‖ ≤ Cδ * (1 + (B : ℝ))) ∧
        (∀ t z, ‖fderiv ℝ ((G n).toFun t) z‖ ≤ Cδ * (1 + (L : ℝ))) := by
      intro n
      obtain ⟨Gn, heqn, _, _, _, hdn, _, hvn⟩ := hδreg d _ B L (hU.field_control n)
      have hh : (G n).toFun = Gn.toFun := by funext t z; rw [hU.field_eq, heqn]
      exact hh ▸ ⟨hvn, hdn⟩
    let A : NNReal := ⟨max Cδ Cτ * (1 + (B : ℝ)), by positivity⟩
    let K : NNReal := ⟨max Cδ Cτ * (1 + (L : ℝ)), by positivity⟩
    have hns : ∀ n t z, ‖fderiv ℝ ((G n).toFun t) z‖ ≤ (K : ℝ) := by
      intro n t z
      exact ((hseq n).2 t z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hnl : ∀ t z, ‖fderiv ℝ (Glim.toFun t) z‖ ≤ (K : ℝ) := by
      intro t z
      exact (hDn t z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hnsl : ∀ n t, LipschitzWith K ((G n).toFun t) := by
      intro n t
      apply lipschitzWith_of_nnnorm_fderiv_le ((hU.field_c1 n t).differentiable (by simp))
      intro z
      exact_mod_cast hns n t z
    have hnll : ∀ t, LipschitzWith K (Glim.toFun t) := by
      intro t
      apply lipschitzWith_of_nnnorm_fderiv_le ((hc1 t).differentiable (by simp))
      intro z
      exact_mod_cast hnl t z
    have hconv : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n →
        ∀ t ∈ Set.Icc 0 τ, ∀ z : Phase,
        ‖(G n).toFun t z - Glim.toFun t z‖ ≤ ε ∧
        ‖fderiv ℝ ((G n).toFun t) z - fderiv ℝ (Glim.toFun t) z‖ ≤ ε := by
      intro ε hε
      let Q : ℝ := (1 + τ) ^ 2
      have hQ : 1 ≤ Q := by dsimp [Q]; nlinarith
      obtain ⟨N, hN⟩ := hfield.convergence (ε / Q) (by positivity)
      refine ⟨N, ?_⟩
      intro n hn t ht z
      let E₁ := electricField (physicalPull d (U n))
      let E₂ := electricField (physicalPull d F)
      let S : Phase →L[ℝ] Space := match d with
        | .relativistic => ContinuousLinearMap.fst ℝ Space Space
        | .nonrelativistic => ContinuousLinearMap.fst ℝ Space Space + t • ContinuousLinearMap.snd ℝ Space Space
      let O : Space →L[ℝ] Phase := match d with
        | .relativistic => (0 : Space →L[ℝ] Space).prod (ContinuousLinearMap.id ℝ Space)
        | .nonrelativistic => ((-t) • ContinuousLinearMap.id ℝ Space).prod (ContinuousLinearMap.id ℝ Space)
      have hsn : ‖S‖ ≤ 1 + τ := by
        cases d with
        | relativistic => exact (ContinuousLinearMap.norm_fst_le ..).trans (by linarith)
        | nonrelativistic =>
          calc
            ‖S‖ ≤ ‖ContinuousLinearMap.fst ℝ Space Space‖ + ‖t • ContinuousLinearMap.snd ℝ Space Space‖ := norm_add_le _ _
            _ ≤ 1 + |t| * 1 := add_le_add (ContinuousLinearMap.norm_fst_le ..)
              (by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ..) (abs_nonneg _))
            _ ≤ 1 + τ := by rw [abs_of_nonneg ht.1]; linarith [ht.2]
      have hon : ‖O‖ ≤ 1 + τ := by
        cases d with
        | relativistic =>
          change ‖(0 : Space →L[ℝ] Space).prod (ContinuousLinearMap.id ℝ Space)‖ ≤ _
          rw [ContinuousLinearMap.opNorm_prod]
          exact max_le (by simp; positivity) (ContinuousLinearMap.norm_id_le.trans (by linarith))
        | nonrelativistic =>
          change ‖((-t) • ContinuousLinearMap.id ℝ Space).prod (ContinuousLinearMap.id ℝ Space)‖ ≤ _
          rw [ContinuousLinearMap.opNorm_prod]
          apply max_le
          · calc
              _ ≤ ‖-t‖ * ‖ContinuousLinearMap.id ℝ Space‖ := norm_smul_le _ _
              _ ≤ τ * 1 := mul_le_mul (by simpa [Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2)
                ContinuousLinearMap.norm_id_le (norm_nonneg _) hτ
              _ ≤ 1 + τ := by linarith
          · exact ContinuousLinearMap.norm_id_le.trans (by linarith)
      have hsub : (fun w => (G n).toFun t w - Glim.toFun t w) =
          fun w => O ((E₁ t - E₂ t) (S w)) := by
        funext w
        rw [hU.field_eq, heq]
        simp only [clampedFixedField, (hclamp δ hδ).2.2 t ⟨ht.1, ht.2.trans hτδ⟩,
          (hclamp τ hτ).2.2 t ht]
        cases d <;> simp [fixedField, S, O, E₁, E₂, smul_sub]
      have hd₁ := (hU.field_control n).spatial_differentiable t ⟨ht.1, ht.2.trans hτδ⟩
      have hd₂ := hfield.field_control.spatial_differentiable t ht
      have hfd : HasFDerivAt (fun w => (G n).toFun t w - Glim.toFun t w)
          (O.comp (((fderiv ℝ (E₁ t) (S z)) - (fderiv ℝ (E₂ t) (S z))).comp S)) z := by
        rw [hsub]
        exact O.hasFDerivAt.comp z (((hd₁ (S z)).hasFDerivAt.sub (hd₂ (S z)).hasFDerivAt).comp z S.hasFDerivAt)
      have heD : fderiv ℝ ((G n).toFun t) z - fderiv ℝ (Glim.toFun t) z =
          O.comp (((fderiv ℝ (E₁ t) (S z)) - (fderiv ℝ (E₂ t) (S z))).comp S) := by
        rw [← hfd.fderiv]
        exact (fderiv_sub ((hU.field_c1 n t).differentiable (by simp) z)
          ((hc1 t).differentiable (by simp) z)).symm
      have hb := hN n hn t ht (S z)
      constructor
      · change ‖(fun w => (G n).toFun t w - Glim.toFun t w) z‖ ≤ _
        rw [hsub]
        calc
          _ ≤ ‖O‖ * ‖E₁ t (S z) - E₂ t (S z)‖ := O.le_opNorm _
          _ ≤ (1 + τ) * (ε / Q) := mul_le_mul hon hb.1 (norm_nonneg _) (by positivity)
          _ ≤ Q * (ε / Q) := mul_le_mul_of_nonneg_right (by dsimp [Q]; nlinarith) (by positivity)
          _ = ε := mul_div_cancel₀ _ (by positivity)
      · rw [heD]
        calc
          _ ≤ ‖O‖ * (‖fderiv ℝ (E₁ t) (S z) - fderiv ℝ (E₂ t) (S z)‖ * ‖S‖) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
          _ ≤ (1 + τ) * ((ε / Q) * (1 + τ)) := mul_le_mul hon
            (mul_le_mul hb.2 hsn (norm_nonneg _) (by positivity))
            (by positivity) (by positivity)
          _ = ε := by field_simp [Q]; ring
    refine ⟨Glim, A, K, heq, ?_⟩
    refine {
      horizon_nonneg := hτ, sequence_value_bound := ?_, limit_value_bound := ?_,
      sequence_lipschitz := hnsl, limit_lipschitz := hnll, value_convergence := ?_,
      sequence_c1 := hU.field_c1, limit_c1 := hc1,
      sequence_derivative_continuous := hU.field_derivative_continuous,
      limit_derivative_continuous := hDc, sequence_derivative_bound := hns,
      limit_derivative_bound := hnl, derivative_convergence := ?_ }
    · intro n t z
      exact ((hseq n).1 t z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · intro t z
      exact (hv t z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hconv (ε / 2) (by positivity)
      filter_upwards [Filter.eventually_atTop.2 ⟨N, fun n hn => hn⟩] with n hn
      intro q hq
      rw [dist_comm, dist_eq_norm]
      exact ((hN n hn q.1 hq q.2).1).trans_lt (by linarith)
    · intro S hS
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hconv (ε / 2) (by positivity)
      filter_upwards [Filter.eventually_atTop.2 ⟨N, fun n hn => hn⟩] with n hn
      intro q hq
      rw [dist_comm, dist_eq_norm]
      exact ((hN n hn q.1 hq.1 q.2).2).trans_lt (by linarith)
  obtain ⟨Glim,A,K,hGlim,h⟩ := happrox
  have hflow_limit : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ∀ t ∈ Set.Icc 0 τ, ∀ z : Phase, ∀ r ∈ Set.Icc 0 t,
        ‖F04Flow.flow (G n) r t z-F04Flow.flow Glim r t z‖ ≤ δ := by
    intro δ hδ
    let M : ℝ := (K : ℝ)+1
    let D := (Real.exp (M*τ)-1)/M
    have hM : 0 < M := by dsimp [M]; positivity
    have hD : 0 ≤ D := div_nonneg
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hM.le h.horizon_nonneg))) hM.le
    let μ := δ/(D+1)
    have hμ : 0 < μ := div_pos hδ (by linarith)
    have he := (Metric.tendstoUniformlyOn_iff.1 h.value_convergence) μ hμ
    filter_upwards [he] with n hn
    intro t ht z r hr
    let R (u : ℝ) := F04Flow.flow (G n) u t z-F04Flow.flow Glim u t z
    let E (u : ℝ) := (G n).toFun u (F04Flow.flow (G n) u t z)-Glim.toFun u (F04Flow.flow Glim u t z)
    have hd (u : ℝ) : HasDerivAt R (E u) u :=
      ((F04Flow.flow_trajectory (G n) t z).2 u).sub ((F04Flow.flow_trajectory Glim t z).2 u)
    have hzero : R t = 0 := by simp [R,F04Flow.flow_initial]
    have hcont : Continuous R := continuous_iff_continuousAt.mpr (fun u => (hd u).continuousAt)
    have hforce (u : ℝ) (hu : u ∈ Set.Icc 0 t) : ‖E u‖ ≤ M*‖R u‖+μ := by
      have huH : u ∈ Set.Icc 0 τ := ⟨hu.1,hu.2.trans ht.2⟩
      have herr : ‖(G n).toFun u (F04Flow.flow Glim u t z)-Glim.toFun u (F04Flow.flow Glim u t z)‖ ≤ μ := by
        simpa only [dist_eq_norm,norm_sub_rev] using (hn (u,F04Flow.flow Glim u t z) huH).le
      have hl := (h.sequence_lipschitz n u).norm_sub_le
        (F04Flow.flow (G n) u t z) (F04Flow.flow Glim u t z)
      have hb := norm_sub_le_norm_sub_add_norm_sub
        ((G n).toFun u (F04Flow.flow (G n) u t z))
        ((G n).toFun u (F04Flow.flow Glim u t z)) (Glim.toFun u (F04Flow.flow Glim u t z))
      change ‖E u‖ ≤ _ at hb
      dsimp [R,E,M] at *
      nlinarith [norm_nonneg (F04Flow.flow (G n) u t z-F04Flow.flow Glim u t z)]
    have hdneg (u : ℝ) : HasDerivAt (fun u => R (-u)) (-E (-u)) u := by
      simpa only [Function.comp_def,neg_one_smul] using (hd (-u)).scomp u (hasDerivAt_neg u)
    have hg := norm_le_gronwallBound_of_norm_deriv_right_le
      (K := M) (ε := μ) (δ := 0)
      ((hcont.comp continuous_neg).continuousOn : ContinuousOn (fun u => R (-u)) (Set.Icc (-t) (-r)))
      (fun u _ => (hdneg u).hasDerivWithinAt)
      (by simpa using (show ‖R t‖ ≤ 0 by rw [hzero]; simp))
      (fun u hu => by rw [norm_neg]; exact hforce (-u) ⟨by linarith [hu.2,hr.1],by linarith [hu.1]⟩)
      (-r) (show -r ∈ Set.Icc (-t) (-r) from ⟨by linarith [hr.2],le_rfl⟩)
    simp only [Function.comp_def,neg_neg] at hg
    have hh : t-r ≤ τ := by linarith [ht.2,hr.1]
    calc
      ‖F04Flow.flow (G n) r t z-F04Flow.flow Glim r t z‖ ≤ gronwallBound 0 M μ (t-r) := by
        simpa only [R,sub_neg_eq_add,neg_add_eq_sub] using hg
      _ ≤ gronwallBound 0 M μ τ := (gronwallBound_mono (δ := 0) (K := M) (ε := μ)
        (by norm_num) hμ.le hM.le) hh
      _ = μ*D := by rw [gronwallBound_of_K_ne_0 hM.ne']; dsimp [D]; ring
      _ ≤ δ := by
        have he : μ*(D+1)=δ := by dsimp [μ]; field_simp
        nlinarith
  have hv (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (z : Phase) :
      Tendsto (fun n => F04Flow.flow (G n) 0 t z) atTop (𝓝 (F04Flow.flow Glim 0 t z)) := by
    apply Metric.tendsto_atTop.mpr
    intro e he
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hflow_limit (e/2) (by positivity))
    exact ⟨N,fun n hn => by rw [dist_eq_norm]; exact (hN n hn t ht z 0 ⟨le_rfl,ht.1⟩).trans_lt (by linarith)⟩
  have hd := backward_label_derivative_tendsto_uniformly τ G Glim A K h
  have hdd (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (z : Phase) :
      Tendsto (fun n => fderiv ℝ (fun y => F04Flow.flow (G n) 0 t y) z) atTop
        (𝓝 (fderiv ℝ (fun y => F04Flow.flow Glim 0 t y) z)) := by
    exact (hd.2.2 {z} (isCompact_singleton)).tendsto_at (x := (t,z)) ⟨ht,Set.mem_singleton z⟩
  have hδ : 0 ≤ δ := hτ.trans hτδ
  have hzero : U 0 0 = f₀ := funext (fun z => hU.zeroth 0 z)
  have hf₀ : ContDiff ℝ 1 f₀ := by
    rw [← hzero]
    exact (hU.control 0).c1 0 ⟨le_rfl,hδ⟩
  have hb := F04BackwardFlow.contDiff_backward_label Glim
    (fun t => (h.limit_c1 t).differentiable (by norm_num))
    h.limit_derivative_continuous K h.limit_derivative_bound
  let V := prescribedTransport Glim f₀
  have hreg : ContDiff ℝ 1 (fun q : ℝ × Phase => V q.1 q.2) := hf₀.comp hb
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (z : Phase) :
      Tendsto (fun n => U n t z) atTop (𝓝 (F t z)) := by
    apply Metric.tendsto_atTop.mpr
    intro e he
    obtain ⟨N,hN⟩ := hlim (e/(2*(|F05WeightLogDisplacement.phaseWeight W z|+1))) (by positivity)
    refine ⟨N,fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hh := (hN n hn).2 t ht z
    have hdv : e/(2*(|F05WeightLogDisplacement.phaseWeight W z|+1))*
        |F05WeightLogDisplacement.phaseWeight W z| < e := by
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ (by positivity : 0 < 2*(|F05WeightLogDisplacement.phaseWeight W z|+1))).2
      nlinarith [abs_nonneg (F05WeightLogDisplacement.phaseWeight W z)]
    exact (hh.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))).trans_lt hdv
  have heq (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (z : Phase) : F t z = V t z := by
    have h1 := (hpoint t ht z).comp (tendsto_add_atTop_nat 1)
    have h2 := hf₀.continuous.continuousAt.tendsto.comp (hv t ht z)
    apply tendsto_nhds_unique h1
    simpa only [Function.comp_def,hU.successor,prescribedTransport,V] using h2
  have hslice (t : ℝ) (ht : t ∈ Set.Icc 0 τ) : F t = V t := funext (heq t ht)
  have hFd (t : ℝ) (ht : t ∈ Set.Icc 0 τ) : ContDiff ℝ 1 (F t) := by
    rw [hslice t ht]
    exact hreg.comp (contDiff_const.prodMk contDiff_id)
  have hdfn (n : ℕ) (t : ℝ) (z : Phase) :
      fderiv ℝ (U (n+1) t) z = (fderiv ℝ f₀ (F04Flow.flow (G n) 0 t z)).comp
        (fderiv ℝ (fun y => F04Flow.flow (G n) 0 t y) z) := by
    have hh := ((hf₀.differentiable (by norm_num) _).hasFDerivAt.comp z (hd.1 n t z)).fderiv
    have he : U (n+1) t = fun z => f₀ (F04Flow.flow (G n) 0 t z) := funext (hU.successor n t)
    rw [he];exact hh
  have hdfl (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (z : Phase) :
      fderiv ℝ (F t) z = (fderiv ℝ f₀ (F04Flow.flow Glim 0 t z)).comp
        (fderiv ℝ (fun y => F04Flow.flow Glim 0 t y) z) := by
    rw [hslice t ht]
    exact ((hf₀.differentiable (by norm_num) _).hasFDerivAt.comp z (hd.2.1 t z)).fderiv
  have hdft (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (z : Phase) :
      Tendsto (fun n => fderiv ℝ (U (n+1) t) z) atTop (𝓝 (fderiv ℝ (F t) z)) := by
    simp only [hdfn,hdfl t ht z]
    have hh : Continuous (fun q : (Phase →L[ℝ] ℝ) × (Phase →L[ℝ] Phase) => q.1.comp q.2) :=
      continuous_fst.clm_comp continuous_snd
    simpa only [Function.comp_def] using hh.continuousAt.tendsto.comp
      (((contDiff_one_iff_fderiv.mp hf₀).2.continuousAt.tendsto.comp (hv t ht z)).prodMk_nhds (hdd t ht z))
  have hbound (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (z : Phase) :
      |F t z|+‖fderiv ℝ (F t) z‖ ≤ M*F05WeightLogDisplacement.phaseWeight W z := by
    have hl := ((hpoint t ht z).comp (tendsto_add_atTop_nat 1)).abs.add (hdft t ht z).norm
    exact le_of_tendsto hl (Filter.Eventually.of_forall (fun n =>
      (hU.control (n+1)).bound t ⟨ht.1,ht.2.trans hτδ⟩ z))
  have hdiffV : Continuous (fun q : ℝ × Phase => fderiv ℝ (V q.1) q.2) := by
    have hc := (contDiff_one_iff_fderiv.mp hreg).2
    have he (q : ℝ × Phase) : fderiv ℝ (V q.1) q.2 =
        (fderiv ℝ (fun q : ℝ × Phase => V q.1 q.2) q).comp (ContinuousLinearMap.inr ℝ ℝ Phase) := by
      convert ((hreg.differentiable (by norm_num) q).hasFDerivAt.comp q.2
        ((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) q.2))).fderiv using 1 <;> rfl
    simp_rw [he]
    exact hc.clm_comp continuous_const
  have hcontF : ContinuousOn (fun q : ℝ × Phase => F q.1 q.2) (phaseSlab τ) := hc
  have hdcontF : ContinuousOn (fun q : ℝ × Phase => fderiv ℝ (F q.1) q.2) (phaseSlab τ) := by
    apply hdiffV.continuousOn.congr
    intro q hq
    dsimp only
    rw [hslice q.1 hq]
  refine ⟨Glim,hGlim,heq,hreg,?_,?_,?_,?_,?_⟩
  · apply hreg.contDiffOn.congr
    intro q hq
    exact heq q.1 hq q.2
  · exact ⟨(hU.control 0).mass_nonneg,hFd,hcontF,hdcontF,hbound⟩
  · exact ⟨(hU.control 0).mass_nonneg,hbound⟩
  · intro t ht z
    exact ge_of_tendsto (hpoint t ht z) (Filter.Eventually.of_forall (fun n => hU.nonneg n t ⟨ht.1,ht.2.trans hτδ⟩ z))
  · intro z
    exact tendsto_nhds_unique (hpoint 0 ⟨le_rfl,hτ⟩ z)
      (by simpa only [hU.initial] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => f₀ z) atTop (𝓝 (f₀ z))))

end HFM.F05

end replay_64

section replay_65
-- MODULE F05LocalClassicalAssembly


open MeasureTheory Filter
namespace HFM.F05
open F05WeightLogDisplacement

theorem local_classical_of_selfconsistent_prescribed_transport
    (W : Weights) (d : Dynamics) (τ M : ℝ) (B L : NNReal) (hτ : 0 < τ)
    (f₀ : Phase → ℝ) (hf₀ : ContDiff ℝ 1 f₀) (hf₀_nonneg : ∀ z : Phase, 0 ≤ f₀ z)
    (F : Distribution) (Glim : F04Flow.GlobalField Phase)
    (hG : ∀ (t : ℝ) (z : Phase), Glim.toFun t z =
      clampedFixedField d (electricField (physicalPull d F)) τ t z)
    (hFV : ∀ t ∈ Set.Icc 0 τ, ∀ z : Phase, F t z = prescribedTransport Glim f₀ t z)
    (hV_c1 : ContDiff ℝ 1 (fun q : ℝ × Phase => prescribedTransport Glim f₀ q.1 q.2))
    (hbound : Bound1 W τ F M)
    (hfield : F04PhaseClamp.PrescribedSlab τ (electricField (physicalPull d F)) B L)
    (hconvergence : ∀ t ∈ Set.Icc 0 τ, ∀ x : Space,
      Integrable (fun p : Space => physicalPull d F t (x, p)) ∧
      Integrable (fun y : Space => density (physicalPull d F) t y • coulomb (x - y))) :
    Evolution.LocalClassical W d f₀ τ (physicalPull d (prescribedTransport Glim f₀)) := by
  have hweighted (W : Weights) (H : ℝ) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : Dynamics) (F : Distribution) (M : ℝ), 0 ≤ M →
      (∀ t ∈ Set.Icc 0 H, ContDiff ℝ 1 (F t)) →
      (∀ t ∈ Set.Icc 0 H, ∀ z : Phase,
        |F t z| + ‖fderiv ℝ (F t) z‖ ≤ M * phaseWeight W z) →
      ∀ t ∈ Set.Icc 0 H,
        ContDiff ℝ 1 (physicalPull d F t) ∧ ∀ z : Phase,
          firstOrderSize (physicalPull d F t) z ≤
            C * M * transportedWeight W d t z := by
    obtain ⟨A,hA,hsize⟩ := firstOrderSize_operator_equivalent
    obtain ⟨K,hK,hw⟩ := phaseWeight_displacement W
    have he : 0 < Real.exp (K * H) := Real.exp_pos _
    have hL : 0 < 1 + H := by linarith
    refine ⟨A * (1 + H) * Real.exp (K * H), mul_pos (mul_pos hA hL) he, ?_⟩
    intro d F M hM hc hb t ht
    let S : Phase →L[ℝ] Phase := match d with
      | .relativistic => ContinuousLinearMap.id ℝ Phase
      | .nonrelativistic =>
        ((ContinuousLinearMap.fst ℝ Space Space) - t • ContinuousLinearMap.snd ℝ Space Space).prod
          (ContinuousLinearMap.snd ℝ Space Space)
    have hS : ‖S‖ ≤ 1 + H := by
      apply ContinuousLinearMap.opNorm_le_bound S (by positivity)
      intro z
      cases d with
      | relativistic => simp only [S, ContinuousLinearMap.id_apply]; nlinarith [norm_nonneg z]
      | nonrelativistic =>
        change ‖(z.1 - t • z.2, z.2)‖ ≤ (1 + H) * ‖z‖
        rw [Prod.norm_def, max_le_iff]
        have h1 := norm_fst_le z
        have h2 := norm_snd_le z
        have hn := norm_sub_le z.1 (t • z.2)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at hn
        constructor <;> nlinarith [norm_nonneg z.2, norm_nonneg z, ht.1, ht.2]
    have hpull : physicalPull d F t = (F t) ∘ S := by cases d <;> rfl
    have hc' : ContDiff ℝ 1 (physicalPull d F t) := by
      rw [hpull]; exact (hc t ht).comp S.contDiff
    refine ⟨hc', ?_⟩
    intro z
    have hd := ((hc t ht).differentiable (by norm_num) (S z)).hasFDerivAt.comp z S.hasFDerivAt
    have hf : fderiv ℝ (physicalPull d F t) z = (fderiv ℝ (F t) (S z)).comp S := by
      rw [hpull]; exact hd.fderiv
    have hnorm : |physicalPull d F t z| + ‖fderiv ℝ (physicalPull d F t) z‖ ≤
        (1 + H) * (|F t (S z)| + ‖fderiv ℝ (F t) (S z)‖) := by
      rw [hf, hpull, Function.comp_apply]
      have hh := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ (F t) (S z)) S
      have hh' := mul_le_mul_of_nonneg_left hS (norm_nonneg (fderiv ℝ (F t) (S z)))
      nlinarith [abs_nonneg (F t (S z))]
    have hweight : phaseWeight W (S z) ≤ Real.exp (K * H) * transportedWeight W d t z := by
      let q : Phase := (z.1 - t • velocity d z.2, z.2)
      have hq : phaseWeight W q = transportedWeight W d t z := rfl
      have hdist : ‖S z - q‖ ≤ H := by
        cases d with
        | relativistic =>
          have heq : S z - q = (t • velocity .relativistic z.2, 0) := by
            simp only [S, ContinuousLinearMap.id_apply, q, Prod.sub_def]; ext <;> simp
          rw [heq, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), norm_smul,
            Real.norm_eq_abs, abs_of_nonneg ht.1]
          have hv := F04Velocity.norm_velocity_relativistic_le_one z.2
          nlinarith [ht.1, ht.2]
        | nonrelativistic =>
          have heq : S z = q := rfl
          rw [heq, sub_self, norm_zero]; exact hH
      have hh := hw q (S z)
      have hex := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdist hK)
      have hp := (phaseWeight_positive_contDiff W).2 q
      exact hh.trans (by rw [← hq]; exact mul_le_mul_of_nonneg_right hex hp.le)
    have hh := (hsize _ hc' z).1
    have hbase := hb t ht (S z)
    have hbound := hnorm.trans (mul_le_mul_of_nonneg_left hbase hL.le)
    have hwM := mul_le_mul_of_nonneg_left hweight hM
    calc
      firstOrderSize (physicalPull d F t) z ≤ A * ((1 + H) * (M * phaseWeight W (S z))) :=
        hh.trans (mul_le_mul_of_nonneg_left hbound hA.le)
      _ ≤ A * ((1 + H) * (M * (Real.exp (K * H) * transportedWeight W d t z))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwM hL.le) hA.le
      _ = _ := by ring
  let V := prescribedTransport Glim f₀
  let E := electricField (physicalPull d F)
  have hc : ContDiff ℝ 1 (fun q : ℝ × Phase => V q.1 q.2) := hV_c1
  have hfixed (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (z : Phase) :
      Glim.toFun t z = fixedField d E t z := by
    rw [hG,clampedFixedField,(F04PhaseClamp.clampTime_properties τ hτ.le).2.2 t ht]
  have htime (t : ℝ) (z : Phase) : HasDerivAt (fun r => V r z)
      (-(fderiv ℝ (V t) z) (Glim.toFun t z)) t := by
    let A := fderiv ℝ (fun q : ℝ × Phase => V q.1 q.2) (t,z)
    have hA : HasFDerivAt (fun q : ℝ × Phase => V q.1 q.2) A (t,z) :=
      (hc.differentiable (by norm_num) (t,z)).hasFDerivAt
    have hs := hA.comp z ((hasFDerivAt_const (𝕜 := ℝ) t z).prodMk (hasFDerivAt_id z))
    have hsapp (v : Phase) : fderiv ℝ (V t) z v = A (0,v) := by
      rw [show V t = (fun q : ℝ × Phase => V q.1 q.2) ∘ Prod.mk t from rfl,hs.fderiv]
      rfl
    have hts := hA.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
    have hAA : HasFDerivAt (fun q : ℝ × Phase => V q.1 q.2) A
        (t,F04Flow.flow Glim t t z) := by simpa only [F04Flow.flow_initial] using hA
    have htraj := hAA.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk ((F04Flow.flow_trajectory Glim t z).2 t))
    rw [F04Flow.flow_initial] at htraj
    have he : (fun r => V r (F04Flow.flow Glim r t z)) = fun _ => V t z := by
      funext r
      simp only [V,prescribedTransport,F04Flow.flow_evolution]
    change HasDerivAt (fun r => V r (F04Flow.flow Glim r t z)) (A (1,Glim.toFun t z)) t at htraj
    rw [he] at htraj
    have hz : A (1,Glim.toFun t z) = 0 := htraj.unique (hasDerivAt_const t (V t z))
    have hsum : A (1,Glim.toFun t z) = A (1,0)+A (0,Glim.toFun t z) := by rw [←map_add];simp
    rw [hsum] at hz
    rw [hsapp]
    have hh : A (1,0) = -A (0,Glim.toFun t z) := by linarith
    rw [← hh]
    exact hts
  have hpde (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (x p : Space) :
      HasDerivAt (fun r : ℝ => physicalPull d (V) r (x,p))
        (-(fderiv ℝ (physicalPull d (V) t) (x,p))
          (velocity d p, E t x)) t := by
    cases d with
    | relativistic =>
      change HasDerivAt (fun r => V r (x,p))
        (-(fderiv ℝ (V t) (x,p)) (velocity .relativistic p,E t x)) t
      simpa only [hfixed t ht, fixedField] using htime t (x,p)
    | nonrelativistic =>
      let z : Phase := (x - t • p, p)
      let A := fderiv ℝ (fun q : ℝ × Phase => V q.1 q.2) (t,z)
      have hA : HasFDerivAt (fun q : ℝ × Phase => V q.1 q.2)
          A (t,z) := (hc.differentiable (by norm_num)).differentiableAt.hasFDerivAt
      have hs := hA.comp z ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))
      have hsapp (v : Phase) : fderiv ℝ (V t) z v = A (0,v) := by
        change (fderiv ℝ ((fun q : ℝ × Phase => V q.1 q.2) ∘
          Prod.mk t) z) v = A (0,v)
        rw [hs.fderiv]
        rfl
      have hts := hA.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
      have hzero : A (1,0) = - A (0,(-t • E t x, E t x)) := by
        have hh := hts.unique (htime t z)
        change A (1,0) = -(fderiv ℝ (V t) z) (Glim.toFun t z) at hh
        rw [hsapp, hfixed t ht] at hh
        simpa [fixedField, z] using hh
      have hpath : HasDerivAt (fun r : ℝ => (r, (x-r • p,p))) (1,(-p,0)) t := by
        simpa using (hasDerivAt_id t).prodMk
          (((hasDerivAt_const t x).sub ((hasDerivAt_id t).smul_const p)).prodMk
            (hasDerivAt_const t p))
      have htp := hA.comp_hasDerivAt t hpath
      have hsp := hA.comp (x,p) ((hasFDerivAt_const t (x,p)).prodMk
        (((hasFDerivAt_fst (𝕜 := ℝ) (p := (x,p))).sub ((hasFDerivAt_snd (𝕜 := ℝ) (p := (x,p))).const_smul t)).prodMk
          (hasFDerivAt_snd (𝕜 := ℝ) (p := (x,p)))))
      change HasFDerivAt (fun y : Phase => V t
        (y.1-t • y.2,y.2)) _ (x,p) at hsp
      have hspapp : fderiv ℝ (physicalPull .nonrelativistic (V) t)
          (x,p) (p,E t x) = A (0,(p-t • E t x,E t x)) := by
        rw [show (physicalPull .nonrelativistic (V) t) =
          (fun y : Phase => V t (y.1-t • y.2,y.2)) from rfl,
          hsp.fderiv]
        rfl
      have hvec : ((1:ℝ),(-p,0)) + (0,(p-t • E t x,E t x)) =
          (1,0) + (0,(-t • E t x,E t x)) := by
        ext <;> simp
        all_goals module
      have hsum := congrArg A hvec
      simp only [map_add] at hsum
      rw [hzero] at hsum
      have hval : A (1,(-p,0)) = - A (0,(p-t • E t x,E t x)) := by linarith
      change HasDerivAt (fun r : ℝ => V r (x-r • p,p))
        (-(fderiv ℝ (physicalPull .nonrelativistic (V) t)
          (x,p)) (p,E t x)) t
      rw [hspapp]
      rw [hval] at htp
      exact htp
  have hphysc : ContDiff ℝ 1 (fun q : ℝ × Phase => physicalPull d V q.1 q.2) := by
    cases d with
    | relativistic => exact hc
    | nonrelativistic => exact hc.comp (contDiff_fst.prodMk
        ((contDiff_snd.fst.sub (contDiff_fst.smul contDiff_snd.snd)).prodMk contDiff_snd.snd))
  have hslice (t : ℝ) (ht : t ∈ Set.Icc 0 τ) : F t = V t := funext (hFV t ht)
  have hphys (t : ℝ) (ht : t ∈ Set.Icc 0 τ) : physicalPull d V t = physicalPull d F t := by
    funext z
    cases d <;> simp only [physicalPull,hslice t ht]
  have hE (t : ℝ) (ht : t ∈ Set.Icc 0 τ) : electricField (physicalPull d V) t = E t := by
    funext x
    simp only [E,electricField,density,hphys t ht]
  have hnorm (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (z : Phase) :
      |V t z|+‖fderiv ℝ (V t) z‖ ≤ M*phaseWeight W z := by
    rw [← hslice t ht]
    exact hbound.2 t ht z
  have hVc (t : ℝ) (_ht : t ∈ Set.Icc 0 τ) : ContDiff ℝ 1 (V t) :=
    hc.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨C,hC,hweight⟩ := hweighted W τ hτ.le
  have hw := hweight d V M hbound.1 hVc hnorm
  refine ⟨hτ,hphysc.contDiffOn,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t _ z
    cases d <;> exact hf₀_nonneg _
  · intro z
    cases d <;> simp [physicalPull,prescribedTransport,F04Flow.flow_initial]
  · intro t ht x
    have ht' : t ∈ Set.Icc 0 τ := ⟨ht.1,ht.2.le⟩
    change Integrable (fun p : Space => physicalPull d V t (x,p))
    rw [hphys t ht']
    exact (hconvergence t ht' x).1
  · intro t ht x
    have ht' : t ∈ Set.Icc 0 τ := ⟨ht.1,ht.2.le⟩
    change Integrable (fun y : Space => density (physicalPull d V) t y • coulomb (x-y))
    simp only [density,hphys t ht']
    exact (hconvergence t ht' x).2
  · intro t ht
    have ht' : t ∈ Set.Icc 0 τ := ⟨ht.1,ht.2.le⟩
    rw [hE t ht']
    exact hfield.spatial_differentiable t ht'
  · intro t ht x p
    have ht' : t ∈ Set.Icc 0 τ := ⟨ht.1,ht.2.le⟩
    rw [(hpde t ht' x p).hasDerivWithinAt.derivWithin
      ((uniqueDiffWithinAt_Ici t).mono (Set.Ici_subset_Ici.mpr ht'.1)),hE t ht']
    exact neg_add_cancel _
  · intro S hS
    refine ⟨C*M,mul_nonneg hC.le hbound.1,fun t ht z => ?_⟩
    exact (hw t ⟨ht.1,ht.2.trans hS.2.le⟩).2 z
  · intro S hS
    apply (hfield.continuous.mono (fun q hq => ⟨hq.1,hq.2.trans hS.2.le⟩)).congr
    intro q hq
    exact congrFun (hE q.1 ⟨hq.1,hq.2.trans hS.2.le⟩) q.2
  · intro S hS
    apply (hfield.derivative_continuous.mono (fun q hq => ⟨hq.1,hq.2.trans hS.2.le⟩)).congr
    intro q hq
    dsimp [spatialFieldDerivative]
    rw [hE q.1 ⟨hq.1,hq.2.trans hS.2.le⟩]
  · intro S hS
    refine ⟨max (B:ℝ) (L:ℝ),fun t ht x => ?_⟩
    have ht' : t ∈ Set.Icc 0 τ := ⟨ht.1,ht.2.trans hS.2.le⟩
    dsimp [spatialFieldDerivative]
    rw [hE t ht']
    exact ⟨(hfield.field_bound t ht' x).trans (le_max_left _ _),
      (hfield.derivative_bound t ht' x).trans (le_max_right _ _)⟩

end HFM.F05

end replay_65

section replay_66
-- MODULE F05PhysicalToFixed


namespace HFM.F05
open F05WeightLogDisplacement

theorem physical_to_fixed_operator_control (W : Weights) (H : ℝ) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : Dynamics) (F : Distribution) (M : ℝ), 0 ≤ M →
      (∀ t ∈ Set.Icc 0 H, ContDiff ℝ 1 (physicalPull d F t)) →
      (∀ t ∈ Set.Icc 0 H, ∀ z : Phase,
        firstOrderSize (physicalPull d F t) z ≤ M * transportedWeight W d t z) →
      ∀ t ∈ Set.Icc 0 H,
        ContDiff ℝ 1 (F t) ∧ ∀ z : Phase,
          |F t z| + ‖fderiv ℝ (F t) z‖ ≤ C * M * phaseWeight W z := by
  obtain ⟨c, hc, hnorm⟩ := firstOrderSize_operator_equivalent
  obtain ⟨K, hK, hw⟩ := phaseWeight_displacement W
  have hpos (z : Phase) : 0 < phaseWeight W z := (phaseWeight_positive_contDiff W).2 z
  have hexp : 1 ≤ Real.exp (K * H) := Real.one_le_exp (mul_nonneg hK hH)
  refine ⟨c * (1 + H) * Real.exp (K * H), by positivity, ?_⟩
  intro d F M hM hC hbound t ht
  cases d with
  | relativistic =>
    have hg : ContDiff ℝ 1 (F t) := hC t ht
    refine ⟨hg, ?_⟩
    intro z
    have hz := (hpos z).le
    have hb := (hnorm (F t) hg z).2.trans (mul_le_mul_of_nonneg_left (hbound t ht z) hc.le)
    have hdist : ‖((z.1 - t • velocity .relativistic z.2, z.2) : Phase) - z‖ ≤ H := by
      change max ‖z.1 - t • velocity .relativistic z.2 - z.1‖ ‖z.2 - z.2‖ ≤ H
      simp only [sub_self, norm_zero, max_eq_left (norm_nonneg _)]
      rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs]
      calc
        |t| * ‖velocity .relativistic z.2‖ ≤ H * 1 :=
          mul_le_mul (by simpa [abs_of_nonneg ht.1] using ht.2)
            (F04Velocity.norm_velocity_relativistic_le_one z.2) (norm_nonneg _) hH
        _ = H := mul_one H
    have hweight : transportedWeight W .relativistic t z ≤ Real.exp (K * H) * phaseWeight W z := by
      apply (hw z (z.1 - t • velocity .relativistic z.2, z.2)).trans
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdist hK)) (hpos z).le
    calc
      |F t z| + ‖fderiv ℝ (F t) z‖ ≤ c * (M * transportedWeight W .relativistic t z) := hb
      _ ≤ c * (M * (Real.exp (K * H) * phaseWeight W z)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hweight hM) hc.le
      _ ≤ c * (1 + H) * Real.exp (K * H) * M * phaseWeight W z := by
        nlinarith [mul_nonneg hH (show 0 ≤ c * M * Real.exp (K * H) * phaseWeight W z by positivity)]
  | nonrelativistic =>
    let S : Phase →L[ℝ] Space := ContinuousLinearMap.fst ℝ Space Space + t • ContinuousLinearMap.snd ℝ Space Space
    let T : Phase →L[ℝ] Phase := S.prod (ContinuousLinearMap.snd ℝ Space Space)
    let g := physicalPull Dynamics.nonrelativistic F t
    have hg : ContDiff ℝ 1 g := hC t ht
    have heq : F t = g ∘ T := by
      funext z
      simp [g, physicalPull, T, S]
    have hf : ContDiff ℝ 1 (F t) := by rw [heq]; exact hg.comp T.contDiff
    have hT : ‖T‖ ≤ 1 + H := by
      rw [ContinuousLinearMap.opNorm_prod]
      apply max_le
      · calc
          ‖S‖ ≤ ‖ContinuousLinearMap.fst ℝ Space Space‖ + ‖t • ContinuousLinearMap.snd ℝ Space Space‖ := norm_add_le _ _
          _ ≤ 1 + |t| * 1 := add_le_add (ContinuousLinearMap.norm_fst_le ..) (by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ..) (abs_nonneg _))
          _ ≤ 1 + H := by simpa [abs_of_nonneg ht.1] using ht.2
      · exact (ContinuousLinearMap.norm_snd_le ..).trans (by linarith)
    refine ⟨hf, ?_⟩
    intro z
    have hz := (hpos z).le
    have hd : fderiv ℝ (F t) z = (fderiv ℝ g (T z)).comp T := by
      rw [heq]
      exact (((hg.differentiable (by norm_num)) (T z)).hasFDerivAt.comp z T.hasFDerivAt).fderiv
    have hwT : transportedWeight W .nonrelativistic t (T z) = phaseWeight W z := by
      simp [transportedWeight, phaseWeight, velocity, T, S]
    have hb : |g (T z)| + ‖fderiv ℝ g (T z)‖ ≤ c * (M * phaseWeight W z) := by
      exact (hnorm g hg (T z)).2.trans (by
        rw [← hwT]
        exact mul_le_mul_of_nonneg_left (hbound t ht (T z)) hc.le)
    calc
      |F t z| + ‖fderiv ℝ (F t) z‖ ≤ (1 + H) * (|g (T z)| + ‖fderiv ℝ g (T z)‖) := by
        rw [hd, congrFun heq z, Function.comp_apply]
        have hn := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ g (T z)) T).trans
          (mul_le_mul_of_nonneg_left hT (norm_nonneg _))
        nlinarith [mul_nonneg hH (abs_nonneg (g (T z)))]
      _ ≤ (1 + H) * (c * (M * phaseWeight W z)) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ c * (1 + H) * Real.exp (K * H) * M * phaseWeight W z := by
        nlinarith [mul_le_mul_of_nonneg_left hexp (show 0 ≤ c * (1 + H) * M * phaseWeight W z by positivity)]

end HFM.F05

end replay_66

#print axioms HFM.F03Field.normalizationBump_pairing
#print axioms HFM.F03Field.coulomb_distributional_derivative
#print axioms HFM.F03Field.far_tail_regular
#print axioms HFM.F03Field.field_principal_value
#print axioms HFM.F03Field.field_gradient_difference_bound
#print axioms HFM.F03Field.field_gradient_epsilon_bound
#print axioms HFM.F03Field.field_gradient_log_bound
#print axioms HFM.F04BackwardFlow.hasDerivAt_flow_base_time
#print axioms HFM.F04BackwardFlow.contDiff_backward_label
#print axioms HFM.F05.actual_field_difference_bound
#print axioms HFM.F05.actual_field_gradient_difference_bound
#print axioms HFM.F05.arbitrary_local_interval_source_bound
#print axioms HFM.F05.backward_label_derivative_tendsto_uniformly
#print axioms HFM.F05.transported_density_majorant
#print axioms HFM.F05.density_parameter_continuity_bound
#print axioms HFM.F05.density_spatial_regular
#print axioms HFM.F05.actual_field_limit_identification
#print axioms HFM.F05.field_parameter_regular
#print axioms HFM.F05.iteration_limit_prescribed_transport_C1
#print axioms HFM.F05.local_classical_of_selfconsistent_prescribed_transport
#print axioms HFM.F05WeightLogDisplacement.log_phaseWeight_fderiv_bounded
#print axioms HFM.F05.firstOrderSize_operator_equivalent
#print axioms HFM.F05WeightLogDisplacement.phaseWeight_displacement
#print axioms HFM.F05WeightLogDisplacement.phaseWeight_positive_contDiff
#print axioms HFM.F05.physical_to_fixed_operator_control
#print axioms HFM.F05.fixed_density_self_field_prescribed
#print axioms HFM.F05.prescribed_transport_weighted_first_order
#print axioms HFM.momentumWeight_integrable
#print axioms HFM.dominated_density_field
#print axioms HFM.spatialProfile_properties
#print axioms HFM.radial_kernel_integrable
#print axioms HFM.radial_kernel_integral
#print axioms HFM.radial_coulomb_majorant
#print axioms HFM.spatialWeight_coulomb_majorant
#print axioms HFM.F03Field.kernel_annulus_cancellation
#print axioms HFM.F03Field.normalizationBump_properties
#print axioms HFM.F03Field.normalizationBump_kernel_means
#print axioms HFM.F03Field.integral_compact_jacobian_off_origin
#print axioms HFM.F03Field.field_absolute_convergence
#print axioms HFM.F03Kernel.hasFDerivAt_coulomb
#print axioms HFM.F03Kernel.norm_coulomb
#print axioms HFM.F03Kernel.norm_coulombDerivative_le
#print axioms HFM.F03Kernel.coulombDerivative_trace_zero
#print axioms HFM.F03Field.weighted_rankOne_ball_moment
#print axioms HFM.F04PhaseClamp.clampTime_properties
#print axioms HFM.F04PhaseClamp.clampedField_properties
#print axioms HFM.F04Flow.flow_trajectory
#print axioms HFM.F04Flow.flow_initial
#print axioms HFM.F04Flow.flow_evolution
#print axioms HFM.F04Flow.flow_stability
#print axioms HFM.F04InitialDerivative.fderiv_flow_joint_continuous
#print axioms HFM.F04Flow.flow_inverse
#print axioms HFM.F04Flow.flow_joint_continuous
#print axioms HFM.F04Generic.prescribed_global_IVP
#print axioms HFM.F04InitialDerivative.hasFDerivAt_flow_initial
#print axioms HFM.F04PhaseClamp.phaseField_joint_continuity
#print axioms HFM.F04PhaseClamp.phaseField_hasFDerivAt
#print axioms HFM.F04PhaseClamp.phaseField_lipschitz
#print axioms HFM.F04UniformTaylor.uniform_spatial_first_order_remainder
#print axioms HFM.F04Variation.linear_variational_IVP
#print axioms HFM.F04InitialDerivative.variational_joint_continuous
#print axioms HFM.F04Velocity.hasFDerivAt_velocity
#print axioms HFM.F04Velocity.norm_velocityDerivative_le_one
#print axioms HFM.F04Velocity.contDiff_velocity
#print axioms HFM.F04Velocity.lipschitzWith_velocity
#print axioms HFM.F04Velocity.norm_velocity_relativistic_le_one
#print axioms HFM.N01.transported_polynomial_momentum_integral
#print axioms HFM.radial_polynomial_ball_moment_bound
