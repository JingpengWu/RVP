import HFM.Revised.Main
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

noncomputable section
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped Convolution
namespace HFM.Revised.Numbered
open F03Field

private def auxExp : Exponents := ⟨2,4,by norm_num,by norm_num⟩

private theorem envelope (M : ℝ) (hM : 0 ≤ M) (ρ : Space → ℝ)
    (hb : ∀ x, |ρ x| ≤ M) (hz : ∀ x, 3 ≤ ‖x‖ → ρ x = 0) (x : Space) :
    |ρ x| ≤ 10*M * HFM.spatialWeight auxExp.legacy x := by
  simp only [HFM.spatialWeight, auxExp, Exponents.legacy, neg_zero, Real.rpow_zero, mul_one,
    bracket, Real.rpow_neg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖x‖^2)]
  by_cases h : 3 ≤ ‖x‖
  · rw [hz x h, abs_zero]
    positivity
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact (mul_le_mul (hb x) (show 1+‖x‖^2 ≤ 10 by nlinarith [norm_nonneg x])
    (by positivity) hM).trans_eq (mul_comm _ _)

private theorem average_bound (φ : ContDiffBump (0 : Space)) (f : Space → ℝ)
    (A : ℝ) (hf : ∀ x, |f x| ≤ A) :
    |∫ y, φ.normed volume y * f y| ≤ A := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((φ.integrable_normed (μ := volume)).mul_const A) ?_).trans_eq ?_
  · filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (φ.nonneg_normed y)]
    exact mul_le_mul_of_nonneg_left (hf y) (φ.nonneg_normed y)
  · rw [integral_mul_const, φ.integral_normed, one_mul]

/-- Smooth the local density, preserving its Hölder seminorm, then pass to
the uniform limit of the fields and their first derivatives. -/
theorem compact_holder (β M : ℝ) (hβ : 0 < β) (hb : β < 1) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ H ρ, Continuous ρ → HolderControl β H ρ →
      (∀ x, |ρ x| ≤ M) → (∀ x, 2 ≤ ‖x‖ → ρ x = 0) →
      ContDiff ℝ 1 (field ρ) ∧ ∀ x, ‖fderiv ℝ (field ρ) x‖ ≤ C*(1+Real.log (1+H)) := by
  have hD : 0 ≤ 10*M := by positivity
  obtain ⟨C,hC,hlog⟩ := field_gradient_holder_log_bound auxExp.legacy β (10*M) hβ hb hD
  refine ⟨C,hC,?_⟩
  intro H ρ hc hh hm hz
  let r (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  let φ (n : ℕ) : ContDiffBump (0 : Space) := ⟨r n/2,r n,by linarith [hr n],by linarith [hr n]⟩
  let g (n : ℕ) := (φ n).normed volume ⋆[lsmul ℝ ℝ, volume] ρ
  have hg (n : ℕ) : ContDiff ℝ 1 (g n) :=
    HasCompactSupport.contDiff_convolution_left (n := 1) _ (φ n).hasCompactSupport_normed
      (φ n).contDiff_normed hc.locallyIntegrable
  have gm (n : ℕ) (x : Space) : |g n x| ≤ M :=
    average_bound (φ n) (fun y => ρ (x-y)) M (fun y => hm _)
  have gz (n : ℕ) (x : Space) (hx : 3 ≤ ‖x‖) : g n x = 0 := by
    have he : g n x = ρ x := by
      apply ContDiffBump.normed_convolution_eq_right
      intro y hy
      rw [hz x (by linarith), hz y]
      have hxy : ‖y-x‖ < r n := by simpa [Metric.mem_ball,dist_eq_norm,φ] using hy
      have hl : r n ≤ 1 := (div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr (by simp)
      linarith [abs_le.mp (abs_norm_sub_norm_le y x) |>.1]
    exact he.trans (hz x (by linarith))
  have gh (n : ℕ) : HolderControl β H (g n) := by
    refine ⟨hh.1,?_⟩
    intro x y
    have hi := HasCompactSupport.convolutionExists_left (lsmul ℝ ℝ)
      ((φ n).hasCompactSupport_normed (μ := volume))
      ((φ n).contDiff_normed (n := 1)).continuous (hc.locallyIntegrable (μ := volume))
    unfold g convolution
    rw [← integral_sub (hi x) (hi y)]
    change |∫ z, (φ n).normed volume z * ρ (x-z) - (φ n).normed volume z * ρ (y-z)| ≤ _
    simp_rw [← mul_sub]
    apply average_bound (φ n) (fun z => ρ (x-z) - ρ (y-z))
    intro z
    simpa only [sub_sub_sub_cancel_right] using hh.2 (x-z) (y-z)
  have hctrl (n : ℕ) : DensityControl auxExp.legacy (10*M) (g n) := by
    have hs : HasCompactSupport (g n) := HasCompactSupport.intro (isCompact_closedBall (0:Space) 3)
      (fun x hx => gz n x (by simp [Metric.mem_closedBall] at hx; exact hx.le))
    exact ⟨hD,hg n,envelope M hM _ (gm n) (gz n),
      ((hg n).continuous_fderiv (𝕜 := ℝ) (by norm_num)).norm.bddAbove_range_of_hasCompactSupport
        (hs.fderiv (𝕜 := ℝ)).norm⟩
  have hu : TendstoUniformlyOn (fun n (q : ℝ × Space) => g n q.2)
      (fun q => ρ q.2) atTop (slab 0) := by
    have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hl : Tendsto (fun n => H*(r n)^β) atTop (𝓝 0) := by
      simpa [Real.zero_rpow hβ.ne'] using
        ((Real.continuous_rpow_const hβ.le).continuousAt.tendsto.comp hr0).const_mul H
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hl.eventually (gt_mem_nhds hε)] with n hn q _
    rw [dist_comm]
    apply lt_of_le_of_lt _ hn
    apply ContDiffBump.dist_normed_convolution_le hc.aestronglyMeasurable
    intro x hx
    rw [Real.dist_eq]
    apply (hh.2 x q.2).trans
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
      (by simpa [Metric.mem_ball,dist_eq_norm,φ] using (Metric.mem_ball.mp hx).le) hβ.le) hh.1
  have hf (n : ℕ) := (field_principal_value _ _ _ (hctrl n)).1
  have hv := uniform_coulomb_convergence auxExp (10*M) 0 hD (fun n _ => g n) (fun _ => ρ)
    (fun n _ _ => (hg n).continuous.measurable) (fun _ _ => hc.measurable)
    (fun n _ _ => (hctrl n).envelope) (fun _ _ => envelope M hM ρ hm (fun x hx => hz x (by linarith))) hu
  have hd := density_convergence_field_gradient_cauchy auxExp β (10*M) H 0 hβ hb hD hh.1
    (fun n _ => g n) (fun _ => ρ) (fun n _ _ => hctrl n) (fun n _ _ => gh n) hu
  have h0 := Real.log_nonneg (show 1 ≤ 1+H by linarith [hh.1])
  have hs := field_C1_limit 0 (C*(1+Real.log (1+H))) le_rfl (by positivity)
    (fun n _ => field (g n)) (fun _ => field ρ)
    (fun n => ((hf n).continuous.comp continuous_snd).continuousOn)
    (fun n _ _ => (hf n).differentiable one_ne_zero)
    (fun n => (((hf n).continuous_fderiv one_ne_zero).comp continuous_snd).continuousOn)
    (fun n _ _ => hlog H _ (hctrl n) (gh n)) hv hd
  exact ⟨hs.1 0 ⟨le_rfl,le_rfl⟩,hs.2.2.2 0 ⟨le_rfl,le_rfl⟩⟩
end HFM.Revised.Numbered
