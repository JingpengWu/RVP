import HFM.Framework.Core
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
noncomputable section
open MeasureTheory
namespace HFM.Revised

theorem pointwise_min_bound (s M D b : ℝ) (hs : 0 < s) (hM : 0 < M)
    (hD : 0 < D) (hb : 3 < b) (hscale : (2*M)*s^b=D) (p : Space) :
    min D (2*M*gamma p^(-b)) ≤ (2:ℝ)^b * D * gamma (s • p)^(-b) := by
  have hp : 0 < gamma p := Real.sqrt_pos.2 (by positivity)
  have hsp : 0 < gamma (s • p) := Real.sqrt_pos.2 (by positivity)
  have hg : gamma (s • p)^2 = 1+(s*‖p‖)^2 := by
    dsimp [gamma, bracket]
    rw [Real.sq_sqrt (by positivity), norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  have hgp : gamma p^2 = 1+‖p‖^2 := Real.sq_sqrt (by positivity)
  rw [Real.rpow_neg hsp.le]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hsp b)).2
  change min D (2*M*gamma p^(-b)) * gamma (s • p)^b ≤ _
  by_cases hsmall : s*‖p‖ ≤ 1
  · have hg2 : gamma (s • p) ≤ 2 := by nlinarith [mul_nonneg hs.le (norm_nonneg p)]
    have hpow := Real.rpow_le_rpow hsp.le hg2 (by linarith : 0 ≤ b)
    calc
      _ ≤ D * gamma (s • p)^b := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ D * (2:ℝ)^b := mul_le_mul_of_nonneg_left hpow hD.le
      _ = _ := by ring
  · have hg2 : gamma (s • p) ≤ 2*s*gamma p := by
      have hnorm : ‖p‖ ≤ gamma p := by nlinarith [norm_nonneg p]
      have hmul : s*‖p‖ ≤ s*gamma p := mul_le_mul_of_nonneg_left hnorm hs.le
      nlinarith
    have hpow := Real.rpow_le_rpow hsp.le hg2 (by linarith : 0 ≤ b)
    rw [Real.mul_rpow (by positivity : 0 ≤ 2*s) hp.le, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hs.le] at hpow
    have hpos : 0 ≤ 2*M*gamma p^(-b) := by positivity
    calc
      _ ≤ (2*M*gamma p^(-b))*gamma (s • p)^b :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ (2*M*gamma p^(-b))*((2:ℝ)^b*s^b*gamma p^b) :=
        mul_le_mul_of_nonneg_left hpow hpos
      _ = (2:ℝ)^b * D := by
        rw [Real.rpow_neg hp.le, ← hscale]
        field_simp



theorem density_scale_power (M D b : ℝ) (hM : 0 < M) (hD : 0 < D)
    (hb : 3 < b) :
    (2*M) * ((D/(2*M)) ^ (1/b)) ^ b = D := by
  rw [← Real.rpow_mul (by positivity : 0 ≤ D/(2*M))]
  have h : (1 / b) * b = 1 := by field_simp
  rw [h, Real.rpow_one]
  field_simp

theorem density_scale_coefficient (M D b : ℝ) (hM : 0 < M) (hD : 0 < D)
    (hb : 3 < b) :
    D * (((D/(2*M)) ^ (1/b)) ^ (3:ℝ))⁻¹ =
      (2:ℝ) ^ (3/b) * M ^ (3/b) * D ^ (1-3/b) := by
  have hb0 : b ≠ 0 := ne_of_gt (by linarith)
  rw [← Real.rpow_mul (by positivity : 0 ≤ D/(2*M))]
  have he : 1 / b * 3 = 3 / b := by ring
  rw [he, Real.div_rpow (by positivity : 0 ≤ D) (by positivity : 0 ≤ 2*M),
    Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) (le_of_lt hM), inv_div]
  rw [Real.rpow_sub hD, Real.rpow_one]
  field_simp

theorem density_scale_coefficient_nat (M D b : ℝ) (hM : 0 < M) (hD : 0 < D)
    (hb : 3 < b) :
    D * (((D/(2*M)) ^ (1/b)) ^ (3:ℕ))⁻¹ =
      (2:ℝ) ^ (3/b) * M ^ (3/b) * D ^ (1-3/b) := by
  simpa using density_scale_coefficient M D b hM hD hb




 theorem momentum_slices_integrable (b : ℝ) (hb : 3 < b)
    (g : Phase → ℝ) (M : ℝ) (hg : Continuous g)
    (hbound : ∀ x p, |g (x,p)| ≤ M * gamma p ^ (-b)) :
    ∀ x, Integrable (fun p : Space => g (x,p)) := by
  have hd : (Module.finrank ℝ Space : ℝ) < b := by simpa [Space] using hb
  have hw : Integrable (fun p : Space => gamma p ^ (-b)) := by
    convert integrable_rpow_neg_one_add_norm_sq (μ := volume) hd using 1
    funext p
    exact (Real.rpow_div_two_eq_sqrt (-b) (by positivity)).symm
  intro x
  apply (hw.const_mul M).mono'
  · exact (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [] with p
    exact hbound x p
theorem min_momentum_integrable (b : ℝ) (hb : 3 < b)
    (D M : ℝ) (hD : 0 ≤ D) (hM : 0 ≤ M) :
    Integrable (fun p : Space => min D (2*M*gamma p ^ (-b))) := by
  have hd : (Module.finrank ℝ Space : ℝ) < b := by simpa [Space] using hb
  have hw : Integrable (fun p : Space => gamma p ^ (-b)) := by
    convert integrable_rpow_neg_one_add_norm_sq (μ := volume) hd using 1
    funext p
    exact (Real.rpow_div_two_eq_sqrt (-b) (by positivity)).symm
  apply (hw.const_mul (2*M)).mono'
  · apply Continuous.aestronglyMeasurable
    apply continuous_const.min
    have hp : ∀ p : Space, gamma p ≠ 0 := by
      intro p
      unfold gamma bracket
      exact ne_of_gt (Real.sqrt_pos.2 (by positivity))
    have hc : Continuous (gamma : Space → ℝ) := by unfold gamma bracket; fun_prop
    exact continuous_const.mul (hc.rpow_const (fun p => Or.inl (hp p)))
  · filter_upwards [] with p
    have hg : 0 ≤ gamma p := Real.sqrt_nonneg _
    have ht : 0 ≤ 2*M*gamma p ^ (-b) := mul_nonneg (by positivity) (Real.rpow_nonneg hg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min hD ht)]
    exact min_le_right _ _


 theorem density_difference_le_min_integral
    (b M B : ℝ) (g : Phase → ℝ) (x y : Space)
    (hi : ∀ x, Integrable (fun p : Space => g (x,p)))
    (hm : ∀ x p, |g (x,p)| ≤ M * gamma p ^ (-b))
    (hB : ∀ x y p, |g (x,p)-g (y,p)| ≤ B*‖x-y‖)
    (hmin : Integrable (fun p : Space => min (B*‖x-y‖) (2*M*gamma p ^ (-b)))) :
    |(∫ p : Space, g (x,p)) - (∫ p : Space, g (y,p))| ≤
      ∫ p : Space, min (B*‖x-y‖) (2*M*gamma p ^ (-b)) := by
  rw [← integral_sub (hi x) (hi y)]
  calc
    |∫ p : Space, g (x,p)-g (y,p)| ≤ ∫ p : Space, |g (x,p)-g (y,p)| :=
      abs_integral_le_integral_abs
    _ ≤ _ := integral_mono ((hi x).sub (hi y)).abs hmin (fun p => by
      apply le_min (hB x y p)
      have ht := abs_sub (g (x,p)) (g (y,p))
      have hx := hm x p
      have hy := hm y p
      linarith)


 theorem scaled_momentum_integral (b s : ℝ) (hs : 0 < s) :
    (∫ p : Space, gamma (s • p) ^ (-b)) =
      (s^3)⁻¹ * ∫ p : Space, gamma p ^ (-b) := by
  rw [Measure.integral_comp_smul volume (fun p : Space => gamma p ^ (-b)) s]
  simp [Space, abs_of_nonneg (inv_nonneg.2 (pow_nonneg hs.le 3)), smul_eq_mul]



/-- Revised manuscript, equation (2.5). The constant depends only on b.
The spatial mean-value bound is an explicit premise, suitable for application
with B equal to the uniform spatial gradient bound. -/
theorem density_holder_estimate (b : ℝ) (hb : 3 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Phase → ℝ) (M B : ℝ),
      0 ≤ M → 0 ≤ B → Continuous g →
      (∀ x p, |g (x, p)| ≤ M * (gamma p) ^ (-b)) →
      (∀ x y p, |g (x, p) - g (y, p)| ≤ B * ‖x - y‖) →
      (∀ x, Integrable (fun p : Space => g (x, p))) ∧
      ∀ x y : Space,
        |(∫ p : Space, g (x, p)) - (∫ p : Space, g (y, p))| ≤
          C * M ^ (3 / b) * (B * ‖x - y‖) ^ (1 - 3 / b) := by
  let I : ℝ := ∫ p : Space, gamma p ^ (-b)
  let C : ℝ := (2:ℝ)^b * (2:ℝ)^(3/b) * (|I|+1)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro g M B hM hB hg hm hLip
  have hi := momentum_slices_integrable b hb g M hg hm
  refine ⟨hi, ?_⟩
  intro x y
  have hexp : 0 < 1 - 3/b := by
    have hb0 : 0 < b := by linarith
    have : 3/b < 1 := (div_lt_one hb0).2 hb
    linarith
  by_cases hMz : M = 0
  · have hzero : ∀ z, g z = 0 := by
      intro z
      have hh := hm z.1 z.2
      simp only [hMz, zero_mul] at hh
      exact abs_nonpos_iff.1 hh
    simp [hzero, hMz, Real.zero_rpow (by positivity : (3:ℝ)/b ≠ 0)]
  have hMp : 0 < M := lt_of_le_of_ne hM (Ne.symm hMz)
  let D : ℝ := B*‖x-y‖
  have hD : 0 ≤ D := mul_nonneg hB (norm_nonneg _)
  by_cases hDz : D = 0
  · have hsame : ∀ p, g (x,p) = g (y,p) := by
      intro p
      have hh := hLip x y p
      change |g (x,p)-g (y,p)| ≤ D at hh
      rw [hDz] at hh
      exact sub_eq_zero.1 (abs_nonpos_iff.1 hh)
    rw [show (∫ p : Space, g (x,p)) = ∫ p : Space, g (y,p) from integral_congr_ae (Filter.Eventually.of_forall hsame)]
    simp only [sub_self, abs_zero]
    positivity
  have hDp : 0 < D := lt_of_le_of_ne hD (Ne.symm hDz)
  let s : ℝ := (D/(2*M))^(1/b)
  have hs : 0 < s := Real.rpow_pos_of_pos (div_pos hDp (by positivity)) _
  have hwi : Integrable (fun p : Space => gamma p ^ (-b)) := by
    have hd : (Module.finrank ℝ Space : ℝ) < b := by simpa [Space] using hb
    convert integrable_rpow_neg_one_add_norm_sq (μ := volume) hd using 1
    funext p
    exact (Real.rpow_div_two_eq_sqrt (-b) (by positivity)).symm
  have hwsi := hwi.comp_smul (ne_of_gt hs)
  have hmin := min_momentum_integrable b hb D M hD hM
  have hpoint : ∀ p : Space,
      min D (2*M*gamma p ^ (-b)) ≤ (2:ℝ)^b*D*gamma (s • p)^(-b) := by
    exact pointwise_min_bound s M D b hs hMp hDp hb
      (density_scale_power M D b hMp hDp hb)
  have hscalar : D*(s^3)⁻¹ = (2:ℝ)^(3/b)*M^(3/b)*D^(1-3/b) := by
    exact density_scale_coefficient_nat M D b hMp hDp hb
  calc
    |(∫ p : Space, g (x,p)) - (∫ p : Space, g (y,p))| ≤
        ∫ p : Space, min D (2*M*gamma p ^ (-b)) :=
      density_difference_le_min_integral b M B g x y hi hm hLip hmin
    _ ≤ ∫ p : Space, (2:ℝ)^b*D*gamma (s • p)^(-b) :=
      integral_mono hmin (hwsi.const_mul _) hpoint
    _ = (2:ℝ)^b * (D*(s^3)⁻¹) * I := by
      rw [integral_const_mul, scaled_momentum_integral b s hs]
      dsimp [I]
      ring
    _ ≤ C * M^(3/b) * D^(1-3/b) := by
      rw [hscalar]
      have hI : I ≤ |I|+1 := by linarith [le_abs_self I]
      have hfac : 0 ≤ (2:ℝ)^b*(2:ℝ)^(3/b)*M^(3/b)*D^(1-3/b) := by positivity
      have hh := mul_le_mul_of_nonneg_left hI hfac
      dsimp [C]
      nlinarith [hh]




end HFM.Revised
