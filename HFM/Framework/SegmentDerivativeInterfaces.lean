import HFM.Framework.Estimates

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Evolution
open HFM.Evolution.Remaining

private theorem norm_line_hasDerivAt (a v : Space) (ha : a ≠ 0) :
    HasDerivAt (fun s : ℝ => ‖a + s • v‖)
      (inner ℝ (unit a) v) 0 := by
  have hline : HasDerivAt (fun s : ℝ => a + s • v) v 0 := by
    have hv : HasDerivAt (fun s : ℝ => s • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    simpa only [zero_add] using hv.const_add a
  have hsq := hline.norm_sq
  have hpos : ‖a + (0 : ℝ) • v‖ ^ 2 ≠ 0 := by
    simpa using (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))
  have hn := hsq.sqrt hpos
  have hn' : HasDerivAt (fun s : ℝ => ‖a + s • v‖) (inner ℝ a v / ‖a‖) 0 := by
    convert hn using 1 <;> simp [Real.sqrt_sq_eq_abs, abs_of_pos (norm_pos_iff.mpr ha)] <;> ring
  have hunit : inner ℝ (unit a) v = inner ℝ a v / ‖a‖ := by
    change inner ℝ (‖a‖⁻¹ • a) v = _
    rw [inner_smul_left]
    change ‖a‖⁻¹ * inner ℝ a v = _
    field_simp [ne_of_gt (norm_pos_iff.mpr ha)]
  simpa [hunit] using hn'

private theorem segment_point_hasDerivAt
    (t : ℝ) (X₁ X₂ V₁ V₂ : Space) (θ : ℝ) :
    HasDerivAt
      (fun s : ℝ => (s, (1-θ) • (X₁+(s-t) • V₁) + θ • (X₂+(s-t) • V₂)))
      (1, (1-θ) • V₁ + θ • V₂) t := by
  have h1 : HasDerivAt (fun s : ℝ => X₁+(s-t) • V₁) V₁ t := by
    have h := (hasDerivAt_id t).sub_const t
    convert (h.smul_const V₁).const_add X₁ using 1 <;> try rfl
    all_goals simp only [one_smul]
  have h2 : HasDerivAt (fun s : ℝ => X₂+(s-t) • V₂) V₂ t := by
    have h := (hasDerivAt_id t).sub_const t
    convert (h.smul_const V₂).const_add X₂ using 1 <;> try rfl
    all_goals simp only [one_smul]
  have hp := h1.const_smul (1-θ)
  have hq := h2.const_smul θ
  have hm := hp.add hq
  have htime : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
  simpa using htime.prodMk hm

theorem finite_range_segment_test_hasDerivAt
    (χ : Cutoff) (φ : ℝ × Space → ℝ)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (t : ℝ) (X₁ X₂ V₁ V₂ : Space) (θ : ℝ)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hsep : X₂ ≠ X₁) :
    HasDerivAt
      (fun s : ℝ =>
        (χ.chi ‖(X₂ + (s-t) • V₂) - (X₁ + (s-t) • V₁)‖ /
          ‖(X₂ + (s-t) • V₂) - (X₁ + (s-t) • V₁)‖) *
          φ (s, (1-θ) • (X₁ + (s-t) • V₁) +
            θ • (X₂ + (s-t) • V₂)))
      ((deriv χ.chi ‖X₂-X₁‖ / ‖X₂-X₁‖ -
        χ.chi ‖X₂-X₁‖ / ‖X₂-X₁‖^2) *
          (inner ℝ (unit (X₂-X₁)) (V₂-V₁)) *
          φ (t, (1-θ) • X₁ + θ • X₂) +
        (χ.chi ‖X₂-X₁‖ / ‖X₂-X₁‖) *
          (deriv (fun s => φ (s, (1-θ) • (X₁+(s-t) • V₁) +
            θ • (X₂+(s-t) • V₂))) t)) t := by
  have hdiff : X₂ - X₁ ≠ 0 := sub_ne_zero.mpr hsep
  have hr : ‖X₂ - X₁‖ ≠ 0 := norm_ne_zero_iff.mpr hdiff
  have hnorm : HasDerivAt
      (fun s : ℝ => ‖(X₂ + (s-t) • V₂) - (X₁ + (s-t) • V₁)‖)
      (inner ℝ (unit (X₂-X₁)) (V₂-V₁)) t := by
    have hzero : HasDerivAt (fun s : ℝ => ‖(X₂-X₁) + s • (V₂-V₁)‖)
        (inner ℝ (unit (X₂-X₁)) (V₂-V₁)) (t-t) := by
      simpa using norm_line_hasDerivAt (X₂-X₁) (V₂-V₁) hdiff
    have hs : HasDerivAt (fun s : ℝ => s-t) 1 t := (hasDerivAt_id t).sub_const t
    have hcomp := hzero.comp_of_eq t hs (by rfl)
    have heq : (fun s : ℝ => (X₂ + (s-t) • V₂) - (X₁ + (s-t) • V₁)) =
        (fun s : ℝ => (X₂-X₁) + (s-t) • (V₂-V₁)) := by
      funext s
      module
    have hnfun : (fun s : ℝ => ‖(X₂ + (s-t) • V₂) - (X₁ + (s-t) • V₁)‖) =
        (fun s : ℝ => ‖(X₂-X₁) + (s-t) • (V₂-V₁)‖) := by
      funext s
      exact congrArg norm (congrFun heq s)
    rw [hnfun]
    simpa only [Function.comp_def, mul_one] using hcomp
  have hchi : HasDerivAt χ.chi (deriv χ.chi ‖X₂-X₁‖) ‖X₂-X₁‖ :=
    ((χ.smooth.differentiable (by norm_num)) _).hasDerivAt
  have hchi0 : HasDerivAt χ.chi (deriv χ.chi ‖X₂-X₁‖)
      ‖(X₂ + (t-t) • V₂) - (X₁ + (t-t) • V₁)‖ := by simpa using hchi
  have hchi' := hchi0.comp t hnorm
  have hquot := hchi'.div hnorm (by simpa using hr)
  have htest : DifferentiableAt ℝ
      (fun s : ℝ => φ (s, (1-θ) • (X₁+(s-t) • V₁) + θ • (X₂+(s-t) • V₂))) t :=
    ((hφ.differentiable (by norm_num)) _).comp t
      (segment_point_hasDerivAt t X₁ X₂ V₁ V₂ θ).differentiableAt
  have hprod := hquot.mul htest.hasDerivAt
  convert hprod using 1 <;> try rfl
  all_goals simp only [sub_self, zero_smul, add_zero, Function.comp_apply, Pi.div_apply, Pi.mul_apply]
  all_goals try (field_simp [hr] <;> ring)

end HFM.Evolution

#print axioms HFM.Evolution.finite_range_segment_test_hasDerivAt
