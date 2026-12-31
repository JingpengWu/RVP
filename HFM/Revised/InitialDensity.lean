import HFM.Framework.Estimates
noncomputable section
open MeasureTheory Filter
namespace HFM.Evolution.RevisedUniform
theorem initial_truncated_density_value_uniform
    (W : Weights) (B : ℝ) (hB : 0 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution),
        (∀ z, 0 ≤ f₀ z) →
        (∀ z, |f₀ z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
        ∀ Z : Characteristics .relativistic T f₀ f, ∀ N : ℝ, ∀ x : Space,
          densityEN (truncated Z N) 0 x ≤ ENNReal.ofReal D := by
  let D := B*(∫ p : Space,momentumWeight W p)
  have hD : 0 ≤ D := mul_nonneg hB (integral_nonneg (fun p => by unfold momentumWeight gamma bracket; positivity))
  refine ⟨D,hD,?_⟩
  intro f₀ T f hn hdata Z N x
  have hsp : ∀ x,spatialWeight W x ≤ 1 := by
    intro x
    have hb : 1 ≤ bracket x := by
      unfold bracket
      have hh := Real.sq_sqrt (show 0 ≤ 1+‖x‖^2 by positivity)
      nlinarith [sq_nonneg ‖x‖,Real.sqrt_nonneg (1+‖x‖^2)]
    have hl : 1 ≤ logWeight (bracket x) := by
      unfold logWeight
      linarith [Real.log_nonneg hb]
    apply mul_le_one₀
    · exact Real.rpow_le_one_of_one_le_of_nonpos hb (by linarith [W.a_gt])
    · exact Real.rpow_nonneg (by linarith) _
    · exact Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr W.sigma_nonneg)
  have hpoint : ∀ z,f₀ z ≤ B*momentumWeight W z.2 := by
    intro z
    apply ((le_abs_self _).trans (hdata z)).trans
    have hm : 0 ≤ momentumWeight W z.2 := by unfold momentumWeight gamma bracket; positivity
    nlinarith [mul_le_mul_of_nonneg_right (hsp z.1) (mul_nonneg hB hm)]
  have hi := (momentumWeight_integrable W).const_mul B
  have hbound : ∀ p : Space,truncated Z N 0 (x,p) ≤ B*momentumWeight W p := by
    intro p
    have hinv : (Z.flow 0).symm (x,p) = (x,p) := by
      simpa only [Z.initial] using (Z.flow 0).apply_symm_apply (x,p)
    unfold truncated population
    rw [hinv]
    exact (Set.indicator_le_self' (fun q _ => hn q) _).trans (hpoint (x,p))
  unfold densityEN HFM.Static.ρ HFM.Static.mom HFM.Static.nn
  simp only [one_mul]
  calc
    _ ≤ ∫⁻ p : Space,ENNReal.ofReal (B*momentumWeight W p) :=
      lintegral_mono (fun p => ENNReal.ofReal_le_ofReal (hbound p))
    _ = ENNReal.ofReal D := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall (fun p => by unfold momentumWeight gamma bracket; positivity)),integral_const_mul]
end HFM.Evolution.RevisedUniform
