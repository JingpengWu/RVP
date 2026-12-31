import HFM.Revised.HolderField
import HFM.Revised.FieldEstimates

noncomputable section
namespace HFM.F03Field

/-- For a fixed density envelope and Hölder exponent, the field derivative
grows at most logarithmically in the separately supplied Hölder constant. -/
theorem field_gradient_holder_log_bound
    (W : Weights) (β M : ℝ)
    (hβ_pos : 0 < β) (hβ_lt_one : β < 1) (hM_nonneg : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (H : ℝ) (ρ : Space → ℝ),
        DensityControl W M ρ → HolderControl β H ρ →
          ∀ x : Space,
            ‖fderiv ℝ (field ρ) x‖ ≤ C * (1 + Real.log (1 + H)) := by
  obtain ⟨K, hK, he⟩ := field_gradient_holder_epsilon_bound W β hβ_pos hβ_lt_one
  let A : ℝ := K * (1 + M)
  have hA : 0 < A := mul_pos hK (by linarith)
  refine ⟨A * (2 + β⁻¹), mul_pos hA (by positivity), ?_⟩
  intro H ρ hρ hh x
  have hs : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ‖fderiv ℝ (field ρ) x‖ ≤ A * (ε ^ β * H + 1 + |Real.log ε|) := by
    intro ε hε hε1
    have hb := he M H ρ hρ hh ε hε hε1 x
    have ha : K ≤ A := by dsimp [A]; nlinarith
    have hm : K * M ≤ A := by dsimp [A]; nlinarith
    have hn : 0 ≤ ε ^ β * H := mul_nonneg (Real.rpow_nonneg hε.le _) hh.1
    nlinarith [mul_le_mul_of_nonneg_right ha hn,
      mul_le_mul_of_nonneg_right hm (show 0 ≤ 1 + |Real.log ε| by positivity)]
  have hb := HFM.Revised.holder_split_log_bound A β H _ hA.le hβ_pos hh.1 hs
  have hL : 0 ≤ Real.log (1 + H) := Real.log_nonneg (by linarith [hh.1])
  have hi : 0 ≤ β⁻¹ := inv_nonneg.mpr hβ_pos.le
  apply hb.trans
  nlinarith [mul_nonneg hA.le hL, mul_nonneg hA.le hi]

end HFM.F03Field
