import HFM.Revised
import HFM.Framework.LocalConstructionSupport

noncomputable section
namespace HFM.Revised

/-- A smooth, nonnegative compact cutoff of revised initial data satisfies the
legacy weighted first-derivative hypothesis. -/
theorem cutoff_initialData_legacy
    (W : Exponents) (f₀ χ : Phase → ℝ)
    (h₀ : InitialData W f₀)
    (hχ_smooth : ContDiff ℝ 1 χ)
    (hχ_compact : HasCompactSupport χ)
    (hχ_nonneg : ∀ z, 0 ≤ χ z)
    (hχ_le_one : ∀ z, χ z ≤ 1) :
    HFM.InitialData W.legacy (fun z => f₀ z * χ z) := by
  let g : Phase → ℝ := fun z => f₀ z * χ z
  have hg : ContDiff ℝ 1 g := h₀.1.mul hχ_smooth
  have hc : HasCompactSupport g := hχ_compact.mul_left
  let w := HFM.F05WeightLogDisplacement.phaseWeight W.legacy
  have hw := HFM.F05WeightLogDisplacement.phaseWeight_positive_contDiff W.legacy
  let r : Phase → ℝ := fun z => (|g z| + ‖fderiv ℝ g z‖) * (w z)⁻¹
  have hr : Continuous r := (hg.continuous.abs.add (hg.continuous_fderiv (by norm_num)).norm).mul
    (hw.1.continuous.inv₀ (fun z => ne_of_gt (hw.2 z)))
  have hrc : HasCompactSupport r := (hc.abs.add (hc.fderiv (𝕜 := ℝ)).norm).mul_right
  obtain ⟨M, hM⟩ := hr.bddAbove_range_of_hasCompactSupport hrc
  obtain ⟨K, hK, heq⟩ := HFM.F05.firstOrderSize_operator_equivalent
  refine ⟨hg, fun z => mul_nonneg (h₀.2.1 z) (hχ_nonneg z), K * max M 0,
    mul_nonneg hK.le (le_max_right _ _), ?_⟩
  intro z
  have hz : r z ≤ max M 0 := (hM (Set.mem_range_self z)).trans (le_max_left _ _)
  have hv : |g z| + ‖fderiv ℝ g z‖ ≤ max M 0 * w z := by
    have := (mul_le_mul_of_nonneg_right hz (show 0 ≤ w z from (hw.2 z).le))
    simpa [r, mul_assoc, inv_mul_cancel₀ (show w z ≠ 0 from ne_of_gt (hw.2 z))] using this
  have hh := (heq g hg z).1
  have hfinal := hh.trans (mul_le_mul_of_nonneg_left hv hK.le)
  simpa [w, HFM.F05WeightLogDisplacement.phaseWeight, mul_assoc] using hfinal

end HFM.Revised
