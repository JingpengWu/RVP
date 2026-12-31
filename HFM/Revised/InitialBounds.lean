import HFM.Revised.Approximation
import Mathlib.Tactic
noncomputable section
namespace HFM.Revised
open HFM.Evolution HFM.Evolution.Remaining
theorem doubleCutoff_value_envelope
    (W : Exponents) (χ : Cutoff) (η : PhaseCutoffFamily)
    (f₀ : Phase → ℝ) (B : ℝ)
    (hval : ∀ z, |f₀ z| ≤ B*spatialWeight W z.1*momentumWeight W z.2) :
    ∀ n z, |doubleCutoffData χ η f₀ n z| ≤
      B*spatialWeight W z.1*momentumWeight W z.2 := by
  intro n z
  have hp : 0 < (n:ℝ)+1 := by positivity
  have hnn := χ.nonneg (‖z.1‖/((n:ℝ)+1)) (div_nonneg (norm_nonneg _) hp.le)
  have hle := χ.le_one (‖z.1‖/((n:ℝ)+1)) (div_nonneg (norm_nonneg _) hp.le)
  dsimp [doubleCutoffData,truncatedData]
  rw [abs_mul,abs_mul,abs_of_nonneg hnn,abs_of_nonneg (η.nonneg n z)]
  exact ((mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (η.nonneg n z)) hle).trans
    (mul_le_of_le_one_right (abs_nonneg _) (η.le_one n z))).trans (hval z)
theorem doubleCutoff_initial_gradient
    (W : Exponents) (χ : Cutoff) (f₀ : Phase → ℝ)
    (A : ApproximateInitialData W χ f₀) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ n z,
      ‖fderiv ℝ (doubleCutoffData χ A.phase f₀ n) z‖ ≤ G := by
  obtain ⟨B,G,hB,hG,hbounds⟩ := A.bounds
  exact ⟨G,hG,fun n z => (hbounds n z).2⟩
end HFM.Revised
