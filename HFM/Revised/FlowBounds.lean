import HFM.Revised
import HFM.Framework.OsgoodInterface

noncomputable section
open MeasureTheory
namespace HFM.Revised

/-- Uniform unweighted derivative propagation from the characteristic
representation. D controls the inverse characteristic derivative. -/
theorem derivative_bound_of_pullback
    (f₀ : Phase → ℝ) (f : Distribution) (Y : ℝ → Phase → Phase)
    (T B : ℝ) (D : ℝ → ℝ)
    (hB : 0 ≤ B)
    (h₀ : Differentiable ℝ f₀)
    (hgrad : ∀ z, ‖fderiv ℝ f₀ z‖ ≤ B)
    (hY : ∀ t ∈ Set.Ico (0 : ℝ) T, Differentiable ℝ (Y t))
    (hDY : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ z,
      ‖fderiv ℝ (Y t) z‖ ≤ D t)
    (hrep : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ z, f t z = f₀ (Y t z)) :
    ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ z,
      ‖fderiv ℝ (f t) z‖ ≤ B * D t := by
  intro t ht z
  have heq : f t = f₀ ∘ Y t := funext (hrep t ht)
  rw [heq, fderiv_comp z (h₀ (Y t z)) (hY t ht z)]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hgrad _) (hDY t ht z) (norm_nonneg _) hB)

/-- A differential form of the scalar closure in (2.6), uniform across an arbitrary family
of approximants. All constants precede the family index. -/
theorem uniform_derivative_bound_of_log_growth
    {ι : Type*} (T C D₀ B : ℝ)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hD₀ : 1 ≤ D₀) (hB : 0 ≤ B)
    (D : ι → ℝ → ℝ) (f : ι → Distribution)
    (hAC : ∀ i S, S ∈ Set.Ico (0 : ℝ) T →
      AbsolutelyContinuousOnInterval (D i) 0 S)
    (hD : ∀ i t, t ∈ Set.Ico (0 : ℝ) T → 1 ≤ D i t)
    (hinit : ∀ i, D i 0 ≤ D₀)
    (hgrowth : ∀ i, ∀ᵐ t ∂volume.restrict (Set.Ico (0 : ℝ) T),
      deriv (D i) t ≤ C * D i t * (1 + Real.log (D i t)))
    (hbound : ∀ i t, t ∈ Set.Ico (0 : ℝ) T → ∀ z,
      ‖fderiv ℝ (f i t) z‖ ≤ B * D i t) :
    ∀ i t, t ∈ Set.Ico (0 : ℝ) T → ∀ z,
      ‖fderiv ℝ (f i t) z‖ ≤
        B * Real.exp ((1 + Real.log D₀) * Real.exp (C * T) - 1) := by
  intro i t ht z
  have hb := (HFM.F06.locallyAC_log_osgood_bound T C D₀ hT hC hD₀
    (D i) (hAC i) (hD i) (hinit i) (hgrowth i)).2 t ht
  exact (hbound i t ht z).trans (mul_le_mul_of_nonneg_left hb hB)

end HFM.Revised

