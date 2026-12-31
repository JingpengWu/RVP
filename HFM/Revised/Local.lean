import HFM.Revised
noncomputable section
open MeasureTheory
namespace HFM.Revised
structure LocalClassicalOn (W : Exponents) (d : Dynamics)
    (f₀ : Phase → ℝ) (S : ℝ) (f : Distribution) : Prop where
  c1 : ContDiffOn ℝ 1 (fun q : ℝ × Phase => f q.1 q.2) {q | q.1 ∈ Set.Icc 0 S}
  spatial_c1 : ∀ t, t ∈ Set.Icc 0 S → ContDiff ℝ 1 (f t)
  time_differentiable : ∀ t, t ∈ Set.Icc 0 S → ∀ x p,
    DifferentiableWithinAt ℝ (fun r : ℝ => f r (x, p)) (Set.Ici 0) t
  nonneg : ∀ t, t ∈ Set.Icc 0 S → ∀ z, 0 ≤ f t z
  initial : ∀ z, f 0 z = f₀ z
  density_integrable : ∀ t, t ∈ Set.Icc 0 S → ∀ x, Integrable (fun p : Space => f t (x, p))
  field_integrable : ∀ t, t ∈ Set.Icc 0 S → ∀ x,
    Integrable (fun y : Space => density f t y • coulomb (x - y))
  field_differentiable : ∀ t, t ∈ Set.Icc 0 S → Differentiable ℝ (electricField f t)
  vlasov : ∀ t, t ∈ Set.Icc 0 S → ∀ x p,
    derivWithin (fun s : ℝ => f s (x, p)) (Set.Ici 0) t +
      fderiv ℝ (f t) (x, p) (velocity d p, electricField f t x) = 0
  weighted_bound : ∀ T : ℝ, T ∈ Set.Icc 0 S → ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ Set.Icc 0 T, ∀ z, |f t z| ≤ C * solutionWeight W d t z
  derivative_bound : ∀ T : ℝ, T ∈ Set.Icc 0 S → ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ Set.Icc 0 T, ∀ z, ‖fderiv ℝ (f t) z‖ ≤ C
  field_continuous : ∀ T : ℝ, T ∈ Set.Icc 0 S →
    ContinuousOn (fun q : ℝ × Space => electricField f q.1 q.2) (slab T)
  field_derivative_continuous : ∀ T : ℝ, T ∈ Set.Icc 0 S →
    ContinuousOn (fun q : ℝ × Space => spatialFieldDerivative f q.1 q.2) (slab T)
  field_bounded : ∀ T : ℝ, T ∈ Set.Icc 0 S → ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x,
    ‖electricField f t x‖ ≤ C ∧ ‖spatialFieldDerivative f t x‖ ≤ C

end HFM.Revised
