import HFM.Framework.Main
import HFM.Revised
noncomputable section
open HFM MeasureTheory
open HFM.Evolution
namespace HFM.RevisedReplay
structure ValueLocal (W : Weights) (d : Dynamics) (f₀ : Phase → ℝ)
    (T : ℝ) (f : Distribution) : Prop where
  positive_time : 0 < T
  c1 : ContDiffOn ℝ 1 (fun q : ℝ × Phase => f q.1 q.2) {q | q.1 ∈ times T}
  nonneg : ∀ t ∈ times T, ∀ z, 0 ≤ f t z
  initial : ∀ z, f 0 z = f₀ z
  density_integrable : ∀ t ∈ times T, ∀ x, Integrable (fun p : Space => f t (x,p))
  field_integrable : ∀ t ∈ times T, ∀ x,
    Integrable (fun y : Space => density f t y • coulomb (x-y))
  field_differentiable : ∀ t ∈ times T, Differentiable ℝ (electricField f t)
  vlasov : ∀ t ∈ times T, ∀ x p,
    derivWithin (fun r : ℝ => f r (x,p)) (Set.Ici 0) t +
      fderiv ℝ (f t) (x,p) (velocity d p, electricField f t x) = 0
  weighted : ∀ S ∈ times T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 S, ∀ z,
    |f t z| ≤ C * transportedWeight W d t z
  derivative_bound : ∀ S ∈ times T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 S, ∀ z,
    ‖fderiv ℝ (f t) z‖ ≤ C
  field_continuous : ∀ S ∈ times T,
    ContinuousOn (fun q : ℝ × Space => electricField f q.1 q.2) (slab S)
  derivative_continuous : ∀ S ∈ times T,
    ContinuousOn (fun q : ℝ × Space => spatialFieldDerivative f q.1 q.2) (slab S)
  field_bounded : ∀ S ∈ times T, ∃ C : ℝ, ∀ t ∈ Set.Icc 0 S, ∀ x,
    ‖electricField f t x‖ ≤ C ∧ ‖spatialFieldDerivative f t x‖ ≤ C


def valueSize (g : Phase → ℝ) (z : Phase) : ℝ := |g z|

def ValueInitial (W : Weights) (g : Phase → ℝ) : Prop :=
  ContDiff ℝ 1 g ∧ (∀ z, 0 ≤ g z) ∧
  ∃ B : ℝ, 0 ≤ B ∧ ∀ z, |g z| ≤ B*spatialWeight W z.1*momentumWeight W z.2

end HFM.RevisedReplay
