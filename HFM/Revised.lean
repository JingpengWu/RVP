import HFM.Framework.Core

/-! Statements of the 2026-12-20 manuscript (rVP-final.pdf), equations (1.3)–(1.6). -/
noncomputable section
open MeasureTheory
namespace HFM.Revised

structure Exponents where
  a : ℝ
  b : ℝ
  a_gt : 1 < a
  b_gt : 3 < b

def Exponents.legacy (W : Exponents) : HFM.Weights :=
  ⟨W.a, W.b, 0, W.a_gt, W.b_gt, le_refl 0⟩

def spatialWeight (W : Exponents) (x : Space) : ℝ :=
  (bracket x) ^ (-W.a)

def momentumWeight (W : Exponents) (p : Space) : ℝ :=
  (gamma p) ^ (-W.b)

/-- The weight in the revised manuscript's equation (1.4). -/
def solutionWeight (W : Exponents) (d : Dynamics) (t : ℝ) (z : Phase) : ℝ :=
  match d with
  | .relativistic => spatialWeight W z.1 * momentumWeight W z.2
  | .nonrelativistic => spatialWeight W (z.1 - t • z.2) * momentumWeight W z.2

def InitialData (W : Exponents) (f₀ : Phase → ℝ) : Prop :=
  ContDiff ℝ 1 f₀ ∧ (∀ z, 0 ≤ f₀ z) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ z,
      |f₀ z| ≤ C * spatialWeight W z.1 * momentumWeight W z.2) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖fderiv ℝ f₀ z‖ ≤ C)

/-- The revised solution class in equation (1.6), including the PDE. -/
structure GlobalClassical (W : Exponents) (d : Dynamics)
    (f₀ : Phase → ℝ) (f : Distribution) : Prop where
  c1 : ContDiffOn ℝ 1 (fun q : ℝ × Phase => f q.1 q.2) future
  nonneg : ∀ t, 0 ≤ t → ∀ z, 0 ≤ f t z
  initial : ∀ z, f 0 z = f₀ z
  density_integrable : ∀ t, 0 ≤ t → ∀ x, Integrable (fun p : Space => f t (x, p))
  field_integrable : ∀ t, 0 ≤ t → ∀ x,
    Integrable (fun y : Space => density f t y • coulomb (x - y))
  field_differentiable : ∀ t, 0 ≤ t → Differentiable ℝ (electricField f t)
  vlasov : ∀ t, 0 ≤ t → ∀ x p,
    derivWithin (fun s : ℝ => f s (x, p)) (Set.Ici 0) t +
      fderiv ℝ (f t) (x, p) (velocity d p, electricField f t x) = 0
  weighted_bound : ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ Set.Icc 0 T, ∀ z, |f t z| ≤ C * solutionWeight W d t z
  derivative_bound : ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ Set.Icc 0 T, ∀ z, ‖fderiv ℝ (f t) z‖ ≤ C
  field_continuous : ∀ T : ℝ, 0 ≤ T →
    ContinuousOn (fun q : ℝ × Space => electricField f q.1 q.2) (slab T)
  field_derivative_continuous : ∀ T : ℝ, 0 ≤ T →
    ContinuousOn (fun q : ℝ × Space => spatialFieldDerivative f q.1 q.2) (slab T)
  field_bounded : ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x,
    ‖electricField f t x‖ ≤ C ∧ ‖spatialFieldDerivative f t x‖ ≤ C

/-- Global well-posedness for the revised initial data and solution classes. -/
def GlobalWellPosedness : Prop :=
  ∀ (W : Exponents) (d : Dynamics) (f₀ : Phase → ℝ),
    InitialData W f₀ →
      ∃ f : Distribution, GlobalClassical W d f₀ f ∧
        ∀ g : Distribution, GlobalClassical W d f₀ g →
          ∀ t, 0 ≤ t → ∀ z, g t z = f t z

end HFM.Revised
