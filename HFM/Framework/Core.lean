import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Reviewed definitions for Huang–Wu–Xiong, PDF pp. 1–3. -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace HFM

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Phase := Space × Space
abbrev Distribution := ℝ → Phase → ℝ

def bracket (x : Space) : ℝ := Real.sqrt (1 + ‖x‖ ^ 2)
def gamma (p : Space) : ℝ := bracket p
def logWeight (q : ℝ) : ℝ := 1 + Real.log q

inductive Dynamics where
  | relativistic
  | nonrelativistic
  deriving DecidableEq

def velocity : Dynamics → Space → Space
  | .relativistic, p => (gamma p)⁻¹ • p
  | .nonrelativistic, p => p

structure Weights where
  a : ℝ
  b : ℝ
  sigma : ℝ
  a_gt : 1 < a
  b_gt : 3 < b
  sigma_nonneg : 0 ≤ sigma

def spatialWeight (W : Weights) (x : Space) : ℝ :=
  (bracket x) ^ (-W.a) * (logWeight (bracket x)) ^ (-W.sigma)
def momentumWeight (W : Weights) (p : Space) : ℝ := (gamma p) ^ (-W.b)
def transportedWeight (W : Weights) (d : Dynamics) (t : ℝ) (z : Phase) : ℝ :=
  spatialWeight W (z.1 - t • velocity d z.2) * momentumWeight W z.2

def basis (i : Fin 3) : Space := EuclideanSpace.single i 1

/-- Precisely the sum over multiindices of order zero and one in (1.4). -/
def firstOrderSize (g : Phase → ℝ) (z : Phase) : ℝ :=
  |g z| + ∑ i : Fin 3, |fderiv ℝ g z (basis i, 0)| +
    ∑ i : Fin 3, |fderiv ℝ g z (0, basis i)|

def InitialData (W : Weights) (f₀ : Phase → ℝ) : Prop :=
  ContDiff ℝ 1 f₀ ∧ (∀ z, 0 ≤ f₀ z) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z,
      firstOrderSize f₀ z ≤ C * spatialWeight W z.1 * momentumWeight W z.2

/-- The Coulomb kernel, given its harmless value zero at the singular point. -/
def coulomb (x : Space) : Space := (‖x‖ ^ 3)⁻¹ • x
def density (f : Distribution) (t : ℝ) (x : Space) : ℝ :=
  ∫ p : Space, f t (x, p)
def electricField (f : Distribution) (t : ℝ) (x : Space) : Space :=
  ∫ y : Space, density f t y • coulomb (x - y)
def spatialFieldDerivative (f : Distribution) (t : ℝ) (x : Space) :=
  fderiv ℝ (electricField f t) x

/-- Values at negative times are outside the solution domain. -/
def future : Set (ℝ × Phase) := {q | 0 ≤ q.1}
def slab (T : ℝ) : Set (ℝ × Space) := {q | q.1 ∈ Set.Icc 0 T}

/-- All clauses of (1.1) and (1.6), with absolute Coulomb convergence explicit.
Time differentiation at zero uses the right half-line. -/
structure GlobalClassical (W : Weights) (d : Dynamics)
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
  transported_bound : ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ Set.Icc 0 T, ∀ z, firstOrderSize (f t) z ≤ C * transportedWeight W d t z
  field_continuous : ∀ T : ℝ, 0 ≤ T →
    ContinuousOn (fun q : ℝ × Space => electricField f q.1 q.2) (slab T)
  field_derivative_continuous : ∀ T : ℝ, 0 ≤ T →
    ContinuousOn (fun q : ℝ × Space => spatialFieldDerivative f q.1 q.2) (slab T)
  field_bounded : ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x,
    ‖electricField f t x‖ ≤ C ∧ ‖spatialFieldDerivative f t x‖ ≤ C

end HFM
