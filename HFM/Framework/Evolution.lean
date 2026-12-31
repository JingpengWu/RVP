import HFM.Framework.Core
import HFM.Framework.StaticProposition35
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace HFM.Evolution

def times (T : ℝ) := Set.Ico (0 : ℝ) T
def wZero (a₀ : ℝ) (x : Space) : ℝ := bracket x ^ (-a₀)
def omega (s : ℝ) (c x : Space) : ℝ := bracket (x-c) ^ (-s)
def phi (q : ℝ) : ℝ := q * logWeight q ^ 2
def psi (q : ℝ) : ℝ := q * logWeight q

/- Finite classical interval. Compact slab bounds are not uniform in the endpoint. -/
structure LocalClassical (W : Weights) (d : Dynamics) (f₀ : Phase → ℝ)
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
    firstOrderSize (f t) z ≤ C * transportedWeight W d t z
  field_continuous : ∀ S ∈ times T,
    ContinuousOn (fun q : ℝ × Space => electricField f q.1 q.2) (slab S)
  derivative_continuous : ∀ S ∈ times T,
    ContinuousOn (fun q : ℝ × Space => spatialFieldDerivative f q.1 q.2) (slab S)
  field_bounded : ∀ S ∈ times T, ∃ C : ℝ, ∀ t ∈ Set.Icc 0 S, ∀ x,
    ‖electricField f t x‖ ≤ C ∧ ‖spatialFieldDerivative f t x‖ ≤ C

/- Concrete characteristic equations and volume preservation, not an assumed
interaction estimate. The local-theory branch must construct this interface. -/
structure Characteristics (d : Dynamics) (T : ℝ) (f₀ : Phase → ℝ)
    (f : Distribution) where
  flow : ℝ → Phase ≃ᵐ Phase
  initial : ∀ z, flow 0 z = z
  preserve : ∀ t ∈ times T,
    MeasurePreserving (flow t) (volume : Measure Phase) volume
  position : ∀ t ∈ times T, ∀ z, HasDerivWithinAt (fun r => (flow r z).1)
    (velocity d (flow t z).2) (Set.Ici 0) t
  momentum : ∀ t ∈ times T, ∀ z, HasDerivWithinAt (fun r => (flow r z).2)
    (electricField f t (flow t z).1) (Set.Ici 0) t
  transport : ∀ t ∈ times T, ∀ z, f t (flow t z) = f₀ z

/- Extended supremum avoids default-zero unbounded real suprema. -/
def maximalEnergy {d T f₀ f} (Z : Characteristics d T f₀ f) (z : Phase) : ℝ≥0∞ :=
  ⨆ t : times T, ENNReal.ofReal (gamma (Z.flow t z).2)
def energyIncrement {d T f₀ f} (Z : Characteristics d T f₀ f) (S : ℝ) : ℝ≥0∞ :=
  ⨆ z : Phase, ⨆ t : Set.Icc (0 : ℝ) S,
    ENNReal.ofReal (gamma (Z.flow t z).2 - gamma z.2)
def selectedLabels {d T f₀ f} (Z : Characteristics d T f₀ f) : Set Phase :=
  {z | ∃ t ∈ times T, 2 * gamma z.2 < gamma (Z.flow t z).2}
def population {d T f₀ f} (Z : Characteristics d T f₀ f)
    (L : Set Phase) : Distribution := fun t y => L.indicator f₀ ((Z.flow t).symm y)
def selected {d T f₀ f} (Z : Characteristics d T f₀ f) : Distribution :=
  population Z (selectedLabels Z)
def background {d T f₀ f} (Z : Characteristics d T f₀ f) : Distribution :=
  population Z (selectedLabels Z)ᶜ
def truncated {d T f₀ f} (Z : Characteristics d T f₀ f) (N : ℝ) : Distribution :=
  population Z (selectedLabels Z ∩ {z | gamma z.2 ≤ N})

/- Integral pushforward transport for nonsmooth indicator populations. -/
def IntegralTransport {d T f₀ f} (Z : Characteristics d T f₀ f) (L : Set Phase) : Prop :=
  ∀ t ∈ times T,
    Measure.map (Z.flow t)
      ((volume : Measure Phase).withDensity (fun z => ENNReal.ofReal (L.indicator f₀ z))) =
    (volume : Measure Phase).withDensity (fun y => ENNReal.ofReal (population Z L t y))
def densityEN (g : Distribution) (t : ℝ) (x : Space) : ℝ≥0∞ :=
  HFM.Static.ρ (fun p => g t (x,p))
def forceIntegral {d T f₀ f} (Z : Characteristics d T f₀ f) (z : Phase) : ℝ≥0∞ :=
  ∫⁻ t in times T, ENNReal.ofReal ‖electricField f t (Z.flow t z).1‖
def energyTail {d T f₀ f} (Z : Characteristics d T f₀ f) (s Q : ℝ) (c : Space) : ℝ≥0∞ :=
  ∫⁻ z in selectedLabels Z ∩ {z | ENNReal.ofReal Q < maximalEnergy Z z},
    ENNReal.ofReal (omega s c z.1 * f₀ z) * maximalEnergy Z z
def forceTail {d T f₀ f} (Z : Characteristics d T f₀ f) (s Q : ℝ) (c : Space) : ℝ≥0∞ :=
  ∫⁻ z in selectedLabels Z ∩ {z | ENNReal.ofReal Q < maximalEnergy Z z},
    ENNReal.ofReal (omega s c z.1 * f₀ z) * forceIntegral Z z

variable (W : Weights) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
  (h₀ : InitialData W f₀) (hf : LocalClassical W .relativistic f₀ T f)
  (Z : Characteristics .relativistic T f₀ f)

/- Integral transport, not pointwise differentiability of selected labels. -/


/- Lemma 4.1. Radius-dependent constants are quantified after R. -/

/- One constant is uniform in every admissible endpoint and cutoff. -/

def lowPopulation {d T f₀ f} (Z : Characteristics d T f₀ f) (P : ℝ) : Distribution :=
  population Z (selectedLabels Z ∩ {z | maximalEnergy Z z ≤ ENNReal.ofReal (P^(1/4 : ℝ))})
def middlePopulation {d T f₀ f} (Z : Characteristics d T f₀ f) (P : ℝ) : Distribution :=
  population Z (selectedLabels Z ∩ {z | ENNReal.ofReal (P^(1/4 : ℝ)) < maximalEnergy Z z}
    ∩ {z | gamma z.2 ≤ P})
def tailPopulation {d T f₀ f} (Z : Characteristics d T f₀ f) (P : ℝ) : Distribution :=
  population Z (selectedLabels Z ∩ {z | P < gamma z.2})

/- Proposition 5.4: epsilon is chosen before the label, interval, and threshold. -/


/- Fixed cutoff from §1.6, on nonnegative radii. -/
structure Cutoff where
  chi : ℝ → ℝ
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) chi
  nonneg : ∀ r, 0 ≤ r → 0 ≤ chi r
  le_one : ∀ r, 0 ≤ r → chi r ≤ 1
  decreasing : AntitoneOn chi (Set.Ici 0)
  one : ∀ r ∈ Set.Icc (0 : ℝ) 1, chi r = 1
  zero : ∀ r, 2 ≤ r → chi r = 0

/- Nonnegative extended potential: diagonal value is irrelevant to its Lebesgue convolution. -/
def potentialKernel (χ : Cutoff) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Set.Ioi r, ENNReal.ofReal (χ.chi u / u^2)
def selfPotential (χ : Cutoff) (g : Distribution) (t : ℝ) (x : Space) : ℝ≥0∞ :=
  ∫⁻ y : Space, potentialKernel χ ‖x-y‖ * densityEN g t y
def correctedMoment (χ : Cutoff) (g : Distribution) (s : ℝ) (t : ℝ) (c : Space) : ℝ≥0∞ :=
  (∫⁻ z : Phase, ENNReal.ofReal (phi (gamma z.2) * omega s c z.1 * g t z)) +
  (2 : ℝ≥0∞)⁻¹ * ∫⁻ z : Phase,
    selfPotential χ g t z.1 *
      ENNReal.ofReal ((logWeight (gamma z.2)^2 + 2*logWeight (gamma z.2)) *
        omega s c z.1 * g t z)
def transverse (r v : Space) : Space :=
  if r = 0 then 0 else v - (inner ℝ r v / ‖r‖^2) • r

def interaction (g : Distribution) (s R t : ℝ) (c : Space) : ℝ≥0∞ :=
  ∫⁻ z : Phase, ∫⁻ w : Phase,
    if ‖z.1-w.1‖ < R then ENNReal.ofReal
      (‖transverse (z.1-w.1) (velocity .relativistic z.2 - velocity .relativistic w.2)‖^2 /
        ‖z.1-w.1‖ * gamma w.2 * psi (gamma z.2) * omega s c z.1 * g t z * g t w)
    else 0

/- Proposition 4.8 (4.36): uniform in center, cutoff, and compact endpoint. -/


def localizedInteraction (g : Distribution) (R t : ℝ) (X u : Space) : ℝ≥0∞ :=
  ∫⁻ z in {z : Phase | ‖z.1-X‖ < R},
    ENNReal.ofReal (‖transverse (z.1-X) (velocity .relativistic z.2-u)‖^2 /
      ‖z.1-X‖ * gamma z.2 * g t z)

/- Lemma 5.3; uniform constants and all admissible target labels. -/


end HFM.Evolution
