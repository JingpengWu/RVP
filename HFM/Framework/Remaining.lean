import HFM.Framework.Evolution

noncomputable section
open MeasureTheory Filter
open scoped ENNReal BigOperators
namespace HFM.Evolution.Remaining

def momentumIncrement {d T f₀ f} (Z : Characteristics d T f₀ f) (S : ℝ) : ℝ≥0∞ :=
  ⨆ z : Phase, ⨆ t : Set.Icc (0 : ℝ) S, ENNReal.ofReal ‖(Z.flow t z).2-z.2‖
def Extends (W : Weights) (d : Dynamics) (f₀ : Phase → ℝ)
    (T : ℝ) (f : Distribution) : Prop :=
  ∃ S : ℝ, T < S ∧ ∃ g : Distribution, LocalClassical W d f₀ S g ∧
    ∀ t ∈ times T, ∀ z, g t z = f t z

/- A fixed norm bound gives one positive lifespan for every datum with that bound. -/


def kineticEN (g : Distribution) (t : ℝ) (x : Space) : ℝ≥0∞ :=
  HFM.Static.e (fun p => g t (x,p))

variable (W : Weights) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
  (h₀ : InitialData W f₀) (hf : LocalClassical W .relativistic f₀ T f)
  (Z : Characteristics .relativistic T f₀ f)

/- Remaining estimates of Lemma 5.2, all initial thresholds and centers uniform. -/

/- Nonrelativistic active population hypotheses, all concrete and measurable.
M is an upper bound so the eventual constants are uniform for bounded active masses. -/
structure ActivePopulation (W : Weights) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (Z : Characteristics .nonrelativistic T f₀ f) (C₀ F M B₀ : ℝ) where
  labels : Set Phase
  measurable : MeasurableSet labels
  initial_envelope : ∀ z, labels.indicator f₀ z ≤ C₀ * momentumWeight W z.2
  initial_bound : ∀ z, f₀ z ≤ F
  mass_bound : (∫⁻ z : Phase, ENNReal.ofReal (labels.indicator f₀ z)) ≤ ENNReal.ofReal M
  remainder_bound : ∀ t ∈ times T, ∀ x,
    ‖electricField f t x - electricField (population Z labels) t x‖ ≤ B₀

def activeLow {W f₀ T f Z C₀ F M B₀}
    (A : ActivePopulation W f₀ T f Z C₀ F M B₀) (P : ℝ) : Distribution :=
  population Z (A.labels ∩ {z | ‖z.2‖ ≤ P})
def massTransverse (g : Distribution) (t : ℝ) (X V : Space) : ℝ≥0∞ :=
  ∫⁻ z : Phase, ENNReal.ofReal
    (g t z * ‖transverse (X-z.1) (V-z.2)‖^2 / ‖X-z.1‖)
abbrev unit := HFM.Static.unit
def massAction (g : Distribution) (t : ℝ) (X V : Space) : ℝ :=
  ∫ z : Phase, g t z * inner ℝ (V-z.2) (unit (X-z.1))

/- Lemma 6.2; constants precede all solutions, thresholds, intervals and targets. -/


/- Lemma 6.3 short-time force impulse, independent of the full mass. -/


/- Continuation bound on every fixed finite observation horizon S. -/


/- Spatial approximations (not assumed uniformly finite in total mass). -/
def truncatedData (χ : Cutoff) (f₀ : Phase → ℝ) (N : ℝ) (z : Phase) : ℝ :=
  χ.chi (‖z.1‖ / N) * f₀ z

def activeLabels {T f₀ f} (Z : Characteristics .nonrelativistic T f₀ f)
    (S R₀ : ℝ) : Set Phase :=
  {z | ‖z.1‖ ≤ R₀ ∨ (R₀ < ‖z.1‖ ∧ ∃ t ∈ Set.Icc (0 : ℝ) S,
    1 < ‖(Z.flow t z).2-z.2‖)}

/- Lemma 6.4: radius and bounds are chosen before all spatial approximations. -/


abbrev Tensor := HFM.Static.Tensor
abbrev outer := HFM.Static.outer
abbrev contract := HFM.Static.contract
def trace (A : Tensor) : ℝ := ∑ i, A i i
def current (g : Distribution) (t : ℝ) (x : Space) : Space :=
  HFM.Static.current (fun y p => g t (y,p)) x
def momentum (g : Distribution) (t : ℝ) (x : Space) : Space :=
  ∫ p : Space, g t (x,p) • p
def kinetic (g : Distribution) (t : ℝ) (x : Space) : ℝ :=
  ∫ p : Space, gamma p * g t (x,p)
def kineticStress (g : Distribution) (t : ℝ) (x : Space) : Tensor :=
  fun i j => ∫ p : Space, gamma p * g t (x,p) *
    (velocity .relativistic p) i * (velocity .relativistic p) j
def bondStress (χ : Cutoff) (g : Distribution) (t : ℝ) (x : Space) : Tensor :=
  fun i j => (1/2 : ℝ) * ∫ θ in Set.Icc (0 : ℝ) 1, ∫ r : Space,
    χ.chi ‖r‖ / ‖r‖^3 * density g t (x-θ • r) * density g t (x+(1-θ) • r) * r i * r j
def bondEnergy (χ : Cutoff) (g : Distribution) (t : ℝ) (x : Space) : ℝ :=
  trace (bondStress χ g t x)
def bondFlux (χ : Cutoff) (g : Distribution) (t : ℝ) (x : Space) : Space :=
  (1/2 : ℝ) • ∫ θ in Set.Icc (0 : ℝ) 1, ∫ r : Space,
    let J := ((1-θ)*density g t (x+(1-θ) • r)) • current g t (x-θ • r) +
      (θ*density g t (x-θ • r)) • current g t (x+(1-θ) • r)
    (χ.chi ‖r‖ / ‖r‖) • (J + (inner ℝ (unit r) J) • unit r)
def bondError (χ : Cutoff) (g : Distribution) (t : ℝ) (x : Space) : ℝ :=
  (1/2 : ℝ) * ∫ θ in Set.Icc (0 : ℝ) 1, ∫ r : Space,
    deriv χ.chi ‖r‖ / ‖r‖ * inner ℝ (unit r)
      (density g t (x-θ • r) • current g t (x+(1-θ) • r) -
       density g t (x+(1-θ) • r) • current g t (x-θ • r))
def localEnergy (χ : Cutoff) (g : Distribution) (t : ℝ) (x : Space) : ℝ :=
  kinetic g t x + bondEnergy χ g t x
def localFlux (χ : Cutoff) (g : Distribution) (t : ℝ) (x : Space) : Space :=
  momentum g t x + bondFlux χ g t x
def localStress (χ : Cutoff) (g : Distribution) (t : ℝ) (x : Space) : Tensor :=
  kineticStress g t x + bondStress χ g t x
def nearField (χ : Cutoff) (g : Distribution) (t : ℝ) (x : Space) : Space :=
  ∫ y : Space, (χ.chi ‖x-y‖ * density g t y) • coulomb (x-y)
def complementField (χ : Cutoff) (g f : Distribution) (t : ℝ) (x : Space) : Space :=
  electricField f t x - nearField χ g t x

def spatialGradient (φ : ℝ × Space → ℝ) (t : ℝ) (x : Space) : Space :=
  (WithLp.toLp 2 (fun i : Fin 3 => fderiv ℝ (fun y => φ (t,y)) x (basis i)))
def testFunction (S : ℝ) (φ : ℝ × Space → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧
    tsupport φ ⊆ {q | q.1 ∈ Set.Ioo (0 : ℝ) S}

/- Weak energy balance tested against every smooth compactly supported spacetime scalar. -/
def energyBalanceIntegrand (χ : Cutoff) (g f : Distribution)
    (φ : ℝ × Space → ℝ) (q : ℝ × Space) : ℝ :=
  localEnergy χ g q.1 q.2 * deriv (fun t => φ (t,q.2)) q.1 +
  inner ℝ (localFlux χ g q.1 q.2) (spatialGradient φ q.1 q.2) +
  (inner ℝ (current g q.1 q.2) (complementField χ g f q.1 q.2) +
    bondError χ g q.1 q.2) * φ q

def EnergyBalance (χ : Cutoff) (g f : Distribution) (S : ℝ) : Prop :=
  ∀ φ : ℝ × Space → ℝ, testFunction S φ →
    Integrable (energyBalanceIntegrand χ g f φ) ∧
      (∫ q : ℝ × Space, energyBalanceIntegrand χ g f φ q) = 0

def momentumBalanceIntegrand (χ : Cutoff) (g f : Distribution)
    (φ : ℝ × Space → ℝ) (i : Fin 3) (q : ℝ × Space) : ℝ :=
  (momentum g q.1 q.2) i * deriv (fun t => φ (t,q.2)) q.1 +
  (∑ j, localStress χ g q.1 q.2 i j * (spatialGradient φ q.1 q.2) j) +
  density g q.1 q.2 * (complementField χ g f q.1 q.2) i * φ q

def MomentumBalance (χ : Cutoff) (g f : Distribution) (S : ℝ) : Prop :=
  ∀ φ : ℝ × Space → ℝ, testFunction S φ → ∀ i : Fin 3,
    Integrable (momentumBalanceIntegrand χ g f φ i) ∧
      (∫ q : ℝ × Space, momentumBalanceIntegrand χ g f φ i q) = 0

/- Lemma 4.4: positivity, flux bound, distributional balances and local energy. -/


def distanceMultiplier (χ : Cutoff) (x : Space) : ℝ :=
  ∫ r in Set.Icc (0 : ℝ) ‖x‖, χ.chi (r/4)
def gradDistance (χ : Cutoff) (x : Space) : Space :=
  WithLp.toLp 2 (fun i : Fin 3 => fderiv ℝ (distanceMultiplier χ) x (basis i))
def hessDistance (χ : Cutoff) (x : Space) : Tensor :=
  fun i j => (fderiv ℝ (gradDistance χ) x (basis j)) i
def actionB (χ : Cutoff) (g : Distribution) (t : ℝ) (X : Space) : Space :=
  ∫ y : Space, localEnergy χ g t y • gradDistance χ (X-y)
def actionXi (χ : Cutoff) (g : Distribution) (t : ℝ) (X : Space) : ℝ :=
  ∫ y : Space, inner ℝ (momentum g t y) (gradDistance χ (X-y))
def targetAction (χ : Cutoff) (g : Distribution) (t : ℝ) (X u : Space) : ℝ :=
  inner ℝ u (actionB χ g t X) - actionXi χ g t X

def kineticActionTerm (χ : Cutoff) (g : Distribution) (t : ℝ) (X u : Space) : ℝ :=
  ∫ z : Phase, gamma z.2 * g t z *
    contract (outer (velocity .relativistic z.2-u) (velocity .relativistic z.2-u))
      (hessDistance χ (X-z.1))
def relativeBondTerm (χ : Cutoff) (g : Distribution) (t : ℝ) (X u : Space) : ℝ :=
  ∫ y : Space, contract
    (bondStress χ g t y + bondEnergy χ g t y • outer u u - outer u (bondFlux χ g t y))
    (hessDistance χ (X-y))
def actionSource (χ : Cutoff) (g f : Distribution) (t : ℝ) (X u : Space) : ℝ :=
  ∫ y : Space, inner ℝ
    ((inner ℝ (current g t y) (complementField χ g f t y) + bondError χ g t y) • u -
      density g t y • complementField χ g f t y) (gradDistance χ (X-y))

/- Lemma 4.5: uniform action bounds, semimonotonicity, a.e. action identity and errors. -/


/- Lemma 4.6, keeping the localized transverse interaction extended-valued. -/


def logMoment (g : Distribution) (s t : ℝ) (c : Space) : ℝ≥0∞ :=
  ∫⁻ z : Phase, ENNReal.ofReal (phi (gamma z.2)*omega s c z.1*g t z)
def absoluteForce (g f : Distribution) (s t : ℝ) (c : Space) : ℝ≥0∞ :=
  ∫⁻ z : Phase, ENNReal.ofReal (‖electricField f t z.1‖*omega s c z.1*g t z)
def absoluteWork (g f : Distribution) (s t : ℝ) (c : Space) : ℝ≥0∞ :=
  ∫⁻ z : Phase, ENNReal.ofReal (|inner ℝ (velocity .relativistic z.2) (electricField f t z.1)| *
    logWeight (gamma z.2)*omega s c z.1*g t z)
def phiPrime (q : ℝ) : ℝ := logWeight q^2 + 2*logWeight q
def phiSecond (q : ℝ) : ℝ := 2*(logWeight q+1)/q
def pairQ (g : Distribution) (s t : ℝ) (c : Space) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ * ∫⁻ z : Phase, ∫⁻ w : Phase,
    if ‖z.1-w.1‖ < 1 then ENNReal.ofReal
      ((|inner ℝ (velocity .relativistic z.2) (unit (z.1-w.1))| +
        |inner ℝ (velocity .relativistic w.2) (unit (z.1-w.1))|) / ‖z.1-w.1‖^2 *
       |phiPrime (gamma z.2)-phiPrime (gamma w.2)| *
       ((omega s c z.1+omega s c w.1)/2)*g t z*g t w) else 0
def pairC (g : Distribution) (s t : ℝ) (c : Space) : ℝ≥0∞ :=
  ∫⁻ z : Phase, ∫⁻ w : Phase,
    if ‖z.1-w.1‖ < 1 then ENNReal.ofReal
      (|logWeight (gamma z.2)-logWeight (gamma w.2)| / ‖z.1-w.1‖^2 *
       ((omega s c z.1+omega s c w.1)/2)*g t z*g t w) else 0

/- Lemma 4.7, W is the absolute force functional rather than a potential correction. -/


/- Integrability obligations for the real-valued finite-cutoff formulas. These
are conclusions to prove, not hypotheses silently replacing the analytic work. -/
def FiniteCutoffIntegrable (χ : Cutoff) (g f : Distribution) (S : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) S,
    (∀ x : Space,
      Integrable (fun p : Space => g t (x,p)) ∧
      Integrable (fun p : Space => gamma p*g t (x,p)) ∧
      Integrable (fun p : Space => g t (x,p) • p) ∧
      Integrable (fun p : Space => g t (x,p) • velocity .relativistic p) ∧
      Integrable (fun y : Space => density g t y • coulomb (x-y)) ∧
      Integrable (fun y : Space => (χ.chi ‖x-y‖*density g t y) • coulomb (x-y)) ∧
      Integrable (fun p : Space => (phiSecond (gamma p)*g t (x,p)) • velocity .relativistic p)) ∧
    (∀ x : Space, ∀ i j : Fin 3,
      Integrable (fun p : Space => gamma p*g t (x,p)*
        (velocity .relativistic p) i*(velocity .relativistic p) j) ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) 1, Integrable (fun r : Space =>
        χ.chi ‖r‖ / ‖r‖^3*density g t (x-θ • r)*density g t (x+(1-θ) • r)*r i*r j)) ∧
      IntegrableOn (fun θ : ℝ => ∫ r : Space,
        χ.chi ‖r‖ / ‖r‖^3*density g t (x-θ • r)*density g t (x+(1-θ) • r)*r i*r j)
          (Set.Icc (0 : ℝ) 1)) ∧
    (∀ x : Space,
      (∀ θ ∈ Set.Icc (0 : ℝ) 1, Integrable (fun r : Space =>
        let J := ((1-θ)*density g t (x+(1-θ) • r)) • current g t (x-θ • r) +
          (θ*density g t (x-θ • r)) • current g t (x+(1-θ) • r)
        (χ.chi ‖r‖ / ‖r‖) • (J + (inner ℝ (unit r) J) • unit r))) ∧
      IntegrableOn (fun θ : ℝ => ∫ r : Space,
        let J := ((1-θ)*density g t (x+(1-θ) • r)) • current g t (x-θ • r) +
          (θ*density g t (x-θ • r)) • current g t (x+(1-θ) • r)
        (χ.chi ‖r‖ / ‖r‖) • (J + (inner ℝ (unit r) J) • unit r)) (Set.Icc (0 : ℝ) 1) ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) 1, Integrable (fun r : Space =>
        deriv χ.chi ‖r‖ / ‖r‖ * inner ℝ (unit r)
          (density g t (x-θ • r) • current g t (x+(1-θ) • r) -
           density g t (x+(1-θ) • r) • current g t (x-θ • r)))) ∧
      IntegrableOn (fun θ : ℝ => ∫ r : Space,
        deriv χ.chi ‖r‖ / ‖r‖ * inner ℝ (unit r)
          (density g t (x-θ • r) • current g t (x+(1-θ) • r) -
           density g t (x+(1-θ) • r) • current g t (x-θ • r))) (Set.Icc (0 : ℝ) 1)) ∧
    (∀ X u : Space,
      Integrable (fun y : Space => localEnergy χ g t y • gradDistance χ (X-y)) ∧
      Integrable (fun y : Space => inner ℝ (momentum g t y) (gradDistance χ (X-y))) ∧
      Integrable (fun z : Phase => gamma z.2*g t z *
        contract (outer (velocity .relativistic z.2-u) (velocity .relativistic z.2-u))
          (hessDistance χ (X-z.1))) ∧
      Integrable (fun y : Space => contract
        (bondStress χ g t y + bondEnergy χ g t y • outer u u - outer u (bondFlux χ g t y))
        (hessDistance χ (X-y))) ∧
      Integrable (fun y : Space => inner ℝ
        ((inner ℝ (current g t y) (complementField χ g f t y) + bondError χ g t y) • u -
          density g t y • complementField χ g f t y) (gradDistance χ (X-y))))

/- Finite active-mass action integral is an actual Bochner integral. -/


/- Characteristic construction required by both local-theory branches; C¹
phase dependence and the inverse are conclusions, not assumptions of continuation. -/


end HFM.Evolution.Remaining
