import V3Local.Intervals
import Mathlib.Topology.Order.OrderClosed

/-!
# The local continuation statements, in paper notation
These targets use the ODE alone. In particular, no volume preservation,
transport identity or differentiability with respect to the label is
assumed of a candidate flow.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace ArXivV3.Paper

abbrev Paths := ℝ → Z → Z

/-- Formula (1.2). All initial phase points are included. -/
structure Flow (rel : Bool) (f : F) (T : ℝ) (Y : Paths) : Prop where
  start : ∀ z, Y 0 z = z
  position : ∀ t ∈ Ico 0 T, ∀ z,
    HasDerivWithinAt (fun r => (Y r z).1) (speed rel (Y t z).2) (Ici 0) t
  momentum : ∀ t ∈ Ico 0 T, ∀ z,
    HasDerivWithinAt (fun r => (Y r z).2) (force f t (Y t z).1) (Ici 0) t

/-- (2.1). ofReal includes the positive part. -/
def A (Y : Paths) (t : ℝ) : ℝ≥0∞ :=
  ⨆ z : Z, ⨆ s : Icc (0:ℝ) t, ENNReal.ofReal (jp (Y s z).2 - jp z.2)

/-- (6.1). -/
def Q (Y : Paths) (t : ℝ) : ℝ≥0∞ :=
  ⨆ z : Z, ⨆ s : Icc (0:ℝ) t, ENNReal.ofReal ‖(Y s z).2 - z.2‖

/-- Propositions 2.2 and 6.2. In the finite case the maximal solution
contains the domain of every competing local solution. A characteristic
flow exists, and every solution of (1.2) has the required blowup. -/
def Alternative (a b : ℝ) (rel : Bool) (u : Z → ℝ) : Prop :=
  (∃ f : F, Solution a b rel u f ∧
    (∀ g : F, Solution a b rel u g → ∀ t, 0 ≤ t → ∀ z, g t z = f t z) ∧
    ∀ T g, HalfOpen a b rel u T g → ∀ t ∈ Ico 0 T, ∀ z, g t z = f t z) ∨
  (∃ T f, HalfOpen a b rel u T f ∧ Inextendible a b rel u T f ∧
    (∀ U g, HalfOpen a b rel u U g → U ≤ T ∧ ∀ t ∈ Ico 0 U, ∀ z, g t z = f t z) ∧
    (∃ Y, Flow rel f T Y) ∧
    ∀ Y, Flow rel f T Y →
      Tendsto (if rel then A Y else Q Y) (𝓝[<] T) (𝓝 ⊤))

/-- Four terms on the left of (6.6). The spatial field derivative is a linear map. -/
def fourNorms (a b : ℝ) (rel : Bool) (f : F) (S : ℝ) : ℝ≥0∞ :=
  ⨆ t ∈ Icc (0 : ℝ) S,
    (⨆ z, ENNReal.ofReal (|f t z| / wt a b rel t z)) +
    eLpNorm (gradSize (f t)) ∞ volume +
    eLpNorm (force f t) ∞ volume +
    eLpNorm (fderiv ℝ (force f t)) ∞ volume

/-- Constants before the data. The unweighted bound D is on the actual Euclidean gradient. -/
def Estimate (a b : ℝ) (rel : Bool) (B D S M : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ u, Data a b u →
    (⨆ z, ENNReal.ofReal (|u z| / wt a b rel 0 z)) ≤ ENNReal.ofReal B →
    eLpNorm (gradSize u) ∞ volume ≤ ENNReal.ofReal D →
    ∀ T, S < T → ∀ f, HalfOpen a b rel u T f →
      ∀ Y, Flow rel f T Y → (if rel then A Y S else Q Y S) ≤ ENNReal.ofReal M →
        fourNorms a b rel f S ≤ ENNReal.ofReal C

end ArXivV3.Paper
open Lean in
run_cmd do
  let modules := (← getEnv).header.moduleNames
  for m in modules do
    if (`HFM).isPrefixOf m then throwError "Project imports in local theory targets: {m}"
  logInfo "PASS independent ODE and continuation targets have no HFM imports"
