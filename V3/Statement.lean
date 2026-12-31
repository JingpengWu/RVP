import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# arXiv:2611.01004v3, Theorem 1.1. Independent target, pp. 1–3

PDF SHA-256 b8251e1c8648c3597bb3c14aac1eb35e350824450ca94fdea75436f3965a1357

This file imports only Mathlib. The two systems are indexed by true (rVP)
and false (VP). The collision diagonal has the harmless value K(0)=0.
The weight is the pointwise denominator of (1.4). The C¹ norm and gradient
bound use the actual Euclidean gradient and Lebesgue essential supremum.
The associated derivation in ArXivV3.lean proves absolute convergence of
both integrals for every candidate with these bounds.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace ArXivV3

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Z := E × E
abbrev F := ℝ → Z → ℝ

def jp (x : E) := Real.sqrt (1 + ‖x‖ ^ 2)
def K (r : E) := (‖r‖ ^ 3)⁻¹ • r
def rho (f : F) (t : ℝ) (x : E) := ∫ p : E, f t (x,p)
def force (f : F) (t : ℝ) (x : E) := ∫ y : E, rho f t y • K (x-y)
def speed (rel : Bool) (p : E) : E := if rel then (jp p)⁻¹ • p else p
def wt (a b : ℝ) (rel : Bool) (t : ℝ) (z : Z) : ℝ :=
  (jp (if rel then z.1 else z.1 - t • z.2)) ^ (-a) * (jp z.2) ^ (-b)

def strip (T : ℝ) : Set (ℝ × E) := {q | q.1 ∈ Set.Icc 0 T}

namespace Paper

/-- Length in ℝ⁶ from the two Euclidean gradients in ℝ³. -/
def gradSize (u : Z → ℝ) (z : Z) : ℝ :=
  Real.sqrt (‖gradient (fun x : E => u (x,z.2)) z.1‖ ^ 2 +
    ‖gradient (fun p : E => u (z.1,p)) z.2‖ ^ 2)

/-- Initial data in (1.5). The constraints on a,b occur in BothSystems. -/
def Data (a b : ℝ) (u : Z → ℝ) : Prop :=
  (∀ z, 0 ≤ u z) ∧ ContDiff ℝ 1 u ∧
  eLpNorm u ∞ volume + eLpNorm (gradSize u) ∞ volume < ⊤ ∧
  MemLp (fun z : Z => jp z.1 ^ a * jp z.2 ^ b * u z) ∞ volume

/-- The precise combination of pointwise and essential suprema in (1.4), (1.6). -/
def normSum (a b : ℝ) (rel : Bool) (f : F) (T : ℝ) : ℝ≥0∞ :=
  ⨆ t ∈ Set.Icc (0 : ℝ) T,
    (⨆ z, ENNReal.ofReal (|f t z| / wt a b rel t z)) +
    eLpNorm (gradSize (f t)) ∞ volume

/-- Equation (1.1), κ = +1. At t=0 the time derivative is from the right. -/
def Transport (rel : Bool) (f : F) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ x p : E,
    derivWithin (fun s : ℝ => f s (x,p)) (Set.Ici 0) t +
      inner ℝ (gradient (fun y : E => f t (y,p)) x) (speed rel p) +
      inner ℝ (gradient (fun q : E => f t (x,q)) p) (force f t x) = 0

/-- Classical solution on every finite closed time interval, including (1.6). -/
structure Solution (a b : ℝ) (rel : Bool) (u : Z → ℝ) (f : F) : Prop where
  trace : ∀ z, f 0 z = u z
  pos : ∀ t, 0 ≤ t → ∀ z, 0 ≤ f t z
  pde : Transport rel f
  c1 : ∀ T : ℝ, 0 < T →
    ContDiffOn ℝ 1 (fun q : ℝ × Z => f q.1 q.2) {q | q.1 ∈ Set.Icc 0 T}
  diff : ∀ t, 0 ≤ t → Differentiable ℝ (force f t)
  cont : ∀ T : ℝ, 0 < T → ContinuousOn (fun q : ℝ × E => force f q.1 q.2) (strip T)
  contD : ∀ T : ℝ, 0 < T →
    ContinuousOn (fun q : ℝ × E => fderiv ℝ (force f q.1) q.2) (strip T)
  bdd : ∀ T : ℝ, 0 < T → ∃ B : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x,
    ‖force f t x‖ ≤ B ∧ ‖fderiv ℝ (force f t) x‖ ≤ B
  finite : ∀ T : ℝ, 0 < T → normSum a b rel f T < ⊤

/-- Uniqueness compares only times in the domain [0,∞). -/
def WellPosed (a b : ℝ) (rel : Bool) (u : Z → ℝ) : Prop :=
  ∃ f : F, Solution a b rel u f ∧ ∀ g : F, Solution a b rel u g →
    ∀ t, 0 ≤ t → ∀ z, g t z = f t z

/-- Theorem 1.1, including both choices of velocity. -/
def BothSystems : Prop :=
  ∀ a b : ℝ, 1 < a → 3 < b → ∀ u : Z → ℝ, Data a b u →
    WellPosed a b true u ∧ WellPosed a b false u

end Paper
end ArXivV3

open Lean in
run_cmd do
  let modules := (← getEnv).header.moduleNames
  for m in modules do
    if (`HFM).isPrefixOf m then
      throwError "Unexpected project import in independent statement: {m}"
  logInfo "PASS independent v3 target has no HFM imports"
