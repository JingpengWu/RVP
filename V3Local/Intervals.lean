import V3.Statement

/-!
# The finite-interval convention in the manuscript

On [0,R] we take the derivative from within the interval at both endpoints.
No values of f outside [0,R] enter the conditions, and the integrability
of the fields will be a consequence of the weight. On [0,T) a solution
must satisfy these conditions on every shorter closed interval.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ArXivV3.Paper

/-- The literal one-sided version of (1.1), (1.6) on a single closed interval. -/
structure Slab (a b : ℝ) (rel : Bool) (u : Z → ℝ) (R : ℝ) (f : F) : Prop where
  trace : ∀ z, f 0 z = u z
  nonneg : ∀ t ∈ Icc 0 R, ∀ z, 0 ≤ f t z
  transport : ∀ t ∈ Icc 0 R, ∀ x p : E,
    derivWithin (fun s : ℝ => f s (x,p)) (Icc 0 R) t +
      inner ℝ (gradient (fun y : E => f t (y,p)) x) (speed rel p) +
      inner ℝ (gradient (fun q : E => f t (x,q)) p) (force f t x) = 0
  c1 : ContDiffOn ℝ 1 (fun q : ℝ × Z => f q.1 q.2) {q | q.1 ∈ Icc 0 R}
  diff : ∀ t ∈ Icc 0 R, Differentiable ℝ (force f t)
  cont : ContinuousOn (fun q : ℝ × E => force f q.1 q.2) (strip R)
  contD : ContinuousOn (fun q : ℝ × E => fderiv ℝ (force f q.1) q.2) (strip R)
  bdd : ∃ B : ℝ, ∀ t ∈ Icc 0 R, ∀ x,
    ‖force f t x‖ ≤ B ∧ ‖fderiv ℝ (force f t) x‖ ≤ B
  finite : normSum a b rel f R < ⊤

/-- A solution on [0,T), with (1.6) on each compact time interval. -/
def HalfOpen (a b : ℝ) (rel : Bool) (u : Z → ℝ) (T : ℝ) (f : F) : Prop :=
  0 < T ∧ ∀ R : ℝ, 0 < R → R < T → Slab a b rel u R f

/-- A maximal solution ending at the finite time T. -/
def Inextendible (a b : ℝ) (rel : Bool) (u : Z → ℝ) (T : ℝ) (f : F) : Prop :=
  ¬ ∃ S : ℝ, T < S ∧ ∃ g : F, HalfOpen a b rel u S g ∧
    ∀ t ∈ Ico 0 T, ∀ z, g t z = f t z

/-- A version with all quantifiers written directly over closed intervals. -/
def SlabTarget : Prop :=
  ∀ a b : ℝ, 1 < a → 3 < b → ∀ u : Z → ℝ, Data a b u →
    ∀ rel : Bool, ∃ f : F, (∀ R : ℝ, 0 < R → Slab a b rel u R f) ∧
      ∀ g : F, (∀ R : ℝ, 0 < R → Slab a b rel u R g) →
        ∀ t, 0 ≤ t → ∀ z, g t z = f t z

end ArXivV3.Paper

open Lean in
run_cmd do
  let modules := (← getEnv).header.moduleNames
  for m in modules do
    if (`HFM).isPrefixOf m then throwError "Project imports in the finite-interval definitions: {m}"
  logInfo "PASS one-sided slab formulation has no HFM imports"
