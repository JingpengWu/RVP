import Coordinates
import Steps45

/-!
# Theorem 1.1 of arXiv:2611.01004v3

Feimin Huang, Jingpeng Wu, Hang Xiong
*Global classical solutions of the repulsive relativistic Vlasov–Poisson system*

The statement below uses six real coordinates, ordered as position followed
by momentum, and two existence and uniqueness assertions. All notation in
the statement is local. After elaboration its type uses only Lean and Mathlib.
Verification.lean checks this by traversing the dependency graph of the type.

The two inner products use the corresponding partial gradients. The norm in
(1.6) uses the full six-dimensional gradient. The derivatives at 0 and T
are one-sided. The choice of values outside the slab has no effect.
-/

namespace RVP
open MeasureTheory Set
open scoped ENNReal NNReal
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

-- Local notation with bound variables is checked at each use.
set_option quotPrecheck false
local notation "R3" => EuclideanSpace ℝ (Fin 3)
local notation "R6" => EuclideanSpace ℝ (Fin 6)
local notation "Parts" => (EuclideanSpace.finAddEquivProd (n := 3) (m := 3) :
  R6 ≃L[ℝ] R3 × R3)
local notation "Bracket" => (fun x : R3 => Real.sqrt (1 + ‖x‖ ^ 2))

-- (1.1) with κ = +1. The kernel takes the value zero on the diagonal.
local notation "Field" => (fun (g : ℝ → R6 → ℝ) (t : ℝ) (x : R3) =>
  ∫ y : R3, (∫ p : R3, g t ((Parts).symm (y,p))) • ((‖x-y‖ ^ 3)⁻¹ • (x-y)))

-- (1.5). Only the function value carries the algebraic weight.
local notation "Initial" => (fun (a b : ℝ) (u : R6 → ℝ) =>
  (∀ z, 0 ≤ u z) ∧ ContDiff ℝ 1 u ∧
  eLpNorm u ∞ volume + eLpNorm (gradient u) ∞ volume < ⊤ ∧
  MemLp (fun z => Bracket (Parts z).1 ^ a * Bracket (Parts z).2 ^ b * u z) ∞ volume)

-- The Cauchy problem and (1.6) on one closed time interval.
local notation "ClassicalOn" => (fun (u : R6 → ℝ) (v : R3 → R3)
    (W : ℝ → R6 → ℝ) (f : ℝ≥0 → R6 → ℝ) (T : ℝ) =>
  let g := fun t : ℝ => f t.toNNReal
  let E := Field g
  (∀ z, g 0 z = u z) ∧
  (∀ t ∈ Icc (0 : ℝ) T, ∀ z, 0 ≤ g t z) ∧
  (∀ t ∈ Icc (0 : ℝ) T, ∀ x p : R3,
    derivWithin (fun s : ℝ => g s ((Parts).symm (x,p))) (Icc 0 T) t +
      inner ℝ (gradient (fun y : R3 => g t ((Parts).symm (y,p))) x) (v p) +
      inner ℝ (gradient (fun q : R3 => g t ((Parts).symm (x,q))) p) (E t x) = 0) ∧
  ContDiffOn ℝ 1 (fun q : ℝ × R6 => g q.1 q.2) {q | q.1 ∈ Icc 0 T} ∧
  (∀ t ∈ Icc (0 : ℝ) T, Differentiable ℝ (E t)) ∧
  ContinuousOn (fun q : ℝ × R3 => E q.1 q.2) {q | q.1 ∈ Icc 0 T} ∧
  ContinuousOn (fun q : ℝ × R3 => fderiv ℝ (E q.1) q.2) {q | q.1 ∈ Icc 0 T} ∧
  (∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
    ‖E t x‖ ≤ B ∧ ‖fderiv ℝ (E t) x‖ ≤ B) ∧
  (⨆ t ∈ Icc (0 : ℝ) T, (⨆ z, ENNReal.ofReal (|g t z| / W t z)) +
    eLpNorm (gradient (g t)) ∞ volume) < ⊤)

-- Theorem 1.1. In order, the relativistic and nonrelativistic velocities
-- with the corresponding weights in (1.3)–(1.4).
local notation "AsPrinted" => (
  ∀ a b : ℝ, 1 < a → 3 < b → ∀ u : R6 → ℝ, Initial a b u →
    (∃! f : ℝ≥0 → R6 → ℝ, ∀ T : ℝ, 0 < T →
      ClassicalOn u (fun p => (Bracket p)⁻¹ • p)
        (fun _ z => Bracket (Parts z).1 ^ (-a) * Bracket (Parts z).2 ^ (-b)) f T) ∧
    (∃! f : ℝ≥0 → R6 → ℝ, ∀ T : ℝ, 0 < T →
      ClassicalOn u (fun p => p)
        (fun t z => Bracket ((Parts z).1 - t • (Parts z).2) ^ (-a) *
          Bracket (Parts z).2 ^ (-b)) f T))
set_option quotPrecheck true

open Coordinates

/-- Check (1.5) independently of any existence theorem. -/
theorem initial_iff (a b : ℝ) (u : R6 → ℝ) :
    Initial a b u ↔ ArXivV3.Paper.Data a b (paired u) := data_iff a b u

/-- Compare all nine clauses for each candidate on each interval. -/
theorem candidate_iff (a b : ℝ) (u : R6 → ℝ) (rel : Bool)
    (f : ℝ≥0 → R6 → ℝ) (T : ℝ) :
    ClassicalOn u (speed rel) (weight a b rel) f T ↔
      Slab a b rel u T (fun t => f t.toNNReal) := by
  let g := fun t : ℝ => f t.toNNReal
  refine Iff.trans ?_ (slab_iff a b rel u T g).symm
  constructor
  · rintro ⟨h₀,hn,hp,hc,hd,hE,hD,hB,hw⟩
    exact ⟨fun z => h₀ ((Parts).symm z), fun t ht z => hn t ht ((Parts).symm z),
      hp, (space_time g T).mp hc, hd,hE,hD,hB,
      (exact_normSum a b rel g T hc).symm.trans_lt hw⟩
  · intro h
    have hc := (space_time g T).mpr h.c1
    refine ⟨?_,?_,h.transport,hc,h.diff,h.cont,h.contD,h.bdd,
      (exact_normSum a b rel g T hc).trans_lt h.finite⟩
    · intro z
      change g 0 z = u z
      simpa only [paired, Coordinates.split.symm_apply_apply] using h.trace (Coordinates.split z)
    · intro t ht z
      change 0 ≤ g t z
      simpa only [paired, Coordinates.split.symm_apply_apply] using h.nonneg t ht (Coordinates.split z)

private theorem one_iff (a b : ℝ) (u : R6 → ℝ) (rel : Bool) :
    (∃! f : ℝ≥0 → R6 → ℝ, ∀ T : ℝ, 0 < T →
      ClassicalOn u (speed rel) (weight a b rel) f T) ↔
    (∃! f : ℝ≥0 → R6 → ℝ, ∀ T : ℝ, 0 < T →
      Slab a b rel u T (fun t => f t.toNNReal)) := by
  apply existsUnique_congr
  intro f
  exact forall_congr' (fun T => imp_congr_right (fun _ => candidate_iff a b u rel f T))

/-- Passage from the two printed cases to the compact statement in Steps45.lean. -/
theorem printed_iff : AsPrinted ↔
    (∀ a b : ℝ, 1 < a → 3 < b → ∀ u : ArXivV3.Z → ℝ, ArXivV3.Paper.Data a b u →
      ∀ rel : Bool, ∃! f : ℝ≥0 → ArXivV3.Z → ℝ, ∀ T : ℝ, 0 < T →
        ArXivV3.Paper.Slab a b rel u T (ArXivV3.Paper.futureValues f)) := by
  apply Iff.trans _ target_iff
  constructor
  · intro h a b ha hb u hu rel
    obtain ⟨hr,hn⟩ := h a b ha hb u hu
    cases rel
    · exact (one_iff a b u false).mp hn
    · exact (one_iff a b u true).mp hr
  · intro h a b ha hb u hu
    exact ⟨(one_iff a b u true).mpr (h a b ha hb u hu true),
      (one_iff a b u false).mpr (h a b ha hb u hu false)⟩

/-- Equivalence to the complete type of HFM.Revised.theorem_1_1_manuscript. -/
theorem manuscript_iff : AsPrinted ↔ ArXivV3.Paper.ManuscriptTarget :=
  printed_iff.trans ArXivV3.Paper.future_iff_manuscript

/-- Theorem 1.1, arXiv:2611.01004v3, page 3. -/
theorem theorem_1_1 : AsPrinted :=
  printed_iff.mpr ArXivV3.Paper.theorem_1_1_pages

#print axioms manuscript_iff
#print axioms theorem_1_1
end RVP
