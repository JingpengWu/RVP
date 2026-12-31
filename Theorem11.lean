import PaperDetails

/-!
# Theorem 1.1, page 3 of arXiv:2611.01004v3

Read ArXivV3.Paper.theorem_1_1 below with Data in V3/Statement.lean
and Slab in V3Local/Intervals.lean. Both definition files import only
Mathlib, directly or through the independent definitions. The theorem uses
∃! on functions with domain [0,∞). The value of a representative at
negative times does not participate in its transport equation or uniqueness.

The development also proves that the chosen exponents cannot change
the solution. The comparison needs only local uniqueness.

Prepared with AI assistance for the v3 review.
-/

noncomputable section
open Set HFM.Revised
open scoped NNReal
namespace ArXivV3.Paper

/-- Choose values for negative times to use the real-variable calculus on
each [0,T]. All time derivatives in Slab are taken within [0,T]. -/
def futureValues (g : ℝ≥0 → Z → ℝ) : F := fun t => g t.toNNReal

private theorem choose_law (rel : Bool) : ∃ d, isRel d = rel := by
  cases rel
  · exact ⟨.nonrelativistic,rfl⟩
  · exact ⟨.relativistic,rfl⟩

private theorem restrict_future {a b : ℝ} {u : Z → ℝ} {rel : Bool} {f : F}
    (ha : 1 < a) (hb : 3 < b) (h : ∀ T : ℝ, 0 < T → Slab a b rel u T f) :
    ∀ T : ℝ, 0 < T → Slab a b rel u T (futureValues (fun t => f t)) := by
  intro T hT
  obtain ⟨d,rfl⟩ := choose_law rel
  let W : Exponents := ⟨a,b,ha,hb⟩
  obtain ⟨g,he,hg⟩ := (closed_iff W d u T hT f).mp (h T hT)
  refine (closed_iff W d u T hT _).mpr ⟨g,?_,hg⟩
  intro t ht
  exact (he ht).trans (congrArg f (Real.coe_toNNReal t ht.1).symm)

/-- Equivalence of the literal ∃! formulation and BothSystems, independently
of the global existence theorems. This also checks the endpoint convention. -/
theorem future_iff :
    (∀ a b : ℝ, 1 < a → 3 < b → ∀ u : Z → ℝ, Data a b u →
      ∀ rel : Bool, ∃! f : ℝ≥0 → Z → ℝ, ∀ T : ℝ, 0 < T → Slab a b rel u T (futureValues f))
      ↔ BothSystems := by
  rw [← slab_target_iff]
  constructor
  · intro h a b ha hb u hu rel
    obtain ⟨f,hf,unique⟩ := h a b ha hb u hu rel
    refine ⟨futureValues f,hf,?_⟩
    intro g hg t ht z
    have e := congrFun (congrFun (unique (fun s => g s) (restrict_future ha hb hg)) t.toNNReal) z
    simpa only [Real.coe_toNNReal _ ht,futureValues] using e
  · intro h a b ha hb u hu rel
    obtain ⟨f,hf,unique⟩ := h a b ha hb u hu rel
    refine ⟨fun s => f s,restrict_future ha hb hf,?_⟩
    intro g hg
    funext t z
    simpa only [futureValues,Real.toNNReal_coe] using unique (futureValues g) hg t t.2 z

/-- Theorem 1.1. The two choices of rel give rVP (true) and VP (false).
Data is (1.5). Slab is (1.1) with κ = +1 and the full condition (1.6),
including (1.3)–(1.4) and the initial trace. -/
theorem theorem_1_1 :
    ∀ a b : ℝ, 1 < a → 3 < b → ∀ u : Z → ℝ, Data a b u →
      ∀ rel : Bool, ∃! f : ℝ≥0 → Z → ℝ, ∀ T : ℝ, 0 < T → Slab a b rel u T (futureValues f) :=
  future_iff.mpr v3_mollified

/-- The original manuscript theorem's full type, with its additional local
agreement clause, is equivalent to the literal ∃! formulation. -/
theorem future_iff_manuscript :
    (∀ a b : ℝ, 1 < a → 3 < b → ∀ u : Z → ℝ, Data a b u →
      ∀ rel : Bool, ∃! f : ℝ≥0 → Z → ℝ, ∀ T : ℝ, 0 < T → Slab a b rel u T (futureValues f))
      ↔ ManuscriptTarget :=
  future_iff.trans manuscript_target_iff.symm

/-- Exactly the same target, now using the original revised entry point.
The audit checks both the positive and negative dependency requirements. -/
theorem theorem_1_1_archive :
    ∀ a b : ℝ, 1 < a → 3 < b → ∀ u : Z → ℝ, Data a b u →
      ∀ rel : Bool, ∃! f : ℝ≥0 → Z → ℝ, ∀ T : ℝ, 0 < T → Slab a b rel u T (futureValues f) :=
  future_iff_manuscript.mpr HFM.Revised.theorem_1_1_manuscript

private theorem weaken {W V : Exponents} {d : HFM.Dynamics} {u : Z → ℝ} {f : F}
    (ha : V.a ≤ W.a) (hb : V.b ≤ W.b) (h : GlobalClassical W d u f) :
    GlobalClassical V d u f := by
  refine ⟨h.c1,h.nonneg,h.initial,h.density_integrable,h.field_integrable,h.field_differentiable,
    h.vlasov,?_,h.derivative_bound,h.field_continuous,h.field_derivative_continuous,h.field_bounded⟩
  intro T hT
  obtain ⟨C,hC,hbnd⟩ := h.weighted_bound T hT
  refine ⟨C,hC,?_⟩
  intro t ht z
  apply (hbnd t ht z).trans
  apply mul_le_mul_of_nonneg_left _ hC
  have h1 (x : E) : 1 ≤ HFM.bracket x := by
    unfold HFM.bracket
    exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg ‖x‖))
  have hle (x p : E) : spatialWeight W x * momentumWeight W p ≤
      spatialWeight V x * momentumWeight V p :=
    mul_le_mul (Real.rpow_le_rpow_of_exponent_le (h1 x) (neg_le_neg ha))
      (Real.rpow_le_rpow_of_exponent_le (h1 p) (neg_le_neg hb))
      (Real.rpow_nonneg (zero_le_one.trans (h1 p)) _)
      (Real.rpow_nonneg (zero_le_one.trans (h1 x)) _)
  cases d
  · exact hle _ _
  · exact hle _ _

/-- Two candidates with the same data agree even if their admissible pairs
of exponents differ. Apply local uniqueness at the componentwise minimum. -/
theorem unique_across_weights {a b c e : ℝ} (ha : 1 < a) (hb : 3 < b)
    (hc : 1 < c) (he : 3 < e) {u : Z → ℝ} {rel : Bool} {f g : ℝ≥0 → Z → ℝ}
    (hf : ∀ T : ℝ, 0 < T → Slab a b rel u T (futureValues f))
    (hg : ∀ T : ℝ, 0 < T → Slab c e rel u T (futureValues g)) : g = f := by
  obtain ⟨d,rfl⟩ := choose_law rel
  let W : Exponents := ⟨a,b,ha,hb⟩
  let V : Exponents := ⟨c,e,hc,he⟩
  let M : Exponents := ⟨min a c,min b e,lt_min ha hc,lt_min hb he⟩
  have h₁ : GlobalClassical M d u (futureValues f) :=
    weaken (W:=W) (min_le_left a c) (min_le_left b e)
      ((classical_iff W d u _).mp ((solution_slabs _ _ _ _ _).mpr hf))
  have h₂ : GlobalClassical M d u (futureValues g) :=
    weaken (W:=V) (min_le_right a c) (min_le_right b e)
      ((classical_iff V d u _).mp ((solution_slabs _ _ _ _ _).mpr hg))
  funext t z
  have ht : 0 < (t:ℝ)+1 := by positivity
  have h := same_open_unique M d u _ _ _ (global_open_restrict h₁ _ ht)
    (global_open_restrict h₂ _ ht) t ⟨t.2,by linarith⟩ z
  simpa only [futureValues,Real.toNNReal_coe] using h

#print axioms future_iff
#print axioms theorem_1_1
#print axioms future_iff_manuscript
#print axioms theorem_1_1_archive
#print axioms unique_across_weights
end ArXivV3.Paper
