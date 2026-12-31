import HFM.Revised.Numbered.Family

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace HFM.Revised.Numbered.Family
open Evolution Remaining
set_option maxRecDepth 100000
set_option maxHeartbeats 0
variable (W : Exponents) (T B : ℝ)

theorem lemma_4_1 :
    (∃ C : ℝ, 0 < C ∧ ∀ d : Sample W T B, ∀ t ∈ times T, ∀ x p, d.solution t (x,p) ≤ C * wZero W.a x) ∧
    (∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧ ∀ d : Sample W T B, ∀ t ∈ times T, ∀ c,
      ∫⁻ x in Metric.ball c R, densityEN d.solution t x ≤ ENNReal.ofReal (C * wZero W.a c)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ d : Sample W T B, ∀ t ∈ times T, ∀ x,
      ∫⁻ y in {y : Space | 1 ≤ ‖x-y‖}, densityEN d.solution t y / ENNReal.ofReal (‖x-y‖^2)
        ≤ ENNReal.ofReal C) ∧
    (∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧ ∀ d : Sample W T B, ∀ t ∈ times T, ∀ c,
      ∫⁻ x in Metric.ball c R, ENNReal.ofReal ‖electricField d.solution t x‖ ≤ ENNReal.ofReal C) := by
  refine ⟨?_,?_,?_,?_⟩
  · apply Extract.promote
    · intro C D h d hb t ht x p
      exact (hb t ht x p).trans (mul_le_mul_of_nonneg_right h (by unfold wZero bracket; positivity))
    intro ref
    family_bound ref using fun d : Sample W T B =>
      (Numbered.lemma_4_1 W d.initial T d.solution d.bounded d.classical).1
  · intro R hR
    apply Extract.promote
    · intro C D h d hb t ht c
      apply (hb t ht c).trans
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h (by unfold wZero bracket; positivity))
    intro ref
    family_bound ref using fun d : Sample W T B =>
      (Numbered.lemma_4_1 W d.initial T d.solution d.bounded d.classical).2.1 R hR
  · apply Extract.promote
    · intro C D h d hb t ht x
      exact (hb t ht x).trans (ENNReal.ofReal_le_ofReal h)
    intro ref
    family_bound ref using fun d : Sample W T B =>
      (Numbered.lemma_4_1 W d.initial T d.solution d.bounded d.classical).2.2.1
  · intro R hR
    apply Extract.promote
    · intro C D h d hb t ht c
      exact (hb t ht c).trans (ENNReal.ofReal_le_ofReal h)
    intro ref
    family_bound ref using fun d : Sample W T B =>
      (Numbered.lemma_4_1 W d.initial T d.solution d.bounded d.classical).2.2.2 R hR

theorem lemma_4_2 (R k : ℝ) (hR : 0 < R) (hk : 0 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Sample W T B, ∀ c : Space,
      ∫⁻ z in selectedLabels d.flow ∩ {z | ‖z.1-c‖ < R},
        ENNReal.ofReal (d.initial z * gamma z.2 * logWeight (gamma z.2)^k)
          ≤ ENNReal.ofReal (C * wZero W.a c) := by
  apply Extract.promote
  · intro C D h d hb c
    apply (hb c).trans
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h (by unfold wZero bracket; positivity))
  intro ref
  family_bound ref using fun d : Sample W T B =>
    Numbered.lemma_4_2 W d.initial T d.solution d.bounded d.classical d.flow R k hR hk

theorem lemma_4_3 :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Sample W T B,
      (∀ t ∈ times T, ∀ x p, background d.flow t (x,p) ≤ C * wZero W.a x * gamma p^(-W.b)) ∧
      (∀ t ∈ times T, ∀ x, ‖electricField (background d.flow) t x‖ ≤ C) ∧
      (∀ S ∈ times T, ∀ N : ℝ, 1 ≤ N → energyIncrement d.flow S ≤ ENNReal.ofReal N →
        (∀ t ∈ Set.Icc 0 S, ∀ x p, truncated d.flow N t (x,p) ≠ 0 →
          ENNReal.ofReal (gamma p) ≤ ENNReal.ofReal N + energyIncrement d.flow S) ∧
        (∀ t ∈ Set.Icc 0 S, ∀ x,
          ‖electricField d.solution t x - electricField (truncated d.flow N) t x‖ ≤ C)) := by
  apply Extract.promote
  · intro C D h d hb
    refine ⟨?_, fun t ht x => (hb.2.1 t ht x).trans h, ?_⟩
    · intro t ht x p
      apply (hb.1 t ht x p).trans
      unfold wZero gamma bracket
      gcongr
    · intro S hS N hN hA
      obtain ⟨hs,he⟩ := hb.2.2 S hS N hN hA
      exact ⟨hs, fun t ht x => (he t ht x).trans h⟩
  intro ref
  family_bound ref using fun d : Sample W T B =>
    Numbered.lemma_4_3 W d.initial T d.solution d.bounded d.classical d.flow

theorem corollary_4_5 (χ : Cutoff) :
    ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧ ∀ d : Sample W T B, ∀ S ∈ times T, ∀ N : ℝ,
      1 ≤ N → energyIncrement d.flow S ≤ ENNReal.ofReal N →
      ∀ t ∈ Set.Icc (0 : ℝ) S, ∀ c : Space,
        ∫⁻ x in Metric.ball c R, ENNReal.ofReal (localEnergy χ (truncated d.flow N) t x) ≤
          ENNReal.ofReal (C*wZero W.a c) := by
  intro R hR
  apply Extract.promote
  · intro C D h d hb S hS N hN hA t ht c
    apply (hb S hS N hN hA t ht c).trans
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h (by unfold wZero bracket; positivity))
  intro ref
  family_bound ref using fun d : Sample W T B =>
    Numbered.corollary_4_5 W d.initial T d.solution d.bounded d.classical d.flow χ R hR

end HFM.Revised.Numbered.Family
