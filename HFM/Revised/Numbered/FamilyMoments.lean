import HFM.Revised.Numbered.Family

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace HFM.Revised.Numbered.Family
open Evolution Remaining Prop48Scratch Prop48Quantitative RevisedReplay
set_option maxRecDepth 100000
set_option maxHeartbeats 0
variable (W : Exponents) (T B : ℝ)

theorem lemma_4_9 (χ : Cutoff) (s : ℝ) (hs : 3 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Sample W T B, ∀ S ∈ times T, ∀ N : ℝ, 1 ≤ N →
      energyIncrement d.flow S ≤ ENNReal.ofReal N → ∀ c : Space,
      let G := fun t => (correctedMoment χ (truncated d.flow N) s t c).toReal
      let I := fun t => (interaction (truncated d.flow N) s 4 t c).toReal
      ∀ᵐ t ∂volume.restrict (Set.Ioo 0 S),
        DifferentiableAt ℝ G t ∧ deriv G t ≤ C * (1 + G t + Real.sqrt (G t * I t)) := by
  apply Extract.promote
  · intro C D h d hb S hS N hN hA c
    filter_upwards [hb S hS N hN hA c] with t ht
    refine ⟨ht.1, ?_⟩
    apply ht.2.trans
    gcongr
  intro ref
  family_bound ref using fun d : Sample W T B =>
    Numbered.lemma_4_9 W d.initial T d.solution d.bounded d.classical d.flow χ s hs

theorem lemma_4_10 (χ : Cutoff) (s : ℝ) (hs : 3 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Sample W T B, ∀ S ∈ times T, ∀ N : ℝ, 1 ≤ N →
      energyIncrement d.flow S ≤ ENNReal.ofReal N → ∀ c : Space,
      let G := fun t => (correctedMoment χ (truncated d.flow N) s t c).toReal
      let I := fun t => (interaction (truncated d.flow N) s 4 t c).toReal
      let A := fun t => averagedAction χ (truncated d.flow N) s t c
      ∀ᵐ t ∂volume.restrict (Set.Ioo 0 S),
        DifferentiableAt ℝ A t ∧ I t - C * (1 + G t + Real.sqrt (G t * I t)) ≤ deriv A t := by
  apply Extract.promote
  · intro C D h d hb S hS N hN hA c
    filter_upwards [hb S hS N hN hA c] with t ht
    refine ⟨ht.1, ?_⟩
    apply le_trans _ ht.2
    gcongr
  intro ref
  family_bound ref using fun d : Sample W T B =>
    Numbered.lemma_4_10 W d.initial T d.solution d.bounded d.classical d.flow χ s hs

theorem proposition_4_11 (χ : Cutoff) (s : ℝ) (hs : 3 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Sample W T B, ∀ S ∈ times T, ∀ N : ℝ,
      1 ≤ N → energyIncrement d.flow S ≤ ENNReal.ofReal N → ∀ c : Space,
        (⨆ t : Set.Icc (0 : ℝ) S, correctedMoment χ (truncated d.flow N) s t c) +
        (∫⁻ t in Set.Icc (0 : ℝ) S, interaction (truncated d.flow N) s 4 t c)
          ≤ ENNReal.ofReal C := by
  apply Extract.promote
  · intro C D h d hb S hS N hN hA c
    exact (hb S hS N hN hA c).trans (ENNReal.ofReal_le_ofReal h)
  intro ref
  family_bound ref using fun d : Sample W T B =>
    Numbered.proposition_4_11 W d.initial T d.solution d.bounded d.classical d.flow χ s hs

end HFM.Revised.Numbered.Family
