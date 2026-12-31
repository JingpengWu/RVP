import HFM.Revised.Numbered.Family

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace HFM.Revised.Numbered.Family
open Evolution Remaining
set_option maxRecDepth 100000
set_option maxHeartbeats 0
variable (W : Exponents) (T B : ℝ)

theorem lemma_5_1 (χ : Cutoff) (s : ℝ) (hs : 3 < s) :
    (∃ C : ℝ, 0 < C ∧ ∀ d : Sample W T B, ∀ c : Space,
      (∫⁻ z in selectedLabels d.flow, ENNReal.ofReal (omega s c z.1*d.initial z) *
        (maximalEnergy d.flow z * ENNReal.ofReal (logWeight (maximalEnergy d.flow z).toReal))) ≤
          ENNReal.ofReal C) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ d : Sample W T B, ∀ c : Space,
      (∫⁻ q in selectedLabels d.flow, ENNReal.ofReal (omega s c q.1*d.initial q) *
        forceIntegral d.flow q) ≤ ENNReal.ofReal C) := by
  refine ⟨?_,?_⟩
  · apply Extract.promote
    · intro C D h d hb
      exact fun c => (hb c).trans (ENNReal.ofReal_le_ofReal h)
    intro ref
    family_bound ref using fun d : Sample W T B =>
      (Numbered.lemma_5_1 W d.initial T d.solution d.bounded d.classical d.flow χ s hs).1
  · apply Extract.promote
    · intro C D h d hb
      exact fun c => (hb c).trans (ENNReal.ofReal_le_ofReal h)
    intro ref
    family_bound ref using fun d : Sample W T B =>
      (Numbered.lemma_5_1 W d.initial T d.solution d.bounded d.classical d.flow χ s hs).2

theorem lemma_5_2 (s : ℝ) (hs : 3 < s) :
    (∃ C : ℝ, 0 < C ∧ ∀ d : Sample W T B, ∀ Q : ℝ, 1 < Q → ∀ c : Space,
      energyTail d.flow s Q c ≤ ENNReal.ofReal (C / logWeight Q)) ∧
    ∀ d : Sample W T B,
      Tendsto (fun Q : ℝ => ⨆ c : Space, forceTail d.flow s Q c) atTop (nhds 0) := by
  refine ⟨?_, fun d =>
    (Numbered.lemma_5_2 W d.initial T d.solution d.bounded d.classical d.flow s hs).2⟩
  apply Extract.promote
  · intro C D h d hb Q hQ c
    apply (hb Q hQ c).trans
    have hl : 0 ≤ logWeight Q := add_nonneg zero_le_one (Real.log_nonneg hQ.le)
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right h hl)
  intro ref
  family_bound ref using fun d : Sample W T B =>
    (Numbered.lemma_5_2 W d.initial T d.solution d.bounded d.classical d.flow s hs).1

theorem lemma_5_3 (s : ℝ) (hs : 3 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Sample W T B, ∀ P : ℝ, 4 ≤ P →
      (∀ c : Space, ∀ t ∈ times T,
        ∫⁻ y : Space, ENNReal.ofReal (omega s c y) * kineticEN (middlePopulation d.flow P) t y ≤
          ENNReal.ofReal C * energyTail d.flow s (P^(1/4 : ℝ)) c) ∧
      (∀ c : Space, ∀ I : Set ℝ, MeasurableSet I → I ⊆ times T →
        ∫⁻ t in I, ∫⁻ y : Space,
          ENNReal.ofReal (omega s c y * ‖electricField d.solution t y‖) * densityEN (middlePopulation d.flow P) t y ≤
          ENNReal.ofReal C * forceTail d.flow s (P^(1/4 : ℝ)) c) ∧
      (∀ t ∈ times T, ∀ x,
        densityEN (lowPopulation d.flow P) t x ≤ ENNReal.ofReal (C * wZero W.a x * (P^(1/4 : ℝ))^3) ∧
        ‖electricField (lowPopulation d.flow P) t x‖ ≤ C * (1+(P^(1/4 : ℝ))^3)) ∧
      (∀ t ∈ times T, energyIncrement d.flow t ≤ ENNReal.ofReal P → ∀ x p,
        tailPopulation d.flow P t (x,p) ≤ C * wZero W.a x * (P+gamma p)^(-W.b)) ∧
      (∀ t ∈ times T, energyIncrement d.flow t ≤ ENNReal.ofReal P → ∀ x,
        densityEN (tailPopulation d.flow P) t x ≤ ENNReal.ofReal (C*wZero W.a x*P^(3-W.b)) ∧
        ‖electricField (tailPopulation d.flow P) t x‖ ≤ C*P^(3-W.b)) := by
  apply Extract.promote
  · intro C D h d hb P hP
    have hp : 0 < P := by linarith
    obtain ⟨hm,hf,hl,ht,hρ⟩ := hb P hP
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro c t ht
      exact (hm c t ht).trans (by gcongr)
    · intro c I hI hi
      exact (hf c I hI hi).trans (by gcongr)
    · intro t hs x
      obtain ⟨a,b⟩ := hl t hs x
      unfold wZero bracket at *
      exact ⟨a.trans (by gcongr), b.trans (by gcongr)⟩
    · intro t hs hA x p
      apply (ht t hs hA x p).trans
      unfold wZero gamma bracket
      gcongr
    · intro t hs hA x
      obtain ⟨a,b⟩ := hρ t hs hA x
      unfold wZero bracket at *
      exact ⟨a.trans (by gcongr), b.trans (by gcongr)⟩
  intro ref
  family_bound ref using fun d : Sample W T B =>
    Numbered.lemma_5_3 W d.initial T d.solution d.bounded d.classical d.flow s hs

theorem lemma_5_4 :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Sample W T B, ∀ P : ℝ, 4 ≤ P → ∀ t₀ τ : ℝ,
      0 ≤ t₀ → 0 ≤ τ → t₀+τ < T →
      energyIncrement d.flow (t₀+τ) ≤ ENNReal.ofReal P →
      ∀ z : Phase, (∀ t ∈ Set.Icc t₀ (t₀+τ), P/2 ≤ gamma (d.flow.flow t z).2) →
      ∀ t ∈ Set.Icc t₀ (t₀+τ),
        let D := localizedInteraction (middlePopulation d.flow P) 4 t
          (d.flow.flow t z).1 (velocity .relativistic (d.flow.flow t z).2)
        (ENNReal.ofReal ‖derivWithin
          (fun r => velocity .relativistic (d.flow.flow r z).2) (Set.Ici 0) t‖ ≤
            ENNReal.ofReal C * (1 + ENNReal.ofReal (logWeight P) * D^(1/2 : ℝ))) ∧
        (ENNReal.ofReal (|derivWithin (fun r => gamma (d.flow.flow r z).2) (Set.Ici 0) t| / P) ≤
          ENNReal.ofReal C * (1 + (ENNReal.ofReal (logWeight P) * D)^(1/2 : ℝ))) := by
  apply Extract.promote
  · intro C D h d hb P hP t₀ τ ht₀ hτ hT hA z hz t ht
    obtain ⟨a,b⟩ := hb P hP t₀ τ ht₀ hτ hT hA z hz t ht
    exact ⟨a.trans (by gcongr), b.trans (by gcongr)⟩
  intro ref
  family_bound ref using fun d : Sample W T B =>
    Numbered.lemma_5_4 W d.initial T d.solution d.bounded d.classical d.flow

end HFM.Revised.Numbered.Family
