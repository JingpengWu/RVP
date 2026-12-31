import HFM.Revised.Continuation.WeightBridge
import HFM.Revised.Dyadic
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace HFM.Revised
open HFM.Evolution
theorem relativistic_increment_bounded_of_prop54
    (prop54 : ∀ (W : Weights) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution),
      HFM.RevisedReplay.ValueInitial W f₀ →
      HFM.RevisedReplay.ValueLocal W .relativistic f₀ T f →
      ∀ Z : Characteristics .relativistic T f₀ f,
      ∃ ε : ℝ → ℝ, Tendsto ε atTop (nhds 0) ∧
        ∀ P : ℝ, 4 ≤ P → ∀ t₀ τ : ℝ, 0 ≤ t₀ → 0 ≤ τ → t₀+τ<T →
          energyIncrement Z (t₀+τ) ≤ ENNReal.ofReal P →
          ∀ z : Phase, (∀ t ∈ Set.Icc t₀ (t₀+τ), P/2 ≤ gamma (Z.flow t z).2) →
          τ ≤ (logWeight P)⁻¹ →
          (∫⁻ t in Set.Icc t₀ (t₀+τ),
            ENNReal.ofReal |derivWithin (fun r => gamma (Z.flow r z).2) (Set.Ici 0) t|)
              ≤ ENNReal.ofReal (P*ε P))
    (W : Exponents) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀)
    (hf : LocalClassicalOpen W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S ∈ times T, energyIncrement Z S ≤ ENNReal.ofReal C := by
  obtain ⟨ε,hε,hest⟩ := prop54 W.legacy f₀ T f
    (HFM.RevisedReplay.revised_to_value_initial W f₀ h₀)
    (HFM.RevisedReplay.open_to_value_local W .relativistic f₀ T f hf) Z
  have hb := Dyadic.increment_bounded hf.positive_time
    (fun H hH => by
      obtain ⟨B,hB⟩ := hf.field_bounded H hH
      exact ⟨B,fun t ht x => (hB t ht x).1⟩)
    hf.field_continuous Z ε hε hest
  let Q := ⨆ S : times T, energyIncrement Z S
  have hQ : Q ≠ ⊤ := ne_of_lt hb
  refine ⟨Q.toReal,ENNReal.toReal_nonneg,?_⟩
  intro S hS
  rw [ENNReal.ofReal_toReal hQ]
  exact le_iSup (fun s : times T => energyIncrement Z s) ⟨S,hS⟩
end HFM.Revised
