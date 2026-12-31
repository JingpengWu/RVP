import HFM.Revised.Continuation.WeightBridge
import HFM.Revised.Continuation.LocalEstimates
import HFM.Revised.OpenCharacteristics
noncomputable section
open MeasureTheory
namespace HFM.Revised
 theorem direct_local_mass
    (W : Exponents) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀)
    (hf : LocalClassicalOpen W .relativistic f₀ T f)
    (a₀ : ℝ) (ha₀ : 1 < a₀) (ha : a₀ ≤ min W.a 2) :
    ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ HFM.Evolution.times T, ∀ c : Space,
        ∫⁻ x in Metric.ball c R, HFM.Evolution.densityEN f t x ≤
          ENNReal.ofReal (C * HFM.Evolution.wZero a₀ c) := by
  obtain ⟨Z⟩ := HFM.Revised.OpenFlow.classical_characteristics W .relativistic f₀ T f hf
  exact HFM.RevisedReplay.local_mass_component W.legacy f₀ T f
    (HFM.RevisedReplay.revised_to_value_initial W f₀ h₀)
    (HFM.RevisedReplay.open_to_value_local W .relativistic f₀ T f hf) Z a₀ ha₀ ha
end HFM.Revised
