import HFM.Revised.Continuation.KernelPort
import HFM.Revised.DyadicDirect
noncomputable section
namespace HFM.Revised
theorem relativistic_increment_bounded
    (W : Exponents) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀)
    (hf : LocalClassicalOpen W .relativistic f₀ T f)
    (Z : HFM.Evolution.Characteristics .relativistic T f₀ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S ∈ HFM.Evolution.times T,
      HFM.Evolution.energyIncrement Z S ≤ ENNReal.ofReal C := by
  exact relativistic_increment_bounded_of_prop54 HFM.RevisedReplay.proposition_5_4_port W f₀ T f h₀ hf Z
end HFM.Revised
