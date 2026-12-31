import HFM.Revised.RelExistence
import HFM.Revised.Extension
import HFM.Revised.Pasting
noncomputable section
namespace HFM.Revised
theorem extend_using_value_time
    (W : Exponents) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀)
    (hf : LocalClassicalOpen W .relativistic f₀ T f)
    (Z : HFM.Evolution.Characteristics .relativistic T f₀ f)
    (A : ℝ) (hA : 0 ≤ A)
    (hinc : ∀ S ∈ HFM.Evolution.times T,
      HFM.Evolution.energyIncrement Z S ≤ ENNReal.ofReal A) :
    ∃ T' : ℝ, T < T' ∧ ∃ g : Distribution,
      LocalClassicalOpen W .relativistic f₀ T' g ∧
      ∀ t ∈ HFM.Evolution.times T, ∀ z, g t z = f t z := by
  exact extend_using_value_time_of_local W (local_exists_value_time W)
    (fun g₀ h₀ S U f g hf hg => local_open_unique W .relativistic g₀ h₀ S U f g hf hg)
    f₀ T f h₀ hf Z A hA hinc
end HFM.Revised
