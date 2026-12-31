import HFM.Revised.Maximal
import HFM.Revised.Pasting
import HFM.Revised.ValueTime
import HFM.Revised.OpenCharacteristics
import HFM.Revised.Direct
noncomputable section
namespace HFM.Revised
theorem rel_unbounded_open_lifespan (W : Exponents) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀) :
    ∀ S : ℝ, 0 ≤ S → ∃ T : ℝ, S < T ∧
      ∃ f : Distribution, LocalClassicalOpen W .relativistic f₀ T f := by
  obtain ⟨B,hB,hbound⟩ := h₀.2.2.1
  obtain ⟨δ,hδ,hlocal⟩ := local_exists_value_time W B hB
  obtain ⟨f,hf⟩ := hlocal f₀ h₀ hbound
  have hh := relativistic_arbitrary_horizons W f₀ h₀ ⟨2*δ,f,hf⟩
    (fun S T f g hf hg => local_open_unique W .relativistic f₀ h₀ S T f g hf hg)
    (fun T f hf => ⟨(HFM.Revised.OpenFlow.classical_characteristics W .relativistic f₀ T f hf).choose⟩)
    (fun T f hf Z => relativistic_increment_bounded W f₀ T f h₀ hf Z)
    (fun T f hf Z A hA hinc => extend_using_value_time W f₀ T f h₀ hf Z A hA hinc)
  exact fun S _ => hh S
end HFM.Revised
