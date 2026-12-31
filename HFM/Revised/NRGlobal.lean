import HFM.Revised.Pasting
import HFM.Revised.NRExistence
noncomputable section
namespace HFM.Revised
theorem nr_global_exists_unique (W : Exponents) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀) :
    ∃ f : Distribution, GlobalClassical W .nonrelativistic f₀ f ∧
      ∀ g : Distribution, GlobalClassical W .nonrelativistic f₀ g →
        ∀ t, 0 ≤ t → ∀ z, g t z = f t z := by
  obtain ⟨χ⟩ := HFM.MainChain.cutoff_exists
  exact global_of_closed_solutions W .nonrelativistic f₀ h₀
    (fun S hS => nr_finite_horizon_exists W χ f₀ h₀ S hS)
end HFM.Revised
