import HFM.Revised.Cutoff
import HFM.Framework.Main

noncomputable section
namespace HFM.Revised

/-- Each smooth compact cutoff of revised initial data has the legacy global
classical solution, unique in the legacy solution class. -/
theorem cutoff_global_exists_unique
    (W : Exponents) (d : Dynamics) (f₀ χ : Phase → ℝ)
    (h₀ : InitialData W f₀)
    (hχ_smooth : ContDiff ℝ 1 χ)
    (hχ_compact : HasCompactSupport χ)
    (hχ_nonneg : ∀ z, 0 ≤ χ z)
    (hχ_le_one : ∀ z, χ z ≤ 1) :
    ∃ f : Distribution,
      HFM.GlobalClassical W.legacy d (fun z => f₀ z * χ z) f ∧
      ∀ g : Distribution,
        HFM.GlobalClassical W.legacy d (fun z => f₀ z * χ z) g →
          ∀ t, 0 ≤ t → ∀ z, g t z = f t z := by
  exact HFM.theorem_1_1 W.legacy d _
    (cutoff_initialData_legacy W f₀ χ h₀ hχ_smooth hχ_compact hχ_nonneg hχ_le_one)

end HFM.Revised
