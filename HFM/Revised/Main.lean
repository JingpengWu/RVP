import HFM.Revised.Manuscript
import HFM.Revised.Pasting
import HFM.Revised.NRExistence
import HFM.Revised.RelGlobal

namespace HFM.Revised

/-- Theorem 1.1 of the 2026-12-20 manuscript (rVP-final.pdf). -/
theorem theorem_1_1 : GlobalWellPosedness := by
  intro W d f₀ h₀
  cases d with
  | relativistic =>
    exact global_of_open_solutions W .relativistic f₀ h₀
      (rel_unbounded_open_lifespan W f₀ h₀)
  | nonrelativistic =>
    obtain ⟨χ⟩ := HFM.MainChain.cutoff_exists
    exact global_of_closed_solutions W .nonrelativistic f₀ h₀
      (fun S hS => nr_finite_horizon_exists W χ f₀ h₀ S hS)

/-- Theorem 1.1 with (1.5) in L∞ form. The global solution extends every
local solution on its entire interval, giving the maximality assertion of
Propositions 2.2 and 6.2 for the two repulsive systems. -/
theorem theorem_1_1_manuscript (W : Exponents) (d : Dynamics) (f₀ : Phase → ℝ)
    (h₀ : ManuscriptData W f₀) :
    ∃ f : Distribution, GlobalClassical W d f₀ f ∧
      (∀ g : Distribution, GlobalClassical W d f₀ g → ∀ t, 0 ≤ t → ∀ z, g t z = f t z) ∧
      ∀ (T : ℝ) (g : Distribution), LocalClassicalOpen W d f₀ T g →
        ∀ t ∈ Set.Ico 0 T, ∀ z, g t z = f t z := by
  obtain ⟨f, hf, hu⟩ := theorem_1_1 W d f₀ ((initialData_iff_manuscriptData W f₀).mpr h₀)
  refine ⟨f, hf, hu, fun T g hg => ?_⟩
  exact same_open_unique W d f₀ T f g (global_open_restrict hf T hg.positive_time) hg

end HFM.Revised
