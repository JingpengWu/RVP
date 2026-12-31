import HFM.Framework.MainInterfaces

noncomputable section
namespace HFM

theorem theorem_1_1 (W : Weights) (d : Dynamics) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀) :
    ∃ f : Distribution, GlobalClassical W d f₀ f ∧
      ∀ g : Distribution, GlobalClassical W d f₀ g →
        ∀ t, 0 ≤ t → ∀ z, g t z = f t z := by
  cases d with
  | relativistic =>
      have theory : Evolution.LocalTheory W .relativistic := Evolution.proposition_2_1 W
      obtain ⟨f, hf⟩ := MainChain.coherent_pasting W .relativistic f₀ h₀ theory
        (MainChain.relativistic_finite_horizon_exists W f₀ h₀)
      exact ⟨f, hf, fun g hg => MainChain.global_uniqueness W .relativistic f₀ h₀
        theory f g hf hg⟩
  | nonrelativistic =>
      have theory : Evolution.LocalTheory W .nonrelativistic := Evolution.proposition_6_1 W
      obtain ⟨f, hf⟩ := MainChain.coherent_pasting W .nonrelativistic f₀ h₀ theory
        (MainChain.nr_finite_horizon_exists W f₀ h₀)
      exact ⟨f, hf, fun g hg => MainChain.global_uniqueness W .nonrelativistic f₀ h₀
        theory f g hf hg⟩

end HFM
