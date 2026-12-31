import HFM.Revised.Numbered.Bonds
import HFM.Revised.Numbered.Geometry
import HFM.Revised.Numbered.Near

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Revised.Numbered
open Static

theorem lemma_3_4 (σ τ : ℝ) (hσ : 0 < σ) (hτ : 0 < τ) (hsum : σ + τ = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ U W : E → ℝ,
    AEMeasurable U volume → AEMeasurable W volume → (∀ y, 0 ≤ U y) → (∀ y, 0 ≤ W y) →
    (∫⁻ y₁, ∫⁻ y₂, nn (U y₁ * W y₂ * ‖y₁‖ ^ σ * ‖y₂‖ ^ τ) * B₀ y₁ y₂) ≤
      nn C * eLpNorm U (4 / 3) volume * eLpNorm W (4 / 3) volume :=
  Static.lemma_3_3 σ τ hσ hτ hsum

theorem lemma_3_5 : ∃ C : ℝ, 0 < C ∧ ∀ (ω : E) (δ : ℝ) (q : E → ℝ),
    ‖ω‖ = 1 → 0 < δ → δ ≤ 1 / 2 → AEMeasurable q volume → (∀ y, 0 ≤ q y) →
    (∫⁻ y₁, ∫⁻ y₂, nn (q y₁ * q y₂) * A ω y₁ y₂) ≤
      nn (C * Real.log (2 / δ)) * (∫⁻ y, nn (q y ^ 2 * d δ ω y / ‖y‖)) ∧
    (∫⁻ y₁, ∫⁻ y₂, nn (q y₁ * q y₂ * (α ω y₁ ^ 2 + α ω y₂ ^ 2 + δ ^ 2)) * A₀ y₁ y₂) ≤
      nn (C * Real.log (2 / δ)) * (∫⁻ y, nn (q y ^ 2 * d δ ω y / ‖y‖)) :=
  Static.lemma_3_4

theorem lemma_3_8 : ∃ C : ℝ, 0 < C ∧ ∀ (g : Density) (F P M : ℝ),
    BoundedPhase g F → 4 ≤ P → 0 ≤ M → mass g ≤ nn M →
    (∀ x p, g x p ≠ 0 → γ p ≤ 2 * P) →
    (∀ X, Integrable (fieldIntegrand g X)) ∧
    (∀ X u, ‖u‖ < 1 →
      nn (|dot u (field g X)| / P) ≤ nn (C * F) +
        nn C * (nn (F * L P) * D g X u) ^ (1 / 2 : ℝ) + nn (M / P)) ∧
    (∀ X pstar, P / 2 ≤ γ pstar →
      nn (‖field g X‖ / γ pstar) ≤ nn (C * F) +
        nn (C * Real.sqrt F * L P) * D g X (v pstar) ^ (1 / 2 : ℝ) + nn (2 * M / P)) := by
  obtain ⟨C,hC,h⟩ := Static.lemma_3_7
  refine ⟨C,hC,?_⟩
  intro g F P M hg hP hm hM hs
  exact ⟨Static.lemma_3_7_field g F P M hg hP hM hs, h g F P M hg hP hm hM hs⟩

end HFM.Revised.Numbered
