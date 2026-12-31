import HFM.Revised.Numbered.Field
import HFM.Revised.Numbered.Essential
import HFM.Revised.Numbered.FamilySpatial
import HFM.Revised.Numbered.FamilyAction
import HFM.Revised.Numbered.FamilyMoments
import HFM.Revised.Numbered.FamilyTails
import HFM.Revised.Numbered.Flows
import HFM.Revised.Numbered.Tails

/-! Entry point for the numbered results in rVP-final.pdf, 2026-12-20.
See Verification/NumberedPaperAudit.lean for the ordered declaration list. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace HFM.Revised.Numbered

/-- The four transported-weight estimates (6.2)–(6.5). -/
theorem lemma_6_1 (W : Exponents) :
    (∀ h : Space → ℝ, Measurable h → (∀ y, 0 ≤ h y) → ∀ t : ℝ, ∀ x : Space,
      (∫⁻ y : Space, ∫⁻ p : Space, ENNReal.ofReal (h (y-t • p)*momentumWeight W p / ‖x-y‖^2)) ≤
        (∫⁻ p : Space, ENNReal.ofReal (momentumWeight W p)) * coulombPotential h) ∧
    (∀ R : ℝ, 0 ≤ R → coulombPotential ({y : Space | R < ‖y‖}.indicator (spatialWeight W)) ≤
      ENNReal.ofReal (4 * Real.pi * (1 + 1 / (W.a - 1)) *
        (Real.sqrt (1 + R ^ 2)) ^ (1 - W.a))) ∧
    (∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x : Space, R ≤ ‖x‖ →
      ∀ t ∈ Set.Icc (0:ℝ) T,
        |∫ p : Space, spatialWeight W (x-t • p)*momentumWeight W p| < ε) ∧
    Tendsto (fun R => ⨆ t : ℝ, ⨆ x : Space, distant W R t x) atTop (𝓝 0) :=
  ⟨transported_potential_le W, spatial_tail_potential_le W, density_tail W, observation_tail W⟩

end HFM.Revised.Numbered
