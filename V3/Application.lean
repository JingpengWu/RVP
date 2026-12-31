import V3.ArXivV3
import V3.Example

/-! The archive's manuscript theorem applied to the explicit witness. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace ArXivV3.Example

theorem admissible : Paper.Data 2 4 datum :=
  (Paper.manuscript_data_iff W datum).mpr manuscript_data

/-- In particular the v3 result actually applies to an initial datum
outside *all* admissible choices of the legacy exponents. -/
theorem both_systems :
    (∀ A : HFM.Weights, ¬ HFM.InitialData A datum) ∧
    (∫⁻ z : Z, ENNReal.ofReal (datum z)) = ⊤ ∧
    (∀ x : E, (∫⁻ p : E, ENNReal.ofReal (jp p * datum (x,p))) = ⊤) ∧
    Paper.WellPosed 2 4 true datum ∧ Paper.WellPosed 2 4 false datum :=
  ⟨outside_original,infinite_mass,infinite_kinetic_density,
    Paper.theorem_1_1_v3 2 4 (by norm_num) (by norm_num) datum admissible⟩

#print axioms both_systems
end ArXivV3.Example
