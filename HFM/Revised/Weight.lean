import HFM.Revised
import HFM.Framework.LocalConstructionSupport

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Revised
open HFM.Evolution

/-- Relativistic transported and fixed spatial weights are equivalent on a
fixed slab, uniformly in phase space. NR solutionWeight is already transported. -/
theorem solution_weight_transport_equivalence
    (W : Exponents) (S : ℝ) (hS : 0 ≤ S) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (d : Dynamics) (t : ℝ), t ∈ Set.Icc (0 : ℝ) S →
      ∀ z : Phase,
        solutionWeight W d t z ≤ C * transportedWeight W.legacy d t z ∧
        transportedWeight W.legacy d t z ≤ C * solutionWeight W d t z := by
  obtain ⟨K,hK,h⟩ := F05WeightLogDisplacement.phaseWeight_displacement W.legacy
  refine ⟨Real.exp (K*S), Real.one_le_exp (mul_nonneg hK hS), ?_⟩
  intro d t ht z
  have hd : ‖((z.1 - t • velocity .relativistic z.2, z.2) : Phase) - z‖ ≤ S := by
    change max ‖z.1 - t • velocity .relativistic z.2 - z.1‖ ‖z.2-z.2‖ ≤ S
    have hv := F04Velocity.norm_velocity_relativistic_le_one z.2
    simp only [sub_self, norm_zero, max_eq_left (norm_nonneg _)]
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left hv ht.1).trans (by simpa using ht.2)
  have hd' : ‖z - ((z.1 - t • velocity .relativistic z.2, z.2) : Phase)‖ ≤ S := by
    simpa only [norm_sub_rev] using hd
  cases d with
  | nonrelativistic =>
    have hp := (F05WeightLogDisplacement.phaseWeight_positive_contDiff W.legacy).2
    have hle := mul_le_mul_of_nonneg_right (Real.one_le_exp (mul_nonneg hK hS)) (hp (z.1-t • z.2,z.2)).le
    constructor <;> simpa [solutionWeight, transportedWeight, velocity, F05WeightLogDisplacement.phaseWeight, HFM.spatialWeight, HFM.momentumWeight, Exponents.legacy, spatialWeight, momentumWeight] using hle
  | relativistic =>
    have a := h z (z.1-t • velocity .relativistic z.2,z.2)
    have b := h (z.1-t • velocity .relativistic z.2,z.2) z
    have hp := (F05WeightLogDisplacement.phaseWeight_positive_contDiff W.legacy).2
    have ha := a.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hK)) (hp z).le)
    have hb := b.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd' hK)) (hp (z.1-t • velocity .relativistic z.2,z.2)).le)
    simpa [F05WeightLogDisplacement.phaseWeight, HFM.spatialWeight, HFM.momentumWeight, Exponents.legacy, spatialWeight, momentumWeight, solutionWeight, transportedWeight] using And.intro hb ha



end HFM.Revised
