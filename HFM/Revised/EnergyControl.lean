import HFM.Revised.EnergyFamily
noncomputable section
open MeasureTheory Set
open HFM.Evolution HFM.Evolution.CrossingScalar
namespace HFM.Revised
theorem energy_real_control {W f₀ T f}
    (hf : LocalClassical W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f)
    (S : ℝ) (hS : 0 ≤ S) (hST : S < T) :
    ∃ A : ℝ → ℝ, ContinuousOn A (Icc 0 S) ∧ A 0=0 ∧
      ∀ t ∈ Icc 0 S, 0 ≤ A t ∧ ENNReal.ofReal (A t)=energyIncrement Z t := by
  let e := fun z t => gamma (Z.flow t z).2-gamma z.2
  let a := fun z t => max (e z t) 0
  obtain ⟨hi0,hr0,K,hLi,hLr,hcontrol⟩ :=
    compact_supremum_control a T (energy_family hf Z) S hS hST
  refine ⟨running a,hLr.continuousOn,hr0,?_⟩
  intro t ht
  have hh := hcontrol t ht
  refine ⟨hh.2.2.2.2.1.trans hh.2.2.2.2.2.1,?_⟩
  exact hh.2.2.2.2.2.2.2.trans (extendedRunning_positive_part e t)
end HFM.Revised
