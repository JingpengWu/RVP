import HFM.Revised.Numbered.Spatial
import HFM.Revised.Numbered.Derivatives

/-! The remaining Section 4 and 5 statements, specialized to the revised
initial data and solution class. S denotes the compact time endpoint. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace HFM.Revised.Numbered
open Evolution Remaining RevisedReplay _root_.HFM.MinimalKernelPort

variable (W : Exponents) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀) (hf : LocalClassicalOpen W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f)
include h₀ hf

theorem proposition_4_4 (χ : Cutoff) :
    ∀ S ∈ times T, ∀ N : ℝ, 1 ≤ N → energyIncrement Z S ≤ ENNReal.ofReal N →
      (∀ t ∈ Set.Icc (0 : ℝ) S, ∀ x ξ : Space,
        0 ≤ ∑ i, ∑ j, ξ i * bondStress χ (truncated Z N) t x i j * ξ j) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) S, ∀ x,
        ‖bondFlux χ (truncated Z N) t x‖ ≤ 2 * bondEnergy χ (truncated Z N) t x) ∧
      EnergyBalance χ (truncated Z N) f S ∧ MomentumBalance χ (truncated Z N) f S := by
  exact (SpatialReplay.«HFM.Evolution.Remaining.lemma_4_4» W.legacy f₀ T f
    (revised_to_value_initial W _ h₀) (open_to_value_local W _ _ _ _ hf) Z χ W.a W.a_gt (le_min le_rfl le_rfl)).1

theorem lemma_4_6 (χ : Cutoff) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S ∈ times T, ∀ N : ℝ,
      1 ≤ N → energyIncrement Z S ≤ ENNReal.ofReal N →
      let g := truncated Z N
      (∀ t ∈ Set.Icc (0 : ℝ) S, ∀ X Y : Space, ∀ u : Space, ‖u‖ < 1 →
        ‖actionB χ g t X‖ + |actionXi χ g t X| + |targetAction χ g t X u| ≤ C ∧
        inner ℝ (X-Y) (actionB χ g t X-actionB χ g t Y) ≥ -C*‖X-Y‖^2 ∧
        |actionSource χ g f t X u| ≤ C ∧
        localizedInteraction g 4 t X u < ⊤ ∧
        (localizedInteraction g 4 t X u).toReal-C ≤ kineticActionTerm χ g t X u) ∧
      (∀ z : Phase, ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) S)),
        HasDerivAt (fun r => targetAction χ g r (Z.flow r z).1
          (velocity .relativistic (Z.flow r z).2))
          (inner ℝ (deriv (fun r => velocity .relativistic (Z.flow r z).2) t)
            (actionB χ g t (Z.flow t z).1) +
           kineticActionTerm χ g t (Z.flow t z).1 (velocity .relativistic (Z.flow t z).2) +
           relativeBondTerm χ g t (Z.flow t z).1 (velocity .relativistic (Z.flow t z).2) +
           actionSource χ g f t (Z.flow t z).1 (velocity .relativistic (Z.flow t z).2)) t) := by
  exact «HFM.Evolution.Remaining.lemma_4_5» W.legacy f₀ T f
    (revised_to_value_initial W _ h₀) (open_to_value_local W _ _ _ _ hf) Z χ

theorem lemma_4_7 (χ : Cutoff) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S ∈ times T, ∀ N : ℝ,
      1 ≤ N → energyIncrement Z S ≤ ENNReal.ofReal N →
      ∀ t ∈ Set.Icc (0 : ℝ) S, ∀ X p : Space,
        ENNReal.ofReal (-relativeBondTerm χ (truncated Z N) t X (velocity .relativistic p)) ≤
          ENNReal.ofReal C * (1 + (ENNReal.ofReal (logWeight (gamma p)) *
            localizedInteraction (truncated Z N) 3 t X (velocity .relativistic p))^(1/2 : ℝ)) := by
  exact «HFM.Evolution.Remaining.lemma_4_6» W.legacy f₀ T f
    (revised_to_value_initial W _ h₀) (open_to_value_local W _ _ _ _ hf) Z χ

theorem lemma_4_8 (χ : Cutoff) (s : ℝ) (hs : 3 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S ∈ times T, ∀ N : ℝ,
      1 ≤ N → energyIncrement Z S ≤ ENNReal.ofReal N →
      ∀ t ∈ Set.Icc (0 : ℝ) S, ∀ c : Space,
        let g := truncated Z N
        let Y := logMoment g s t c
        (absoluteForce g f s t c + absoluteWork g f s t c + pairQ g s t c + pairC g s t c ≤
          ENNReal.ofReal C * (1+Y+(Y*interaction g s 4 t c)^(1/2 : ℝ))) ∧
        ((∫⁻ x : Space, selfPotential χ g t x * ENNReal.ofReal
          (‖electricField f t x‖ *
            ‖∫ p : Space, (phiSecond (gamma p)*g t (x,p)) • velocity .relativistic p‖ *
              omega s c x)) ≤ ENNReal.ofReal C * (1+Y)) := by
  exact «HFM.Evolution.Remaining.lemma_4_7» W.legacy f₀ T f
    (revised_to_value_initial W _ h₀) (open_to_value_local W _ _ _ _ hf) Z χ s hs

theorem proposition_4_11 (χ : Cutoff) (s : ℝ) (hs : 3 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S ∈ times T, ∀ N : ℝ,
      1 ≤ N → energyIncrement Z S ≤ ENNReal.ofReal N → ∀ c : Space,
        (⨆ t : Set.Icc (0 : ℝ) S, correctedMoment χ (truncated Z N) s t c) +
        (∫⁻ t in Set.Icc (0 : ℝ) S, interaction (truncated Z N) s 4 t c)
          ≤ ENNReal.ofReal C := by
  exact «HFM.Evolution.proposition_4_8» W.legacy f₀ T f
    (revised_to_value_initial W _ h₀) (open_to_value_local W _ _ _ _ hf) Z χ s hs

theorem lemma_5_1 (χ : Cutoff) (s : ℝ) (hs : 3 < s) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ c : Space,
      (∫⁻ z in selectedLabels Z, ENNReal.ofReal (omega s c z.1*f₀ z) *
        (maximalEnergy Z z * ENNReal.ofReal (logWeight (maximalEnergy Z z).toReal))) ≤
          ENNReal.ofReal C) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ c : Space,
      (∫⁻ q in selectedLabels Z, ENNReal.ofReal (omega s c q.1*f₀ q) *
        forceIntegral Z q) ≤ ENNReal.ofReal C) := by
  have hi := revised_to_value_initial W _ h₀
  have hl := open_to_value_local W _ _ _ _ hf
  exact ⟨«HFM.Evolution.Complete51.actual_maximal_log_moment_bound» hi hl Z χ s hs,
    «HFM.Evolution.Complete51.full_selected_force_moment_bound» hi hl Z χ s hs⟩

theorem lemma_5_2 (s : ℝ) (hs : 3 < s) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ Q : ℝ, 1 < Q → ∀ c : Space,
      energyTail Z s Q c ≤ ENNReal.ofReal (C / logWeight Q)) ∧
    Tendsto (fun Q : ℝ => ⨆ c : Space, forceTail Z s Q c) atTop (nhds 0) := by
  exact «HFM.Evolution.lemma_5_1» W.legacy f₀ T f
    (revised_to_value_initial W _ h₀) (open_to_value_local W _ _ _ _ hf) Z s hs

theorem lemma_5_4 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ℝ, 4 ≤ P → ∀ t₀ τ : ℝ,
      0 ≤ t₀ → 0 ≤ τ → t₀+τ < T →
      energyIncrement Z (t₀+τ) ≤ ENNReal.ofReal P →
      ∀ z : Phase, (∀ t ∈ Set.Icc t₀ (t₀+τ), P/2 ≤ gamma (Z.flow t z).2) →
      ∀ t ∈ Set.Icc t₀ (t₀+τ),
        let D := localizedInteraction (middlePopulation Z P) 4 t
          (Z.flow t z).1 (velocity .relativistic (Z.flow t z).2)
        (ENNReal.ofReal ‖derivWithin
          (fun r => velocity .relativistic (Z.flow r z).2) (Set.Ici 0) t‖ ≤
            ENNReal.ofReal C * (1 + ENNReal.ofReal (logWeight P) * D^(1/2 : ℝ))) ∧
        (ENNReal.ofReal (|derivWithin (fun r => gamma (Z.flow r z).2) (Set.Ici 0) t| / P) ≤
          ENNReal.ofReal C * (1 + (ENNReal.ofReal (logWeight P) * D)^(1/2 : ℝ))) := by
  exact «HFM.Evolution.lemma_5_3» W.legacy f₀ T f
    (revised_to_value_initial W _ h₀) (open_to_value_local W _ _ _ _ hf) Z

theorem proposition_5_5 :
    ∃ ε : ℝ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ P, 0 ≤ ε P) ∧
      ∀ P : ℝ, 4 ≤ P → ∀ t₀ τ : ℝ, 0 ≤ t₀ → 0 ≤ τ → t₀ + τ < T →
        energyIncrement Z (t₀+τ) ≤ ENNReal.ofReal P →
        ∀ z : Phase, (∀ t ∈ Set.Icc t₀ (t₀+τ), P/2 ≤ gamma (Z.flow t z).2) →
        τ ≤ (logWeight P)⁻¹ →
        (∫⁻ t in Set.Icc t₀ (t₀+τ),
          ENNReal.ofReal |derivWithin (fun r => gamma (Z.flow r z).2) (Set.Ici 0) t|)
            / ENNReal.ofReal P ≤ ENNReal.ofReal (ε P) := by
  obtain ⟨ε,he,h⟩ := proposition_5_4_port W.legacy f₀ T f
    (revised_to_value_initial W _ h₀) (open_to_value_local W _ _ _ _ hf) Z
  refine ⟨fun P => |ε P|,by simpa using he.abs,fun _ => abs_nonneg _,?_⟩
  intro P hP t₀ τ ht hτ hT hE z hz hi
  have hp : 0 < P := by linarith
  apply (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top).mpr
  refine (h P hP t₀ τ ht hτ hT hE z hz hi).trans ?_
  rw [mul_comm _ (ENNReal.ofReal P),← ENNReal.ofReal_mul hp.le]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_abs_self _) hp.le)

end HFM.Revised.Numbered
