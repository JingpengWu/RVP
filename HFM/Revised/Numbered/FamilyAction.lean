import HFM.Revised.Numbered.Family

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace HFM.Revised.Numbered.Family
open Evolution Remaining
set_option maxRecDepth 100000
set_option maxHeartbeats 0
variable (W : Exponents) (T B : ℝ)

theorem lemma_4_6 (χ : Cutoff) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Sample W T B, ∀ S ∈ times T, ∀ N : ℝ,
      1 ≤ N → energyIncrement d.flow S ≤ ENNReal.ofReal N →
      let g := truncated d.flow N
      (∀ t ∈ Set.Icc (0 : ℝ) S, ∀ X Y : Space, ∀ u : Space, ‖u‖ < 1 →
        ‖actionB χ g t X‖ + |actionXi χ g t X| + |targetAction χ g t X u| ≤ C ∧
        inner ℝ (X-Y) (actionB χ g t X-actionB χ g t Y) ≥ -C*‖X-Y‖^2 ∧
        |actionSource χ g d.solution t X u| ≤ C ∧
        localizedInteraction g 4 t X u < ⊤ ∧
        (localizedInteraction g 4 t X u).toReal-C ≤ kineticActionTerm χ g t X u) ∧
      (∀ z : Phase, ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) S)),
        HasDerivAt (fun r => targetAction χ g r (d.flow.flow r z).1
          (velocity .relativistic (d.flow.flow r z).2))
          (inner ℝ (deriv (fun r => velocity .relativistic (d.flow.flow r z).2) t)
            (actionB χ g t (d.flow.flow t z).1) +
           kineticActionTerm χ g t (d.flow.flow t z).1 (velocity .relativistic (d.flow.flow t z).2) +
           relativeBondTerm χ g t (d.flow.flow t z).1 (velocity .relativistic (d.flow.flow t z).2) +
           actionSource χ g d.solution t (d.flow.flow t z).1 (velocity .relativistic (d.flow.flow t z).2)) t) := by
  apply Extract.promote
  · intro C D h d hb S hS N hN hA
    obtain ⟨ha,hd⟩ := hb S hS N hN hA
    refine ⟨?_,hd⟩
    intro t ht X Y u hu
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := ha t ht X Y u hu
    exact ⟨h₁.trans h, (mul_le_mul_of_nonneg_right (neg_le_neg h) (sq_nonneg _)).trans h₂,
      h₃.trans h, h₄, (sub_le_sub_left h _).trans h₅⟩
  intro ref
  family_bound ref using fun d : Sample W T B =>
    Numbered.lemma_4_6 W d.initial T d.solution d.bounded d.classical d.flow χ

theorem lemma_4_7 (χ : Cutoff) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Sample W T B, ∀ S ∈ times T, ∀ N : ℝ,
      1 ≤ N → energyIncrement d.flow S ≤ ENNReal.ofReal N →
      ∀ t ∈ Set.Icc (0 : ℝ) S, ∀ X p : Space,
        ENNReal.ofReal (-relativeBondTerm χ (truncated d.flow N) t X (velocity .relativistic p)) ≤
          ENNReal.ofReal C * (1 + (ENNReal.ofReal (logWeight (gamma p)) *
            localizedInteraction (truncated d.flow N) 3 t X (velocity .relativistic p))^(1/2 : ℝ)) := by
  apply Extract.promote
  · intro C D h d hb S hS N hN hA t ht X p
    exact (hb S hS N hN hA t ht X p).trans (by gcongr)
  intro ref
  family_bound ref using fun d : Sample W T B =>
    Numbered.lemma_4_7 W d.initial T d.solution d.bounded d.classical d.flow χ

theorem lemma_4_8 (χ : Cutoff) (s : ℝ) (hs : 3 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Sample W T B, ∀ S ∈ times T, ∀ N : ℝ,
      1 ≤ N → energyIncrement d.flow S ≤ ENNReal.ofReal N →
      ∀ t ∈ Set.Icc (0 : ℝ) S, ∀ c : Space,
        let g := truncated d.flow N
        let Y := logMoment g s t c
        (absoluteForce g d.solution s t c + absoluteWork g d.solution s t c + pairQ g s t c + pairC g s t c ≤
          ENNReal.ofReal C * (1+Y+(Y*interaction g s 4 t c)^(1/2 : ℝ))) ∧
        ((∫⁻ x : Space, selfPotential χ g t x * ENNReal.ofReal
          (‖electricField d.solution t x‖ *
            ‖∫ p : Space, (phiSecond (gamma p)*g t (x,p)) • velocity .relativistic p‖ *
              omega s c x)) ≤ ENNReal.ofReal C * (1+Y)) := by
  apply Extract.promote
  · intro C D h d hb S hS N hN hA t ht c
    obtain ⟨ha,hb'⟩ := hb S hS N hN hA t ht c
    exact ⟨ha.trans (by gcongr), hb'.trans (by gcongr)⟩
  intro ref
  family_bound ref using fun d : Sample W T B =>
    Numbered.lemma_4_8 W d.initial T d.solution d.bounded d.classical d.flow χ s hs

end HFM.Revised.Numbered.Family
