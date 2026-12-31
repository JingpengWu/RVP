import HFM.Revised.Main
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace HFM.Revised.Numbered
open Evolution Prop48Scratch Prop48Quantitative RevisedReplay _root_.HFM.MinimalKernelPort

private theorem primitive (G R : ℝ → ℝ) (S : ℝ) (hS : 0 ≤ S)
    (hi : IntervalIntegrable R volume 0 S)
    (he : ∀ t ∈ Set.Icc (0:ℝ) S, G t = G 0 + ∫ r in (0:ℝ)..t, R r) :
    ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioo 0 S), HasDerivAt G (R t) t := by
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hi.ae_hasDerivAt_integral] with t ht h
  have hu : t ∈ Set.uIcc (0:ℝ) S := by
    rw [Set.uIcc_of_le hS]
    exact Set.Ioo_subset_Icc_self h
  apply ((ht hu 0 (by simp)).const_add (G 0)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds h] with r hr
  exact he r (Set.Ioo_subset_Icc_self hr)

variable (W : Exponents) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀) (hf : LocalClassicalOpen W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (χ : Cutoff) (s : ℝ) (hs : 3 < s)
include h₀ hf hs

theorem lemma_4_9 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S ∈ times T, ∀ N : ℝ, 1 ≤ N →
      energyIncrement Z S ≤ ENNReal.ofReal N → ∀ c : Space,
      let G := fun t => (correctedMoment χ (truncated Z N) s t c).toReal
      let I := fun t => (interaction (truncated Z N) s 4 t c).toReal
      ∀ᵐ t ∂volume.restrict (Set.Ioo 0 S),
        DifferentiableAt ℝ G t ∧ deriv G t ≤ C * (1 + G t + Real.sqrt (G t * I t)) := by
  have hi := revised_to_value_initial W f₀ h₀
  have hl := open_to_value_local W _ f₀ T f hf
  obtain ⟨C,hC,hb⟩ := «HFM.Evolution.Prop48Quantitative.correctedMomentSource_uniform_bound»
    W.legacy f₀ T f hi hl Z χ s hs
  refine ⟨C,hC,?_⟩
  intro S hS N hN hn c G I
  have hint := «HFM.Evolution.Prop48Scratch.correctedMomentSource_intervalIntegrable»
    W.legacy f₀ T f hi hl Z χ s S N c hs hS hN hn
  have hd := primitive G _ S hS.1 hint fun u hu =>
    «HFM.Evolution.Prop48Scratch.correctedMoment_toReal_integrated_actual_source»
      W.legacy f₀ T f hi hl Z χ s u N c hs ⟨hu.1,hu.2.trans_lt hS.2⟩ hN
        ((energyIncrement_mono_endpoint Z hu.2).trans hn)
  filter_upwards [hd, ae_restrict_mem measurableSet_Ioo] with t ht h
  have htc := Set.Ioo_subset_Icc_self h
  have hg := «HFM.Evolution.Prop48Scratch.truncated_correctedMoment_finite»
    W.legacy f₀ T f hi hl Z χ s S N t c hs hS hN hn htc
  have hi' := «HFM.Evolution.Prop48Scratch.interaction_truncated_lt_top»
    W.legacy f₀ T f hi hl Z s S N c hs hS hN hn t htc
  refine ⟨ht.differentiableAt, ?_⟩
  rw [ht.deriv]
  exact source_real_bound_of_ennreal _ _ _ _ hC hg.ne hi'.ne (hb S hS N hN hn t htc c)

theorem lemma_4_10 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S ∈ times T, ∀ N : ℝ, 1 ≤ N →
      energyIncrement Z S ≤ ENNReal.ofReal N → ∀ c : Space,
      let G := fun t => (correctedMoment χ (truncated Z N) s t c).toReal
      let I := fun t => (interaction (truncated Z N) s 4 t c).toReal
      let A := fun t => averagedAction χ (truncated Z N) s t c
      ∀ᵐ t ∂volume.restrict (Set.Ioo 0 S),
        DifferentiableAt ℝ A t ∧ I t - C * (1 + G t + Real.sqrt (G t * I t)) ≤ deriv A t := by
  have hi := revised_to_value_initial W f₀ h₀
  have hl := open_to_value_local W _ f₀ T f hf
  obtain ⟨C,hC,hb⟩ := «HFM.Evolution.Prop48Quantitative.averagedActionSource_uniform_lower_bound»
    W.legacy f₀ T f hi hl Z χ s hs
  refine ⟨C,hC,?_⟩
  intro S hS N hN hn c G I A
  have hint := «_private.HFM.Framework.Estimates.0.HFM.Evolution.Remaining.Prop48ActionRegularization.actual_averagedActionSource_intervalIntegrable»
    W.legacy f₀ T f hi hl Z χ s S N c hs hS hN hn
  have he := «_private.HFM.Framework.Estimates.0.HFM.Evolution.Remaining.Prop48ActionRegularization.actual_averagedAction_integrated_source_on_Icc»
    W.legacy f₀ T f hi hl Z χ s S N c hs hS hN hn
  filter_upwards [primitive A _ S hS.1 hint he, ae_restrict_mem measurableSet_Ioo] with t ht h
  refine ⟨ht.differentiableAt, ?_⟩
  rw [ht.deriv]
  exact hb S hS N hN hn t (Set.Ioo_subset_Icc_self h) c
end HFM.Revised.Numbered
