import V3Local.Stopping
import V3Local.Interaction

/-!
# Work up to the first hit, (6.29) and (6.30)

We keep the exact factor 1−BS. Here B denotes the uniform bound on
the complementary field and on the Coulomb potential of the stopped
density. The endpoint has measure zero in the work integral.
Adapted from HFM.Revised.NonrelativisticMomentum.
-/
noncomputable section
open MeasureTheory Set Filter
open HFM.Evolution HFM.Evolution.Remaining HFM.Evolution.Remaining.NRAssembly.Active64
open HFM.RevisedReplay HFM.MinimalKernelPort
open scoped ENNReal Topology
namespace HFM.Revised.V3Local.Exterior
set_option maxHeartbeats 1800000

theorem eq_6_29 {W T f₀ f}
    (h₀ : ValueInitial W f₀) (hf : ValueLocal W .nonrelativistic f₀ T f)
    (Z : Characteristics .nonrelativistic T f₀ f) (S R B : ℝ)
    (hS : 0 ≤ S) (hST : S < T) (hB : 0 ≤ B)
    (hL : MeasurableSet (activeLabels Z S R))
    (hrem : ∀ t ∈ Set.Icc (0:ℝ) S, ∀ x,
      ‖electricField (population Z (activeLabels Z S R)ᶜ) t x‖ ≤ B)
    (z : Phase) (hz : z ∈ exteriorActive_revised Z S R) :
    ∃ σ : ℝ, σ ∈ Ioo 0 S ∧ hit Z S R hST z = ENNReal.ofReal σ ∧
      ‖(Z.flow σ z).2-z.2‖ = 1 ∧
      (∀ t ∈ Ico 0 σ, ‖(Z.flow t z).2-z.2‖ < 1) ∧
      ENNReal.ofReal (1-B*S) ≤
        ∫⁻ t in Set.Icc (0:ℝ) σ,
          ENNReal.ofReal ‖electricField (population Z (activeLabels Z S R)) t (Z.flow t z).1‖ := by
  let σ := (first_time Z S R hST z hz).choose
  obtain ⟨hσ,hval,hhist⟩ := (first_time Z S R hST z hz).choose_spec
  change ‖(Z.flow σ z).2-z.2‖ = 1 at hval
  have hσS : σ ≤ S := hσ.2.le
  refine ⟨σ,hσ,by rw [hit,dif_pos hz],hval,hhist,?_⟩
  let H : ℝ≥0∞ := ∫⁻ u in Set.Icc (0:ℝ) σ,
    ENNReal.ofReal ‖electricField (population Z (activeLabels Z S R)) u (Z.flow u z).1‖
  have hv := «HFM.Evolution.Remaining.NRAssembly.Active64.nr_characteristic_variation_revised» hf Z 0 σ (by norm_num) hσ.1.le
    (hσS.trans_lt hST) z
  have hfull : (∫⁻ u in Set.Icc (0:ℝ) σ,
      ENNReal.ofReal ‖electricField f u (Z.flow u z).1‖) ≤ H+ENNReal.ofReal (B*S) := by
    have hpoint (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) σ) :
        ENNReal.ofReal ‖electricField f u (Z.flow u z).1‖ ≤
        ENNReal.ofReal ‖electricField (population Z (activeLabels Z S R)) u (Z.flow u z).1‖+
          ENNReal.ofReal B := by
      have huS : u ∈ Set.Icc (0:ℝ) S := ⟨hu.1,hu.2.trans hσS⟩
      have he := «HFM.Evolution.Remaining.NRAssembly.Active64.population_field_split_revised» h₀ hf Z _ hL u ⟨hu.1,huS.2.trans_lt hST⟩ (Z.flow u z).1
      have hn : ‖electricField f u (Z.flow u z).1‖ ≤
          ‖electricField (population Z (activeLabels Z S R)) u (Z.flow u z).1‖+B := by
        rw [he]
        exact (norm_add_le _ _).trans
          (add_le_add (le_refl _) (hrem u huS (Z.flow u z).1))
      calc
        _ ≤ ENNReal.ofReal (‖electricField (population Z (activeLabels Z S R)) u (Z.flow u z).1‖+B) :=
          ENNReal.ofReal_le_ofReal hn
        _ = _ := ENNReal.ofReal_add (norm_nonneg _) hB
    have hh := lintegral_mono_ae (μ := volume.restrict (Set.Icc (0:ℝ) σ))
      (show ∀ᵐ u ∂volume.restrict (Set.Icc (0:ℝ) σ), _ from by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
        exact hpoint u hu)
    rw [lintegral_add_right _ measurable_const,lintegral_const] at hh
    apply hh.trans
    apply add_le_add (le_refl H)
    simp only [Measure.restrict_apply_univ,Real.volume_Icc]
    rw [← ENNReal.ofReal_mul hB]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by simpa only [sub_zero] using hσS) hB)
  have hone : ENNReal.ofReal (1:ℝ) ≤ H + ENNReal.ofReal (B*S) := by
    simpa only [Z.initial,hval] using hv.trans hfull
  rw [ENNReal.ofReal_sub 1 (mul_nonneg hB hS)]
  exact tsub_le_iff_right.mpr hone

def labelWork {T f₀ f}
    (Z : Characteristics .nonrelativistic T f₀ f) (S R : ℝ) (z : Phase) : ℝ≥0∞ :=
  ∫⁻ t in Set.Icc (0:ℝ) S, {u : ℝ | historyEN_revised Z u z < 1}.indicator
    (fun u => ENNReal.ofReal ‖electricField (population Z (activeLabels Z S R)) u (Z.flow u z).1‖) t

theorem label_lower {W T f₀ f}
    (h₀ : ValueInitial W f₀) (hf : ValueLocal W .nonrelativistic f₀ T f)
    (Z : Characteristics .nonrelativistic T f₀ f) (S R B : ℝ)
    (hS : 0 ≤ S) (hST : S < T) (hB : 0 ≤ B)
    (hL : MeasurableSet (activeLabels Z S R))
    (hrem : ∀ t ∈ Set.Icc (0:ℝ) S, ∀ x,
      ‖electricField (population Z (activeLabels Z S R)ᶜ) t x‖ ≤ B)
    (z : Phase) (hz : z ∈ exteriorActive_revised Z S R) :
    ENNReal.ofReal (1-B*S) ≤ labelWork Z S R z := by
  obtain ⟨σ,hσ,_,_,hhist,himp⟩ := eq_6_29 h₀ hf Z S R B hS hST hB hL hrem z hz
  apply himp.trans
  have heq : (∫⁻ t in Icc (0:ℝ) σ,
      ENNReal.ofReal ‖electricField (population Z (activeLabels Z S R)) t (Z.flow t z).1‖) =
      ∫⁻ t in Ico (0:ℝ) σ, {u : ℝ | historyEN_revised Z u z < 1}.indicator
        (fun u => ENNReal.ofReal ‖electricField (population Z (activeLabels Z S R)) u (Z.flow u z).1‖) t := by
    rw [← Measure.restrict_congr_set (Ico_ae_eq_Icc (μ := volume))]
    apply setLIntegral_congr_fun measurableSet_Ico
    intro t ht
    have hh : historyEN_revised Z t z < 1 :=
      (history_lt Z t ⟨ht.1,ht.2.trans (hσ.2.trans hST)⟩ z).2
        (fun u hu => hhist u ⟨hu.1,hu.2.trans_lt ht.2⟩)
    rw [Set.indicator_of_mem (show t ∈ {u : ℝ | historyEN_revised Z u z < 1} from hh)]
  rw [heq]
  exact lintegral_mono_set (fun t ht => ⟨ht.1, (ht.2.trans hσ.2).le⟩)

def force {T f₀ f}
    (Z : Characteristics .nonrelativistic T f₀ f) (S R : ℝ) (hS : 0 ≤ S)
    (q : ℝ × Phase) : ℝ≥0∞ :=
  {v : ℝ × Phase | historyEN_revised Z (clampTime_revised S hS v.1) v.2 < 1}.indicator
    (fun v => ENNReal.ofReal ‖electricField (population Z (activeLabels Z S R))
      (clampTime_revised S hS v.1) (Z.flow (clampTime_revised S hS v.1) v.2).1‖) q

theorem force_measurable {T f₀ f}
    (Z : Characteristics .nonrelativistic T f₀ f) (S R : ℝ) (hS : 0 ≤ S) (hST : S < T)
    (hf₀ : Measurable f₀) : Measurable (force Z S R hS) := by
  have hcm : Measurable (clampTime_revised S hS) := by
    apply Measurable.subtype_mk
    exact measurable_const.max (measurable_id.min measurable_const)
  have hmap : Measurable (fun q : ℝ × Phase => (clampTime_revised S hS q.1,q.2)) :=
    (hcm.comp measurable_fst).prodMk measurable_snd
  have hh := (history_joint_measurable_revised Z S hST).comp hmap
  have hflow := (flow_joint_measurable_revised Z S hST).comp hmap
  have hL := active_labels_measurable_revised Z S R hS hST
  have hfield := population_field_joint_measurable_revised Z S hST hf₀ _ hL
  have hEh := hfield.comp ((hcm.comp measurable_fst).prodMk hflow.fst)
  exact hEh.norm.ennreal_ofReal.indicator (measurableSet_lt hh measurable_const)

theorem tonelli {T f₀ f}
    (Z : Characteristics .nonrelativistic T f₀ f) (S R : ℝ) (hS : 0 ≤ S) (hST : S < T)
    (hf₀ : Measurable f₀) (E : Set Phase) (hE : MeasurableSet E) :
    (∫⁻ z : Phase, ENNReal.ofReal (E.indicator f₀ z)*labelWork Z S R z) =
      ∫⁻ t in Set.Icc (0:ℝ) S, ∫⁻ z : Phase,
        ENNReal.ofReal (E.indicator f₀ z)*force Z S R hS (t,z) := by
  have hF := force_measurable Z S R hS hST hf₀
  have heq (z : Phase) : labelWork Z S R z =
      ∫⁻ t in Set.Icc (0:ℝ) S, force Z S R hS (t,z) := by
    apply setLIntegral_congr_fun measurableSet_Icc
    intro t ht
    by_cases hh : historyEN_revised Z t z < 1 <;>
      simp [force,clampTime_eq_revised S hS t ht,hh]
  simp_rw [heq,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_lintegral_swap
  exact (((hf₀.indicator hE).ennreal_ofReal.comp measurable_fst).mul
    (hF.comp (measurable_snd.prodMk measurable_fst))).aemeasurable


def mass (g : Phase → ℝ) (L : Set Phase) := ∫⁻ z in L, ENNReal.ofReal (g z)

def work {T f₀ f} (Z : Characteristics .nonrelativistic T f₀ f) (S R : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Icc (0:ℝ) S, interaction Z (activeLabels Z S R) (stopped Z S R t) t

theorem eq_6_30 {W T f₀ f}
    (h₀ : ValueInitial W f₀) (hf : ValueLocal W .nonrelativistic f₀ T f)
    (Z : Characteristics .nonrelativistic T f₀ f) (S R B : ℝ)
    (hS : 0 ≤ S) (hST : S < T) (hB : 0 ≤ B)
    (hrem : ∀ t ∈ Icc (0:ℝ) S, ∀ x,
      ‖electricField (population Z (activeLabels Z S R)ᶜ) t x‖ ≤ B)
    (hρ : ∀ t ∈ Icc (0:ℝ) S, coulombPotential (density (population Z (stopped Z S R t)) t)
      ≤ ENNReal.ofReal B) :
    ENNReal.ofReal (1-B*S) * mass f₀ (exteriorActive_revised Z S R) ≤ work Z S R ∧
    work Z S R ≤ ENNReal.ofReal (B*S) * mass f₀ (activeLabels Z S R) := by
  have hA := active_labels_measurable_revised Z S R hS hST
  have hE := exteriorActive_measurable_revised Z S R hS hST
  constructor
  · have heq : (∫⁻ z : Phase, ENNReal.ofReal ((exteriorActive_revised Z S R).indicator f₀ z) *
        labelWork Z S R z) = work Z S R := by
      rw [tonelli Z S R hS hST h₀.1.continuous.measurable _ hE]
      apply setLIntegral_congr_fun measurableSet_Icc
      intro t ht
      have hL := stopped_measurable Z S R t hS hST ht
      dsimp only
      rw [← change_of_variables h₀ hf Z _ _ hA hL _ ⟨ht.1,ht.2.trans_lt hST⟩]
      apply lintegral_congr
      intro z
      by_cases he : z ∈ exteriorActive_revised Z S R <;> by_cases hh : historyEN_revised Z t z < 1 <;>
        simp [stopped,force,clampTime_eq_revised S hS t ht,he,hh]
    rw [← heq,mass,← lintegral_indicator hE,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro z
    by_cases hz : z ∈ exteriorActive_revised Z S R
    · have hlower := label_lower h₀ hf Z S R B hS hST hB hA hrem z hz
      simp only [Set.indicator_of_mem hz]
      rw [mul_comm]
      exact mul_le_mul_right hlower _
    · simp [hz]
  · apply le_trans (b := ∫⁻ _t in Icc (0:ℝ) S,
        ENNReal.ofReal B * mass f₀ (activeLabels Z S R))
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact interaction_le h₀ hf Z _ _ hA (stopped_measurable Z S R t hS hST ht)
        t ⟨ht.1,ht.2.trans_lt hST⟩ B (hρ t ht)
    · rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,
        ENNReal.ofReal_mul hB]
      exact le_of_eq (by ring)

/-- The mass difference on the left of (6.30), for finite mass. -/
theorem exterior_mass {T f₀ f} (Z : Characteristics .nonrelativistic T f₀ f)
    (S R : ℝ) (hS : 0 ≤ S) (hST : S < T)
    (hm : mass f₀ (activeLabels Z S R) ≠ ⊤) :
    mass f₀ (exteriorActive_revised Z S R) =
      mass f₀ (activeLabels Z S R) - mass f₀ {z : Phase | ‖z.1‖ ≤ R} := by
  have he : mass f₀ (activeLabels Z S R) = mass f₀ {z : Phase | ‖z.1‖ ≤ R} +
      mass f₀ (exteriorActive_revised Z S R) := active_mass_partition_revised Z S R hS hST
  have hc : mass f₀ {z : Phase | ‖z.1‖ ≤ R} ≠ ⊤ :=
    ne_top_of_le_ne_top hm (he ▸ le_add_right le_rfl)
  rw [he,ENNReal.add_sub_cancel_left hc]

#print axioms eq_6_29
#print axioms eq_6_30
#print axioms exterior_mass
end HFM.Revised.V3Local.Exterior
