import V3Local.Main

/-!
# Coulomb pairing and change of variables for (6.30)

Adapted from HFM.Revised.NonrelativisticMomentum. The dominating
function here is the actual stopped density. The constant comes from
its Coulomb functional, without replacing it by a weaker power law.
-/
noncomputable section
open MeasureTheory Set Filter
open HFM.Evolution HFM.Evolution.Remaining HFM.Evolution.Remaining.NRAssembly.Active64
open HFM.RevisedReplay HFM.MinimalKernelPort
open scoped ENNReal Topology
namespace HFM.Revised.V3Local.Exterior
set_option maxHeartbeats 1800000

theorem pairing (g : Distribution) (t : ℝ) (hm : Measurable (density g t))
    (hn : ∀ y, 0 ≤ density g t y) (k : Space → ℝ) (hw : Measurable k) (hwn : ∀ x, 0 ≤ k x)
    (D : ℝ) (hD : coulombPotential k ≤ ENNReal.ofReal D) :
    (∫⁻ x : Space, ENNReal.ofReal (k x) * ENNReal.ofReal ‖electricField g t x‖) ≤
      ENNReal.ofReal D * (∫⁻ y : Space, ENNReal.ofReal (density g t y)) := by
  have hp (x : Space) : ENNReal.ofReal ‖electricField g t x‖ ≤
      ∫⁻ y : Space, ENNReal.ofReal (density g t y) * ENNReal.ofReal (‖x-y‖^2)⁻¹ := by
    have hh := enorm_integral_le_lintegral_enorm (μ := volume) (fun y : Space => density g t y • coulomb (x-y))
    simp only [← ofReal_norm] at hh
    change ENNReal.ofReal ‖electricField g t x‖ ≤ _ at hh
    apply hh.trans_eq
    congr 1
    funext y
    simp only [norm_smul, Real.norm_eq_abs,abs_of_nonneg (hn y),
      HFM.F03Kernel.norm_coulomb]
    exact ENNReal.ofReal_mul (hn y)
  calc
    _ ≤ ∫⁻ x : Space, ENNReal.ofReal (k x) *
        ∫⁻ y : Space, ENNReal.ofReal (density g t y) * ENNReal.ofReal (‖x-y‖^2)⁻¹ := by
      exact lintegral_mono (fun x => mul_le_mul_of_nonneg_left (hp x) (show (0:ℝ≥0∞) ≤ _ from zero_le))
    _ = ∫⁻ x : Space, ∫⁻ y : Space, ENNReal.ofReal (density g t y) *
        (ENNReal.ofReal (k x) * ENNReal.ofReal (‖x-y‖^2)⁻¹) := by
      apply lintegral_congr
      intro x
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro y
      ring
    _ = ∫⁻ y : Space, ∫⁻ x : Space, ENNReal.ofReal (density g t y) *
        (ENNReal.ofReal (k x) * ENNReal.ofReal (‖x-y‖^2)⁻¹) := by
      apply lintegral_lintegral_swap
      exact ((hm.comp measurable_snd).ennreal_ofReal.mul
        ((hw.comp measurable_fst).ennreal_ofReal.mul
          ((measurable_fst.sub measurable_snd).norm.pow_const 2).inv.ennreal_ofReal)).aemeasurable
    _ ≤ ∫⁻ y : Space, ENNReal.ofReal (density g t y) * ENNReal.ofReal D := by
      apply lintegral_mono
      intro y
      change (∫⁻ x : Space, ENNReal.ofReal (density g t y) *
        (ENNReal.ofReal (k x)*ENNReal.ofReal (‖x-y‖^2)⁻¹)) ≤
        ENNReal.ofReal (density g t y)*ENNReal.ofReal D
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply mul_le_mul_of_nonneg_left _ (show (0:ℝ≥0∞) ≤ _ from zero_le)
      apply le_trans _ hD
      apply le_trans _ (le_iSup (fun w : Space =>
        ∫⁻ x : Space, ENNReal.ofReal (|k x| / ‖w-x‖ ^ 2)) y)
      apply le_of_eq
      apply lintegral_congr
      intro x
      rw [norm_sub_rev x y,div_eq_mul_inv,abs_of_nonneg (hwn x),ENNReal.ofReal_mul (hwn x)]
    _ = _ := by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,mul_comm]

def interaction {T f₀ f} (Z : Characteristics .nonrelativistic T f₀ f)
    (A L : Set Phase) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x : Space, ENNReal.ofReal (density (population Z L) t x) *
    ENNReal.ofReal ‖electricField (population Z A) t x‖

theorem change_of_variables {W T f₀ f}
    (h₀ : ValueInitial W f₀) (hf : ValueLocal W .nonrelativistic f₀ T f)
    (Z : Characteristics .nonrelativistic T f₀ f) (A L : Set Phase)
    (hA : MeasurableSet A) (hL : MeasurableSet L)
    (t : ℝ) (ht : t ∈ times T) :
    (∫⁻ z : Phase, ENNReal.ofReal (L.indicator f₀ z) *
      ENNReal.ofReal ‖electricField (population Z A) t (Z.flow t z).1‖) =
        interaction Z A L t := by
  have hρm : Measurable (density (population Z A) t) :=
    ((h₀.1.continuous.measurable.indicator hA).comp (Z.flow t).symm.measurable).stronglyMeasurable.integral_prod_right'.measurable
  have hmL : Measurable (population Z L t) :=
    (h₀.1.continuous.measurable.indicator hL).comp (Z.flow t).symm.measurable
  have hp : (∫⁻ q : Phase, ENNReal.ofReal (population Z L t q) *
      ENNReal.ofReal ‖electricField (population Z A) t q.1‖) =
      ∫⁻ x : Space, ENNReal.ofReal (density (population Z L) t x) *
        ENNReal.ofReal ‖electricField (population Z A) t x‖ := by
    have heqm : Measurable (electricField (population Z A) t) := by
      unfold electricField
      have hh : Measurable (fun q : Space × Space => density (population Z A) t q.2 • coulomb (q.1-q.2)) :=
        (hρm.comp measurable_snd).smul (by unfold coulomb; fun_prop)
      exact hh.stronglyMeasurable.integral_prod_right'.measurable
    have hh := lintegral_prod (μ := (volume : Measure Space)) (ν := (volume : Measure Space))
      (fun q : Phase => ENNReal.ofReal (population Z L t q)*ENNReal.ofReal ‖electricField (population Z A) t q.1‖)
      (((hmL.ennreal_ofReal).mul ((heqm.comp measurable_fst).norm.ennreal_ofReal)).aemeasurable)
    change (∫⁻ q : Phase, ENNReal.ofReal (population Z L t q)*ENNReal.ofReal ‖electricField (population Z A) t q.1‖ ∂volume.prod volume) = _ at hh
    rw [← Measure.volume_eq_prod] at hh
    rw [hh]
    apply lintegral_congr
    intro x
    dsimp only
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    congr 1
    exact (ofReal_integral_eq_lintegral_ofReal
      («HFM.Evolution.Remaining.NRAssembly.Active64.population_slice_integrable_revised» h₀ hf Z L hL t ht x)
      (Eventually.of_forall (fun p => («HFM.Evolution.Remaining.NRAssembly.Active64.population_bounds_revised» h₀ Z L t ht (x,p)).1))).symm
  have hchange := (Z.preserve t ht).lintegral_comp_emb (Z.flow t).measurableEmbedding
    (fun q : Phase => ENNReal.ofReal (population Z L t q) *
      ENNReal.ofReal ‖electricField (population Z A) t q.1‖)
  simp only [population,MeasurableEquiv.symm_apply_apply] at hchange
  rw [hchange]
  exact hp

theorem indicator_mass (a : Phase → ℝ) (L : Set Phase) (hL : MeasurableSet L) :
    (∫⁻ z : Phase, ENNReal.ofReal (L.indicator a z)) =
      ∫⁻ z in L, ENNReal.ofReal (a z) := by
  rw [← lintegral_indicator hL]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ L <;> simp [hz]

theorem interaction_le {W T f₀ f}
    (h₀ : ValueInitial W f₀) (hf : ValueLocal W .nonrelativistic f₀ T f)
    (Z : Characteristics .nonrelativistic T f₀ f) (A L : Set Phase)
    (hA : MeasurableSet A) (hL : MeasurableSet L)
    (t : ℝ) (ht : t ∈ times T) (D : ℝ)
    (hD : coulombPotential (density (population Z L) t) ≤ ENNReal.ofReal D) :
    interaction Z A L t ≤ ENNReal.ofReal D * (∫⁻ z in A, ENNReal.ofReal (f₀ z)) := by
  have hρm (E : Set Phase) (hE : MeasurableSet E) : Measurable (density (population Z E) t) :=
    ((h₀.1.continuous.measurable.indicator hE).comp
      (Z.flow t).symm.measurable).stronglyMeasurable.integral_prod_right'.measurable
  have hh := pairing (population Z A) t (hρm A hA)
    (fun y => («HFM.Evolution.Remaining.NRAssembly.Active64.population_density_bounds_revised» h₀ hf Z A hA t ht y).1)
    (density (population Z L) t) (hρm L hL)
    (fun y => («HFM.Evolution.Remaining.NRAssembly.Active64.population_density_bounds_revised» h₀ hf Z L hL t ht y).1) D hD
  rw [«HFM.Evolution.Remaining.NRAssembly.Active64.population_density_mass_revised» h₀ hf Z A hA t ht,indicator_mass _ A hA] at hh
  exact hh

#print axioms pairing
#print axioms change_of_variables
#print axioms interaction_le
end HFM.Revised.V3Local.Exterior
