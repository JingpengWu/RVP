import HFM.Framework.LocalConstructionSupport

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace HFM.F03Field

/-- A global Hölder bound with a separately supplied constant. -/
def HolderControl (β H : ℝ) (ρ : Space → ℝ) : Prop :=
  0 ≤ H ∧ ∀ x y : Space, |ρ x - ρ y| ≤ H * ‖x - y‖ ^ β

/-- The near-field contribution is controlled by a Hölder seminorm. The
constant depends on the spatial envelope and exponent, independently of the
density's derivative bound in DensityControl. -/
theorem field_gradient_holder_epsilon_bound (W : Weights)
    (β : ℝ) (hβ_pos : 0 < β) (hβ_lt_one : β < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M H : ℝ) (ρ : Space → ℝ),
        DensityControl W M ρ → HolderControl β H ρ →
          ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x : Space,
            ‖fderiv ℝ (field ρ) x‖ ≤
              C * H * ε ^ β + C * M * (1 + |Real.log ε|) := by
  have hball (r : ℝ) (hr : 0 < r) :
      Integrable (fun z : Space => (Set.Icc 0 r).indicator (fun t : ℝ => t ^ (β-1)) ‖z‖ / ‖z‖ ^ 2) ∧
      (∫ z : Space, (Set.Icc 0 r).indicator (fun t : ℝ => t ^ (β-1)) ‖z‖ / ‖z‖ ^ 2) = 4 * Real.pi * (r ^ β / β) := by
    let F : ℝ → ℝ := (Set.Icc 0 r).indicator (fun t => t ^ (β-1))
    have hi0 : IntervalIntegrable (fun t : ℝ => t ^ (β-1)) volume 0 r :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hi : Integrable F := (integrable_indicator_iff measurableSet_Icc).2
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.le).mp hi0)
    refine ⟨radial_kernel_integrable F hi.integrableOn, ?_⟩
    rw [radial_kernel_integral F, setIntegral_indicator measurableSet_Icc]
    have he : Set.Ici (0:ℝ) ∩ Set.Icc 0 r = Set.Icc 0 r := Set.inter_eq_right.mpr (fun _ h => h.1)
    rw [he, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.le,
      integral_rpow (Or.inl (by linarith))]
    simp [sub_add_cancel, Real.zero_rpow (ne_of_gt hβ_pos)]
  have hmid (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
      Integrable (fun z : Space => (Set.Icc r 1).indicator (fun t : ℝ => t⁻¹) ‖z‖ / ‖z‖ ^ 2) ∧
      (∫ z : Space, (Set.Icc r 1).indicator (fun t : ℝ => t⁻¹) ‖z‖ / ‖z‖ ^ 2) = 4 * Real.pi * |Real.log r| := by
    let F : ℝ → ℝ := (Set.Icc r 1).indicator (fun t : ℝ => t⁻¹)
    have hic : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Icc r 1) :=
      (continuousOn_id.inv₀ (fun t ht => ne_of_gt (hr.trans_le ht.1))).integrableOn_Icc
    have hi : Integrable F := (integrable_indicator_iff measurableSet_Icc).2 hic
    refine ⟨radial_kernel_integrable F hi.integrableOn, ?_⟩
    rw [radial_kernel_integral F, setIntegral_indicator measurableSet_Icc]
    have he : Set.Ici (0:ℝ) ∩ Set.Icc r 1 = Set.Icc r 1 :=
      Set.inter_eq_right.mpr (fun _ h => le_trans hr.le h.1)
    rw [he, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr1,
      integral_inv_of_pos hr (by norm_num)]
    rw [one_div, Real.log_inv, abs_of_nonpos (Real.log_nonpos hr.le hr1)]
  let P : ℝ := |spatialProfile W 0|
  let B : ℝ := 8 * Real.pi * |∫ r in Set.Ici (0:ℝ), spatialProfile W r|
  let C : ℝ := 1 + 16 * Real.pi / β + 16 * Real.pi + 16 * Real.pi * P + 4 * B + (4 * Real.pi / 3) * P
  have hP : 0 ≤ P := abs_nonneg _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hdiv0 : 0 ≤ 16 * Real.pi / β := by positivity
  have hC : 0 < C := by dsimp [C]; nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le hP, hdiv0]
  refine ⟨C, hC, ?_⟩
  intro M H ρ hρ hHolder ε hε hε1 x
  have hM : 0 ≤ M := hρ.mass_nonneg
  have hprof := spatialProfile_properties W
  have hweight (y : Space) : spatialWeight W y ≤ P := by
    rw [← hprof.2.2.2.2 y]
    exact (hprof.2.2.1 (by simp) (norm_nonneg y) (norm_nonneg y)).trans (le_abs_self _)
  have hρP (y : Space) : |ρ y| ≤ M * P :=
    (hρ.envelope y).trans (mul_le_mul_of_nonneg_left (hweight y) hρ.mass_nonneg)
  have hG0 : 0 ≤ H := hHolder.1
  have hdif (z : Space) : |ρ (x-z) - ρ x| ≤ H * ‖z‖ ^ β := by
    simpa only [sub_sub_cancel_left, norm_neg] using hHolder.2 (x-z) x
  have hmD : Measurable F03Kernel.coulombDerivative := by
    have hk : Continuous (fun z : Space => InnerProductSpace.rankOne ℝ z z) := by
      simp_rw [InnerProductSpace.rankOne_def]
      exact (ContinuousLinearMap.smulRightL ℝ Space Space).continuous₂.comp₂
        (innerSL ℝ).continuous continuous_id
    unfold F03Kernel.coulombDerivative
    exact ((measurable_norm.pow_const 3).inv.smul measurable_const).sub
      ((measurable_const.mul (measurable_norm.pow_const 5).inv).smul hk.measurable)
  let b : Space → ℝ := fun z => (Set.Icc 0 ε).indicator (fun t : ℝ => t ^ (β-1)) ‖z‖ / ‖z‖ ^ 2
  let m : Space → ℝ := fun z => (Set.Icc ε 1).indicator (fun t : ℝ => t⁻¹) ‖z‖ / ‖z‖ ^ 2
  let w : Space → ℝ := fun z => spatialWeight W (x-z) / ‖z‖ ^ 2
  have hb := hball ε hε
  have hm := hmid ε hε hε1
  have hw : Integrable w := by
    simpa only [sub_sub_cancel] using (spatialWeight_coulomb_majorant W x).1.comp_sub_left x
  have hwi : (∫ z, w z) ≤ B := by
    have he : (∫ z, w z) = ∫ y : Space, spatialWeight W y / ‖x-y‖ ^ 2 := by
      simpa only [sub_sub_cancel] using integral_sub_left_eq_self
        (fun y : Space => spatialWeight W y / ‖x-y‖ ^ 2) volume x
    rw [he]
    exact (spatialWeight_coulomb_majorant W x).2.trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  have hb0 (z : Space) : 0 ≤ b z := by
    apply div_nonneg _ (sq_nonneg _)
    exact Set.indicator_nonneg (fun t ht => Real.rpow_nonneg ht.1 _) _
  have hm0 (z : Space) : 0 ≤ m z := by
    apply div_nonneg _ (sq_nonneg _)
    apply Set.indicator_nonneg
    intro r hr
    exact inv_nonneg.mpr (hε.le.trans hr.1)
  have hw0 (z : Space) : 0 ≤ w z := by
    apply div_nonneg _ (sq_nonneg _)
    rw [← hprof.2.2.2.2]
    exact hprof.2.1 _ (norm_nonneg _)
  let T : Set Space := {z | ε ≤ ‖z‖}
  let A : ℝ → Set Space := fun δ => {z | δ < ‖z‖ ∧ ‖z‖ < ε}
  have hT : MeasurableSet T := (isClosed_le continuous_const continuous_norm).measurableSet
  have hnear (δ : ℝ) (hδ : 0 < δ) :
      ‖∫ z in A δ, (ρ (x-z)-ρ x) • F03Kernel.coulombDerivative z‖ ≤
        16 * Real.pi / β * H * ε ^ β := by
    have hd (z : Space) (hz : z ∈ A δ) :
        ‖(ρ (x-z)-ρ x) • F03Kernel.coulombDerivative z‖ ≤ (4 * H) * b z := by
      have hp : 0 < ‖z‖ := hδ.trans hz.1
      have hmem : ‖z‖ ∈ Set.Icc 0 ε := ⟨(norm_nonneg _), hz.2.le⟩
      rw [norm_smul, Real.norm_eq_abs]
      calc
        _ ≤ (H * ‖z‖ ^ β) * (4 * (‖z‖ ^ 3)⁻¹) :=
          mul_le_mul (hdif z) (F03Kernel.norm_coulombDerivative_le z (norm_pos_iff.mp hp))
            (norm_nonneg _) (mul_nonneg hG0 (Real.rpow_nonneg (norm_nonneg _) β))
        _ = _ := by
          dsimp [b]
          rw [Set.indicator_of_mem hmem]
          rw [Real.rpow_sub hp, Real.rpow_one]
          field_simp
    have hi : IntegrableOn (fun z => (4 * H) * b z) (A δ) := (hb.1.const_mul (4 * H)).integrableOn
    have hi0 : Integrable (fun z => (4 * H) * b z) := hb.1.const_mul _
    have hnn : ∀ z, 0 ≤ (4 * H) * b z := fun z => mul_nonneg (by positivity) (hb0 z)
    calc
      _ ≤ ∫ z in A δ, (4 * H) * b z := norm_integral_le_of_norm_le hi
        (by filter_upwards [ae_restrict_mem (show MeasurableSet (A δ) from
          (isOpen_lt continuous_const continuous_norm).measurableSet.inter
            (isOpen_lt continuous_norm continuous_const).measurableSet)] with z hz; exact hd z hz)
      _ ≤ ∫ z, (4 * H) * b z := integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall hnn) hi0
      _ = _ := by rw [integral_const_mul, hb.2]; ring
  let Tail : Space → ℝ := fun z => (4 * M * P) * m z + (4 * M) * w z
  have hHi : Integrable Tail := (hm.1.const_mul (4*M*P)).add (hw.const_mul (4*M))
  have hH0 (z : Space) : 0 ≤ Tail z := add_nonneg
    (mul_nonneg (by positivity) (hm0 z)) (mul_nonneg (by positivity) (hw0 z))
  have htail : ‖∫ z in T, ρ (x-z) • F03Kernel.coulombDerivative z‖ ≤
      16 * Real.pi * M * P * |Real.log ε| + 4 * M * B := by
    have hd (z : Space) (hz : z ∈ T) :
        ‖ρ (x-z) • F03Kernel.coulombDerivative z‖ ≤ Tail z := by
      have hp : 0 < ‖z‖ := hε.trans_le hz
      rw [norm_smul, Real.norm_eq_abs]
      by_cases hz1 : ‖z‖ ≤ 1
      · have hmem : ‖z‖ ∈ Set.Icc ε 1 := ⟨hz, hz1⟩
        have he : (M*P) * (4 * (‖z‖ ^ 3)⁻¹) = (4*M*P) * m z := by
          dsimp [m]
          rw [Set.indicator_of_mem hmem]
          field_simp
        apply (mul_le_mul (hρP _) (F03Kernel.norm_coulombDerivative_le z (norm_pos_iff.mp hp))
          (norm_nonneg _) (mul_nonneg hρ.mass_nonneg hP)).trans
        rw [he]
        exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hw0 z))
      · have hn1 : 1 ≤ ‖z‖ := (lt_of_not_ge hz1).le
        have hwz : 0 ≤ spatialWeight W (x-z) := by
          rw [← hprof.2.2.2.2]
          exact hprof.2.1 _ (norm_nonneg _)
        have hdiv : 4 * (‖z‖ ^ 3)⁻¹ ≤ 4 / ‖z‖ ^ 2 := by
          rw [← div_eq_mul_inv]
          apply div_le_div_of_nonneg_left (by norm_num) (pow_pos hp 2)
          nlinarith [mul_le_mul_of_nonneg_right hn1 (sq_nonneg ‖z‖)]
        calc
          _ ≤ (M * spatialWeight W (x-z)) * (4 / ‖z‖ ^ 2) :=
            mul_le_mul (hρ.envelope _) ((F03Kernel.norm_coulombDerivative_le z (norm_pos_iff.mp hp)).trans hdiv)
              (norm_nonneg _) (mul_nonneg hρ.mass_nonneg hwz)
          _ = (4*M) * w z := by dsimp [w]; ring
          _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (by positivity) (hm0 z))
    calc
      _ ≤ ∫ z in T, Tail z := norm_integral_le_of_norm_le hHi.integrableOn
        (by filter_upwards [ae_restrict_mem hT] with z hz; exact hd z hz)
      _ ≤ ∫ z, Tail z := integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall hH0) hHi
      _ = (4*M*P) * (4*Real.pi*|Real.log ε|) + (4*M) * (∫ z, w z) := by
        rw [integral_add (hm.1.const_mul (4*M*P)) (hw.const_mul (4*M)),
          integral_const_mul, integral_const_mul, hm.2]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hwi (show 0 ≤ 4*M by positivity)]
  have hlocal : ‖localTerm ρ x‖ ≤ (4 * Real.pi / 3) * M * P := by
    calc
      _ = (4 * Real.pi / 3) * |ρ x| := by
        rw [localTerm, norm_smul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (show 0 ≤ 4 * Real.pi / 3 by positivity)]
        simp
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (hρP x) (show 0 ≤ 4 * Real.pi / 3 by positivity)]
  have hpv := field_principal_value W M ρ hρ
  have htr (δ : ℝ) (hδ : 0 < δ) (hδε : δ < ε) :
      ‖truncatedGradient ρ δ x + localTerm ρ x‖ ≤
        16 * Real.pi / β * H * ε ^ β +
        16 * Real.pi * M * P * |Real.log ε| + 4 * M * B + (4 * Real.pi / 3) * M * P := by
    have hcan := kernel_annulus_cancellation δ ε hδ hδε
    have hA : MeasurableSet (A δ) := (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
    have hraw : IntegrableOn (fun z => ρ (x-z) • F03Kernel.coulombDerivative z) (A δ) :=
      (hpv.2.1 x δ hδ).mono_set (fun _ h => h.1)
    have hTi : IntegrableOn (fun z => ρ (x-z) • F03Kernel.coulombDerivative z) T :=
      (hpv.2.1 x δ hδ).mono_set (fun _ h => lt_of_lt_of_le hδε h)
    have hdiff : IntegrableOn (fun z => (ρ (x-z)-ρ x) • F03Kernel.coulombDerivative z) (A δ) := by
      apply (hraw.sub (hcan.1.smul (ρ x))).congr
      filter_upwards [] with z
      apply ContinuousLinearMap.ext
      intro v
      change ρ (x-z) • (F03Kernel.coulombDerivative z v) - ρ x • (F03Kernel.coulombDerivative z v) =
        (ρ (x-z)-ρ x) • (F03Kernel.coulombDerivative z v)
      module
    have heA : (∫ z in A δ, ρ (x-z) • F03Kernel.coulombDerivative z) =
        ∫ z in A δ, (ρ (x-z)-ρ x) • F03Kernel.coulombDerivative z := by
      have he : (fun z : Space => ρ (x-z) • F03Kernel.coulombDerivative z) =
          fun z => (ρ (x-z)-ρ x) • F03Kernel.coulombDerivative z + ρ x • F03Kernel.coulombDerivative z := by
        funext z
        apply ContinuousLinearMap.ext
        intro v
        change ρ (x-z) • (F03Kernel.coulombDerivative z v) =
          (ρ (x-z)-ρ x) • (F03Kernel.coulombDerivative z v) + ρ x • (F03Kernel.coulombDerivative z v)
        module
      rw [he, integral_add (f := fun z => (ρ (x-z)-ρ x) • F03Kernel.coulombDerivative z)
        (g := fun z => ρ x • F03Kernel.coulombDerivative z) hdiff (hcan.1.smul (ρ x)), integral_smul, hcan.2]
      simp
    have heS : {z : Space | δ < ‖z‖} = A δ ∪ T := by
      ext z
      constructor
      · intro hz
        by_cases h : ‖z‖ < ε
        · exact Or.inl ⟨hz,h⟩
        · exact Or.inr (le_of_not_gt h)
      · rintro (h | h)
        · exact h.1
        · exact hδε.trans_le h
    have hdis : Disjoint (A δ) T := Set.disjoint_left.mpr (fun z hA hT => not_lt_of_ge hT hA.2)
    have hetr : truncatedGradient ρ δ x =
        (∫ z in A δ, (ρ (x-z)-ρ x) • F03Kernel.coulombDerivative z) +
        (∫ z in T, ρ (x-z) • F03Kernel.coulombDerivative z) := by
      rw [truncatedGradient, heS, setIntegral_union hdis hT hraw hTi, heA]
    rw [hetr]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (hnear δ hδ) htail)) hlocal) |>.trans_eq (by ring)
  have hlim := (hpv.2.2 x).norm
  have hbound : ‖fderiv ℝ (field ρ) x‖ ≤
      16 * Real.pi / β * H * ε ^ β +
      16 * Real.pi * M * P * |Real.log ε| + 4 * M * B + (4 * Real.pi / 3) * M * P := by
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds] with δ hδ hδε
    exact htr δ hδ hδε
  have hC1 : 16 * Real.pi / β ≤ C := by dsimp [C]; nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le hP, hdiv0]
  have hC2 : 16 * Real.pi * P ≤ C := by dsimp [C]; nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le hP, hdiv0]
  have hC3 : 4 * B + (4 * Real.pi / 3) * P ≤ C := by dsimp [C]; nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le hP, hdiv0]
  apply hbound.trans
  nlinarith [mul_le_mul_of_nonneg_right hC1 (mul_nonneg hG0 (Real.rpow_nonneg hε.le β)),
    mul_le_mul_of_nonneg_right hC2 (mul_nonneg hρ.mass_nonneg (abs_nonneg (Real.log ε))),
    mul_le_mul_of_nonneg_right hC3 hρ.mass_nonneg]

end HFM.F03Field
