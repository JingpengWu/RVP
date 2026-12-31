import HFM.Revised.RelValueUnit
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Revised
open HFM.Evolution
theorem rel_field_unit (W : Exponents) (B : ℝ) (hB : 0 ≤ B) :
 ∃ C : ℝ, 0 ≤ C ∧ ∀ S : ℝ, 0 ≤ S → S ≤ 1 →
 ∀ (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution),
 HFM.InitialData W.legacy f₀ → S < T →
 (∀ z, |f₀ z| ≤ B*spatialWeight W z.1*momentumWeight W z.2) →
 LocalClassical W.legacy .relativistic f₀ T f →
 ∀ Z : Characteristics .relativistic T f₀ f, IncrementBound Z S 1 →
 ∀ t ∈ Set.Icc 0 S, ∀ x,
 |density f t x| ≤ C*bracket x ^ (-F05.densityExponent W.legacy) ∧
 Integrable (fun y : Space => density f t y • coulomb (x-y)) ∧
 ‖electricField f t x‖ ≤ C := by
  obtain ⟨M,hM,he⟩ := rel_value_unit W B 1 hB (by norm_num)
  obtain ⟨C₀,hC₀,hmajor⟩ := HFM.F05.transported_density_majorant W.legacy 0 (le_refl 0)
  let A : Weights := ⟨HFM.F05.densityExponent W.legacy, W.b, 0,
    by unfold HFM.F05.densityExponent; change 1 < (1 + min W.a 3) / 2; have := W.a_gt; exact by linarith [lt_min W.a_gt (show (1:ℝ)<3 by norm_num)],
    W.b_gt, le_refl 0⟩
  let K := |8 * Real.pi * ∫ r in Set.Ici (0:ℝ), spatialProfile A r|
  refine ⟨C₀*M*(1+K), by dsimp [K]; positivity, ?_⟩
  intro S hS hS1 f₀ T f h₀ hST hb hf Z hinc
  intro t ht x
  have htt : t ∈ times T := ⟨ht.1, ht.2.trans_lt hST⟩
  have hen (z : Phase) : |f t z| ≤ M * transportedWeight W.legacy .relativistic 0 z :=
    by
    have hh := he S hS hS1 f₀ T f h₀ hST hb hf Z hinc t ht z
    simpa [solutionWeight,transportedWeight,zero_smul,sub_zero,HFM.spatialWeight,HFM.momentumWeight,Exponents.legacy,spatialWeight,momentumWeight] using hh
  have hm : Measurable (f t) := by
    have hc := hf.c1.continuousOn.comp_continuous
      (show Continuous (fun z : Phase => (t,z)) by fun_prop)
      (fun z => htt)
    exact hc.measurable
  have hd (y : Space) : |density f t y| ≤ C₀*M*HFM.spatialWeight A y := by
    simpa [HFM.spatialWeight,A,density] using (hmajor .relativistic 0 (by simp) (f t) M hm hM hen y).2
  have hrad := HFM.spatialWeight_coulomb_majorant A x
  have hn (y : Space) : ‖density f t y • coulomb (x-y)‖ ≤
      (C₀*M)*(HFM.spatialWeight A y / ‖x-y‖^2) := by
    rw [norm_smul, Real.norm_eq_abs, HFM.F03Kernel.norm_coulomb]
    exact (mul_le_mul_of_nonneg_right (hd y) (by positivity)).trans_eq (by ring)
  have hi := (hf.field_integrable t htt x).norm
  have hb : (∫ y : Space, ‖density f t y • coulomb (x-y)‖) ≤ C₀*M*K := by
    calc
      _ ≤ ∫ y : Space, (C₀*M)*(HFM.spatialWeight A y / ‖x-y‖^2) :=
        integral_mono hi (hrad.1.const_mul _) hn
      _ = (C₀*M)*∫ y : Space, HFM.spatialWeight A y / ‖x-y‖^2 := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hrad.2.trans (le_abs_self _)) (by positivity)
  refine ⟨?_, hf.field_integrable t htt x, ?_⟩
  · have hh := hd x
    simp only [HFM.spatialWeight,A,neg_zero,Real.rpow_zero,mul_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp [K]; nlinarith [mul_nonneg hC₀.le hM,abs_nonneg (8 * Real.pi * ∫ r in Set.Ici (0:ℝ), spatialProfile A r)]) (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
  · have hnrm := norm_integral_le_integral_norm (μ := volume) (fun y : Space => density f t y • coulomb (x-y))
    change ‖∫ y : Space, density f t y • coulomb (x-y)‖ ≤ _
    exact hnrm.trans (hb.trans (by dsimp [K]; nlinarith [mul_nonneg hC₀.le hM]))



end HFM.Revised
