import HFM.Revised.Increment
import HFM.Revised.Weight
import HFM.Revised.NRValue
import HFM.Revised.RelValue
import HFM.Framework.Main

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Revised
open HFM.Evolution

/-- The common value envelope follows from characteristics and the bounded
energy or momentum increment. No numerical initial derivative bound occurs. -/
theorem uniform_value_envelope_of_increment
    (W : Exponents) (d : Dynamics) (S B Q : ℝ)
    (hS : 0 ≤ S) (hB : 0 ≤ B) (hQ : 0 ≤ Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution),
      HFM.InitialData W.legacy f₀ → S < T →
      (∀ z, |f₀ z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
      LocalClassical W.legacy d f₀ T f →
      ∀ Z : Characteristics d T f₀ f, IncrementBound Z S Q →
      ∀ t ∈ Set.Icc (0 : ℝ) S, ∀ z,
        |f t z| ≤ C * solutionWeight W d t z ∧
        |f t z| ≤ C * transportedWeight W.legacy d t z := by
  obtain ⟨E,hE,he⟩ := solution_weight_transport_equivalence W S hS
  cases d with
  | relativistic =>
    obtain ⟨M,hM,hm⟩ := rel_value W S B Q hS hB hQ
    refine ⟨E*M, mul_nonneg (by linarith) hM, ?_⟩
    intro f₀ T f h₀ hST hb hf Z hinc t ht z
    have h := hm f₀ T f h₀ hST hb hf Z hinc t ht z
    have hw := (he .relativistic t ht z).1
    have hp : 0 ≤ solutionWeight W .relativistic t z := by unfold solutionWeight spatialWeight momentumWeight gamma bracket; positivity
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hE) (mul_nonneg hM hp)]
    · exact (h.trans (mul_le_mul_of_nonneg_left hw hM)).trans_eq (by ring)
  | nonrelativistic =>
    obtain ⟨M,hM,hm⟩ := nr_value W S B Q hS hB hQ
    refine ⟨M,hM,?_⟩
    intro f₀ T f h₀ hST hb hf Z hinc t ht z
    have h := hm f₀ T f h₀ hST hb hf Z hinc t ht z
    exact ⟨by simpa [solutionWeight,transportedWeight,HFM.spatialWeight,HFM.momentumWeight,Exponents.legacy,spatialWeight,momentumWeight,velocity] using h,h⟩


/-- Fixed spatial density decay and the absolute field bound are uniform in
all qualitative density and initial derivative norms of the approximant. -/
theorem uniform_density_field_of_increment
    (W : Exponents) (d : Dynamics) (S B Q : ℝ)
    (hS : 0 ≤ S) (hB : 0 ≤ B) (hQ : 0 ≤ Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution),
      HFM.InitialData W.legacy f₀ → S < T →
      (∀ z, |f₀ z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
      LocalClassical W.legacy d f₀ T f →
      ∀ Z : Characteristics d T f₀ f, IncrementBound Z S Q →
      ∀ t ∈ Set.Icc (0 : ℝ) S, ∀ x,
        |density f t x| ≤ C * bracket x ^ (-F05.densityExponent W.legacy) ∧
        Integrable (fun y : Space => density f t y • coulomb (x-y)) ∧
        ‖electricField f t x‖ ≤ C := by
  obtain ⟨M,hM,he⟩ := uniform_value_envelope_of_increment W d S B Q hS hB hQ
  obtain ⟨C₀,hC₀,hmajor⟩ := HFM.F05.transported_density_majorant W.legacy S hS
  let A : Weights := ⟨HFM.F05.densityExponent W.legacy, W.b, 0,
    by unfold HFM.F05.densityExponent; change 1 < (1 + min W.a 3) / 2; have := W.a_gt; exact by linarith [lt_min W.a_gt (show (1:ℝ)<3 by norm_num)],
    W.b_gt, le_refl 0⟩
  let K := |8 * Real.pi * ∫ r in Set.Ici (0:ℝ), spatialProfile A r|
  refine ⟨C₀*M*(1+K), by dsimp [K]; positivity, ?_⟩
  intro f₀ T f h₀ hST hb hf Z hinc
  intro t ht x
  have htt : t ∈ times T := ⟨ht.1, ht.2.trans_lt hST⟩
  have hen (z : Phase) : |f t z| ≤ M * transportedWeight W.legacy d t z :=
    (he f₀ T f h₀ hST hb hf Z hinc t ht z).2
  have hm : Measurable (f t) := by
    have hc := hf.c1.continuousOn.comp_continuous
      (show Continuous (fun z : Phase => (t,z)) by fun_prop)
      (fun z => htt)
    exact hc.measurable
  have hd (y : Space) : |density f t y| ≤ C₀*M*HFM.spatialWeight A y := by
    simpa [HFM.spatialWeight,A,density] using (hmajor d t ht (f t) M hm hM hen y).2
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
