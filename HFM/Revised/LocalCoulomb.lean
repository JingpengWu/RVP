import HFM.Revised.Open
import HFM.Revised.CoulombPotential
noncomputable section
open MeasureTheory
namespace HFM.Revised
/-- Uniform density and absolute Coulomb bounds on finite slabs. -/
theorem density_absolute_coulomb_bound_local (W : Exponents) (d : Dynamics)
    (f₀ : Phase → ℝ) (f : Distribution)
    (U : ℝ) (hf : LocalClassicalOpen W d f₀ U f) (T : ℝ) (hT : 0 ≤ T) (hTU : T < U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 T, ∀ x : Space,
      |density f t x| ≤ C ∧
      (∫ y : Space, ‖density f t y • coulomb (x-y)‖) ≤ C := by
  obtain ⟨M,hM,he⟩ := hf.weighted_bound T ⟨hT,hTU⟩
  obtain ⟨C₀,hC₀,hmajor⟩ := HFM.F05.transported_density_majorant W.legacy T hT
  let A : Weights := ⟨HFM.F05.densityExponent W.legacy, W.b, 0,
    by unfold HFM.F05.densityExponent; change 1 < (1 + min W.a 3) / 2; have := W.a_gt; exact by linarith [lt_min W.a_gt (show (1:ℝ)<3 by norm_num)],
    W.b_gt, le_refl 0⟩
  let K := |4 * Real.pi * ∫ r in Set.Ici (0:ℝ), spatialProfile A r|
  refine ⟨C₀*M*(1+K), by dsimp [K]; positivity, ?_⟩
  intro t ht x
  let τ : ℝ := match d with | .relativistic => 0 | .nonrelativistic => t
  have hτ : τ ∈ Set.Icc 0 T := by cases d <;> simp [τ, ht, hT]
  have hen (z : Phase) : |f t z| ≤ M * HFM.transportedWeight W.legacy d τ z := by
    have h := he t ht z
    cases d <;> simpa [solutionWeight, HFM.transportedWeight, HFM.spatialWeight,
      HFM.momentumWeight, Exponents.legacy, spatialWeight, momentumWeight, τ, velocity] using h
  have hm : Measurable (f t) := by
    have hc := hf.c1.continuousOn.comp_continuous
      (show Continuous (fun z : Phase => (t,z)) by fun_prop)
      (fun z => ⟨ht.1,ht.2.trans_lt hTU⟩)
    exact hc.measurable
  have hd (y : Space) : |density f t y| ≤ C₀*M*HFM.spatialWeight A y := by
    simpa [HFM.spatialWeight,A,density] using (hmajor d τ hτ (f t) M hm hM hen y).2
  have hrad := spatial_majorant A x
  have hn (y : Space) : ‖density f t y • coulomb (x-y)‖ ≤
      (C₀*M)*(HFM.spatialWeight A y / ‖x-y‖^2) := by
    rw [norm_smul, Real.norm_eq_abs, HFM.F03Kernel.norm_coulomb]
    exact (mul_le_mul_of_nonneg_right (hd y) (by positivity)).trans_eq (by ring)
  have hi := (hf.field_integrable t ⟨ht.1,ht.2.trans_lt hTU⟩ x).norm
  have hb : (∫ y : Space, ‖density f t y • coulomb (x-y)‖) ≤ C₀*M*K := by
    calc
      _ ≤ ∫ y : Space, (C₀*M)*(HFM.spatialWeight A y / ‖x-y‖^2) :=
        integral_mono hi (hrad.1.const_mul _) hn
      _ = (C₀*M)*∫ y : Space, HFM.spatialWeight A y / ‖x-y‖^2 := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hrad.2.trans (le_abs_self _)) (by positivity)
  have hw : HFM.spatialWeight A x ≤ 1 := by
    simp only [HFM.spatialWeight, A, neg_zero, Real.rpow_zero, mul_one]
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · unfold bracket
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith [sq_nonneg ‖x‖]
    · linarith [A.a_gt]
  constructor
  · exact (hd x).trans (by dsimp [K]; nlinarith [mul_nonneg hC₀.le hM, abs_nonneg (4 * Real.pi * ∫ r in Set.Ici (0:ℝ), spatialProfile A r)])
  · dsimp [K] at hb ⊢
    nlinarith [mul_nonneg hC₀.le hM]



end HFM.Revised
