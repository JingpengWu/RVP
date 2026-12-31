import HFM.Revised.Continuation.ValueClass
noncomputable section
open HFM HFM.Evolution HFM.RevisedReplay MeasureTheory Filter
namespace HFM.RevisedReplay.Prop48Scratch
theorem initial_truncated_density_uniform
    (W : Weights) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : ValueInitial W f₀) (Z : Characteristics .relativistic T f₀ f) :
    ∃ D : ℝ,0 ≤ D ∧ ∀ N : ℝ,∀ x : Space,
      densityEN (truncated Z N) 0 x ≤ ENNReal.ofReal D := by
  obtain ⟨C,hC,hdata⟩ := h₀.2.2
  have hsp : ∀ x,spatialWeight W x ≤ 1 := by
    intro x
    have hb : 1 ≤ bracket x := by
      unfold bracket
      have hh := Real.sq_sqrt (show 0 ≤ 1+‖x‖^2 by positivity)
      nlinarith [sq_nonneg ‖x‖,Real.sqrt_nonneg (1+‖x‖^2)]
    have hl : 1 ≤ logWeight (bracket x) := by
      unfold logWeight
      linarith [Real.log_nonneg hb]
    apply mul_le_one₀
    · exact Real.rpow_le_one_of_one_le_of_nonpos hb (by linarith [W.a_gt])
    · exact Real.rpow_nonneg (by linarith) _
    · exact Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr W.sigma_nonneg)
  have hpoint : ∀ z,f₀ z ≤ C*momentumWeight W z.2 := by
    intro z
    apply ((le_abs_self _).trans (hdata z)).trans
    have hm : 0 ≤ momentumWeight W z.2 := by unfold momentumWeight gamma bracket; positivity
    nlinarith [mul_le_mul_of_nonneg_right (hsp z.1) (mul_nonneg hC hm)]
  let D := C*(∫ p : Space,momentumWeight W p)
  have hD : 0 ≤ D := mul_nonneg hC (integral_nonneg (fun p => by unfold momentumWeight gamma bracket; positivity))
  refine ⟨D,hD,?_⟩
  intro N x
  have hi := (momentumWeight_integrable W).const_mul C
  have hbound : ∀ p : Space,truncated Z N 0 (x,p) ≤ C*momentumWeight W p := by
    intro p
    have hinv : (Z.flow 0).symm (x,p) = (x,p) := by
      simpa only [Z.initial] using (Z.flow 0).apply_symm_apply (x,p)
    unfold truncated population
    rw [hinv]
    exact (Set.indicator_le_self' (fun q _ => h₀.2.1 q) _).trans (hpoint (x,p))
  unfold densityEN HFM.Static.ρ HFM.Static.mom HFM.Static.nn
  simp only [one_mul]
  calc
    _ ≤ ∫⁻ p : Space,ENNReal.ofReal (C*momentumWeight W p) :=
      lintegral_mono (fun p => ENNReal.ofReal_le_ofReal (hbound p))
    _ = ENNReal.ofReal D := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall (fun p => by unfold momentumWeight gamma bracket; positivity)),integral_const_mul]


end HFM.RevisedReplay.Prop48Scratch
