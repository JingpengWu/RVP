import HFM.Revised.Continuation.ValueClass
import HFM.Revised.Open
import HFM.Revised.Weight
noncomputable section
namespace HFM.RevisedReplay
open HFM HFM.Evolution
theorem open_to_value_local (W : HFM.Revised.Exponents) (d : Dynamics)
    (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (hf : HFM.Revised.LocalClassicalOpen W d f₀ T f) :
    ValueLocal W.legacy d f₀ T f := by
  refine ⟨hf.positive_time, hf.c1, hf.nonneg, hf.initial,
    hf.density_integrable, hf.field_integrable, hf.field_differentiable,
    hf.vlasov, ?_, hf.derivative_bound, hf.field_continuous, hf.field_derivative_continuous, hf.field_bounded⟩
  intro S hS
  obtain ⟨B,hB,hv⟩ := hf.weighted_bound S hS
  obtain ⟨K,hK,hw⟩ := HFM.Revised.solution_weight_transport_equivalence W S hS.1
  refine ⟨B*K, mul_nonneg hB (by linarith), ?_⟩
  intro t ht z
  calc
    |f t z| ≤ B * HFM.Revised.solutionWeight W d t z := hv t ht z
    _ ≤ B * (K * transportedWeight W.legacy d t z) :=
      mul_le_mul_of_nonneg_left (hw d t ht z).1 hB
    _ = _ := by ring
theorem revised_to_value_initial (W : HFM.Revised.Exponents) (f₀ : Phase → ℝ)
    (h : HFM.Revised.InitialData W f₀) : ValueInitial W.legacy f₀ := by
  refine ⟨h.1,h.2.1,?_⟩
  obtain ⟨B,hB,hv⟩ := h.2.2.1
  refine ⟨B,hB,?_⟩
  intro z
  simpa [HFM.spatialWeight,HFM.momentumWeight,HFM.Revised.Exponents.legacy,
    HFM.Revised.spatialWeight,HFM.Revised.momentumWeight] using hv z
theorem value_to_open (W : HFM.Revised.Exponents) (d : Dynamics)
    (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (hf : ValueLocal W.legacy d f₀ T f) :
    HFM.Revised.LocalClassicalOpen W d f₀ T f := by
  refine ⟨hf.positive_time,hf.c1,hf.nonneg,hf.initial,hf.density_integrable,
    hf.field_integrable,hf.field_differentiable,hf.vlasov,?_,hf.derivative_bound,
    hf.field_continuous,hf.derivative_continuous,hf.field_bounded⟩
  intro S hS
  obtain ⟨B,hB,hv⟩ := hf.weighted S hS
  obtain ⟨K,hK,hw⟩ := HFM.Revised.solution_weight_transport_equivalence W S hS.1
  refine ⟨B*K,mul_nonneg hB (by linarith),?_⟩
  intro t ht z
  exact (hv t ht z).trans (by nlinarith [(hw d t ht z).2])
end HFM.RevisedReplay
namespace HFM.RevisedReplay
open HFM HFM.Evolution
def exponents (W : Weights) : HFM.Revised.Exponents := ⟨W.a,W.b,W.a_gt,W.b_gt⟩
theorem value_to_polynomial_open (W : Weights) (d : Dynamics)
    (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (hf : ValueLocal W d f₀ T f) :
    HFM.Revised.LocalClassicalOpen (exponents W) d f₀ T f := by
  apply value_to_open (exponents W) d f₀ T f
  refine ⟨hf.positive_time,hf.c1,hf.nonneg,hf.initial,hf.density_integrable,
    hf.field_integrable,hf.field_differentiable,hf.vlasov,?_,hf.derivative_bound,
    hf.field_continuous,hf.derivative_continuous,hf.field_bounded⟩
  intro S hS
  obtain ⟨B,hB,hv⟩ := hf.weighted S hS
  refine ⟨B,hB,?_⟩
  intro t ht z
  apply (hv t ht z).trans
  apply mul_le_mul_of_nonneg_left _ hB
  unfold transportedWeight spatialWeight momentumWeight
  simp only [exponents,HFM.Revised.Exponents.legacy,neg_zero,Real.rpow_zero,mul_one]
  have hb : 1 ≤ bracket (z.1-t • velocity d z.2) := by
    unfold bracket
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg ‖z.1-t • velocity d z.2‖]
  have hl : 1 ≤ logWeight (bracket (z.1-t • velocity d z.2)) := by
    unfold logWeight
    linarith [Real.log_nonneg hb]
  have hh := Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr W.sigma_nonneg)
  have hn : 0 ≤ bracket (z.1-t • velocity d z.2) ^ (-W.a) := Real.rpow_nonneg (by linarith) _
  have hp : 0 ≤ gamma z.2 ^ (-W.b) := by unfold gamma bracket; positivity
  nlinarith [mul_le_mul_of_nonneg_left hh hn]
end HFM.RevisedReplay
