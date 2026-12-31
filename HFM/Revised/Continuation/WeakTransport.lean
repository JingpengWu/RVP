import HFM.Revised.Continuation.ValueClass
import HFM.Revised.Continuation.WeightBridge
import HFM.Revised.Continuation.InitialDensity
noncomputable section
open HFM HFM.Evolution MeasureTheory
namespace HFM.RevisedReplay.WeakTransport
theorem initial_datum_bounded_value (W : Weights) (f₀ : Phase → ℝ) (h₀ : ValueInitial W f₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z, |f₀ z| ≤ B := by
  obtain ⟨B,hB,hinit⟩ := h₀.2.2
  have hbr (x : Space) : 1 ≤ bracket x := by
    have hh := Real.sq_sqrt (show 0 ≤ 1+‖x‖^2 by positivity)
    have hp := Real.sqrt_nonneg (1+‖x‖^2)
    unfold bracket
    nlinarith [sq_nonneg ‖x‖]
  have hw (x : Space) : 0 ≤ spatialWeight W x ∧ spatialWeight W x ≤ 1 := by
    have hl : 1 ≤ logWeight (bracket x) := by unfold logWeight; linarith [Real.log_nonneg (hbr x)]
    have hx := Real.rpow_le_one_of_one_le_of_nonpos (hbr x) (show -W.a ≤ 0 by linarith [W.a_gt])
    have hl' := Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr W.sigma_nonneg)
    have hn : 0 ≤ bracket x ^ (-W.a) := Real.rpow_nonneg (by linarith [hbr x]) _
    have hn' : 0 ≤ logWeight (bracket x) ^ (-W.sigma) := Real.rpow_nonneg (by linarith) _
    exact ⟨mul_nonneg hn hn',by unfold spatialWeight; nlinarith [mul_le_mul hx hl' hn' (by norm_num : (0 : ℝ) ≤ 1)]⟩
  have hp (p : Space) : 0 ≤ momentumWeight W p ∧ momentumWeight W p ≤ 1 := by
    exact ⟨Real.rpow_nonneg (by unfold gamma; linarith [hbr p]) _,
      Real.rpow_le_one_of_one_le_of_nonpos (hbr p) (by linarith [W.b_gt])⟩
  refine ⟨B,hB,?_⟩
  intro z
  apply (hinit z).trans
  calc
    B*spatialWeight W z.1*momentumWeight W z.2 ≤ B*spatialWeight W z.1 := by
      nlinarith [mul_le_mul_of_nonneg_left (hp z.2).2 (mul_nonneg hB (hw z.1).1)]
    _ ≤ B := by nlinarith [mul_le_mul_of_nonneg_left (hw z.1).2 hB]

namespace KineticTraceCandidate
theorem initial_datum_bounded_port (W : Weights) (f₀ : Phase → ℝ) (h₀ : ValueInitial W f₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z, |f₀ z| ≤ B := initial_datum_bounded_value W f₀ h₀
end KineticTraceCandidate
namespace Lemma44Momentum
theorem initial_datum_bounded_port (W : Weights) (f₀ : Phase → ℝ) (h₀ : ValueInitial W f₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z, |f₀ z| ≤ B := initial_datum_bounded_value W f₀ h₀
end Lemma44Momentum
end HFM.RevisedReplay.WeakTransport
