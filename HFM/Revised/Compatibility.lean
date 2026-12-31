import HFM.Revised
import HFM.Framework.LocalConstructionSupport
noncomputable section
namespace HFM.Revised
theorem legacy_initialData_implies_revised (W : Exponents) (f₀ : Phase → ℝ)
    (h₀ : HFM.InitialData W.legacy f₀) : InitialData W f₀ := by
  obtain ⟨hc, hn, C, hC, hbound⟩ := h₀
  have hb (x : Space) : 1 ≤ bracket x :=
    (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith [sq_nonneg ‖x‖])
  have hw (z : Phase) : spatialWeight W z.1 * momentumWeight W z.2 ≤ 1 := by
    have hx : spatialWeight W z.1 ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hb _) (by linarith [W.a_gt])
    have hp : momentumWeight W z.2 ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hb _) (by linarith [W.b_gt])
    have hxp : 0 ≤ spatialWeight W z.1 := Real.rpow_nonneg (by linarith [hb z.1]) _
    nlinarith
  have hv (z : Phase) : firstOrderSize f₀ z ≤ C * spatialWeight W z.1 * momentumWeight W z.2 := by
    simpa [HFM.spatialWeight, HFM.momentumWeight, Exponents.legacy, spatialWeight, momentumWeight] using hbound z
  obtain ⟨K, hK, heq⟩ := HFM.F05.firstOrderSize_operator_equivalent
  refine ⟨hc, hn, ⟨C, hC, ?_⟩, ⟨K*C, mul_nonneg (le_of_lt hK) hC, ?_⟩⟩
  · intro z
    have hs : 0 ≤ ∑ i : Fin 3, |fderiv ℝ f₀ z (basis i, 0)| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    have hp : 0 ≤ ∑ i : Fin 3, |fderiv ℝ f₀ z (0, basis i)| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    have hz := hv z
    unfold firstOrderSize at hz
    linarith
  · intro z
    have hs : firstOrderSize f₀ z ≤ C := (hv z).trans (by nlinarith [hw z])
    have := (heq f₀ hc z).2
    nlinarith [abs_nonneg (f₀ z)]
end HFM.Revised
