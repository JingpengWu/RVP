import HFM.Framework.LocalConstructionSupport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
noncomputable section
open MeasureTheory
namespace HFM.Revised
theorem trajectory_integral_bound (q q' : ℝ → Space) (b : ℝ) (hb : 0 ≤ b)
    (hder : ∀ t ∈ Set.Icc 0 b, HasDerivWithinAt q (q' t) (Set.Ici 0) t)
    (A : ℝ → ℝ) (hA : IntervalIntegrable A volume 0 b)
    (hbound : ∀ t ∈ Set.Icc 0 b, ‖q' t‖ ≤ A t) :
    ‖q b-q 0‖ ≤ ∫ t in (0 : ℝ)..b, A t := by
  have hc : ContinuousOn q (Set.Icc 0 b) := fun t ht =>
    (hder t ht).continuousWithinAt.mono (fun _ hu => hu.1)
  have hd (t : ℝ) (ht : t ∈ Set.Ioo 0 b) : HasDerivAt q (q' t) t :=
    (hder t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Ici_mem_nhds ht.1)
  apply norm_sub_le_integral_of_norm_deriv_le_of_le hb hc
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
  · filter_upwards [] with t ht
    rw [(hd t ht).deriv]
    exact hbound t ⟨ht.1.le,ht.2.le⟩
  · exact hA
end HFM.Revised
