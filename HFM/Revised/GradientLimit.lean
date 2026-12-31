import HFM.Framework.Core
import Mathlib.Analysis.Calculus.MeanValue
noncomputable section
open Filter
open scoped Topology
namespace HFM.Revised
theorem gradient_bound_of_pointwise_limit
    (F : ℕ → Distribution) (g : Distribution) (T C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ n t, t ∈ Set.Icc 0 T → Differentiable ℝ (F n t))
    (hbound : ∀ n t, t ∈ Set.Icc 0 T → ∀ z, ‖fderiv ℝ (F n t) z‖ ≤ C)
    (hlim : ∀ t, t ∈ Set.Icc 0 T → ∀ z, Tendsto (fun n => F n t z) atTop (𝓝 (g t z))) :
    ∀ t, t ∈ Set.Icc 0 T →
      LipschitzWith (⟨C,hC⟩ : NNReal) (g t) ∧ ∀ z, ‖fderiv ℝ (g t) z‖ ≤ C := by
  intro t ht
  have hpoint (x y : Phase) : ‖g t x-g t y‖ ≤ C*‖x-y‖ := by
    have hseq (n : ℕ) : ‖F n t x-F n t y‖ ≤ C*‖x-y‖ :=
      (convex_univ : Convex ℝ (Set.univ : Set Phase)).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => (hF n t ht).differentiableAt)
        (fun z _ => hbound n t ht z) (Set.mem_univ x) (Set.mem_univ y)
    exact le_of_tendsto ((hlim t ht x).sub (hlim t ht y)).norm (Filter.Eventually.of_forall hseq)
  have hl : LipschitzWith (⟨C,hC⟩ : NNReal) (g t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change ‖g t x-g t y‖ ≤ C*‖x-y‖
    exact hpoint x y
  exact ⟨hl,fun z => norm_fderiv_le_of_lipschitz ℝ hl⟩
end HFM.Revised
