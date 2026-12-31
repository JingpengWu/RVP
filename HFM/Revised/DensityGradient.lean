import HFM.Revised.DensityHolder

noncomputable section
open MeasureTheory
namespace HFM.Revised

/-- Equation (2.5) for C¹ phase functions with a uniform spatial derivative
bound. The derivative hypothesis concerns only the map x ↦ g (x,p). -/
theorem density_holder_of_spatial_gradient (b : ℝ) (hb : 3 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Phase → ℝ) (M B : ℝ),
      0 ≤ M → 0 ≤ B → ContDiff ℝ 1 g →
      (∀ x p, |g (x, p)| ≤ M * (gamma p) ^ (-b)) →
      (∀ x p, ‖fderiv ℝ (fun y : Space => g (y, p)) x‖ ≤ B) →
      (∀ x, Integrable (fun p : Space => g (x, p))) ∧
      ∀ x y : Space,
        |(∫ p : Space, g (x, p)) - (∫ p : Space, g (y, p))| ≤
          C * M ^ (3 / b) * (B * ‖x - y‖) ^ (1 - 3 / b) := by
  obtain ⟨C, hC, hmain⟩ := density_holder_estimate b hb
  refine ⟨C, hC, ?_⟩
  intro g M B hM hB hg hm hgrad
  apply hmain g M B hM hB hg.continuous hm
  intro x y p
  have hc : ContDiff ℝ 1 (fun z : Space => g (z,p)) :=
    hg.comp (contDiff_id.prodMk contDiff_const)
  have hh := (convex_univ : Convex ℝ (Set.univ : Set Space)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hc.differentiable (by norm_num) z)
    (fun z _ => hgrad z p) (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using hh

end HFM.Revised

