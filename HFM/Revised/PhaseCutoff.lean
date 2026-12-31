import HFM.Revised.CutoffSolution
import HFM.Framework.Main
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
open MeasureTheory
open HFM.Evolution HFM.Evolution.Remaining
namespace HFM.Revised

/-- Fixed-scale phase bumps, dilated to an exhausting family. -/
structure PhaseCutoffFamily where
  cutoff : ℕ → Phase → ℝ
  smooth : ∀ n, ContDiff ℝ 1 (cutoff n)
  compact : ∀ n, HasCompactSupport (cutoff n)
  nonneg : ∀ n z, 0 ≤ cutoff n z
  le_one : ∀ n z, cutoff n z ≤ 1
  one_on_ball : ∀ (n : ℕ) z, ‖z‖ ≤ (n : ℝ) + 1 → cutoff n z = 1
  support_radius : ∀ (n : ℕ) z, 2 * ((n : ℝ) + 1) ≤ ‖z‖ → cutoff n z = 0
  gradient_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n z, ‖fderiv ℝ (cutoff n) z‖ ≤ C

theorem phaseCutoffFamily_exists : Nonempty PhaseCutoffFamily := by
  classical
  let b : ContDiffBump (0 : Phase) := ⟨1,2,by norm_num,by norm_num⟩
  have hc : ContDiff ℝ 1 (b : Phase → ℝ) := b.contDiff
  obtain ⟨C,hC⟩ := (hc.continuous_fderiv (𝕜 := ℝ) (by norm_num)).norm.bddAbove_range_of_hasCompactSupport (b.hasCompactSupport.fderiv (𝕜 := ℝ)).norm
  let k (n : ℕ) : ℝ := ((n : ℝ)+1)⁻¹
  have hk (n : ℕ) : 0 < k n := by dsimp [k]; positivity
  have hk1 (n : ℕ) : k n ≤ 1 := by dsimp [k]; exact inv_le_one_of_one_le₀ (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  refine ⟨⟨(fun n z => b (k n • z)), ?_, ?_, ?_, ?_, ?_, ?_, ⟨max C 0, le_max_right _ _, ?_⟩⟩⟩
  · intro n
    exact hc.comp ((contDiff_id : ContDiff ℝ 1 (id : Phase → Phase)).const_smul (k n))
  · intro n
    exact b.hasCompactSupport.comp_homeomorph (Homeomorph.smul (Units.mk0 (k n) (hk n).ne'))
  · intro n z
    exact b.nonneg
  · intro n z
    exact b.le_one
  · intro n z hz
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (hk n)]
    change k n * ‖z‖ ≤ 1
    exact (mul_le_mul_of_nonneg_left hz (hk n).le).trans_eq (by dsimp [k]; field_simp)
  · intro n z hz
    apply b.zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (hk n)]
    change 2 ≤ k n * ‖z‖
    apply (le_mul_inv_iff₀ (show 0 < (n:ℝ)+1 by positivity)).2 at hz
    simpa [k,mul_comm] using hz
  · intro n z
    have hd := (hc.differentiable (by norm_num) (k n • z)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).const_smul (k n))
    change ‖fderiv ℝ ((b : Phase → ℝ) ∘ (fun z : Phase => k n • z)) z‖ ≤ _
    rw [hd.fderiv]
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    have hh : ‖fderiv ℝ (b : Phase → ℝ) (k n • z)‖ ≤ max C 0 := (hC (Set.mem_range_self _)).trans (le_max_left _ _)
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (hk n),
      ContinuousLinearMap.norm_id, mul_one]
    exact (mul_le_mul_of_nonneg_right hh (hk n).le).trans (mul_le_of_le_one_right (le_max_right _ _) (hk1 n))


end HFM.Revised
