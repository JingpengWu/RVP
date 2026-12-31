import HFM.Revised.DensityGradient
import HFM.Revised.LogField
import Mathlib.Tactic
noncomputable section
open MeasureTheory
namespace HFM.Revised
open HFM.F03Field
theorem instantaneous_unweighted_log_bound
    (b : ℝ) (hb : 3 < b) (V : Weights) (M R G : ℝ)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hG : 0 ≤ G) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (g : Phase → ℝ) (D : ℝ),
      1 ≤ D → ContDiff ℝ 1 g →
      (∀ x p, |g (x,p)| ≤ M * gamma p ^ (-b)) →
      (∀ z, ‖fderiv ℝ g z‖ ≤ G*D) →
      DensityControl V R (density (fun _ => g) 0) →
      ∀ x, ‖fderiv ℝ (field (density (fun _ => g) 0)) x‖ ≤ K*(1+Real.log D) := by
  let β : ℝ := 1-3/b
  have hb0 : 0 < b := by linarith
  have hr : 0 < 3/b := div_pos (by norm_num) hb0
  have hr1 : 3/b < 1 := (div_lt_one hb0).2 hb
  have hβ : 0 < β := by dsimp [β]; linarith
  have hβ1 : β < 1 := by dsimp [β]; linarith
  obtain ⟨C,hC,hholder⟩ := density_holder_of_spatial_gradient b hb
  obtain ⟨L,hL,hlog⟩ := field_gradient_holder_log_bound V β R hβ hβ1 hR
  let J : ℝ := C*M^(3/b)*G^β
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hlogJ0 : 0 ≤ Real.log (1+J) := Real.log_nonneg (by linarith)
  refine ⟨L*(1+Real.log (1+J)),mul_nonneg hL.le (by linarith),?_⟩
  intro g D hD hg henv hgrad hρ x
  have hD0 : 0 < D := by linarith
  have hsp (x p : Space) : ‖fderiv ℝ (fun y : Space => g (y,p)) x‖ ≤ G*D := by
    have he : fderiv ℝ (fun y : Space => g (y,p)) x =
      (fderiv ℝ g (x,p)).comp ((ContinuousLinearMap.id ℝ Space).prod 0) := by
      exact ((hg.differentiable (by norm_num) (x,p)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (c := p) x))).fderiv
    rw [he]
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    have hn : ‖((ContinuousLinearMap.id ℝ Space).prod (0 : Space →L[ℝ] Space))‖ ≤ 1 := by
      simp [ContinuousLinearMap.opNorm_prod]
    exact (mul_le_mul (hgrad (x,p)) hn (norm_nonneg _) (mul_nonneg hG hD0.le)).trans_eq (mul_one _)
  have hh := hholder g M (G*D) hM (mul_nonneg hG hD0.le) hg henv hsp
  have hhρ : HolderControl β (J*D^β) (density (fun _ => g) 0) := by
    refine ⟨by positivity,fun x y => ?_⟩
    have hx := hh.2 x y
    dsimp [density]
    convert hx using 1 <;> dsimp [J,β]
    rw [Real.mul_rpow (mul_nonneg hG hD0.le) (norm_nonneg _),
      Real.mul_rpow hG hD0.le]
    ring
  have hpow : D^β ≤ D := by
    calc
      _ ≤ D^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hD hβ1.le
      _ = _ := Real.rpow_one D
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD
  have hlogJ : 0 ≤ Real.log (1+J) := Real.log_nonneg (by linarith)
  have hlogs : Real.log (1+J*D^β) ≤ Real.log (1+J)+Real.log D := by
    have harg : 1+J*D^β ≤ (1+J)*D := by nlinarith [mul_le_mul_of_nonneg_left hpow hJ]
    have ht := Real.log_le_log (by positivity : 0 < 1+J*D^β) harg
    rwa [Real.log_mul (by positivity) (ne_of_gt hD0)] at ht
  exact (hlog _ _ hρ hhρ x).trans (by nlinarith [mul_nonneg hlogJ hlogD])
end HFM.Revised
