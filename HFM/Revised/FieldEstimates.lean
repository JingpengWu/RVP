import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace HFM.Revised

theorem holder_split_log_bound (A beta H F : ℝ)
    (hA : 0 ≤ A) (hbeta : 0 < beta) (hH : 0 ≤ H)
    (hsplit : ∀ eps : ℝ, 0 < eps → eps ≤ 1 →
      F ≤ A * (eps ^ beta * H + 1 + |Real.log eps|)) :
    F ≤ A * (2 + beta⁻¹ * Real.log (1 + H)) := by
  let L := Real.log (1 + H)
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  let q := -(beta⁻¹ * L)
  have hq : q ≤ 0 := neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr hbeta.le) hL)
  have he := hsplit (Real.exp q) (Real.exp_pos q) (Real.exp_le_one_iff.mpr hq)
  have hqb : q * beta = -L := by dsimp [q]; field_simp
  have hp : (Real.exp q) ^ beta = (1 + H)⁻¹ := by
    rw [← Real.exp_mul, hqb, Real.exp_neg, Real.exp_log (by linarith : 0 < 1 + H)]
  have hsmall : (1 + H)⁻¹ * H ≤ 1 := (inv_mul_le_one₀ (by linarith : 0 < 1 + H)).mpr (by linarith)
  have hlog : |Real.log (Real.exp q)| = beta⁻¹ * L := by
    rw [Real.log_exp, abs_of_nonpos hq]
    simp [q]
  rw [hp, hlog] at he
  exact he.trans (mul_le_mul_of_nonneg_left (by linarith) hA)

end HFM.Revised
