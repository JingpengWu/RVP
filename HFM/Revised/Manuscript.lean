import HFM.Revised
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic

/-! Relate the pointwise estimates used in the proof to (1.4)–(1.6). -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Revised

/-- Equation (1.5), with both bounds in C¹_b and the Lebesgue L∞ condition. -/
def ManuscriptData (W : Exponents) (f₀ : Phase → ℝ) : Prop :=
  ContDiff ℝ 1 f₀ ∧ (∀ z, 0 ≤ f₀ z) ∧
  (∃ B : ℝ, ∀ z, |f₀ z| ≤ B ∧ ‖fderiv ℝ f₀ z‖ ≤ B) ∧
  MemLp (fun z : Phase => bracket z.1 ^ W.a * gamma z.2 ^ W.b * f₀ z) ∞ volume

private theorem bracket_ge_one (x : Space) : 1 ≤ bracket x := by
  unfold bracket
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  linarith [sq_nonneg ‖x‖]

/-- The weighted function is continuous, so an essential bound holds everywhere. -/
theorem initialData_iff_manuscriptData (W : Exponents) (f₀ : Phase → ℝ) :
    InitialData W f₀ ↔ ManuscriptData W f₀ := by
  let g (z : Phase) := bracket z.1 ^ W.a * gamma z.2 ^ W.b * f₀ z
  have hc (h : ContDiff ℝ 1 f₀) : Continuous g := by
    have hf := h.continuous
    unfold g gamma bracket
    fun_prop (disch := linarith [W.a_gt, W.b_gt])
  have he (z : Phase) (B : ℝ) : ‖g z‖ ≤ B ↔
      |f₀ z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2 := by
    have hx : 0 < bracket z.1 := by linarith [bracket_ge_one z.1]
    have hp : 0 < gamma z.2 := by unfold gamma; linarith [bracket_ge_one z.2]
    unfold g spatialWeight momentumWeight
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < bracket z.1 ^ W.a * gamma z.2 ^ W.b),
      Real.rpow_neg hx.le, Real.rpow_neg hp.le, mul_assoc B, ← mul_inv, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity), mul_comm |f₀ z|]
  constructor
  · rintro ⟨hc₀, hn, ⟨C,hC,hf⟩, ⟨D,_,hd⟩⟩
    refine ⟨hc₀, hn, ⟨max C D, fun z => ⟨?_, (hd z).trans (le_max_right _ _)⟩⟩,
      memLp_top_of_bound (hc hc₀).aestronglyMeasurable C
        (.of_forall fun z => (he z C).mpr (hf z))⟩
    have hx := Real.rpow_le_one_of_one_le_of_nonpos (bracket_ge_one z.1)
      (show -W.a ≤ 0 by linarith [W.a_gt])
    have hp := Real.rpow_le_one_of_one_le_of_nonpos (bracket_ge_one z.2)
      (show -W.b ≤ 0 by linarith [W.b_gt])
    apply (hf z).trans
    rw [mul_assoc]
    exact (mul_le_of_le_one_right hC (mul_le_one₀ hx
      (Real.rpow_nonneg (by linarith [bracket_ge_one z.2]) _) hp)).trans (le_max_left _ _)
  · rintro ⟨hc₀, hn, ⟨B,hB⟩, hg⟩
    have ha : ∀ᵐ z ∂volume, ‖g z‖ ≤ lpNorm g ∞ volume := ae_le_lpNorm_exponent_top hg
    have hclosed := isClosed_le (hc hc₀).norm (continuous_const (y := lpNorm g ∞ volume))
    have hall (z : Phase) : ‖g z‖ ≤ lpNorm g ∞ volume :=
      hclosed.closure_subset (volume.dense_of_ae ha z)
    exact ⟨hc₀, hn, ⟨_, (norm_nonneg _).trans (hall 0), fun z => (he z _).mp (hall z)⟩,
      ⟨B, (norm_nonneg _).trans (hB 0).2, fun z => (hB z).2⟩⟩

/-- The sum of the two suprema in (1.6), bounded uniformly on a closed slab.
Extended values avoid any boundedness convention for real suprema. -/
theorem GlobalClassical.slab_norm_lt_top {W d f₀ f} (hf : GlobalClassical W d f₀ f)
    (T : ℝ) (hT : 0 ≤ T) :
    (⨆ t ∈ Set.Icc 0 T, (⨆ z, ENNReal.ofReal (|f t z| / solutionWeight W d t z)) +
      (⨆ z, ENNReal.ofReal ‖fderiv ℝ (f t) z‖)) < ⊤ := by
  obtain ⟨C, _, hC⟩ := hf.weighted_bound T hT
  obtain ⟨D, _, hD⟩ := hf.derivative_bound T hT
  apply lt_of_le_of_lt _ (ENNReal.add_lt_top.mpr
    ⟨ENNReal.ofReal_lt_top (r := C), ENNReal.ofReal_lt_top (r := D)⟩)
  refine iSup₂_le fun t ht => add_le_add (iSup_le fun z => ?_)
    (iSup_le fun z => ENNReal.ofReal_le_ofReal (hD t ht z))
  have hw : 0 < solutionWeight W d t z := by
    cases d <;> simp only [solutionWeight, spatialWeight, momentumWeight, gamma, bracket] <;>
      positivity
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hw).mpr (hC t ht z))

end HFM.Revised
