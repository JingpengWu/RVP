import HFM.Framework.Static

/-! Section 3, with closed disks, arbitrary directions and separate shell bounds. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Revised.Numbered
open HFM.Static

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def diskMeasure : Measure Plane :=
  (volume.restrict (Metric.ball 0 1)).withDensity
    (fun z => ENNReal.ofReal (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹)

/- Use the two estimates in the original file without making its private
auxiliary definitions part of the public statement. -/
open Lean Elab Term in
elab "diskEstimate " n:ident : term => do
  let name := mkPrivateNameCore `HFM.Framework.Static (`HFM.P01Disk ++ n.getId)
  return mkConst name

theorem lemma_3_1 : ∃ C : ℝ, 0 < C ∧ ∀ u : Plane, ‖u‖ < 1 → ∀ r : ℝ, 0 < r →
    diskMeasure (Metric.closedBall u r) ≤
      ENNReal.ofReal (C * min (r ^ (3/2 : ℝ)) (r^2 / Real.sqrt (1-‖u‖^2))) := by
  obtain ⟨A,hA,ha⟩ := diskEstimate uniform_disk_growth
  obtain ⟨B,hB,hb⟩ := diskEstimate sensitive_disk_growth
  let C := max (A * 2^(3/2 : ℝ)) (B * 4)
  refine ⟨C,by unfold C; positivity,?_⟩
  intro u hu r hr
  have hc : 0 ≤ C := by unfold C; positivity
  have hsub := measure_mono (μ := diskMeasure)
    (Metric.closedBall_subset_ball (x := u) (show r < 2*r by linarith))
  rw [mul_min_of_nonneg _ _ hc, ENNReal.ofReal_min]
  refine le_min (hsub.trans ((ha u _ (by positivity)).trans ?_))
    (hsub.trans ((hb u hu _ (by positivity)).trans ?_))
  · apply ENNReal.ofReal_le_ofReal
    rw [Real.mul_rpow (by norm_num) hr.le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · apply ENNReal.ofReal_le_ofReal
    rw [← mul_div_assoc, mul_pow, ← mul_assoc, show (2:ℝ)^2 = 4 by norm_num]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) (Real.sqrt_nonneg _)

private theorem unit_length (ξ : E) (hξ : ξ ≠ 0) : ‖unit ξ‖ = 1 := by
  simp [unit,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]

def transverse (g : E → ℝ) (ξ u : E) :=
  mom g (fun p => γ p * ‖proj (unit ξ) (v p - u)‖^2)

theorem proposition_3_2 : ∃ C : ℝ, 0 < C ∧ ∀ (g : E → ℝ) (F : ℝ) (ξ u : E),
    BoundedMomentum g F → e g < ⊤ → ξ ≠ 0 → ‖u‖ < 1 →
    ρ g ^ 4 ≤ nn C * nn F * e g ^ (9/4 : ℝ) * transverse g ξ u ^ (3/4 : ℝ) ∧
    ρ g ^ 4 * nn (Real.sqrt (1-‖proj (unit ξ) u‖^2)) ≤
      nn C * nn F * e g ^ 2 * transverse g ξ u ∧
    mom g (fun p => ‖proj (unit ξ) (v p - u)‖^(1/2 : ℝ)) ≤
      nn C * nn F ^ (1/4 : ℝ) * e g ^ (5/16 : ℝ) * transverse g ξ u ^ (7/16 : ℝ) ∧
    ρ g ^ 3 * J g (unit ξ) ≤ nn C * nn F * e g ^ 2 * transverse g ξ u := by
  obtain ⟨C,hC,h⟩ := Static.lemma_3_1
  refine ⟨C,hC,?_⟩
  intro g F ξ u hg he hξ hu
  let n := unit ξ
  have hn : ‖n‖ = 1 := unit_length ξ hξ
  have hp : dot (proj n u) n = 0 := by
    simp [proj,dot,inner_sub_left,real_inner_smul_left,hn]
  have hnorm : ‖proj n u‖ ≤ ‖u‖ := by
    have hh := norm_sub_sq_real u (dot u n • n)
    have hi : inner ℝ u (dot u n • n) = dot u n^2 := by
      simp [dot,real_inner_smul_right,pow_two]
    have hs : ‖dot u n • n‖^2 = dot u n^2 := by
      simp [norm_smul,hn,Real.norm_eq_abs,sq_abs]
    rw [hi,hs] at hh
    unfold proj
    nlinarith [sq_nonneg (dot u n), norm_nonneg u]
  have hsub (p : E) : proj n (v p - u) = proj n (v p) - proj n u := by
    simp only [proj,dot,inner_sub_left,sub_smul]
    abel
  simpa only [transverse,V,halfMoment,← hsub,n] using
    h g F n (proj n u) hg he hn hp (hnorm.trans_lt hu)

private theorem scale_moment (g w : E → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    mom (fun p => a*g p) w = nn a * mom g w := by
  unfold mom nn
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro p
  rw [← ENNReal.ofReal_mul ha, mul_left_comm]

private theorem scale_pair (g h : E → ℝ) (n : E) {a : ℝ} (ha : 0 ≤ a) :
    pairShell g (fun p => a*h p) n = nn a * pairShell g h n := by
  unfold pairShell nn
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro p
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro q
  rw [← ENNReal.ofReal_mul ha]
  congr 1
  ring

theorem lemma_3_3 : ∃ C : ℝ, 0 < C ∧ ∀ (g h : E → ℝ) (F G P Q : ℝ) (ξ : E),
    BoundedMomentum g F → BoundedMomentum h G → 1 ≤ P → P ≤ Q → ξ ≠ 0 →
    (∀ p, g p ≠ 0 → P ≤ γ p ∧ γ p ≤ 2*P) →
    (∀ p, h p ≠ 0 → Q ≤ γ p ∧ γ p ≤ 2*Q) →
    (J g (unit ξ) * ρ h + ρ g * J h (unit ξ))^2 ≤
      nn C * nn F * e h * nn ((P/Q)^2) * pairShell g h (unit ξ) := by
  obtain ⟨C,hC,hbound⟩ := Static.lemma_3_2
  refine ⟨C,hC,?_⟩
  intro g h F G P Q ξ hg hh hP hPQ hξ sg sh
  by_cases hF : 0 < F
  · have hG := (hh.nonneg 0).trans (hh.bound 0)
    let a := F / (G+1)
    have ha : 0 < a := by unfold a; positivity
    have hscaled : BoundedMomentum (fun p => a*h p) F := by
      refine ⟨aemeasurable_const.mul hh.measurable, fun p => mul_nonneg ha.le (hh.nonneg p), ?_⟩
      intro p
      calc
        _ ≤ a * (G+1) := mul_le_mul_of_nonneg_left (by linarith [hh.bound p]) ha.le
        _ = F := div_mul_cancel₀ _ (by positivity)
    have hb := hbound g _ F P Q _ hg hscaled hP hPQ (unit_length ξ hξ) sg
      (fun p hp => sh p (fun he => hp (by simp [he])))
    simp only [ρ,J,e,scale_moment _ _ ha.le,scale_pair _ _ _ ha.le] at hb ⊢
    have hn : nn a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
    apply (ENNReal.mul_le_mul_iff_right (pow_ne_zero 2 hn)
      (ENNReal.pow_ne_top (show nn a ≠ ⊤ from ENNReal.ofReal_ne_top))).mp
    convert hb using 1 <;> ring
  · have hz : g = fun _ => 0 := funext fun p =>
      le_antisymm ((hg.bound p).trans (le_of_not_gt hF)) (hg.nonneg p)
    simp [hz,J,ρ,mom,nn]
end HFM.Revised.Numbered
