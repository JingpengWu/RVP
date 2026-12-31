import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open MeasureTheory
namespace HFM.F06


private lemma logAC {a b : ℝ} {Y : ℝ → ℝ}
    (hAC : AbsolutelyContinuousOnInterval Y a b)
    (hY : ∀ x ∈ Set.uIcc a b, 1 ≤ Y x) :
    AbsolutelyContinuousOnInterval (fun x => Real.log (Y x)) a b := by
  have hl : LipschitzOnWith 1 Real.log (Set.Ici 1) := by
    apply Convex.lipschitzOnWith_of_nnnorm_deriv_le
      (fun x hx => Real.differentiableAt_log (by have := hx; change 1 ≤ x at this; linarith))
      (fun x hx => ?_) (convex_Ici _)
    change 1 ≤ x at hx
    change |deriv Real.log x| ≤ 1
    rw [Real.deriv_log]
    rw [abs_of_nonneg (by positivity)]
    exact (inv_le_one₀ (by linarith : 0 < x)).mpr hx
  rw [absolutelyContinuousOnInterval_iff] at hAC ⊢
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := hAC ε hε
  refine ⟨δ,hδ,fun E hE hlen => ?_⟩
  apply lt_of_le_of_lt _ (h E hE hlen)
  apply Finset.sum_le_sum
  intro i hi
  simpa using hl.dist_le_mul _ (hY _ (hE.1 i hi).1) _ (hY _ (hE.1 i hi).2)

/-- Q08: local AC (not everywhere differentiability) and an a.e. Osgood inequality. -/
theorem locallyAC_log_osgood_bound (H C Y₀ : ℝ) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hY₀ : 1 ≤ Y₀) (Y : ℝ → ℝ)
    (hAC : ∀ S ∈ Set.Ico (0 : ℝ) H, AbsolutelyContinuousOnInterval Y 0 S)
    (hY : ∀ t ∈ Set.Ico (0 : ℝ) H, 1 ≤ Y t)
    (hinit : Y 0 ≤ Y₀)
    (hderiv : ∀ᵐ t ∂(volume.restrict (Set.Ico (0 : ℝ) H)),
      deriv Y t ≤ C * Y t * (1 + Real.log (Y t))) :
    (∀ t ∈ Set.Ico (0 : ℝ) H,
      Y t ≤ Real.exp ((1 + Real.log Y₀) * Real.exp (C * t) - 1)) ∧
    (∀ t ∈ Set.Ico (0 : ℝ) H,
      Y t ≤ Real.exp ((1 + Real.log Y₀) * Real.exp (C * H) - 1)) := by
  have hpoint : ∀ t ∈ Set.Ico (0 : ℝ) H,
      Y t ≤ Real.exp ((1 + Real.log Y₀) * Real.exp (C * t) - 1) := by
    intro t ht
    have hsub : Set.Icc 0 t ⊆ Set.Ico 0 H := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hypos : ∀ s ∈ Set.Icc 0 t, 0 < Y s := fun s hs => lt_of_lt_of_le zero_lt_one (hY s (hsub hs))
    have hac := hAC t ht
    have hlog := logAC hac (by simpa [Set.uIcc_of_le ht.1] using
      (fun s hs => hY s (hsub hs)))
    have hcst : AbsolutelyContinuousOnInterval (fun _ : ℝ => (1 : ℝ)) 0 t :=
      contDiff_const.contDiffOn.absolutelyContinuousOnInterval
    have he : AbsolutelyContinuousOnInterval (fun s : ℝ => Real.exp (-C*s)) 0 t :=
      (by fun_prop : ContDiff ℝ 1 (fun s : ℝ => Real.exp (-C*s))).contDiffOn.absolutelyContinuousOnInterval
    let F : ℝ → ℝ := fun s => Real.exp (-C*s) * (1 + Real.log (Y s))
    have hfac : AbsolutelyContinuousOnInterval F 0 t := he.fun_mul (hcst.add hlog)
    have hd : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t), deriv F s ≤ 0 := by
      filter_upwards [ae_restrict_of_ae hac.ae_differentiableAt,
        ae_restrict_of_ae_restrict_of_subset hsub hderiv,
        self_mem_ae_restrict measurableSet_Icc] with s hs hd hsint
      have hdiff := hs (by simpa [Set.uIcc_of_le ht.1] using hsint)
      have hpy := hypos s hsint
      have hde : HasDerivAt (fun s : ℝ => Real.exp (-C*s))
          (Real.exp (-C*s) * (-C)) s := by
        convert ((hasDerivAt_id s).const_mul (-C)).exp using 1 <;> simp
      have hdlog := hdiff.hasDerivAt.log hpy.ne'
      have hdF := hde.mul (hdlog.const_add 1)
      change deriv ((fun s : ℝ => Real.exp (-C*s)) * (fun s => 1 + Real.log (Y s))) s ≤ 0
      rw [hdF.deriv]
      have hdiv : deriv Y s / Y s ≤ C * (1 + Real.log (Y s)) :=
        (div_le_iff₀ hpy).mpr (by nlinarith [hd])
      have hexp := Real.exp_pos (-C*s)
      change Real.exp (-C*s) * (-C) * (1 + Real.log (Y s)) +
        Real.exp (-C*s) * (deriv Y s / Y s) ≤ 0
      nlinarith [mul_le_mul_of_nonneg_left hdiv hexp.le]
    have hint := intervalIntegral.integral_nonneg_of_ae_restrict ht.1
      (hd.mono fun s hs => neg_nonneg.mpr hs)
    rw [intervalIntegral.integral_neg, hfac.integral_deriv_eq_sub] at hint
    have hF : F t ≤ F 0 := by linarith
    dsimp [F] at hF
    simp only [mul_zero, Real.exp_zero, one_mul] at hF
    have hlog0 : Real.log (Y 0) ≤ Real.log Y₀ :=
      Real.log_le_log (hypos 0 ⟨le_rfl, ht.1⟩) hinit
    have hexpi : Real.exp (C*t) * Real.exp (-C*t) = 1 := by
      rw [← Real.exp_add]; simp
    have hmul := mul_le_mul_of_nonneg_left hF (Real.exp_pos (C*t)).le
    rw [← mul_assoc, hexpi, one_mul] at hmul
    have hv : 1 + Real.log (Y t) ≤ (1 + Real.log Y₀) * Real.exp (C*t) := by
      nlinarith [mul_le_mul_of_nonneg_right hlog0 (Real.exp_pos (C*t)).le]
    calc
      Y t = Real.exp (Real.log (Y t)) := (Real.exp_log (hypos t ⟨ht.1,le_rfl⟩)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  refine ⟨hpoint, ?_⟩
  intro t ht
  apply (hpoint t ht).trans
  apply Real.exp_le_exp.mpr
  have hlog : 0 ≤ 1 + Real.log Y₀ := by
    have := Real.log_nonneg hY₀
    linarith
  have hct : C*t ≤ C*H := mul_le_mul_of_nonneg_left ht.2.le hC
  have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hct) hlog
  linarith

end HFM.F06

#print axioms HFM.F06.locallyAC_log_osgood_bound
