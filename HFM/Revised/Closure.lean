import HFM.Framework.OsgoodInterface
import Mathlib
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace HFM.Revised
theorem integral_exp_closure (S A L K : ℝ) (hS : 0 ≤ S)
    (hA : 1 ≤ A) (hL : 0 ≤ L) (hK : 0 ≤ K) (b : ℝ → ℝ)
    (hint : IntegrableOn b (Set.Icc 0 S))
    (hbn : ∀ t ∈ Set.Icc 0 S, 0 ≤ b t)
    (hbupper : ∀ t ∈ Set.Icc 0 S,
      b t ≤ K * (1 + Real.log (A * Real.exp (L*(t+∫ u in (0:ℝ)..t,b u))))) :
    let D := fun t : ℝ => A * Real.exp (L*(t+∫ u in (0:ℝ)..t,b u))
    (∀ R ∈ Set.Icc 0 S, AbsolutelyContinuousOnInterval D 0 R) ∧
    (∀ᵐ t ∂volume.restrict (Set.Ioo 0 S),
      deriv D t ≤ L*(1+K)*D t*(1+Real.log (D t))) := by
  classical
  let I := fun t : ℝ => ∫ u in (0:ℝ)..t,b u
  let D := fun t : ℝ => A * Real.exp (L*(t+I t))
  change (∀ R ∈ Set.Icc 0 S, AbsolutelyContinuousOnInterval D 0 R) ∧ _
  have expAC {a c : ℝ} {Y : ℝ → ℝ} (hY : AbsolutelyContinuousOnInterval Y a c) :
      AbsolutelyContinuousOnInterval (fun x => Real.exp (Y x)) a c := by
    obtain ⟨B, hB⟩ := hY.exists_bound
    let k : NNReal := ⟨Real.exp B, (Real.exp_pos B).le⟩
    have hk : 0 < (k : ℝ) := Real.exp_pos B
    have hlip : LipschitzOnWith k Real.exp (Set.Iic B) := by
      apply Convex.lipschitzOnWith_of_nnnorm_deriv_le (fun x _ => Real.differentiableAt_exp)
        (fun x hx => ?_) (convex_Iic B)
      change |deriv Real.exp x| ≤ Real.exp B
      rw [Real.deriv_exp, abs_of_pos (Real.exp_pos x)]
      exact Real.exp_le_exp.mpr hx
    have hmem (x : ℝ) (hx : x ∈ Set.uIcc a c) : Y x ∈ Set.Iic B :=
      le_trans (le_abs_self _) (by simpa only [Real.norm_eq_abs] using hB x hx)
    rw [absolutelyContinuousOnInterval_iff] at hY ⊢
    intro ε hε
    obtain ⟨δ,hδ,hh⟩ := hY (ε / k) (div_pos hε hk)
    refine ⟨δ,hδ,fun E hE hlen => ?_⟩
    calc
      _ ≤ ∑ i ∈ Finset.range E.1, (k : ℝ) * dist (Y (E.2 i).1) (Y (E.2 i).2) := by
        apply Finset.sum_le_sum
        intro i hi
        exact hlip.dist_le_mul _ (hmem _ (hE.1 i hi).1) _ (hmem _ (hE.1 i hi).2)
      _ = (k : ℝ) * ∑ i ∈ Finset.range E.1, dist (Y (E.2 i).1) (Y (E.2 i).2) := by
        rw [Finset.mul_sum]
      _ < (k : ℝ) * (ε / k) := mul_lt_mul_of_pos_left (hh E hE hlen) hk
      _ = ε := by field_simp

  have hDAC : ∀ R ∈ Set.Icc 0 S, AbsolutelyContinuousOnInterval D 0 R := by
    intro R hR
    have hi : IntervalIntegrable b volume 0 R := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hR.1]
      exact hint.mono_set (fun x hx => ⟨hx.1,hx.2.trans hR.2⟩)
    have hI := hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0)
      (by rw [Set.uIcc_of_le hR.1]; exact ⟨le_rfl,hR.1⟩)
    have hid : AbsolutelyContinuousOnInterval (fun x : ℝ => x) 0 R :=
      contDiff_id.contDiffOn.absolutelyContinuousOnInterval
    exact (expAC ((hid.add hI).const_mul L)).const_mul A
  refine ⟨hDAC,?_⟩
  have hi : IntervalIntegrable b volume 0 S := (intervalIntegrable_iff_integrableOn_Icc_of_le hS).2 hint
  filter_upwards [ae_restrict_of_ae hi.ae_hasDerivAt_integral,
    self_mem_ae_restrict measurableSet_Ioo] with t ht htS
  have hdI : HasDerivAt I (b t) t := ht
    (by rw [Set.uIcc_of_le hS]; exact ⟨htS.1.le,htS.2.le⟩) 0
    (by rw [Set.uIcc_of_le hS]; exact ⟨le_rfl,hS⟩)
  have hd := ((((hasDerivAt_id t).add hdI).const_mul L).exp).const_mul A
  have heq : deriv D t = L * (1+b t) * D t := by
    rw [show deriv D t = _ from hd.deriv]
    dsimp [D]
    ring
  rw [heq]
  have htclosed : t ∈ Set.Icc 0 S := ⟨htS.1.le,htS.2.le⟩
  have hIn : 0 ≤ I t := intervalIntegral.integral_nonneg htS.1.le
    (fun u hu => hbn u ⟨hu.1,hu.2.trans htS.2.le⟩)
  have hDone : 1 ≤ D t := by
    have he : 1 ≤ Real.exp (L*(t+I t)) := Real.one_le_exp_iff.mpr (by nlinarith [htS.1])
    dsimp [D]
    nlinarith
  have hlog : 0 ≤ Real.log (D t) := Real.log_nonneg hDone
  have hDpos : 0 ≤ D t := by linarith
  have hbu : b t ≤ K*(1+Real.log (D t)) := hbupper t htclosed
  have hh := mul_le_mul_of_nonneg_left hbu (mul_nonneg hL hDpos)
  nlinarith [mul_nonneg (mul_nonneg hL hDpos) hlog]

theorem integral_exp_endpoint_bound (S A L K : ℝ) (hS : 0 ≤ S)
    (hA : 1 ≤ A) (hL : 0 ≤ L) (hK : 0 ≤ K) (b : ℝ → ℝ)
    (hint : IntegrableOn b (Set.Icc 0 S))
    (hbn : ∀ t ∈ Set.Icc 0 S, 0 ≤ b t)
    (hbupper : ∀ t ∈ Set.Icc 0 S,
      b t ≤ K * (1 + Real.log (A * Real.exp (L*(t+∫ u in (0:ℝ)..t,b u))))) :
    ∀ t ∈ Set.Icc 0 S,
      A * Real.exp (L*(t+∫ u in (0:ℝ)..t,b u)) ≤
        Real.exp ((1+Real.log A)*Real.exp (L*(1+K)*S)-1) := by
  let D := fun t : ℝ => A * Real.exp (L*(t+∫ u in (0:ℝ)..t,b u))
  obtain ⟨hAC,hd⟩ := integral_exp_closure S A L K hS hA hL hK b hint hbn hbupper
  have hDone (t : ℝ) (ht : t ∈ Set.Icc 0 S) : 1 ≤ D t := by
    have hi : 0 ≤ ∫ u in (0:ℝ)..t,b u := intervalIntegral.integral_nonneg ht.1
      (fun u hu => hbn u ⟨hu.1,hu.2.trans ht.2⟩)
    have he : 1 ≤ Real.exp (L*(t+∫ u in (0:ℝ)..t,b u)) :=
      Real.one_le_exp_iff.mpr (mul_nonneg hL (add_nonneg ht.1 hi))
    dsimp [D]
    nlinarith
  have hinit : D 0 ≤ A := by simp [D]
  have hg : ∀ᵐ t ∂volume.restrict (Set.Ico 0 S),
      deriv D t ≤ L*(1+K)*D t*(1+Real.log (D t)) := by
    rw [← restrict_Ioo_eq_restrict_Ico]
    exact hd
  have hp := (HFM.F06.locallyAC_log_osgood_bound S (L*(1+K)) A hS
    (mul_nonneg hL (by linarith)) hA D
    (fun t ht => hAC t ⟨ht.1,ht.2.le⟩)
    (fun t ht => hDone t ⟨ht.1,ht.2.le⟩) hinit hg).2
  by_cases hSz : S = 0
  · subst S
    intro t ht
    have : t = 0 := le_antisymm ht.2 ht.1
    subst t
    simp only [mul_zero, intervalIntegral.integral_same, add_zero, Real.exp_zero, mul_one]
    rw [show 1+Real.log A-1 = Real.log A by ring, Real.exp_log (by linarith : 0<A)]
  · have hcont : ContinuousOn D (Set.Icc 0 S) := by
      simpa [Set.uIcc_of_le hS] using (hAC S ⟨hS,le_rfl⟩).continuousOn
    intro t ht
    have hcl : t ∈ closure (Set.Ico (0:ℝ) S) := by
      rw [closure_Ico (Ne.symm hSz)]
      exact ht
    exact ContinuousWithinAt.closure_le hcl ((hcont t ht).mono (fun x hx => ⟨hx.1,hx.2.le⟩)) continuousWithinAt_const hp

end HFM.Revised
