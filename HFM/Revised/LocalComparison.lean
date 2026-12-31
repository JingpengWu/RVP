import HFM.Revised.LocalDistance
import HFM.Revised.Open
import HFM.Revised.IntegralBound
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
noncomputable section
open MeasureTheory
namespace HFM.Revised
theorem running_distance_integral_of_force_local
    (W : Exponents) (d : Dynamics) (f₀ : Phase → ℝ) (f g : Distribution)
    (U T : ℝ) (hT : 0 ≤ T) (hTU : T < U) (hf : LocalClassicalOpen W d f₀ U f)
    (hg : LocalClassicalOpen W d f₀ U g)
    (Z : Evolution.Characteristics d ((T+U)/2) f₀ f)
    (Y : Evolution.Characteristics d ((T+U)/2) f₀ g)
    (C : ℝ) (hC : 0 ≤ C)
    (hforce : ∀ t ∈ Set.Icc 0 T, ∀ z : Phase,
      ‖electricField f t (Z.flow t z).1-electricField g t (Y.flow t z).1‖ ≤
        C*logOsgoodModulus (runningFlowDistance Z Y t)) :
    ∀ t ∈ Set.Icc 0 T,
      runningFlowDistance Z Y t ≤ (1+C)*∫ s in (0 : ℝ)..t,
        logOsgoodModulus (runningFlowDistance Z Y s) := by
  let D := runningFlowDistance Z Y
  let A := fun t => logOsgoodModulus (D t)
  have hn := running_distance_nonneg_local W d f₀ f g U T hT hTU hf hg Z Y
  have hc := running_distance_continuous_local W d f₀ f g U T hT hTU hf hg Z Y
  have he (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      A t = D t + max 0 (-(D t*Real.log (D t))) := by
    dsimp [A,logOsgoodModulus]
    by_cases hz : D t=0
    · simp [hz]
    · rw [if_neg hz,Real.log_inv,mul_add,mul_one,mul_max_of_nonneg _ _ (hn t ht),mul_zero]
      simp only [mul_neg]
      rfl
  have hAc : ContinuousOn A (Set.Icc 0 T) := by
    have hh : Continuous (fun x : ℝ => x + max 0 (-(x*Real.log x))) :=
      continuous_id.add (continuous_const.max Real.continuous_mul_log.neg)
    have hc' := hh.comp_continuousOn hc
    exact hc'.congr (fun t ht => (he t ht))
  have hAn (t : ℝ) (ht : t ∈ Set.Icc 0 T) : 0 ≤ A t := by
    rw [he t ht]
    exact add_nonneg (hn t ht) (le_max_left _ _)
  have hDA (t : ℝ) (ht : t ∈ Set.Icc 0 T) : D t ≤ A t := by
    rw [he t ht]
    exact le_add_of_nonneg_right (le_max_left _ _)
  have hi (s : ℝ) (hs : s ∈ Set.Icc 0 T) : IntervalIntegrable A volume 0 s :=
    (hAc.mono (Set.Icc_subset_Icc (le_refl 0) hs.2)).intervalIntegrable_of_Icc hs.1
  have hp (s : ℝ) (hs : s ∈ Set.Icc 0 T) (z : Phase) :
      ‖(Z.flow s z).2-(Y.flow s z).2‖ ≤ C*∫ r in (0 : ℝ)..s,A r := by
    have hd (u : ℝ) (hu : u ∈ Set.Icc 0 s) :=
      (Z.momentum u ⟨hu.1,by linarith [hu.2,hs.2]⟩ z).sub
       (Y.momentum u ⟨hu.1,by linarith [hu.2,hs.2]⟩ z)
    have hh := trajectory_integral_bound _ _ s hs.1 hd (fun t => C*A t)
      ((hi s hs).const_mul C) (fun u hu => hforce u ⟨hu.1,hu.2.trans hs.2⟩ z)
    simpa [Z.initial,Y.initial,intervalIntegral.integral_const_mul] using hh
  have hx (s : ℝ) (hs : s ∈ Set.Icc 0 T) (z : Phase) :
      ‖(Z.flow s z).1-(Y.flow s z).1‖ ≤ ∫ r in (0 : ℝ)..s,A r := by
    have hd (u : ℝ) (hu : u ∈ Set.Icc 0 s) :=
      (Z.position u ⟨hu.1,by linarith [hu.2,hs.2]⟩ z).sub
       (Y.position u ⟨hu.1,by linarith [hu.2,hs.2]⟩ z)
    have hbound (u : ℝ) (hu : u ∈ Set.Icc 0 s) :
        ‖velocity d (Z.flow u z).2-velocity d (Y.flow u z).2‖ ≤ A u := by
      have hvel := (HFM.F04Velocity.lipschitzWith_velocity d).norm_sub_le (Z.flow u z).2 (Y.flow u z).2
      simp only [NNReal.coe_one,one_mul] at hvel
      have hdist := (running_distance_controls_labels_local W d f₀ f g U T hT hTU hf hg Z Y u
        ⟨hu.1,hu.2.trans hs.2⟩).2 u ⟨hu.1,le_refl u⟩ z
      have hA := hDA u ⟨hu.1,hu.2.trans hs.2⟩
      dsimp [D] at hA
      linarith [norm_nonneg ((Z.flow u z).1-(Y.flow u z).1)]
    have hh := trajectory_integral_bound _ _ s hs.1 hd A (hi s hs) hbound
    simpa [Z.initial,Y.initial] using hh
  intro t ht
  apply csSup_le
  · exact ⟨0,0,⟨le_refl 0,ht.1⟩,0,by simp [Z.initial,Y.initial]⟩
  · rintro r ⟨s,hs,z,rfl⟩
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
    have hpp := hp s hsT z
    have hxx := hx s hsT z
    have hmono : (∫ r in (0 : ℝ)..s,A r) ≤ ∫ r in (0 : ℝ)..t,A r := by
      apply intervalIntegral.integral_mono_interval (le_refl 0) hs.1 hs.2
      · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with r hr
        exact hAn r ⟨hr.1.le,hr.2.trans ht.2⟩
      · exact hi t ht
    have hmul := mul_le_mul_of_nonneg_left hmono (show 0 ≤ 1+C by linarith)
    change _ ≤ (1+C)*∫ r in (0 : ℝ)..t,A r
    nlinarith
end HFM.Revised
