import HFM.Revised.Increment
import HFM.Revised.Weight
import HFM.Framework.Main

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Revised
open HFM.Evolution

theorem rel_value_unit (W : Exponents) (B Q : ℝ) (hB : 0 ≤ B) (hQ : 0 ≤ Q) :
 ∃ M : ℝ, 0 ≤ M ∧ ∀ (S : ℝ), 0 ≤ S → S ≤ 1 → ∀ (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution),
 HFM.InitialData W.legacy f₀ → S < T →
 (∀ z, |f₀ z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
 LocalClassical W.legacy .relativistic f₀ T f →
 ∀ Z : Characteristics .relativistic T f₀ f, IncrementBound Z S Q →
 ∀ t ∈ Set.Icc 0 S, ∀ z, |f t z| ≤ M*solutionWeight W .relativistic t z := by
  obtain ⟨K,hK,hw⟩ := F05WeightLogDisplacement.phaseWeight_displacement W.legacy
  let M := B*Real.exp K*(1+Q)^W.b
  refine ⟨M, by dsimp [M]; positivity, ?_⟩
  intro S hS hS1 f₀ T f h₀ hST hb hf Z hinc t ht z
  let a := (Z.flow t).symm z
  have hz : Z.flow t a = z := (Z.flow t).apply_symm_apply z
  have htime : t ∈ times T := ⟨ht.1,ht.2.trans_lt hST⟩
  have hdisp : ‖z.1-a.1‖ ≤ S := by
    have ho (u : ℝ) (hu : u ∈ Set.Icc 0 t) :=
     (Z.position u ⟨hu.1,hu.2.trans_lt htime.2⟩ a).mono (show Set.Icc (0:ℝ) t ⊆ Set.Ici 0 from fun v hv => hv.1)
    have hh := norm_image_sub_le_of_norm_deriv_le_segment' ho
     (fun u _ => F04Velocity.norm_velocity_relativistic_le_one (Z.flow u a).2) t ⟨ht.1,le_rfl⟩
    have hh' : ‖z.1-a.1‖ ≤ t := by simpa [hz,Z.initial] using hh
    exact hh'.trans ht.2
  have hphase := hw (z.1,a.2) a
  have hn : ‖a-(z.1,a.2)‖ ≤ S := by
    change max ‖a.1-z.1‖ ‖a.2-a.2‖ ≤ S
    simpa [norm_sub_rev] using hdisp
  have hphase' := hphase.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn hK)) ((F05WeightLogDisplacement.phaseWeight_positive_contDiff W.legacy).2 (z.1,a.2)).le)
  have hp : 0 < momentumWeight W a.2 := Real.rpow_pos_of_pos (by unfold gamma bracket; positivity) _
  have hs : spatialWeight W a.1 ≤ Real.exp (K*S)*spatialWeight W z.1 := by
    apply (mul_le_mul_iff_left₀ hp).mp
    simpa [F05WeightLogDisplacement.phaseWeight,HFM.spatialWeight,HFM.momentumWeight,Exponents.legacy,spatialWeight,momentumWeight,mul_assoc,mul_comm,mul_left_comm] using hphase'
  have hg : gamma z.2 ≤ (1+Q)*gamma a.2 := by
    have hh : ENNReal.ofReal (gamma (Z.flow t a).2-gamma a.2) ≤ energyIncrement Z S := by
     unfold energyIncrement
     exact le_iSup_of_le a (le_iSup_of_le (⟨t,ht⟩ : Set.Icc (0:ℝ) S) le_rfl)
    change energyIncrement Z S ≤ ENNReal.ofReal Q at hinc
    have hh' := (ENNReal.ofReal_le_ofReal_iff hQ).mp (hh.trans hinc)
    rw [hz] at hh'
    have hga : 1 ≤ gamma a.2 := by
     unfold gamma bracket
     rw [Real.le_sqrt (by norm_num) (by positivity)]
     nlinarith [sq_nonneg ‖a.2‖]
    nlinarith
  have hm : momentumWeight W a.2 ≤ (1+Q)^W.b*momentumWeight W z.2 := by
    have hga : 0 < gamma a.2 := by unfold gamma bracket; positivity
    have hgz : 0 < gamma z.2 := by unfold gamma bracket; positivity
    have hh := Real.rpow_le_rpow_of_nonpos hgz hg (by linarith [W.b_gt] : -W.b ≤ 0)
    rw [Real.mul_rpow (by positivity) hga.le, Real.rpow_neg (by positivity : 0 ≤ 1+Q)] at hh
    change gamma a.2 ^ (-W.b) ≤ (1+Q)^W.b * gamma z.2 ^ (-W.b)
    have hpow : 0 < (1+Q)^W.b := Real.rpow_pos_of_pos (by positivity) _
    have hh' := mul_le_mul_of_nonneg_left hh hpow.le
    simpa only [← mul_assoc, mul_inv_cancel₀ hpow.ne', one_mul] using hh'
  have hval : f t z = f₀ a := by simpa [hz] using Z.transport t htime a
  rw [abs_of_nonneg (hf.nonneg t htime z), hval]
  calc
    _ ≤ B*spatialWeight W a.1*momentumWeight W a.2 := (le_abs_self _).trans (hb a)
    _ ≤ B*(Real.exp (K*S)*spatialWeight W z.1)*((1+Q)^W.b*momentumWeight W z.2) := by
     apply mul_le_mul
     · exact mul_le_mul_of_nonneg_left hs hB
     · exact hm
     · exact (Real.rpow_nonneg (by unfold gamma bracket; positivity) _)
     · exact mul_nonneg hB (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by unfold bracket; positivity) _))
    _ ≤ M*solutionWeight W .relativistic t z := by
     have he : Real.exp (K*S) ≤ Real.exp K := Real.exp_le_exp.mpr (by nlinarith)
     dsimp [M,solutionWeight]
     have hs0 : 0 ≤ spatialWeight W z.1 := Real.rpow_nonneg (by unfold bracket; positivity) _
     have hp0 : 0 ≤ momentumWeight W z.2 := Real.rpow_nonneg (by unfold gamma bracket; positivity) _
     nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ B*spatialWeight W z.1*((1+Q)^W.b*momentumWeight W z.2) by positivity)]
end HFM.Revised
