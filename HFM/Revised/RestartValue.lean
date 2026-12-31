import HFM.Revised.Open
import HFM.Revised.Weight
import HFM.Framework.Main
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Revised
open HFM.Evolution
 theorem open_rel_value (W : Exponents) (f₀ : Phase → ℝ) (T B Q : ℝ)
 (hB : 0 ≤ B) (hQ : 0 ≤ Q) (f : Distribution)
 (hf : LocalClassicalOpen W .relativistic f₀ T f)
 (hb : ∀ z, |f₀ z| ≤ B*spatialWeight W z.1*momentumWeight W z.2)
 (Z : Characteristics .relativistic T f₀ f)
 (hinc : ∀ S ∈ times T, energyIncrement Z S ≤ ENNReal.ofReal Q) :
 ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ times T, ∀ z, |f t z| ≤ M*solutionWeight W .relativistic t z := by
  obtain ⟨K,hK,hw⟩ := F05WeightLogDisplacement.phaseWeight_displacement W.legacy
  let M := B*Real.exp (K*T)*(1+Q)^W.b
  refine ⟨M, by dsimp [M]; positivity, ?_⟩
  intro t ht z
  let a := (Z.flow t).symm z
  have hz : Z.flow t a = z := (Z.flow t).apply_symm_apply z
  have htime : t ∈ times T := ht
  have hdisp : ‖z.1-a.1‖ ≤ T := by
    have ho (u : ℝ) (hu : u ∈ Set.Icc 0 t) :=
     (Z.position u ⟨hu.1,hu.2.trans_lt htime.2⟩ a).mono (show Set.Icc (0:ℝ) t ⊆ Set.Ici 0 from fun v hv => hv.1)
    have hh := norm_image_sub_le_of_norm_deriv_le_segment' ho
     (fun u _ => F04Velocity.norm_velocity_relativistic_le_one (Z.flow u a).2) t ⟨ht.1,le_rfl⟩
    have hht : ‖(Z.flow t a).1-(Z.flow 0 a).1‖ ≤ t := by simpa using hh
    simpa [hz,Z.initial] using hht.trans ht.2.le
  have hphase := hw (z.1,a.2) a
  have hn : ‖a-(z.1,a.2)‖ ≤ T := by
    change max ‖a.1-z.1‖ ‖a.2-a.2‖ ≤ T
    simpa [norm_sub_rev] using hdisp
  have hphase' := hphase.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn hK)) ((F05WeightLogDisplacement.phaseWeight_positive_contDiff W.legacy).2 (z.1,a.2)).le)
  have hp : 0 < momentumWeight W a.2 := Real.rpow_pos_of_pos (by unfold gamma bracket; positivity) _
  have hs : spatialWeight W a.1 ≤ Real.exp (K*T)*spatialWeight W z.1 := by
    apply (mul_le_mul_iff_left₀ hp).mp
    simpa [F05WeightLogDisplacement.phaseWeight,HFM.spatialWeight,HFM.momentumWeight,Exponents.legacy,spatialWeight,momentumWeight,mul_assoc,mul_comm,mul_left_comm] using hphase'
  have hg : gamma z.2 ≤ (1+Q)*gamma a.2 := by
    have hh : ENNReal.ofReal (gamma (Z.flow t a).2-gamma a.2) ≤ energyIncrement Z t := by
     unfold energyIncrement
     exact le_iSup_of_le a (le_iSup_of_le (⟨t,⟨ht.1,le_rfl⟩⟩ : Set.Icc (0:ℝ) t) le_rfl)
    have hi := hinc t ht
    have hh' := (ENNReal.ofReal_le_ofReal_iff hQ).mp (hh.trans hi)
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
    have hh2 : gamma a.2 ^ (-W.b) / (1+Q)^W.b ≤ gamma z.2 ^ (-W.b) := by simpa [div_eq_mul_inv,mul_comm] using hh
    exact (div_le_iff₀ hpow).mp hh2 |>.trans_eq (by ring)
  have hval : f t z = f₀ a := by simpa [hz] using Z.transport t htime a
  rw [abs_of_nonneg (hf.nonneg t htime z), hval]
  calc
    _ ≤ B*spatialWeight W a.1*momentumWeight W a.2 := (le_abs_self _).trans (hb a)
    _ ≤ B*(Real.exp (K*T)*spatialWeight W z.1)*((1+Q)^W.b*momentumWeight W z.2) := by
     apply mul_le_mul (mul_le_mul_of_nonneg_left hs hB) hm (by unfold momentumWeight; positivity) (mul_nonneg hB (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Real.sqrt_nonneg _) _)))
    _ = M*solutionWeight W .relativistic t z := by simp [M,solutionWeight]; ring

theorem restart_value_bound_of_increment
    (W : Exponents) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀)
    (hf : LocalClassicalOpen W .relativistic f₀ T f)
    (Z : HFM.Evolution.Characteristics .relativistic T f₀ f)
    (A : ℝ) (hA : 0 ≤ A)
    (hinc : ∀ S ∈ HFM.Evolution.times T,
      HFM.Evolution.energyIncrement Z S ≤ ENNReal.ofReal A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ HFM.Evolution.times T,
      InitialData W (f t) ∧
      ∀ z, |f t z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2 := by
  obtain ⟨B,hB,hbound⟩ := h₀.2.2.1
  obtain ⟨M,hM,hm⟩ := open_rel_value W f₀ T B A hB hA f hf hbound Z hinc
  refine ⟨M,hM,?_⟩
  intro t ht
  have hc : ContDiff ℝ 1 (f t) :=
    hf.c1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ht)
  have hv : ∀ z, |f t z| ≤ M*spatialWeight W z.1*momentumWeight W z.2 := by
    intro z
    simpa [solutionWeight,mul_assoc] using hm t ht z
  obtain ⟨D,hD,hg⟩ := hf.derivative_bound t ht
  refine ⟨⟨hc,hf.nonneg t ht,⟨M,hM,hv⟩,⟨D,hD,?_⟩⟩,hv⟩
  intro z
  exact hg t ⟨ht.1,le_rfl⟩ z

end HFM.Revised
