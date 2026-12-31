import HFM.Revised.Increment
import HFM.Revised.Weight
import HFM.Framework.Main

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Revised
open HFM.Evolution

theorem nr_value (W : Exponents) (S B Q : ℝ) (hS : 0 ≤ S) (hB : 0 ≤ B) (hQ0 : 0 ≤ Q) :
 ∃ M : ℝ, 0 ≤ M ∧ ∀ (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution),
 HFM.InitialData W.legacy f₀ → S < T →
 (∀ z, |f₀ z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
 LocalClassical W.legacy .nonrelativistic f₀ T f →
 ∀ Z : Characteristics .nonrelativistic T f₀ f, IncrementBound Z S Q →
 ∀ t ∈ Set.Icc 0 S, ∀ z, |f t z| ≤ M*transportedWeight W.legacy .nonrelativistic t z := by
  obtain ⟨K,hK,hweight⟩ := F05WeightLogDisplacement.phaseWeight_displacement W.legacy
  let D : ℝ := 2*S*Q+Q
  let M : ℝ := B*Real.exp (K*D)
  refine ⟨M, by dsimp [M]; positivity, ?_⟩
  intro f₀ T f h₀ hST hb hf Z hincQ t ht z
  change Remaining.momentumIncrement Z S ≤ ENNReal.ofReal Q at hincQ
  have htime (r : ℝ) (hr : r ∈ Set.Icc 0 S) : r ∈ times T := ⟨hr.1,hr.2.trans_lt hST⟩
  have hinc (r : ℝ) (hr : r ∈ Set.Icc 0 S) (a : Phase) : ‖(Z.flow r a).2-a.2‖ ≤ Q := by
    apply (ENNReal.ofReal_le_ofReal_iff hQ0).mp
    have hh : ENNReal.ofReal ‖(Z.flow r a).2-a.2‖ ≤ Remaining.momentumIncrement Z S := by
      unfold Remaining.momentumIncrement
      exact le_iSup_of_le a (le_iSup_of_le (⟨r,hr⟩ : Set.Icc (0:ℝ) S) le_rfl)
    exact hh.trans hincQ
  have hdisp (r : ℝ) (hr : r ∈ Set.Icc 0 S) (a : Phase) :
      ‖(Z.flow r a).1-r • (Z.flow r a).2-a.1‖ ≤ 2*S*Q := by
    let X : ℝ → Space := fun u => (Z.flow u a).1-u • (Z.flow r a).2
    have hxc : ContinuousOn X (Set.Icc 0 r) := by
      apply ContinuousOn.sub
      · intro u hu
        exact (Z.position u (htime u ⟨hu.1,hu.2.trans hr.2⟩) a).continuousWithinAt.mono (fun v hv => hv.1)
      · exact continuousOn_id.smul continuousOn_const
    have hxd (u : ℝ) (hu : u ∈ Set.Ico 0 r) :
        HasDerivWithinAt X ((Z.flow u a).2-(Z.flow r a).2) (Set.Ici u) u := by
      have hd := Z.position u (htime u ⟨hu.1,hu.2.le.trans hr.2⟩) a
      simpa only [X,velocity,Pi.sub_apply,id_eq,one_smul] using!
        (hd.sub ((hasDerivAt_id u).smul_const (Z.flow r a).2).hasDerivWithinAt).mono
          (Set.Ici_subset_Ici.mpr hu.1)
    have hxb (u : ℝ) (hu : u ∈ Set.Ico 0 r) : ‖(Z.flow u a).2-(Z.flow r a).2‖ ≤ 2*Q := by
      have htri := norm_sub_le_norm_sub_add_norm_sub (Z.flow u a).2 a.2 (Z.flow r a).2
      have hp : ‖a.2-(Z.flow r a).2‖ ≤ Q := by rw [norm_sub_rev]; exact hinc r hr a
      linarith [hinc u ⟨hu.1,hu.2.le.trans hr.2⟩ a]
    have hh := norm_image_sub_le_of_norm_deriv_right_le_segment hxc hxd hxb r ⟨hr.1,le_rfl⟩
    have hb : ‖(Z.flow r a).1-r • (Z.flow r a).2-a.1‖ ≤ 2*Q*r := by
      simpa only [X,Z.initial,zero_smul,sub_zero] using hh
    exact hb.trans (by nlinarith [hr.2])
  let a : Phase := (Z.flow t).symm z
  have hend : Z.flow t a = z := (Z.flow t).apply_symm_apply z
  let b : Phase := (z.1-t • z.2,z.2)
  have hab : ‖a-b‖ ≤ D := by
    rw [Prod.norm_def]
    apply max_le
    · have hx := hdisp t ht a
      rw [hend,norm_sub_rev] at hx
      exact hx.trans (by dsimp [D]; linarith)
    · have hp := hinc t ht a
      rw [hend,norm_sub_rev] at hp
      exact hp.trans (by dsimp [D]; nlinarith [mul_nonneg hS hQ0])
  have hw : F05WeightLogDisplacement.phaseWeight W.legacy a ≤ Real.exp (K*D)*F05WeightLogDisplacement.phaseWeight W.legacy b :=
    (hweight b a).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hK)) ((F05WeightLogDisplacement.phaseWeight_positive_contDiff W.legacy).2 b).le)
  have hval : f t z = f₀ a := by
    simpa only [hend] using Z.transport t (htime t ht) a
  rw [abs_of_nonneg (hf.nonneg t (htime t ht) z), hval]
  calc
    _ ≤ B*F05WeightLogDisplacement.phaseWeight W.legacy a := by simpa [F05WeightLogDisplacement.phaseWeight,HFM.spatialWeight,HFM.momentumWeight,Exponents.legacy,spatialWeight,momentumWeight,mul_assoc] using ((le_abs_self _).trans (hb a))
    _ ≤ B*(Real.exp (K*D)*F05WeightLogDisplacement.phaseWeight W.legacy b) := mul_le_mul_of_nonneg_left hw hB
    _ = M*transportedWeight W.legacy .nonrelativistic t z := by dsimp [M,b,F05WeightLogDisplacement.phaseWeight,transportedWeight,velocity]; ring
end HFM.Revised
