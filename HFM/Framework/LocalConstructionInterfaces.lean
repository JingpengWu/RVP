import HFM.Framework.LocalConstructionSupport
import Mathlib.Tactic
import HFM.Framework.LocalConstructionSupport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Analysis.SpecificLimits.Basic
noncomputable section
open MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
namespace HFM.Evolution.LocalConstruction
open HFM.Evolution HFM.F05 HFM.F05WeightLogDisplacement HFM.F04Flow
theorem norm_uniform_local_existence (W : Weights) (d : Dynamics)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ f₀ : Phase → ℝ, ContDiff ℝ 1 f₀ → (∀ z, 0 ≤ f₀ z) →
        (∀ z, firstOrderSize f₀ z ≤
          B * spatialWeight W z.1 * momentumWeight W z.2) →
        ∃ f : Distribution, LocalClassical W d f₀ δ f ∧
          ∀ t ∈ times δ, ∀ z,
            firstOrderSize (f t) z ≤ M * transportedWeight W d t z := by
  let M₀ := B
  have hM₀ : 0 ≤ M₀ := hB
  have uniform_characteristic_iterates (W : Weights) (d : Dynamics)
    (M₀ : ℝ) (hM₀ : 0 ≤ M₀) :
    ∃ (δ M : ℝ) (B L : NNReal), 0 < δ ∧ δ ≤ 1 ∧ 0 ≤ M ∧
      ∀ f₀ : Phase → ℝ, ContDiff ℝ 1 f₀ → (∀ z, 0 ≤ f₀ z) →
        (∀ z : Phase, |f₀ z| + ‖fderiv ℝ f₀ z‖ ≤
          M₀ * F05WeightLogDisplacement.phaseWeight W z) →
        ∃ (U : ℕ → Distribution) (G : ℕ → F04Flow.GlobalField Phase),
          (∀ (t : ℝ) (z : Phase), U 0 t z = f₀ z) ∧
          ∀ n : ℕ,
            FixedDensityControl W δ M (U n) ∧
            ContDiffOn ℝ 1 (fun q : ℝ × Phase => U n q.1 q.2) (phaseSlab δ) ∧
            (∀ t ∈ Set.Icc 0 δ, ∀ z : Phase, 0 ≤ U n t z) ∧
            (∀ z : Phase, U n 0 z = f₀ z) ∧
            F04PhaseClamp.PrescribedSlab δ (electricField (physicalPull d (U n))) B L ∧
            (∀ (t : ℝ) (z : Phase), (G n).toFun t z =
              clampedFixedField d (electricField (physicalPull d (U n))) δ t z) ∧
            (∀ t : ℝ, ContDiff ℝ 1 ((G n).toFun t)) ∧
            Continuous (fun q : ℝ × Phase => fderiv ℝ ((G n).toFun q.1) q.2) ∧
            (∀ (t : ℝ) (z : Phase),
              U (n + 1) t z = prescribedTransport (G n) f₀ t z)  := by
    have hfields (M : ℝ) (hM : 0 ≤ M) : ∃ B L : NNReal,
        ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → ∀ U : Distribution,
          FixedDensityControl W δ M U →
          F04PhaseClamp.PrescribedSlab δ (electricField (physicalPull d U)) B L := by
      obtain ⟨B, L, hfield⟩ := fixed_density_self_field_prescribed W 1 M (by norm_num) hM
      refine ⟨B, L, ?_⟩
      intro δ hδ hδ1 U hU
      let τ := F04PhaseClamp.clampTime δ
      have hc := F04PhaseClamp.clampTime_properties δ hδ
      let V : Distribution := fun t z => U (τ t) z
      have hV : FixedDensityControl W 1 M V := by
        refine ⟨hM, ?_, ?_, ?_, ?_⟩
        · intro t _
          exact hU.c1 (τ t) (hc.2.1 t)
        · apply hU.continuous.comp
            (hc.1.prodMap continuous_id).continuousOn
          intro q _
          exact hc.2.1 q.1
        · apply hU.derivative_continuous.comp
            (hc.1.prodMap continuous_id).continuousOn
          intro q _
          exact hc.2.1 q.1
        · intro t _ z
          exact hU.bound (τ t) (hc.2.1 t) z
      have hE := (hfield d V hV).1
      have heq (t : ℝ) (ht : t ∈ Set.Icc 0 δ) :
          electricField (physicalPull d V) t = electricField (physicalPull d U) t := by
        have hv : V t = U t := by
          funext z
          dsimp [V, τ]
          rw [hc.2.2 t ht]
        funext x
        cases d <;> simp [electricField, density, physicalPull, hv]
      have hsub : slab δ ⊆ slab 1 := fun q hq => ⟨hq.1, hq.2.trans hδ1⟩
      refine ⟨hδ, ?_, ?_, ?_, ?_, ?_⟩
      · exact (hE.continuous.mono hsub).congr (fun q hq => (congrFun (heq q.1 hq) q.2).symm)
      · intro t ht
        rw [← heq t ht]
        exact hE.spatial_differentiable t ⟨ht.1, ht.2.trans hδ1⟩
      · exact (hE.derivative_continuous.mono hsub).congr (fun q hq => by dsimp; rw [heq q.1 hq])
      · intro t ht x
        rw [← heq t ht]
        exact hE.field_bound t ⟨ht.1, ht.2.trans hδ1⟩ x
      · intro t ht x
        rw [← heq t ht]
        exact hE.derivative_bound t ⟨ht.1, ht.2.trans hδ1⟩ x
    have hpackage (H : ℝ) (hH : 0 ≤ H) (hH1 : H ≤ 1) : ∃ C : ℝ, 0 < C ∧ C ≤ 4 ∧ ∀ (d : Dynamics) (E : ℝ → Space → Space) (B L : NNReal),
      F04PhaseClamp.PrescribedSlab H E B L →
      ∃ F : F04Flow.GlobalField Phase,
        (∀ (t : ℝ) (z : Phase), F.toFun t z = clampedFixedField d E H t z) ∧
        (∀ t ∈ Set.Icc 0 H, ∀ z : Phase, F.toFun t z = fixedField d E t z) ∧
        (∀ t : ℝ, ContDiff ℝ 1 (F.toFun t)) ∧
        Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) ∧
        (∀ (t : ℝ) (z : Phase), ‖fderiv ℝ (F.toFun t) z‖ ≤ C * (1 + (L : ℝ))) ∧
        (F.K : ℝ) ≤ C * (1 + (L : ℝ)) ∧
        (∀ (t : ℝ) (z : Phase), ‖F.toFun t z‖ ≤ C * (1 + (B : ℝ))) := by
      let C : ℝ := (1 + H) ^ 2
      have hC : 1 ≤ C := by dsimp [C]; nlinarith
      refine ⟨C, by linarith, (by dsimp [C]; nlinarith), ?_⟩
      intro d E B L hE
      have hc := F04PhaseClamp.clampTime_properties H hH
      have he := F04PhaseClamp.clampedField_properties H E B L hE
      let τ := F04PhaseClamp.clampTime H
      let e := F04PhaseClamp.clampedField E H
      have ht (t : ℝ) : |τ t| ≤ H := by
        rw [abs_of_nonneg (hc.2.1 t).1]
        exact (hc.2.1 t).2
      have hp (f : ℝ → Phase → Phase)
          (hf : Continuous (fun q : ℝ × Phase => f q.1 q.2))
          (hd : ∀ t, Differentiable ℝ (f t))
          (hD : Continuous (fun q : ℝ × Phase => fderiv ℝ (f q.1) q.2))
          (hn : ∀ t z, ‖fderiv ℝ (f t) z‖ ≤ C * (1 + (L : ℝ)))
          (hv : ∀ t z, ‖f t z‖ ≤ C * (1 + (B : ℝ)))
          (heq : ∀ t z, f t z = clampedFixedField d E H t z) :
          ∃ F : F04Flow.GlobalField Phase,
            (∀ t z, F.toFun t z = clampedFixedField d E H t z) ∧
            (∀ t ∈ Set.Icc 0 H, ∀ z, F.toFun t z = fixedField d E t z) ∧
            (∀ t, ContDiff ℝ 1 (F.toFun t)) ∧
            Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) ∧
            (∀ t z, ‖fderiv ℝ (F.toFun t) z‖ ≤ C * (1 + (L : ℝ))) ∧
            (F.K : ℝ) ≤ C * (1 + (L : ℝ)) ∧
            (∀ t z, ‖F.toFun t z‖ ≤ C * (1 + (B : ℝ))) := by
        let K : NNReal := ⟨C * (1 + (L : ℝ)), by positivity⟩
        have hlip (t : ℝ) : LipschitzWith K (f t) := by
          apply lipschitzWith_of_nnnorm_fderiv_le (hd t)
          intro z
          exact_mod_cast hn t z
        refine ⟨⟨f, hf, K, hlip⟩, heq, ?_, ?_, hD, hn, le_rfl, hv⟩
        · intro t htt z
          change f t z = _
          rw [heq, clampedFixedField, hc.2.2 t htt]
        · intro t
          exact contDiff_one_iff_fderiv.mpr ⟨hd t, hD.comp (continuous_const.prodMk continuous_id)⟩
      cases d with
      | relativistic =>
        let f := F04PhaseClamp.phaseField Dynamics.relativistic e
        have hd (t : ℝ) (z : Phase) := F04PhaseClamp.phaseField_hasFDerivAt Dynamics.relativistic e t (he.2.1 t) z
        have hj := F04PhaseClamp.phaseField_joint_continuity Dynamics.relativistic e he.1 he.2.2.1
        have hl := F04PhaseClamp.phaseField_lipschitz Dynamics.relativistic e L he.2.1 he.2.2.2.2.1
        apply hp f hj.1 (fun t z => (hd t z).1.differentiableAt)
        · convert hj.2 using 1
          funext q
          exact (hd q.1 q.2).2
        · intro t z
          rw [(hd t z).2]
          exact (hl.1 t z).trans (by
            change max (1 : ℝ) (L : ℝ) ≤ C * (1 + (L : ℝ))
            apply max_le <;> nlinarith [L.coe_nonneg])
        · intro t z
          apply max_le
          · exact (F04Velocity.norm_velocity_relativistic_le_one z.2).trans (by nlinarith [B.coe_nonneg])
          · exact (he.2.2.2.1 t z.1).trans (by nlinarith [B.coe_nonneg])
        · intro t z; rfl
      | nonrelativistic =>
        let S (t : ℝ) : Phase →L[ℝ] Space :=
          (ContinuousLinearMap.fst ℝ Space Space) + τ t • (ContinuousLinearMap.snd ℝ Space Space)
        let O (t : ℝ) : Space →L[ℝ] Phase :=
          ((-τ t) • ContinuousLinearMap.id ℝ Space).prod (ContinuousLinearMap.id ℝ Space)
        let f (t : ℝ) (z : Phase) : Phase := O t (e t (S t z))
        let D (t : ℝ) (z : Phase) : Phase →L[ℝ] Phase :=
          (O t).comp ((fderiv ℝ (e t) (S t z)).comp (S t))
        have hs : Continuous S := by
          exact continuous_const.add (hc.1.smul continuous_const)
        have ho : Continuous O := by
          exact (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := Space) (F := Space) (G := Space) ℝ).continuous.comp
            ((hc.1.neg.smul continuous_const).prodMk continuous_const)
        have hmap : Continuous (fun q : ℝ × Phase => (q.1, S q.1 q.2)) :=
          continuous_fst.prodMk ((hs.comp continuous_fst).clm_apply continuous_snd)
        have hfc : Continuous (fun q : ℝ × Phase => f q.1 q.2) :=
          (ho.comp continuous_fst).clm_apply (he.1.comp hmap)
        have hfd (t : ℝ) (z : Phase) : HasFDerivAt (f t) (D t z) z :=
          (O t).hasFDerivAt.comp z (((he.2.1 t) (S t z)).hasFDerivAt.comp z (S t).hasFDerivAt)
        have hDc : Continuous (fun q : ℝ × Phase => D q.1 q.2) :=
          (ho.comp continuous_fst).clm_comp ((he.2.2.1.comp hmap).clm_comp (hs.comp continuous_fst))
        have hsn (t : ℝ) : ‖S t‖ ≤ 1 + H := by
          calc
            ‖S t‖ ≤ ‖ContinuousLinearMap.fst ℝ Space Space‖ +
                ‖τ t • ContinuousLinearMap.snd ℝ Space Space‖ := norm_add_le _ _
            _ ≤ 1 + |τ t| * 1 := add_le_add (ContinuousLinearMap.norm_fst_le ..)
              (by
                rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ..) (abs_nonneg _))
            _ ≤ 1 + H := by simpa using ht t
        have hon (t : ℝ) : ‖O t‖ ≤ 1 + H := by
          rw [ContinuousLinearMap.opNorm_prod]
          apply max_le
          · calc
              _ ≤ ‖-τ t‖ * ‖ContinuousLinearMap.id ℝ Space‖ := norm_smul_le _ _
              _ ≤ H * 1 := mul_le_mul (by simpa using ht t) (ContinuousLinearMap.norm_id_le) (norm_nonneg _) hH
              _ ≤ 1 + H := by linarith
          · exact (ContinuousLinearMap.norm_id_le).trans (by linarith)
        apply hp f hfc (fun t z => (hfd t z).differentiableAt)
        · convert hDc using 1
          funext q
          exact (hfd q.1 q.2).fderiv
        · intro t z
          rw [(hfd t z).fderiv]
          calc
            ‖D t z‖ ≤ ‖O t‖ * (‖fderiv ℝ (e t) (S t z)‖ * ‖S t‖) :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
            _ ≤ (1 + H) * ((L : ℝ) * (1 + H)) := mul_le_mul (hon t)
              (mul_le_mul (he.2.2.2.2.1 t (S t z)) (hsn t) (norm_nonneg _) L.coe_nonneg)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
            _ ≤ C * (1 + (L : ℝ)) := by dsimp [C]; nlinarith [sq_nonneg (1 + H)]
        · intro t z
          calc
            ‖f t z‖ ≤ ‖O t‖ * ‖e t (S t z)‖ := (O t).le_opNorm _
            _ ≤ (1 + H) * (B : ℝ) := mul_le_mul (hon t) (he.2.2.2.1 t (S t z)) (norm_nonneg _) (by positivity)
            _ ≤ C * (1 + (B : ℝ)) := by dsimp [C]; nlinarith [B.coe_nonneg, mul_nonneg hH B.coe_nonneg]
        · intro t z
          rfl
    have hback (F : GlobalField Phase)
        (hdF : ∀ t : ℝ, Differentiable ℝ (F.toFun t))
        (hDF : Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2))
        (L : NNReal)
        (hL : ∀ t : ℝ, ∀ y : Phase, ‖fderiv ℝ (F.toFun t) y‖ ≤ (L : ℝ)) :
        ContDiff ℝ 1 (fun q : ℝ × Phase => flow F 0 q.1 q.2) := by
      have hforward (s : ℝ) : ContDiff ℝ 1 (fun q : ℝ × Phase => flow F q.1 s q.2) := by
        obtain ⟨hA, hspace⟩ := F04InitialDerivative.hasFDerivAt_flow_initial F hdF hDF L hL s
        have hsp (r : ℝ) (y : Phase) : HasFDerivAt (fun w => flow F r s w)
            (fderiv ℝ (fun w => flow F r s w) y) y :=
          (hspace r y).differentiableAt.hasFDerivAt
        have hcspace := F04InitialDerivative.fderiv_flow_joint_continuous F hdF hDF L hL s
        have htimecont : Continuous (fun q : ℝ × Phase => F.toFun q.1 (flow F q.1 s q.2)) :=
          F.continuous.comp (continuous_fst.prodMk (flow_joint_continuous F s))
        have hctime : Continuous (fun q : ℝ × Phase =>
            (1 : ℝ →L[ℝ] ℝ).smulRight (F.toFun q.1 (flow F q.1 s q.2))) :=
          (ContinuousLinearMap.smulRightL ℝ ℝ Phase 1).continuous.comp htimecont
        apply contDiff_one_iff_hasFDerivAt.2
        refine ⟨fun q => ((1 : ℝ →L[ℝ] ℝ).smulRight (F.toFun q.1 (flow F q.1 s q.2))).coprod
          (fderiv ℝ (fun w => flow F q.1 s w) q.2), hctime.continuousLinearMapCoprod hcspace, ?_⟩
        intro q
        exact (hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := q)
          (f := fun r y => flow F r s y)
          (f₁ := fun r y => (1 : ℝ →L[ℝ] ℝ).smulRight (F.toFun r (flow F r s y)))
          (f₂ := fun r y => fderiv ℝ (fun w => flow F r s w) y)
          (Filter.Eventually.of_forall (fun p => ((flow_trajectory F s p.2).2 p.1).hasFDerivAt))
          (Filter.Eventually.of_forall (fun p => hsp p.1 p.2))
          hctime.continuousAt hcspace.continuousAt).hasFDerivAt
      apply contDiff_iff_contDiffAt.2
      intro q
      rcases q with ⟨t,z⟩
      let A : (ℝ × Phase) ≃L[ℝ] (ℝ × Phase) :=
        (ContinuousLinearEquiv.refl ℝ ℝ).skewProd (ContinuousLinearEquiv.refl ℝ Phase)
          ((1 : ℝ →L[ℝ] ℝ).smulRight (F.toFun t z))
      let G (q : ℝ × Phase) := (q.1, flow F q.1 t q.2)
      let B (q : ℝ × Phase) := (q.1, flow F t q.1 q.2)
      have hGc : ContDiff ℝ 1 G := contDiff_fst.prodMk (hforward t)
      have hspace_id : fderiv ℝ (fun w : Phase => flow F t t w) z = ContinuousLinearMap.id ℝ Phase := by
        have heq : (fun w : Phase => flow F t t w) = id := funext (flow_initial F t)
        rw [heq, fderiv_id]
      have hGder : HasFDerivAt G (A : (ℝ × Phase) →L[ℝ] (ℝ × Phase)) (t,z) := by
        obtain ⟨hA, hspace⟩ := F04InitialDerivative.hasFDerivAt_flow_initial F hdF hDF L hL t
        have hcspace := F04InitialDerivative.fderiv_flow_joint_continuous F hdF hDF L hL t
        have htc : Continuous (fun q : ℝ × Phase => F.toFun q.1 (flow F q.1 t q.2)) :=
          F.continuous.comp (continuous_fst.prodMk (flow_joint_continuous F t))
        have hh := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (t,z))
          (f := fun r y => flow F r t y)
          (f₁ := fun r y => (1 : ℝ →L[ℝ] ℝ).smulRight (F.toFun r (flow F r t y)))
          (f₂ := fun r y => fderiv ℝ (fun w => flow F r t w) y)
          (Filter.Eventually.of_forall (fun p => ((flow_trajectory F t p.2).2 p.1).hasFDerivAt))
          (Filter.Eventually.of_forall (fun p => (hspace p.1 p.2).differentiableAt.hasFDerivAt))
          ((ContinuousLinearMap.smulRightL ℝ ℝ Phase 1).continuous.comp htc).continuousAt
          hcspace.continuousAt
        have hh' : HasFDerivAt (fun q : ℝ × Phase => flow F q.1 t q.2)
            (((1 : ℝ →L[ℝ] ℝ).smulRight (F.toFun t z)).coprod
              (ContinuousLinearMap.id ℝ Phase)) (t,z) := by
          have hh0 : HasFDerivAt (fun q : ℝ × Phase => flow F q.1 t q.2)
              (((1 : ℝ →L[ℝ] ℝ).smulRight (F.toFun t (flow F t t z))).coprod
                (fderiv ℝ (fun w => flow F t t w) z)) (t,z) := hh.hasFDerivAt
          simpa only [flow_initial, hspace_id, fderiv_fun_id] using hh0
        have heq : (ContinuousLinearMap.fst ℝ ℝ Phase).prod
            (((1 : ℝ →L[ℝ] ℝ).smulRight (F.toFun t z)).coprod
              (ContinuousLinearMap.id ℝ Phase)) = (A : (ℝ × Phase) →L[ℝ] (ℝ × Phase)) := by
          ext p <;> simp [A, ContinuousLinearEquiv.skewProd_apply, add_comm]
        rw [← heq]
        exact (hasFDerivAt_fst (p := (t,z))).prodMk hh'
      have hleft : ∀ᶠ p in 𝓝 (t,z), B (G p) = p := by
        filter_upwards [] with p
        simp [G, B, flow_evolution, flow_initial]
      have hstrict := hGc.contDiffAt.hasStrictFDerivAt' hGder (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
      have hlocal := hGc.contDiffAt.to_localInverse hGder (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
      have heq := hstrict.localInverse_unique hleft
      have hBc : ContDiffAt ℝ 1 B (t,z) := by
        have hh := hlocal.congr_of_eventuallyEq heq
        simpa only [G, flow_initial] using hh
      have hslice : ContDiff ℝ 1 (fun y : Phase => flow F 0 t y) := by
        exact (hforward t).comp (contDiff_const.prodMk contDiff_id)
      have hh := hslice.contDiffAt.comp (t,z) hBc.snd
      have hevol : (fun q : ℝ × Phase => flow F 0 q.1 q.2) =
          (fun q => flow F 0 t ((B q).2)) := by
        funext q
        exact (flow_evolution F 0 t q.1 q.2).symm
      rw [hevol]
      exact hh
    obtain ⟨K, hK, hweight⟩ := F05WeightLogDisplacement.phaseWeight_displacement W
    let A : ℝ := 4
    have hA : 0 < A := by norm_num [A]
    let C : ℝ := (K+1)*A+1
    have hC : 0 < C := by dsimp [C]; positivity
    have hestimate (δ : ℝ) (hδ0 : 0 ≤ δ) (B L : NNReal)
        (F : F04Flow.GlobalField Phase)
        (hdF : ∀ t, Differentiable ℝ (F.toFun t))
        (hDF : Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2))
        (hD : ∀ t z, ‖fderiv ℝ (F.toFun t) z‖ ≤ A*(1+(L : ℝ)))
        (hV : ∀ t z, ‖F.toFun t z‖ ≤ A*(1+(B : ℝ)))
        (f₀ : Phase → ℝ) (hf₀ : ContDiff ℝ 1 f₀)
        (hinit : ∀ z, |f₀ z| + ‖fderiv ℝ f₀ z‖ ≤ M₀*F05WeightLogDisplacement.phaseWeight W z) :
        ∀ t ∈ Set.Icc 0 δ, ∀ z : Phase,
          |prescribedTransport F f₀ t z| + ‖fderiv ℝ (prescribedTransport F f₀ t) z‖ ≤
            (M₀*F05WeightLogDisplacement.phaseWeight W z)*Real.exp (C*(1+(B : ℝ)+(L : ℝ))*δ) := by
      let V : ℝ := A*(1+(B : ℝ))
      let J : NNReal := ⟨A*(1+(L : ℝ)), by positivity⟩
      have hJ : ∀ t z, ‖fderiv ℝ (F.toFun t) z‖ ≤ (J : ℝ) := hD
      intro t ht z
      have ht0 : 0 ≤ t := ht.1
      have htδ : t ≤ δ := ht.2
      have hdisp : ‖F04Flow.flow F 0 t z-z‖ ≤ V*t := by
        have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (s := Set.univ) (f := fun u => F04Flow.flow F u t z)
          (f' := fun u => F.toFun u (F04Flow.flow F u t z))
          (fun u _ => ((F04Flow.flow_trajectory F t z).2 u).hasDerivWithinAt)
          (fun u _ => hV u _) convex_univ (Set.mem_univ t) (Set.mem_univ 0)
        simpa only [F04Flow.flow_initial, zero_sub, norm_neg, Real.norm_eq_abs,
          abs_of_nonneg ht0] using hh
      have hw := hweight z (F04Flow.flow F 0 t z)
      have hw' : F05WeightLogDisplacement.phaseWeight W (F04Flow.flow F 0 t z) ≤
          Real.exp (K*V*t) * F05WeightLogDisplacement.phaseWeight W z := by
        exact hw.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith))
          ((F05WeightLogDisplacement.phaseWeight_positive_contDiff W).2 z).le)
      obtain ⟨hcoeff,hflow⟩ := F04InitialDerivative.hasFDerivAt_flow_initial F hdF hDF J hJ t
      let D := F04InitialDerivative.variational F t J hcoeff hJ 0 z
      have hd : HasFDerivAt (fun y : Phase => F04Flow.flow F 0 t y) D z := hflow 0 z
      have hn : ‖D‖ ≤ Real.exp ((J : ℝ)*t) := by
        have hh := (Classical.choose_spec (F04Variation.linear_variational_IVP
          (F04InitialDerivative.coefficient F t z) (hcoeff z) J
          (fun u => hJ u (F04Flow.flow F u t z)) t)).2.2.2.1 0
        simpa only [D, F04InitialDerivative.variational, zero_sub, abs_neg, abs_of_nonneg ht0] using hh
      have hchain := ((hf₀.differentiable (by norm_num)) (F04Flow.flow F 0 t z)).hasFDerivAt.comp z hd
      have hchain' : fderiv ℝ (prescribedTransport F f₀ t) z =
          (fderiv ℝ f₀ (F04Flow.flow F 0 t z)).comp D := hchain.fderiv
      have he1 : 1 ≤ Real.exp ((J : ℝ)*t) := Real.one_le_exp_iff.mpr (by positivity)
      have hlocal : |prescribedTransport F f₀ t z| + ‖fderiv ℝ (prescribedTransport F f₀ t) z‖ ≤
          M₀ * F05WeightLogDisplacement.phaseWeight W (F04Flow.flow F 0 t z) *
            Real.exp ((J : ℝ)*t) := by
        rw [hchain']
        change |f₀ (F04Flow.flow F 0 t z)| + ‖_‖ ≤ _
        calc
          _ ≤ |f₀ (F04Flow.flow F 0 t z)| * Real.exp ((J : ℝ)*t) +
              ‖fderiv ℝ f₀ (F04Flow.flow F 0 t z)‖ * Real.exp ((J : ℝ)*t) :=
            add_le_add (le_mul_of_one_le_right (abs_nonneg _) he1)
              ((ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_left hn (norm_nonneg _)))
          _ = (|f₀ (F04Flow.flow F 0 t z)| + ‖fderiv ℝ f₀ (F04Flow.flow F 0 t z)‖) *
              Real.exp ((J : ℝ)*t) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hinit _) (Real.exp_pos _).le
      have hrate : K*V+(J : ℝ) ≤ C*(1+(B : ℝ)+(L : ℝ)) := by
        change K*(A*(1+(B : ℝ)))+A*(1+(L : ℝ)) ≤ ((K+1)*A+1)*(1+(B : ℝ)+(L : ℝ))
        nlinarith [mul_nonneg (mul_nonneg hK hA.le) L.coe_nonneg,
          mul_nonneg hA.le B.coe_nonneg]
      have hexp : Real.exp (K*V*t) * Real.exp ((J : ℝ)*t) ≤
          Real.exp (C*(1+(B : ℝ)+(L : ℝ))*δ) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        calc
          _ = (K*V+(J : ℝ))*t := by ring
          _ ≤ (C*(1+(B : ℝ)+(L : ℝ)))*t := mul_le_mul_of_nonneg_right hrate ht0
          _ ≤ _ := mul_le_mul_of_nonneg_left htδ (by positivity)
      calc
        _ ≤ M₀ * (Real.exp (K*V*t) * F05WeightLogDisplacement.phaseWeight W z) *
            Real.exp ((J : ℝ)*t) := hlocal.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' hM₀) (Real.exp_pos _).le)
        _ = (M₀ * F05WeightLogDisplacement.phaseWeight W z) *
            (Real.exp (K*V*t)*Real.exp ((J : ℝ)*t)) := by ring
        _ ≤ (M₀ * F05WeightLogDisplacement.phaseWeight W z) *
            Real.exp (C*(1+(B : ℝ)+(L : ℝ))*δ) := mul_le_mul_of_nonneg_left hexp
          (mul_nonneg hM₀ ((F05WeightLogDisplacement.phaseWeight_positive_contDiff W).2 z).le)
    let M : ℝ := 2*M₀+1
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hMinit : M₀ ≤ M := by dsimp [M]; linarith
    obtain ⟨B, L, hfieldsmall⟩ := hfields M hM
    let R : ℝ := C*(1+(B : ℝ)+(L : ℝ))
    have hR : 0 < R := by dsimp [R]; positivity
    let δ : ℝ := min 1 (Real.log 2 / R)
    have hδ : 0 < δ := lt_min (by norm_num) (div_pos (Real.log_pos (by norm_num)) hR)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hexp : Real.exp (C*(1+(B : ℝ)+(L : ℝ))*δ) ≤ 2 := by
      have hx : R*δ ≤ Real.log 2 := by
        simpa only [mul_comm] using (le_div_iff₀ hR).mp (min_le_right 1 (Real.log 2 / R))
      exact (Real.exp_le_exp.mpr hx).trans_eq (Real.exp_log (by norm_num))
    refine ⟨δ, M, B, L, hδ, hδ1, hM, ?_⟩
    intro f₀ hf₀ hn₀ hi₀
    let P (U : Distribution) : Prop :=
      ContDiff ℝ 1 (fun q : ℝ × Phase => U q.1 q.2) ∧
      (∀ t ∈ Set.Icc 0 δ, ∀ z : Phase, |U t z| + ‖fderiv ℝ (U t) z‖ ≤ M*F05WeightLogDisplacement.phaseWeight W z) ∧
      (∀ t ∈ Set.Icc 0 δ, ∀ z : Phase, 0 ≤ U t z) ∧
      (∀ z : Phase, U 0 z = f₀ z)
    have hcontrol (U : Distribution) (hU : P U) : FixedDensityControl W δ M U := by
      refine ⟨hM, ?_, hU.1.continuous.continuousOn, ?_, hU.2.1⟩
      · intro t _
        exact hU.1.comp (contDiff_const.prodMk contDiff_id)
      · let I : Phase →L[ℝ] (ℝ × Phase) := (0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase)
        have heq (q : ℝ × Phase) : fderiv ℝ (U q.1) q.2 =
            (fderiv ℝ (fun p : ℝ × Phase => U p.1 p.2) q).comp I := by
          have hd := (((hU.1.differentiable (by norm_num)) q).hasFDerivAt).comp q.2
            ((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) q.2))
          exact hd.fderiv
        have hc := (hU.1.continuous_fderiv (by norm_num)).clm_comp (continuous_const (y := I))
        simpa only [← heq] using hc.continuousOn
    have hbase : P (fun _ z => f₀ z) := by
      refine ⟨hf₀.comp contDiff_snd, ?_, fun _ _ z => hn₀ z, fun _ => rfl⟩
      intro t ht z
      exact (hi₀ z).trans (mul_le_mul_of_nonneg_right hMinit ((F05WeightLogDisplacement.phaseWeight_positive_contDiff W).2 z).le)
    have hstep (U : Distribution) (hU : P U) :
        ∃ F : F04Flow.GlobalField Phase,
          (∀ t z, F.toFun t z = clampedFixedField d (electricField (physicalPull d U)) δ t z) ∧
          (∀ t, ContDiff ℝ 1 (F.toFun t)) ∧
          Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) ∧
          P (prescribedTransport F f₀) := by
      have he := hfieldsmall δ hδ.le hδ1 U (hcontrol U hU)
      obtain ⟨a, ha, ha4, hpackage⟩ := hpackage δ hδ.le hδ1
      obtain ⟨F, hF, hFs, hFc, hFD, hDn, hFK, hVn⟩ := hpackage d (electricField (physicalPull d U)) B L he
      have hD (t : ℝ) (z : Phase) : ‖fderiv ℝ (F.toFun t) z‖ ≤ A*(1+(L : ℝ)) :=
        (hDn t z).trans (mul_le_mul_of_nonneg_right ha4 (by positivity))
      have hV (t : ℝ) (z : Phase) : ‖F.toFun t z‖ ≤ A*(1+(B : ℝ)) :=
        (hVn t z).trans (mul_le_mul_of_nonneg_right ha4 (by positivity))
      have hbackC := hback F (fun t => (hFc t).differentiable (by norm_num)) hFD
        ⟨A*(1+(L : ℝ)), by positivity⟩ hD
      have hreg : ContDiff ℝ 1 (fun q : ℝ × Phase => prescribedTransport F f₀ q.1 q.2) := hf₀.comp hbackC
      refine ⟨F, hF, hFc, hFD, hreg, ?_, fun _ _ z => hn₀ _, ?_⟩
      · intro t ht z
        have hb := hestimate δ hδ.le B L F (fun t => (hFc t).differentiable (by norm_num)) hFD hD hV f₀ hf₀ hi₀ t ht z
        have hw := ((F05WeightLogDisplacement.phaseWeight_positive_contDiff W).2 z).le
        calc
          _ ≤ (M₀*F05WeightLogDisplacement.phaseWeight W z)*Real.exp (C*(1+(B : ℝ)+(L : ℝ))*δ) := hb
          _ ≤ (M₀*F05WeightLogDisplacement.phaseWeight W z)*2 := mul_le_mul_of_nonneg_left hexp (mul_nonneg hM₀ hw)
          _ ≤ M*F05WeightLogDisplacement.phaseWeight W z := by dsimp [M]; nlinarith
      · intro z
        simp [prescribedTransport, F04Flow.flow_initial]
    let Q := {U : Distribution // P U}
    let chooseField (U : Q) := Classical.choose (hstep U.1 U.2)
    have hchoice (U : Q) := Classical.choose_spec (hstep U.1 U.2)
    let step (U : Q) : Q := ⟨prescribedTransport (chooseField U) f₀, (hchoice U).2.2.2⟩
    let seq : ℕ → Q := Nat.rec ⟨fun _ z => f₀ z, hbase⟩ (fun _ U => step U)
    refine ⟨fun n => (seq n).1, fun n => chooseField (seq n), fun _ _ => rfl, ?_⟩
    intro n
    have hUn := (seq n).2
    have hGn := hchoice (seq n)
    refine ⟨hcontrol _ hUn, hUn.1.contDiffOn, hUn.2.2.1, hUn.2.2.2,
      hfieldsmall δ hδ.le hδ1 _ (hcontrol _ hUn), hGn.1, hGn.2.1, hGn.2.2.1, fun _ _ => rfl⟩
  have actual_field_difference_bound (W : Weights) (H : ℝ) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : Dynamics) (δ : ℝ), δ ∈ Set.Icc 0 H →
      ∀ (F G : Distribution) (M₁ M₂ : ℝ),
        (∀ t ∈ Set.Icc 0 δ, Measurable (F t)) →
        (∀ t ∈ Set.Icc 0 δ, Measurable (G t)) →
        Bound0 W δ F M₁ → Bound0 W δ G M₂ →
        ∀ D : ℝ, Dist0 W δ F G D → ∀ t ∈ Set.Icc 0 δ, ∀ x : Space,
          Integrable (fun p : Space => physicalPull d F t (x, p)) ∧
          Integrable (fun p : Space => physicalPull d G t (x, p)) ∧
          Integrable (fun y : Space => density (physicalPull d F) t y • coulomb (x - y)) ∧
          Integrable (fun y : Space => density (physicalPull d G) t y • coulomb (x - y)) ∧
          ‖electricField (physicalPull d F) t x -
            electricField (physicalPull d G) t x‖ ≤ C * D  := by
    obtain ⟨C₀,hC₀,hmajor⟩ := transported_density_majorant W H hH
    have hα : 1 < densityExponent W := by
      have hm : 1 < min W.a 3 := lt_min W.a_gt (by norm_num)
      dsimp [densityExponent]
      linarith
    let A : Weights := ⟨densityExponent W,W.b,0,hα,W.b_gt,le_rfl⟩
    let K : ℝ := |8 * Real.pi * ∫ r in Set.Ici (0:ℝ), spatialProfile A r|
    have hK : 0 ≤ K := abs_nonneg _
    let C : ℝ := C₀*(K+1)+1
    have hC : 0 < C := by dsimp [C]; positivity
    refine ⟨C,hC,?_⟩
    intro d δ hδ F G M₁ M₂ hFm hGm hF hG D hDist t ht x
    have htH : t ∈ Set.Icc 0 H := ⟨ht.1,ht.2.trans hδ.2⟩
    have hdata (U : Distribution) (m : ℝ) (hm : 0 ≤ m) (hUm : Measurable (U t))
        (hUb : ∀ z : Phase, |U t z| ≤ m * F05WeightLogDisplacement.phaseWeight W z) :
        (∀ x : Space, Integrable (fun p : Space => physicalPull d U t (x,p))) ∧
        (∀ x : Space, Integrable (fun y : Space => density (physicalPull d U) t y • coulomb (x-y))) ∧
        ∀ x : Space, ‖electricField (physicalPull d U) t x‖ ≤ C₀*m*K := by
      have hpmeas : Measurable (physicalPull d U t) := by
        cases d with
        | relativistic => exact hUm
        | nonrelativistic =>
          exact hUm.comp (show Continuous (fun z : Phase => (z.1-t • z.2,z.2)) by fun_prop).measurable
      let τ : ℝ := match d with
        | .relativistic => 0
        | .nonrelativistic => t
      have hτ : τ ∈ Set.Icc 0 H := by cases d <;> simp only [τ]; exact ⟨le_rfl,hH⟩; exact htH
      have henv (z : Phase) : |physicalPull d U t z| ≤ m * transportedWeight W d τ z := by
        cases d with
        | relativistic => simpa [physicalPull,transportedWeight,τ,F05WeightLogDisplacement.phaseWeight] using hUb z
        | nonrelativistic =>
          simpa [physicalPull,transportedWeight,velocity,τ,F05WeightLogDisplacement.phaseWeight]
            using hUb (z.1-t • z.2,z.2)
      have hρ := hmajor d τ hτ (physicalPull d U t) m hpmeas hm henv
      have hmom (x : Space) : Integrable (fun p : Space => physicalPull d U t (x,p)) := (hρ x).1
      have hden (y : Space) : |density (physicalPull d U) t y| ≤ C₀*m*spatialWeight A y := by
        simpa [density,spatialWeight,A] using (hρ y).2
      have hrmeas : Measurable (density (physicalPull d U) t) :=
        hpmeas.stronglyMeasurable.integral_prod_right'.measurable
      have hkmeas : Measurable coulomb := by unfold coulomb; fun_prop
      have hrad (x : Space) := spatialWeight_coulomb_majorant A x
      have hcoul (x : Space) : Integrable (fun y : Space => density (physicalPull d U) t y • coulomb (x-y)) := by
        apply ((hrad x).1.const_mul (C₀*m)).mono'
          (hrmeas.smul (hkmeas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
        apply ae_of_all
        intro y
        change ‖density (physicalPull d U) t y • coulomb (x-y)‖ ≤
          (C₀*m)*(spatialWeight A y / ‖x-y‖^2)
        rw [norm_smul,Real.norm_eq_abs,F03Kernel.norm_coulomb]
        exact (mul_le_mul_of_nonneg_right (hden y) (by positivity)).trans_eq (by ring)
      refine ⟨hmom,hcoul,?_⟩
      intro x
      change ‖∫ y : Space, density (physicalPull d U) t y • coulomb (x-y)‖ ≤ _
      calc
        _ ≤ ∫ y : Space, ‖density (physicalPull d U) t y • coulomb (x-y)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y : Space, (C₀*m)*(spatialWeight A y / ‖x-y‖^2) := by
          apply integral_mono (hcoul x).norm ((hrad x).1.const_mul _)
          intro y
          change ‖density (physicalPull d U) t y • coulomb (x-y)‖ ≤
            (C₀*m)*(spatialWeight A y / ‖x-y‖^2)
          rw [norm_smul,Real.norm_eq_abs,F03Kernel.norm_coulomb]
          exact (mul_le_mul_of_nonneg_right (hden y) (by positivity)).trans_eq (by ring)
        _ = (C₀*m)*∫ y : Space, spatialWeight A y / ‖x-y‖^2 := integral_const_mul _ _
        _ ≤ (C₀*m)*K := mul_le_mul_of_nonneg_left
          ((hrad x).2.trans (le_abs_self _)) (mul_nonneg hC₀.le hm)
    obtain ⟨hFm₁,hFc,hFn⟩ := hdata F M₁ hF.1 (hFm t ht) (hF.2 t ht)
    obtain ⟨hGm₂,hGc,hGn⟩ := hdata G M₂ hG.1 (hGm t ht) (hG.2 t ht)
    let U : Distribution := fun t z => F t z-G t z
    obtain ⟨hUm,hUc,hUn⟩ := hdata U D hDist.1 ((hFm t ht).sub (hGm t ht)) (hDist.2 t ht)
    have hpull (s : ℝ) (z : Phase) : physicalPull d U s z = physicalPull d F s z-physicalPull d G s z := by
      cases d <;> rfl
    have hρsub (y : Space) : density (physicalPull d U) t y =
        density (physicalPull d F) t y-density (physicalPull d G) t y := by
      simp only [density,hpull]
      exact integral_sub (hFm₁ y) (hGm₂ y)
    have hfieldsub : electricField (physicalPull d U) t x =
        electricField (physicalPull d F) t x-electricField (physicalPull d G) t x := by
      simp only [electricField,hρsub,sub_smul]
      exact integral_sub (hFc x) (hGc x)
    refine ⟨hFm₁ x,hGm₂ x,hFc x,hGc x,?_⟩
    rw [← hfieldsub]
    have hcoef : C₀*K ≤ C := by dsimp [C]; nlinarith
    exact (hUn x).trans (by nlinarith [mul_le_mul_of_nonneg_right hcoef hDist.1])
  have actual_iterates_geometric (W : Weights) (d : Dynamics) (δ M : ℝ)
    (B L : NNReal) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hM : 0 ≤ M) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ δ ∧
      ∀ (f₀ : Phase → ℝ) (U : ℕ → Distribution)
        (G : ℕ → F04Flow.GlobalField Phase),
        UniformIterationData W d δ M B L f₀ U G →
        ∀ n : ℕ, Dist0 W τ (U (n + 1)) (U n) (2 * M * (1 / 2 : ℝ) ^ n)  := by
    have hδrange : δ ∈ Set.Icc 0 1 := ⟨hδ.le,hδ1⟩
    have htransport
        (W : Weights) (H M : ℝ) (B L : NNReal) (hH : 0 ≤ H) (hM : 0 ≤ M) :
        ∃ C : ℝ, 0 < C ∧ ∀ (d : Dynamics) (δ : ℝ), δ ∈ Set.Icc 0 H →
          ∀ (E Ê : ℝ → Space → Space),
            F04PhaseClamp.PrescribedSlab H E B L →
            F04PhaseClamp.PrescribedSlab H Ê B L →
            ∀ (F Fhat : F04Flow.GlobalField Phase),
              (∀ (t : ℝ) (z : Phase), F.toFun t z = clampedFixedField d E H t z) →
              (∀ (t : ℝ) (z : Phase), Fhat.toFun t z = clampedFixedField d Ê H t z) →
              (∀ t : ℝ, Differentiable ℝ (F.toFun t)) →
              Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) →
              (∀ t : ℝ, Differentiable ℝ (Fhat.toFun t)) →
              Continuous (fun q : ℝ × Phase => fderiv ℝ (Fhat.toFun q.1) q.2) →
              ∀ f₀ : Phase → ℝ, ContDiff ℝ 1 f₀ →
                Bound1 W δ (prescribedTransport F f₀) M →
                Bound1 W δ (prescribedTransport Fhat f₀) M →
                ∀ D : ℝ, 0 ≤ D →
                  (∀ t ∈ Set.Icc 0 δ, ∀ x : Space, ‖E t x - Ê t x‖ ≤ D) →
                  Dist0 W δ (prescribedTransport F f₀) (prescribedTransport Fhat f₀)
                    (C * δ * D) := by
      obtain ⟨K,hK,hweight⟩ := F05WeightLogDisplacement.phaseWeight_displacement W
      have hreg : ∃ A : ℝ, 0 < A ∧ ∀ (d : Dynamics) (E : ℝ → Space → Space) (B L : NNReal),
          F04PhaseClamp.PrescribedSlab H E B L →
          ∀ F : F04Flow.GlobalField Phase,
            (∀ t z, F.toFun t z = clampedFixedField d E H t z) →
            (∀ t z, ‖fderiv ℝ (F.toFun t) z‖ ≤ A * (1 + (L : ℝ))) ∧
            (∀ t z, ‖F.toFun t z‖ ≤ A * (1 + (B : ℝ))) := by
        have hpackage : ∃ C : ℝ, 0 < C ∧ ∀ (d : Dynamics) (E : ℝ → Space → Space) (B L : NNReal),
          F04PhaseClamp.PrescribedSlab H E B L →
          ∃ F : F04Flow.GlobalField Phase,
            (∀ (t : ℝ) (z : Phase), F.toFun t z = clampedFixedField d E H t z) ∧
            (∀ t ∈ Set.Icc 0 H, ∀ z : Phase, F.toFun t z = fixedField d E t z) ∧
            (∀ t : ℝ, ContDiff ℝ 1 (F.toFun t)) ∧
            Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) ∧
            (∀ (t : ℝ) (z : Phase), ‖fderiv ℝ (F.toFun t) z‖ ≤ C * (1 + (L : ℝ))) ∧
            (F.K : ℝ) ≤ C * (1 + (L : ℝ)) ∧
            (∀ (t : ℝ) (z : Phase), ‖F.toFun t z‖ ≤ C * (1 + (B : ℝ))) := by
          let C : ℝ := (1 + H) ^ 2
          have hC : 1 ≤ C := by dsimp [C]; nlinarith
          refine ⟨C, by linarith, ?_⟩
          intro d E B L hE
          have hc := F04PhaseClamp.clampTime_properties H hH
          have he := F04PhaseClamp.clampedField_properties H E B L hE
          let τ := F04PhaseClamp.clampTime H
          let e := F04PhaseClamp.clampedField E H
          have ht (t : ℝ) : |τ t| ≤ H := by
            rw [abs_of_nonneg (hc.2.1 t).1]
            exact (hc.2.1 t).2
          have hp (f : ℝ → Phase → Phase)
              (hf : Continuous (fun q : ℝ × Phase => f q.1 q.2))
              (hd : ∀ t, Differentiable ℝ (f t))
              (hD : Continuous (fun q : ℝ × Phase => fderiv ℝ (f q.1) q.2))
              (hn : ∀ t z, ‖fderiv ℝ (f t) z‖ ≤ C * (1 + (L : ℝ)))
              (hv : ∀ t z, ‖f t z‖ ≤ C * (1 + (B : ℝ)))
              (heq : ∀ t z, f t z = clampedFixedField d E H t z) :
              ∃ F : F04Flow.GlobalField Phase,
                (∀ t z, F.toFun t z = clampedFixedField d E H t z) ∧
                (∀ t ∈ Set.Icc 0 H, ∀ z, F.toFun t z = fixedField d E t z) ∧
                (∀ t, ContDiff ℝ 1 (F.toFun t)) ∧
                Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) ∧
                (∀ t z, ‖fderiv ℝ (F.toFun t) z‖ ≤ C * (1 + (L : ℝ))) ∧
                (F.K : ℝ) ≤ C * (1 + (L : ℝ)) ∧
                (∀ t z, ‖F.toFun t z‖ ≤ C * (1 + (B : ℝ))) := by
            let K : NNReal := ⟨C * (1 + (L : ℝ)), by positivity⟩
            have hlip (t : ℝ) : LipschitzWith K (f t) := by
              apply lipschitzWith_of_nnnorm_fderiv_le (hd t)
              intro z
              exact_mod_cast hn t z
            refine ⟨⟨f, hf, K, hlip⟩, heq, ?_, ?_, hD, hn, le_rfl, hv⟩
            · intro t htt z
              change f t z = _
              rw [heq, clampedFixedField, hc.2.2 t htt]
            · intro t
              exact contDiff_one_iff_fderiv.mpr ⟨hd t, hD.comp (continuous_const.prodMk continuous_id)⟩
          cases d with
          | relativistic =>
            let f := F04PhaseClamp.phaseField Dynamics.relativistic e
            have hd (t : ℝ) (z : Phase) := F04PhaseClamp.phaseField_hasFDerivAt Dynamics.relativistic e t (he.2.1 t) z
            have hj := F04PhaseClamp.phaseField_joint_continuity Dynamics.relativistic e he.1 he.2.2.1
            have hl := F04PhaseClamp.phaseField_lipschitz Dynamics.relativistic e L he.2.1 he.2.2.2.2.1
            apply hp f hj.1 (fun t z => (hd t z).1.differentiableAt)
            · convert hj.2 using 1
              funext q
              exact (hd q.1 q.2).2
            · intro t z
              rw [(hd t z).2]
              exact (hl.1 t z).trans (by
                change max (1 : ℝ) (L : ℝ) ≤ C * (1 + (L : ℝ))
                apply max_le <;> nlinarith [L.coe_nonneg])
            · intro t z
              apply max_le
              · exact (F04Velocity.norm_velocity_relativistic_le_one z.2).trans (by nlinarith [B.coe_nonneg])
              · exact (he.2.2.2.1 t z.1).trans (by nlinarith [B.coe_nonneg])
            · intro t z; rfl
          | nonrelativistic =>
            let S (t : ℝ) : Phase →L[ℝ] Space :=
              (ContinuousLinearMap.fst ℝ Space Space) + τ t • (ContinuousLinearMap.snd ℝ Space Space)
            let O (t : ℝ) : Space →L[ℝ] Phase :=
              ((-τ t) • ContinuousLinearMap.id ℝ Space).prod (ContinuousLinearMap.id ℝ Space)
            let f (t : ℝ) (z : Phase) : Phase := O t (e t (S t z))
            let D (t : ℝ) (z : Phase) : Phase →L[ℝ] Phase :=
              (O t).comp ((fderiv ℝ (e t) (S t z)).comp (S t))
            have hs : Continuous S := by
              exact continuous_const.add (hc.1.smul continuous_const)
            have ho : Continuous O := by
              exact (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := Space) (F := Space) (G := Space) ℝ).continuous.comp
                ((hc.1.neg.smul continuous_const).prodMk continuous_const)
            have hmap : Continuous (fun q : ℝ × Phase => (q.1, S q.1 q.2)) :=
              continuous_fst.prodMk ((hs.comp continuous_fst).clm_apply continuous_snd)
            have hfc : Continuous (fun q : ℝ × Phase => f q.1 q.2) :=
              (ho.comp continuous_fst).clm_apply (he.1.comp hmap)
            have hfd (t : ℝ) (z : Phase) : HasFDerivAt (f t) (D t z) z :=
              (O t).hasFDerivAt.comp z (((he.2.1 t) (S t z)).hasFDerivAt.comp z (S t).hasFDerivAt)
            have hDc : Continuous (fun q : ℝ × Phase => D q.1 q.2) :=
              (ho.comp continuous_fst).clm_comp ((he.2.2.1.comp hmap).clm_comp (hs.comp continuous_fst))
            have hsn (t : ℝ) : ‖S t‖ ≤ 1 + H := by
              calc
                ‖S t‖ ≤ ‖ContinuousLinearMap.fst ℝ Space Space‖ +
                    ‖τ t • ContinuousLinearMap.snd ℝ Space Space‖ := norm_add_le _ _
                _ ≤ 1 + |τ t| * 1 := add_le_add (ContinuousLinearMap.norm_fst_le ..)
                  (by
                    rw [norm_smul, Real.norm_eq_abs]
                    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ..) (abs_nonneg _))
                _ ≤ 1 + H := by simpa using ht t
            have hon (t : ℝ) : ‖O t‖ ≤ 1 + H := by
              rw [ContinuousLinearMap.opNorm_prod]
              apply max_le
              · calc
                  _ ≤ ‖-τ t‖ * ‖ContinuousLinearMap.id ℝ Space‖ := norm_smul_le _ _
                  _ ≤ H * 1 := mul_le_mul (by simpa using ht t) (ContinuousLinearMap.norm_id_le) (norm_nonneg _) hH
                  _ ≤ 1 + H := by linarith
              · exact (ContinuousLinearMap.norm_id_le).trans (by linarith)
            apply hp f hfc (fun t z => (hfd t z).differentiableAt)
            · convert hDc using 1
              funext q
              exact (hfd q.1 q.2).fderiv
            · intro t z
              rw [(hfd t z).fderiv]
              calc
                ‖D t z‖ ≤ ‖O t‖ * (‖fderiv ℝ (e t) (S t z)‖ * ‖S t‖) :=
                  (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
                _ ≤ (1 + H) * ((L : ℝ) * (1 + H)) := mul_le_mul (hon t)
                  (mul_le_mul (he.2.2.2.2.1 t (S t z)) (hsn t) (norm_nonneg _) L.coe_nonneg)
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
                _ ≤ C * (1 + (L : ℝ)) := by dsimp [C]; nlinarith [sq_nonneg (1 + H)]
            · intro t z
              calc
                ‖f t z‖ ≤ ‖O t‖ * ‖e t (S t z)‖ := (O t).le_opNorm _
                _ ≤ (1 + H) * (B : ℝ) := mul_le_mul (hon t) (he.2.2.2.1 t (S t z)) (norm_nonneg _) (by positivity)
                _ ≤ C * (1 + (B : ℝ)) := by dsimp [C]; nlinarith [B.coe_nonneg, mul_nonneg hH B.coe_nonneg]
            · intro t z
              rfl
        obtain ⟨A,hA,hreg⟩ := hpackage
        refine ⟨A,hA,?_⟩
        intro d E B L hE F hF
        obtain ⟨F',heq,hslab,hc1,hjoint,hder,hK,hval⟩ := hreg d E B L hE
        have hequal : F.toFun = F'.toFun := by
          funext t z
          exact (hF t z).trans (heq t z).symm
        rw [hequal]
        exact ⟨hder,hval⟩
  
      obtain ⟨A,hA,hbounds⟩ := hreg
      let V : ℝ := A*(1+(B : ℝ))
      let J : NNReal := ⟨A*(1+(L : ℝ))+1, by positivity⟩
      let Q : ℝ := 1+H
      let R : ℝ := V*H
      let C : ℝ := 1 + M * Real.exp (K*R) * Q * Real.exp ((J:ℝ)*H)
      have hV : 0 ≤ V := by dsimp [V]; positivity
      have hJ : 0 < (J:ℝ) := by change 0 < A*(1+(L:ℝ))+1; positivity
      have hQ : 0 < Q := by dsimp [Q]; linarith
      have hR : 0 ≤ R := mul_nonneg hV hH
      have hC : 0 < C := by dsimp [C]; positivity
      refine ⟨C,hC,?_⟩
      intro d δ hδ E Ê hE hÊ F Fhat hF hFhat hdF hDF hdFhat hDFhat f₀ hf₀ hU hVhat D hD herror
      obtain ⟨hder,hvel⟩ := hbounds d E B L hE F hF
      obtain ⟨hderhat,hvelhat⟩ := hbounds d Ê B L hÊ Fhat hFhat
      have hLip (u : ℝ) : LipschitzWith J (F.toFun u) := by
        apply lipschitzWith_of_nnnorm_fderiv_le (hdF u)
        intro z
        have hh : ‖fderiv ℝ (F.toFun u) z‖ ≤ (J:ℝ) := (hder u z).trans (by change A*(1+(L:ℝ)) ≤ A*(1+(L:ℝ))+1; linarith)
        exact_mod_cast hh
      have hfielddiff (u : ℝ) (hu : u ∈ Set.Icc 0 δ) (y : Phase) :
          ‖F.toFun u y - Fhat.toFun u y‖ ≤ Q*D := by
        have huH : u ∈ Set.Icc 0 H := ⟨hu.1, hu.2.trans hδ.2⟩
        simp only [hF, hFhat, clampedFixedField,
          (F04PhaseClamp.clampTime_properties H hH).2.2 u huH]
        cases d with
        | relativistic =>
          simpa [fixedField] using (herror u hu y.1).trans
            (show D ≤ Q*D by dsimp [Q]; nlinarith)
        | nonrelativistic =>
          change max ‖-u • E u (y.1+u • y.2) - -u • Ê u (y.1+u • y.2)‖
            ‖E u (y.1+u • y.2) - Ê u (y.1+u • y.2)‖ ≤ Q*D
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hu.1]
          apply max_le
          · exact (mul_le_mul_of_nonneg_left (herror u hu _) hu.1).trans
              (mul_le_mul_of_nonneg_right (show u ≤ Q by dsimp [Q]; linarith [huH.2]) hD)
          · exact (herror u hu _).trans (show D ≤ Q*D by dsimp [Q]; nlinarith)
      have hinit (y : Phase) : ‖fderiv ℝ f₀ y‖ ≤ M * F05WeightLogDisplacement.phaseWeight W y := by
        have hh := hU.2 0 ⟨le_rfl,hδ.1⟩ y
        have hi : prescribedTransport F f₀ 0 = f₀ := by
          funext y
          simp [prescribedTransport,F04Flow.flow_initial]
        rw [hi] at hh
        exact (le_add_of_nonneg_left (abs_nonneg (f₀ y))).trans hh
      refine ⟨mul_nonneg (mul_nonneg hC.le hδ.1) hD, ?_⟩
      intro t ht z
      have htH : t ≤ H := ht.2.trans hδ.2
      have hdisp (G : F04Flow.GlobalField Phase) (hv : ∀ u y, ‖G.toFun u y‖ ≤ V) :
          ‖F04Flow.flow G 0 t z-z‖ ≤ R := by
        have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (s := Set.univ) (f := fun u => F04Flow.flow G u t z)
          (f' := fun u => G.toFun u (F04Flow.flow G u t z))
          (fun u _ => ((F04Flow.flow_trajectory G t z).2 u).hasDerivWithinAt)
          (fun u _ => hv u _) convex_univ (Set.mem_univ t) (Set.mem_univ 0)
        have hh' : ‖F04Flow.flow G 0 t z-z‖ ≤ V*t := by
          simpa only [F04Flow.flow_initial, zero_sub, norm_neg, Real.norm_eq_abs,
            abs_of_nonneg ht.1] using hh
        exact hh'.trans (mul_le_mul_of_nonneg_left htH hV)
      have hx := hdisp F hvel
      have hy := hdisp Fhat hvelhat
      have hlabels : ‖F04Flow.flow Fhat 0 t z-F04Flow.flow F 0 t z‖ ≤
          Q*D*t*Real.exp ((J:ℝ)*H) := by
        let X : ℝ → Phase := fun u => F04Flow.flow F (t-u) t z
        let Y : ℝ → Phase := fun u => F04Flow.flow Fhat (t-u) t z
        have hX (u : ℝ) : HasDerivAt X (-F.toFun (t-u) (X u)) u := by
          have hs : HasDerivAt (fun r : ℝ => t-r) (-1) u := by
            convert! (hasDerivAt_const u t).sub (hasDerivAt_id u) using 1
            all_goals simp
          convert! ((F04Flow.flow_trajectory F t z).2 (t-u)).scomp u hs using 1
          all_goals simp [X]
        have hY (u : ℝ) : HasDerivAt Y (-Fhat.toFun (t-u) (Y u)) u := by
          have hs : HasDerivAt (fun r : ℝ => t-r) (-1) u := by
            convert! (hasDerivAt_const u t).sub (hasDerivAt_id u) using 1
            all_goals simp
          convert! ((F04Flow.flow_trajectory Fhat t z).2 (t-u)).scomp u hs using 1
          all_goals simp [Y]
        have hg := dist_le_of_approx_trajectories_ODE
          (v := fun u y => -F.toFun (t-u) y) (K := J) (a := 0) (b := t)
          (f := X) (g := Y) (f' := fun u => -F.toFun (t-u) (X u))
          (g' := fun u => -Fhat.toFun (t-u) (Y u)) (εf := 0) (εg := Q*D) (δ := 0)
          (fun u => (hLip (t-u)).neg)
          (fun u _ => (hX u).continuousAt.continuousWithinAt)
          (fun u _ => (hX u).hasDerivWithinAt) (by intro u hu; simp)
          (fun u _ => (hY u).continuousAt.continuousWithinAt)
          (fun u _ => (hY u).hasDerivWithinAt) (by
            intro u hu
            rw [dist_neg_neg, dist_eq_norm, norm_sub_rev]
            exact hfielddiff (t-u) ⟨by linarith [hu.2], by linarith [hu.1,ht.2]⟩ _)
          (by simp [X,Y,F04Flow.flow_initial]) t ⟨ht.1,le_rfl⟩
        have hgb : gronwallBound 0 (J:ℝ) (Q*D) t ≤ Q*D*t*Real.exp ((J:ℝ)*H) := by
          have he : Real.exp ((J:ℝ)*t)-1 ≤ ((J:ℝ)*t)*Real.exp ((J:ℝ)*t) := by
            have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-((J:ℝ)*t)))
              (Real.exp_pos ((J:ℝ)*t)).le
            rw [← Real.exp_add] at hh
            simp only [neg_add_cancel, Real.exp_zero] at hh
            nlinarith
          simp only [gronwallBound_of_K_ne_0 hJ.ne', zero_mul, zero_add]
          calc
            _ ≤ (Q*D)/(J:ℝ)*(((J:ℝ)*t)*Real.exp ((J:ℝ)*t)) :=
              mul_le_mul_of_nonneg_left he (by positivity)
            _ = Q*D*t*Real.exp ((J:ℝ)*t) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htH hJ.le))
              (mul_nonneg (mul_nonneg hQ.le hD) ht.1)
        have hg' : ‖F04Flow.flow Fhat 0 t z-F04Flow.flow F 0 t z‖ ≤
            gronwallBound 0 (J:ℝ) (Q*D) t := by
          simpa [X,Y,dist_eq_norm,norm_sub_rev] using hg
        exact hg'.trans hgb
      have hgrad (y : Phase) (hy : y ∈ Metric.closedBall z R) :
          ‖fderiv ℝ f₀ y‖ ≤ M * Real.exp (K*R) * F05WeightLogDisplacement.phaseWeight W z := by
        have hdist : ‖y-z‖ ≤ R := by simpa [Metric.mem_closedBall,dist_eq_norm] using hy
        exact (hinit y).trans (by
          calc
            _ ≤ M * (Real.exp (K*‖y-z‖) * F05WeightLogDisplacement.phaseWeight W z) :=
              mul_le_mul_of_nonneg_left (hweight z y) hM
            _ ≤ _ := by
              have hh := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdist hK))
                  ((F05WeightLogDisplacement.phaseWeight_positive_contDiff W).2 z).le) hM
              simpa only [mul_assoc] using hh)
      have hm := Convex.norm_image_sub_le_of_norm_fderiv_le
        (s := Metric.closedBall z R) (fun y _ => (hf₀.differentiable (by norm_num)) y)
        hgrad (convex_closedBall z R)
        (show F04Flow.flow F 0 t z ∈ Metric.closedBall z R by simpa [Metric.mem_closedBall,dist_eq_norm] using hx)
        (show F04Flow.flow Fhat 0 t z ∈ Metric.closedBall z R by simpa [Metric.mem_closedBall,dist_eq_norm] using hy)
      change |f₀ (F04Flow.flow F 0 t z)-f₀ (F04Flow.flow Fhat 0 t z)| ≤ _
      have hcoef : M*Real.exp (K*R)*Q*Real.exp ((J:ℝ)*H) ≤ C := by dsimp [C]; linarith
      calc
        _ = ‖f₀ (F04Flow.flow Fhat 0 t z)-f₀ (F04Flow.flow F 0 t z)‖ := by rw [Real.norm_eq_abs, abs_sub_comm]
        _ ≤ (M*Real.exp (K*R)*F05WeightLogDisplacement.phaseWeight W z) *
            ‖F04Flow.flow Fhat 0 t z-F04Flow.flow F 0 t z‖ := hm
        _ ≤ (M*Real.exp (K*R)*F05WeightLogDisplacement.phaseWeight W z) *
            (Q*D*t*Real.exp ((J:ℝ)*H)) := mul_le_mul_of_nonneg_left hlabels
              (by positivity [(F05WeightLogDisplacement.phaseWeight_positive_contDiff W).2 z])
        _ = (M*Real.exp (K*R)*Q*Real.exp ((J:ℝ)*H))*t*D*
            F05WeightLogDisplacement.phaseWeight W z := by ring
        _ ≤ C*δ*D*F05WeightLogDisplacement.phaseWeight W z := by
          apply mul_le_mul_of_nonneg_right _ ((F05WeightLogDisplacement.phaseWeight_positive_contDiff W).2 z).le
          apply mul_le_mul_of_nonneg_right _ hD
          exact mul_le_mul hcoef ht.2 ht.1 hC.le
    obtain ⟨Cₜ,hCₜ,htrans⟩ := htransport W δ M B L hδrange.1 hM
    obtain ⟨Cₑ,hCₑ,hfield⟩ := actual_field_difference_bound W δ hδrange.1
    let τ : ℝ := min δ ((2*Cₜ*Cₑ)⁻¹)
    have hprod : 0 < 2*Cₜ*Cₑ := by positivity
    have hτ : 0 < τ := lt_min hδ (inv_pos.mpr hprod)
    have hτδ : τ ≤ δ := min_le_left _ _
    have hsmall : Cₜ*τ*Cₑ ≤ (1/2:ℝ) := by
      have hh := mul_le_mul_of_nonneg_right (min_le_right δ ((2*Cₜ*Cₑ)⁻¹)) hprod.le
      rw [inv_mul_cancel₀ hprod.ne'] at hh
      change τ*(2*Cₜ*Cₑ) ≤ 1 at hh
      nlinarith
    refine ⟨τ,hτ,hτδ,?_⟩
    intro f₀ U G hU
    have hf₀ : ContDiff ℝ 1 f₀ := by
      have hi : U 0 0 = f₀ := funext (hU.zeroth 0)
      rw [← hi]
      exact (hU.control 0).c1 0 ⟨le_rfl,hδ.le⟩
    have htδ (t : ℝ) (ht : t ∈ Set.Icc 0 τ) : t ∈ Set.Icc 0 δ := ⟨ht.1,ht.2.trans hτδ⟩
    have hb1 (n : ℕ) : Bound1 W τ (U n) M :=
      ⟨hM,fun t ht z => (hU.control n).bound t (htδ t ht) z⟩
    have hb0 (n : ℕ) : Bound0 W τ (U n) M := by
      refine ⟨hM,?_⟩
      intro t ht z
      exact (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (U n t) z))).trans ((hb1 n).2 t ht z)
    have hm (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc 0 τ) : Measurable (U n t) :=
      ((hU.control n).c1 t (htδ t ht)).continuous.measurable
    have hs (n : ℕ) : U (n+1) = prescribedTransport (G n) f₀ := by
      funext t z
      exact hU.successor n t z
    have hbt (n : ℕ) : Bound1 W τ (prescribedTransport (G n) f₀) M := by
      rw [← hs n]
      exact hb1 (n+1)
    intro n
    induction n with
    | zero =>
      simp only [pow_zero,mul_one]
      refine ⟨by positivity,?_⟩
      intro t ht z
      calc
        |U (0+1) t z-U 0 t z| ≤ |U (0+1) t z|+|U 0 t z| := by
          simpa only [Real.norm_eq_abs] using norm_sub_le (U (0+1) t z) (U 0 t z)
        _ ≤ M*F05WeightLogDisplacement.phaseWeight W z+M*F05WeightLogDisplacement.phaseWeight W z :=
          add_le_add ((hb0 1).2 t ht z) ((hb0 0).2 t ht z)
        _ = 2*M*F05WeightLogDisplacement.phaseWeight W z := by ring
    | succ n ih =>
      let D : ℝ := 2*M*(1/2:ℝ)^n
      have hD : 0 ≤ D := ih.1
      have herr (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (x : Space) :
          ‖electricField (physicalPull d (U (n+1))) t x-
            electricField (physicalPull d (U n)) t x‖ ≤ Cₑ*D :=
        (hfield d τ ⟨hτ.le,hτδ⟩ (U (n+1)) (U n) M M
          (hm (n+1)) (hm n) (hb0 (n+1)) (hb0 n) D ih t ht x).2.2.2.2
      have hh := htrans d τ ⟨hτ.le,hτδ⟩
        (electricField (physicalPull d (U (n+1)))) (electricField (physicalPull d (U n)))
        (hU.field_control (n+1)) (hU.field_control n) (G (n+1)) (G n)
        (hU.field_eq (n+1)) (hU.field_eq n)
        (fun t => (hU.field_c1 (n+1) t).differentiable (by norm_num))
        (hU.field_derivative_continuous (n+1))
        (fun t => (hU.field_c1 n t).differentiable (by norm_num))
        (hU.field_derivative_continuous n) f₀ hf₀ (hbt (n+1)) (hbt n)
        (Cₑ*D) (mul_nonneg hCₑ.le hD) herr
      rw [hs (n+1),hs n]
      refine ⟨by positivity,?_⟩
      intro t ht z
      apply (hh.2 t ht z).trans
      apply mul_le_mul_of_nonneg_right _ ((F05WeightLogDisplacement.phaseWeight_positive_contDiff W).2 z).le
      calc
        Cₜ*τ*(Cₑ*D) = (Cₜ*τ*Cₑ)*D := by ring
        _ ≤ (1/2:ℝ)*D := mul_le_mul_of_nonneg_right hsmall hD
        _ = 2*M*(1/2:ℝ)^(n+1) := by dsimp [D]; rw [pow_succ]; ring
  have weighted_geometric_limit (W : Weights) (τ A : ℝ)
    (hτ : 0 ≤ τ) (hA : 0 ≤ A) (U : ℕ → Distribution) (f₀ : Phase → ℝ)
    (hc : ∀ n : ℕ, ContinuousOn (fun q : ℝ × Phase => U n q.1 q.2) (phaseSlab τ))
    (hn : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 τ, ∀ z : Phase, 0 ≤ U n t z)
    (hi : ∀ n : ℕ, ∀ z : Phase, U n 0 z = f₀ z)
    (hstep : ∀ n : ℕ, Dist0 W τ (U (n + 1)) (U n) (A * (1 / 2 : ℝ) ^ n)) :
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m →
      Dist0 W τ (U n) (U m) ε) ∧
    ∃ F : Distribution,
      ContinuousOn (fun q : ℝ × Phase => F q.1 q.2) (phaseSlab τ) ∧
      (∀ t ∈ Set.Icc 0 τ, ∀ z : Phase, 0 ≤ F t z) ∧
      (∀ z : Phase, F 0 z = f₀ z) ∧
      ∀ n : ℕ, Dist0 W τ (U n) F (2 * A * (1 / 2 : ℝ) ^ n)  := by
    have hbr (x : Space) : 1 ≤ bracket x := by
      unfold bracket
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])
    have hw (z : Phase) : 0 ≤ F05WeightLogDisplacement.phaseWeight W z ∧
        F05WeightLogDisplacement.phaseWeight W z ≤ 1 := by
      have hl : 1 ≤ logWeight (bracket z.1) := by
        unfold logWeight
        linarith [Real.log_nonneg (hbr z.1)]
      have h₁ := Real.rpow_nonneg (le_trans zero_le_one (hbr z.1)) (-W.a)
      have h₂ := Real.rpow_nonneg (le_trans zero_le_one hl) (-W.sigma)
      have h₃ := Real.rpow_nonneg (le_trans zero_le_one (hbr z.2)) (-W.b)
      have h₄ := Real.rpow_le_one_of_one_le_of_nonpos (hbr z.1) (by linarith [W.a_gt] : -W.a ≤ 0)
      have h₅ := Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr W.sigma_nonneg)
      have h₆ := Real.rpow_le_one_of_one_le_of_nonpos (hbr z.2) (by linarith [W.b_gt] : -W.b ≤ 0)
      dsimp [F05WeightLogDisplacement.phaseWeight, spatialWeight, momentumWeight, gamma]
      exact ⟨mul_nonneg (mul_nonneg h₁ h₂) h₃,
        mul_le_one₀ (mul_le_one₀ h₄ h₂ h₅) h₃ h₆⟩
    have hsteps (t : ℝ) (z : Phase) (ht : t ∈ Set.Icc 0 τ) (n : ℕ) :
        dist (U n t z) (U (n+1) t z) ≤
          (A * F05WeightLogDisplacement.phaseWeight W z) * (1/2:ℝ)^n := by
      simpa only [Real.dist_eq, abs_sub_comm, mul_assoc, mul_left_comm, mul_comm] using (hstep n).2 t ht z
    let F : Distribution := fun t z => limUnder atTop (fun n : ℕ => U n t z)
    have hconv (t : ℝ) (z : Phase) (ht : t ∈ Set.Icc 0 τ) :
        Tendsto (fun n : ℕ => U n t z) atTop (nhds (F t z)) := by
      exact (cauchySeq_of_le_geometric (1/2:ℝ) (A * F05WeightLogDisplacement.phaseWeight W z)
        (by norm_num) (hsteps t z ht)).tendsto_limUnder
    have htail (n : ℕ) : Dist0 W τ (U n) F (2*A*(1/2:ℝ)^n) := by
      refine ⟨by positivity, ?_⟩
      intro t ht z
      have hh := dist_le_of_le_geometric_of_tendsto (1/2:ℝ)
        (A * F05WeightLogDisplacement.phaseWeight W z) (by norm_num) (hsteps t z ht) (hconv t z ht) n
      rw [Real.dist_eq] at hh
      convert hh using 1
      ring
    have htzero : Tendsto (fun n : ℕ => 2*A*(1/2:ℝ)^n) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1/2:ℝ) < 1)).const_mul (2*A)
    have hu : TendstoUniformlyOn (fun n (q : ℝ × Phase) => U n q.1 q.2)
        (fun q : ℝ × Phase => F q.1 q.2) atTop (phaseSlab τ) := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [htzero.eventually (gt_mem_nhds hε)] with n hnε q hq
      have hh := (htail n).2 q.1 hq q.2
      rw [Real.dist_eq, abs_sub_comm]
      exact (hh.trans (mul_le_of_le_one_right (by positivity) (hw q.2).2)).trans_lt hnε
    refine ⟨?_, F, hu.continuousOn (Filter.Eventually.frequently (Filter.Eventually.of_forall hc)), ?_, ?_, htail⟩
    · intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (htzero.eventually (gt_mem_nhds (half_pos hε)))
      refine ⟨N, ?_⟩
      intro n m hnN hmN
      refine ⟨hε.le, ?_⟩
      intro t ht z
      calc
        |U n t z - U m t z| = |(U n t z - F t z) - (U m t z - F t z)| := by congr 1; ring
        _ ≤ |U n t z - F t z| + |U m t z - F t z| := abs_sub _ _
        _ ≤ (2*A*(1/2:ℝ)^n) * F05WeightLogDisplacement.phaseWeight W z +
            (2*A*(1/2:ℝ)^m) * F05WeightLogDisplacement.phaseWeight W z :=
          add_le_add ((htail n).2 t ht z) ((htail m).2 t ht z)
        _ ≤ ε * F05WeightLogDisplacement.phaseWeight W z := by
          rw [← add_mul]
          apply mul_le_mul_of_nonneg_right _ (hw z).1
          linarith [hN n hnN, hN m hmN]
    · intro t ht z
      exact ge_of_tendsto (hconv t z ht) (Filter.Eventually.of_forall (fun n => hn n t ht z))
    · intro z
      have h0 : (0:ℝ) ∈ Set.Icc 0 τ := ⟨le_rfl, hτ⟩
      exact tendsto_nhds_unique (hconv 0 z h0) (by simpa only [hi] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => f₀ z) atTop (nhds (f₀ z))))
  have hweighted (W : Weights) (H : ℝ) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : Dynamics) (F : Distribution) (M : ℝ), 0 ≤ M →
      (∀ t ∈ Set.Icc 0 H, ContDiff ℝ 1 (F t)) →
      (∀ t ∈ Set.Icc 0 H, ∀ z : Phase,
        |F t z| + ‖fderiv ℝ (F t) z‖ ≤ M * phaseWeight W z) →
      ∀ t ∈ Set.Icc 0 H,
        ContDiff ℝ 1 (physicalPull d F t) ∧ ∀ z : Phase,
          firstOrderSize (physicalPull d F t) z ≤
            C * M * transportedWeight W d t z := by
    obtain ⟨A,hA,hsize⟩ := firstOrderSize_operator_equivalent
    obtain ⟨K,hK,hw⟩ := phaseWeight_displacement W
    have he : 0 < Real.exp (K * H) := Real.exp_pos _
    have hL : 0 < 1 + H := by linarith
    refine ⟨A * (1 + H) * Real.exp (K * H), mul_pos (mul_pos hA hL) he, ?_⟩
    intro d F M hM hc hb t ht
    let S : Phase →L[ℝ] Phase := match d with
      | .relativistic => ContinuousLinearMap.id ℝ Phase
      | .nonrelativistic =>
        ((ContinuousLinearMap.fst ℝ Space Space) - t • ContinuousLinearMap.snd ℝ Space Space).prod
          (ContinuousLinearMap.snd ℝ Space Space)
    have hS : ‖S‖ ≤ 1 + H := by
      apply ContinuousLinearMap.opNorm_le_bound S (by positivity)
      intro z
      cases d with
      | relativistic => simp only [S, ContinuousLinearMap.id_apply]; nlinarith [norm_nonneg z]
      | nonrelativistic =>
        change ‖(z.1 - t • z.2, z.2)‖ ≤ (1 + H) * ‖z‖
        rw [Prod.norm_def, max_le_iff]
        have h1 := norm_fst_le z
        have h2 := norm_snd_le z
        have hn := norm_sub_le z.1 (t • z.2)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at hn
        constructor <;> nlinarith [norm_nonneg z.2, norm_nonneg z, ht.1, ht.2]
    have hpull : physicalPull d F t = (F t) ∘ S := by cases d <;> rfl
    have hc' : ContDiff ℝ 1 (physicalPull d F t) := by
      rw [hpull]; exact (hc t ht).comp S.contDiff
    refine ⟨hc', ?_⟩
    intro z
    have hd := ((hc t ht).differentiable (by norm_num) (S z)).hasFDerivAt.comp z S.hasFDerivAt
    have hf : fderiv ℝ (physicalPull d F t) z = (fderiv ℝ (F t) (S z)).comp S := by
      rw [hpull]; exact hd.fderiv
    have hnorm : |physicalPull d F t z| + ‖fderiv ℝ (physicalPull d F t) z‖ ≤
        (1 + H) * (|F t (S z)| + ‖fderiv ℝ (F t) (S z)‖) := by
      rw [hf, hpull, Function.comp_apply]
      have hh := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ (F t) (S z)) S
      have hh' := mul_le_mul_of_nonneg_left hS (norm_nonneg (fderiv ℝ (F t) (S z)))
      nlinarith [abs_nonneg (F t (S z))]
    have hweight : phaseWeight W (S z) ≤ Real.exp (K * H) * transportedWeight W d t z := by
      let q : Phase := (z.1 - t • velocity d z.2, z.2)
      have hq : phaseWeight W q = transportedWeight W d t z := rfl
      have hdist : ‖S z - q‖ ≤ H := by
        cases d with
        | relativistic =>
          have heq : S z - q = (t • velocity .relativistic z.2, 0) := by
            simp only [S, ContinuousLinearMap.id_apply, q, Prod.sub_def]; ext <;> simp
          rw [heq, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), norm_smul,
            Real.norm_eq_abs, abs_of_nonneg ht.1]
          have hv := F04Velocity.norm_velocity_relativistic_le_one z.2
          nlinarith [ht.1, ht.2]
        | nonrelativistic =>
          have heq : S z = q := rfl
          rw [heq, sub_self, norm_zero]; exact hH
      have hh := hw q (S z)
      have hex := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdist hK)
      have hp := (phaseWeight_positive_contDiff W).2 q
      exact hh.trans (by rw [← hq]; exact mul_le_mul_of_nonneg_right hex hp.le)
    have hh := (hsize _ hc' z).1
    have hbase := hb t ht (S z)
    have hbound := hnorm.trans (mul_le_mul_of_nonneg_left hbase hL.le)
    have hwM := mul_le_mul_of_nonneg_left hweight hM
    calc
      firstOrderSize (physicalPull d F t) z ≤ A * ((1 + H) * (M * phaseWeight W (S z))) :=
        hh.trans (mul_le_mul_of_nonneg_left hbound hA.le)
      _ ≤ A * ((1 + H) * (M * (Real.exp (K * H) * transportedWeight W d t z))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwM hL.le) hA.le
      _ = _ := by ring
  obtain ⟨K,hK,hoperator⟩ := firstOrderSize_operator_equivalent
  obtain ⟨δ,M,B,L,hδ,hδ1,hM,hiter⟩ := uniform_characteristic_iterates W d (K*M₀) (mul_nonneg hK.le hM₀)
  obtain ⟨τ,hτ,hτδ,hgeom⟩ := actual_iterates_geometric W d δ M B L hδ hδ1 hM
  obtain ⟨C,hC,hweight⟩ := hweighted W τ hτ.le
  refine ⟨τ,hτ,hτδ.trans hδ1,C*M,mul_nonneg hC.le hM,?_⟩
  intro f₀ hf₀ hn₀ hdatum
  have hdatum' (z : Phase) : |f₀ z|+‖fderiv ℝ f₀ z‖ ≤ (K*M₀)*phaseWeight W z := by
    calc
      _ ≤ K*firstOrderSize f₀ z := (hoperator f₀ hf₀ z).2
      _ ≤ K*(M₀*spatialWeight W z.1*momentumWeight W z.2) := mul_le_mul_of_nonneg_left (hdatum z) hK.le
      _ = _ := by dsimp [phaseWeight]; ring
  obtain ⟨U,G,hzero,hprops⟩ := hiter f₀ hf₀ hn₀ hdatum'
  have hU : UniformIterationData W d δ M B L f₀ U G := {
    zeroth := hzero
    control := fun n => (hprops n).1
    joint_c1 := fun n => (hprops n).2.1
    nonneg := fun n => (hprops n).2.2.1
    initial := fun n => (hprops n).2.2.2.1
    field_control := fun n => (hprops n).2.2.2.2.1
    field_eq := fun n => (hprops n).2.2.2.2.2.1
    field_c1 := fun n => (hprops n).2.2.2.2.2.2.1
    field_derivative_continuous := fun n => (hprops n).2.2.2.2.2.2.2.1
    successor := fun n => (hprops n).2.2.2.2.2.2.2.2 }
  have hsub : phaseSlab τ ⊆ phaseSlab δ := fun q hq => ⟨hq.1,hq.2.trans hτδ⟩
  obtain ⟨hcauchy,F,hFc,hFn,hFi,htail⟩ := weighted_geometric_limit W τ (2*M) hτ.le
    (by positivity) U f₀ (fun n => (hU.control n).continuous.mono hsub)
    (fun n t ht => hU.nonneg n t ⟨ht.1,ht.2.trans hτδ⟩) hU.initial (hgeom f₀ U G hU)
  have hlim : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Dist0 W τ (U n) F ε := by
    have hz : Tendsto (fun n : ℕ => 2*(2*M)*(1/2:ℝ)^n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1/2:ℝ) < 1)).const_mul (2*(2*M))
    intro ε hε
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hz.eventually (gt_mem_nhds hε))
    refine ⟨N,fun n hn => ⟨hε.le,fun t ht z => ?_⟩⟩
    exact ((htail n).2 t ht z).trans (mul_le_mul_of_nonneg_right (hN n hn).le
      ((phaseWeight_positive_contDiff W).2 z).le)
  have hfieldall := actual_field_limit_identification W d δ τ M B L hτ.le hτδ f₀ U G hU F hFc hlim
  have hfield : ActualLimitFieldData d τ B L U F :=
    ⟨hfieldall.1,hfieldall.2.1,hfieldall.2.2⟩
  obtain ⟨Glim,hG,hFV,hVc,hFon,hFd,hb,hFn',hFi'⟩ :=
    iteration_limit_prescribed_transport_C1 W d δ τ M B L hτ.le hτδ f₀ U G hU F hFc hlim hfield
  let f := physicalPull d (prescribedTransport Glim f₀)
  have hf : LocalClassical W d f₀ τ f :=
    local_classical_of_selfconsistent_prescribed_transport W d τ M B L hτ f₀ hf₀ hn₀
      F Glim hG hFV hVc hb hfield.field_control
      (fun t ht x => ⟨((hfield.regular t ht).2 x).1,((hfield.regular t ht).2 x).2.1⟩)
  have hVnorm (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (z : Phase) :
      |prescribedTransport Glim f₀ t z| + ‖fderiv ℝ (prescribedTransport Glim f₀ t) z‖ ≤ M*phaseWeight W z := by
    have he : F t = prescribedTransport Glim f₀ t := funext (hFV t ht)
    rw [← he]
    exact hb.2 t ht z
  have hw := hweight d (prescribedTransport Glim f₀) M hM
    (fun t _ => hVc.comp (contDiff_const.prodMk contDiff_id)) hVnorm
  refine ⟨f,hf,?_⟩
  intro t ht z
  exact (hw t ⟨ht.1,ht.2.le⟩).2 z

end HFM.Evolution.LocalConstruction
#print axioms HFM.Evolution.LocalConstruction.norm_uniform_local_existence

section
open HFM.F05 HFM.F05WeightLogDisplacement
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace HFM.Evolution.LocalConstruction
theorem arbitrary_local_overlap_unique (W : Weights) (d : Dynamics)
    (f₀ : Phase → ℝ) (T S : ℝ) (f g : Distribution)
    (hf : LocalClassical W d f₀ T f) (hg : LocalClassical W d f₀ S g) :
    ∀ t ∈ times (min T S), ∀ z : Phase, g t z = f t z := by
  have hcompact (R : ℝ) (hR : R ∈ times (min T S)) :
      ∀ t ∈ Set.Icc 0 R, ∀ z : Phase, g t z = f t z := by
    have hR0 : 0 ≤ R := hR.1
    have hRT : R < T := hR.2.trans_le (min_le_left _ _)
    have hRS : R < S := hR.2.trans_le (min_le_right _ _)
    have htT (r : ℝ) (hr : r ∈ Set.Icc 0 R) : r ∈ times T := ⟨hr.1,hr.2.trans_lt hRT⟩
    have htS (r : ℝ) (hr : r ∈ Set.Icc 0 R) : r ∈ times S := ⟨hr.1,hr.2.trans_lt hRS⟩
    let U : Distribution := fun t z => match d with
      | .relativistic => f t z
      | .nonrelativistic => f t (z.1+t • z.2,z.2)
    let V : Distribution := fun t z => match d with
      | .relativistic => g t z
      | .nonrelativistic => g t (z.1+t • z.2,z.2)
    have hPU : physicalPull d U = f := by cases d <;> funext t z <;> simp [U,physicalPull]
    have hPV : physicalPull d V = g := by cases d <;> funext t z <;> simp [V,physicalPull]
    have hslice (Q : ℝ) (u : Distribution) (hu : LocalClassical W d f₀ Q u)
        (r : ℝ) (hr : r ∈ times Q) : ContDiff ℝ 1 (u r) :=
      hu.c1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => hr)
    obtain ⟨mf,hmf,hfb⟩ := hf.weighted R ⟨hR0,hRT⟩
    obtain ⟨mg,hmg,hgb⟩ := hg.weighted R ⟨hR0,hRS⟩
    obtain ⟨cf,hcf,hconvert⟩ := physical_to_fixed_operator_control W R hR0
    have hUr := hconvert d U mf hmf (by rw [hPU]; exact fun r hr => hslice T f hf r (htT r hr))
      (by rw [hPU]; exact hfb)
    have hVr := hconvert d V mg hmg (by rw [hPV]; exact fun r hr => hslice S g hg r (htS r hr))
      (by rw [hPV]; exact hgb)
    let M : ℝ := cf*(mf+mg)
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hp (z : Phase) : 0 < phaseWeight W z := (phaseWeight_positive_contDiff W).2 z
    have hUb (r : ℝ) (hr : r ∈ Set.Icc 0 R) (z : Phase) : |U r z| ≤ M*phaseWeight W z := by
      have hh := (hUr r hr).2 z
      have hm : cf*mf ≤ M := by dsimp [M]; nlinarith
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hh.trans (mul_le_mul_of_nonneg_right hm (hp z).le))
    have hVb (r : ℝ) (hr : r ∈ Set.Icc 0 R) (z : Phase) : |V r z| ≤ M*phaseWeight W z := by
      have hh := (hVr r hr).2 z
      have hm : cf*mg ≤ M := by dsimp [M]; nlinarith
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hh.trans (mul_le_mul_of_nonneg_right hm (hp z).le))
    obtain ⟨Cs,hCs,hsource⟩ := arbitrary_local_interval_source_bound W d f₀ T S f g hf hg R hR
    obtain ⟨Ce,hCe,hfield⟩ := actual_field_difference_bound W R hR0
    let h : ℝ := (2*Cs*Ce)⁻¹
    have hh : 0 < h := by dsimp [h]; positivity
    have hhalf : Cs*h*Ce = (1/2 : ℝ) := by dsimp [h]; field_simp
    have hadvance (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ R) (hlen : b-a ≤ h)
        (hold : ∀ r ∈ Set.Icc 0 a, ∀ z : Phase, g r z = f r z) :
        ∀ r ∈ Set.Icc 0 b, ∀ z : Phase, g r z = f r z := by
      have hb0 : 0 ≤ b := ha.trans hab
      have hbr (r : ℝ) (hr : r ∈ Set.Icc 0 b) : r ∈ Set.Icc 0 R := ⟨hr.1,hr.2.trans hb⟩
      let Aset : Set ℝ := {v | ∃ r ∈ Set.Icc 0 b, ∃ z : Phase, v=|U r z-V r z|/phaseWeight W z}
      have hne : Aset.Nonempty := ⟨_,0,⟨le_rfl,hb0⟩,0,rfl⟩
      have hbounded : BddAbove Aset := by
        refine ⟨2*M,?_⟩
        rintro v ⟨r,hr,z,rfl⟩
        apply (div_le_iff₀ (hp z)).mpr
        calc
          |U r z-V r z| ≤ |U r z|+|V r z| := abs_sub _ _
          _ ≤ M*phaseWeight W z+M*phaseWeight W z := add_le_add (hUb r (hbr r hr) z) (hVb r (hbr r hr) z)
          _ = 2*M*phaseWeight W z := by ring
      let Q : ℝ := sSup Aset
      have hquot (r : ℝ) (hr : r ∈ Set.Icc 0 b) (z : Phase) :
          |U r z-V r z|/phaseWeight W z ≤ Q := le_csSup hbounded ⟨r,hr,z,rfl⟩
      have hQ : 0 ≤ Q := (div_nonneg (abs_nonneg _) (hp 0).le).trans (hquot 0 ⟨le_rfl,hb0⟩ 0)
      have herror (r : ℝ) (hr : r ∈ Set.Icc 0 b) (z : Phase) :
          |U r z-V r z| ≤ Q*phaseWeight W z := (div_le_iff₀ (hp z)).mp (hquot r hr z)
      have hdist : Dist0 W b U V Q := ⟨hQ,herror⟩
      have hfielderr (r : ℝ) (hr : r ∈ Set.Icc 0 b) (x : Space) :
          ‖electricField f r x-electricField g r x‖ ≤ Ce*Q := by
        have hh := hfield d b ⟨hb0,hb⟩ U V M M
          (fun s hs => (hUr s (hbr s hs)).1.continuous.measurable)
          (fun s hs => (hVr s (hbr s hs)).1.continuous.measurable)
          ⟨hM,fun s hs z => hUb s (hbr s hs) z⟩ ⟨hM,fun s hs z => hVb s (hbr s hs) z⟩
          Q hdist r hr x
        simpa only [hPU,hPV] using hh.2.2.2.2
      have hs := hsource a b (Ce*Q) ha hab hb (mul_nonneg hCe.le hQ)
        (fun z => (hold a ⟨ha,le_rfl⟩ z).symm)
        (fun s hs x => hfielderr s ⟨ha.trans hs.1,hs.2⟩ x)
      have hcoef : Cs*(b-a)*Ce ≤ (1/2 : ℝ) := by
        calc
          _ ≤ Cs*h*Ce := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen hCs.le) hCe.le
          _ = _ := hhalf
      have hQs : Q ≤ (Cs*(b-a)*Ce)*Q := by
        apply csSup_le hne
        rintro v ⟨r,hr,z,rfl⟩
        by_cases hra : r ≤ a
        · have hvu : V r z=U r z := by
            cases d with
            | relativistic => exact hold r ⟨hr.1,hra⟩ z
            | nonrelativistic => exact hold r ⟨hr.1,hra⟩ (z.1+r • z.2,z.2)
          rw [hvu,sub_self,abs_zero,zero_div]
          exact mul_nonneg (mul_nonneg (mul_nonneg hCs.le (sub_nonneg.mpr hab)) hCe.le) hQ
        · have hrs : r ∈ Set.Icc a b := ⟨le_of_not_ge hra,hr.2⟩
          have hh' : |U r z-V r z| ≤ Cs*(b-a)*(Ce*Q)*phaseWeight W z := by cases d <;> exact hs r hrs z
          apply (div_le_iff₀ (hp z)).mpr
          exact hh'.trans_eq (by ring)
      have hQzero : Q=0 := by nlinarith [mul_le_mul_of_nonneg_right hcoef hQ]
      intro r hr z
      have hzero (z : Phase) : V r z=U r z := by
        have hh' := herror r hr z
        rw [hQzero,zero_mul] at hh'
        exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh' (abs_nonneg _)))).symm
      cases d with
      | relativistic => exact hzero z
      | nonrelativistic => simpa [U,V] using hzero (z.1-r • z.2,z.2)
    have hmesh : ∀ n : ℕ, ∀ r ∈ Set.Icc 0 R, r ≤ (n : ℝ)*h → ∀ z : Phase, g r z=f r z := by
      intro n
      induction n with
      | zero =>
        intro r hr hn z
        have he : r=0 := by simpa using le_antisymm hn (by simpa using hr.1)
        subst r
        rw [hg.initial,hf.initial]
      | succ n ih =>
        let a : ℝ := min ((n : ℝ)*h) R
        let b : ℝ := min (((n+1 : ℕ) : ℝ)*h) R
        have ha : 0 ≤ a := le_min (mul_nonneg (Nat.cast_nonneg _) hh.le) hR0
        have hab : a ≤ b := min_le_min (by push_cast; nlinarith) le_rfl
        have hb : b ≤ R := min_le_right _ _
        have hlen : b-a ≤ h := by
          dsimp [a,b]
          by_cases hn : (n : ℝ)*h ≤ R
          · rw [min_eq_left hn]
            have hh' := min_le_left (((n+1 : ℕ) : ℝ)*h) R
            push_cast at hh' ⊢
            linarith
          · rw [min_eq_right (le_of_not_ge hn)]
            exact (sub_nonpos.mpr (min_le_right _ _)).trans hh.le
        have hold : ∀ r ∈ Set.Icc 0 a, ∀ z : Phase, g r z=f r z := by
          intro r hr z
          exact ih r ⟨hr.1,hr.2.trans (min_le_right _ _)⟩ (hr.2.trans (min_le_left _ _)) z
        have hs := hadvance a b ha hab hb hlen hold
        intro r hr hn z
        exact hs r ⟨hr.1,le_min hn hr.2⟩ z
    obtain ⟨n,hn⟩ := exists_nat_gt (R/h)
    have hnh : R ≤ (n : ℝ)*h := by
      exact ((div_lt_iff₀ hh).mp hn).le
    intro t ht z
    exact hmesh n t ht (ht.2.trans hnh) z
  intro t ht z
  exact hcompact t ht t ⟨ht.1, le_rfl⟩ z

end HFM.Evolution.LocalConstruction
end
#print axioms HFM.Evolution.LocalConstruction.arbitrary_local_overlap_unique
