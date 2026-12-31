import HFM.Framework.DerivativeMajorantInterfaces
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal BigOperators
namespace HFM.Revised
open HFM.Evolution
open HFM.F05WeightLogDisplacement
open HFM.F05
theorem prescribed_unweighted_pullback
    (F : F04Flow.GlobalField Phase)
    (hdF : ∀ t : ℝ, Differentiable ℝ (F.toFun t))
    (hDF : Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2))
    (J : NNReal) (hJ : ∀ t z, ‖fderiv ℝ (F.toFun t) z‖ ≤ (J : ℝ))
    (f₀ : Phase → ℝ) (hf₀ : ContDiff ℝ 1 f₀)
    (G P : ℝ) (hG : 0 ≤ G) (hP : 0 ≤ P)
    (hinit : ∀ z, ‖fderiv ℝ f₀ z‖ ≤ G)
    (t : ℝ) (ht0 : 0 ≤ t)
    (b : ℝ → ℝ) (hb : IntervalIntegrable b volume 0 t)
    (hbn : ∀ u ∈ Set.Icc 0 t, 0 ≤ b u)
    (hDb : ∀ u ∈ Set.Icc 0 t, ∀ z, ‖fderiv ℝ (F.toFun u) z‖ ≤ P*(1+b u)) :
    ∀ z, ‖fderiv ℝ (HFM.F05.prescribedTransport F f₀ t) z‖ ≤
      G * Real.exp (P*(t+∫ u in (0:ℝ)..t, b u)) := by
  intro z
  obtain ⟨hcoeff,hflow⟩ := F04InitialDerivative.hasFDerivAt_flow_initial F hdF hDF J hJ t
  let D := F04InitialDerivative.variational F t J hcoeff hJ 0 z
  have hd : HasFDerivAt (fun y : Phase => F04Flow.flow F 0 t y) D z := hflow 0 z
  have hn : ‖D‖ ≤ Real.exp (P*(t+∫ u in (0:ℝ)..t, b u)) := by
    let A := F04InitialDerivative.coefficient F t z
    let U := Classical.choose (F04Variation.linear_variational_IVP A (hcoeff z) J
      (fun u => hJ u (F04Flow.flow F u t z)) t)
    have hU := Classical.choose_spec (F04Variation.linear_variational_IVP A (hcoeff z) J
      (fun u => hJ u (F04Flow.flow F u t z)) t)
    have hbi : IntervalIntegrable (fun u => P*(1+b u)) volume 0 t :=
      ((intervalIntegrable_const (c := (1:ℝ))).add hb).const_mul P
    have hh := VariationalIntegral.backward_variational_integral_bound 0 t ht0 A U
      (hcoeff z) hU.1 hU.2.1 (fun u _ => hU.2.2.1 u)
      (fun u => P*(1+b u)) hbi (fun u hu => mul_nonneg hP (by linarith [hbn u hu]))
      (fun u hu => hDb u hu (F04Flow.flow F u t z))
    have hi : (∫ u in (0:ℝ)..t, P*(1+b u)) = P*(t+∫ u in (0:ℝ)..t, b u) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const hb]
      simp
    simpa only [hi, D, F04InitialDerivative.variational, U, A] using hh
  have hchain := ((hf₀.differentiable (by norm_num)) (F04Flow.flow F 0 t z)).hasFDerivAt.comp z hd
  have hchain' : fderiv ℝ (prescribedTransport F f₀ t) z =
      (fderiv ℝ f₀ (F04Flow.flow F 0 t z)).comp D := hchain.fderiv
  rw [hchain']
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hinit _) hn (norm_nonneg _) hG)
private theorem field_package (H : ℝ) (hH : 0 ≤ H) : ∃ C : ℝ, 0 < C ∧ ∀ (d : Dynamics) (E : ℝ → Space → Space) (B L : NNReal),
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
private theorem transport_identity (W : Weights) (d : Dynamics) (f₀ : Phase → ℝ)
    (T : ℝ) (f : Distribution) (hf : LocalClassical W d f₀ T f)
    (t : ℝ) (ht : t ∈ times T) (F : F04Flow.GlobalField Phase)
    (hslab : ∀ u ∈ Set.Icc 0 t, ∀ z, F.toFun u z = fixedField d (electricField f) u z) :
    ∀ z, (match d with
      | .relativistic => f t z
      | .nonrelativistic => f t (z.1+t • z.2,z.2)) = prescribedTransport F f₀ t z := by
  intro z
  let Y (r : ℝ) : Phase := F04Flow.flow F r t z
  let P (r : ℝ) : Phase := match d with
    | .relativistic => Y r
    | .nonrelativistic => ((Y r).1+r • (Y r).2,(Y r).2)
  let q (r : ℝ) := f r (P r)
  have htime (r : ℝ) (hr : r ∈ Set.Icc 0 t) : r ∈ times T := ⟨hr.1,hr.2.trans_lt ht.2⟩
  have hY (r : ℝ) : HasDerivAt Y (F.toFun r (Y r)) r := (F04Flow.flow_trajectory F t z).2 r
  have hYc : Continuous Y := continuous_iff_continuousAt.mpr (fun r => (hY r).continuousAt)
  have hPc : Continuous P := by
    cases d with
    | relativistic => exact hYc
    | nonrelativistic => exact (hYc.fst.add (continuous_id.smul hYc.snd)).prodMk hYc.snd
  have hqc : ContinuousOn q (Set.Icc 0 t) :=
    hf.c1.continuousOn.comp (continuous_id.prodMk hPc).continuousOn (fun r hr => htime r hr)
  have hPd (r : ℝ) (hr : r ∈ Set.Icc 0 t) :
      HasDerivAt P (velocity d (P r).2,electricField f r (P r).1) r := by
    have hh := hY r
    rw [hslab r hr] at hh
    cases d with
    | relativistic => exact hh
    | nonrelativistic =>
      have hx : HasDerivAt (fun s => (Y s).1) (-r • electricField f r ((Y r).1+r • (Y r).2)) r := hh.fst
      have hp : HasDerivAt (fun s => (Y s).2) (electricField f r ((Y r).1+r • (Y r).2)) r := hh.snd
      have hh' := (hx.add ((hasDerivAt_id r).smul hp)).prodMk hp
      convert! hh' using 1 <;> simp [P,neg_smul,velocity]
  have hqd (r : ℝ) (hr : r ∈ Set.Ioo 0 t) : HasDerivAt q 0 r := by
    have hrt := htime r ⟨hr.1.le,hr.2.le⟩
    let Tj := fderiv ℝ (fun q : ℝ × Phase => f q.1 q.2) (r,P r)
    let Ds := fderiv ℝ (f r) (P r)
    have hj : HasFDerivAt (fun q : ℝ × Phase => f q.1 q.2) Tj (r,P r) := by
      apply ((hf.c1.contDiffAt ?_).differentiableAt (by norm_num)).hasFDerivAt
      exact continuous_fst.continuousAt.preimage_mem_nhds (Ico_mem_nhds hr.1 hrt.2)
    have hc1 : ContDiff ℝ 1 (f r) := hf.c1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => hrt)
    have hs : HasFDerivAt (f r) Ds (P r) := ((hc1.differentiable (by norm_num)) (P r)).hasFDerivAt
    have hspace : ∀ v : Phase, Tj (0,v) = Ds v := by
      have hh := (hj.comp (P r) ((hasFDerivAt_const (c := r) (P r)).prodMk (hasFDerivAt_id (P r)))).unique hs
      intro v
      simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,zero_apply,ContinuousLinearMap.id_apply] using congrArg (fun L => L v) hh
    have htimeD : HasDerivAt (fun s => f s (P r)) (Tj (1,0)) r := by
      convert! hj.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r (P r))) using 1
    have hPDE := hf.vlasov r hrt (P r).1 (P r).2
    change derivWithin (fun s => f s (P r)) (Set.Ici 0) r + Ds (velocity d (P r).2,electricField f r (P r).1) = 0 at hPDE
    rw [htimeD.hasDerivWithinAt.derivWithin ((uniqueDiffWithinAt_Ici r).mono (Set.Ici_subset_Ici.mpr hr.1.le))] at hPDE
    have hh := hj.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hPd r ⟨hr.1.le,hr.2.le⟩))
    have hh0 : Tj (1,(velocity d (P r).2,electricField f r (P r).1)) = 0 := by
      have he : ((1:ℝ),(velocity d (P r).2,electricField f r (P r).1)) =
          (1,0)+(0,(velocity d (P r).2,electricField f r (P r).1)) := by simp
      rw [he,map_add,hspace]
      exact hPDE
    exact hh.congr_deriv hh0
  have hi := norm_sub_le_integral_of_norm_deriv_le_of_le ht.1 hqc
    (fun r hr => (hqd r hr).differentiableAt.differentiableWithinAt)
    (ae_of_all _ (fun r hr => by simp [(hqd r hr).deriv])) (intervalIntegrable_const (c := (0:ℝ)) (μ := volume))
  have heq : q t = q 0 := by
    have hle : ‖q t-q 0‖ ≤ 0 := by simpa using hi
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
  have hP0 : P 0 = Y 0 := by cases d <;> simp [P]
  have hinit : q 0 = f₀ (Y 0) := by dsimp [q]; rw [hP0,hf.initial]
  rw [hinit] at heq
  cases d <;> simpa only [q,P,Y,F04Flow.flow_initial,prescribedTransport] using heq
theorem unweighted_derivative_integral_coefficient
    (S : ℝ) (hS : 0 ≤ S) :
    ∃ P : ℝ, 0 < P ∧ ∀ (W : Weights) (d : Dynamics) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (hf : LocalClassical W d f₀ T f) (G B : ℝ), 0 ≤ G → 0 ≤ B →
    ContDiff ℝ 1 f₀ →
    (∀ z, ‖fderiv ℝ f₀ z‖ ≤ G) → S < T →
    (∀ u ∈ Set.Icc 0 S, ∀ x, ‖electricField f u x‖ ≤ B) →
    ∀ b : ℝ → ℝ, (∀ u ∈ Set.Icc 0 S, 0 ≤ b u) →
    (∀ t ∈ Set.Icc 0 S, IntervalIntegrable b volume 0 t) →
    (∀ u ∈ Set.Icc 0 S, ∀ x, ‖spatialFieldDerivative f u x‖ ≤ b u) →
    ∀ t ∈ Set.Icc 0 S, ∀ z,
      ‖fderiv ℝ (f t) z‖ ≤ (1+S)*G*Real.exp (P*(t+∫ u in (0:ℝ)..t, b u)) := by
  obtain ⟨P,hP,hpackage⟩ := field_package S hS
  refine ⟨P,hP,?_⟩
  intro W d f₀ T f hf G B hG hB hinitC1 hinit hST hfieldB b hbn hbi hDb t ht z
  have htime (u : ℝ) (hu : u ∈ Set.Icc 0 t) : u ∈ times T := ⟨hu.1,(hu.2.trans ht.2).trans_lt hST⟩
  have htt : t ≤ S := ht.2
  have htT : t ∈ times T := ⟨ht.1,ht.2.trans_lt hST⟩
  have hbt := hbi t ht
  let Bn : NNReal := ⟨B,hB⟩
  obtain ⟨D₀,hD₀⟩ := hf.field_bounded t htT
  let Dn : NNReal := ⟨max 0 D₀,le_max_left _ _⟩
  have hE : F04PhaseClamp.PrescribedSlab t (electricField f) Bn Dn := by
    refine ⟨ht.1,hf.field_continuous t htT,?_,hf.derivative_continuous t htT,?_,?_⟩
    · exact fun u hu => hf.field_differentiable u (htime u hu)
    · exact fun u hu x => hfieldB u ⟨hu.1,hu.2.trans ht.2⟩ x
    · exact fun u hu x => (hD₀ u hu x).2.trans (le_max_right _ _)
  let E := F04PhaseClamp.clampedField (electricField f) t
  have he := F04PhaseClamp.clampedField_properties t (electricField f) Bn Dn hE
  have hET : F04PhaseClamp.PrescribedSlab S E Bn Dn :=
    ⟨hS,he.1.continuousOn,(fun u _ => he.2.1 u),he.2.2.1.continuousOn,
      (fun u _ => he.2.2.2.1 u),(fun u _ => he.2.2.2.2.1 u)⟩
  obtain ⟨F,hF,hslab,hFc1,hFjoint,hFD,hFK,hFV⟩ := hpackage d E Bn Dn hET
  have hEq (u : ℝ) (hu : u ∈ Set.Icc 0 t) (y : Phase) :
      F.toFun u y = fixedField d (electricField f) u y := by
    rw [hslab u ⟨hu.1,hu.2.trans htt⟩]
    have heq : E u = electricField f u := by
      funext x
      exact he.2.2.2.2.2 u hu x
    cases d <;> simp [fixedField,heq]
  have hFDb (u : ℝ) (hu : u ∈ Set.Icc 0 t) (y : Phase) :
      ‖fderiv ℝ (F.toFun u) y‖ ≤ P*(1+b u) := by
    let Q : NNReal := ⟨b u,hbn u ⟨hu.1,hu.2.trans ht.2⟩⟩
    have hEc : F04PhaseClamp.PrescribedSlab S (fun _ => electricField f u) Bn Q := by
      refine ⟨hS,?_,?_,?_,?_,?_⟩
      · exact ((hf.field_differentiable u (htime u hu)).continuous.comp continuous_snd).continuousOn
      · exact fun _ _ => hf.field_differentiable u (htime u hu)
      · have hs : Continuous (spatialFieldDerivative f u) := by
          exact (hf.derivative_continuous t htT).comp_continuous (continuous_const.prodMk continuous_id) (fun _ => hu)
        exact (hs.comp continuous_snd).continuousOn
      · exact fun _ _ x => hfieldB u ⟨hu.1,hu.2.trans ht.2⟩ x
      · exact fun _ _ x => hDb u ⟨hu.1,hu.2.trans ht.2⟩ x
    obtain ⟨Fc,hFc,hsc,hcc,hjc,hdc,hkc,hvc⟩ := hpackage d (fun _ => electricField f u) Bn Q hEc
    have heq : F.toFun u = Fc.toFun u := by
      funext q
      rw [hEq u hu, hsc u ⟨hu.1,hu.2.trans htt⟩]
      cases d <;> rfl
    rw [heq]
    exact hdc u y
  let J : NNReal := ⟨P*(1+(Dn:ℝ)),by positivity⟩
  have hJ : ∀ u y, ‖fderiv ℝ (F.toFun u) y‖ ≤ (J:ℝ) := hFD
  have hbound := prescribed_unweighted_pullback F (fun u => (hFc1 u).differentiable (by norm_num))
    hFjoint J hJ f₀ hinitC1 G P hG hP.le hinit t ht.1 b hbt
    (fun u hu => hbn u ⟨hu.1,hu.2.trans ht.2⟩) hFDb
  have hident := transport_identity W d f₀ T f hf t htT F hEq
  let U : Phase → ℝ := prescribedTransport F f₀ t
  cases d with
  | relativistic =>
    have heq : f t = U := funext hident
    rw [heq]
    exact (hbound z).trans (by
      have hh : G ≤ (1+S)*G := by nlinarith
      exact mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le)
  | nonrelativistic =>
    let C : Phase →L[ℝ] Phase :=
      ((ContinuousLinearMap.fst ℝ Space Space)-t • (ContinuousLinearMap.snd ℝ Space Space)).prod
        (ContinuousLinearMap.snd ℝ Space Space)
    have hC : ‖C‖ ≤ 1+S := by
      simp only [C,ContinuousLinearMap.opNorm_prod]
      apply max_le
      · calc
          _ ≤ ‖ContinuousLinearMap.fst ℝ Space Space‖+‖t • ContinuousLinearMap.snd ℝ Space Space‖ := norm_sub_le _ _
          _ ≤ 1+|t| * 1 := add_le_add (ContinuousLinearMap.norm_fst_le ..) (by
            rw [norm_smul,Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ..) (abs_nonneg _))
          _ ≤ 1+S := by simpa [abs_of_nonneg ht.1] using add_le_add_left ht.2 1
      · exact (ContinuousLinearMap.norm_snd_le ..).trans (by linarith)
    have heq : f t = U ∘ C := by
      funext q
      simpa [C,U] using hident (C q)
    have hUc : ContDiff ℝ 1 U := by
      apply hinitC1.comp
      exact (F04BackwardFlow.contDiff_backward_label F (fun u => (hFc1 u).differentiable (by norm_num)) hFjoint J hJ).comp (contDiff_const.prodMk contDiff_id)
    rw [heq,fderiv_comp z (hUc.differentiable (by norm_num) _) C.differentiableAt]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      have hh := mul_le_mul (hbound (C z)) hC (norm_nonneg C) (by positivity)
      simpa [mul_assoc,mul_left_comm,mul_comm] using hh)

end HFM.Revised
