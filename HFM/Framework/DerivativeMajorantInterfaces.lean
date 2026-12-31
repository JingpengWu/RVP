import HFM.Framework.VariationalIntegralInterface
import HFM.Framework.LocalConstructionSupport
import Mathlib.Tactic
import HFM.Framework.Remaining
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
noncomputable section
open MeasureTheory Filter
attribute [local instance] Classical.propDecidable
namespace HFM.Evolution.ContinuationAux

def fieldGradientSup (T : ℝ) (f : Distribution) (u : ℝ) : ℝ :=
  if u ∈ times T then
    sSup (Set.range (fun x : Space => ‖spatialFieldDerivative f u x‖))
  else 0

theorem fieldGradientSup_measurable_locally_integrable
    (W : Weights) (d : Dynamics) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (hf : LocalClassical W d f₀ T f) :
    Measurable (fieldGradientSup T f) ∧
      (∀ u ∈ times T, 0 ≤ fieldGradientSup T f u) ∧
      (∀ u ∈ times T, ∀ x : Space,
        ‖spatialFieldDerivative f u x‖ ≤ fieldGradientSup T f u) ∧
      (∀ S ∈ times T, IntegrableOn (fieldGradientSup T f) (Set.Icc (0 : ℝ) S)) := by
  classical
  have hb : ∀ u ∈ times T, BddAbove (Set.range (fun x : Space => ‖spatialFieldDerivative f u x‖)) := by
    intro u hu
    obtain ⟨C, hC⟩ := hf.field_bounded u hu
    exact ⟨C, by rintro _ ⟨x, rfl⟩; exact (hC u ⟨hu.1, le_rfl⟩ x).2⟩
  have hnonneg : ∀ u ∈ times T, 0 ≤ fieldGradientSup T f u := by
    intro u hu
    rw [fieldGradientSup, if_pos hu]
    exact le_trans (norm_nonneg _) (le_csSup (hb u hu) (Set.mem_range_self (0 : Space)))
  have hdom : ∀ u ∈ times T, ∀ x : Space,
      ‖spatialFieldDerivative f u x‖ ≤ fieldGradientSup T f u := by
    intro u hu x
    rw [fieldGradientSup, if_pos hu]
    exact le_csSup (hb u hu) (Set.mem_range_self x)
  have hc : ∀ x : Space, ContinuousOn (fun u => ‖spatialFieldDerivative f u x‖) (times T) := by
    intro x u hu
    let S := (u+T)/2
    have huS : u < S := by dsimp [S]; linarith [hu.2]
    have hS : S ∈ times T := by constructor <;> dsimp [S] <;> linarith [hu.1, hu.2]
    have hcS : ContinuousOn (fun v => ‖spatialFieldDerivative f v x‖) (Set.Icc 0 S) := by
      exact ((hf.derivative_continuous S hS).comp
        (continuousOn_id.prodMk continuousOn_const) (fun v hv => hv)).norm
    apply (hcS u ⟨hu.1, huS.le⟩).mono_of_mem_nhdsWithin
    have hh : Set.Iio S ∩ times T ∈ nhdsWithin u (times T) :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds huS)) self_mem_nhdsWithin
    exact Filter.mem_of_superset hh (fun v hv => ⟨hv.2.1, hv.1.le⟩)
  have hlow : LowerSemicontinuous (fun u : times T =>
      ⨆ x : Space, ‖spatialFieldDerivative f u x‖) := by
    apply lowerSemicontinuous_ciSup (fun u : times T => hb u u.2)
    intro x
    exact (hc x).domRestrict.lowerSemicontinuous
  have hm : Measurable (fieldGradientSup T f) := by
    apply measurable_of_restrict_of_restrict_compl (show MeasurableSet (times T) from measurableSet_Ico)
    · have heq : (times T).domRestrict (fieldGradientSup T f) =
          fun u : times T => ⨆ x : Space, ‖spatialFieldDerivative f u x‖ := by
        funext u
        change fieldGradientSup T f u = _
        rw [fieldGradientSup, if_pos u.2]
        rfl
      rw [heq]
      exact hlow.measurable
    · have hh : (times T)ᶜ.domRestrict (fieldGradientSup T f) = fun _ => (0 : ℝ) := by
        funext u
        change fieldGradientSup T f u = 0
        rw [fieldGradientSup, if_neg u.2]
      rw [hh]
      exact measurable_const
  refine ⟨hm, hnonneg, hdom, ?_⟩
  intro S hS
  obtain ⟨C, hC⟩ := hf.field_bounded S hS
  apply IntegrableOn.of_bound (measure_Icc_lt_top) hm.aestronglyMeasurable C
  filter_upwards [self_mem_ae_restrict measurableSet_Icc] with u hu
  have huT : u ∈ times T := ⟨hu.1, lt_of_le_of_lt hu.2 hS.2⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg u huT), fieldGradientSup, if_pos huT]
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x, rfl⟩
  exact (hC u hu x).2

end HFM.Evolution.ContinuationAux

section
open HFM.F05 HFM.F03Field HFM.F05WeightLogDisplacement
namespace HFM.Evolution.ContinuationAux
theorem instantaneous_field_log_gradient
    (W : Weights) (d : Dynamics) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (hf : LocalClassical W d f₀ T f) (M : ℝ) (hM : 0 ≤ M)
    (henv : ∀ t ∈ times T, ∀ z : Phase,
      f t z ≤ M * transportedWeight W d t z) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t ∈ times T, ∀ G : ℝ, 1 ≤ G →
      (∀ z : Phase, firstOrderSize (f t) z ≤ G * transportedWeight W d t z) →
      (∀ x : Space, ‖electricField f t x‖ ≤ K) ∧
      (∀ x : Space, ‖spatialFieldDerivative f t x‖ ≤ K * (1 + Real.log G)) := by
  have hT : 0 ≤ T := hf.positive_time.le
  obtain ⟨Ce,hCe,hmajor⟩ := transported_density_majorant W T hT
  obtain ⟨Cc,hCc,hcoord⟩ := physical_to_fixed_operator_control W T hT
  obtain ⟨Cd,hCd,hdensity⟩ := density_parameter_continuity_bound W T hT
  have hα : 1 < densityExponent W := by
    have hm : 1 < min W.a 3 := lt_min W.a_gt (by norm_num)
    dsimp [densityExponent]
    linarith
  let A : Weights := ⟨densityExponent W,W.b,0,hα,W.b_gt,le_rfl⟩
  obtain ⟨Cl,hCl,hlog⟩ := field_gradient_log_bound A (Ce*M) (mul_nonneg hCe.le hM)
  let J : ℝ := |8 * Real.pi * ∫ r in Set.Ici (0:ℝ), spatialProfile A r|
  let D : ℝ := Cd*Cc
  let L : ℝ := Cl * (1 + Real.log (1+D))
  let B : ℝ := Ce*M*J
  let K : ℝ := max 1 (max B L)
  have hD : 0 < D := mul_pos hCd hCc
  have hlogD : 0 ≤ Real.log (1+D) := Real.log_nonneg (by linarith)
  have hLK : L ≤ K := (le_max_right B L).trans (le_max_right 1 (max B L))
  have hBK : B ≤ K := (le_max_left B L).trans (le_max_right 1 (max B L))
  refine ⟨K,le_max_left _ _,?_⟩
  intro t ht G hG hfirst
  have htT : t ∈ Set.Icc 0 T := ⟨ht.1,ht.2.le⟩
  have hG0 : 0 ≤ G := by linarith
  have hc1 : ContDiff ℝ 1 (f t) :=
    hf.c1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ht)
  have he := hmajor d t htT (f t) M hc1.continuous.measurable hM (by
    intro z
    simpa [abs_of_nonneg (hf.nonneg t ht z)] using henv t ht z)
  have henvρ (x : Space) : |density f t x| ≤ (Ce*M)*spatialWeight A x := by
    simpa [density,spatialWeight,A] using (he x).2
  let U : Distribution := fun r z => if r=t then
    match d with
    | .relativistic => f t z
    | .nonrelativistic => f t (z.1+t • z.2,z.2)
    else 0
  have hpull : ∀ r, physicalPull d U r = if r=t then f t else 0 := by
    intro r
    funext z
    cases d <;> by_cases hr : r=t <;> simp [U,physicalPull,hr]
  have hu := hcoord d U G hG0 (by
    intro r hr
    rw [hpull]
    split_ifs
    · exact hc1
    · exact contDiff_const) (by
    intro r hr z
    rw [hpull]
    split_ifs with hrt
    · subst r
      exact hfirst z
    · have hn := mul_nonneg hG0 ((phaseWeight_positive_contDiff W).2
        (z.1-r • velocity d z.2,z.2)).le
      simpa [firstOrderSize,phaseWeight,transportedWeight] using hn)
  let V : Distribution := fun _ => U t
  have hV : FixedDensityControl W T (Cc*G) V := by
    refine ⟨mul_nonneg hCc.le hG0, ?_, ?_, ?_, ?_⟩
    · intro r hr
      exact (hu t htT).1
    · exact ((hu t htT).1.continuous.comp continuous_snd).continuousOn
    · exact (((hu t htT).1.continuous_fderiv (by norm_num)).comp continuous_snd).continuousOn
    · intro r hr z
      exact (hu t htT).2 z
  have hpullV : physicalPull d V t = f t := by
    funext z
    cases d <;> simp [V,U,physicalPull]
  have hρeq : HFM.density (physicalPull d V) t = HFM.density f t := by
    funext x
    change (∫ p : Space, (physicalPull d V t) (x,p)) = _
    rw [hpullV]
    rfl
  have hd := hdensity d (Cc*G) V hV
  have hgradρ (x : Space) : ‖fderiv ℝ (density f t) x‖ ≤ D*G := by
    have hh := (hd.2.2 t htT x).1
    rw [hρeq] at hh
    simpa only [D, mul_assoc] using hh
  have hcρ : ContDiff ℝ 1 (density f t) := by
    rw [← hρeq]
    exact (density_spatial_regular W T (Cc*G) hT d V hV t htT).1
  have hρ : DensityControl A (Ce*M) (density f t) := by
    refine ⟨mul_nonneg hCe.le hM,hcρ,henvρ,⟨D*G,?_⟩⟩
    rintro y ⟨x,rfl⟩
    exact hgradρ x
  have hgn : gradientNorm (density f t) ≤ D*G := by
    exact csSup_le (Set.range_nonempty _) (by rintro y ⟨x,rfl⟩; exact hgradρ x)
  have hgn0 : 0 ≤ gradientNorm (density f t) := by
    exact (norm_nonneg _).trans (le_csSup hρ.gradient_bounded (Set.mem_range_self (0 : Space)))
  constructor
  · intro x
    have habs := field_absolute_convergence A (Ce*M) (density f t) hρ x
    have hrad := spatialWeight_coulomb_majorant A x
    have hpt (y : Space) : ‖density f t y • coulomb (x-y)‖ ≤
        (Ce*M)*(spatialWeight A y / ‖x-y‖^2) := by
      rw [norm_smul,Real.norm_eq_abs,F03Kernel.norm_coulomb]
      exact (mul_le_mul_of_nonneg_right (henvρ y) (by positivity)).trans_eq (by ring)
    calc
      ‖electricField f t x‖ ≤ ∫ y : Space, ‖density f t y • coulomb (x-y)‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ y : Space, (Ce*M)*(spatialWeight A y / ‖x-y‖^2) :=
        integral_mono habs.norm (hrad.1.const_mul _) hpt
      _ = (Ce*M) * ∫ y : Space, spatialWeight A y / ‖x-y‖^2 := integral_const_mul _ _
      _ ≤ B := mul_le_mul_of_nonneg_left (hrad.2.trans (le_abs_self _)) (mul_nonneg hCe.le hM)
      _ ≤ K := hBK
  · intro x
    have hlogG : 0 ≤ Real.log G := Real.log_nonneg hG
    have hlogbound : Real.log (1+gradientNorm (density f t)) ≤
        Real.log (1+D) + Real.log G := by
      have hh : 1+gradientNorm (density f t) ≤ (1+D)*G := by nlinarith
      have hh' := Real.log_le_log (by linarith : 0 < 1+gradientNorm (density f t)) hh
      rwa [Real.log_mul (by positivity : (1+D) ≠ 0) (by positivity : G ≠ 0)] at hh'
    have hh := hlog (density f t) hρ x
    change ‖fderiv ℝ (field (density f t)) x‖ ≤ K*(1+Real.log G)
    calc
      _ ≤ Cl * (1+Real.log (1+gradientNorm (density f t))) := hh
      _ ≤ Cl * (1+Real.log (1+D)+Real.log G) := mul_le_mul_of_nonneg_left (by linarith) hCl.le
      _ ≤ L*(1+Real.log G) := by dsimp [L]; nlinarith [mul_nonneg hlogD hlogG]
      _ ≤ K*(1+Real.log G) := mul_le_mul_of_nonneg_right hLK (by linarith)

end HFM.Evolution.ContinuationAux
end
#print axioms HFM.Evolution.ContinuationAux.instantaneous_field_log_gradient

section
open MeasureTheory Filter
open scoped Topology ENNReal BigOperators
namespace HFM.Evolution.ContinuationAux
open HFM.F05 HFM.F05WeightLogDisplacement
private theorem variable_pullback (W : Weights) (F : F04Flow.GlobalField Phase)
    (hdF : ∀ t : ℝ, Differentiable ℝ (F.toFun t))
    (hDF : Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2))
    (J : NNReal) (hJ : ∀ t z, ‖fderiv ℝ (F.toFun t) z‖ ≤ (J : ℝ))
    (f₀ : Phase → ℝ) (hf₀ : ContDiff ℝ 1 f₀)
    (M₀ V P K : ℝ) (hM₀ : 0 ≤ M₀) (hV : 0 ≤ V) (hP : 0 ≤ P)
    (hinit : ∀ z, |f₀ z| + ‖fderiv ℝ f₀ z‖ ≤ M₀ * phaseWeight W z)
    (hval : ∀ u z, ‖F.toFun u z‖ ≤ V)
    (hweight : ∀ z y, phaseWeight W y ≤ Real.exp (K*‖y-z‖) * phaseWeight W z)
    (hK : 0 ≤ K) (t : ℝ) (ht0 : 0 ≤ t)
    (b : ℝ → ℝ) (hb : IntervalIntegrable b volume 0 t)
    (hbn : ∀ u ∈ Set.Icc 0 t, 0 ≤ b u)
    (hDb : ∀ u ∈ Set.Icc 0 t, ∀ z, ‖fderiv ℝ (F.toFun u) z‖ ≤ P*(1+b u)) :
    ∀ z, |prescribedTransport F f₀ t z| + ‖fderiv ℝ (prescribedTransport F f₀ t) z‖ ≤
      M₀ * Real.exp ((K*V+P)*(t+∫ u in (0:ℝ)..t, b u)) * phaseWeight W z := by
  intro z
  have hdisp : ‖F04Flow.flow F 0 t z-z‖ ≤ V*t := by
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Set.univ) (f := fun u => F04Flow.flow F u t z)
      (f' := fun u => F.toFun u (F04Flow.flow F u t z))
      (fun u _ => ((F04Flow.flow_trajectory F t z).2 u).hasDerivWithinAt)
      (fun u _ => hval u _) convex_univ (Set.mem_univ t) (Set.mem_univ 0)
    simpa only [F04Flow.flow_initial, zero_sub, norm_neg, Real.norm_eq_abs,
      abs_of_nonneg ht0] using hh
  have hw' : phaseWeight W (F04Flow.flow F 0 t z) ≤
      Real.exp (K*V*t) * phaseWeight W z :=
    (hweight z _).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith)) ((phaseWeight_positive_contDiff W).2 z).le)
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
  have hIb : 0 ≤ ∫ u in (0:ℝ)..t, b u := intervalIntegral.integral_nonneg ht0 hbn
  have he1 : 1 ≤ Real.exp (P*(t+∫ u in (0:ℝ)..t, b u)) := Real.one_le_exp_iff.mpr (by positivity)
  have hlocal : |prescribedTransport F f₀ t z| + ‖fderiv ℝ (prescribedTransport F f₀ t) z‖ ≤
      M₀ * phaseWeight W (F04Flow.flow F 0 t z) *
        Real.exp (P*(t+∫ u in (0:ℝ)..t, b u)) := by
    rw [hchain']
    change |f₀ (F04Flow.flow F 0 t z)| + ‖_‖ ≤ _
    calc
      _ ≤ |f₀ (F04Flow.flow F 0 t z)| * Real.exp (P*(t+∫ u in (0:ℝ)..t, b u)) +
          ‖fderiv ℝ f₀ (F04Flow.flow F 0 t z)‖ * Real.exp (P*(t+∫ u in (0:ℝ)..t, b u)) :=
        add_le_add (le_mul_of_one_le_right (abs_nonneg _) he1)
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left hn (norm_nonneg _)))
      _ = (|f₀ (F04Flow.flow F 0 t z)| + ‖fderiv ℝ f₀ (F04Flow.flow F 0 t z)‖) *
          Real.exp (P*(t+∫ u in (0:ℝ)..t, b u)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hinit _) (Real.exp_pos _).le
  have hexp : Real.exp (K*V*t) * Real.exp (P*(t+∫ u in (0:ℝ)..t, b u)) ≤
      Real.exp ((K*V+P)*(t+∫ u in (0:ℝ)..t, b u)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (mul_nonneg hK hV) hIb])
  calc
    _ ≤ M₀ * (Real.exp (K*V*t)*phaseWeight W z) * Real.exp (P*(t+∫ u in (0:ℝ)..t, b u)) :=
      hlocal.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' hM₀) (Real.exp_pos _).le)
    _ = (M₀*phaseWeight W z) * (Real.exp (K*V*t)*Real.exp (P*(t+∫ u in (0:ℝ)..t, b u))) := by ring
    _ ≤ (M₀*phaseWeight W z) * Real.exp ((K*V+P)*(t+∫ u in (0:ℝ)..t, b u)) :=
      mul_le_mul_of_nonneg_left hexp (mul_nonneg hM₀ ((phaseWeight_positive_contDiff W).2 z).le)
    _ = _ := by ring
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
theorem weighted_derivative_integral_coefficient
    (W : Weights) (d : Dynamics) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀) (hf : LocalClassical W d f₀ T f)
    (M : ℝ) (hM : 0 ≤ M)
    (henv : ∀ t ∈ times T, ∀ z : Phase,
      f t z ≤ M * transportedWeight W d t z) :
    ∃ A L : ℝ, 1 ≤ A ∧ 1 ≤ L ∧ ∀ b : ℝ → ℝ,
      Measurable b →
      (∀ u ∈ times T, 0 ≤ b u) →
      (∀ S ∈ times T, IntegrableOn b (Set.Icc (0 : ℝ) S)) →
      (∀ u ∈ times T, ∀ x : Space, ‖spatialFieldDerivative f u x‖ ≤ b u) →
      ∀ t ∈ times T, ∀ z : Phase,
        firstOrderSize (f t) z ≤
          A * Real.exp (L * (t + ∫ u in (0 : ℝ)..t, b u)) *
            transportedWeight W d t z := by
  have hT : 0 ≤ T := hf.positive_time.le
  have hpos (z : Phase) : 0 < phaseWeight W z := (phaseWeight_positive_contDiff W).2 z
  have htp (u : ℝ) (z : Phase) : 0 < transportedWeight W d u z := hpos (z.1-u • velocity d z.2,z.2)
  obtain ⟨B,hB,hfield⟩ := instantaneous_field_log_gradient W d f₀ T f hf M hM henv
  have hfieldB (u : ℝ) (hu : u ∈ times T) (x : Space) : ‖electricField f u x‖ ≤ B := by
    obtain ⟨C,hC,hCbound⟩ := hf.weighted u hu
    have hg (z : Phase) : firstOrderSize (f u) z ≤ (1+C)*transportedWeight W d u z := by
      exact (hCbound u ⟨hu.1,le_rfl⟩ z).trans (mul_le_mul_of_nonneg_right (by linarith) (htp u z).le)
    exact (hfield u hu (1+C) (by linarith) hg).1 x
  let Bn : NNReal := ⟨B,by linarith⟩
  obtain ⟨P,hP,hpackage⟩ := field_package T hT
  obtain ⟨K,hK,hweight⟩ := phaseWeight_displacement W
  obtain ⟨c,hc,hsize⟩ := firstOrderSize_operator_equivalent
  obtain ⟨hinitC1,hninit,C₀,hC₀,hinit⟩ := h₀
  let V : ℝ := P*(1+B)
  let R : ℝ := K*V+P
  let A : ℝ := max 1 (c*(1+T)*(c*C₀))
  let L : ℝ := max 1 (R+K)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hA : 1 ≤ A := le_max_left _ _
  have hL : 1 ≤ L := le_max_left _ _
  refine ⟨A,L,hA,hL,?_⟩
  intro b hb hbn hbi hDb t ht z
  have ht0 : 0 ≤ t := ht.1
  have htz : 0 ≤ transportedWeight W d t z := (htp t z).le
  have htime (u : ℝ) (hu : u ∈ Set.Icc 0 t) : u ∈ times T := ⟨hu.1,hu.2.trans_lt ht.2⟩
  have htt : t ≤ T := ht.2.le
  have htT : t ∈ Set.Icc 0 T := ⟨ht.1,htt⟩
  have hbt : IntervalIntegrable b volume 0 t := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2 (hbi t ht)
  have hInt : 0 ≤ ∫ u in (0:ℝ)..t, b u := intervalIntegral.integral_nonneg ht.1 (fun u hu => hbn u (htime u hu))
  obtain ⟨D₀,hD₀⟩ := hf.field_bounded t ht
  let Dn : NNReal := ⟨max 0 D₀,le_max_left _ _⟩
  have hE : F04PhaseClamp.PrescribedSlab t (electricField f) Bn Dn := by
    refine ⟨ht.1,hf.field_continuous t ht,?_,hf.derivative_continuous t ht,?_,?_⟩
    · exact fun u hu => hf.field_differentiable u (htime u hu)
    · exact fun u hu x => hfieldB u (htime u hu) x
    · exact fun u hu x => (hD₀ u hu x).2.trans (le_max_right _ _)
  let E := F04PhaseClamp.clampedField (electricField f) t
  have he := F04PhaseClamp.clampedField_properties t (electricField f) Bn Dn hE
  have hET : F04PhaseClamp.PrescribedSlab T E Bn Dn :=
    ⟨hT,he.1.continuousOn,(fun u _ => he.2.1 u),he.2.2.1.continuousOn,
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
    let Q : NNReal := ⟨b u,hbn u (htime u hu)⟩
    have hEc : F04PhaseClamp.PrescribedSlab T (fun _ => electricField f u) Bn Q := by
      refine ⟨hT,?_,?_,?_,?_,?_⟩
      · exact ((hf.field_differentiable u (htime u hu)).continuous.comp continuous_snd).continuousOn
      · exact fun _ _ => hf.field_differentiable u (htime u hu)
      · have hs : Continuous (spatialFieldDerivative f u) := by
          exact (hf.derivative_continuous t ht).comp_continuous (continuous_const.prodMk continuous_id) (fun _ => hu)
        exact (hs.comp continuous_snd).continuousOn
      · exact fun _ _ x => hfieldB u (htime u hu) x
      · exact fun _ _ x => hDb u (htime u hu) x
    obtain ⟨Fc,hFc,hsc,hcc,hjc,hdc,hkc,hvc⟩ := hpackage d (fun _ => electricField f u) Bn Q hEc
    have heq : F.toFun u = Fc.toFun u := by
      funext q
      rw [hEq u hu, hsc u ⟨hu.1,hu.2.trans htt⟩]
      cases d <;> rfl
    rw [heq]
    exact hdc u y
  let J : NNReal := ⟨P*(1+(Dn:ℝ)),by positivity⟩
  have hJ : ∀ u y, ‖fderiv ℝ (F.toFun u) y‖ ≤ (J:ℝ) := hFD
  have hinitop (q : Phase) : |f₀ q|+‖fderiv ℝ f₀ q‖ ≤ (c*C₀)*phaseWeight W q := by
    exact (hsize f₀ hinitC1 q).2.trans ((mul_le_mul_of_nonneg_left (hinit q) hc.le).trans_eq (by dsimp [phaseWeight]; ring))
  have hbound := variable_pullback W F (fun u => (hFc1 u).differentiable (by norm_num)) hFjoint J hJ
    f₀ hinitC1 (c*C₀) V P K (by positivity) hV hP.le hinitop hFV hweight hK t ht.1 b hbt
    (fun u hu => hbn u (htime u hu)) hFDb
  have hident := transport_identity W d f₀ T f hf t ht F hEq
  have hc1 : ContDiff ℝ 1 (f t) := hf.c1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ht)
  let U : Phase → ℝ := prescribedTransport F f₀ t
  have hfix : firstOrderSize (f t) z ≤
      c*(1+T)*((c*C₀)*Real.exp (R*(t+∫ u in (0:ℝ)..t,b u))) *
        (Real.exp (K*t) * transportedWeight W d t z) := by
    cases d with
    | relativistic =>
      have heq : f t = U := funext hident
      have hu := hbound z
      have hw : phaseWeight W z ≤ Real.exp (K*t)*transportedWeight W .relativistic t z := by
        have hd : ‖z-(z.1-t • velocity .relativistic z.2,z.2)‖ ≤ t := by
          simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,max_eq_left (norm_nonneg _)]
          rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
          nlinarith [F04Velocity.norm_velocity_relativistic_le_one z.2]
        exact (hweight (z.1-t • velocity .relativistic z.2,z.2) z).trans
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hK)) (htp t z).le)
      have hs := (hsize (f t) hc1 z).1
      rw [heq] at hs
      have hh := hs.trans (mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left hw (by positivity))) hc.le)
      rw [heq]
      dsimp [R,U] at *
      nlinarith [mul_nonneg hT (show 0 ≤ c*((c*C₀)*Real.exp ((K*V+P)*(t+∫ u in (0:ℝ)..t,b u)))*(Real.exp (K*t)*transportedWeight W .relativistic t z) by positivity)]
    | nonrelativistic =>
      let S : Phase →L[ℝ] Phase :=
        ((ContinuousLinearMap.fst ℝ Space Space)-t • (ContinuousLinearMap.snd ℝ Space Space)).prod
          (ContinuousLinearMap.snd ℝ Space Space)
      have hS : ‖S‖ ≤ 1+T := by
        simp only [S,ContinuousLinearMap.opNorm_prod]
        apply max_le
        · calc
            _ ≤ ‖ContinuousLinearMap.fst ℝ Space Space‖+‖t • ContinuousLinearMap.snd ℝ Space Space‖ := norm_sub_le _ _
            _ ≤ 1+|t| *1 := add_le_add (ContinuousLinearMap.norm_fst_le ..) (by
              rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ..) (abs_nonneg _))
            _ ≤ 1+T := by simpa [abs_of_nonneg ht.1] using add_le_add_left htt 1
        · exact (ContinuousLinearMap.norm_snd_le ..).trans (by linarith)
      have heq : f t = U ∘ S := by
        funext q
        have hh := hident (S q)
        simpa [S,U] using hh
      have hUc : ContDiff ℝ 1 U := by
        apply hinitC1.comp
        exact (F04BackwardFlow.contDiff_backward_label F (fun u => (hFc1 u).differentiable (by norm_num)) hFjoint J hJ).comp (contDiff_const.prodMk contDiff_id)
      have hd : fderiv ℝ (f t) z = (fderiv ℝ U (S z)).comp S := by
        rw [heq]
        exact (((hUc.differentiable (by norm_num)) (S z)).hasFDerivAt.comp z S.hasFDerivAt).fderiv
      have hop : |f t z|+‖fderiv ℝ (f t) z‖ ≤ (1+T)*(|U (S z)|+‖fderiv ℝ U (S z)‖) := by
        rw [hd,congrFun heq z,Function.comp_apply]
        have hn := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ U (S z)) S).trans
          (mul_le_mul_of_nonneg_left hS (norm_nonneg _))
        nlinarith [mul_nonneg hT (abs_nonneg (U (S z)))]
      have hw : phaseWeight W (S z) = transportedWeight W .nonrelativistic t z := by rfl
      have hh := (hsize (f t) hc1 z).1.trans (mul_le_mul_of_nonneg_left (hop.trans
        (mul_le_mul_of_nonneg_left (hbound (S z)) (by positivity))) hc.le)
      rw [hw] at hh
      have hexp : 1 ≤ Real.exp (K*t) := Real.one_le_exp (mul_nonneg hK ht.1)
      dsimp [R,U] at *
      nlinarith [mul_le_mul_of_nonneg_left hexp (show 0 ≤ c*(1+T)*((c*C₀)*Real.exp ((K*V+P)*(t+∫ u in (0:ℝ)..t,b u)))*transportedWeight W .nonrelativistic t z by positivity)]
  have he : Real.exp (R*(t+∫ u in (0:ℝ)..t,b u))*Real.exp (K*t) ≤
      Real.exp (L*(t+∫ u in (0:ℝ)..t,b u)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hRL : R+K ≤ L := le_max_right _ _
    nlinarith [mul_nonneg hK hInt,mul_le_mul_of_nonneg_right hRL (show 0 ≤ t+∫ u in (0:ℝ)..t,b u by positivity)]
  calc
    _ ≤ c*(1+T)*((c*C₀)*Real.exp (R*(t+∫ u in (0:ℝ)..t,b u)))*(Real.exp (K*t)*transportedWeight W d t z) := hfix
    _ = (c*(1+T)*(c*C₀))*(Real.exp (R*(t+∫ u in (0:ℝ)..t,b u))*Real.exp (K*t))*transportedWeight W d t z := by ring
    _ ≤ A*Real.exp (L*(t+∫ u in (0:ℝ)..t,b u))*transportedWeight W d t z := by
      apply mul_le_mul_of_nonneg_right _ (htp t z).le
      exact mul_le_mul (le_max_right _ _) he (by positivity) (by linarith)
end HFM.Evolution.ContinuationAux
end
#print axioms HFM.Evolution.ContinuationAux.weighted_derivative_integral_coefficient
