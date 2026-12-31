import HFM.Revised.Local
import HFM.Revised.Approximation

import HFM.Revised.GradientLimit
import HFM.Revised.LimitIdentification
import HFM.Revised.Extracted
import HFM.Revised.FieldLimitTools
import HFM.Revised.PhaseFields
import HFM.Revised.FlowStability
import HFM.Revised.PullbackPDE
import HFM.Revised.TrajectoryTransport
import HFM.Revised.DensityLimit
import HFM.Revised.SlicePackage
noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology
namespace HFM.Revised

theorem limit_of_uniform_approximants_with_bounds (W : Exponents) (d : Dynamics)
    (χ : HFM.Evolution.Cutoff) (f₀ : Phase → ℝ) (h₀ : InitialData W f₀)
    (A : ApproximateInitialData W χ f₀) (S R : ℝ) (hS : 0 ≤ S) (hSR : S < R)
    (f : ℕ → Distribution)
    (hf : ∀ n, HFM.GlobalClassical W.legacy d
      (doubleCutoffData χ A.phase f₀ n) (f n))
    (C : ℝ) (hC : 0 ≤ C)
    (hvalue : ∀ n t, t ∈ Set.Icc 0 R → ∀ z,
      |f n t z| ≤ C * solutionWeight W d t z)
    (hgrad : ∀ n t, t ∈ Set.Icc 0 R → ∀ z,
      ‖fderiv ℝ (f n t) z‖ ≤ C)
    (hfield : ∀ n t, t ∈ Set.Icc 0 R → ∀ x,
      ‖electricField (f n) t x‖ ≤ C ∧
      ‖spatialFieldDerivative (f n) t x‖ ≤ C) :
    ∃ g : Distribution, LocalClassicalOn W d f₀ S g ∧
      (∀ t ∈ Set.Icc 0 S, ∀ z, |g t z| ≤ C * solutionWeight W d t z ∧
        ‖fderiv ℝ (g t) z‖ ≤ C) ∧
      (∀ t ∈ Set.Icc 0 S, ∀ x, ‖electricField g t x‖ ≤ C ∧
        ‖spatialFieldDerivative g t x‖ ≤ C) := by
  classical
  have hR : 0 < R := hS.trans_lt hSR
  obtain ⟨φ,hφ,g,hgc,hpoint,hgn,hgv,hcompact⟩ :=
    extracted_uniform_approximants W d χ f₀ h₀ A S R hS hSR f hf C hC hvalue hgrad hfield
  let fn : ℕ → Distribution := fun n => f (φ n)
  have hfn (n : ℕ) := hf (φ n)
  have hvs : ∀ n t, t ∈ Set.Icc 0 R → ∀ z, |fn n t z| ≤ C*solutionWeight W d t z :=
    fun n t ht z => hvalue (φ n) t ht z
  have hgs : ∀ n t, t ∈ Set.Icc 0 R → ∀ z, ‖fderiv ℝ (fn n t) z‖ ≤ C :=
    fun n t ht z => hgrad (φ n) t ht z
  have hgcont (t : ℝ) (ht : t ∈ Set.Icc 0 R) : Continuous (g t) :=
    hgc.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ht)
  obtain ⟨hintn,hintg,hrhou⟩ := density_limit_global W d R C hR.le hC fn g
    (fun n t ht => ((hf (φ n)).c1.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun _ => ht.1)).continuous)
    hgcont hvs hgv hcompact
  obtain ⟨V,hVa,hVb,M,H,β,hM,hH,hβ,hβ0,hβ1,hpackage⟩ :=
    density_slice_package W d R C hR.le hC
      (fun n => doubleCutoffData χ A.phase f₀ (φ n)) fn hfn hvs hgs
  obtain ⟨Ml,hMl,hlimit⟩ := density_limit_envelope W d R C hR.le hC
  let D := max M Ml
  have hD : 0 ≤ D := hM.trans (le_max_left _ _)
  have henvn (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc 0 R) (x : Space) :
      |density (fn n) t x| ≤ D*HFM.spatialWeight V.legacy x := by
    exact ((hpackage n t ht).1.envelope x).trans
      (mul_le_mul_of_nonneg_right (le_max_left M Ml) (by simp only [HFM.spatialWeight,Exponents.legacy,neg_zero,Real.rpow_zero,mul_one]; exact Real.rpow_nonneg (Real.sqrt_nonneg _) _))
  have henvg (t : ℝ) (ht : t ∈ Set.Icc 0 R) (x : Space) :
      |density g t x| ≤ D*HFM.spatialWeight V.legacy x := by
    have hh := (hlimit g hgcont hgv t ht).2 x
    have heq : HFM.spatialWeight V.legacy x = bracket x ^ (-HFM.F05.densityExponent W.legacy) := by
      simp [HFM.spatialWeight,Exponents.legacy,hVa]
    rw [heq]
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right M Ml) (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
  have hfieldconv := uniform_coulomb_convergence V D R hD
    (fun n => density (fn n)) (density g)
    (fun n t ht => (hpackage n t ht).1.c1.continuous.measurable)
    (fun t ht => (hlimit g hgcont hgv t ht).1)
    henvn henvg hrhou
  have hgradcauchy := density_convergence_field_gradient_cauchy V β M H R hβ0 hβ1 hM hH
    (fun n => density (fn n)) (density g)
    (fun n t ht => (hpackage n t ht).1)
    (fun n t ht => (hpackage n t ht).2.1) hrhou
  have hprescribed := prescribed_limit_field R C hR.le hC fn g
    (fun n => (hf (φ n)).field_continuous R hR.le)
    (fun n t ht => (hf (φ n)).field_differentiable t ht.1)
    (fun n => (hf (φ n)).field_derivative_continuous R hR.le)
    (fun n t ht x => hfield (φ n) t ht x)
    hfieldconv hgradcauchy
  let B : NNReal := ⟨C,hC⟩
  let F := prescribedPhaseField d R B (electricField g) hprescribed
  have hregular := prescribedPhaseField_regular d R B (electricField g) hprescribed
  let a₀ : Distribution := fun t z => f₀ (HFM.F04Flow.flow F 0 t z)
  have hC1 := (flow_pullback_C1_vlasov F hregular.1 hregular.2.1
    (max 1 B) hregular.2.2 f₀ h₀.1).1
  have hpde := (flow_pullback_C1_vlasov F hregular.1 hregular.2.1
    (max 1 B) hregular.2.2 f₀ h₀.1).2
  have hpresn (n : ℕ) : HFM.F04PhaseClamp.PrescribedSlab R (electricField (fn n)) B B := by
    refine ⟨hR.le,(hf (φ n)).field_continuous R hR.le,?_,
      (hf (φ n)).field_derivative_continuous R hR.le,?_,?_⟩
    · intro t ht
      exact (hf (φ n)).field_differentiable t ht.1
    · intro t ht x
      exact (hfield (φ n) t ht x).1
    · intro t ht x
      exact (hfield (φ n) t ht x).2
  let Fn := fun n => prescribedPhaseField d R B (electricField (fn n)) (hpresn n)
  have hphaseconv := prescribedPhaseField_convergence d R B (fun n => electricField (fn n))
    (electricField g) hpresn hprescribed hfieldconv
  have hflowconv := uniform_field_flow_value_limits R Fn F (max 1 B) hR.le
    (fun n t => (Fn n).lipschitz t) hphaseconv
  have hlabels (t : ℝ) (ht : t ∈ Set.Icc 0 R) (z : Phase) :
      Tendsto (fun n => HFM.F04Flow.flow (Fn n) 0 t z) atTop
        (𝓝 (HFM.F04Flow.flow F 0 t z)) := by
    apply Metric.tendsto_atTop.mpr
    intro eps heps
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hflowconv (eps/2) (by positivity))
    refine ⟨N,fun n hn => ?_⟩
    rw [dist_eq_norm]
    exact (hN n hn t ht z).2.trans_lt (by linarith)
  have hrepn (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc 0 R) (z : Phase) :
      fn n t z = doubleCutoffData χ A.phase f₀ (φ n) (HFM.F04Flow.flow (Fn n) 0 t z) := by
    have htraj (r : ℝ) (hr : r ∈ Set.Icc 0 R) (w : Phase) :
        HasDerivAt (fun s => HFM.F04Flow.flow (Fn n) s 0 w)
          (velocity d (HFM.F04Flow.flow (Fn n) r 0 w).2,
            electricField (fn n) r (HFM.F04Flow.flow (Fn n) r 0 w).1) r := by
      have hh := (HFM.F04Flow.flow_trajectory (Fn n) 0 w).2 r
      have he := (HFM.F04PhaseClamp.clampedField_properties R (electricField (fn n)) B B (hpresn n)).2.2.2.2.2 r hr
      simpa only [Fn,prescribedPhaseField,HFM.F04PhaseClamp.phaseField,he] using hh
    have htr := solution_transport_along_trajectory W.legacy d _ (fn n) (hfn n) R
      (fun r w => HFM.F04Flow.flow (Fn n) r 0 w)
      (HFM.F04Flow.flow_initial (Fn n) 0)
      (fun w => (HFM.F04Flow.flow_trajectory (Fn n) 0 w).1.continuous)
      htraj t ht (HFM.F04Flow.flow (Fn n) 0 t z)
    have hi := (HFM.F04Flow.flow_inverse (Fn n) t 0).2 z
    simpa only [hi] using htr
  have haini (K : Set Phase) (hK : IsCompact K) :
      ∃ N : ℕ, ∀ n, N ≤ n → ∀ z ∈ K, doubleCutoffData χ A.phase f₀ (φ n) z = f₀ z := by
    obtain ⟨N,hN⟩ := A.eventually_equal K hK
    exact ⟨N,fun n hn z hz => hN (φ n) (hn.trans (hφ.id_le n)) z hz⟩
  have heq := flow_transport_limit R f₀ h₀.1.continuous
    (fun n => doubleCutoffData χ A.phase f₀ (φ n)) fn g
    (fun n t z => HFM.F04Flow.flow (Fn n) 0 t z)
    (fun t z => HFM.F04Flow.flow F 0 t z) haini hrepn hlabels hpoint
  have hsub (t : ℝ) (ht : t ∈ Set.Icc 0 S) : t ∈ Set.Icc 0 R :=
    ⟨ht.1,ht.2.trans hSR.le⟩
  have hslice (t : ℝ) (ht : t ∈ Set.Icc 0 R) : a₀ t = g t :=
    funext (fun z => (heq t ht z).symm)
  have hEf (t : ℝ) (ht : t ∈ Set.Icc 0 R) : electricField a₀ t = electricField g t := by
    unfold electricField density
    rw [hslice t ht]
  have hgradlim := gradient_bound_of_pointwise_limit fn g R C hC
    (fun n t ht => ((hf (φ n)).c1.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun _ => ht.1)).differentiable (by norm_num)) hgs hpoint
  have ha₀c (t : ℝ) : ContDiff ℝ 1 (a₀ t) :=
    hC1.comp (contDiff_const.prodMk contDiff_id)
  have ha₀t (t : ℝ) (z : Phase) : DifferentiableAt ℝ (fun r => a₀ r z) t :=
    (hC1.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) t
  have hfi (t : ℝ) (ht : t ∈ Set.Icc 0 R) (x : Space) :
      Integrable (fun y => density a₀ t y • coulomb (x-y)) := by
    have hh := HFM.spatialWeight_coulomb_majorant V.legacy x
    have he (y : Space) : |density a₀ t y| ≤ D*HFM.spatialWeight V.legacy y := by
      unfold density
      rw [hslice t ht]
      exact henvg t ht y
    have hm : Measurable (density a₀ t) := by
      unfold density
      rw [hslice t ht]
      exact (hlimit g hgcont hgv t ht).1
    apply (hh.1.const_mul D).mono'
      ((hm.smul (by unfold coulomb; fun_prop)).aestronglyMeasurable)
    filter_upwards [] with y
    change ‖density a₀ t y • coulomb (x-y)‖ ≤ D*(HFM.spatialWeight V.legacy y/‖x-y‖^2)
    rw [norm_smul,Real.norm_eq_abs,HFM.F03Kernel.norm_coulomb]
    exact (mul_le_mul_of_nonneg_right (he y) (by positivity)).trans_eq (by ring)
  refine ⟨a₀, ?_, ?_, ?_⟩
  refine ⟨hC1.contDiffOn,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    exact ha₀c t
  · intro t ht x p
    exact (ha₀t t (x,p)).differentiableWithinAt
  · intro t ht z
    rw [hslice t (hsub t ht)]
    exact hgn t (hsub t ht) z
  · intro z
    change f₀ (HFM.F04Flow.flow F 0 0 z) = f₀ z
    rw [HFM.F04Flow.flow_initial]
  · intro t ht x
    rw [hslice t (hsub t ht)]
    exact hintg t (hsub t ht) x
  · intro t ht x
    exact hfi t (hsub t ht) x
  · intro t ht
    rw [hEf t (hsub t ht)]
    exact hprescribed.spatial_differentiable t (hsub t ht)
  · intro t ht x p
    have htime := (ha₀t t (x,p)).hasDerivAt.hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Ici 0) t ht.1)
    rw [htime]
    have he := (HFM.F04PhaseClamp.clampedField_properties R (electricField g) B B hprescribed).2.2.2.2.2 t (hsub t ht)
    have hh := hpde t (x,p)
    have hFs : F.toFun t (x,p) = (velocity d p,electricField a₀ t x) := by
      change (velocity d p,HFM.F04PhaseClamp.clampedField (electricField g) R t x) = _
      rw [he,hEf t (hsub t ht)]
    rw [hFs] at hh
    exact hh
  · intro T hT
    refine ⟨C,hC,?_⟩
    intro t ht z
    have htr : t ∈ Set.Icc 0 R := ⟨ht.1,ht.2.trans (hT.2.trans hSR.le)⟩
    rw [hslice t htr]
    exact hgv t htr z
  · intro T hT
    refine ⟨C,hC,?_⟩
    intro t ht z
    have htr : t ∈ Set.Icc 0 R := ⟨ht.1,ht.2.trans (hT.2.trans hSR.le)⟩
    rw [hslice t htr]
    exact (hgradlim t htr).2 z
  · intro T hT
    exact (hprescribed.continuous.mono (fun q hq =>
      ⟨hq.1,hq.2.trans (hT.2.trans hSR.le)⟩)).congr
      (fun q hq => congrFun (hEf q.1 ⟨hq.1,hq.2.trans (hT.2.trans hSR.le)⟩) q.2)
  · intro T hT
    exact (hprescribed.derivative_continuous.mono (fun q hq =>
      ⟨hq.1,hq.2.trans (hT.2.trans hSR.le)⟩)).congr
      (fun q hq => by
        change fderiv ℝ (electricField a₀ q.1) q.2 = fderiv ℝ (electricField g q.1) q.2
        rw [hEf q.1 ⟨hq.1,hq.2.trans (hT.2.trans hSR.le)⟩])
  · intro T hT
    refine ⟨C,?_⟩
    intro t ht x
    have htr : t ∈ Set.Icc 0 R := ⟨ht.1,ht.2.trans (hT.2.trans hSR.le)⟩
    have he := hEf t htr
    unfold spatialFieldDerivative
    rw [he]
    exact ⟨hprescribed.field_bound t htr x,hprescribed.derivative_bound t htr x⟩
  · intro t ht z
    rw [hslice t (hsub t ht)]
    exact ⟨hgv t (hsub t ht) z, (hgradlim t (hsub t ht)).2 z⟩
  · intro t ht x
    have htr := hsub t ht
    unfold spatialFieldDerivative
    rw [hEf t htr]
    exact ⟨hprescribed.field_bound t htr x,hprescribed.derivative_bound t htr x⟩

theorem limit_of_uniform_approximants_of_lt (W : Exponents) (d : Dynamics)
    (χ : HFM.Evolution.Cutoff) (f₀ : Phase → ℝ) (h₀ : InitialData W f₀)
    (A : ApproximateInitialData W χ f₀) (S R : ℝ) (hS : 0 ≤ S) (hSR : S < R)
    (f : ℕ → Distribution)
    (hf : ∀ n, HFM.GlobalClassical W.legacy d
      (doubleCutoffData χ A.phase f₀ n) (f n))
    (C : ℝ) (hC : 0 ≤ C)
    (hvalue : ∀ n t, t ∈ Set.Icc 0 R → ∀ z,
      |f n t z| ≤ C * solutionWeight W d t z)
    (hgrad : ∀ n t, t ∈ Set.Icc 0 R → ∀ z,
      ‖fderiv ℝ (f n t) z‖ ≤ C)
    (hfield : ∀ n t, t ∈ Set.Icc 0 R → ∀ x,
      ‖electricField (f n) t x‖ ≤ C ∧
      ‖spatialFieldDerivative (f n) t x‖ ≤ C) :
    ∃ g : Distribution, LocalClassicalOn W d f₀ S g := by
  obtain ⟨g,hg,_⟩ := limit_of_uniform_approximants_with_bounds W d χ f₀ h₀ A S R hS hSR
    f hf C hC hvalue hgrad hfield
  exact ⟨g,hg⟩

theorem limit_of_uniform_approximants (W : Exponents) (d : Dynamics)
    (χ : HFM.Evolution.Cutoff) (f₀ : Phase → ℝ) (h₀ : InitialData W f₀)
    (A : ApproximateInitialData W χ f₀) (S : ℝ) (hS : 0 ≤ S)
    (f : ℕ → Distribution)
    (hf : ∀ n, HFM.GlobalClassical W.legacy d
      (doubleCutoffData χ A.phase f₀ n) (f n))
    (C : ℝ) (hC : 0 ≤ C)
    (hvalue : ∀ n t, t ∈ Set.Icc 0 (S+1) → ∀ z,
      |f n t z| ≤ C * solutionWeight W d t z)
    (hgrad : ∀ n t, t ∈ Set.Icc 0 (S+1) → ∀ z,
      ‖fderiv ℝ (f n t) z‖ ≤ C)
    (hfield : ∀ n t, t ∈ Set.Icc 0 (S+1) → ∀ x,
      ‖electricField (f n) t x‖ ≤ C ∧
      ‖spatialFieldDerivative (f n) t x‖ ≤ C) :
    ∃ g : Distribution, LocalClassicalOn W d f₀ S g := by
  exact limit_of_uniform_approximants_of_lt W d χ f₀ h₀ A S (S+1) hS
    (by linarith) f hf C hC hvalue hgrad hfield




end HFM.Revised
