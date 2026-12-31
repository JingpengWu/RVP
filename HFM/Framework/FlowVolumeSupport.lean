import HFM.Framework.LocalConstructionSupport
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section

section replay_volume_0
-- MODULE HFM.F04C1VolumeBridge

open MeasureTheory
namespace HFM.F04JacobianVolume

theorem measurePreserving_of_c1_bijective_abs_det_one
    (ψ : Phase → Phase) (hψ : ContDiff ℝ 1 ψ) (hbij : Function.Bijective ψ)
    (hdet : ∀ z : Phase, |(fderiv ℝ ψ z).toLinearMap.det| = 1) :
    MeasurePreserving ψ (volume : Measure Phase) volume := by
  let : (volume : Measure Phase).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  refine ⟨hψ.continuous.measurable, ?_⟩
  have hm := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure Phase)
    (s := Set.univ) (f := ψ) (f' := fun z => fderiv ℝ ψ z)
    nullMeasurableSet_univ (fun z _ => (hd z).hasFDerivAt.hasFDerivWithinAt)
    hbij.1.injOn
  simpa [hdet, Set.image_univ, hbij.2.range_eq] using hm

end HFM.F04JacobianVolume

end replay_volume_0

section replay_volume_1
-- MODULE HFM.F04Determinant


namespace HFM.F04Determinant

/-- The determinant differential identity for M'=AM at a single time.
No inverse or nonvanishing determinant is required, including at singular M(t).
A may be the instantaneous value of a time-dependent coefficient path. -/
theorem hasDerivAt_det_of_left_mul
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ℝ → Matrix ι ι ℝ) (A : Matrix ι ι ℝ) (t : ℝ)
    (hM : HasDerivAt M (A * M t) t) :
    HasDerivAt (fun s : ℝ => Matrix.det (M s))
      (Matrix.trace A * Matrix.det (M t)) t := by
  let D : ContinuousMultilinearMap ℝ (fun _ : ι => ι → ℝ) ℝ :=
    { (Matrix.detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ).toMultilinearMap with
      cont := by
        change Continuous (fun m : Matrix ι ι ℝ => Matrix.det m)
        simp_rw [Matrix.det_apply']
        fun_prop }
  have hd := (D.hasFDerivAt (M t)).comp_hasDerivAt t hM
  change HasDerivAt (fun s => Matrix.det (M s))
    (D.linearDeriv (M t) (A * M t)) t at hd
  apply hd.congr_deriv
  change D.linearDeriv (fun i j => M t i j) (fun i j => (A * M t) i j) = _
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  have hr (i : ι) : (A * M t) i = ∑ j : ι, A i j • M t j := by
    ext j
    simp [Matrix.mul_apply, Finset.sum_apply]
  simp_rw [hr]
  change (∑ i : ι, Matrix.det ((M t).updateRow i (∑ j : ι, A i j • M t j))) = _
  simp_rw [Matrix.det_updateRow_sum, smul_eq_mul]
  rw [← Finset.sum_mul]
  rfl

end HFM.F04Determinant

end replay_volume_1

section replay_volume_2
-- MODULE HFM.F04FlowC1Slice

namespace HFM.F04InitialDerivative
open F04Flow

theorem contDiff_flow_slice (F : GlobalField Phase)
    (hdF : ∀ t : ℝ, Differentiable ℝ (F.toFun t))
    (hDF : Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2))
    (L : NNReal)
    (hL : ∀ t : ℝ, ∀ y : Phase, ‖fderiv ℝ (F.toFun t) y‖ ≤ (L : ℝ))
    (t s : ℝ) : ContDiff ℝ 1 (fun z : Phase => flow F t s z) := by
  apply contDiff_one_iff_fderiv.2
  obtain ⟨hA, hd⟩ := hasFDerivAt_flow_initial F hdF hDF L hL s
  constructor
  · intro z
    exact (hd t z).differentiableAt
  · exact (fderiv_flow_joint_continuous F hdF hDF L hL s).comp
      (continuous_const.prodMk continuous_id)

end HFM.F04InitialDerivative

end replay_volume_2

section replay_volume_3
-- MODULE HFM.F04Liouville

namespace HFM.F04JacobianVolume

theorem matrix_liouville_trace_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A U : ℝ → Matrix ι ι ℝ) (hA : Continuous A)
    (htrace : ∀ t : ℝ, Matrix.trace (A t) = 0) (s : ℝ)
    (hinit : U s = 1)
    (hU : ∀ t : ℝ, HasDerivAt U (A t * U t) t) :
    ∀ t : ℝ, Matrix.det (U t) = 1 := by
  have hd (t : ℝ) : HasDerivAt (fun u => Matrix.det (U u)) 0 t := by
    simpa [htrace t] using
      F04Determinant.hasDerivAt_det_of_left_mul U (A t) t (hU t)
  intro t
  have he := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) t s
  simpa [hinit] using he

end HFM.F04JacobianVolume

end replay_volume_3

section replay_volume_4
-- MODULE HFM.F04FlowJacobian

set_option maxHeartbeats 800000


namespace HFM.F04JacobianVolume
open F04Flow F04InitialDerivative
open scoped Matrix.Norms.Elementwise

theorem flow_jacobian_one (F : GlobalField Phase)
    (hdF : ∀ t : ℝ, Differentiable ℝ (F.toFun t))
    (hDF : Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2))
    (L : NNReal)
    (hL : ∀ t : ℝ, ∀ y : Phase, ‖fderiv ℝ (F.toFun t) y‖ ≤ (L : ℝ))
    (htrace : ∀ (t : ℝ) (y : Phase),
      LinearMap.trace ℝ Phase (fderiv ℝ (F.toFun t) y).toLinearMap = 0)
    (t s : ℝ) (z : Phase) :
    (fderiv ℝ (fun y : Phase => flow F t s y) z).toLinearMap.det = 1 := by
  classical
  obtain ⟨hA, hd⟩ := hasFDerivAt_flow_initial F hdF hDF L hL s
  let b := Module.finBasis ℝ Phase
  let M : (Phase →L[ℝ] Phase) →ₗ[ℝ] Matrix (Fin (Module.finrank ℝ Phase)) (Fin (Module.finrank ℝ Phase)) ℝ :=
    { toFun := fun B => LinearMap.toMatrix b b B.toLinearMap
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  let C := M.toContinuousLinearMap
  let A := coefficient F s z
  let U := fun u => variational F s L hA hL u z
  have hs := Classical.choose_spec (F04Variation.linear_variational_IVP (coefficient F s z)
    (hA z) L (fun u => hL u (flow F u s z)) s)
  have hi : C (U s) = 1 := by
    change LinearMap.toMatrix b b (U s).toLinearMap = 1
    have hUs : U s = ContinuousLinearMap.id ℝ Phase := hs.2.1
    rw [hUs]
    simp
  have hdu (u : ℝ) : HasDerivAt (fun v => C (U v)) (C (A u) * C (U u)) u := by
    have hu : HasDerivAt U ((A u).comp (U u)) u := hs.2.2.1 u
    have hc : HasFDerivAt C C (U u) := C.hasFDerivAt
    have hh : HasDerivAt (fun v => C (U v)) (C ((A u).comp (U u))) u :=
      HasFDerivAt.comp_hasDerivAt (l := fun B => C B) (l' := C) (f := U) u hc hu
    have he : C ((A u).comp (U u)) = C (A u) * C (U u) := by
      change LinearMap.toMatrix b b ((A u).toLinearMap.comp (U u).toLinearMap) = _
      exact LinearMap.toMatrix_comp b b b _ _
    rw [he] at hh
    exact hh
  have htr (u : ℝ) : Matrix.trace (C (A u)) = 0 := by
    change Matrix.trace (LinearMap.toMatrix b b (A u).toLinearMap) = 0
    rw [← LinearMap.trace_eq_matrix_trace ℝ b]
    exact htrace u (flow F u s z)
  have hdet := matrix_liouville_trace_zero (fun u => C (A u)) (fun u => C (U u))
    (C.continuous.comp (hA z)) htr s hi hdu t
  rw [(hd t z).fderiv]
  exact (LinearMap.det_toMatrix b (U t).toLinearMap).symm.trans hdet

end HFM.F04JacobianVolume

end replay_volume_4

section replay_volume_5
-- MODULE HFM.F04FlowVolume


open MeasureTheory
namespace HFM.F04JacobianVolume
open F04Flow F04InitialDerivative

theorem flow_measurePreserving (F : GlobalField Phase)
    (hdF : ∀ t : ℝ, Differentiable ℝ (F.toFun t))
    (hDF : Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2))
    (L : NNReal)
    (hL : ∀ t : ℝ, ∀ y : Phase, ‖fderiv ℝ (F.toFun t) y‖ ≤ (L : ℝ))
    (htrace : ∀ (t : ℝ) (y : Phase),
      LinearMap.trace ℝ Phase (fderiv ℝ (F.toFun t) y).toLinearMap = 0)
    (t s : ℝ) :
    MeasurePreserving (fun z : Phase => flow F t s z) (volume : Measure Phase) volume ∧
    MeasurePreserving (fun z : Phase => flow F s t z) (volume : Measure Phase) volume := by
  have hp (a b : ℝ) : MeasurePreserving (fun z : Phase => flow F a b z)
      (volume : Measure Phase) volume := by
    apply measurePreserving_of_c1_bijective_abs_det_one _
      (contDiff_flow_slice F hdF hDF L hL a b)
    · exact ⟨(flow_inverse F a b).1.injective, (flow_inverse F a b).2.surjective⟩
    · intro z
      rw [flow_jacobian_one F hdF hDF L hL htrace a b z]
      exact abs_one
  exact ⟨hp t s, hp s t⟩

end HFM.F04JacobianVolume

end replay_volume_5

section replay_volume_6
-- MODULE HFM.F04PhaseTrace


namespace HFM.F04PhaseClamp

def phaseBasis : Module.Basis (Fin 3 ⊕ Fin 3) ℝ Phase :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.prod
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

def phaseDerivativeMatrix (d : Dynamics) (E : ℝ → Space → Space)
    (t : ℝ) (z : Phase) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  LinearMap.toMatrix phaseBasis phaseBasis (phaseDerivative d E t z).toLinearMap

/-- A03: every diagonal entry vanishes, and hence the trace is zero. -/
theorem phaseDerivative_trace_zero (d : Dynamics) (E : ℝ → Space → Space)
    (t : ℝ) (z : Phase) :
    (∀ i, phaseDerivativeMatrix d E t z i i = 0) ∧
    Matrix.trace (phaseDerivativeMatrix d E t z) = 0 := by
  have hd : ∀ i, phaseDerivativeMatrix d E t z i i = 0 := by
    intro i
    cases i <;> simp [phaseDerivativeMatrix, LinearMap.toMatrix_apply,
      phaseBasis, phaseDerivative]
  exact ⟨hd, by simp [Matrix.trace, hd]⟩

end HFM.F04PhaseClamp

end replay_volume_6

section replay_volume_7
-- MODULE HFM.F04PhaseFDerivTrace


namespace HFM.F04PhaseClamp

theorem phaseField_fderiv_trace_zero (d : Dynamics) (E : ℝ → Space → Space)
    (t : ℝ) (hE : Differentiable ℝ (E t)) (z : Phase) :
    Matrix.trace (LinearMap.toMatrix phaseBasis phaseBasis
      (fderiv ℝ (phaseField d E t) z).toLinearMap) = 0 := by
  rw [(phaseField_hasFDerivAt d E t hE z).2]
  exact (phaseDerivative_trace_zero d E t z).2

end HFM.F04PhaseClamp

end replay_volume_7

#print axioms HFM.F04JacobianVolume.measurePreserving_of_c1_bijective_abs_det_one
#print axioms HFM.F04Determinant.hasDerivAt_det_of_left_mul
#print axioms HFM.F04InitialDerivative.contDiff_flow_slice
#print axioms HFM.F04JacobianVolume.matrix_liouville_trace_zero
#print axioms HFM.F04JacobianVolume.flow_jacobian_one
#print axioms HFM.F04JacobianVolume.flow_measurePreserving
#print axioms HFM.F04PhaseClamp.phaseDerivative_trace_zero
#print axioms HFM.F04PhaseClamp.phaseField_fderiv_trace_zero
