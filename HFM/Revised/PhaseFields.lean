import HFM.Framework.Main
noncomputable section
open MeasureTheory Filter Set
open scoped NNReal Topology
namespace HFM.Revised
open HFM.F04PhaseClamp HFM.F04Flow

def prescribedPhaseField (d : Dynamics) (R : ℝ) (B : NNReal)
    (E : ℝ → Space → Space) (hE : PrescribedSlab R E B B) :
    GlobalField Phase :=
  let hc := clampedField_properties R E B B hE
  ⟨phaseField d (clampedField E R),
    (phaseField_joint_continuity d _ hc.1 hc.2.2.1).1,
    max 1 B, (phaseField_lipschitz d _ B hc.2.1 hc.2.2.2.2.1).2⟩

theorem prescribedPhaseField_regular (d : Dynamics) (R : ℝ) (B : NNReal)
    (E : ℝ → Space → Space) (hE : PrescribedSlab R E B B) :
    (∀ t, Differentiable ℝ ((prescribedPhaseField d R B E hE).toFun t)) ∧
    Continuous (fun q : ℝ × Phase =>
      fderiv ℝ ((prescribedPhaseField d R B E hE).toFun q.1) q.2) ∧
    (∀ t z, ‖fderiv ℝ ((prescribedPhaseField d R B E hE).toFun t) z‖ ≤ (max (1:NNReal) B : ℝ)) := by
  obtain ⟨hc,hd,hdc,hb,hdb,he⟩ := clampedField_properties R E B B hE
  have hj := phaseField_joint_continuity d (clampedField E R) hc hdc
  refine ⟨?_,?_,?_⟩
  · intro t z
    exact (phaseField_hasFDerivAt d _ t (hd t) z).1.differentiableAt
  · have hfun : (fun q : ℝ × Phase => fderiv ℝ ((prescribedPhaseField d R B E hE).toFun q.1) q.2) =
        (fun q => phaseDerivative d (clampedField E R) q.1 q.2) := by
      funext q
      exact (phaseField_hasFDerivAt d _ q.1 (hd q.1) q.2).2
    rw [hfun]
    exact hj.2
  · intro t z
    change ‖fderiv ℝ (phaseField d (clampedField E R) t) z‖ ≤ (max (1:NNReal) B : ℝ)
    rw [(phaseField_hasFDerivAt d _ t (hd t) z).2]
    exact (phaseField_lipschitz d _ B hd hdb).1 t z

theorem prescribedPhaseField_convergence (d : Dynamics) (R : ℝ) (B : NNReal)
    (En : ℕ → ℝ → Space → Space) (E : ℝ → Space → Space)
    (hn : ∀ n, PrescribedSlab R (En n) B B) (hE : PrescribedSlab R E B B)
    (hu : TendstoUniformlyOn (fun n (q : ℝ × Space) => En n q.1 q.2)
      (fun q => E q.1 q.2) atTop (slab R)) :
    TendstoUniformlyOn
      (fun n (q : ℝ × Phase) => (prescribedPhaseField d R B (En n) (hn n)).toFun q.1 q.2)
      (fun q => (prescribedPhaseField d R B E hE).toFun q.1 q.2)
      atTop {q | q.1 ∈ Icc 0 R} := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro eps heps
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu eps heps] with n h q hq
  have ht := (clampTime_properties R hE.nonneg).2.1 q.1
  have hh := h (clampTime R q.1,q.2.1) ht
  simpa [prescribedPhaseField,phaseField,clampedField,dist_eq_norm,Prod.norm_def] using hh
end HFM.Revised
