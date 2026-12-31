import HFM.Framework.Main
noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology
namespace HFM.Revised
open HFM.F04Flow

theorem flow_pullback_C1_vlasov (F : GlobalField Phase)
    (hdF : ∀ t : ℝ, Differentiable ℝ (F.toFun t))
    (hDF : Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2))
    (L : NNReal)
    (hL : ∀ t : ℝ, ∀ y : Phase, ‖fderiv ℝ (F.toFun t) y‖ ≤ (L : ℝ))
    (f₀ : Phase → ℝ) (hf₀ : ContDiff ℝ 1 f₀) :
    ContDiff ℝ 1 (fun q : ℝ × Phase => f₀ (flow F 0 q.1 q.2)) ∧
    ∀ t z,
      deriv (fun r => f₀ (flow F 0 r z)) t +
        fderiv ℝ (fun y => f₀ (flow F 0 t y)) z (F.toFun t z) = 0 := by
  have hi := HFM.F04BackwardFlow.contDiff_backward_label F hdF hDF L hL
  refine ⟨hf₀.comp hi,?_⟩
  intro t z
  have hs : ContDiff ℝ 1 (fun y : Phase => flow F 0 t y) :=
    hi.comp (contDiff_const.prodMk contDiff_id)
  have hcomp := (hf₀.differentiable (by norm_num) (flow F 0 t z)).hasFDerivAt
  have htime := hcomp.comp_hasDerivAt t
    (HFM.F04BackwardFlow.hasDerivAt_flow_base_time F hdF hDF L hL t z)
  change deriv (f₀ ∘ fun r => flow F 0 r z) t + (fderiv ℝ (f₀ ∘ fun y => flow F 0 t y) z) (F.toFun t z) = 0
  rw [htime.deriv, fderiv_comp z (hf₀.differentiable (by norm_num) _) (hs.differentiable (by norm_num) z)]
  simp only [ContinuousLinearMap.comp_apply, map_neg, neg_add_cancel]
end HFM.Revised
