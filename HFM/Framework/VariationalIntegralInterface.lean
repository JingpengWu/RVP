import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open MeasureTheory
namespace HFM.VariationalIntegral
theorem backward_variational_integral_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a s : ℝ) (has : a ≤ s)
    (A U : ℝ → E →L[ℝ] E)
    (hA : Continuous A) (hU : ContDiff ℝ 1 U)
    (hterminal : U s = ContinuousLinearMap.id ℝ E)
    (hderiv : ∀ u ∈ Set.Icc a s,
      HasDerivAt U ((A u).comp (U u)) u)
    (b : ℝ → ℝ) (hb : IntervalIntegrable b volume a s)
    (hbnonneg : ∀ u ∈ Set.Icc a s, 0 ≤ b u)
    (hbound : ∀ u ∈ Set.Icc a s, ‖A u‖ ≤ b u) :
    ‖U a‖ ≤ Real.exp (∫ u in a..s, b u) := by
  let c : ℝ → ℝ := fun x => ‖A (-x)‖
  have hc : Continuous c := (hA.comp continuous_neg).norm
  let V : ℝ → E →L[ℝ] E := fun x => U (-x)
  have hV : Continuous V := hU.continuous.comp continuous_neg
  have hVD : ∀ x ∈ Set.Ico (-s) (-a),
      HasDerivWithinAt V (-((A (-x)).comp (U (-x)))) (Set.Ici x) x := by
    intro x hx
    have hx' : -x ∈ Set.Icc a s := by constructor <;> linarith [hx.1, hx.2]
    have hd := (hderiv (-x) hx').scomp x (hasDerivAt_neg x)
    simpa only [V, Function.comp_def, neg_one_smul] using hd.hasDerivWithinAt
  have happrox : ∀ ε : ℝ, 0 < ε →
      ‖U a‖ ≤ Real.exp ((∫ x in -s..-a, c x) + ε * (-a - -s)) := by
    intro ε hε
    let B : ℝ → ℝ := fun x => Real.exp ((∫ u in -s..x, c u) + ε * (x - -s))
    have hBD : ∀ x, HasDerivAt B (B x * (c x + ε)) x := by
      intro x
      have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (-s) x)
        hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
      convert (hd.add (((hasDerivAt_id x).sub_const (-s)).const_mul ε)).exp using 1 <;>
        simp [B, mul_comm]
    have hh := image_norm_le_of_norm_deriv_right_lt_deriv_boundary hV.continuousOn hVD
      (B := B) (B' := fun x => B x * (c x + ε))
      (by simpa [V, B, hterminal] using (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1)) hBD
      (fun x hx heq => ?_) (x := -a) (by constructor <;> linarith)
    · simpa [V, B] using hh
    · rw [norm_neg]
      have hn := ContinuousLinearMap.opNorm_comp_le (A (-x)) (U (-x))
      have he : ‖U (-x)‖ = B x := heq
      rw [he] at hn
      have hp : 0 < B x := Real.exp_pos _
      exact lt_of_le_of_lt hn (by dsimp [c]; nlinarith)
  have hlim : Filter.Tendsto (fun ε : ℝ =>
      Real.exp ((∫ x in -s..-a, c x) + ε * (-a - -s))) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.exp (∫ x in -s..-a, c x))) := by
    have hh : ContinuousAt (fun ε : ℝ =>
      Real.exp ((∫ x in -s..-a, c x) + ε * (-a - -s))) 0 := by fun_prop
    simpa using hh.tendsto.mono_left nhdsWithin_le_nhds
  have hnorm : ‖U a‖ ≤ Real.exp (∫ x in -s..-a, c x) :=
    ge_of_tendsto hlim (eventually_nhdsWithin_of_forall happrox)
  have hi : (∫ x in -s..-a, c x) = ∫ x in a..s, ‖A x‖ := by
    dsimp [c]
    simpa using (intervalIntegral.integral_comp_neg (fun x => ‖A x‖) (a := -s) (b := -a))
  rw [hi] at hnorm
  apply hnorm.trans
  apply Real.exp_le_exp.mpr
  exact intervalIntegral.integral_mono_on has (hA.norm.intervalIntegrable _ _) hb hbound

end HFM.VariationalIntegral
#print axioms HFM.VariationalIntegral.backward_variational_integral_bound
