import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.Monotone
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import HFM.Framework.Core
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Matrix.Normed

/-! Section 3 candidate statements. Every theorem is an explicit unproved obligation.
Nonnegative quantities use extended integrals, including segment kernels. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal NNReal Matrix.Norms.Elementwise
namespace HFM.Static
abbrev E := HFM.Space
abbrev Tensor := Matrix (Fin 3) (Fin 3) ℝ

-- Explicitly reuse Mathlib continuity for the already selected elementwise matrix norm.
local instance instContinuousENormTensor_framework : ContinuousENorm Tensor :=
  SeminormedAddGroup.toContinuousENorm

abbrev Density := E → E → ℝ

abbrev γ := HFM.gamma
abbrev v := HFM.velocity HFM.Dynamics.relativistic
abbrev L := HFM.logWeight
def dot (a b : E) : ℝ := inner ℝ a b
def unit (a : E) : E := ‖a‖⁻¹ • a
/-- For unit n, the orthogonal projection onto n-perp. -/
def proj (n a : E) : E := a - dot a n • n
def nn (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal r
def mom (g : E → ℝ) (w : E → ℝ) : ℝ≥0∞ := ∫⁻ p, nn (w p * g p)
def ρ (g : E → ℝ) : ℝ≥0∞ := mom g (fun _ => 1)
def e (g : E → ℝ) : ℝ≥0∞ := mom g γ
def J (g : E → ℝ) (n : E) : ℝ≥0∞ := mom g (fun p => |dot (v p) n|)
def V (g : E → ℝ) (n u : E) : ℝ≥0∞ :=
  mom g (fun p => γ p * ‖proj n (v p) - u‖ ^ 2)
def halfMoment (g : E → ℝ) (n u : E) : ℝ≥0∞ :=
  mom g (fun p => ‖proj n (v p) - u‖ ^ (1 / 2 : ℝ))
structure BoundedMomentum (g : E → ℝ) (F : ℝ) : Prop where
  measurable : AEMeasurable g volume
  nonneg : ∀ p, 0 ≤ g p
  bound : ∀ p, g p ≤ F
structure BoundedPhase (g : Density) (F : ℝ) : Prop where
  measurable : AEMeasurable (Function.uncurry g) volume
  nonneg : ∀ x p, 0 ≤ g x p
  bound : ∀ x p, g x p ≤ F

def pairShell (g₁ g₂ : E → ℝ) (n : E) : ℝ≥0∞ :=
  ∫⁻ p, ∫⁻ q, nn (γ p * γ q * g₁ p * g₂ q * ‖proj n (v p - v q)‖ ^ 2)

end HFM.Static

namespace HFM.Static
private theorem velocity_norm_le (p : Space) : ‖velocity .relativistic p‖ ≤ 1 := by
  have hg : 0 < gamma p := by unfold gamma bracket; positivity
  have hsq : gamma p ^ 2 = 1 + ‖p‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hp : ‖p‖ ≤ gamma p := by nlinarith [norm_nonneg p]
  rw [velocity, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hg)]
  exact (inv_mul_le_one₀ hg).mpr hp
end HFM.Static

section replay_0
-- MODULE HFM.P01ChartDefs

set_option autoImplicit false
open MeasureTheory
open scoped Matrix
namespace HFM.P01ProjectedChart

private abbrev DiskSpace := EuclideanSpace ℝ (Fin 2)
private abbrev Frame := OrthonormalBasis (Fin 3) ℝ Space

private def transverseCoordinates (q : Space) : DiskSpace :=
  WithLp.toLp 2 ![q 1, q 2]

private def coordinateVector (s : ℝ) (z : DiskSpace) : Space :=
  WithLp.toLp 2 ![s, z 0, z 1]

private def transverse (b : Frame) (z : DiskSpace) : Space :=
  b.repr.symm (coordinateVector 0 z)




/-- Endomorphism domain in the physical Euclidean space, expressed in frame coordinates. -/
private def chartDomain (b : Frame) : Set Space :=
  {q | ‖transverseCoordinates (b.repr q)‖ < 1}

private def chartScale (s : ℝ) (z : DiskSpace) : ℝ :=
  Real.sqrt (1 + s ^ 2) / Real.sqrt (1 - ‖z‖ ^ 2)

/-- Conjugated chart: its INPUT is s*b(0)+T(z), not an untyped max-product vector. -/
private def chart (b : Frame) (q : Space) : Space :=
  let s := (b.repr q) 0
  let z := transverseCoordinates (b.repr q)
  s • b 0 + chartScale s z • transverse b z


/-- Explicit full 3-by-3 derivative in orthonormal coordinates, including its first column. -/
private def coordinateDerivativeMatrix (s : ℝ) (z : DiskSpace) : Matrix (Fin 3) (Fin 3) ℝ :=
  let a := Real.sqrt (1 + s ^ 2)
  let d := Real.sqrt (1 - ‖z‖ ^ 2)
  !![1, 0, 0;
    s * z 0 / (a * d), a * (d⁻¹ + (z 0)^2 / d^3), a * (z 0 * z 1 / d^3);
    s * z 1 / (a * d), a * (z 1 * z 0 / d^3), a * (d⁻¹ + (z 1)^2 / d^3)]

private def chartDerivative (b : Frame) (q : Space) : Space →L[ℝ] Space :=
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap |>.comp
    ((Matrix.toEuclideanLin
      (coordinateDerivativeMatrix ((b.repr q) 0)
        (transverseCoordinates (b.repr q)))).toContinuousLinearMap.comp
      b.repr.toContinuousLinearEquiv.toContinuousLinearMap)


private def splitToSpace (b : Frame) (q : ℝ × DiskSpace) : Space :=
  b.repr.symm (coordinateVector q.1 q.2)

private def spaceToSplit (b : Frame) (p : Space) : ℝ × DiskSpace :=
  ((b.repr p) 0, transverseCoordinates (b.repr p))

private def projection (n a : Space) : Space := a - (inner ℝ a n) • n

private def inverseChart (b : Frame) (p : Space) : Space :=
  (inner ℝ p (b 0)) • b 0 +
    transverse b (transverseCoordinates (b.repr (velocity .relativistic p)))

end HFM.P01ProjectedChart

end replay_0

section replay_1
-- MODULE HFM.P01ChartInverse
set_option autoImplicit false
namespace HFM.P01ProjectedChart
private theorem chart_inverse_and_range (b : Frame) :
    IsOpen (chartDomain b) ∧
    (∀ q ∈ chartDomain b, inverseChart b (chart b q) = q) ∧
    (∀ p : Space, inverseChart b p ∈ chartDomain b ∧
      chart b (inverseChart b p) = p) ∧
    Set.InjOn (chart b) (chartDomain b) ∧
    chart b '' chartDomain b = Set.univ := by
  have hcoord (s : ℝ) (z : DiskSpace) :
      b.repr (s • b 0 + transverse b z) = coordinateVector s z := by
    ext i
    fin_cases i <;> simp [transverse, coordinateVector, map_add, map_smul, b.repr_self]
  have htrans (s : ℝ) (z : DiskSpace) :
      transverseCoordinates (coordinateVector s z) = z := by
    ext i
    fin_cases i <;> simp [transverseCoordinates, coordinateVector]
  have hzero (s : ℝ) (z : DiskSpace) : (coordinateVector s z) 0 = s := by
    simp [coordinateVector]
  have hdecomp (p : Space) :
      (b.repr p) 0 • b 0 + transverse b (transverseCoordinates (b.repr p)) = p := by
    apply b.repr.injective
    rw [hcoord]
    ext i
    fin_cases i <;> simp [coordinateVector, transverseCoordinates]
  have hnorm (p : Space) : ‖p‖ ^ 2 = ((b.repr p) 0)^2 +
      ‖transverseCoordinates (b.repr p)‖^2 := by
    rw [← b.repr.norm_map p]
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two,
      transverseCoordinates, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have htSmul (a : ℝ) (q : Space) :
      transverseCoordinates (a • q) = a • transverseCoordinates q := by
    ext i
    fin_cases i <;> simp [transverseCoordinates]
  have hinner (p : Space) : inner ℝ p (b 0) = (b.repr p) 0 := by
    rw [b.repr_apply_apply, real_inner_comm]
  have htrSmul (a : ℝ) (z : DiskSpace) :
      a • transverse b z = transverse b (a • z) := by
    apply b.repr.injective
    simp only [map_smul, transverse, b.repr.apply_symm_apply]
    ext i
    fin_cases i <;> simp [coordinateVector]
  have hchartCoord (q : Space) : b.repr (chart b q) =
      coordinateVector ((b.repr q) 0)
        (chartScale ((b.repr q) 0) (transverseCoordinates (b.repr q)) •
          transverseCoordinates (b.repr q)) := by
    dsimp only [chart]
    rw [htrSmul, hcoord]
  have hinvCoord (p : Space) : b.repr (inverseChart b p) =
      coordinateVector ((b.repr p) 0)
        ((gamma p)⁻¹ • transverseCoordinates (b.repr p)) := by
    unfold inverseChart
    rw [hinner, hcoord]
    simp [velocity, map_smul, htSmul]
  have hgamma (p : Space) : 0 < gamma p ∧ (gamma p)^2 = 1 + ‖p‖^2 := by
    dsimp [gamma, bracket]
    constructor
    · apply Real.sqrt_pos.2; positivity
    · rw [Real.sq_sqrt (by positivity)]
  have hscale (s : ℝ) (z : DiskSpace) (hz : ‖z‖ < 1) :
      0 < chartScale s z ∧ (chartScale s z)^2 * (1-‖z‖^2) = 1+s^2 := by
    have hd : 0 < 1-‖z‖^2 := by nlinarith [norm_nonneg z]
    have ha : 0 < 1+s^2 := by positivity
    constructor
    · exact div_pos (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hd)
    · dsimp [chartScale]
      rw [div_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hd.le]
      field_simp
  have hgammaChart (q : Space) (hq : q ∈ chartDomain b) :
      gamma (chart b q) = chartScale ((b.repr q) 0) (transverseCoordinates (b.repr q)) := by
    have hs := hscale ((b.repr q) 0) (transverseCoordinates (b.repr q)) hq
    have hg := hgamma (chart b q)
    have hn := hnorm (chart b q)
    rw [hchartCoord, hzero, htrans, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs.1, mul_pow] at hn
    nlinarith
  have hleft : ∀ q ∈ chartDomain b, inverseChart b (chart b q) = q := by
    intro q hq
    apply b.repr.injective
    rw [hinvCoord, hgammaChart q hq, hchartCoord, hzero, htrans,
      inv_smul_smul₀ (ne_of_gt (hscale _ _ hq).1)]
    have := congrArg b.repr (hdecomp q)
    simpa [hcoord] using this
  have hright : ∀ p : Space, inverseChart b p ∈ chartDomain b ∧
      chart b (inverseChart b p) = p := by
    intro p
    have hg := hgamma p
    let z := transverseCoordinates (b.repr p)
    let s := (b.repr p) 0
    have hgn : (gamma p)^2 = 1+s^2+‖z‖^2 := by rw [hg.2, hnorm]; dsimp [s,z]; ring
    have hzn : ‖(gamma p)⁻¹ • z‖ = ‖z‖ / gamma p := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hg.1]
      ring
    have hzi : ‖(gamma p)⁻¹ • z‖ < 1 := by
      rw [hzn, div_lt_one hg.1]
      nlinarith [norm_nonneg z, sq_nonneg s]
    have hi : inverseChart b p ∈ chartDomain b := by
      change ‖transverseCoordinates (b.repr (inverseChart b p))‖ < 1
      rw [hinvCoord, htrans]
      exact hzi
    refine ⟨hi, ?_⟩
    have hs := hscale s ((gamma p)⁻¹ • z) hzi
    have hsc : chartScale s ((gamma p)⁻¹ • z) = gamma p := by
      rw [hzn, div_pow] at hs
      have hg0 : gamma p ≠ 0 := ne_of_gt hg.1
      have hsq : (chartScale s ((gamma p)⁻¹ • z))^2 = (gamma p)^2 := by
        have hdiff : 1 - ‖z‖^2 / (gamma p)^2 = (1+s^2)/(gamma p)^2 := by
          field_simp [hg0]
          nlinarith only [hgn]
        have he := hs.2
        rw [hdiff, ← mul_div_assoc] at he
        have he' := (div_eq_iff (pow_ne_zero 2 hg0)).mp he
        apply mul_right_cancel₀ (show (1+s^2 : ℝ) ≠ 0 by positivity)
        nlinarith only [he']
      nlinarith
    apply b.repr.injective
    rw [hchartCoord, hinvCoord, hzero, htrans]
    change coordinateVector s (chartScale s ((gamma p)⁻¹ • z) • ((gamma p)⁻¹ • z)) = b.repr p
    rw [hsc, smul_inv_smul₀ (ne_of_gt hg.1)]
    have := congrArg b.repr (hdecomp p)
    simpa [hcoord, s, z] using this
  refine ⟨?_, hleft, hright, ?_, ?_⟩
  · have htcont : Continuous transverseCoordinates := by
      unfold transverseCoordinates
      fun_prop
    exact isOpen_lt (htcont.comp b.repr.continuous).norm continuous_const
  · intro q hq q' hq' h
    rw [← hleft q hq, ← hleft q' hq', h]
  · apply Set.eq_univ_of_forall
    intro p
    exact ⟨inverseChart b p, (hright p).1, (hright p).2⟩
end HFM.P01ProjectedChart

end replay_1

section replay_2
-- MODULE HFM.P01ChartDerivative

set_option autoImplicit false
namespace HFM.P01ProjectedChart

private theorem chart_hasFDerivAt (b : Frame) (q : Space) (hq : q ∈ chartDomain b) :
    HasFDerivAt (chart b) (chartDerivative b q) q := by
  have hn (y : Space) : ‖transverseCoordinates y‖ ^ 2 = y 1 ^ 2 + y 2 ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, transverseCoordinates]
  have he (y : Space) : chart b y = b.repr.symm (WithLp.toLp 2
      ![(b.repr y) 0, chartScale ((b.repr y) 0) (transverseCoordinates (b.repr y)) * (b.repr y) 1,
        chartScale ((b.repr y) 0) (transverseCoordinates (b.repr y)) * (b.repr y) 2]) := by
    apply b.repr.injective
    ext i
    fin_cases i <;> simp [chart, transverse, coordinateVector, map_add, map_smul, transverseCoordinates]
  let R := b.repr.toContinuousLinearEquiv.toContinuousLinearMap
  let e (i : Fin 3) : Space →L[ℝ] ℝ := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).comp R
  have hcoord (i : Fin 3) : HasFDerivAt (fun y : Space => (b.repr y) i) (e i) q :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (b.repr q) i).comp q R.hasFDerivAt
  let s := (b.repr q) 0
  let z := transverseCoordinates (b.repr q)
  let a := Real.sqrt (1+s^2)
  let d := Real.sqrt (1-‖z‖^2)
  have hdpos : 0 < 1-‖z‖^2 := by
    have hz : ‖z‖ < 1 := hq
    nlinarith [norm_nonneg z]
  have hapos : 0 < 1+s^2 := by positivity
  have had := ((hcoord 0).pow 2 |>.const_add 1).sqrt (ne_of_gt hapos)
  have hdd := (((hcoord 1).pow 2).add ((hcoord 2).pow 2) |>.const_sub 1).sqrt
    (by simpa [s, z, hn] using ne_of_gt hdpos)
  have hdiv := had.mul ((hasDerivAt_inv (show Real.sqrt (1 - ((b.repr q) 1 ^ 2 + (b.repr q) 2 ^ 2)) ≠ 0 by
      rw [← hn]; exact ne_of_gt (Real.sqrt_pos.mpr hdpos))).comp_hasFDerivAt q
    hdd)
  let f : Space → ℝ := fun y => Real.sqrt (1+((b.repr y) 0)^2) *
    (Real.sqrt (1-(((b.repr y) 1)^2+((b.repr y) 2)^2)))⁻¹
  have h1 := hdiv.mul (hcoord 1)
  have h2 := hdiv.mul (hcoord 2)
  change HasFDerivAt (fun y => f y * (b.repr y) 1) _ q at h1
  change HasFDerivAt (fun y => f y * (b.repr y) 2) _ q at h2
  let c : Fin 3 → Space → ℝ := ![(fun y => (b.repr y) 0),
    (fun y => f y * (b.repr y) 1), (fun y => f y * (b.repr y) 2)]
  have hc (i : Fin 3) : DifferentiableAt ℝ (c i) q := by
    fin_cases i
    · exact (hcoord 0).differentiableAt
    · exact h1.differentiableAt
    · exact h2.differentiableAt
  have hp := hasFDerivAt_pi.mpr (fun i => (hc i).hasFDerivAt)
  have hlp := (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (fun i => c i q)).comp q hp
  have hout := b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp q hlp
  have hfun : (b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘
      (WithLp.toLp 2 ∘ (fun y i => c i y))) = chart b := by
    funext y
    rw [he]
    apply congrArg b.repr.symm
    apply congrArg (WithLp.toLp 2)
    ext i
    fin_cases i <;> simp [c, f, chartScale, hn, div_eq_mul_inv]
  rw [hfun] at hout
  have hD : chartDerivative b q =
      b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi (fun i => fderiv ℝ (c i) q))) := by
    apply ContinuousLinearMap.ext
    intro h
    apply b.repr.injective
    ext i
    fin_cases i <;> simp [chartDerivative, Matrix.toLpLin_apply, coordinateDerivativeMatrix,
      c, (hcoord 0).fderiv, h1.fderiv, h2.fderiv,
      R, e, hn, Matrix.vecHead, Matrix.vecTail]
    all_goals simp [transverseCoordinates]
    all_goals field_simp
    all_goals ring
  rw [hD]
  exact hout

end HFM.P01ProjectedChart

end replay_2

section replay_3
-- MODULE HFM.P01ChartDeterminant

set_option autoImplicit false
namespace HFM.P01ProjectedChart

private theorem chart_derivative_determinant (b : Frame) (q : Space)
    (hq : q ∈ chartDomain b) :
    LinearMap.det (chartDerivative b q).toLinearMap =
      (1 + ((b.repr q) 0)^2) /
        (1 - ‖transverseCoordinates (b.repr q)‖^2)^2 ∧
    0 < LinearMap.det (chartDerivative b q).toLinearMap  := by
  let s : ℝ := (b.repr q) 0
  let z : DiskSpace := transverseCoordinates (b.repr q)
  have hz : ‖z‖ < 1 := hq
  have hd : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have ha : 0 < 1 + s ^ 2 := by positivity
  have hd0 : Real.sqrt (1 - ‖z‖ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
  have hds := Real.sq_sqrt hd.le
  have has := Real.sq_sqrt ha.le
  have hn : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hc : LinearMap.det (chartDerivative b q).toLinearMap =
      (coordinateDerivativeMatrix s z).det := by
    change LinearMap.det
      (b.repr.symm.toLinearEquiv.toLinearMap.comp
        ((Matrix.toEuclideanLin (coordinateDerivativeMatrix s z)).comp
          b.repr.toLinearEquiv.toLinearMap)) = _
    have hmat : LinearMap.det (Matrix.toEuclideanLin (coordinateDerivativeMatrix s z)) =
        (coordinateDerivativeMatrix s z).det := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
      exact LinearMap.det_toLin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis _
    exact (LinearMap.det_conj (Matrix.toEuclideanLin (coordinateDerivativeMatrix s z))
      b.repr.toLinearEquiv.symm).trans hmat
  have he : (coordinateDerivativeMatrix s z).det = (1+s^2) / (1-‖z‖^2)^2 := by
    simp only [coordinateDerivativeMatrix, Matrix.det_fin_three]
    simp
    conv_rhs => rw [← has, ← hds]
    field_simp
    linear_combination
      Real.sqrt (1-‖z‖^2)^2 * hds - Real.sqrt (1-‖z‖^2)^2 * hn
  refine ⟨hc.trans he, ?_⟩
  rw [hc, he]
  positivity

end HFM.P01ProjectedChart

end replay_3

section replay_4
-- MODULE HFM.P01ChartEndomorphism

set_option autoImplicit false
open MeasureTheory
namespace HFM.P01ProjectedChart

private theorem chart_lintegral_endomorphism (b : Frame) (h : Space → ENNReal)
    (hh : Measurable h) :
    (∫⁻ p : Space, h p) =
      ∫⁻ q : Space in chartDomain b,
        ENNReal.ofReal ((1 + ((b.repr q) 0) ^ 2) /
          (1 - ‖transverseCoordinates (b.repr q)‖ ^ 2) ^ 2) * h (chart b q) := by
  obtain ⟨hopen, _, _, hinj, himage⟩ := chart_inverse_and_range b
  have he := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure Space)
    hopen.measurableSet
    (fun q hq => (chart_hasFDerivAt b q hq).hasFDerivWithinAt) hinj h
  rw [himage, Measure.restrict_univ] at he
  rw [he]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hopen.measurableSet] with q hq
  have hd := chart_derivative_determinant b q hq
  rw [abs_of_pos hd.2, hd.1]


end HFM.P01ProjectedChart

end replay_4

section replay_5
-- MODULE HFM.P01CoordinateVolume
set_option autoImplicit false
open MeasureTheory
namespace HFM.P01ProjectedChart
private theorem split_coordinates_volume (b : Frame) :
    Function.LeftInverse (spaceToSplit b) (splitToSpace b) ∧
    Function.RightInverse (spaceToSplit b) (splitToSpace b) ∧
    Continuous (splitToSpace b) ∧ Continuous (spaceToSplit b) ∧
    MeasurePreserving b.repr volume volume ∧
    MeasurePreserving b.repr.symm volume volume ∧
    MeasurePreserving (splitToSpace b)
      ((volume : Measure ℝ).prod (volume : Measure DiskSpace)) volume ∧
    MeasurePreserving (spaceToSplit b) volume
      ((volume : Measure ℝ).prod (volume : Measure DiskSpace)) := by
  let e : Space ≃ᵐ ℝ × DiskSpace :=
    b.measurableEquiv.trans <|
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans <|
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans <|
          (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he (p : Space) : e p = spaceToSplit b p := by
    apply Prod.ext
    · rfl
    · ext i
      fin_cases i <;> rfl
  have hei (q : ℝ × DiskSpace) : e.symm q = splitToSpace b q := by
    apply e.injective
    rw [e.apply_symm_apply, he]
    apply Prod.ext
    · simp [spaceToSplit, splitToSpace, coordinateVector]
    · ext i
      fin_cases i <;> simp [spaceToSplit, splitToSpace, transverseCoordinates, coordinateVector]
  have hleft : Function.LeftInverse (spaceToSplit b) (splitToSpace b) := by
    intro q
    rw [← he, ← hei, e.apply_symm_apply]
  have hright : Function.RightInverse (spaceToSplit b) (splitToSpace b) := by
    intro p
    rw [← hei, ← he, e.symm_apply_apply]
  have hmp : MeasurePreserving e volume
      ((volume : Measure ℝ).prod (volume : Measure DiskSpace)) := by
    apply b.measurePreserving_measurableEquiv.trans
    apply (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    apply (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    exact (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin 2))
  refine ⟨hleft, hright, ?_, ?_, b.measurePreserving_repr,
    b.measurePreserving_repr_symm, ?_, ?_⟩
  · unfold splitToSpace coordinateVector
    fun_prop
  · unfold spaceToSplit transverseCoordinates
    fun_prop
  · have hf : (e.symm : ℝ × DiskSpace → Space) = splitToSpace b := funext hei
    simpa only [hf] using hmp.symm
  · have hf : (e : Space → ℝ × DiskSpace) = spaceToSplit b := funext he
    simpa only [hf] using hmp
end HFM.P01ProjectedChart

end replay_5

section replay_6
-- MODULE HFM.P01ChartProduct

set_option autoImplicit false
open MeasureTheory
namespace HFM.P01ProjectedChart

private theorem chart_lintegral_product (b : Frame) (h : Space → ENNReal)
    (hh : Measurable h) :
    (∫⁻ p : Space, h p) =
      ∫⁻ q : ℝ × DiskSpace in {q : ℝ × DiskSpace | ‖q.2‖ < 1},
        ENNReal.ofReal ((1 + q.1 ^ 2) / (1 - ‖q.2‖ ^ 2) ^ 2) *
          h (chart b (splitToSpace b q))
        ∂((volume : Measure ℝ).prod (volume : Measure DiskSpace)) := by
  obtain ⟨hli, hri, hc, hci, _, _, hmp, _⟩ := split_coordinates_volume b
  let e : (ℝ × DiskSpace) ≃ₜ Space :=
    { toFun := splitToSpace b
      invFun := spaceToSplit b
      left_inv := hli
      right_inv := hri
      continuous_toFun := hc
      continuous_invFun := hci }
  have hs (v : ℝ × DiskSpace) : (b.repr (splitToSpace b v)) 0 = v.1 :=
    congrArg Prod.fst (hli v)
  have hz (v : ℝ × DiskSpace) : transverseCoordinates (b.repr (splitToSpace b v)) = v.2 :=
    congrArg Prod.snd (hli v)
  rw [chart_lintegral_endomorphism b h hh]
  rw [← hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding]
  simp only [Set.preimage_ofPred_eq, chartDomain, hs, hz]


end HFM.P01ProjectedChart

end replay_6

section replay_7
-- MODULE HFM.P01ChartContinuity
set_option autoImplicit false
namespace HFM.P01ProjectedChart
private theorem chart_continuity (b : Frame) :
    ContinuousOn (chart b) (chartDomain b) ∧ Continuous (inverseChart b) := by
  have ht : Continuous (transverse b) := by
    unfold transverse coordinateVector
    fun_prop
  have hc : Continuous transverseCoordinates := by
    unfold transverseCoordinates
    fun_prop
  have hv : Continuous (velocity .relativistic) := by
    have hg : Continuous gamma := by
      unfold gamma bracket
      fun_prop
    have hg0 (p : Space) : gamma p ≠ 0 := by
      apply ne_of_gt
      apply Real.sqrt_pos.2
      positivity
    exact (hg.inv₀ hg0).smul continuous_id
  constructor
  · intro q hq
    have hd : 0 < 1-‖transverseCoordinates (b.repr q)‖^2 := by
      have hn : ‖transverseCoordinates (b.repr q)‖ < 1 := hq
      nlinarith [norm_nonneg (transverseCoordinates (b.repr q))]
    have hs : ContinuousAt (fun p : Space =>
        chartScale ((b.repr p) 0) (transverseCoordinates (b.repr p))) q := by
      unfold chartScale
      apply ContinuousAt.div
      · fun_prop
      · fun_prop
      · exact ne_of_gt (Real.sqrt_pos.2 hd)
    have hl : ContinuousAt (fun p : Space => (b.repr p) 0 • b 0) q := by fun_prop
    have hr : ContinuousAt (fun p : Space =>
        chartScale ((b.repr p) 0) (transverseCoordinates (b.repr p)) •
          transverse b (transverseCoordinates (b.repr p))) q :=
      hs.smul ((ht.comp (hc.comp b.repr.continuous)).continuousAt)
    exact (hl.add hr).continuousWithinAt
  · unfold inverseChart
    exact (by fun_prop : Continuous (fun p : Space => inner ℝ p (b 0) • b 0)).add
      (ht.comp (hc.comp (b.repr.continuous.comp hv)))
end HFM.P01ProjectedChart

end replay_7

section replay_8
-- MODULE HFM.P01ChartIterated

set_option autoImplicit false
open MeasureTheory
namespace HFM.P01ProjectedChart

private theorem chart_lintegral_iterated (b : Frame) (h : Space → ENNReal)
    (hh : Measurable h) :
    (∫⁻ p : Space, h p) =
      ∫⁻ s : ℝ, ∫⁻ z : DiskSpace in Metric.ball (0 : DiskSpace) 1,
        ENNReal.ofReal ((1 + s ^ 2) / (1 - ‖z‖ ^ 2) ^ 2) *
          h (chart b (splitToSpace b (s, z))) := by
  let D : Set (ℝ × DiskSpace) := Set.univ ×ˢ Metric.ball (0 : DiskSpace) 1
  have hmD : MeasurableSet D := MeasurableSet.prod MeasurableSet.univ measurableSet_ball
  have hs := split_coordinates_volume b
  have hmchart : ContinuousOn (fun q : ℝ × DiskSpace => chart b (splitToSpace b q)) D := by
    apply (chart_continuity b).1.comp hs.2.2.1.continuousOn
    intro q hq
    have hz := congrArg Prod.snd (hs.1 q)
    change transverseCoordinates (b.repr (splitToSpace b q)) = q.2 at hz
    change ‖transverseCoordinates (b.repr (splitToSpace b q))‖ < 1
    rw [hz]
    simpa [Metric.mem_ball, dist_zero_right] using hq.2
  have hmeas : AEMeasurable (fun q : ℝ × DiskSpace =>
      ENNReal.ofReal ((1+q.1^2)/(1-‖q.2‖^2)^2) * h (chart b (splitToSpace b q)))
      (((volume : Measure ℝ).prod (volume : Measure DiskSpace)).restrict D) := by
    apply AEMeasurable.mul
    · apply Measurable.aemeasurable
      fun_prop
    · exact hh.comp_aemeasurable (hmchart.aemeasurable hmD)
  rw [chart_lintegral_product b h hh]
  have hd : {q : ℝ × DiskSpace | ‖q.2‖ < 1} = D := by
    ext q
    simp [D, Metric.mem_ball, dist_zero_right]
  rw [hd, setLIntegral_prod _ hmeas]
  simp


end HFM.P01ProjectedChart

end replay_8

section replay_9
-- MODULE HFM.P01FrameExists

set_option autoImplicit false
namespace HFM.P01ProjectedChart


private theorem exists_frame (n : Space) (hn : ‖n‖ = 1) :
    ∃ b : Frame, b 0 = n := by
  have hv : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (fun _ : Fin 3 => n)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subsingleton.elim _ _
    subst j
    simp [hn]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp [Space])
  exact ⟨b, hb 0 (Set.mem_singleton 0)⟩

end HFM.P01ProjectedChart

end replay_9

section replay_10
-- MODULE HFM.P01FrameCoordinates
set_option autoImplicit false
namespace HFM.P01ProjectedChart
private theorem frame_coordinates (b : Frame) :
    Isometry (transverse b) ∧
    (∀ p : Space, p = (inner ℝ p (b 0)) • b 0 +
      transverse b (transverseCoordinates (b.repr p))) ∧
    (∀ p : Space, (b.repr p) 0 = inner ℝ p (b 0)) ∧
    (∀ z : DiskSpace, inner ℝ (transverse b z) (b 0) = 0) ∧
    (∀ u : Space, inner ℝ u (b 0) = 0 →
      ∃! a : DiskSpace, transverse b a = u ∧ ‖a‖ = ‖u‖) := by
  have hcoord (s : ℝ) (z : DiskSpace) :
      b.repr (s • b 0 + transverse b z) = coordinateVector s z := by
    ext i
    fin_cases i <;> simp [transverse, coordinateVector, map_add, map_smul, b.repr_self]
  have htrans (s : ℝ) (z : DiskSpace) :
      transverseCoordinates (coordinateVector s z) = z := by
    ext i
    fin_cases i <;> simp [transverseCoordinates, coordinateVector]
  have hinner (p : Space) : (b.repr p) 0 = inner ℝ p (b 0) := by
    rw [b.repr_apply_apply, real_inner_comm]
  have hdecomp (p : Space) :
      p = (inner ℝ p (b 0)) • b 0 + transverse b (transverseCoordinates (b.repr p)) := by
    apply b.repr.injective
    rw [← hinner, hcoord]
    ext i
    fin_cases i <;> simp [coordinateVector, transverseCoordinates]
  have htrnorm (z : DiskSpace) : ‖transverse b z‖ = ‖z‖ := by
    dsimp [transverse]
    rw [b.repr.symm.norm_map]
    have hs : ‖coordinateVector 0 z‖^2 = ‖z‖^2 := by
      simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two, coordinateVector]
    nlinarith [norm_nonneg (coordinateVector 0 z), norm_nonneg z]
  have htrsub (z w : DiskSpace) : transverse b z - transverse b w = transverse b (z-w) := by
    dsimp [transverse]
    rw [← map_sub]
    congr 1
    ext i
    fin_cases i <;> simp [coordinateVector]
  have hisom : Isometry (transverse b) := by
    apply isometry_iff_dist_eq.2
    intro z w
    rw [dist_eq_norm, dist_eq_norm, htrsub, htrnorm]
  refine ⟨hisom, hdecomp, hinner, ?_, ?_⟩
  · intro z
    rw [← hinner]
    simp [transverse, coordinateVector]
  · intro u hu
    have htu : transverse b (transverseCoordinates (b.repr u)) = u := by
      simpa [hu] using (hdecomp u).symm
    refine ⟨transverseCoordinates (b.repr u), ⟨htu, ?_⟩, ?_⟩
    · rw [← htrnorm, htu]
    · intro a ha
      apply hisom.injective
      exact ha.1.trans htu.symm
end HFM.P01ProjectedChart

end replay_10

section replay_11
-- MODULE HFM.P01ChartRelativistic
set_option autoImplicit false
namespace HFM.P01ProjectedChart
private theorem chart_relativistic_identities (b : Frame) :
    (∀ q ∈ chartDomain b,
      gamma (chart b q) = chartScale ((b.repr q) 0)
        (transverseCoordinates (b.repr q)) ∧
      projection (b 0) (velocity .relativistic (chart b q)) =
        transverse b (transverseCoordinates (b.repr q))) ∧
    (∀ p : Space,
      transverse b (transverseCoordinates (b.repr (velocity .relativistic p))) =
        projection (b 0) (velocity .relativistic p)) := by
  have hcoord (s : ℝ) (z : DiskSpace) :
      b.repr (s • b 0 + transverse b z) = coordinateVector s z := by
    ext i
    fin_cases i <;> simp [transverse, coordinateVector, map_add, map_smul, b.repr_self]
  have htrans (s : ℝ) (z : DiskSpace) :
      transverseCoordinates (coordinateVector s z) = z := by
    ext i
    fin_cases i <;> simp [transverseCoordinates, coordinateVector]
  have hzero (s : ℝ) (z : DiskSpace) : (coordinateVector s z) 0 = s := by
    simp [coordinateVector]
  have hdecomp (p : Space) :
      (b.repr p) 0 • b 0 + transverse b (transverseCoordinates (b.repr p)) = p := by
    apply b.repr.injective
    rw [hcoord]
    ext i
    fin_cases i <;> simp [coordinateVector, transverseCoordinates]
  have hnorm (p : Space) : ‖p‖ ^ 2 = ((b.repr p) 0)^2 +
      ‖transverseCoordinates (b.repr p)‖^2 := by
    rw [← b.repr.norm_map p]
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two,
      transverseCoordinates, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have htSmul (a : ℝ) (q : Space) :
      transverseCoordinates (a • q) = a • transverseCoordinates q := by
    ext i
    fin_cases i <;> simp [transverseCoordinates]
  have hinner (p : Space) : inner ℝ p (b 0) = (b.repr p) 0 := by
    rw [b.repr_apply_apply, real_inner_comm]
  have htrSmul (a : ℝ) (z : DiskSpace) :
      a • transverse b z = transverse b (a • z) := by
    apply b.repr.injective
    simp only [map_smul, transverse, b.repr.apply_symm_apply]
    ext i
    fin_cases i <;> simp [coordinateVector]
  have hchartCoord (q : Space) : b.repr (chart b q) =
      coordinateVector ((b.repr q) 0)
        (chartScale ((b.repr q) 0) (transverseCoordinates (b.repr q)) •
          transverseCoordinates (b.repr q)) := by
    dsimp only [chart]
    rw [htrSmul, hcoord]
  have hgamma (p : Space) : 0 < gamma p ∧ (gamma p)^2 = 1 + ‖p‖^2 := by
    dsimp [gamma, bracket]
    constructor
    · apply Real.sqrt_pos.2; positivity
    · rw [Real.sq_sqrt (by positivity)]
  have hscale (s : ℝ) (z : DiskSpace) (hz : ‖z‖ < 1) :
      0 < chartScale s z ∧ (chartScale s z)^2 * (1-‖z‖^2) = 1+s^2 := by
    have hd : 0 < 1-‖z‖^2 := by nlinarith [norm_nonneg z]
    have ha : 0 < 1+s^2 := by positivity
    constructor
    · exact div_pos (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hd)
    · dsimp [chartScale]
      rw [div_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hd.le]
      field_simp
  have hgammaChart (q : Space) (hq : q ∈ chartDomain b) :
      gamma (chart b q) = chartScale ((b.repr q) 0) (transverseCoordinates (b.repr q)) := by
    have hs := hscale ((b.repr q) 0) (transverseCoordinates (b.repr q)) hq
    have hg := hgamma (chart b q)
    have hn := hnorm (chart b q)
    rw [hchartCoord, hzero, htrans, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs.1, mul_pow] at hn
    nlinarith
  have hproj (p : Space) :
      transverse b (transverseCoordinates (b.repr p)) = projection (b 0) p := by
    unfold projection
    rw [hinner]
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    exact hdecomp p
  refine ⟨?_, fun p => hproj (velocity .relativistic p)⟩
  intro q hq
  refine ⟨hgammaChart q hq, ?_⟩
  rw [← hproj]
  simp only [velocity, map_smul, htSmul, hchartCoord, htrans, hgammaChart q hq,
    inv_smul_smul₀ (ne_of_gt (hscale _ _ hq).1)]
end HFM.P01ProjectedChart

end replay_11

section replay_12
-- MODULE HFM.P01ProjectedFiberNull

set_option autoImplicit false
open MeasureTheory
namespace HFM.P01ProjectedChart

private theorem projected_velocity_fiber_null (n u : Space)
    (hn : ‖n‖ = 1) (hu_perp : inner ℝ u n = 0) (hu_norm : ‖u‖ < 1) :
    (volume : Measure Space) {p : Space | projection n (velocity .relativistic p) = u} = 0 := by
  classical
  obtain ⟨b, hb⟩ := exists_frame n hn
  let F : Set Space := {p | projection n (velocity .relativistic p) = u}
  have hF : MeasurableSet F := by
    apply measurableSet_eq_fun _ measurable_const
    unfold projection velocity gamma bracket
    fun_prop
  let Z : Set DiskSpace := {z | transverse b z = u}
  have hZ : Z.Subsingleton := by
    intro x hx y hy
    exact (frame_coordinates b).1.injective (hx.trans hy.symm)
  have hZnull : (volume : Measure DiskSpace) Z = 0 := hZ.measure_zero _
  have hae : ∀ᵐ z ∂(volume : Measure DiskSpace), z ∉ Z :=
    measure_eq_zero_iff_ae_notMem.mp hZnull
  have hid (s : ℝ) (z : DiskSpace) (hz : z ∈ Metric.ball (0 : DiskSpace) 1) :
      projection n (velocity .relativistic (chart b (splitToSpace b (s,z)))) = transverse b z := by
    have hs := (split_coordinates_volume b).1 (s,z)
    have hzcoord := congrArg Prod.snd hs
    change transverseCoordinates (b.repr (splitToSpace b (s,z))) = z at hzcoord
    have hdom : splitToSpace b (s,z) ∈ chartDomain b := by
      change ‖transverseCoordinates (b.repr (splitToSpace b (s,z)))‖ < 1
      rw [hzcoord]
      simpa [Metric.mem_ball, dist_zero_right] using hz
    simpa only [hb, hzcoord] using (chart_relativistic_identities b).1 _ hdom |>.2
  have hi := chart_lintegral_iterated b (F.indicator (fun _ => (1 : ENNReal)))
    (measurable_const.indicator hF)
  have hind : (∫⁻ p : Space, F.indicator (fun _ => (1 : ENNReal)) p) = volume F := by
    rw [lintegral_indicator hF]
    simp
  rw [hind] at hi
  change volume F = 0
  rw [hi]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [] with s
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_ball] with z hzne hz
  have hnmem : chart b (splitToSpace b (s,z)) ∉ F := by
    change projection n (velocity .relativistic (chart b (splitToSpace b (s,z)))) ≠ u
    rw [hid s z hz]
    exact hzne
  simp [Set.indicator_of_notMem hnmem]

end HFM.P01ProjectedChart

end replay_12

section replay_13
-- MODULE HFM.P01SublevelSection

open MeasureTheory
namespace HFM.P01ScalarSections

/-- The exact longitudinal section of the momentum-chart sublevel integrand.
The set includes its boundary, as does the source energy sublevel. -/
private def sublevelSection (delta a : ℝ) (s : ℝ) : ℝ :=
  Set.indicator {u : ℝ | Real.sqrt (1 + u ^ 2) * a ≤ Real.sqrt delta}
    (fun u : ℝ => (1 + u ^ 2) / delta ^ 2) s

/-- P01 blueprint A13: actual one-dimensional integrability and explicit bound.
No momentum sublevel-volume or planar packing estimate is assumed. -/
private theorem sublevelSection_integrable_bound (delta a : ℝ)
    (hdelta : 0 < delta) (ha : 0 < a) :
    Integrable (sublevelSection delta a) ∧
    (∫ s : ℝ, sublevelSection delta a s) ≤
      2 / (Real.sqrt delta * a ^ 3) := by
  let R : ℝ := Real.sqrt delta / a
  let C : ℝ := 1 / (delta * a ^ 2)
  have hsqrt : 0 < Real.sqrt delta := Real.sqrt_pos.mpr hdelta
  have hR : 0 < R := div_pos hsqrt ha
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hmeas : MeasurableSet {u : ℝ | Real.sqrt (1 + u ^ 2) * a ≤ Real.sqrt delta} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hnonneg (u : ℝ) : 0 ≤ sublevelSection delta a u := by
    unfold sublevelSection
    apply Set.indicator_nonneg
    intro v _
    positivity
  have hbound (u : ℝ) : sublevelSection delta a u ≤
      (Set.Icc (-R) R).indicator (fun _ : ℝ => C) u := by
    by_cases hu : Real.sqrt (1 + u ^ 2) * a ≤ Real.sqrt delta
    · have habs : |u| ≤ Real.sqrt (1 + u ^ 2) := by
        calc
          |u| = Real.sqrt (u ^ 2) := (Real.sqrt_sq_eq_abs u).symm
          _ ≤ Real.sqrt (1 + u ^ 2) := Real.sqrt_le_sqrt (by linarith)
      have hur : |u| ≤ R := (le_div_iff₀ ha).mpr
        ((mul_le_mul_of_nonneg_right habs ha.le).trans hu)
      have humem : u ∈ Set.Icc (-R) R := abs_le.mp hur
      have hsq : (1 + u ^ 2) * a ^ 2 ≤ delta := by
        have hm := mul_self_le_mul_self
          (mul_nonneg (Real.sqrt_nonneg (1 + u ^ 2)) ha.le) hu
        have h1 := Real.sq_sqrt (show 0 ≤ 1 + u ^ 2 by positivity)
        have h2 := Real.sq_sqrt hdelta.le
        nlinarith
      unfold sublevelSection
      rw [Set.indicator_of_mem (show u ∈ {v : ℝ | Real.sqrt (1 + v ^ 2) * a ≤ Real.sqrt delta} from hu), Set.indicator_of_mem humem]
      dsimp [C]
      apply (div_le_div_iff₀ (sq_pos_of_pos hdelta) (by positivity : 0 < delta * a ^ 2)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hsq hdelta.le]
    · rw [sublevelSection, Set.indicator_of_notMem (show u ∉ {v : ℝ | Real.sqrt (1 + v ^ 2) * a ≤ Real.sqrt delta} from hu)]
      exact Set.indicator_nonneg (fun _ _ => hC) u
  have hmajor : Integrable ((Set.Icc (-R) R).indicator (fun _ : ℝ => C)) := by
    exact (integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const (μ := volume) (s := Set.Icc (-R) R) (C := C)
        (by simp [Real.volume_Icc]))
  have hmeasf : AEStronglyMeasurable (sublevelSection delta a) := by
    apply Measurable.aestronglyMeasurable
    exact (show Measurable (fun u : ℝ => (1 + u ^ 2) / delta ^ 2) by fun_prop).indicator hmeas
  have hi : Integrable (sublevelSection delta a) := hmajor.mono' hmeasf
    (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg u)]
      exact hbound u)
  refine ⟨hi, (integral_mono hi hmajor hbound).trans ?_⟩
  rw [integral_indicator_const C measurableSet_Icc, Measure.real, Real.volume_Icc]
  simp only [ENNReal.toReal_ofReal (show 0 ≤ R - -R by linarith), smul_eq_mul]
  dsimp [C, R]
  have hsqdelta := Real.sq_sqrt hdelta.le
  apply le_of_eq
  field_simp
  nlinarith

end HFM.P01ScalarSections

end replay_13

section replay_14
-- MODULE HFM.P01DyadicDefs

open MeasureTheory
namespace HFM.P01DyadicKernel

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def BallGrowth (m : Measure Plane) (u : Plane) (M d : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → m (Metric.ball u r) ≤ ENNReal.ofReal (M * r ^ d)

private def rationalKernel (u : Plane) (lambda mu : ℝ) (k : ℕ) (z : Plane) : ENNReal :=
  ENNReal.ofReal (‖z - u‖ ^ k / (lambda + mu * ‖z - u‖ ^ 2) ^ 3)

end HFM.P01DyadicKernel

end replay_14

section replay_15
-- MODULE HFM.P01DyadicZero

open MeasureTheory
namespace HFM.P01DyadicKernel










private theorem growth_three_halves_kernel_zero :
    ∃ K : ℝ, 0 < K ∧ ∀ (m : Measure Plane), IsFiniteMeasure m →
      ∀ (u : Plane) (M : ℝ), 0 ≤ M → BallGrowth m u M (3 / 2 : ℝ) →
      ∀ (lambda mu : ℝ), 0 < lambda → 0 < mu →
      (∫⁻ z : Plane, rationalKernel u lambda mu 0 z ∂m) ≤
        ENNReal.ofReal (K * M * lambda ^ (-9 / 4 : ℝ) * mu ^ (-3 / 4 : ℝ)) := by
  refine ⟨8, by norm_num, ?_⟩
  intro m hm u M hM hg lambda mu hl hmup
  let a : ℝ := Real.sqrt (lambda / mu)
  have ha : 0 < a := Real.sqrt_pos.2 (div_pos hl hmup)
  have ha2 : mu * a ^ 2 = lambda := by
    dsimp [a]
    rw [Real.sq_sqrt (le_of_lt (div_pos hl hmup))]
    field_simp
  let f := rationalKernel u lambda mu 0
  let S : ℕ → Set Plane := fun n =>
    Metric.ball u (2 ^ (n + 1) * a) \ Metric.ball u (2 ^ n * a)
  have hcover : Metric.ball u a ∪ ⋃ n, S n = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    by_cases hz : z ∈ Metric.ball u a
    · exact Or.inl hz
    · right
      have hz' : a ≤ ‖z - u‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ((le_div_iff₀ ha).2 (by simpa using hz')) (by norm_num : (1 : ℝ) < 2)
      apply Set.mem_iUnion.2
      refine ⟨n, ?_, ?_⟩
      · simpa [Metric.mem_ball, dist_eq_norm] using (div_lt_iff₀ ha).1 hn'
      · simpa [Metric.mem_ball, dist_eq_norm] using (not_lt.2 ((le_div_iff₀ ha).1 hn))
  have hlocal (s : Set Plane) (c : ℝ) (hc : 0 ≤ c)
      (hs : MeasurableSet s) (hbound : ∀ z ∈ s, f z ≤ ENNReal.ofReal c) :
      (∫⁻ z in s, f z ∂m) ≤ ENNReal.ofReal c * m s := by
    calc
      _ ≤ ∫⁻ _ in s, ENNReal.ofReal c ∂m :=
        setLIntegral_mono' hs hbound
      _ = _ := by simp
  have hinner : (∫⁻ z in Metric.ball u a, f z ∂m) ≤
      ENNReal.ofReal (M * a ^ (3 / 2 : ℝ) / lambda ^ 3) := by
    have hpoint (z : Plane) : f z ≤ ENNReal.ofReal (1 / lambda ^ 3) := by
      apply ENNReal.ofReal_le_ofReal
      simp only [pow_zero]
      apply one_div_le_one_div_of_le (pow_pos hl 3)
      exact pow_le_pow_left₀ hl.le (le_add_of_nonneg_right (by positivity)) 3
    calc
      _ ≤ ENNReal.ofReal (1 / lambda ^ 3) * m (Metric.ball u a) :=
        hlocal _ _ (by positivity) measurableSet_ball (fun z _ => hpoint z)
      _ ≤ ENNReal.ofReal (1 / lambda ^ 3) * ENNReal.ofReal (M * a ^ (3 / 2 : ℝ)) :=
        mul_le_mul_right (hg a ha) _
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have houter (n : ℕ) : (∫⁻ z in S n, f z ∂m) ≤
      ENNReal.ofReal (4 * M * a ^ (3 / 2 : ℝ) / lambda ^ 3 * (1 / 4 : ℝ) ^ n) := by
    have hp : 0 < (2 : ℝ) ^ n := by positivity
    have hp1 : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hs : MeasurableSet (S n) := measurableSet_ball.diff measurableSet_ball
    have hpoint (z : Plane) (hz : z ∈ S n) :
        f z ≤ ENNReal.ofReal (1 / (lambda ^ 3 * (2 ^ n) ^ 4)) := by
      have hr : 2 ^ n * a ≤ ‖z - u‖ := by
        simpa [S, Metric.mem_ball, dist_eq_norm] using (not_lt.1 hz.2)
      apply ENNReal.ofReal_le_ofReal
      simp only [pow_zero]
      apply one_div_le_one_div_of_le (by positivity)
      have hnorm := norm_nonneg (z - u)
      have hsq : (2 ^ n * a) ^ 2 ≤ ‖z - u‖ ^ 2 := pow_le_pow_left₀ (by positivity) hr 2
      have hd : lambda * (2 ^ n) ^ 2 ≤ lambda + mu * ‖z - u‖ ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hsq hmup.le]
      have hd' : 0 ≤ lambda + mu * ‖z - u‖ ^ 2 := by positivity
      have hh := pow_le_pow_left₀ (by positivity : 0 ≤ lambda * (2 ^ n) ^ 2) hd 3
      have hp4 : ((2 : ℝ) ^ n) ^ 4 ≤ (2 ^ n) ^ 6 := pow_le_pow_right₀ hp1 (by omega)
      nlinarith [mul_le_mul_of_nonneg_left hp4 (le_of_lt (pow_pos hl 3))]
    have hg' : m (S n) ≤ ENNReal.ofReal (M * a ^ (3 / 2 : ℝ) * (2 ^ (n + 1) : ℝ) ^ 2) := by
      calc
        _ ≤ m (Metric.ball u (2 ^ (n + 1) * a)) := measure_mono Set.sdiff_subset
        _ ≤ ENNReal.ofReal (M * (2 ^ (n + 1) * a) ^ (3 / 2 : ℝ)) := hg _ (by positivity)
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          rw [Real.mul_rpow (by positivity) ha.le]
          have hb := Real.rpow_le_rpow_of_exponent_le
            (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) : 1 ≤ (2 : ℝ) ^ (n + 1)) (by norm_num : (3 / 2 : ℝ) ≤ 2)
          rw [Real.rpow_two] at hb
          calc
            _ = (M * a ^ (3 / 2 : ℝ)) * (2 ^ (n + 1) : ℝ) ^ (3 / 2 : ℝ) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
    calc
      _ ≤ ENNReal.ofReal (1 / (lambda ^ 3 * (2 ^ n) ^ 4)) * m (S n) :=
        hlocal _ _ (by positivity) hs hpoint
      _ ≤ ENNReal.ofReal (1 / (lambda ^ 3 * (2 ^ n) ^ 4)) *
          ENNReal.ofReal (M * a ^ (3 / 2 : ℝ) * (2 ^ (n + 1) : ℝ) ^ 2) :=
        mul_le_mul_right hg' _
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hid : (1 / 4 : ℝ) ^ n = 1 / ((2 : ℝ) ^ n) ^ 2 := by
          rw [div_pow, one_pow, ← pow_mul, mul_comm n 2, pow_mul]
          norm_num
        rw [hid, pow_succ]
        field_simp
        <;> ring
  have hsum : (∑' n : ℕ, ENNReal.ofReal
      (4 * M * a ^ (3 / 2 : ℝ) / lambda ^ 3 * (1 / 4 : ℝ) ^ n)) =
      ENNReal.ofReal ((4 * M * a ^ (3 / 2 : ℝ) / lambda ^ 3) * (4 / 3)) := by
    have hg0 : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
      summable_geometric_of_abs_lt_one (by norm_num)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hg0.mul_left _),
      tsum_mul_left, tsum_geometric_of_abs_lt_one (by norm_num : |(1 / 4 : ℝ)| < 1)]
    norm_num
  have hscale : a ^ (3 / 2 : ℝ) / lambda ^ 3 =
      lambda ^ (-9 / 4 : ℝ) * mu ^ (-3 / 4 : ℝ) := by
    have hascale : a ^ (3 / 2 : ℝ) = (lambda / mu) ^ (3 / 4 : ℝ) := by
      dsimp [a]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hascale, Real.div_rpow hl.le hmup.le,
      show (-3 / 4 : ℝ) = -(3 / 4 : ℝ) by ring, Real.rpow_neg hmup.le]
    have hlscale : lambda ^ (3 / 4 : ℝ) / lambda ^ 3 = lambda ^ (-9 / 4 : ℝ) := by
      rw [← Real.rpow_sub_natCast hl.ne' (3 / 4 : ℝ) 3]
      norm_num
    rw [← hlscale]
    ring
  calc
    _ = ∫⁻ z in Metric.ball u a ∪ ⋃ n, S n, f z ∂m := by rw [hcover, Measure.restrict_univ]
    _ ≤ (∫⁻ z in Metric.ball u a, f z ∂m) + ∫⁻ z in ⋃ n, S n, f z ∂m := lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (M * a ^ (3 / 2 : ℝ) / lambda ^ 3) +
        ∑' n : ℕ, ENNReal.ofReal (4 * M * a ^ (3 / 2 : ℝ) / lambda ^ 3 * (1 / 4 : ℝ) ^ n) :=
      add_le_add hinner ((lintegral_iUnion_le S f).trans (ENNReal.tsum_le_tsum houter))
    _ ≤ _ := by
      rw [hsum, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hh : M * a ^ (3 / 2 : ℝ) / lambda ^ 3 = M * (lambda ^ (-9 / 4 : ℝ) * mu ^ (-3 / 4 : ℝ)) := by rw [← hscale]; ring
      rw [show (4 * M * a ^ (3 / 2 : ℝ) / lambda ^ 3) = 4 * (M * a ^ (3 / 2 : ℝ) / lambda ^ 3) by ring, hh]
      calc
        _ = (19 / 3 : ℝ) * (M * (lambda ^ (-9 / 4 : ℝ) * mu ^ (-3 / 4 : ℝ))) := by ring
        _ ≤ 8 * (M * (lambda ^ (-9 / 4 : ℝ) * mu ^ (-3 / 4 : ℝ))) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = _ := by ring


end HFM.P01DyadicKernel

end replay_15

section replay_16
-- MODULE HFM.P01DiskDefs

open MeasureTheory
namespace HFM.P01Disk

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private def unitDisk : Set Plane := Metric.ball 0 1
private def diskDensity (z : Plane) : ℝ := (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹
/-- Canonical planar Lebesgue measure with the actual singular disk density. -/
private def kappa : Measure Plane :=
  (volume.restrict unitDisk).withDensity (fun z => ENNReal.ofReal (diskDensity z))

end HFM.P01Disk

end replay_16

section replay_17
-- MODULE HFM.P01DiskMass

open MeasureTheory
namespace HFM.P01Disk


private theorem kappa_total_mass : kappa Set.univ = ENNReal.ofReal (2 * Real.pi) := by
  let j : ℝ → ℝ := fun r => r / Real.sqrt (1 - r^2)
  let G : ℝ → ℝ := fun r => -Real.sqrt (1 - r^2)
  have hGc : Continuous G := by dsimp [G]; fun_prop
  have hder (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt G (j r) r := by
    have hp : 0 < 1-r^2 := by nlinarith [hr.1, hr.2]
    have h := (((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 2 r)).sqrt hp.ne').neg
    change HasDerivAt G (-((0 - (2 : ℝ) * r ^ (2 - 1)) / (2 * Real.sqrt (1-r^2)))) r at h
    apply h.congr_deriv
    dsimp [j]
    norm_num
    ring
  have hjn (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ j r := div_nonneg hr.1.le (Real.sqrt_nonneg _)
  have hji : IntegrableOn j (Set.Ioc (0 : ℝ) 1) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hGc.continuousOn hder hjn
  have hji' : IntegrableOn j (Set.Ioo (0 : ℝ) 1) := hji.mono_set Set.Ioo_subset_Ioc_self
  have hJ : (∫ r in Set.Ioo (0 : ℝ) 1, j r) = 1 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
      hGc.continuousOn hder ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mpr hji)
    simpa [G] using he
  let f : ℝ → ℝ := (Set.Iio (1 : ℝ)).indicator (fun r => (Real.sqrt (1-r^2))⁻¹)
  have he (r : ℝ) (hr : 0 < r) :
      r ^ (Module.finrank ℝ Plane - 1) • f r = (Set.Ioo (0 : ℝ) 1).indicator j r := by
    by_cases hr1 : r < 1
    · simp [Plane, f, hr, hr1, j, div_eq_mul_inv]
    · simp [Plane, f, hr, hr1]
  have hradi : Integrable (fun z : Plane => f ‖z‖) := by
    apply (integrable_fun_norm_addHaar (volume : Measure Plane)).mpr
    apply (hji'.integrable_indicator measurableSet_Ioo).integrableOn.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (he r hr).symm
  have hradJ : (∫ r in Set.Ioi (0 : ℝ), r ^ (Module.finrank ℝ Plane - 1) • f r) = 1 := by
    calc
      _ = ∫ r in Set.Ioi (0 : ℝ), (Set.Ioo (0 : ℝ) 1).indicator j r :=
        setIntegral_congr_fun measurableSet_Ioi (fun r hr => he r hr)
      _ = ∫ r in Set.Ioo (0 : ℝ) 1, j r := by
        rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
        rw [Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
      _ = 1 := hJ
  have hrad : (∫ z : Plane, f ‖z‖) = 2 * Real.pi := by
    rw [integral_fun_norm_addHaar (volume : Measure Plane), hradJ]
    simp [Plane, Measure.real, EuclideanSpace.volume_ball_fin_two, smul_eq_mul,
      ENNReal.toReal_ofReal Real.pi_pos.le]
  have heq (z : Plane) : f ‖z‖ = unitDisk.indicator diskDensity z := by
    by_cases hz : ‖z‖ < 1 <;> simp [f, unitDisk, diskDensity, Metric.mem_ball, dist_zero_right, hz]
  have hin : Integrable (unitDisk.indicator diskDensity) := by simpa only [heq] using hradi
  have hnn (z : Plane) : 0 ≤ unitDisk.indicator diskDensity z := by
    by_cases hz : z ∈ unitDisk <;> simp [hz, diskDensity]
  have hmass : kappa Set.univ = ∫⁻ z : Plane, ENNReal.ofReal (unitDisk.indicator diskDensity z) := by
    simp only [kappa, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← lintegral_indicator (by unfold unitDisk; exact measurableSet_ball)]
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ unitDisk <;> simp [hz]
  rw [hmass, ← ofReal_integral_eq_lintegral_ofReal hin (Filter.Eventually.of_forall hnn)]
  congr 1
  simpa only [heq] using hrad


end HFM.P01Disk

end replay_17

section replay_18
-- MODULE P01InteriorDisk

open MeasureTheory
namespace HFM.P01Disk

private theorem interior_disk_bound (u : Plane) (r : ℝ) (hr : 0 < r)
    (hu : 2 * r ≤ 1 - ‖u‖) :
    kappa (Metric.ball u r) ≤ ENNReal.ofReal (Real.pi * r ^ (3 / 2 : ℝ)) := by
  have hgap (z : Plane) (hz : z ∈ Metric.ball u r ∩ unitDisk) :
      r ≤ 1 - ‖z‖ ^ 2 := by
    have hzdist : dist z u < r := hz.1
    have ht := norm_le_norm_add_norm_sub u z
    rw [← dist_eq_norm, dist_comm u z] at ht
    have hz1 : ‖z‖ < 1 := by simpa [unitDisk, Metric.mem_ball, dist_zero_right] using hz.2
    nlinarith [norm_nonneg z, norm_nonneg u, mul_nonneg (norm_nonneg z) (by linarith : 0 ≤ 1-‖z‖)]
  have hden (z : Plane) (hz : z ∈ Metric.ball u r ∩ unitDisk) :
      diskDensity z ≤ (Real.sqrt r)⁻¹ := by
    exact inv_anti₀ (Real.sqrt_pos.mpr hr) (Real.sqrt_le_sqrt (hgap z hz))
  have heq : kappa (Metric.ball u r) =
      ∫⁻ z in Metric.ball u r ∩ unitDisk, ENNReal.ofReal (diskDensity z) := by
    rw [kappa, withDensity_apply _ measurableSet_ball,
      Measure.restrict_restrict measurableSet_ball]
  rw [heq]
  calc
    _ ≤ ∫⁻ _z in Metric.ball u r ∩ unitDisk, ENNReal.ofReal (Real.sqrt r)⁻¹ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_ball.inter (by exact measurableSet_ball))] with z hz
      exact ENNReal.ofReal_le_ofReal (hden z hz)
    _ = ENNReal.ofReal (Real.sqrt r)⁻¹ * volume (Metric.ball u r ∩ unitDisk) := by
      simp only [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ENNReal.ofReal (Real.sqrt r)⁻¹ * volume (Metric.ball u r) :=
      mul_le_mul_right (measure_mono Set.inter_subset_left) _
    _ = ENNReal.ofReal (Real.pi * r ^ (3 / 2 : ℝ)) := by
      rw [EuclideanSpace.volume_ball_fin_two]
      rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (sq_nonneg r),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.rpow_div_two_eq_sqrt 3 hr.le]
      norm_num
      have hs := Real.sq_sqrt hr.le
      have hs0 : Real.sqrt r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr)
      field_simp
      nlinarith [sq_nonneg (Real.sqrt r)]

end HFM.P01Disk

end replay_18

section replay_19
-- MODULE HFM.P01DiskAngular

namespace HFM.P01Disk
private def quarterTurn (z : Plane) : Plane :=
  EuclideanSpace.single 0 (-z 1) + EuclideanSpace.single 1 (z 0)
private def axis (u : Plane) : Plane := ‖u‖⁻¹ • u
private def polar (u : Plane) (s θ : ℝ) : Plane :=
  s • (Real.cos θ • axis u + Real.sin θ • quarterTurn (axis u))
private def angularWindow (r : ℝ) : Set ℝ := Set.Icc (-(8 * r)) (8 * r)
private theorem boundary_angular_containment (u : Plane) (r : ℝ)
    (hr : 0 < r) (hrsmall : r < 1 / 10) (hu : 1 - ‖u‖ < 2 * r) :
    Metric.ball u r ∩ unitDisk = ∅ ∨
      (u ≠ 0 ∧ ∀ z ∈ Metric.ball u r ∩ unitDisk,
        1 - 3 * r < ‖z‖ ∧ ‖z‖ < 1 ∧
          ∃ θ ∈ Set.Ioo (-Real.pi) Real.pi,
            θ ∈ angularWindow r ∧ z = polar u ‖z‖ θ) := by
  have huPos : 0 < ‖u‖ := by linarith
  right
  refine ⟨norm_pos_iff.mp huPos, ?_⟩
  intro z hz
  have hd : ‖z - u‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz.1
  have hzUpper : ‖z‖ < 1 := by simpa [unitDisk, Metric.mem_ball, dist_zero_right] using hz.2
  have ht := norm_sub_norm_le u z
  rw [norm_sub_rev] at ht
  have hzLower : 1 - 3 * r < ‖z‖ := by linarith
  refine ⟨hzLower, hzUpper, ?_⟩
  have hzPos : 0 < ‖z‖ := by linarith
  have huSq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    simpa [Fin.sum_univ_two] using EuclideanSpace.real_norm_sq_eq u
  have hzSq : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
    simpa [Fin.sum_univ_two] using EuclideanSpace.real_norm_sq_eq z
  have hdSq : ‖z - u‖ ^ 2 = (z 0 - u 0) ^ 2 + (z 1 - u 1) ^ 2 := by
    simpa [Fin.sum_univ_two] using EuclideanSpace.real_norm_sq_eq (z - u)
  have hdr : ‖z - u‖ ^ 2 < r ^ 2 := by nlinarith [norm_nonneg (z-u)]
  let c : ℂ := ⟨z 0 * u 0 + z 1 * u 1, z 1 * u 0 - z 0 * u 1⟩
  have hcRe : 0 < c.re := by
    dsimp [c]
    nlinarith [sq_nonneg (‖u‖ - (1 - 2*r)), sq_nonneg ‖z‖]
  have hcNorm : ‖c‖ = ‖z‖ * ‖u‖ := by
    have hsq : ‖c‖ ^ 2 = (‖z‖ * ‖u‖) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp [c]
      rw [mul_pow, hzSq, huSq]
      ring
    nlinarith [norm_nonneg c, mul_pos hzPos huPos]
  have hcIm : |c.im| ≤ r * ‖u‖ := by
    have halg : c.im ^ 2 + ((z 0-u 0)*u 0+(z 1-u 1)*u 1)^2 =
        ‖z-u‖^2 * ‖u‖^2 := by
      dsimp [c]
      rw [hdSq, huSq]
      ring
    have hmul := mul_le_mul_of_nonneg_right hdr.le (sq_nonneg ‖u‖)
    have habs := sq_abs c.im
    nlinarith [sq_nonneg ((z 0-u 0)*u 0+(z 1-u 1)*u 1),
      abs_nonneg c.im, mul_pos hr huPos]
  have hargHalf : |c.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hcRe)
  have hsin : |Real.sin c.arg| ≤ r / ‖z‖ := by
    rw [Complex.sin_arg, abs_div, abs_norm, hcNorm]
    apply (div_le_iff₀ (mul_pos hzPos huPos)).mpr
    calc
      |c.im| ≤ r * ‖u‖ := hcIm
      _ = r / ‖z‖ * (‖z‖ * ‖u‖) := by field_simp
  have hangle : |c.arg| ≤ 8 * r := by
    have hs := Real.mul_abs_le_abs_sin hargHalf.le
    have hp := Real.pi_pos
    have hp4 := Real.pi_lt_four
    have hrz : r / ‖z‖ ≤ 2 * r := by
      apply (div_le_iff₀ hzPos).mpr
      nlinarith
    have hsmall : 1 / 2 * |c.arg| ≤ 2 * r := by
      have hcoef : (1/2 : ℝ) ≤ 2 / Real.pi := by
        apply (le_div_iff₀ hp).mpr
        linarith
      exact (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)).trans (hs.trans (hsin.trans hrz))
    linarith
  refine ⟨c.arg, ?_, abs_le.mp hangle, ?_⟩
  · have hp := Real.pi_pos
    rcases abs_lt.mp hargHalf with ⟨hlo, hhi⟩
    constructor <;> linarith
  · have hc0 : c ≠ 0 := by intro h; simp [h] at hcRe
    have hcos := Complex.cos_arg hc0
    have hsin := Complex.sin_arg c
    rw [hcNorm] at hcos hsin
    ext i
    fin_cases i <;>
      simp [polar, axis, quarterTurn, hcos, hsin, c] <;>
      field_simp [ne_of_gt huPos, ne_of_gt hzPos] <;> rw [huSq] <;> ring
end HFM.P01Disk

end replay_19

section replay_20
-- MODULE HFM.P01BoundaryRadial

open MeasureTheory
namespace HFM.P01Disk

private theorem boundary_radial_integral (r : ℝ) (hr : 0 < r) (hrsmall : r < 1 / 10) :
    IntegrableOn (fun s : ℝ => s / Real.sqrt (1 - s ^ 2)) (Set.Ioo (1 - 3 * r) 1) ∧
      (∫ s : ℝ in Set.Ioo (1 - 3 * r) 1, s / Real.sqrt (1 - s ^ 2)) =
        Real.sqrt (1 - (1 - 3 * r) ^ 2) ∧
      Real.sqrt (1 - (1 - 3 * r) ^ 2) ≤ Real.sqrt (6 * r) := by
  have hab : 1 - 3*r < 1 := by linarith
  have ha : 0 < 1 - 3*r := by linarith
  have hcont : Continuous (fun s : ℝ => -Real.sqrt (1-s^2)) := by fun_prop
  have hderiv : ∀ s ∈ Set.Ioo (1-3*r) 1,
      HasDerivAt (fun t : ℝ => -Real.sqrt (1-t^2)) (s / Real.sqrt (1-s^2)) s := by
    intro s hs
    have hs0 : 0 < s := ha.trans hs.1
    have hp : 0 < 1-s^2 := by nlinarith [hs.2]
    have h := (((hasDerivAt_const s (1:ℝ)).sub ((hasDerivAt_id s).pow 2)).sqrt (ne_of_gt hp)).neg
    convert h using 1 <;> try rfl
    simp only [id_eq, Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat, mul_one, zero_sub] 
    field_simp
    ring
  have hnon : ∀ s ∈ Set.Ioo (1-3*r) 1, 0 ≤ s / Real.sqrt (1-s^2) := by
    intro s hs
    exact div_nonneg (le_of_lt (ha.trans hs.1)) (Real.sqrt_nonneg _)
  have hint := intervalIntegral.integrableOn_deriv_of_nonneg hcont.continuousOn hderiv hnon
  have hint' : IntervalIntegrable (fun s : ℝ => s / Real.sqrt (1-s^2)) volume (1-3*r) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).2 hint
  refine ⟨hint.mono_set Set.Ioo_subset_Ioc_self, ?_, ?_⟩
  · have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hcont.continuousOn hderiv hint'
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] at heq
    simpa using heq
  · apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg r]

end HFM.P01Disk

end replay_20

section replay_21
-- MODULE P01BoundarySector

open MeasureTheory
open scoped ENNReal
namespace HFM.P01Disk

private def boundarySector (u : Plane) (r : ℝ) : Set Plane :=
  {z | ∃ s ∈ Set.Ioo (1 - 3 * r) 1, ∃ θ ∈ angularWindow r, z = polar u s θ}

private theorem boundary_sector_bound (u : Plane) (hu : u ≠ 0) (r : ℝ)
    (hr : 0 < r) (hrsmall : r < 1 / 10) :
    kappa (boundarySector u r) ≤ ENNReal.ofReal (16 * r * Real.sqrt (6 * r)) := by
  let C : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have haxis : ‖axis u‖ = 1 := by simp [axis, norm_smul, norm_ne_zero_iff.mpr hu]
  let c : Circle := ⟨C (axis u), mem_sphere_zero_iff_norm.mpr ((C.norm_map (axis u)).trans haxis)⟩
  let L : ℂ ≃ₗᵢ[ℝ] Plane := (rotation c).trans C.symm
  have hL (s θ : ℝ) : L (Complex.polarCoord.symm (s, θ)) = polar u s θ := by
    apply C.injective
    simp only [L, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply,
      rotation_apply, Complex.polarCoord_symm_apply]
    change C (axis u) * ((s : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)) = _
    rw [polar, map_smul, map_add, map_smul, map_smul]
    have hquarter : C (quarterTurn (axis u)) = C (axis u) * Complex.I := by
      simp only [C, Complex.orthonormalBasisOneI_repr_symm_apply, quarterTurn]
      simp [Fin.isValue, add_mul, mul_assoc, add_comm]
    rw [hquarter]
    simp only [Complex.real_smul]
    ring
  let T : Set (ℝ × ℝ) := Set.Ioo (1 - 3 * r) 1 ×ˢ angularWindow r
  have hT : MeasurableSet T := measurableSet_Ioo.prod measurableSet_Icc
  have hsub : T ⊆ polarCoord.target := by
    intro p hp
    change 0 < p.1 ∧ -Real.pi < p.2 ∧ p.2 < Real.pi
    have hpi := Real.pi_gt_three
    have ht : -(8 * r) ≤ p.2 ∧ p.2 ≤ 8 * r := hp.2
    exact ⟨by linarith [hp.1.1], by constructor <;> linarith [ht.1, ht.2]⟩
  have hsector : boundarySector u r = L '' (Complex.polarCoord.symm '' T) := by
    ext z
    constructor
    · rintro ⟨s, hs, θ, ht, rfl⟩
      exact ⟨_, ⟨(s, θ), ⟨hs, ht⟩, rfl⟩, hL s θ⟩
    · rintro ⟨_, ⟨⟨s, θ⟩, hp, rfl⟩, rfl⟩
      exact ⟨s, hp.1, θ, hp.2, hL s θ⟩
  have hinj : Set.InjOn Complex.polarCoord.symm T :=
    Complex.polarCoord.symm.injOn.mono hsub
  have himage : MeasurableSet (Complex.polarCoord.symm '' T) :=
    hT.image_of_continuousOn_injOn (Complex.polarCoord.symm.continuousOn.mono hsub) hinj
  have hsectorMeas : MeasurableSet (boundarySector u r) := by
    rw [hsector]
    exact L.toHomeomorph.measurableEmbedding.measurableSet_image.mpr himage
  let F : Plane → ℝ≥0∞ := fun z => ENNReal.ofReal (diskDensity z)
  have hpolar : (∫⁻ z in Complex.polarCoord.symm '' T, F (L z)) =
      ∫⁻ p in T, ENNReal.ofReal p.1 * F (L (Complex.polarCoord.symm p)) := by
    calc
      _ = ∫⁻ z : ℂ, (Complex.polarCoord.symm '' T).indicator (fun z => F (L z)) z :=
        (lintegral_indicator himage _).symm
      _ = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 *
          (Complex.polarCoord.symm '' T).indicator (fun z => F (L z)) (Complex.polarCoord.symm p) :=
        (Complex.lintegral_comp_polarCoord_symm _).symm
      _ = ∫⁻ p in polarCoord.target,
          T.indicator (fun p => ENNReal.ofReal p.1 * F (L (Complex.polarCoord.symm p))) p := by
        apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
        intro p hp
        have hmem : Complex.polarCoord.symm p ∈ Complex.polarCoord.symm '' T ↔ p ∈ T := by
          constructor
          · rintro ⟨q, hq, heq⟩
            exact (Complex.polarCoord.symm.injOn (hsub hq) hp heq) ▸ hq
          · exact fun h => ⟨p, h, rfl⟩
        dsimp only
        by_cases ht : p ∈ T
        · rw [Set.indicator_of_mem (hmem.mpr ht), Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem (mt hmem.mp ht), Set.indicator_of_notMem ht, mul_zero]
      _ = _ := by
        rw [lintegral_indicator hT, Measure.restrict_restrict hT,
          Set.inter_eq_left.mpr hsub]
  have hreduce : kappa (boundarySector u r) ≤
      ∫⁻ p in T, ENNReal.ofReal (p.1 / Real.sqrt (1 - p.1 ^ 2)) := by
    calc
      _ = ∫⁻ z in boundarySector u r, F z ∂(volume.restrict unitDisk) :=
        withDensity_apply _ hsectorMeas
      _ ≤ ∫⁻ z in boundarySector u r, F z :=
        lintegral_mono' (Measure.restrict_mono_measure Measure.restrict_le_self _) le_rfl
      _ = ∫⁻ z in Complex.polarCoord.symm '' T, F (L z) := by
        rw [hsector]
        exact (L.measurePreserving.setLIntegral_comp_emb
          L.toHomeomorph.measurableEmbedding F _).symm
      _ = _ := by
        rw [hpolar]
        apply setLIntegral_congr_fun hT
        intro p hp
        have hs : 0 < p.1 := (hsub hp).1
        dsimp [F, diskDensity]
        rw [L.norm_map, Complex.norm_polarCoord_symm, abs_of_pos hs,
          ← ENNReal.ofReal_mul hs.le]
        congr 1
  obtain ⟨hradI, hradEq, hradLe⟩ := boundary_radial_integral r hr hrsmall
  have hradNonneg : ∀ᵐ s ∂(volume.restrict (Set.Ioo (1 - 3 * r) 1)),
      0 ≤ s / Real.sqrt (1 - s ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact div_nonneg (by linarith [hs.1]) (Real.sqrt_nonneg _)
  have hrad : (∫⁻ s in Set.Ioo (1 - 3 * r) 1,
      ENNReal.ofReal (s / Real.sqrt (1 - s ^ 2))) =
      ENNReal.ofReal (Real.sqrt (1 - (1 - 3 * r) ^ 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hradI hradNonneg, hradEq]
  have hang : volume (angularWindow r) = ENNReal.ofReal (16 * r) := by
    simp only [angularWindow, Real.volume_Icc]
    congr 1
    ring
  have hprod : (∫⁻ p in T, ENNReal.ofReal (p.1 / Real.sqrt (1 - p.1 ^ 2))) =
      ENNReal.ofReal (Real.sqrt (1 - (1 - 3 * r) ^ 2)) * ENNReal.ofReal (16 * r) := by
    change (∫⁻ p in Set.Ioo (1 - 3 * r) 1 ×ˢ angularWindow r,
      ENNReal.ofReal (p.1 / Real.sqrt (1 - p.1 ^ 2))) = _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hm : Measurable (fun s : ℝ => ENNReal.ofReal (s / Real.sqrt (1 - s ^ 2))) := by fun_prop
    have h := lintegral_prod_mul (μ := volume.restrict (Set.Ioo (1 - 3 * r) 1))
      (ν := volume.restrict (angularWindow r)) hm.aemeasurable
      (aemeasurable_const : AEMeasurable (fun _ : ℝ => (1 : ℝ≥0∞)) _)
    simpa only [mul_one, one_mul, lintegral_const, Measure.restrict_apply_univ, hrad, hang] using h
  calc
    _ ≤ _ := hreduce
    _ = _ := hprod
    _ = ENNReal.ofReal (16 * r * Real.sqrt (1 - (1 - 3 * r) ^ 2)) := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      congr 1
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hradLe (by positivity))
end HFM.P01Disk

end replay_21

section replay_22
-- MODULE P01BoundaryDisk

open MeasureTheory
namespace HFM.P01Disk

private theorem boundary_disk_bound (u : Plane) (r : ℝ)
    (hr : 0 < r) (hrsmall : r < 1 / 10) (hu : 1 - ‖u‖ < 2 * r) :
    kappa (Metric.ball u r) ≤ ENNReal.ofReal (16 * r * Real.sqrt (6 * r)) := by
  have hd : MeasurableSet unitDisk := measurableSet_ball
  have hmass : kappa (Metric.ball u r) = kappa (Metric.ball u r ∩ unitDisk) := by
    unfold kappa
    rw [← restrict_withDensity hd]
    simp only [Measure.restrict_apply measurableSet_ball,
      Measure.restrict_apply (measurableSet_ball.inter hd)]
    rw [Set.inter_assoc, Set.inter_self]
  rw [hmass]
  rcases boundary_angular_containment u r hr hrsmall hu with he | ⟨hu0, hcontain⟩
  · rw [he, measure_empty]
    exact zero_le
  · apply le_trans (measure_mono (show Metric.ball u r ∩ unitDisk ⊆ boundarySector u r from ?_))
      (boundary_sector_bound u hu0 r hr hrsmall)
    intro z hz
    obtain ⟨hs, hs1, θ, _, ht, he⟩ := hcontain z hz
    exact ⟨‖z‖, ⟨hs, hs1⟩, θ, ht, he⟩

end HFM.P01Disk

end replay_22

section replay_23
-- MODULE P01UniformDiskGrowth

open MeasureTheory
namespace HFM.P01Disk

private theorem uniform_disk_growth : ∃ C : ℝ, 0 < C ∧ ∀ (u : Plane) (r : ℝ), 0 < r →
    kappa (Metric.ball u r) ≤ ENNReal.ofReal (C * r ^ (3 / 2 : ℝ)) := by
  let a : ℝ := (1 / 10 : ℝ) ^ (3 / 2 : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  let C : ℝ := 2 * Real.pi / a + Real.pi + 16 * Real.sqrt 6 + 1
  have hnon : 0 ≤ 2 * Real.pi / a := by positivity
  have hCpi : Real.pi ≤ C := by dsimp [C]; nlinarith [Real.sqrt_nonneg 6]
  have hCb : 16 * Real.sqrt 6 ≤ C := by dsimp [C]; nlinarith [Real.pi_pos]
  have hCm : 2 * Real.pi / a ≤ C := by dsimp [C]; nlinarith [Real.pi_pos, Real.sqrt_nonneg 6]
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro u r hr
  by_cases hs : r < 1 / 10
  · by_cases hi : 2 * r ≤ 1 - ‖u‖
    · exact (interior_disk_bound u r hr hi).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCpi (by positivity)))
    · have hb := boundary_disk_bound u r hr hs (lt_of_not_ge hi)
      have hp : r ^ (3 / 2 : ℝ) = r * Real.sqrt r := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hr,
          Real.rpow_one, ← Real.sqrt_eq_rpow]
      have heq : 16 * r * Real.sqrt (6 * r) = (16 * Real.sqrt 6) * r ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6), hp]
        ring
      rw [heq] at hb
      exact hb.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hCb (by positivity)))
  · have hp : a ≤ r ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (le_of_not_gt hs) (by norm_num)
    have hm : 2 * Real.pi ≤ (2 * Real.pi / a) * r ^ (3 / 2 : ℝ) := by
      calc
        _ = (2 * Real.pi / a) * a := (div_mul_cancel₀ _ ha.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
    calc
      _ ≤ kappa Set.univ := measure_mono (Set.subset_univ _)
      _ = ENNReal.ofReal (2 * Real.pi) := kappa_total_mass
      _ ≤ ENNReal.ofReal ((2 * Real.pi / a) * r ^ (3 / 2 : ℝ)) := ENNReal.ofReal_le_ofReal hm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCm (by positivity))

end HFM.P01Disk

end replay_23

section replay_24
-- MODULE HFM.P01MomentumUniform

open MeasureTheory
namespace HFM.Static

private def projectedDefect (n u p : E) : ℝ := ‖proj n (v p) - u‖

private def momentumSublevel (n u : E) (lambda mu : ℝ) : Set E :=
  {p | γ p * (lambda + mu * projectedDefect n u p ^ 2) ≤ 1}

private theorem momentumSublevel_volume_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ (n u : E),
      ‖n‖ = 1 → dot u n = 0 → ‖u‖ < 1 →
      ∀ (lambda mu : ℝ), 0 < lambda → 0 < mu →
      MeasurableSet (momentumSublevel n u lambda mu) ∧
      (volume : Measure E) (momentumSublevel n u lambda mu) ≤
        ENNReal.ofReal (C * lambda ^ (-9 / 4 : ℝ) * mu ^ (-3 / 4 : ℝ)) := by
  obtain ⟨M, hM, hgrowth⟩ := HFM.P01Disk.uniform_disk_growth
  obtain ⟨K, hK, hkernel⟩ := HFM.P01DyadicKernel.growth_three_halves_kernel_zero
  refine ⟨2 * K * M, by positivity, ?_⟩
  intro n u hn hperp hun lambda mu hl hm
  have hgc : Continuous γ := by unfold γ HFM.gamma HFM.bracket; fun_prop
  have hvc : Continuous v := by
    unfold v
    exact (hgc.inv₀ (fun p => by unfold γ HFM.gamma HFM.bracket; positivity)).smul continuous_id
  have hmeas : MeasurableSet (momentumSublevel n u lambda mu) := by
    apply (isClosed_le _ continuous_const).measurableSet
    unfold projectedDefect proj dot
    fun_prop
  refine ⟨hmeas, ?_⟩
  obtain ⟨b, hb⟩ := HFM.P01ProjectedChart.exists_frame n hn
  obtain ⟨a, ha, hau⟩ := (HFM.P01ProjectedChart.frame_coordinates b).2.2.2.2 u
    (by simpa only [hb, dot] using hperp)
  have hfinite : IsFiniteMeasure HFM.P01Disk.kappa := by
    constructor
    rw [HFM.P01Disk.kappa_total_mass]
    exact ENNReal.ofReal_lt_top
  have hg : HFM.P01DyadicKernel.BallGrowth HFM.P01Disk.kappa a M (3 / 2 : ℝ) :=
    fun r hr => hgrowth a r hr
  have hk := hkernel HFM.P01Disk.kappa hfinite a M hM.le hg lambda mu hl hm
  have hbridge : (volume : Measure E) (momentumSublevel n u lambda mu) ≤
      2 * ∫⁻ z : HFM.P01DyadicKernel.Plane,
        HFM.P01DyadicKernel.rationalKernel a lambda mu 0 z ∂HFM.P01Disk.kappa := by
    let S := momentumSublevel n u lambda mu
    let F : ℝ → HFM.P01ProjectedChart.DiskSpace → ENNReal := fun s z =>
      ENNReal.ofReal ((1+s^2)/(1-‖z‖^2)^2) *
        S.indicator (fun _ => (1 : ENNReal))
          (HFM.P01ProjectedChart.chart b (HFM.P01ProjectedChart.splitToSpace b (s,z)))
    have hchartmeas : Measurable (fun q : ℝ × HFM.P01ProjectedChart.DiskSpace =>
        HFM.P01ProjectedChart.chart b (HFM.P01ProjectedChart.splitToSpace b q)) := by
      unfold HFM.P01ProjectedChart.chart HFM.P01ProjectedChart.chartScale
        HFM.P01ProjectedChart.splitToSpace HFM.P01ProjectedChart.transverse
        HFM.P01ProjectedChart.transverseCoordinates HFM.P01ProjectedChart.coordinateVector
      fun_prop
    have hFm : Measurable (Function.uncurry F) := by
      apply Measurable.mul
      · apply ENNReal.measurable_ofReal.comp
        fun_prop
      · exact (measurable_const.indicator hmeas).comp hchartmeas
    have heq : (volume : Measure E) S =
        ∫⁻ z : HFM.P01ProjectedChart.DiskSpace in Metric.ball 0 1, ∫⁻ s : ℝ, F s z := by
      have he := HFM.P01ProjectedChart.chart_lintegral_iterated b
        (S.indicator (fun _ => (1 : ENNReal))) (measurable_const.indicator hmeas)
      have hv : (∫⁻ p : E, S.indicator (fun _ => (1 : ENNReal)) p) = volume S := by
        rw [lintegral_indicator hmeas]; simp only [lintegral_one, Measure.restrict_apply_univ]; rfl
      rw [hv] at he
      exact he.trans (lintegral_lintegral_swap hFm.aemeasurable)
    have hsection (z : HFM.P01ProjectedChart.DiskSpace) (hz : z ∈ Metric.ball (0 : HFM.P01ProjectedChart.DiskSpace) 1) :
        (∫⁻ s : ℝ, F s z) ≤ ENNReal.ofReal
          (2 / (Real.sqrt (1-‖z‖^2) * (lambda+mu*‖z-a‖^2)^3)) := by
      have hzn : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hd : 0 < 1-‖z‖^2 := by nlinarith [norm_nonneg z]
      have hA : 0 < lambda+mu*‖z-a‖^2 := by positivity
      have hsc := HFM.P01ScalarSections.sublevelSection_integrable_bound
        (1-‖z‖^2) (lambda+mu*‖z-a‖^2) hd hA
      have hpoint (s : ℝ) : F s z = ENNReal.ofReal
          (HFM.P01ScalarSections.sublevelSection (1-‖z‖^2) (lambda+mu*‖z-a‖^2) s) := by
        have hcoord := (HFM.P01ProjectedChart.split_coordinates_volume b).1 (s,z)
        have hscoord := congrArg Prod.fst hcoord
        have hzcoord := congrArg Prod.snd hcoord
        change (b.repr (HFM.P01ProjectedChart.splitToSpace b (s,z))) 0 = s at hscoord
        change HFM.P01ProjectedChart.transverseCoordinates
          (b.repr (HFM.P01ProjectedChart.splitToSpace b (s,z))) = z at hzcoord
        have hdom : HFM.P01ProjectedChart.splitToSpace b (s,z) ∈ HFM.P01ProjectedChart.chartDomain b := by
          change ‖HFM.P01ProjectedChart.transverseCoordinates
            (b.repr (HFM.P01ProjectedChart.splitToSpace b (s,z)))‖ < 1
          rw [hzcoord]; exact hzn
        have hid := (HFM.P01ProjectedChart.chart_relativistic_identities b).1 _ hdom
        have hgamma : γ (HFM.P01ProjectedChart.chart b (HFM.P01ProjectedChart.splitToSpace b (s,z))) =
            Real.sqrt (1+s^2) / Real.sqrt (1-‖z‖^2) := by
          simpa only [γ, HFM.gamma, HFM.bracket, hscoord, hzcoord, HFM.P01ProjectedChart.chartScale] using hid.1
        have hdefect : projectedDefect n u
            (HFM.P01ProjectedChart.chart b (HFM.P01ProjectedChart.splitToSpace b (s,z))) = ‖z-a‖ := by
          have hp : proj n (v (HFM.P01ProjectedChart.chart b (HFM.P01ProjectedChart.splitToSpace b (s,z)))) =
              HFM.P01ProjectedChart.transverse b z := by
            simpa only [proj, dot, v, γ, HFM.P01ProjectedChart.projection, HFM.velocity,
              HFM.gamma, HFM.bracket, hb, hzcoord] using hid.2
          unfold projectedDefect
          rw [hp, ← ha.1]
          simpa only [dist_eq_norm] using (HFM.P01ProjectedChart.frame_coordinates b).1.dist_eq z a
        have hmemeq : HFM.P01ProjectedChart.chart b (HFM.P01ProjectedChart.splitToSpace b (s,z)) ∈ S ↔
            Real.sqrt (1+s^2) * (lambda+mu*‖z-a‖^2) ≤ Real.sqrt (1-‖z‖^2) := by
          change γ _ * (lambda + mu * projectedDefect n u _ ^ 2) ≤ 1 ↔ _
          rw [hgamma, hdefect]
          rw [div_mul_eq_mul_div, div_le_one (Real.sqrt_pos.2 hd)]
        by_cases hmem : Real.sqrt (1+s^2) * (lambda+mu*‖z-a‖^2) ≤ Real.sqrt (1-‖z‖^2)
        · simp [F, hmemeq.mpr hmem, HFM.P01ScalarSections.sublevelSection, hmem]
        · simp [F, mt hmemeq.mp hmem, HFM.P01ScalarSections.sublevelSection, hmem]
      simp_rw [hpoint]
      rw [← ofReal_integral_eq_lintegral_ofReal hsc.1]
      · exact ENNReal.ofReal_le_ofReal hsc.2
      · filter_upwards [] with s
        unfold HFM.P01ScalarSections.sublevelSection
        apply Set.indicator_nonneg
        intro t ht
        positivity
    have hlast : (∫⁻ z : HFM.P01ProjectedChart.DiskSpace in Metric.ball 0 1,
        ENNReal.ofReal (2 / (Real.sqrt (1-‖z‖^2) * (lambda+mu*‖z-a‖^2)^3))) =
        2 * ∫⁻ z, HFM.P01DyadicKernel.rationalKernel a lambda mu 0 z ∂HFM.P01Disk.kappa := by
      unfold HFM.P01Disk.kappa
      rw [lintegral_withDensity_eq_lintegral_mul _ (by unfold HFM.P01Disk.diskDensity; fun_prop)
        (by unfold HFM.P01DyadicKernel.rationalKernel; fun_prop)]
      rw [← lintegral_const_mul _ (by
        unfold HFM.P01Disk.diskDensity HFM.P01DyadicKernel.rationalKernel
        fun_prop)]
      apply lintegral_congr
      intro z
      change ENNReal.ofReal (2 / (Real.sqrt (1-‖z‖^2) * (lambda+mu*‖z-a‖^2)^3)) =
        2 * (ENNReal.ofReal ((Real.sqrt (1-‖z‖^2))⁻¹) * ENNReal.ofReal (1 / (lambda+mu*‖z-a‖^2)^3))
      simp only [show (2 : ENNReal) = ENNReal.ofReal (2 : ℝ) by norm_num]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    exact heq.le.trans ((setLIntegral_mono' measurableSet_ball hsection).trans_eq hlast)
  calc
    _ ≤ _ := hbridge
    _ ≤ 2 * ENNReal.ofReal (K * M * lambda ^ (-9 / 4 : ℝ) * mu ^ (-3 / 4 : ℝ)) :=
      mul_le_mul_right hk 2
    _ = _ := by
      rw [show (2 : ENNReal) = ENNReal.ofReal (2 : ℝ) by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring

end HFM.Static

end replay_24

section replay_25
-- MODULE HFM.P01MomentExtraDefs

end replay_25

section replay_26
-- MODULE P01DensityFourth

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal
namespace HFM.Static

private theorem packing_density_fourth :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : E → ℝ) (F : ℝ) (n u : E),
      BoundedMomentum g F → e g < ⊤ → ‖n‖ = 1 → dot u n = 0 → ‖u‖ < 1 →
      ρ g ^ 4 ≤ nn C * nn F * e g ^ (9 / 4 : ℝ) * V g n u ^ (3 / 4 : ℝ) := by
  obtain ⟨C₀, hC₀, hvolume⟩ := momentumSublevel_volume_uniform
  have hopt (r E₀ V₀ F₀ : ℝ) (hr : 0 < r) (hE : 0 < E₀) (hV : 0 < V₀)
      (hF : 0 ≤ F₀)
      (hsplit : ∀ l m : ℝ, 0 < l → 0 < m →
        r ≤ l * E₀ + m * V₀ + F₀ * C₀ * l ^ (-9/4 : ℝ) * m ^ (-3/4 : ℝ)) :
      r ^ 4 ≤ (128 * C₀) * F₀ * E₀ ^ (9/4 : ℝ) * V₀ ^ (3/4 : ℝ) := by
    let l := r / (4 * E₀)
    let m := r / (4 * V₀)
    have hl : 0 < l := by dsimp [l]; positivity
    have hm : 0 < m := by dsimp [m]; positivity
    have hs := hsplit l m hl hm
    have hle : l * E₀ = r / 4 := by dsimp [l]; field_simp
    have hmv : m * V₀ = r / 4 := by dsimp [m]; field_simp
    have hscale : l ^ (-9/4 : ℝ) * m ^ (-3/4 : ℝ) =
        64 * E₀ ^ (9/4 : ℝ) * V₀ ^ (3/4 : ℝ) / r ^ 3 := by
      dsimp [l, m]
      rw [show (-9/4 : ℝ) = -(9/4 : ℝ) by ring,
        show (-3/4 : ℝ) = -(3/4 : ℝ) by ring,
        Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
        Real.div_rpow hr.le (by positivity), Real.div_rpow hr.le (by positivity),
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hE.le,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hV.le]
      have hrscale : r ^ (9/4 : ℝ) * r ^ (3/4 : ℝ) = r ^ 3 := by
        rw [← Real.rpow_add hr]; norm_num
      have hfour : (4 : ℝ) ^ (9/4 : ℝ) * 4 ^ (3/4 : ℝ) = 64 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]; norm_num
      calc
        _ = ((4 : ℝ) ^ (9/4 : ℝ) * 4 ^ (3/4 : ℝ)) * E₀ ^ (9/4 : ℝ) * V₀ ^ (3/4 : ℝ) /
            (r ^ (9/4 : ℝ) * r ^ (3/4 : ℝ)) := by field_simp
        _ = _ := by rw [hrscale, hfour]
    rw [hle, hmv] at hs
    have hscaled : r / 2 ≤ F₀ * C₀ * (64 * E₀ ^ (9/4 : ℝ) * V₀ ^ (3/4 : ℝ) / r ^ 3) := by
      rw [← hscale]
      nlinarith only [hs]
    have hmul := (le_div_iff₀ (pow_pos hr 3)).mp (show r / 2 ≤
        (F₀ * C₀ * (64 * E₀ ^ (9/4 : ℝ) * V₀ ^ (3/4 : ℝ))) / r ^ 3 by
      simpa only [mul_div_assoc] using hscaled)
    nlinarith only [hmul]
  refine ⟨128 * C₀, by positivity, ?_⟩
  intro g F n u hg he hn hperp hu
  have hF : 0 ≤ F := (hg.nonneg 0).trans (hg.bound 0)
  have hgamma : Measurable γ := by unfold γ HFM.gamma HFM.bracket; fun_prop
  have hvel : Measurable v := by unfold v HFM.velocity HFM.gamma HFM.bracket; fun_prop
  have hw : Measurable (fun p : E => ‖proj n (v p) - u‖ ^ 2) := by
    unfold proj dot
    fun_prop
  have hsplit (l m : ℝ) (hl : 0 < l) (hm : 0 < m) :
      ρ g ≤ nn l * e g + nn m * V g n u + nn F *
        ENNReal.ofReal (C₀ * l ^ (-9/4 : ℝ) * m ^ (-3/4 : ℝ)) := by
    obtain ⟨hS, hvol⟩ := hvolume n u hn hperp hu l m hl hm
    let S := momentumSublevel n u l m
    let A : E → ENNReal := fun p => nn l * nn (γ p * g p)
    let B : E → ENNReal := fun p => nn m * nn (γ p * ‖proj n (v p) - u‖^2 * g p)
    let D : E → ENNReal := fun p => nn F * S.indicator (fun _ => (1 : ENNReal)) p
    have hA : AEMeasurable A volume := by
      apply AEMeasurable.const_mul
      exact ENNReal.measurable_ofReal.comp_aemeasurable (hgamma.aemeasurable.mul hg.measurable)
    have hB : AEMeasurable B volume := by
      apply AEMeasurable.const_mul
      exact ENNReal.measurable_ofReal.comp_aemeasurable
        ((hgamma.mul hw).aemeasurable.mul hg.measurable)
    have hp (p : E) : nn (g p) ≤ A p + B p + D p := by
      by_cases hs : p ∈ S
      · have hd : D p = nn F := by simp [D, hs]
        rw [hd]
        exact (ENNReal.ofReal_le_ofReal (hg.bound p)).trans (le_add_left le_rfl)
      · have hexc : 1 ≤ γ p * (l + m * ‖proj n (v p) - u‖^2) := by
          exact le_of_lt (lt_of_not_ge hs)
        have hbound := mul_le_mul_of_nonneg_right hexc (hg.nonneg p)
        have hra : 0 ≤ l * (γ p * g p) := by
          have hgp := hg.nonneg p
          have : 0 ≤ γ p := by unfold γ HFM.gamma HFM.bracket; positivity
          positivity
        have hrb : 0 ≤ m * (γ p * ‖proj n (v p) - u‖^2 * g p) := by
          have hgp := hg.nonneg p
          have : 0 ≤ γ p := by unfold γ HFM.gamma HFM.bracket; positivity
          positivity
        have hab : nn (g p) ≤ A p + B p := by
          change ENNReal.ofReal (g p) ≤ _
          dsimp [A, B, nn]
          rw [← ENNReal.ofReal_mul hl.le, ← ENNReal.ofReal_mul hm.le,
            ← ENNReal.ofReal_add hra hrb]
          apply ENNReal.ofReal_le_ofReal
          nlinarith only [hbound]
        exact hab.trans (le_add_right le_rfl)
    have hi := lintegral_mono (μ := volume) hp
    change (∫⁻ p, nn (g p)) ≤ _ at hi
    have hadd : (∫⁻ p, A p+B p+D p) = (∫⁻ p, A p+B p) + ∫⁻ p, D p := by
      simpa only [Pi.add_apply] using lintegral_add_left' (hA.add hB) D
    rw [hadd, lintegral_add_left' hA B,
      lintegral_const_mul'' _ (by exact ENNReal.measurable_ofReal.comp_aemeasurable (hgamma.aemeasurable.mul hg.measurable)),
      lintegral_const_mul'' _ (by exact ENNReal.measurable_ofReal.comp_aemeasurable ((hgamma.mul hw).aemeasurable.mul hg.measurable))] at hi
    have hd : (∫⁻ p, D p) = nn F * volume S := by
      dsimp [D]
      rw [lintegral_const_mul _ (measurable_const.indicator hS), lintegral_indicator hS]
      simp only [lintegral_one, Measure.restrict_apply_univ]
      rfl
    rw [hd] at hi
    have hi' : ρ g ≤ nn l * e g + nn m * V g n u + nn F * volume S := by
      simpa only [ρ, e, V, mom, one_mul] using hi
    exact hi'.trans (add_le_add le_rfl (mul_le_mul_right hvol (nn F)))
  have hgamma1 (p : E) : 1 ≤ γ p := by
    unfold γ HFM.gamma HFM.bracket
    have hs := Real.sq_sqrt (show 0 ≤ 1+‖p‖^2 by positivity)
    have hp := Real.sqrt_nonneg (1+‖p‖^2)
    nlinarith [sq_nonneg ‖p‖]
  have hrle : ρ g ≤ e g := by
    apply lintegral_mono
    intro p
    apply ENNReal.ofReal_le_ofReal
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hgamma1 p) (hg.nonneg p)
  have hw9 (p : E) : ‖proj n (v p) - u‖ ^ 2 ≤ 9 := by
    have hv : ‖v p‖ ≤ 1 := by
      simpa only [v, γ, HFM.velocity, HFM.gamma, HFM.bracket] using
        HFM.Static.velocity_norm_le p
    have hd : |dot (v p) n| ≤ 1 := by
      calc
        _ ≤ ‖v p‖ * ‖n‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 := by rw [hn, mul_one]; exact hv
    have hp : ‖proj n (v p)‖ ≤ 2 := by
      calc
        _ ≤ ‖v p‖ + ‖dot (v p) n • n‖ := norm_sub_le _ _
        _ ≤ 2 := by rw [norm_smul, Real.norm_eq_abs, hn, mul_one]; linarith
    have hw' : ‖proj n (v p) - u‖ ≤ 3 := (norm_sub_le _ _).trans (by linarith)
    nlinarith [norm_nonneg (proj n (v p) - u)]
  have hVle : V g n u ≤ nn 9 * e g := by
    calc
      _ ≤ ∫⁻ p, nn 9 * nn (γ p * g p) := by
        apply lintegral_mono
        intro p
        change nn (γ p * ‖proj n (v p) - u‖^2 * g p) ≤ nn 9 * nn (γ p * g p)
        unfold nn
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9)]
        apply ENNReal.ofReal_le_ofReal
        have hgg : 0 ≤ γ p * g p := mul_nonneg (by linarith [hgamma1 p]) (hg.nonneg p)
        nlinarith only [mul_le_mul_of_nonneg_right (hw9 p) hgg]
      _ = _ := lintegral_const_mul'' _
        (ENNReal.measurable_ofReal.comp_aemeasurable (hgamma.aemeasurable.mul hg.measurable))
  have hfinite : ρ g < ⊤ ∧ V g n u < ⊤ := by
    refine ⟨hrle.trans_lt he, hVle.trans_lt ?_⟩
    exact ENNReal.mul_lt_top (by unfold nn; finiteness) he
  have hrne := hfinite.1.ne
  have hVne := hfinite.2.ne
  have hene := he.ne
  by_cases hz : ρ g = 0
  · simp [hz]
  have hVpos : V g n u ≠ 0 := by
    intro hVz
    have hwmeas : AEMeasurable (fun p : E => nn (γ p * ‖proj n (v p) - u‖^2 * g p)) volume :=
      ENNReal.measurable_ofReal.comp_aemeasurable ((hgamma.mul hw).aemeasurable.mul hg.measurable)
    have haz := (lintegral_eq_zero_iff' hwmeas).mp hVz
    have hnull : (volume : Measure E) {p | proj n (v p) = u} = 0 := by
      simpa only [proj, dot, v, γ, HFM.P01ProjectedChart.projection,
        HFM.velocity, HFM.gamma, HFM.bracket] using
        HFM.P01ProjectedChart.projected_velocity_fiber_null n u hn hperp hu
    have han := measure_eq_zero_iff_ae_notMem.mp hnull
    have hgz : g =ᵐ[volume] (fun _ => (0 : ℝ)) := by
      filter_upwards [haz, han] with p hp hpn
      have hwpos : 0 < ‖proj n (v p) - u‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpn))
      have hgampos : 0 < γ p := lt_of_lt_of_le zero_lt_one (hgamma1 p)
      have hprodle : γ p * ‖proj n (v p) - u‖^2 * g p ≤ 0 := ENNReal.ofReal_eq_zero.mp hp
      have hprodz : γ p * ‖proj n (v p) - u‖^2 * g p = 0 :=
        le_antisymm hprodle (mul_nonneg (mul_nonneg hgampos.le hwpos.le) (hg.nonneg p))
      exact (mul_eq_zero.mp hprodz).resolve_left (mul_pos hgampos hwpos).ne'
    apply hz
    unfold ρ mom
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hgz] with p hp
    simp only [hp, mul_zero, nn, ENNReal.ofReal_zero, Pi.zero_apply]
  have hpositive : 0 < (ρ g).toReal ∧ 0 < (e g).toReal ∧ 0 < (V g n u).toReal := by
    refine ⟨ENNReal.toReal_pos hz hrne, ENNReal.toReal_pos ?_ hene, ENNReal.toReal_pos hVpos hVne⟩
    exact ne_of_gt ((pos_iff_ne_zero.mpr hz).trans_le hrle)
  have hreal := hopt (ρ g).toReal (e g).toReal (V g n u).toReal F
    hpositive.1 hpositive.2.1 hpositive.2.2 hF (by
      intro l m hl hm
      have ht : nn l * e g + nn m * V g n u + nn F *
          ENNReal.ofReal (C₀ * l ^ (-9/4 : ℝ) * m ^ (-3/4 : ℝ)) ≠ ⊤ := by
        dsimp [nn]
        finiteness
      have hle := ENNReal.toReal_mono ht (hsplit l m hl hm)
      rw [ENNReal.toReal_add (by dsimp [nn]; finiteness) (by dsimp [nn]; finiteness),
        ENNReal.toReal_add (by dsimp [nn]; finiteness) (by dsimp [nn]; finiteness)] at hle
      simp only [ENNReal.toReal_mul, nn, ENNReal.toReal_ofReal hl.le,
        ENNReal.toReal_ofReal hm.le, ENNReal.toReal_ofReal hF,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ C₀ * l ^ (-9/4 : ℝ) * m ^ (-3/4 : ℝ))] at hle
      convert hle using 1; ring)
  apply (ENNReal.toReal_le_toReal (by dsimp [nn]; finiteness) (by dsimp [nn]; finiteness)).mp
  simpa only [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_rpow, nn,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 128 * C₀), ENNReal.toReal_ofReal hF] using hreal

end HFM.Static

end replay_26

section replay_27
-- MODULE HFM.P01DyadicTwoZero

open MeasureTheory
namespace HFM.P01DyadicKernel









private theorem growth_two_kernel_zero :
    ∃ K : ℝ, 0 < K ∧ ∀ (m : Measure Plane), IsFiniteMeasure m →
      ∀ (u : Plane) (M : ℝ), 0 ≤ M → BallGrowth m u M 2 →
      ∀ (lambda mu : ℝ), 0 < lambda → 0 < mu →
      (∫⁻ z : Plane, rationalKernel u lambda mu 0 z ∂m) ≤
        ENNReal.ofReal (K * M * lambda ^ (-2 : ℝ) * mu ^ (-1 : ℝ)) := by
  refine ⟨8, by norm_num, ?_⟩
  intro m hm u M hM hg lambda mu hl hmup
  let a : ℝ := Real.sqrt (lambda / mu)
  have ha : 0 < a := Real.sqrt_pos.2 (div_pos hl hmup)
  have ha2 : mu * a ^ 2 = lambda := by
    dsimp [a]
    rw [Real.sq_sqrt (le_of_lt (div_pos hl hmup))]
    field_simp
  let f := rationalKernel u lambda mu 0
  let S : ℕ → Set Plane := fun n =>
    Metric.ball u (2 ^ (n + 1) * a) \ Metric.ball u (2 ^ n * a)
  have hcover : Metric.ball u a ∪ ⋃ n, S n = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    by_cases hz : z ∈ Metric.ball u a
    · exact Or.inl hz
    · right
      have hz' : a ≤ ‖z - u‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ((le_div_iff₀ ha).2 (by simpa using hz')) (by norm_num : (1 : ℝ) < 2)
      apply Set.mem_iUnion.2
      refine ⟨n, ?_, ?_⟩
      · simpa [Metric.mem_ball, dist_eq_norm] using (div_lt_iff₀ ha).1 hn'
      · simpa [Metric.mem_ball, dist_eq_norm] using (not_lt.2 ((le_div_iff₀ ha).1 hn))
  have hlocal (s : Set Plane) (c : ℝ) (hc : 0 ≤ c)
      (hs : MeasurableSet s) (hbound : ∀ z ∈ s, f z ≤ ENNReal.ofReal c) :
      (∫⁻ z in s, f z ∂m) ≤ ENNReal.ofReal c * m s := by
    calc
      _ ≤ ∫⁻ _ in s, ENNReal.ofReal c ∂m :=
        setLIntegral_mono' hs hbound
      _ = _ := by simp
  have hinner : (∫⁻ z in Metric.ball u a, f z ∂m) ≤
      ENNReal.ofReal (M * a ^ 2 / lambda ^ 3) := by
    have hpoint (z : Plane) : f z ≤ ENNReal.ofReal (1 / lambda ^ 3) := by
      apply ENNReal.ofReal_le_ofReal
      simp only [pow_zero]
      apply one_div_le_one_div_of_le (pow_pos hl 3)
      exact pow_le_pow_left₀ hl.le (le_add_of_nonneg_right (by positivity)) 3
    calc
      _ ≤ ENNReal.ofReal (1 / lambda ^ 3) * m (Metric.ball u a) :=
        hlocal _ _ (by positivity) measurableSet_ball (fun z _ => hpoint z)
      _ ≤ ENNReal.ofReal (1 / lambda ^ 3) * ENNReal.ofReal (M * a ^ 2) :=
        mul_le_mul_right (by simpa [Real.rpow_two] using hg a ha) _
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have houter (n : ℕ) : (∫⁻ z in S n, f z ∂m) ≤
      ENNReal.ofReal (4 * M * a ^ 2 / lambda ^ 3 * (1 / 4 : ℝ) ^ n) := by
    have hp : 0 < (2 : ℝ) ^ n := by positivity
    have hp1 : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hs : MeasurableSet (S n) := measurableSet_ball.diff measurableSet_ball
    have hpoint (z : Plane) (hz : z ∈ S n) :
        f z ≤ ENNReal.ofReal (1 / (lambda ^ 3 * (2 ^ n) ^ 4)) := by
      have hr : 2 ^ n * a ≤ ‖z - u‖ := by
        simpa [S, Metric.mem_ball, dist_eq_norm] using (not_lt.1 hz.2)
      apply ENNReal.ofReal_le_ofReal
      simp only [pow_zero]
      apply one_div_le_one_div_of_le (by positivity)
      have hnorm := norm_nonneg (z - u)
      have hsq : (2 ^ n * a) ^ 2 ≤ ‖z - u‖ ^ 2 := pow_le_pow_left₀ (by positivity) hr 2
      have hd : lambda * (2 ^ n) ^ 2 ≤ lambda + mu * ‖z - u‖ ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hsq hmup.le]
      have hd' : 0 ≤ lambda + mu * ‖z - u‖ ^ 2 := by positivity
      have hh := pow_le_pow_left₀ (by positivity : 0 ≤ lambda * (2 ^ n) ^ 2) hd 3
      have hp4 : ((2 : ℝ) ^ n) ^ 4 ≤ (2 ^ n) ^ 6 := pow_le_pow_right₀ hp1 (by omega)
      nlinarith [mul_le_mul_of_nonneg_left hp4 (le_of_lt (pow_pos hl 3))]
    have hg' : m (S n) ≤ ENNReal.ofReal (M * a ^ 2 * (2 ^ (n + 1) : ℝ) ^ 2) := by
      calc
        _ ≤ m (Metric.ball u (2 ^ (n + 1) * a)) := measure_mono Set.sdiff_subset
        _ ≤ ENNReal.ofReal (M * (2 ^ (n + 1) * a) ^ 2) := by
          simpa only [Real.rpow_two] using hg (2 ^ (n + 1) * a) (by positivity)
        _ = _ := by congr 1; ring
    calc
      _ ≤ ENNReal.ofReal (1 / (lambda ^ 3 * (2 ^ n) ^ 4)) * m (S n) :=
        hlocal _ _ (by positivity) hs hpoint
      _ ≤ ENNReal.ofReal (1 / (lambda ^ 3 * (2 ^ n) ^ 4)) *
          ENNReal.ofReal (M * a ^ 2 * (2 ^ (n + 1) : ℝ) ^ 2) :=
        mul_le_mul_right hg' _
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hid : (1 / 4 : ℝ) ^ n = 1 / ((2 : ℝ) ^ n) ^ 2 := by
          rw [div_pow, one_pow, ← pow_mul, mul_comm n 2, pow_mul]
          norm_num
        rw [hid, pow_succ]
        field_simp
        ring
  have hsum : (∑' n : ℕ, ENNReal.ofReal
      (4 * M * a ^ 2 / lambda ^ 3 * (1 / 4 : ℝ) ^ n)) =
      ENNReal.ofReal ((4 * M * a ^ 2 / lambda ^ 3) * (4 / 3)) := by
    have hg0 : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
      summable_geometric_of_abs_lt_one (by norm_num)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hg0.mul_left _),
      tsum_mul_left, tsum_geometric_of_abs_lt_one (by norm_num : |(1 / 4 : ℝ)| < 1)]
    norm_num
  have hscale : a ^ 2 / lambda ^ 3 =
      lambda ^ (-2 : ℝ) * mu ^ (-1 : ℝ) := by
    rw [Real.rpow_neg hl.le, Real.rpow_two, Real.rpow_neg_one]
    field_simp
    nlinarith [ha2]
  calc
    _ = ∫⁻ z in Metric.ball u a ∪ ⋃ n, S n, f z ∂m := by rw [hcover, Measure.restrict_univ]
    _ ≤ (∫⁻ z in Metric.ball u a, f z ∂m) + ∫⁻ z in ⋃ n, S n, f z ∂m := lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (M * a ^ 2 / lambda ^ 3) +
        ∑' n : ℕ, ENNReal.ofReal (4 * M * a ^ 2 / lambda ^ 3 * (1 / 4 : ℝ) ^ n) :=
      add_le_add hinner ((lintegral_iUnion_le S f).trans (ENNReal.tsum_le_tsum houter))
    _ ≤ _ := by
      rw [hsum, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hh : M * a ^ 2 / lambda ^ 3 = M * (lambda ^ (-2 : ℝ) * mu ^ (-1 : ℝ)) := by rw [← hscale]; ring
      rw [show (4 * M * a ^ 2 / lambda ^ 3) = 4 * (M * a ^ 2 / lambda ^ 3) by ring, hh]
      calc
        _ = (19 / 3 : ℝ) * (M * (lambda ^ (-2 : ℝ) * mu ^ (-1 : ℝ))) := by ring
        _ ≤ 8 * (M * (lambda ^ (-2 : ℝ) * mu ^ (-1 : ℝ))) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = _ := by ring


end HFM.P01DyadicKernel

end replay_27

section replay_28
-- MODULE HFM.P01SensitiveGap
namespace HFM.P01Disk

private theorem sensitive_small_disk_gap (u : Plane) (hu : ‖u‖ < 1) (r : ℝ)
    (hr : 0 < r) (hrsmall : r ≤ (1 - ‖u‖ ^ 2) / 8) :
    0 < 1 - ‖u‖ ^ 2 ∧ ∀ z ∈ Metric.ball u r,
      (1 - ‖u‖ ^ 2) / 2 ≤ 1 - ‖z‖ ^ 2 := by
  have hu0 := norm_nonneg u
  have hgap : 0 < 1 - ‖u‖^2 := by nlinarith
  refine ⟨hgap, ?_⟩
  intro z hz
  have hd : ‖z-u‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have ht := norm_sub_norm_le z u
  have hz0 := norm_nonneg z
  have hsum : ‖z‖ ≤ ‖u‖ + r := by linarith
  have hrs : r ≤ 1 := by nlinarith [sq_nonneg ‖u‖]
  have hrr : r^2 ≤ r := by nlinarith
  have hur : ‖u‖ * r ≤ r := by nlinarith
  have hsq : ‖z‖^2 ≤ (‖u‖+r)^2 := by nlinarith
  nlinarith
end HFM.P01Disk

end replay_28

section replay_29
-- MODULE P01SensitiveDiskGrowth

open MeasureTheory
namespace HFM.P01Disk

private theorem sensitive_disk_growth : ∃ C : ℝ, 0 < C ∧ ∀ u : Plane, ‖u‖ < 1 →
    ∀ r : ℝ, 0 < r →
      kappa (Metric.ball u r) ≤
        ENNReal.ofReal (C * r ^ 2 / Real.sqrt (1 - ‖u‖ ^ 2)) := by
  obtain ⟨C₀, hC₀, hgrowth⟩ := uniform_disk_growth
  let C : ℝ := 2 * Real.pi + 3 * C₀ + 1
  have hCs : 2 * Real.pi ≤ C := by dsimp [C]; linarith
  have hCl : 3 * C₀ ≤ C := by dsimp [C]; linarith [Real.pi_pos]
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro u hu r hr
  let δ : ℝ := 1 - ‖u‖ ^ 2
  have hδ : 0 < δ := by dsimp [δ]; nlinarith [norm_nonneg u]
  have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  change kappa (Metric.ball u r) ≤ ENNReal.ofReal (C * r ^ 2 / Real.sqrt δ)
  by_cases hsmall : r ≤ δ / 8
  · have hgap := (sensitive_small_disk_gap u hu r hr hsmall).2
    have hden (z : Plane) (hz : z ∈ Metric.ball u r ∩ unitDisk) :
        diskDensity z ≤ 2 / Real.sqrt δ := by
      have hzg : δ / 2 ≤ 1 - ‖z‖ ^ 2 := hgap z hz.1
      have hzpos : 0 < 1 - ‖z‖ ^ 2 := by linarith
      have hspos := Real.sqrt_pos.2 hzpos
      dsimp only [diskDensity]
      rw [inv_eq_one_div]
      apply (div_le_div_iff₀ hspos hsδ).2
      nlinarith [Real.sq_sqrt hzpos.le, Real.sq_sqrt hδ.le]
    have heq : kappa (Metric.ball u r) =
        ∫⁻ z in Metric.ball u r ∩ unitDisk, ENNReal.ofReal (diskDensity z) := by
      rw [kappa, withDensity_apply _ measurableSet_ball,
        Measure.restrict_restrict measurableSet_ball]
    have hlocal : kappa (Metric.ball u r) ≤
        ENNReal.ofReal ((2 * Real.pi) * r ^ 2 / Real.sqrt δ) := by
      rw [heq]
      calc
        _ ≤ ∫⁻ _z in Metric.ball u r ∩ unitDisk, ENNReal.ofReal (2 / Real.sqrt δ) := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (measurableSet_ball.inter (by exact measurableSet_ball))] with z hz
          exact ENNReal.ofReal_le_ofReal (hden z hz)
        _ = ENNReal.ofReal (2 / Real.sqrt δ) * volume (Metric.ball u r ∩ unitDisk) := by
          simp only [lintegral_const, Measure.restrict_apply_univ]
        _ ≤ ENNReal.ofReal (2 / Real.sqrt δ) * volume (Metric.ball u r) :=
          mul_le_mul_right (measure_mono Set.inter_subset_left) _
        _ = _ := by
          rw [EuclideanSpace.volume_ball_fin_two,
            ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (sq_nonneg r),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
    apply hlocal.trans
    apply ENNReal.ofReal_le_ofReal
    simpa only [mul_div_assoc] using
      mul_le_mul_of_nonneg_right hCs (div_nonneg (sq_nonneg r) hsδ.le)
  · have hlarge : δ < 8 * r := by linarith
    have hs : Real.sqrt δ ≤ 3 * Real.sqrt r := by
      nlinarith [Real.sq_sqrt hδ.le, Real.sq_sqrt hr.le, Real.sqrt_nonneg δ, Real.sqrt_nonneg r]
    have hp : r ^ (3 / 2 : ℝ) = r * Real.sqrt r := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add hr, Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hrad : r ^ (3 / 2 : ℝ) * Real.sqrt δ ≤ 3 * r ^ 2 := by
      rw [hp]
      calc
        _ ≤ (r * Real.sqrt r) * (3 * Real.sqrt r) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
        _ = 3 * r * (Real.sqrt r) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hr.le]; ring
    have hbound : C₀ * r ^ (3 / 2 : ℝ) ≤ 3 * C₀ * r ^ 2 / Real.sqrt δ := by
      apply (le_div_iff₀ hsδ).2
      calc
        _ = C₀ * (r ^ (3 / 2 : ℝ) * Real.sqrt δ) := by ring
        _ ≤ C₀ * (3 * r ^ 2) := mul_le_mul_of_nonneg_left hrad hC₀.le
        _ = _ := by ring
    apply (hgrowth u r hr).trans
    apply ENNReal.ofReal_le_ofReal
    apply hbound.trans
    simpa only [mul_div_assoc] using
      mul_le_mul_of_nonneg_right hCl (div_nonneg (sq_nonneg r) hsδ.le)

end HFM.P01Disk

end replay_29

section replay_30
-- MODULE P01MomentumSensitive

open MeasureTheory
namespace HFM.Static

/- The actual projected relativistic velocity defect varpi from §3.1 is imported unchanged. -/

/- Exact momentum energy sublevel, with the source's closed inequality, is imported unchanged. -/

private theorem momentumSublevel_volume_sensitive :
    ∃ C : ℝ, 0 < C ∧ ∀ (n u : E),
      ‖n‖ = 1 → dot u n = 0 → ‖u‖ < 1 →
      ∀ (lambda mu : ℝ), 0 < lambda → 0 < mu →
      (volume : Measure E) (momentumSublevel n u lambda mu) ≤
        ENNReal.ofReal (C * lambda ^ (-2 : ℝ) * mu ^ (-1 : ℝ) /
          Real.sqrt (1 - ‖u‖ ^ 2)) := by
  obtain ⟨Cd, hCd, hdisk⟩ := HFM.P01Disk.sensitive_disk_growth
  obtain ⟨K, hK, hkernel⟩ := HFM.P01DyadicKernel.growth_two_kernel_zero
  refine ⟨2 * K * Cd, by positivity, ?_⟩
  intro n u hn hun hu lambda mu hl hm
  have : IsFiniteMeasure HFM.P01Disk.kappa :=
    ⟨by rw [HFM.P01Disk.kappa_total_mass]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨b, hb⟩ := HFM.P01ProjectedChart.exists_frame n hn
  obtain ⟨w, ⟨hw, hwn⟩, _⟩ := (HFM.P01ProjectedChart.frame_coordinates b).2.2.2.2 u
    (by simpa [hb, dot] using hun)
  let A : HFM.P01ProjectedChart.DiskSpace → ℝ := fun z => lambda + mu * ‖z - w‖ ^ 2
  have hA (z) : 0 < A z := by dsimp [A]; positivity
  let S := momentumSublevel n u lambda mu
  have hS : MeasurableSet S := by
    apply (isClosed_le ?_ continuous_const).measurableSet
    dsimp [S, momentumSublevel, projectedDefect, proj, dot, v, γ, HFM.gamma, HFM.bracket, HFM.velocity]
    fun_prop (disch := intro p; positivity)
  have hsplit := HFM.P01ProjectedChart.split_coordinates_volume b
  have hcoords (s : ℝ) (z : HFM.P01ProjectedChart.DiskSpace) :
      (b.repr (HFM.P01ProjectedChart.splitToSpace b (s,z))) 0 = s ∧
      HFM.P01ProjectedChart.transverseCoordinates
        (b.repr (HFM.P01ProjectedChart.splitToSpace b (s,z))) = z :=
    ⟨congrArg Prod.fst (hsplit.1 (s,z)), congrArg Prod.snd (hsplit.1 (s,z))⟩
  have hid (s : ℝ) (z : HFM.P01ProjectedChart.DiskSpace) (hz : z ∈ HFM.P01Disk.unitDisk) :
      γ (HFM.P01ProjectedChart.chart b (HFM.P01ProjectedChart.splitToSpace b (s,z))) =
        Real.sqrt (1+s^2) / Real.sqrt (1-‖z‖^2) ∧
      projectedDefect n u (HFM.P01ProjectedChart.chart b (HFM.P01ProjectedChart.splitToSpace b (s,z))) = ‖z-w‖ := by
    have hq : HFM.P01ProjectedChart.splitToSpace b (s,z) ∈ HFM.P01ProjectedChart.chartDomain b := by
      change ‖HFM.P01ProjectedChart.transverseCoordinates (b.repr _)‖ < 1
      rw [(hcoords s z).2]
      simpa [HFM.P01Disk.unitDisk, Metric.mem_ball, dist_zero_right] using hz
    have hi := (HFM.P01ProjectedChart.chart_relativistic_identities b).1 _ hq
    rw [(hcoords s z).1, (hcoords s z).2] at hi
    constructor
    · simpa [γ, HFM.gamma, HFM.bracket, HFM.P01ProjectedChart.chartScale] using hi.1
    · have hv : proj n (v (HFM.P01ProjectedChart.chart b (HFM.P01ProjectedChart.splitToSpace b (s,z)))) =
          HFM.P01ProjectedChart.transverse b z := by
        simpa [hb, proj, dot, v, γ, HFM.P01ProjectedChart.projection,
          HFM.velocity, HFM.gamma, HFM.bracket] using hi.2
      dsimp [projectedDefect]
      rw [hv, ← hw, ← dist_eq_norm, ← dist_eq_norm]
      exact (HFM.P01ProjectedChart.frame_coordinates b).1.dist_eq z w
  have hslice (s : ℝ) (z : HFM.P01ProjectedChart.DiskSpace) (hz : z ∈ HFM.P01Disk.unitDisk) :
      ENNReal.ofReal ((1+s^2)/(1-‖z‖^2)^2) *
        S.indicator (fun _ => (1 : ENNReal))
          (HFM.P01ProjectedChart.chart b (HFM.P01ProjectedChart.splitToSpace b (s,z))) =
      ENNReal.ofReal (HFM.P01ScalarSections.sublevelSection (1-‖z‖^2) (A z) s) := by
    have hz1 : ‖z‖ < 1 := by simpa [HFM.P01Disk.unitDisk, Metric.mem_ball, dist_zero_right] using hz
    have hd : 0 < 1-‖z‖^2 := by nlinarith [norm_nonneg z]
    have hsd := Real.sqrt_pos.2 hd
    have hi := hid s z hz
    have he : HFM.P01ProjectedChart.chart b (HFM.P01ProjectedChart.splitToSpace b (s,z)) ∈ S ↔
        Real.sqrt (1+s^2) * A z ≤ Real.sqrt (1-‖z‖^2) := by
      change γ _ * (lambda + mu * projectedDefect n u _ ^ 2) ≤ 1 ↔ _
      rw [hi.1, hi.2]
      change (Real.sqrt (1+s^2) / Real.sqrt (1-‖z‖^2)) * A z ≤ 1 ↔ _
      rw [div_mul_eq_mul_div, div_le_iff₀ hsd, one_mul]
    dsimp only [HFM.P01ScalarSections.sublevelSection]
    by_cases hc : Real.sqrt (1+s^2) * A z ≤ Real.sqrt (1-‖z‖^2)
    · rw [Set.indicator_of_mem (he.mpr hc), Set.indicator_of_mem (show s ∈ {t : ℝ | Real.sqrt (1+t^2) * A z ≤ Real.sqrt (1-‖z‖^2)} from hc), mul_one]
    · rw [Set.indicator_of_notMem (mt he.mp hc), Set.indicator_of_notMem (show s ∉ {t : ℝ | Real.sqrt (1+t^2) * A z ≤ Real.sqrt (1-‖z‖^2)} from hc), mul_zero, ENNReal.ofReal_zero]
  let f : ℝ → HFM.P01ProjectedChart.DiskSpace → ENNReal := fun s z =>
    ENNReal.ofReal (HFM.P01ScalarSections.sublevelSection (1-‖z‖^2) (A z) s)
  have hf : Measurable (Function.uncurry f) := by
    dsimp only [f, Function.uncurry, HFM.P01ScalarSections.sublevelSection]
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.indicator (by dsimp [A]; fun_prop)
    exact (isClosed_le (by dsimp [A]; fun_prop) (by fun_prop)).measurableSet
  have hvol : volume S = ∫⁻ z in HFM.P01Disk.unitDisk, ∫⁻ s : ℝ, f s z := by
    calc
      _ = ∫⁻ p : E, S.indicator (fun _ => (1 : ENNReal)) p := by
        rw [lintegral_indicator hS]; simp
      _ = _ := HFM.P01ProjectedChart.chart_lintegral_iterated b _ (measurable_const.indicator hS)
      _ = ∫⁻ s : ℝ, ∫⁻ z in HFM.P01Disk.unitDisk, f s z := by
        apply lintegral_congr
        intro s
        exact setLIntegral_congr_fun measurableSet_ball (fun z hz => hslice s z hz)
      _ = _ := lintegral_lintegral_swap hf.aemeasurable
  have hsection (z : HFM.P01ProjectedChart.DiskSpace) (hz : z ∈ HFM.P01Disk.unitDisk) :
      (∫⁻ s : ℝ, f s z) ≤ ENNReal.ofReal (2 / (Real.sqrt (1-‖z‖^2) * A z ^ 3)) := by
    have hz1 : ‖z‖ < 1 := by simpa [HFM.P01Disk.unitDisk, Metric.mem_ball, dist_zero_right] using hz
    have hd : 0 < 1-‖z‖^2 := by nlinarith [norm_nonneg z]
    obtain ⟨hi, hb⟩ := HFM.P01ScalarSections.sublevelSection_integrable_bound (1-‖z‖^2) (A z) hd (hA z)
    have hn (s : ℝ) : 0 ≤ HFM.P01ScalarSections.sublevelSection (1-‖z‖^2) (A z) s := by
      apply Set.indicator_nonneg
      intro _ _
      positivity
    dsimp only [f]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)]
    exact ENNReal.ofReal_le_ofReal hb
  let j := HFM.P01DyadicKernel.rationalKernel w lambda mu 0
  have hj : Measurable j := by unfold j HFM.P01DyadicKernel.rationalKernel; fun_prop
  have hweight : (∫⁻ z in HFM.P01Disk.unitDisk,
      ENNReal.ofReal (2 / (Real.sqrt (1-‖z‖^2) * A z ^ 3))) =
      2 * ∫⁻ z, j z ∂HFM.P01Disk.kappa := by
    have hk : (∫⁻ z, j z ∂HFM.P01Disk.kappa) =
        ∫⁻ z in HFM.P01Disk.unitDisk, ENNReal.ofReal (HFM.P01Disk.diskDensity z) * j z := by
      apply lintegral_withDensity_eq_lintegral_mul _ (by unfold HFM.P01Disk.diskDensity; fun_prop) hj
    have hdensity : Measurable (fun z : HFM.P01Disk.Plane => ENNReal.ofReal (HFM.P01Disk.diskDensity z)) := by
      unfold HFM.P01Disk.diskDensity
      fun_prop
    rw [hk, ← lintegral_const_mul' (2 : ENNReal)
      (fun z : HFM.P01Disk.Plane => ENNReal.ofReal (HFM.P01Disk.diskDensity z) * j z) (by norm_num)]
    apply lintegral_congr
    intro z
    conv_rhs => lhs; rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num]
    unfold j HFM.P01DyadicKernel.rationalKernel
    simp only [pow_zero]
    rw [← ENNReal.ofReal_mul (by unfold HFM.P01Disk.diskDensity; positivity), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    dsimp [HFM.P01Disk.diskDensity, A]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hdu : 0 < 1-‖w‖^2 := by rw [hwn]; nlinarith [norm_nonneg u]
  have hg : HFM.P01DyadicKernel.BallGrowth HFM.P01Disk.kappa w
      (Cd / Real.sqrt (1-‖w‖^2)) 2 := by
    intro r hr
    have hh := hdisk w (by simpa [hwn] using hu) r hr
    apply hh.trans_eq
    congr 1
    rw [Real.rpow_two]
    ring
  have hdy := hkernel HFM.P01Disk.kappa inferInstance w (Cd / Real.sqrt (1-‖w‖^2))
    (by positivity) hg lambda mu hl hm
  calc
    _ = volume S := rfl
    _ = _ := hvol
    _ ≤ ∫⁻ z in HFM.P01Disk.unitDisk, ENNReal.ofReal (2 / (Real.sqrt (1-‖z‖^2) * A z ^ 3)) :=
      setLIntegral_mono' measurableSet_ball hsection
    _ = _ := hweight
    _ ≤ 2 * ENNReal.ofReal (K * (Cd / Real.sqrt (1-‖w‖^2)) * lambda ^ (-2 : ℝ) * mu ^ (-1 : ℝ)) :=
      mul_le_mul_right hdy _
    _ = _ := by
      conv_lhs => lhs; rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num]
      rw [← ENNReal.ofReal_mul (by norm_num), hwn]
      congr 1
      ring



end HFM.Static

end replay_30

section replay_31
-- MODULE P01DensitySensitive
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal
namespace HFM.Static
private theorem packing_density_sensitive :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : E → ℝ) (F : ℝ) (n u : E),
      BoundedMomentum g F → e g < ⊤ → ‖n‖ = 1 → dot u n = 0 → ‖u‖ < 1 →
      ρ g ^ 4 * nn (Real.sqrt (1 - ‖u‖ ^ 2)) ≤ nn C * nn F * e g ^ 2 * V g n u := by
  obtain ⟨A, hA, hpack⟩ := momentumSublevel_volume_sensitive
  refine ⟨128 * A, by positivity, ?_⟩
  intro g F n u hg he hn hp hu
  have hF : 0 ≤ F := (hg.nonneg 0).trans (hg.bound 0)
  have hγ : ∀ p : E, 1 ≤ γ p := by
    intro p
    unfold γ HFM.gamma HFM.bracket
    exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith [sq_nonneg ‖p‖])
  have hrhoe : ρ g ≤ e g := by
    apply lintegral_mono
    intro p
    apply ENNReal.ofReal_le_ofReal
    dsimp
    nlinarith [hγ p, hg.nonneg p]
  have hnn : ∀ x : ℝ, nn x ≠ ⊤ := fun _ => ENNReal.ofReal_ne_top
  have het : e g ≠ ⊤ := he.ne
  have hrhot : ρ g ≠ ⊤ := ne_top_of_le_ne_top he.ne hrhoe
  have hsplit : ∀ (l m : ℝ), 0 < l → 0 < m →
      ρ g ≤ nn F * nn (A * l ^ (-2 : ℝ) * m ^ (-1 : ℝ) /
        Real.sqrt (1 - ‖u‖ ^ 2)) + nn l * e g + nn m * V g n u := by
    intro l m hl hm
    have hcont : Continuous (fun p : E => γ p * (l + m * projectedDefect n u p ^ 2)) := by
      dsimp [projectedDefect, proj, v, dot, γ, HFM.gamma, HFM.bracket, HFM.velocity]
      fun_prop (disch := intro p; positivity)
    have hs : MeasurableSet (momentumSublevel n u l m) :=
      measurableSet_le hcont.measurable measurable_const
    let b : E → ℝ≥0∞ := (momentumSublevel n u l m).indicator (fun _ => nn F)
    have hb : Measurable b := measurable_const.indicator hs
    have hc : AEMeasurable (fun p : E => nn l * nn (γ p * g p)) volume := by
      apply AEMeasurable.const_mul
      exact ENNReal.measurable_ofReal.comp_aemeasurable ((by unfold γ HFM.gamma HFM.bracket; fun_prop : Continuous γ).aemeasurable.mul hg.measurable)
    calc
      ρ g ≤ ∫⁻ p, (b p + nn l * nn (γ p * g p)) +
          nn m * nn ((γ p * ‖proj n (v p) - u‖ ^ 2) * g p) := by
        apply lintegral_mono
        intro p
        change nn (1 * g p) ≤ b p + nn l * nn (γ p * g p) + nn m * nn ((γ p * ‖proj n (v p) - u‖ ^ 2) * g p)
        dsimp only [nn]
        rw [← ENNReal.ofReal_mul hl.le, ← ENNReal.ofReal_mul hm.le]
        by_cases hmem : p ∈ momentumSublevel n u l m
        · have hbval : b p = nn F := Set.indicator_of_mem hmem _
          rw [hbval]
          exact (ENNReal.ofReal_le_ofReal (by simpa using hg.bound p)).trans
            (le_add_right (le_add_right le_rfl))
        · have hcost : 1 < γ p * (l + m * projectedDefect n u p ^ 2) := lt_of_not_ge hmem
          have hbval : b p = 0 := Set.indicator_of_notMem hmem _
          have hgp := hg.nonneg p
          have hγp : 0 ≤ γ p := (by norm_num : (0:ℝ) ≤ 1).trans (hγ p)
          rw [hbval, zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          dsimp [projectedDefect] at hcost
          nlinarith [mul_nonneg (sub_nonneg.mpr hcost.le) (hg.nonneg p)]
      _ = nn F * volume (momentumSublevel n u l m) + nn l * e g + nn m * V g n u := by
        rw [lintegral_add_left' (show AEMeasurable (fun p => b p + nn l * nn (γ p * g p)) volume from hb.aemeasurable.add hc), lintegral_add_left hb,
          lintegral_const_mul' (nn l) _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' (nn m) _ ENNReal.ofReal_ne_top]
        dsimp [b]
        rw [lintegral_indicator hs, setLIntegral_const]
        rfl
      _ ≤ _ := by
        gcongr
        exact hpack n u hn hp hu l m hl hm
  by_cases hrho : ρ g = 0
  · simp [hrho]
  have hρ : 0 < (ρ g).toReal := ENNReal.toReal_pos hrho hrhot
  by_cases hFzero : F = 0
  · have hgz : g = fun _ => 0 := funext fun p => le_antisymm (by simpa [hFzero] using hg.bound p) (hg.nonneg p)
    subst g
    simp [ρ, mom, nn]
  have hFpos : 0 < F := lt_of_le_of_ne hF (Ne.symm hFzero)
  have hezero : e g ≠ 0 := by intro h; exact hrho (le_zero_iff.mp (h ▸ hrhoe))
  by_cases hVtop : V g n u = ⊤
  · have hc0 : nn (128*A) * nn F * e g ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
        (ENNReal.ofReal_ne_zero_iff.mpr hFpos)) (pow_ne_zero _ hezero)
    rw [hVtop, ENNReal.mul_top hc0]
    exact le_top
  have hsqrt : 0 < Real.sqrt (1 - ‖u‖ ^ 2) := by
    apply Real.sqrt_pos.2
    nlinarith [norm_nonneg u]
  have hreal : ∀ l m : ℝ, 0 < l → 0 < m →
      (ρ g).toReal ≤ F * (A * l ^ (-2 : ℝ) * m ^ (-1 : ℝ) /
        Real.sqrt (1 - ‖u‖ ^ 2)) + l * (e g).toReal + m * (V g n u).toReal := by
    intro l m hl hm
    have hfin : nn F * nn (A * l ^ (-2 : ℝ) * m ^ (-1 : ℝ) /
        Real.sqrt (1 - ‖u‖ ^ 2)) + nn l * e g + nn m * V g n u ≠ ⊤ := by
      exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
        ⟨ENNReal.mul_ne_top (hnn F) (hnn _), ENNReal.mul_ne_top (hnn l) het⟩,
        ENNReal.mul_ne_top (hnn m) hVtop⟩
    have ht := ENNReal.toReal_mono hfin (hsplit l m hl hm)
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top (hnn F) (hnn _), ENNReal.mul_ne_top (hnn l) het⟩)
      (ENNReal.mul_ne_top (hnn m) hVtop),
      ENNReal.toReal_add (ENNReal.mul_ne_top (hnn F) (hnn _))
        (ENNReal.mul_ne_top (hnn l) het)] at ht
    simpa only [ENNReal.toReal_mul, nn, ENNReal.toReal_ofReal hF,
      ENNReal.toReal_ofReal hl.le, ENNReal.toReal_ofReal hm.le,
      ENNReal.toReal_ofReal (show 0 ≤ A * l ^ (-2 : ℝ) * m ^ (-1 : ℝ) /
        Real.sqrt (1 - ‖u‖ ^ 2) by positivity)] using ht
  have hopt : ∀ ε : ℝ, 0 < ε →
      (ρ g).toReal ^ 4 * Real.sqrt (1 - ‖u‖ ^ 2) ≤
        128 * A * F * ((e g).toReal + ε)^2 * ((V g n u).toReal + ε) := by
    intro ε hε
    let a := (e g).toReal + ε
    let b := (V g n u).toReal + ε
    let q := (ρ g).toReal
    have ha : 0 < a := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε
    have hb : 0 < b := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε
    have hq : 0 < q := hρ
    have ht := hreal (q/(4*a)) (q/(4*b)) (by positivity) (by positivity)
    have hta : q/(4*a) * (e g).toReal ≤ q/4 := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity : 0 < 4*a)).2
      dsimp [a]
      nlinarith
    have htb : q/(4*b) * (V g n u).toReal ≤ q/4 := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity : 0 < 4*b)).2
      dsimp [b]
      nlinarith
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      Real.rpow_two, Real.rpow_one] at ht
    have hmain : q / 2 ≤ F * (A * ((q / (4*a))^2)⁻¹ * (q/(4*b))⁻¹ /
        Real.sqrt (1 - ‖u‖ ^ 2)) := by linarith
    rw [← mul_div_assoc] at hmain
    have hclear := (le_div_iff₀ hsqrt).1 hmain
    have hid : F * (A * ((q/(4*a))^2)⁻¹ * (q/(4*b))⁻¹) =
        64*A*F*a^2*b/q^3 := by
      field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hq]
      ring
    rw [hid] at hclear
    have hclear2 := (le_div_iff₀ (pow_pos hq 3)).1 hclear
    dsimp [q, a, b] at *
    nlinarith
  have hfinal : (ρ g).toReal ^ 4 * Real.sqrt (1 - ‖u‖ ^ 2) ≤
      128*A*F*(e g).toReal^2*(V g n u).toReal := by
    have hc : Continuous (fun ε : ℝ => 128*A*F*((e g).toReal+ε)^2*((V g n u).toReal+ε)) := by fun_prop
    have ht := hc.continuousAt.tendsto.mono_left (show nhdsWithin (0:ℝ) (Set.Ioi 0) ≤ nhds 0 from inf_le_left)
    simp only [add_zero] at ht
    exact ge_of_tendsto ht (Filter.Eventually.mono self_mem_nhdsWithin fun ε hε => hopt ε hε)
  apply (ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top hrhot) (hnn _))
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (hnn _) (hnn _))
      (ENNReal.pow_ne_top het)) hVtop)).1
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, nn,
    ENNReal.toReal_ofReal hsqrt.le, ENNReal.toReal_ofReal hF,
    ENNReal.toReal_ofReal (show 0 ≤ 128*A by positivity)] using hfinal
end HFM.Static

end replay_31

section replay_32
-- MODULE HFM.P01PositivePartSection

open MeasureTheory
namespace HFM.P01ScalarSections

private def positivePartSection (delta a b : ℝ) (s : ℝ) : ℝ :=
  max (b - Real.sqrt (1 + s ^ 2) * a / Real.sqrt delta) 0 *
    (1 + s ^ 2) / delta ^ 2

private theorem positivePartSection_integrable_bound (delta a b : ℝ)
    (hdelta : 0 < delta) (ha : 0 < a) (hb : 0 ≤ b) :
    Integrable (positivePartSection delta a b) ∧
    (∫ s : ℝ, positivePartSection delta a b s) ≤
      2 * b ^ 4 / (Real.sqrt delta * a ^ 3) := by
  let R : ℝ := b * Real.sqrt delta / a
  let C : ℝ := b ^ 3 / (delta * a ^ 2)
  have hsqrt : 0 < Real.sqrt delta := Real.sqrt_pos.mpr hdelta
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hnonneg (u : ℝ) : 0 ≤ positivePartSection delta a b u := by
    unfold positivePartSection
    positivity
  have hbound (u : ℝ) : positivePartSection delta a b u ≤
      (Set.Icc (-R) R).indicator (fun _ : ℝ => C) u := by
    by_cases hu : b - Real.sqrt (1 + u ^ 2) * a / Real.sqrt delta ≤ 0
    · rw [positivePartSection, max_eq_right hu, zero_mul, zero_div]
      exact Set.indicator_nonneg (fun _ _ => hC) u
    · have hpos : 0 < b - Real.sqrt (1 + u ^ 2) * a / Real.sqrt delta := lt_of_not_ge hu
      have hcut : Real.sqrt (1 + u ^ 2) * a ≤ b * Real.sqrt delta :=
        ((div_lt_iff₀ hsqrt).mp (sub_pos.mp hpos)).le
      have habs : |u| ≤ Real.sqrt (1 + u ^ 2) := by
        calc
          |u| = Real.sqrt (u ^ 2) := (Real.sqrt_sq_eq_abs u).symm
          _ ≤ Real.sqrt (1 + u ^ 2) := Real.sqrt_le_sqrt (by linarith)
      have hur : |u| ≤ R := (le_div_iff₀ ha).mpr
        ((mul_le_mul_of_nonneg_right habs ha.le).trans hcut)
      have humem : u ∈ Set.Icc (-R) R := abs_le.mp hur
      have hsq : (1 + u ^ 2) * a ^ 2 ≤ b ^ 2 * delta := by
        have hm := mul_self_le_mul_self
          (mul_nonneg (Real.sqrt_nonneg (1 + u ^ 2)) ha.le) hcut
        have h1 := Real.sq_sqrt (show 0 ≤ 1 + u ^ 2 by positivity)
        have h2 := Real.sq_sqrt hdelta.le
        nlinarith
      rw [Set.indicator_of_mem humem, positivePartSection, max_eq_left hpos.le, mul_div_assoc]
      have hcoeff : b - Real.sqrt (1 + u ^ 2) * a / Real.sqrt delta ≤ b := by
        have : 0 ≤ Real.sqrt (1 + u ^ 2) * a / Real.sqrt delta := by positivity
        linarith
      calc
        _ ≤ b * ((1 + u ^ 2) / delta ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
        _ = (b * (1 + u ^ 2)) / delta ^ 2 := (mul_div_assoc _ _ _).symm
        _ ≤ C := by
          dsimp [C]
          apply (div_le_div_iff₀ (sq_pos_of_pos hdelta)
            (by positivity : 0 < delta * a ^ 2)).mpr
          nlinarith [mul_le_mul_of_nonneg_left hsq (mul_nonneg hb hdelta.le)]
  have hmajor : Integrable ((Set.Icc (-R) R).indicator (fun _ : ℝ => C)) := by
    exact (integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const (μ := volume) (s := Set.Icc (-R) R) (C := C)
        (by simp [Real.volume_Icc]))
  have hmeas : AEStronglyMeasurable (positivePartSection delta a b) := by
    apply Measurable.aestronglyMeasurable
    unfold positivePartSection
    fun_prop
  have hi : Integrable (positivePartSection delta a b) := hmajor.mono' hmeas
    (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg u)]
      exact hbound u)
  refine ⟨hi, (integral_mono hi hmajor hbound).trans ?_⟩
  rw [integral_indicator_const C measurableSet_Icc, Measure.real, Real.volume_Icc]
  simp only [ENNReal.toReal_ofReal (show 0 ≤ R - -R by linarith), smul_eq_mul]
  dsimp [C, R]
  have hsqdelta := Real.sq_sqrt hdelta.le
  apply le_of_eq
  field_simp
  nlinarith [congrArg (fun v : ℝ => b ^ 4 * v) hsqdelta]

end HFM.P01ScalarSections

end replay_32

section replay_33
-- MODULE HFM.P01DyadicThreeHalvesTwo

open MeasureTheory
namespace HFM.P01DyadicKernel









private theorem growth_three_halves_kernel_two :
    ∃ K : ℝ, 0 < K ∧ ∀ (m : Measure Plane), IsFiniteMeasure m →
      ∀ (u : Plane) (M : ℝ), 0 ≤ M → BallGrowth m u M (3 / 2 : ℝ) →
      ∀ (lambda mu : ℝ), 0 < lambda → 0 < mu →
      (∫⁻ z : Plane, rationalKernel u lambda mu 2 z ∂m) ≤
        ENNReal.ofReal (K * M * lambda ^ (-5 / 4 : ℝ) * mu ^ (-7 / 4 : ℝ)) := by
  refine ⟨8, by norm_num, ?_⟩
  intro m hm u M hM hg lambda mu hl hmup
  let a : ℝ := Real.sqrt (lambda / mu)
  have ha : 0 < a := Real.sqrt_pos.2 (div_pos hl hmup)
  have ha2 : mu * a ^ 2 = lambda := by
    dsimp [a]
    rw [Real.sq_sqrt (le_of_lt (div_pos hl hmup))]
    field_simp
  let f := rationalKernel u lambda mu 2
  let S : ℕ → Set Plane := fun n =>
    Metric.ball u (2 ^ (n + 1) * a) \ Metric.ball u (2 ^ n * a)
  have hcover : Metric.ball u a ∪ ⋃ n, S n = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    by_cases hz : z ∈ Metric.ball u a
    · exact Or.inl hz
    · right
      have hz' : a ≤ ‖z - u‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ((le_div_iff₀ ha).2 (by simpa using hz')) (by norm_num : (1 : ℝ) < 2)
      apply Set.mem_iUnion.2
      refine ⟨n, ?_, ?_⟩
      · simpa [Metric.mem_ball, dist_eq_norm] using (div_lt_iff₀ ha).1 hn'
      · simpa [Metric.mem_ball, dist_eq_norm] using (not_lt.2 ((le_div_iff₀ ha).1 hn))
  have hlocal (s : Set Plane) (c : ℝ) (hc : 0 ≤ c)
      (hs : MeasurableSet s) (hbound : ∀ z ∈ s, f z ≤ ENNReal.ofReal c) :
      (∫⁻ z in s, f z ∂m) ≤ ENNReal.ofReal c * m s := by
    calc
      _ ≤ ∫⁻ _ in s, ENNReal.ofReal c ∂m :=
        setLIntegral_mono' hs hbound
      _ = _ := by simp
  have hkernel (z : Plane) (p : ℝ) (hp : 0 < p)
      (hd : lambda * p ^ 2 ≤ lambda + mu * ‖z - u‖ ^ 2) :
      f z ≤ ENNReal.ofReal (1 / ((mu * lambda ^ 2) * p ^ 4)) := by
    apply ENNReal.ofReal_le_ofReal
    let D := lambda + mu * ‖z - u‖ ^ 2
    have hD : 0 < D := by dsimp [D]; positivity
    have hfirst : ‖z - u‖ ^ 2 / D ≤ 1 / mu := by
      apply (div_le_div_iff₀ hD hmup).2
      dsimp [D]
      nlinarith
    have hsecond : 1 / D ^ 2 ≤ 1 / (lambda ^ 2 * p ^ 4) := by
      apply one_div_le_one_div_of_le (by positivity)
      have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ lambda * p ^ 2) hd 2
      dsimp [D]
      nlinarith only [hpow]
    change ‖z - u‖ ^ 2 / D ^ 3 ≤ _
    calc
      _ = (‖z - u‖ ^ 2 / D) * (1 / D ^ 2) := by ring
      _ ≤ (1 / mu) * (1 / (lambda ^ 2 * p ^ 4)) :=
        mul_le_mul hfirst hsecond (by positivity) (by positivity)
      _ = _ := by ring
  have hinner : (∫⁻ z in Metric.ball u a, f z ∂m) ≤
      ENNReal.ofReal (M * a ^ (3 / 2 : ℝ) / (mu * lambda ^ 2)) := by
    have hpoint (z : Plane) : f z ≤ ENNReal.ofReal (1 / (mu * lambda ^ 2)) := by
      simpa using hkernel z 1 (by norm_num) (by simp; positivity)
    calc
      _ ≤ ENNReal.ofReal (1 / (mu * lambda ^ 2)) * m (Metric.ball u a) :=
        hlocal _ _ (by positivity) measurableSet_ball (fun z _ => hpoint z)
      _ ≤ ENNReal.ofReal (1 / (mu * lambda ^ 2)) * ENNReal.ofReal (M * a ^ (3 / 2 : ℝ)) :=
        mul_le_mul_right (hg a ha) _
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have houter (n : ℕ) : (∫⁻ z in S n, f z ∂m) ≤
      ENNReal.ofReal (4 * M * a ^ (3 / 2 : ℝ) / (mu * lambda ^ 2) * (1 / 4 : ℝ) ^ n) := by
    have hp : 0 < (2 : ℝ) ^ n := by positivity
    have hp1 : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hs : MeasurableSet (S n) := measurableSet_ball.diff measurableSet_ball
    have hpoint (z : Plane) (hz : z ∈ S n) :
        f z ≤ ENNReal.ofReal (1 / ((mu * lambda ^ 2) * (2 ^ n) ^ 4)) := by
      have hr : 2 ^ n * a ≤ ‖z - u‖ := by
        simpa [S, Metric.mem_ball, dist_eq_norm] using (not_lt.1 hz.2)
      apply hkernel z (2 ^ n) hp
      have hsq : (2 ^ n * a) ^ 2 ≤ ‖z - u‖ ^ 2 := pow_le_pow_left₀ (by positivity) hr 2
      nlinarith [mul_le_mul_of_nonneg_left hsq hmup.le]
    have hg' : m (S n) ≤ ENNReal.ofReal (M * a ^ (3 / 2 : ℝ) * (2 ^ (n + 1) : ℝ) ^ 2) := by
      calc
        _ ≤ m (Metric.ball u (2 ^ (n + 1) * a)) := measure_mono Set.sdiff_subset
        _ ≤ ENNReal.ofReal (M * (2 ^ (n + 1) * a) ^ (3 / 2 : ℝ)) := hg _ (by positivity)
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          rw [Real.mul_rpow (by positivity) ha.le]
          have hb := Real.rpow_le_rpow_of_exponent_le
            (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) : 1 ≤ (2 : ℝ) ^ (n + 1)) (by norm_num : (3 / 2 : ℝ) ≤ 2)
          rw [Real.rpow_two] at hb
          calc
            _ = (M * a ^ (3 / 2 : ℝ)) * (2 ^ (n + 1) : ℝ) ^ (3 / 2 : ℝ) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
    calc
      _ ≤ ENNReal.ofReal (1 / ((mu * lambda ^ 2) * (2 ^ n) ^ 4)) * m (S n) :=
        hlocal _ _ (by positivity) hs hpoint
      _ ≤ ENNReal.ofReal (1 / ((mu * lambda ^ 2) * (2 ^ n) ^ 4)) *
          ENNReal.ofReal (M * a ^ (3 / 2 : ℝ) * (2 ^ (n + 1) : ℝ) ^ 2) :=
        mul_le_mul_right hg' _
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hid : (1 / 4 : ℝ) ^ n = 1 / ((2 : ℝ) ^ n) ^ 2 := by
          rw [div_pow, one_pow, ← pow_mul, mul_comm n 2, pow_mul]
          norm_num
        rw [hid, pow_succ]
        field_simp
        ring
  have hsum : (∑' n : ℕ, ENNReal.ofReal
      (4 * M * a ^ (3 / 2 : ℝ) / (mu * lambda ^ 2) * (1 / 4 : ℝ) ^ n)) =
      ENNReal.ofReal ((4 * M * a ^ (3 / 2 : ℝ) / (mu * lambda ^ 2)) * (4 / 3)) := by
    have hg0 : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
      summable_geometric_of_abs_lt_one (by norm_num)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hg0.mul_left _),
      tsum_mul_left, tsum_geometric_of_abs_lt_one (by norm_num : |(1 / 4 : ℝ)| < 1)]
    norm_num
  have hscale : a ^ (3 / 2 : ℝ) / (mu * lambda ^ 2) =
      lambda ^ (-5 / 4 : ℝ) * mu ^ (-7 / 4 : ℝ) := by
    have hascale : a ^ (3 / 2 : ℝ) = (lambda / mu) ^ (3 / 4 : ℝ) := by
      dsimp [a]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hascale, Real.div_rpow hl.le hmup.le]
    have hlscale : lambda ^ (3 / 4 : ℝ) / lambda ^ 2 = lambda ^ (-5 / 4 : ℝ) := by
      rw [← Real.rpow_sub_natCast hl.ne' (3 / 4 : ℝ) 2]
      norm_num
    have hmuscale : mu ^ (3 / 4 : ℝ) * mu = mu ^ (7 / 4 : ℝ) := by
      calc
        _ = mu ^ (3 / 4 : ℝ) * mu ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hmup]; norm_num
    rw [show (-7 / 4 : ℝ) = -(7 / 4 : ℝ) by ring, Real.rpow_neg hmup.le, ← hlscale]
    calc
      _ = (lambda ^ (3 / 4 : ℝ) / lambda ^ 2) / (mu ^ (3 / 4 : ℝ) * mu) := by ring
      _ = _ := by rw [hmuscale]; ring
  calc
    _ = ∫⁻ z in Metric.ball u a ∪ ⋃ n, S n, f z ∂m := by rw [hcover, Measure.restrict_univ]
    _ ≤ (∫⁻ z in Metric.ball u a, f z ∂m) + ∫⁻ z in ⋃ n, S n, f z ∂m := lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (M * a ^ (3 / 2 : ℝ) / (mu * lambda ^ 2)) +
        ∑' n : ℕ, ENNReal.ofReal (4 * M * a ^ (3 / 2 : ℝ) / (mu * lambda ^ 2) * (1 / 4 : ℝ) ^ n) :=
      add_le_add hinner ((lintegral_iUnion_le S f).trans (ENNReal.tsum_le_tsum houter))
    _ ≤ _ := by
      rw [hsum, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hh : M * a ^ (3 / 2 : ℝ) / (mu * lambda ^ 2) = M * (lambda ^ (-5 / 4 : ℝ) * mu ^ (-7 / 4 : ℝ)) := by rw [← hscale]; ring
      rw [show (4 * M * a ^ (3 / 2 : ℝ) / (mu * lambda ^ 2)) = 4 * (M * a ^ (3 / 2 : ℝ) / (mu * lambda ^ 2)) by ring, hh]
      calc
        _ = (19 / 3 : ℝ) * (M * (lambda ^ (-5 / 4 : ℝ) * mu ^ (-7 / 4 : ℝ))) := by ring
        _ ≤ 8 * (M * (lambda ^ (-5 / 4 : ℝ) * mu ^ (-7 / 4 : ℝ))) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = _ := by ring


end HFM.P01DyadicKernel

end replay_33

section replay_34
-- MODULE P01MomentumPositivePart

open MeasureTheory
namespace HFM.Static


private def momentumPositivePart (n u : E) (lambda mu : ℝ) (p : E) : ℝ :=
  max (projectedDefect n u p ^ (1 / 2 : ℝ) -
    γ p * (lambda + mu * projectedDefect n u p ^ 2)) 0

private theorem momentumPositivePart_integrable_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (n u : E),
      ‖n‖ = 1 → dot u n = 0 → ‖u‖ < 1 →
      ∀ (lambda mu : ℝ), 0 < lambda → 0 < mu →
      Integrable (momentumPositivePart n u lambda mu) ∧
      (∫ p : E, momentumPositivePart n u lambda mu p) ≤
        C * lambda ^ (-5 / 4 : ℝ) * mu ^ (-7 / 4 : ℝ) := by
  obtain ⟨K, hK, hk⟩ := P01DyadicKernel.growth_three_halves_kernel_two
  obtain ⟨M, hM, hm⟩ := P01Disk.uniform_disk_growth
  refine ⟨2 * K * M, by positivity, ?_⟩
  intro n u hn hun hu lambda mu hl hmu
  have hnng (p : E) : 0 ≤ momentumPositivePart n u lambda mu p := le_max_right _ _
  have hmeas : Measurable (momentumPositivePart n u lambda mu) := by
    change Measurable (fun p : E => max (‖(Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ • p - (inner ℝ ((Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ • p) n) • n - u‖ ^ (1 / 2 : ℝ) -
      Real.sqrt (1 + ‖p‖ ^ 2) * (lambda + mu * ‖(Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ • p - (inner ℝ ((Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ • p) n) • n - u‖ ^ 2)) 0)
    fun_prop
  let : IsFiniteMeasure P01Disk.kappa := ⟨by
    rw [P01Disk.kappa_total_mass]
    exact ENNReal.ofReal_lt_top⟩
  -- The center in the planar kernel must be the actual frame coordinate of u.
  obtain ⟨b, hb⟩ := P01ProjectedChart.exists_frame n hn
  obtain ⟨a, ha, hau⟩ := (P01ProjectedChart.frame_coordinates b).2.2.2.2 u
    (by simpa [← hb, dot] using hun)
  have hplanar := hk P01Disk.kappa inferInstance a M hM.le (hm a) lambda mu hl hmu
  have hcoords (s : ℝ) (z : P01ProjectedChart.DiskSpace) :
      b.repr (P01ProjectedChart.splitToSpace b (s,z)) = P01ProjectedChart.coordinateVector s z := by
    simp [P01ProjectedChart.splitToSpace]
  have hzcoords (s : ℝ) (z : P01ProjectedChart.DiskSpace) :
      P01ProjectedChart.transverseCoordinates (b.repr (P01ProjectedChart.splitToSpace b (s,z))) = z := by
    rw [hcoords]
    ext i
    fin_cases i <;> simp [P01ProjectedChart.transverseCoordinates, P01ProjectedChart.coordinateVector]
  have hzero (s : ℝ) (z : P01ProjectedChart.DiskSpace) :
      (b.repr (P01ProjectedChart.splitToSpace b (s,z))) 0 = s := by
    simp [hcoords, P01ProjectedChart.coordinateVector]
  have hgeom (s : ℝ) (z : P01ProjectedChart.DiskSpace) (hz : ‖z‖ < 1) :
      γ (P01ProjectedChart.chart b (P01ProjectedChart.splitToSpace b (s,z))) =
        Real.sqrt (1+s^2) / Real.sqrt (1-‖z‖^2) ∧
      projectedDefect n u (P01ProjectedChart.chart b (P01ProjectedChart.splitToSpace b (s,z))) = ‖z-a‖ := by
    have hh := (P01ProjectedChart.chart_relativistic_identities b).1
      (P01ProjectedChart.splitToSpace b (s,z)) (by
        change ‖P01ProjectedChart.transverseCoordinates (b.repr _)‖ < 1
        rwa [hzcoords])
    constructor
    · change gamma _ = _
      simpa [hzero, hzcoords, P01ProjectedChart.chartScale] using hh.1
    · change ‖P01ProjectedChart.projection n (velocity .relativistic _) - u‖ = ‖z-a‖
      rw [← hb, hh.2, hzcoords, ← ha.1]
      exact (P01ProjectedChart.frame_coordinates b).1.dist_eq z a
  have htransfer : (∫⁻ p : E, ENNReal.ofReal (momentumPositivePart n u lambda mu p)) ≤
      2 * ∫⁻ z : P01Disk.Plane, P01DyadicKernel.rationalKernel a lambda mu 2 z ∂P01Disk.kappa := by
    let f (s : ℝ) (z : P01Disk.Plane) := ENNReal.ofReal
      (P01ScalarSections.positivePartSection (1-‖z‖^2)
        (lambda+mu*‖z-a‖^2) (‖z-a‖ ^ (1/2:ℝ)) s)
    have hf : Measurable (Function.uncurry f) := by
      dsimp [f, Function.uncurry, P01ScalarSections.positivePartSection]
      fun_prop
    have heq : (∫⁻ p : E, ENNReal.ofReal (momentumPositivePart n u lambda mu p)) =
        ∫⁻ s : ℝ, ∫⁻ z : P01Disk.Plane in Metric.ball (0:P01Disk.Plane) 1, f s z := by
      rw [P01ProjectedChart.chart_lintegral_iterated b _ hmeas.ennreal_ofReal]
      apply lintegral_congr
      intro s
      apply setLIntegral_congr_fun measurableSet_ball
      intro z hz
      have hzz : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
      obtain ⟨hg, hw⟩ := hgeom s z hzz
      dsimp [f, momentumPositivePart, P01ScalarSections.positivePartSection]
      rw [hg, hw]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring_nf
    rw [heq, lintegral_lintegral_swap hf.aemeasurable]
    have hsec (z : P01Disk.Plane) (hz : z ∈ Metric.ball (0:P01Disk.Plane) 1) :
        (∫⁻ s : ℝ, f s z) ≤ ENNReal.ofReal
          (2 * ‖z-a‖ ^ 2 / (Real.sqrt (1-‖z‖^2) * (lambda+mu*‖z-a‖^2)^3)) := by
      have hzz : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hd : 0 < 1-‖z‖^2 := by nlinarith [norm_nonneg z]
      have hab : 0 < lambda+mu*‖z-a‖^2 := by positivity
      have hb : 0 ≤ ‖z-a‖ ^ (1/2:ℝ) := by positivity
      obtain ⟨hi, hh⟩ := P01ScalarSections.positivePartSection_integrable_bound
        (1-‖z‖^2) (lambda+mu*‖z-a‖^2) (‖z-a‖ ^ (1/2:ℝ)) hd hab hb
      have hp : (‖z-a‖ ^ (1/2:ℝ))^4 = ‖z-a‖^2 := by
        rw [← Real.rpow_mul_natCast (norm_nonneg (z-a))]
        norm_num
      dsimp [f]
      rw [← ofReal_integral_eq_lintegral_ofReal hi (by
        filter_upwards [] with s
        dsimp [P01ScalarSections.positivePartSection]
        positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [hp] at hh
      exact hh
    calc
      _ ≤ ∫⁻ z : P01Disk.Plane in Metric.ball (0:P01Disk.Plane) 1,
          ENNReal.ofReal (2 * ‖z-a‖ ^ 2 / (Real.sqrt (1-‖z‖^2) * (lambda+mu*‖z-a‖^2)^3)) :=
        setLIntegral_mono' measurableSet_ball hsec
      _ = _ := by
        rw [P01Disk.kappa, lintegral_withDensity_eq_lintegral_mul₀]
        · rw [← lintegral_const_mul' 2 _ (by norm_num)]
          apply lintegral_congr
          intro z
          change ENNReal.ofReal (2 * ‖z-a‖^2 / (Real.sqrt (1-‖z‖^2) * (lambda+mu*‖z-a‖^2)^3)) =
            2 * (ENNReal.ofReal ((Real.sqrt (1-‖z‖^2))⁻¹) *
              ENNReal.ofReal (‖z-a‖^2 / (lambda+mu*‖z-a‖^2)^3))
          calc
            _ = ENNReal.ofReal (2 * ((Real.sqrt (1-‖z‖^2))⁻¹ *
                (‖z-a‖^2 / (lambda+mu*‖z-a‖^2)^3))) := by congr 1; simp only [div_eq_mul_inv, mul_inv_rev]; ring
            _ = _ := by
              rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
                ENNReal.ofReal_mul (by positivity)]
              norm_num
        · dsimp [P01Disk.diskDensity]
          fun_prop
        · change AEMeasurable (fun z : P01Disk.Plane => ENNReal.ofReal
            (‖z-a‖^2 / (lambda+mu*‖z-a‖^2)^3)) _
          fun_prop

  have hbound : (∫⁻ p : E, ENNReal.ofReal (momentumPositivePart n u lambda mu p)) ≤
      ENNReal.ofReal ((2 * K * M) * lambda ^ (-5 / 4 : ℝ) * mu ^ (-7 / 4 : ℝ)) := by
    calc
      _ ≤ 2 * ∫⁻ z : P01Disk.Plane, P01DyadicKernel.rationalKernel a lambda mu 2 z ∂P01Disk.kappa := htransfer
      _ ≤ 2 * ENNReal.ofReal (K * M * lambda ^ (-5 / 4 : ℝ) * mu ^ (-7 / 4 : ℝ)) := mul_le_mul le_rfl hplanar (by positivity) (by positivity)
      _ = _ := by rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  have hi : Integrable (momentumPositivePart n u lambda mu) := by
    apply (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall hnng)).mp
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hnng)] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound

end HFM.Static

end replay_34

section replay_35
-- MODULE P01MomentBoundsFinite

set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory
open scoped ENNReal NNReal
namespace HFM.Static

/-- A17 first step: elementary domination and actual extended-moment finiteness.
No packing estimate, positivity of the moments, or null-fiber assumption. -/
private theorem momentum_moment_bounds_finite (g : E → ℝ) (F : ℝ) (n u : E)
    (hg : BoundedMomentum g F) (he : e g < ⊤)
    (hn : ‖n‖ = 1) (hperp : dot u n = 0) (hu : ‖u‖ < 1) :
    0 ≤ F ∧ ρ g ≤ e g ∧ V g n u ≤ nn 4 * e g ∧
    J g n ≤ ρ g ∧ halfMoment g n u ≤ nn (Real.sqrt 2) * ρ g ∧
    ρ g < ⊤ ∧ V g n u < ⊤ ∧ J g n < ⊤ ∧ halfMoment g n u < ⊤ := by
  have hF : 0 ≤ F := (hg.nonneg 0).trans (hg.bound 0)
  have hγ : ∀ p : E, 1 ≤ γ p := by
    intro p
    unfold γ HFM.gamma HFM.bracket
    have h := Real.sq_sqrt (show 0 ≤ 1 + ‖p‖ ^ 2 by positivity)
    have hp := Real.sqrt_nonneg (1 + ‖p‖ ^ 2)
    nlinarith only [h, hp, sq_nonneg ‖p‖]
  have hv : ∀ p : E, ‖v p‖ ≤ 1 := by
    intro p
    have hp : ‖p‖ ≤ γ p := by
      have h := Real.sq_sqrt (show 0 ≤ 1 + ‖p‖ ^ 2 by positivity)
      have hp := hγ p
      dsimp [γ, HFM.gamma, HFM.bracket, HFM.velocity] at hp ⊢
      nlinarith only [h, hp, norm_nonneg p]
    change ‖(γ p)⁻¹ • p‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (show 0 ≤ γ p by linarith [hγ p]))]
    exact (inv_mul_le_one₀ (by linarith [hγ p])).mpr hp
  have hproj : ∀ a : E, ‖proj n a‖ ≤ ‖a‖ := by
    intro a
    have hi : inner ℝ a (dot a n • n) = dot a n ^ 2 := by
      simp [dot, real_inner_smul_right, pow_two]
    have hs : ‖dot a n • n‖ ^ 2 = dot a n ^ 2 := by
      simp [norm_smul, hn, Real.norm_eq_abs, sq_abs]
    have hh := norm_sub_sq_real a (dot a n • n)
    rw [hi, hs] at hh
    dsimp [proj]
    nlinarith only [hh, sq_nonneg (dot a n), norm_nonneg (a - dot a n • n), norm_nonneg a]
  have hd : ∀ p : E, ‖proj n (v p) - u‖ ≤ 2 := by
    intro p
    calc
      _ ≤ ‖proj n (v p)‖ + ‖u‖ := norm_sub_le (proj n (v p)) u
      _ ≤ ‖v p‖ + ‖u‖ := add_le_add (hproj (v p)) (le_refl ‖u‖)
      _ ≤ 2 := by linarith only [hv p, hu]
  have hj : ∀ p : E, |dot (v p) n| ≤ 1 := by
    intro p
    calc
      _ ≤ ‖v p‖ * ‖n‖ := abs_real_inner_le_norm (v p) n
      _ ≤ 1 := by simpa [hn] using hv p
  have hhalf : ∀ p : E, ‖proj n (v p) - u‖ ^ (1 / 2 : ℝ) ≤ Real.sqrt 2 := by
    intro p
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (hd p)
  have hr : ρ g ≤ e g := by
    apply lintegral_mono
    intro p
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (hγ p) (hg.nonneg p)
  have hV : V g n u ≤ nn 4 * e g := by
    change (∫⁻ p, nn (γ p * ‖proj n (v p) - u‖ ^ 2 * g p)) ≤ _
    calc
      _ ≤ ∫⁻ p, nn (4 * (γ p * g p)) := by
        apply lintegral_mono
        intro p
        apply ENNReal.ofReal_le_ofReal
        have hsq : ‖proj n (v p) - u‖ ^ 2 ≤ 4 := by nlinarith only [hd p, norm_nonneg (proj n (v p) - u)]
        calc
          _ = ‖proj n (v p) - u‖ ^ 2 * (γ p * g p) := by ring
          _ ≤ 4 * (γ p * g p) := mul_le_mul_of_nonneg_right hsq (mul_nonneg (show 0 ≤ γ p by linarith [hγ p]) (hg.nonneg p))
      _ = nn 4 * e g := by
        simp only [nn, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rfl
  have hJ : J g n ≤ ρ g := by
    apply lintegral_mono
    intro p
    apply ENNReal.ofReal_le_ofReal
    simpa using mul_le_mul_of_nonneg_right (hj p) (hg.nonneg p)
  have hH : halfMoment g n u ≤ nn (Real.sqrt 2) * ρ g := by
    change (∫⁻ p, nn (‖proj n (v p) - u‖ ^ (1 / 2 : ℝ) * g p)) ≤ _
    calc
      _ ≤ ∫⁻ p, nn (Real.sqrt 2 * g p) := by
        apply lintegral_mono
        intro p
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hhalf p) (hg.nonneg p))
      _ = nn (Real.sqrt 2) * ρ g := by
        simp only [nn, ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp [ρ, mom, nn]
  have hrfin : ρ g < ⊤ := hr.trans_lt he
  exact ⟨hF, hr, hV, hJ, hH, hrfin,
    hV.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top he),
    hJ.trans_lt hrfin,
    hH.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hrfin)⟩


end HFM.Static

end replay_35

section replay_36
-- MODULE P01HalfMoment

set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory
open scoped ENNReal NNReal
namespace HFM.Static

private theorem packing_half_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : E → ℝ) (F : ℝ) (n u : E),
      BoundedMomentum g F → e g < ⊤ → ‖n‖ = 1 → dot u n = 0 → ‖u‖ < 1 →
      halfMoment g n u ≤ nn C * nn F ^ (1 / 4 : ℝ) * e g ^ (5 / 16 : ℝ) *
      V g n u ^ (7 / 16 : ℝ) := by
  obtain ⟨C, hC, hpp⟩ := momentumPositivePart_integrable_bound
  refine ⟨C+2, by positivity, ?_⟩
  intro g F n u hg he hn hperp hu
  have hfinite : 0 ≤ F ∧ ρ g ≤ e g ∧ V g n u ≤ nn 4 * e g ∧
      J g n ≤ ρ g ∧ halfMoment g n u ≤ nn (Real.sqrt 2) * ρ g ∧
      ρ g < ⊤ ∧ V g n u < ⊤ ∧ J g n < ⊤ ∧ halfMoment g n u < ⊤ := by
    exact momentum_moment_bounds_finite g F n u hg he hn hperp hu
  have hdual (l m : ℝ) (hl : 0 < l) (hm : 0 < m) :
      halfMoment g n u ≤ nn l * e g + nn m * V g n u +
        nn (F * C * l ^ (-5/4:ℝ) * m ^ (-7/4:ℝ)) := by
    have hγ (p : E) : 0 ≤ γ p := Real.sqrt_nonneg _
    have hp (p : E) : ‖proj n (v p)-u‖ ^ (1/2:ℝ) * g p ≤
        l * (γ p * g p) + m * (γ p * ‖proj n (v p)-u‖^2 * g p) +
          F * momentumPositivePart n u l m p := by
      have hh := le_max_left (‖proj n (v p)-u‖ ^ (1/2:ℝ) -
        γ p * (l+m*‖proj n (v p)-u‖^2)) 0
      have hmulg := mul_le_mul_of_nonneg_right hh (hg.nonneg p)
      have hbound := mul_le_mul_of_nonneg_right (hg.bound p)
        (show 0 ≤ momentumPositivePart n u l m p from le_max_right _ _)
      dsimp [momentumPositivePart, projectedDefect] at hbound
      dsimp [momentumPositivePart, projectedDefect]
      nlinarith
    have hme (p : E) : 0 ≤ γ p * g p := mul_nonneg (hγ p) (hg.nonneg p)
    have hmv (p : E) : 0 ≤ γ p * ‖proj n (v p)-u‖^2 * g p :=
      mul_nonneg (mul_nonneg (hγ p) (sq_nonneg _)) (hg.nonneg p)
    have hgm := hg.measurable
    have hppnn (p : E) : 0 ≤ momentumPositivePart n u l m p := le_max_right _ _
    have hmp : AEStronglyMeasurable (momentumPositivePart n u l m) :=
      (hpp n u hn hperp hu l m hl hm).1.aestronglyMeasurable
    calc
      _ ≤ ∫⁻ p : E, nn (l * (γ p * g p) + m * (γ p * ‖proj n (v p)-u‖^2 * g p) +
          F * momentumPositivePart n u l m p) := lintegral_mono (fun p => ENNReal.ofReal_le_ofReal (hp p))
      _ = nn l * e g + nn m * V g n u +
          nn F * ∫⁻ p : E, nn (momentumPositivePart n u l m p) := by
        have heqp (p : E) : nn (l * (γ p * g p) + m * (γ p * ‖proj n (v p)-u‖^2 * g p) +
            F * momentumPositivePart n u l m p) =
            nn l * nn (γ p * g p) + nn m * nn (γ p * ‖proj n (v p)-u‖^2 * g p) +
              nn F * nn (momentumPositivePart n u l m p) := by
          unfold nn
          rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg hl.le (hme p)) (mul_nonneg hm.le (hmv p)))
              (mul_nonneg hfinite.1 (hppnn p)),
            ENNReal.ofReal_add (mul_nonneg hl.le (hme p)) (mul_nonneg hm.le (hmv p)),
            ENNReal.ofReal_mul hl.le, ENNReal.ofReal_mul hm.le, ENNReal.ofReal_mul hfinite.1]
        simp_rw [heqp]
        rw [lintegral_add_left' (by dsimp [nn, proj, v, dot, γ, HFM.gamma, HFM.bracket, HFM.velocity]; fun_prop),
          lintegral_add_left' (by dsimp [nn, proj, v, dot, γ, HFM.gamma, HFM.bracket, HFM.velocity]; fun_prop)]
        simp only [nn]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rfl
      _ ≤ _ := by
        simp only [nn]
        rw [← ofReal_integral_eq_lintegral_ofReal (hpp n u hn hperp hu l m hl hm).1
          (Filter.Eventually.of_forall (fun p => le_max_right _ _))]
        have hh := (hpp n u hn hperp hu l m hl hm).2
        have hc := ENNReal.ofReal_le_ofReal hh
        have hm : nn F * ENNReal.ofReal (∫ p : E, momentumPositivePart n u l m p) ≤
            nn F * ENNReal.ofReal (C * l ^ (-5/4:ℝ) * m ^ (-7/4:ℝ)) :=
          mul_le_mul le_rfl hc (by positivity) (by positivity)
        have heq : nn F * ENNReal.ofReal (C * l ^ (-5/4:ℝ) * m ^ (-7/4:ℝ)) =
            nn (F * C * l ^ (-5/4:ℝ) * m ^ (-7/4:ℝ)) := by
          rw [nn, ← ENNReal.ofReal_mul hfinite.1]
          congr 1
          ring
        rw [heq] at hm
        exact add_le_add_right hm _
  by_cases hr : ρ g = 0
  · have hz : halfMoment g n u = 0 := by
      apply le_antisymm
      · simpa [hr] using hfinite.2.2.2.2.1
      · exact bot_le
    rw [hz]
    exact bot_le
  have hgamma1 (p : E) : 1 ≤ γ p := by
    unfold γ HFM.gamma HFM.bracket
    have hs := Real.sq_sqrt (show 0 ≤ 1+‖p‖^2 by positivity)
    have hp := Real.sqrt_nonneg (1+‖p‖^2)
    nlinarith [sq_nonneg ‖p‖]
  open P01ProjectedChart in
  have hnullmaster : (volume : Measure E)
      {p | projection n (velocity .relativistic p) = u} = 0 := by
    classical
    obtain ⟨b, hb⟩ := exists_frame n hn
    let F : Set Space := {p | projection n (velocity .relativistic p) = u}
    have hF : MeasurableSet F := by
      apply measurableSet_eq_fun _ measurable_const
      unfold projection velocity gamma bracket
      fun_prop
    let Z : Set DiskSpace := {z | transverse b z = u}
    have hZ : Z.Subsingleton := by
      intro x hx y hy
      exact (frame_coordinates b).1.injective (hx.trans hy.symm)
    have hZnull : (volume : Measure DiskSpace) Z = 0 := hZ.measure_zero _
    have hae : ∀ᵐ z ∂(volume : Measure DiskSpace), z ∉ Z :=
      measure_eq_zero_iff_ae_notMem.mp hZnull
    have hid (s : ℝ) (z : DiskSpace) (hz : z ∈ Metric.ball (0 : DiskSpace) 1) :
        projection n (velocity .relativistic (chart b (splitToSpace b (s,z)))) = transverse b z := by
      have hs := (split_coordinates_volume b).1 (s,z)
      have hzcoord := congrArg Prod.snd hs
      change transverseCoordinates (b.repr (splitToSpace b (s,z))) = z at hzcoord
      have hdom : splitToSpace b (s,z) ∈ chartDomain b := by
        change ‖transverseCoordinates (b.repr (splitToSpace b (s,z)))‖ < 1
        rw [hzcoord]
        simpa [Metric.mem_ball, dist_zero_right] using hz
      simpa only [hb, hzcoord] using (chart_relativistic_identities b).1 _ hdom |>.2
    have hi := chart_lintegral_iterated b (F.indicator (fun _ => (1 : ENNReal)))
      (measurable_const.indicator hF)
    have hind : (∫⁻ p : Space, F.indicator (fun _ => (1 : ENNReal)) p) = volume F := by
      rw [lintegral_indicator hF]
      simp
    rw [hind] at hi
    change volume F = 0
    rw [hi]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [] with s
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_ball] with z hzne hz
    have hnmem : chart b (splitToSpace b (s,z)) ∉ F := by
      change projection n (velocity .relativistic (chart b (splitToSpace b (s,z)))) ≠ u
      rw [hid s z hz]
      exact hzne
    simp [Set.indicator_of_notMem hnmem]
  have hVpos : V g n u ≠ 0 := by
    intro hVz
    have hgamma : Continuous γ := by unfold γ HFM.gamma HFM.bracket; fun_prop
    have hvcont : Continuous v := (hgamma.inv₀ (fun p => by linarith [hgamma1 p])).smul continuous_id
    have hw : Continuous (fun p : E => ‖proj n (v p)-u‖^2) := by unfold proj dot; fun_prop
    have hwmeas : AEMeasurable (fun p : E => nn (γ p * ‖proj n (v p)-u‖^2 * g p)) volume :=
      ENNReal.measurable_ofReal.comp_aemeasurable ((hgamma.mul hw).aemeasurable.mul hg.measurable)
    have haz := (lintegral_eq_zero_iff' hwmeas).mp hVz
    have hnull : (volume : Measure E) {p | proj n (v p) = u} = 0 := by
      simpa only [proj, dot, v, γ, P01ProjectedChart.projection, velocity, gamma, bracket, HFM.gamma, HFM.bracket, HFM.velocity] using hnullmaster
    have han := measure_eq_zero_iff_ae_notMem.mp hnull
    have hgz : g =ᵐ[volume] (fun _ => (0:ℝ)) := by
      filter_upwards [haz, han] with p hp hpn
      have hwpos : 0 < ‖proj n (v p)-u‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpn))
      have hgampos : 0 < γ p := lt_of_lt_of_le zero_lt_one (hgamma1 p)
      have hprodle : γ p * ‖proj n (v p)-u‖^2 * g p ≤ 0 := ENNReal.ofReal_eq_zero.mp hp
      have hprodz : γ p * ‖proj n (v p)-u‖^2 * g p = 0 :=
        le_antisymm hprodle (mul_nonneg (mul_nonneg hgampos.le hwpos.le) (hg.nonneg p))
      exact (mul_eq_zero.mp hprodz).resolve_left (mul_pos hgampos hwpos).ne'
    apply hr
    unfold ρ mom
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hgz] with p hp
    simp only [hp, mul_zero, nn, ENNReal.ofReal_zero, Pi.zero_apply]
  have hFpos : 0 < F := by
    by_contra hh
    have hFzero : F = 0 := le_antisymm (le_of_not_gt hh) hfinite.1
    apply hr
    unfold ρ mom
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [] with p
    have hz : g p = 0 := le_antisymm (by simpa [hFzero] using hg.bound p) (hg.nonneg p)
    simp [hz, nn]
  have hpositive : 0 < F ∧ 0 < e g ∧ 0 < V g n u ∧
      0 < (ρ g).toReal ∧ 0 < (e g).toReal ∧ 0 < (V g n u).toReal := by
    have her : 0 < e g := (pos_iff_ne_zero.mpr hr).trans_le hfinite.2.1
    exact ⟨hFpos, her, pos_iff_ne_zero.mpr hVpos,
      ENNReal.toReal_pos hr hfinite.2.2.2.2.2.1.ne, ENNReal.toReal_pos her.ne' he.ne,
      ENNReal.toReal_pos hVpos hfinite.2.2.2.2.2.2.1.ne⟩
  let ee := (e g).toReal
  let vv := (V g n u).toReal
  have hE : 0 < ee := hpositive.2.2.2.2.1
  have hV : 0 < vv := hpositive.2.2.2.2.2
  have hF : 0 < F := hpositive.1
  let R := F ^ (1/4:ℝ) * ee ^ (5/16:ℝ) * vv ^ (7/16:ℝ)
  let l := F ^ (1/4:ℝ) * ee ^ (-11/16:ℝ) * vv ^ (7/16:ℝ)
  let m := F ^ (1/4:ℝ) * ee ^ (5/16:ℝ) * vv ^ (-9/16:ℝ)
  have hl : 0 < l := by dsimp [l]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hle : l * ee = R := by
    apply Real.log_injOn_pos (show 0 < l*ee from mul_pos hl hE) hR
    dsimp [l, R]
    simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
    ring
  have hmv : m * vv = R := by
    apply Real.log_injOn_pos (show 0 < m*vv from mul_pos hm hV) hR
    dsimp [m, R]
    simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
    ring
  have hpen : F * l ^ (-5/4:ℝ) * m ^ (-7/4:ℝ) = R := by
    apply Real.log_injOn_pos (show 0 < F*l^(-5/4:ℝ)*m^(-7/4:ℝ) by positivity) hR
    dsimp [l, m, R]
    simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
    ring
  have hh := hdual l m hl hm
  have heN : e g ≠ ⊤ := he.ne
  have hvN : V g n u ≠ ⊤ := hfinite.2.2.2.2.2.2.1.ne
  have haN : halfMoment g n u ≠ ⊤ := hfinite.2.2.2.2.2.2.2.2.ne
  have hreal : (halfMoment g n u).toReal ≤ (C+2)*R := by
    have hfN : nn l * e g + nn m * V g n u + nn (F*C*l^(-5/4:ℝ)*m^(-7/4:ℝ)) ≠ ⊤ := by
      simp [nn, ENNReal.mul_ne_top, heN, hvN]
    have h := (ENNReal.toReal_le_toReal haN hfN).mpr hh
    simp only [nn] at h
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul] at h
    rw [ENNReal.toReal_ofReal hl.le, ENNReal.toReal_ofReal hm.le,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ F*C*l^(-5/4:ℝ)*m^(-7/4:ℝ))] at h
    change (halfMoment g n u).toReal ≤ _ at h
    rw [hle, hmv] at h
    have hp : F*C*l^(-5/4:ℝ)*m^(-7/4:ℝ) = C*R := by rw [← hpen]; ring
    rw [hp] at h
    nlinarith
  have hrhs : nn (C+2)*nn F^(1/4:ℝ)*e g^(5/16:ℝ)*V g n u^(7/16:ℝ) ≠ ⊤ := by
    unfold nn
    finiteness
  apply (ENNReal.toReal_le_toReal haN hrhs).mp
  simpa [nn, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal,
    hF.le, show 0 ≤ C+2 by positivity, R, ee, vv, mul_assoc] using hreal


end HFM.Static

end replay_36

section replay_37
-- MODULE JointProviders

end replay_37

section replay_38
-- MODULE P01LongitudinalCurrent

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal
namespace HFM.Static

private theorem packing_longitudinal_current :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : E → ℝ) (F : ℝ) (n u : E),
      BoundedMomentum g F → e g < ⊤ → ‖n‖ = 1 → dot u n = 0 → ‖u‖ < 1 →
      ρ g ^ 3 * J g n ≤ nn C * nn F * e g ^ 2 * V g n u := by
  have hgeometry (n u p : E) (hn : ‖n‖ = 1) (hu : ‖u‖ < 1) :
      |dot (v p) n| ≤ Real.sqrt (1-‖u‖^2) + Real.sqrt 2 * ‖proj n (v p) - u‖ ^ (1/2 : ℝ) := by
    have hv : ‖v p‖ ≤ 1 := by
      simpa only [v, γ, HFM.velocity, HFM.gamma, HFM.bracket] using
        HFM.Static.velocity_norm_le p
    have hi : inner ℝ (v p) (dot (v p) n • n) = dot (v p) n ^ 2 := by
      simp [dot, real_inner_smul_right, pow_two]
    have hs : ‖dot (v p) n • n‖ ^ 2 = dot (v p) n ^ 2 := by
      simp [norm_smul, hn, Real.norm_eq_abs, sq_abs]
    have hp := norm_sub_sq_real (v p) (dot (v p) n • n)
    rw [hi, hs] at hp
    change ‖proj n (v p)‖^2 = _ at hp
    have hproj : ‖proj n (v p)‖ ≤ 1 := by
      nlinarith [sq_nonneg (dot (v p) n), norm_nonneg (proj n (v p)), norm_nonneg (v p)]
    have hdiff : ‖u‖ - ‖proj n (v p)‖ ≤ ‖proj n (v p) - u‖ := by
      simpa [norm_sub_rev] using norm_sub_norm_le u (proj n (v p))
    have hmul := mul_le_mul_of_nonneg_right hdiff (add_nonneg (norm_nonneg u) (norm_nonneg (proj n (v p))))
    have hmul' := mul_le_mul_of_nonneg_left (show ‖u‖ + ‖proj n (v p)‖ ≤ 2 by linarith) (norm_nonneg (proj n (v p) - u))
    have hsq : |dot (v p) n|^2 ≤ (1-‖u‖^2) + 2 * ‖proj n (v p) - u‖ := by
      rw [sq_abs]
      nlinarith [norm_nonneg (v p)]
    have hdelta : 0 ≤ 1-‖u‖^2 := by nlinarith [norm_nonneg u]
    have hsd := Real.sq_sqrt hdelta
    have hsw := Real.sq_sqrt (norm_nonneg (proj n (v p) - u))
    have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hprod : (Real.sqrt 2 * Real.sqrt ‖proj n (v p) - u‖)^2 = 2 * ‖proj n (v p) - u‖ := by
      rw [mul_pow, hs2, hsw]
    rw [← Real.sqrt_eq_rpow]
    apply (sq_le_sq₀ (abs_nonneg _) (add_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))).mp
    calc
      _ ≤ _ := hsq
      _ ≤ _ := by
        nlinarith only [hsd, hprod,
          mul_nonneg (Real.sqrt_nonneg (1-‖u‖^2))
            (mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg ‖proj n (v p) - u‖))]
  have hmoment (g : E → ℝ) (F : ℝ) (n u : E) (hg : BoundedMomentum g F)
      (hn : ‖n‖ = 1) (hu : ‖u‖ < 1) :
      J g n ≤ nn (Real.sqrt (1-‖u‖^2)) * ρ g + nn (Real.sqrt 2) * halfMoment g n u := by
    have hvel : Measurable v := by unfold v HFM.velocity HFM.gamma HFM.bracket; fun_prop
    have hhalf : AEMeasurable (fun p : E => nn (‖proj n (v p) - u‖ ^ (1/2 : ℝ) * g p)) volume := by
      apply ENNReal.measurable_ofReal.comp_aemeasurable
      apply AEMeasurable.mul _ hg.measurable
      apply Measurable.aemeasurable
      unfold proj dot
      fun_prop
    calc
      _ ≤ ∫⁻ p, nn (Real.sqrt (1-‖u‖^2)) * nn (g p) + nn (Real.sqrt 2) * nn (‖proj n (v p) - u‖ ^ (1/2 : ℝ) * g p) := by
        apply lintegral_mono
        intro p
        change nn (|dot (v p) n| * g p) ≤
          nn (Real.sqrt (1-‖u‖^2)) * nn (g p) + nn (Real.sqrt 2) * nn (‖proj n (v p) - u‖ ^ (1/2 : ℝ) * g p)
        unfold nn
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          ← ENNReal.ofReal_add (mul_nonneg (Real.sqrt_nonneg _) (hg.nonneg p))
            (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (hg.nonneg p)))]
        apply ENNReal.ofReal_le_ofReal
        nlinarith only [mul_le_mul_of_nonneg_right (hgeometry n u p hn hu) (hg.nonneg p)]
      _ = _ := by
        have hfirst : AEMeasurable (fun p : E => nn (Real.sqrt (1-‖u‖^2)) * nn (g p)) volume :=
          (ENNReal.measurable_ofReal.comp_aemeasurable hg.measurable).const_mul _
        rw [lintegral_add_left' hfirst,
          lintegral_const_mul' _ _ (by unfold nn; finiteness),
          lintegral_const_mul' _ _ (by unfold nn; finiteness)]
        simp only [ρ, mom, one_mul, halfMoment]
  have hmixed (r f x y a b H : ENNReal)
      (hr : r^4 ≤ a*f*x^(9/4 : ℝ)*y^(3/4 : ℝ))
      (hh : H ≤ b*f^(1/4 : ℝ)*x^(5/16 : ℝ)*y^(7/16 : ℝ)) :
      r^3*H ≤ (a^(3/4 : ℝ)*b)*f*x^2*y := by
    have hrootid : (r^4)^(3/4 : ℝ) = r^3 := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    have hroot := ENNReal.rpow_le_rpow hr (by norm_num : (0 : ℝ) ≤ 3/4)
    rw [hrootid] at hroot
    simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3/4),
      ← ENNReal.rpow_mul] at hroot
    norm_num at hroot
    calc
      _ ≤ (a^(3/4 : ℝ)*f^(3/4 : ℝ)*x^(27/16 : ℝ)*y^(9/16 : ℝ)) *
          (b*f^(1/4 : ℝ)*x^(5/16 : ℝ)*y^(7/16 : ℝ)) := by
        exact mul_le_mul' hroot hh
      _ = (a^(3/4 : ℝ)*b)*(f^(3/4 : ℝ)*f^(1/4 : ℝ))*
          (x^(27/16 : ℝ)*x^(5/16 : ℝ))*(y^(9/16 : ℝ)*y^(7/16 : ℝ)) := by ac_rfl
      _ = _ := by
        rw [← ENNReal.rpow_add_of_nonneg (3/4 : ℝ) (1/4 : ℝ) (by norm_num) (by norm_num),
          ← ENNReal.rpow_add_of_nonneg (27/16 : ℝ) (5/16 : ℝ) (by norm_num) (by norm_num),
          ← ENNReal.rpow_add_of_nonneg (9/16 : ℝ) (7/16 : ℝ) (by norm_num) (by norm_num)]
        norm_num
  have hcombine (r J₀ H f x y a b c d s : ENNReal)
      (hgeom : J₀ ≤ d*r+s*H)
      (hr : r^4 ≤ a*f*x^(9/4 : ℝ)*y^(3/4 : ℝ))
      (hs : r^4*d ≤ c*f*x^2*y)
      (hh : H ≤ b*f^(1/4 : ℝ)*x^(5/16 : ℝ)*y^(7/16 : ℝ)) :
      r^3*J₀ ≤ (c+s*(a^(3/4 : ℝ)*b))*f*x^2*y := by
    have hmix := hmixed r f x y a b H hr hh
    calc
      _ ≤ r^3*(d*r+s*H) := mul_le_mul_right hgeom _
      _ = r^4*d+s*(r^3*H) := by
        rw [mul_add]
        have hp : r^3*(d*r) = r^4*d := by
          rw [show r^4 = r^3*r from pow_succ r 3]
          ac_rfl
        rw [hp]
        congr 1
        ac_rfl
      _ ≤ c*f*x^2*y+s*((a^(3/4 : ℝ)*b)*f*x^2*y) :=
        add_le_add hs (mul_le_mul_right hmix s)
      _ = _ := by
        simp only [add_mul, mul_assoc]
  have hcoefficient (A B C : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
      nn (C+Real.sqrt 2*(A^(3/4 : ℝ)*B)) =
      nn C+nn (Real.sqrt 2)*((nn A)^(3/4 : ℝ)*nn B) := by
    unfold nn
    rw [ENNReal.ofReal_add hC.le (by positivity), ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg hA.le (by norm_num)]
  obtain ⟨A, hA, hfour⟩ := packing_density_fourth
  obtain ⟨B, hB, hhalf⟩ := packing_half_moment
  obtain ⟨C, hC, hsensitive⟩ := packing_density_sensitive
  refine ⟨C+Real.sqrt 2*(A^(3/4 : ℝ)*B), by positivity, ?_⟩
  intro g F n u hg he hn hperp hu
  have hfinal := hcombine (ρ g) (J g n) (halfMoment g n u) (nn F) (e g) (V g n u)
    (nn A) (nn B) (nn C) (nn (Real.sqrt (1-‖u‖^2))) (nn (Real.sqrt 2))
    (hmoment g F n u hg hn hu) (hfour g F n u hg he hn hperp hu)
    (hsensitive g F n u hg he hn hperp hu) (hhalf g F n u hg he hn hperp hu)
  rw [hcoefficient A B C hA hB hC]
  exact hfinal

end HFM.Static

end replay_38


namespace HFM.Static
attribute [local instance] instContinuousENormTensor_framework
/-- Lemma 3.1, all four conclusions, one absolute constant. -/
theorem lemma_3_1 : ∃ C : ℝ, 0 < C ∧ ∀ (g : E → ℝ) (F : ℝ) (n u : E),
    BoundedMomentum g F → e g < ⊤ → ‖n‖ = 1 → dot u n = 0 → ‖u‖ < 1 →
    (ρ g ^ 4 ≤ nn C * nn F * e g ^ (9 / 4 : ℝ) * V g n u ^ (3 / 4 : ℝ)) ∧
    (ρ g ^ 4 * nn (Real.sqrt (1 - ‖u‖ ^ 2)) ≤ nn C * nn F * e g ^ 2 * V g n u) ∧
    (halfMoment g n u ≤ nn C * nn F ^ (1 / 4 : ℝ) * e g ^ (5 / 16 : ℝ) *
      V g n u ^ (7 / 16 : ℝ)) ∧
    (ρ g ^ 3 * J g n ≤ nn C * nn F * e g ^ 2 * V g n u) := by
  obtain ⟨a, ha, hfourth⟩ := packing_density_fourth
  obtain ⟨b, hb, hsensitive⟩ := packing_density_sensitive
  obtain ⟨c, hc, hhalf⟩ := packing_half_moment
  obtain ⟨d, hd, hcurrent⟩ := packing_longitudinal_current
  have hmono (a b f x y : ENNReal) (hab : a ≤ b) : a*f*x*y ≤ b*f*x*y :=
    mul_le_mul' (mul_le_mul' (mul_le_mul' hab le_rfl) le_rfl) le_rfl
  refine ⟨a+b+c+d, by positivity, ?_⟩
  intro g F n u hg he hn hperp hu
  refine ⟨(hfourth g F n u hg he hn hperp hu).trans ?_,
    (hsensitive g F n u hg he hn hperp hu).trans ?_,
    (hhalf g F n u hg he hn hperp hu).trans ?_,
    (hcurrent g F n u hg he hn hperp hu).trans ?_⟩
  · exact hmono _ _ _ _ _ (ENNReal.ofReal_le_ofReal (by linarith))
  · exact hmono _ _ _ _ _ (ENNReal.ofReal_le_ofReal (by linarith))
  · exact hmono _ _ _ _ _ (ENNReal.ofReal_le_ofReal (by linarith))
  · exact hmono _ _ _ _ _ (ENNReal.ofReal_le_ofReal (by linarith))


/-- Lemma 3.2; support inclusion is expressed pointwise outside the closed shells. -/
theorem lemma_3_2 : ∃ C : ℝ, 0 < C ∧ ∀ (g₁ g₂ : E → ℝ) (F P Q : ℝ) (n : E),
    BoundedMomentum g₁ F → BoundedMomentum g₂ F → 1 ≤ P → P ≤ Q → ‖n‖ = 1 →
    (∀ p, g₁ p ≠ 0 → P ≤ γ p ∧ γ p ≤ 2 * P) →
    (∀ p, g₂ p ≠ 0 → Q ≤ γ p ∧ γ p ≤ 2 * Q) →
    (J g₁ n * ρ g₂ + ρ g₁ * J g₂ n) ^ 2 ≤
      nn C * nn F * e g₂ * nn ((P / Q) ^ 2) * pairShell g₁ g₂ n := by
  have single_shell_longitudinal_square :
      ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (g : E → ℝ) (F P : ℝ) (n q : E),
        BoundedMomentum g F → 1 ≤ P → ‖n‖ = 1 →
        (∀ p : E, g p ≠ 0 → P ≤ γ p ∧ γ p ≤ 2 * P) →
        (J g n + ρ g * nn (|dot (v q) n|)) ^ 2 ≤
          nn C₀ * nn F * nn (P ^ 2) * V g n (proj n (v q)) := by
    have shell_moments_integrable(g : E → ℝ) (F R : ℝ)
        (hg : BoundedMomentum g F) (hR : 1 ≤ R)
        (hsupp : ∀ p, g p ≠ 0 → R ≤ γ p ∧ γ p ≤ 2 * R) :
        0 ≤ F ∧ Integrable g ∧ Integrable (fun p : E => γ p * g p) ∧
          ρ g < ⊤ ∧ e g < ⊤ := by
      have hF : 0 ≤ F := (hg.nonneg 0).trans (hg.bound 0)
      have hR0 : 0 ≤ R := le_trans zero_le_one hR
      have hnorm (p : E) : ‖p‖ ≤ γ p := by
        unfold γ HFM.gamma HFM.bracket
        exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖p‖])
      have hB (p : E) (hp : g p ≠ 0) : p ∈ Metric.closedBall (0 : E) (2*R) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hnorm p).trans (hsupp p hp).2
      have hconst (C : ℝ) : Integrable ((Metric.closedBall (0 : E) (2*R)).indicator (fun _ : E => C)) :=
        (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
      have hi : Integrable g := by
        apply (hconst F).mono' hg.measurable.aestronglyMeasurable
        apply Filter.Eventually.of_forall
        intro p
        by_cases hp : g p = 0
        · by_cases hb : p ∈ Metric.closedBall (0 : E) (2*R)
          · simp only [hp, norm_zero, Set.indicator_of_mem hb]
            exact hF
          · simp [hp, hb]
        · rw [Set.indicator_of_mem (hB p hp), Real.norm_eq_abs, abs_of_nonneg (hg.nonneg p)]
          exact hg.bound p
      have he : Integrable (fun p : E => γ p * g p) := by
        apply (hconst (2*R*F)).mono' ?_ ?_
        · exact ((by unfold γ HFM.gamma HFM.bracket; fun_prop : Measurable γ).aemeasurable.mul hg.measurable).aestronglyMeasurable
        · apply Filter.Eventually.of_forall
          intro p
          by_cases hp : g p = 0
          · by_cases hb : p ∈ Metric.closedBall (0 : E) (2*R)
            · simp only [hp, mul_zero, norm_zero, Set.indicator_of_mem hb]
              positivity
            · simp [hp, hb]
          · rw [Set.indicator_of_mem (hB p hp), Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (show 0 ≤ γ p from Real.sqrt_nonneg _) (hg.nonneg p))]
            exact mul_le_mul (hsupp p hp).2 (hg.bound p) (hg.nonneg p) (by positivity)
      refine ⟨hF, hi, he, ?_, ?_⟩
      · change (∫⁻ p : E, nn (1 * g p)) < ⊤
        simpa only [nn, one_mul] using
          (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
            (Filter.Eventually.of_forall hg.nonneg)).mpr hi |>.lt_top
      · exact ((lintegral_ofReal_ne_top_iff_integrable he.aestronglyMeasurable
          (Filter.Eventually.of_forall (fun p => mul_nonneg (show 0 ≤ γ p from Real.sqrt_nonneg _) (hg.nonneg p)))).mpr he).lt_top
  
    have shell_moments_bounds(g : E → ℝ) (F R : ℝ)
        (hg : BoundedMomentum g F) (hR : 1 ≤ R)
        (hsupp : ∀ p, g p ≠ 0 → R ≤ γ p ∧ γ p ≤ 2 * R) :
        e g ≤ nn (2 * R) * ρ g ∧
          (∀ n : E, ‖n‖ = 1 → J g n ≤ ρ g ∧ J g n < ⊤) ∧
          (∫⁻ p : E, nn (g p / γ p)) ≤ nn ((R ^ 2)⁻¹) * e g := by
      have hi := shell_moments_integrable g F R hg hR hsupp
      have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
      have hgam (p : E) : 0 < γ p := by
        unfold γ HFM.gamma HFM.bracket
        exact Real.sqrt_pos.mpr (by positivity)
      have hv (p : E) : ‖v p‖ ≤ 1 := by
        have hn : ‖p‖ ≤ γ p := by
          unfold γ HFM.gamma HFM.bracket
          exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖p‖])
        rw [v, HFM.velocity, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hgam p).le)]
        exact (inv_mul_le_one₀ (hgam p)).mpr hn
      have hrho : ρ g = ∫⁻ p : E, nn (g p) := by simp only [ρ, mom, one_mul]
      refine ⟨?_, ?_, ?_⟩
      · rw [hrho]
        change (∫⁻ p : E, nn (γ p * g p)) ≤ nn (2*R) * ∫⁻ p : E, nn (g p)
        rw [← lintegral_const_mul' (nn (2*R)) _ (show nn (2*R) ≠ ⊤ from ENNReal.ofReal_ne_top)]
        apply lintegral_mono
        intro p
        dsimp only [nn]
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*R)]
        apply ENNReal.ofReal_le_ofReal
        by_cases hp : g p = 0
        · simp [hp]
        · exact mul_le_mul_of_nonneg_right (hsupp p hp).2 (hg.nonneg p)
      · intro n hn
        have hJ : J g n ≤ ρ g := by
          rw [hrho]
          apply lintegral_mono
          intro p
          apply ENNReal.ofReal_le_ofReal
          have hd : |dot (v p) n| ≤ 1 := by
            calc
              _ ≤ ‖v p‖ * ‖n‖ := abs_real_inner_le_norm _ _
              _ ≤ 1 := by simpa only [hn, mul_one] using hv p
          exact mul_le_of_le_one_left (hg.nonneg p) hd
        exact ⟨hJ, hJ.trans_lt hi.2.2.2.1⟩
      · change (∫⁻ p : E, nn (g p / γ p)) ≤ nn ((R^2)⁻¹) * ∫⁻ p : E, nn (γ p * g p)
        rw [← lintegral_const_mul' (nn ((R^2)⁻¹)) _ (show nn ((R^2)⁻¹) ≠ ⊤ from ENNReal.ofReal_ne_top)]
        apply lintegral_mono
        intro p
        dsimp only [nn]
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (R^2)⁻¹)]
        apply ENNReal.ofReal_le_ofReal
        by_cases hp : g p = 0
        · simp [hp]
        · have hsq : R^2 ≤ γ p ^ 2 := by nlinarith [(hsupp p hp).1]
          apply (div_le_iff₀ (hgam p)).mpr
          have hh : 1 ≤ (R^2)⁻¹ * γ p ^ 2 := (one_le_inv_mul₀ (sq_pos_of_pos hR0)).mpr hsq
          nlinarith [mul_nonneg (hg.nonneg p) (sub_nonneg.mpr hh)]
  
    have projected_velocity_geometry(n q : E) (hn : ‖n‖ = 1) :
        let u := proj n (v q)
        dot u n = 0 ∧
          ‖u‖ < 1 ∧
          ‖u‖ ≤ 1 ∧
          |dot (v q) n| ≤ Real.sqrt (1 - ‖u‖ ^ 2) ∧
          0 ≤ |dot (v q) n| ∧
          |dot (v q) n| ≤ 1 := by
      have hg : 0 < γ q := Real.sqrt_pos.2 (by positivity)
      have hqg : ‖q‖ < γ q := (Real.lt_sqrt (norm_nonneg q)).2 (by nlinarith [sq_nonneg ‖q‖])
      have hspeed : ‖v q‖ < 1 := by
        rw [v, HFM.velocity, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hg), inv_mul_eq_div]
        exact (div_lt_one hg).2 hqg
      have hperp : dot (proj n (v q)) n = 0 := by
        simp only [proj, dot, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
        ring
      have hpyth : ‖proj n (v q)‖ ^ 2 + (dot (v q) n) ^ 2 = ‖v q‖ ^ 2 := by
        rw [proj, norm_sub_sq_real]
        simp only [real_inner_smul_right, norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs]
        unfold dot
        ring
      have hu : ‖proj n (v q)‖ < 1 := by
        nlinarith [norm_nonneg (v q), norm_nonneg (proj n (v q)), sq_nonneg (dot (v q) n)]
      have hgap : 0 ≤ 1 - ‖proj n (v q)‖ ^ 2 := by
        nlinarith [norm_nonneg (proj n (v q))]
      have hlong : |dot (v q) n| ≤ Real.sqrt (1 - ‖proj n (v q)‖ ^ 2) := by
        apply (Real.le_sqrt (abs_nonneg _) hgap).2
        rw [sq_abs]
        nlinarith [norm_nonneg (v q)]
      have hlong1 : |dot (v q) n| ≤ 1 := by
        apply abs_le_one_iff_mul_self_le_one.2
        nlinarith [norm_nonneg (v q), sq_nonneg ‖proj n (v q)‖]
      exact ⟨hperp, hu, hu.le, hlong, abs_nonneg _, hlong1⟩
  
    obtain ⟨C,hC,hpack⟩ := lemma_3_1
    refine ⟨16*C,by positivity,?_⟩
    intro g F P n q hg hP hn hsupp
    have hi := shell_moments_integrable g F P hg hP hsupp
    have hm := shell_moments_bounds g F P hg hP hsupp
    have hgeom := projected_velocity_geometry n q hn
    have hb := hpack g F n (proj n (v q)) hg hi.2.2.2.2 hn hgeom.1 hgeom.2.1
    let r := ρ g
    let a := nn (|dot (v q) n|)
    let X := J g n+r*a
    let D := 2*nn C*nn F*(nn (2*P))^2*V g n (proj n (v q))
    have ha : a ≤ 1 := by exact (ENNReal.ofReal_le_ofReal hgeom.2.2.2.2.2).trans_eq (by simp)
    have hX : X ≤ 2*r := by
      calc
        X ≤ r+r*1 := add_le_add (hm.2.1 n hn).1 (mul_le_mul' le_rfl ha)
        _ = _ := by ring
    by_cases hr0 : r = 0
    · have hX0 : X = 0 := le_antisymm (by simpa [hr0] using hX) bot_le
      change X^2 ≤ _
      simp only [hX0,zero_pow (by decide : 2 ≠ 0)]
      exact zero_le
    have hsens : r^4*a ≤ nn C*nn F*e g^2*V g n (proj n (v q)) :=
      (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hgeom.2.2.2.1)).trans hb.2.1
    have hsum : r^3*X ≤ 2*nn C*nn F*e g^2*V g n (proj n (v q)) := by
      calc
        r^3*X = r^3*J g n+r^4*a := by dsimp [X]; ring
        _ ≤ (nn C*nn F*e g^2*V g n (proj n (v q)))+
            (nn C*nn F*e g^2*V g n (proj n (v q))) := add_le_add hb.2.2.2 hsens
        _ = _ := by ring
    have henergy : e g^2 ≤ (nn (2*P)*r)^2 := pow_le_pow_left' hm.1 2
    have hscaled : r^2*(r*X) ≤ r^2*D := by
      calc
        _ = r^3*X := by ring
        _ ≤ 2*nn C*nn F*e g^2*V g n (proj n (v q)) := hsum
        _ ≤ 2*nn C*nn F*((nn (2*P)*r)^2)*V g n (proj n (v q)) :=
          mul_le_mul' (mul_le_mul' le_rfl henergy) le_rfl
        _ = _ := by dsimp [D]; ring
    have hcancel : r*X ≤ D := (ENNReal.mul_le_mul_iff_right
      (pow_ne_zero 2 hr0) (ENNReal.pow_ne_top hi.2.2.2.1.ne)).mp hscaled
    have hfinal : X^2 ≤ 2*D := by
      calc
        X^2 = X*X := sq X
        _ ≤ (2*r)*X := mul_le_mul' hX le_rfl
        _ = 2*(r*X) := by ring
        _ ≤ _ := mul_le_mul' le_rfl hcancel
    have hcoef : (2 : ℝ≥0∞)*D = nn (16*C)*nn F*nn (P^2)*V g n (proj n (v q)) := by
      dsimp [D]
      have hp : 0 ≤ P := le_trans zero_le_one hP
      have hc1 : (2 : ℝ≥0∞)*2*nn C*(nn (2*P))^2 = nn (16*C)*nn (P^2) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
        change ENNReal.ofReal 2 * ENNReal.ofReal 2 * ENNReal.ofReal C *
          (ENNReal.ofReal (2*P))^2 = ENNReal.ofReal (16*C)*ENNReal.ofReal (P^2)
        rw [← ENNReal.ofReal_pow (by positivity)]
        rw [← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      calc
        _ = ((2 : ℝ≥0∞)*2*nn C*(nn (2*P))^2)*nn F*V g n (proj n (v q)) := by ring
        _ = _ := by rw [hc1]; ring
    exact hfinal.trans_eq hcoef
  have shell_moments_integrable(g : E → ℝ) (F R : ℝ)
      (hg : BoundedMomentum g F) (hR : 1 ≤ R)
      (hsupp : ∀ p, g p ≠ 0 → R ≤ γ p ∧ γ p ≤ 2 * R) :
      0 ≤ F ∧ Integrable g ∧ Integrable (fun p : E => γ p * g p) ∧
        ρ g < ⊤ ∧ e g < ⊤ := by
    have hF : 0 ≤ F := (hg.nonneg 0).trans (hg.bound 0)
    have hR0 : 0 ≤ R := le_trans zero_le_one hR
    have hnorm (p : E) : ‖p‖ ≤ γ p := by
      unfold γ HFM.gamma HFM.bracket
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖p‖])
    have hB (p : E) (hp : g p ≠ 0) : p ∈ Metric.closedBall (0 : E) (2*R) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hnorm p).trans (hsupp p hp).2
    have hconst (C : ℝ) : Integrable ((Metric.closedBall (0 : E) (2*R)).indicator (fun _ : E => C)) :=
      (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
    have hi : Integrable g := by
      apply (hconst F).mono' hg.measurable.aestronglyMeasurable
      apply Filter.Eventually.of_forall
      intro p
      by_cases hp : g p = 0
      · by_cases hb : p ∈ Metric.closedBall (0 : E) (2*R)
        · simp only [hp, norm_zero, Set.indicator_of_mem hb]
          exact hF
        · simp [hp, hb]
      · rw [Set.indicator_of_mem (hB p hp), Real.norm_eq_abs, abs_of_nonneg (hg.nonneg p)]
        exact hg.bound p
    have he : Integrable (fun p : E => γ p * g p) := by
      apply (hconst (2*R*F)).mono' ?_ ?_
      · exact ((by unfold γ HFM.gamma HFM.bracket; fun_prop : Measurable γ).aemeasurable.mul hg.measurable).aestronglyMeasurable
      · apply Filter.Eventually.of_forall
        intro p
        by_cases hp : g p = 0
        · by_cases hb : p ∈ Metric.closedBall (0 : E) (2*R)
          · simp only [hp, mul_zero, norm_zero, Set.indicator_of_mem hb]
            positivity
          · simp [hp, hb]
        · rw [Set.indicator_of_mem (hB p hp), Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (show 0 ≤ γ p from Real.sqrt_nonneg _) (hg.nonneg p))]
          exact mul_le_mul (hsupp p hp).2 (hg.bound p) (hg.nonneg p) (by positivity)
    refine ⟨hF, hi, he, ?_, ?_⟩
    · change (∫⁻ p : E, nn (1 * g p)) < ⊤
      simpa only [nn, one_mul] using
        (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
          (Filter.Eventually.of_forall hg.nonneg)).mpr hi |>.lt_top
    · exact ((lintegral_ofReal_ne_top_iff_integrable he.aestronglyMeasurable
        (Filter.Eventually.of_forall (fun p => mul_nonneg (show 0 ≤ γ p from Real.sqrt_nonneg _) (hg.nonneg p)))).mpr he).lt_top
  have shell_moments_bounds(g : E → ℝ) (F R : ℝ)
      (hg : BoundedMomentum g F) (hR : 1 ≤ R)
      (hsupp : ∀ p, g p ≠ 0 → R ≤ γ p ∧ γ p ≤ 2 * R) :
      e g ≤ nn (2 * R) * ρ g ∧
        (∀ n : E, ‖n‖ = 1 → J g n ≤ ρ g ∧ J g n < ⊤) ∧
        (∫⁻ p : E, nn (g p / γ p)) ≤ nn ((R ^ 2)⁻¹) * e g := by
    have hi := shell_moments_integrable g F R hg hR hsupp
    have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
    have hgam (p : E) : 0 < γ p := by
      unfold γ HFM.gamma HFM.bracket
      exact Real.sqrt_pos.mpr (by positivity)
    have hv (p : E) : ‖v p‖ ≤ 1 := by
      have hn : ‖p‖ ≤ γ p := by
        unfold γ HFM.gamma HFM.bracket
        exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖p‖])
      rw [v, HFM.velocity, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hgam p).le)]
      exact (inv_mul_le_one₀ (hgam p)).mpr hn
    have hrho : ρ g = ∫⁻ p : E, nn (g p) := by simp only [ρ, mom, one_mul]
    refine ⟨?_, ?_, ?_⟩
    · rw [hrho]
      change (∫⁻ p : E, nn (γ p * g p)) ≤ nn (2*R) * ∫⁻ p : E, nn (g p)
      rw [← lintegral_const_mul' (nn (2*R)) _ (show nn (2*R) ≠ ⊤ from ENNReal.ofReal_ne_top)]
      apply lintegral_mono
      intro p
      dsimp only [nn]
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*R)]
      apply ENNReal.ofReal_le_ofReal
      by_cases hp : g p = 0
      · simp [hp]
      · exact mul_le_mul_of_nonneg_right (hsupp p hp).2 (hg.nonneg p)
    · intro n hn
      have hJ : J g n ≤ ρ g := by
        rw [hrho]
        apply lintegral_mono
        intro p
        apply ENNReal.ofReal_le_ofReal
        have hd : |dot (v p) n| ≤ 1 := by
          calc
            _ ≤ ‖v p‖ * ‖n‖ := abs_real_inner_le_norm _ _
            _ ≤ 1 := by simpa only [hn, mul_one] using hv p
        exact mul_le_of_le_one_left (hg.nonneg p) hd
      exact ⟨hJ, hJ.trans_lt hi.2.2.2.1⟩
    · change (∫⁻ p : E, nn (g p / γ p)) ≤ nn ((R^2)⁻¹) * ∫⁻ p : E, nn (γ p * g p)
      rw [← lintegral_const_mul' (nn ((R^2)⁻¹)) _ (show nn ((R^2)⁻¹) ≠ ⊤ from ENNReal.ofReal_ne_top)]
      apply lintegral_mono
      intro p
      dsimp only [nn]
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (R^2)⁻¹)]
      apply ENNReal.ofReal_le_ofReal
      by_cases hp : g p = 0
      · simp [hp]
      · have hsq : R^2 ≤ γ p ^ 2 := by nlinarith [(hsupp p hp).1]
        apply (div_le_iff₀ (hgam p)).mpr
        have hh : 1 ≤ (R^2)⁻¹ * γ p ^ 2 := (one_le_inv_mul₀ (sq_pos_of_pos hR0)).mpr hsq
        nlinarith [mul_nonneg (hg.nonneg p) (sub_nonneg.mpr hh)]
  have longitudinal_lintegral_identity(g₁ g₂ : E → ℝ) (F₂ : ℝ) (n : E)
      (hg₂ : BoundedMomentum g₂ F₂) :
      (∫⁻ q, nn (g₂ q) * (J g₁ n + ρ g₁ * nn (|dot (v q) n|))) =
        J g₁ n * ρ g₂ + ρ g₁ * J g₂ n := by
    have hγ : Continuous γ := by unfold γ HFM.gamma HFM.bracket; fun_prop
    have hγpos (q : E) : 0 < γ q := by unfold γ HFM.gamma HFM.bracket; positivity
    have hv : Continuous v := by
      unfold v HFM.velocity
      exact (hγ.inv₀ (fun q => (hγpos q).ne')).smul continuous_id
    have hb : Continuous (fun q => |dot (v q) n|) := by unfold dot; fun_prop
    have hg : AEMeasurable (fun q => nn (g₂ q)) volume := hg₂.measurable.ennreal_ofReal
    have hmul : AEMeasurable (fun q => nn (|dot (v q) n|) * nn (g₂ q)) volume :=
      hb.aemeasurable.ennreal_ofReal.mul hg
    have hρ : (∫⁻ q, nn (g₂ q)) = ρ g₂ := by simp only [ρ,mom,one_mul]
    have hJ : (∫⁻ q, nn (|dot (v q) n|) * nn (g₂ q)) = J g₂ n := by
      unfold J mom
      apply lintegral_congr_ae
      exact ae_of_all _ fun q => (ENNReal.ofReal_mul (abs_nonneg (dot (v q) n))).symm
    calc
      _ = ∫⁻ q, J g₁ n * nn (g₂ q) + ρ g₁ * (nn (|dot (v q) n|) * nn (g₂ q)) := by
        apply lintegral_congr_ae
        exact ae_of_all _ fun q => by
          dsimp only
          rw [mul_add]
          congr 1 <;> ac_rfl
      _ = (∫⁻ q, J g₁ n * nn (g₂ q)) +
          (∫⁻ q, ρ g₁ * (nn (|dot (v q) n|) * nn (g₂ q))) :=
        lintegral_add_left' (hg.const_mul _) _
      _ = J g₁ n * (∫⁻ q, nn (g₂ q)) + ρ g₁ *
          (∫⁻ q, nn (|dot (v q) n|) * nn (g₂ q)) := by
        rw [lintegral_const_mul'' _ hg,
          lintegral_const_mul'' _ hmul]
      _ = _ := by rw [hρ,hJ]
  have gamma_weighted_lintegral_cauchy_schwarz(g : E → ℝ) (A : E → ℝ≥0∞)
      (hg : AEMeasurable g volume) (hg_nonneg : ∀ q, 0 ≤ g q)
      (hA : AEMeasurable A volume) :
      (∫⁻ q, nn (g q) * A q) ^ 2 ≤
        (∫⁻ q, nn (g q / γ q)) * (∫⁻ q, nn (γ q * g q) * (A q) ^ 2) := by
    have hγ : Continuous γ := by unfold γ HFM.gamma HFM.bracket; fun_prop
    have hγpos (q : E) : 0 < γ q := by unfold γ HFM.gamma HFM.bracket; positivity
    let f (q : E) : ℝ≥0∞ := nn (g q / γ q) ^ (1 / (2 : ℝ))
    let k (q : E) : ℝ≥0∞ := nn (γ q * g q) ^ (1 / (2 : ℝ)) * A q
    have hf : AEMeasurable f volume :=
      ((hg.div hγ.measurable.aemeasurable).ennreal_ofReal).pow_const _
    have hk : AEMeasurable k volume :=
      (((hγ.measurable.aemeasurable.mul hg).ennreal_ofReal).pow_const _).mul hA
    have hsquare (a : ℝ≥0∞) : (a ^ (1 / (2 : ℝ))) ^ 2 = a := by
      simpa [one_div] using ENNReal.rpow_inv_natCast_pow (n := 2) (by decide) a
    have hprod (q : E) : nn (g q / γ q) * nn (γ q * g q) = (nn (g q)) ^ 2 := by
      unfold nn
      rw [← ENNReal.ofReal_mul (div_nonneg (hg_nonneg q) (hγpos q).le),
        ← ENNReal.ofReal_pow (hg_nonneg q)]
      congr 1
      field_simp [(hγpos q).ne']
    have hfactor (q : E) : f q * nn (γ q * g q) ^ (1 / (2 : ℝ)) = nn (g q) := by
      dsimp [f]
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),hprod]
      simpa [one_div] using ENNReal.pow_rpow_inv_natCast (n := 2) (by decide) (nn (g q))
    have hf2 (q : E) : f q ^ (2 : ℝ) = nn (g q / γ q) := by
      rw [ENNReal.rpow_two]
      exact hsquare _
    have hk2 (q : E) : k q ^ (2 : ℝ) = nn (γ q * g q) * (A q)^2 := by
      rw [ENNReal.rpow_two]
      dsimp [k]
      rw [mul_pow,hsquare]
    have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq volume
      (Real.HolderConjugate.two_two) hf hk
    have hm : (f*k) = (fun q => nn (g q) * A q) := by
      funext q
      change f q * (nn (γ q * g q) ^ (1 / (2 : ℝ)) * A q) = _
      rw [← mul_assoc,hfactor]
    rw [hm] at hh
    simp_rw [hf2,hk2] at hh
    have hh2 := pow_le_pow_left' hh 2
    simpa only [mul_pow,hsquare] using hh2
  have pairShell_variance_lintegral_identity(g₁ g₂ : E → ℝ) (F₁ F₂ : ℝ) (n : E)
      (hg₁ : BoundedMomentum g₁ F₁) (hg₂ : BoundedMomentum g₂ F₂) :
      (∫⁻ q, nn (γ q * g₂ q) * V g₁ n (proj n (v q))) =
        pairShell g₁ g₂ n := by
    have hγ : Continuous γ := by unfold γ HFM.gamma HFM.bracket; fun_prop
    have hγpos (p : E) : 0 < γ p := by unfold γ HFM.gamma HFM.bracket; positivity
    have hv : Continuous v := by
      unfold v HFM.velocity
      exact (hγ.inv₀ (fun p => (hγpos p).ne')).smul continuous_id
    have hproj : Continuous (proj n) := by unfold proj dot; fun_prop
    have hsub (a b : E) : proj n (a-b) = proj n a-proj n b := by
      simp only [proj,dot,inner_sub_left,sub_smul]
      module
    let f (p q : E) : ℝ≥0∞ :=
      nn (γ p * γ q * g₁ p * g₂ q * ‖proj n (v p-v q)‖^2)
    have hk : Continuous (fun z : E × E => ‖proj n (v z.1-v z.2)‖^2) :=
      (hproj.comp ((hv.comp continuous_fst).sub (hv.comp continuous_snd))).norm.pow 2
    have hm : AEMeasurable (Function.uncurry f) (volume.prod volume) := by
      exact (((((hγ.comp continuous_fst).aemeasurable.mul
        (hγ.comp continuous_snd).aemeasurable).mul hg₁.measurable.comp_fst).mul
        hg₂.measurable.comp_snd).mul hk.aemeasurable).ennreal_ofReal
    have hout (q : E) : nn (γ q * g₂ q) * V g₁ n (proj n (v q)) = ∫⁻ p, f p q := by
      unfold V mom
      rw [← lintegral_const_mul' _ _ (by exact ENNReal.ofReal_ne_top)]
      apply lintegral_congr_ae
      exact ae_of_all _ fun p => by
        change ENNReal.ofReal (γ q*g₂ q) * ENNReal.ofReal
          (γ p*‖proj n (v p)-proj n (v q)‖^2*g₁ p) = ENNReal.ofReal _
        rw [← ENNReal.ofReal_mul (mul_nonneg (hγpos q).le (hg₂.nonneg q))]
        congr 1
        rw [hsub]
        ring
    calc
      _ = ∫⁻ q, ∫⁻ p, f p q := lintegral_congr_ae (ae_of_all _ hout)
      _ = ∫⁻ p, ∫⁻ q, f p q := (lintegral_lintegral_swap hm).symm
      _ = pairShell g₁ g₂ n := rfl
  obtain ⟨C,hC,hS2⟩ := single_shell_longitudinal_square
  refine ⟨C,hC,?_⟩
  intro g₁ g₂ F P Q n hg₁ hg₂ hP hPQ hn hs₁ hs₂
  have hQ : 1 ≤ Q := hP.trans hPQ
  have hb := shell_moments_bounds g₂ F Q hg₂ hQ hs₂
  let A (q : E) : ℝ≥0∞ := J g₁ n+ρ g₁*nn (|dot (v q) n|)
  let K : ℝ≥0∞ := nn C*nn F*nn (P^2)
  have hγ : Continuous γ := by unfold γ HFM.gamma HFM.bracket; fun_prop
  have hγpos (q : E) : 0 < γ q := by unfold γ HFM.gamma HFM.bracket; positivity
  have hv : Continuous v := by
    unfold v HFM.velocity
    exact (hγ.inv₀ (fun q => (hγpos q).ne')).smul continuous_id
  have hd : Continuous (fun q => |dot (v q) n|) := by unfold dot; fun_prop
  have hA : AEMeasurable A volume :=
    aemeasurable_const.add (aemeasurable_const.mul hd.aemeasurable.ennreal_ofReal)
  have hCS := gamma_weighted_lintegral_cauchy_schwarz g₂ A hg₂.measurable hg₂.nonneg hA
  have hident := longitudinal_lintegral_identity g₁ g₂ F n hg₂
  change (∫⁻ q, nn (g₂ q)*A q) = _ at hident
  rw [hident] at hCS
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hsecond : (∫⁻ q, nn (γ q*g₂ q)*(A q)^2) ≤ K*pairShell g₁ g₂ n := by
    calc
      _ ≤ ∫⁻ q, nn (γ q*g₂ q)*(K*V g₁ n (proj n (v q))) := by
        apply lintegral_mono
        intro q
        exact mul_le_mul' le_rfl (hS2 g₁ F P n q hg₁ hP hn hs₁)
      _ = ∫⁻ q, K*(nn (γ q*g₂ q)*V g₁ n (proj n (v q))) := by
        apply lintegral_congr_ae
        exact ae_of_all _ fun q => by ac_rfl
      _ = K*(∫⁻ q, nn (γ q*g₂ q)*V g₁ n (proj n (v q))) :=
        lintegral_const_mul' K _ hK
      _ = _ := by rw [pairShell_variance_lintegral_identity g₁ g₂ F F n hg₁ hg₂]
  have hratio : nn (P^2)*nn ((Q^2)⁻¹) = nn ((P/Q)^2) := by
    unfold nn
    rw [← ENNReal.ofReal_mul (sq_nonneg P)]
    congr 1
    rw [div_pow,div_eq_mul_inv]
  calc
    _ ≤ (∫⁻ q, nn (g₂ q/γ q))*(∫⁻ q, nn (γ q*g₂ q)*(A q)^2) := hCS
    _ ≤ (nn ((Q^2)⁻¹)*e g₂)*(K*pairShell g₁ g₂ n) := mul_le_mul' hb.2.2 hsecond
    _ = nn C*nn F*e g₂*(nn (P^2)*nn ((Q^2)⁻¹))*pairShell g₁ g₂ n := by dsimp [K]; ac_rfl
    _ = _ := by rw [hratio]

def segment (y₁ y₂ : E) (θ : ℝ) : E := (1 - θ) • y₁ + θ • y₂
/-- Inverse powers are real before ofReal; endpoint/diagonal values are harmless null sets.
The segment integral itself remains extended, so a segment through zero can diverge. -/
def B₀ (y₁ y₂ : E) : ℝ≥0∞ := nn (‖y₁ - y₂‖⁻¹) *
  ∫⁻ θ in Set.Icc (0 : ℝ) 1, nn (‖segment y₁ y₂ θ‖⁻¹)
def α (ω y : E) : ℝ := |dot ω y| / ‖y‖
def d (δ : ℝ) (ω y : E) : ℝ := Real.sqrt (δ ^ 2 + α ω y ^ 2)
def A (ω y₁ y₂ : E) : ℝ≥0∞ := nn ((‖y₁ - y₂‖ ^ 2)⁻¹) *
  ∫⁻ θ in Set.Icc (0 : ℝ) 1,
    nn (|dot ω (segment y₁ y₂ θ)| ^ 2 / ‖segment y₁ y₂ θ‖ ^ 4)
def A₀ (y₁ y₂ : E) : ℝ≥0∞ := nn ((‖y₁ - y₂‖ ^ 2)⁻¹) *
  ∫⁻ θ in Set.Icc (0 : ℝ) 1, nn ((‖segment y₁ y₂ θ‖ ^ 2)⁻¹)

end HFM.Static
section replay_p03_0
-- MODULE HFM.P03SegmentData

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal NNReal
namespace HFM.Static






/-- The literal product-weighted extended segment kernel. -/
private def weightedSegmentKernel (σ τ : ℝ) (x y : E) : ℝ≥0∞ :=
  nn (‖x‖ ^ σ * ‖y‖ ^ τ) * B₀ x y

end HFM.Static

end replay_p03_0

section replay_p03_1
-- MODULE HFM.P03SegmentLogData

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal NNReal
namespace HFM.Static



/-- Gram-determinant sine for unit vectors; no estimate is built into this formula. -/
private def segmentGramSine (a b : E) : ℝ := Real.sqrt (1 - (dot a b) ^ 2)

/-- Angular logarithm with a harmless explicit zero representative at degenerate angles. -/
private def segmentAngularLog (a b : E) : ℝ :=
  if segmentGramSine a b = 0 then 0 else 1 + Real.log ((segmentGramSine a b)⁻¹)

/-- Supporting-line height formula in the original Euclidean3 norm. -/
private def segmentLineHeight (x y : E) : ℝ :=
  segmentGramSine (unit x) (unit y) * ‖x‖ * ‖y‖ / ‖x - y‖

/-- Positive dyadic radii with INTEGER indices, including negative scales. -/
private def segmentDyadicScale (i : ℤ) : ℝ := (2 : ℝ) ^ i

private def segmentDyadicShell (i : ℤ) : Set E :=
  {x | segmentDyadicScale i ≤ ‖x‖ ∧ ‖x‖ < 2 * segmentDyadicScale i}

end HFM.Static

end replay_p03_1

section replay_p03_2
-- MODULE HFM.P03AngularLogData

set_option autoImplicit false

open MeasureTheory
namespace HFM.Static

/-- Canonical unit sphere in the original Euclidean three-space. -/
private abbrev SegmentSphere := ↥(Metric.sphere (0 : E) 1)

/-- The actual sphere measure induced by the original Euclidean volume.
No probability normalization or unspecified surface measure is substituted. -/
private def segmentSphereMeasure : Measure SegmentSphere := (volume : Measure E).toSphere

/-- Restrict the single-owner angular-log formula to actual unit vectors. -/
private def sphereAngularLog (a b : SegmentSphere) : ℝ := segmentAngularLog (a : E) (b : E)

end HFM.Static

end replay_p03_2

section replay_p03_3
-- MODULE HFM.P03ShellAssemblyData


open MeasureTheory
open scoped ENNReal NNReal
namespace HFM.Static

private def segmentNear : Set (E × E) := {q | ‖q.1 - q.2‖ < max ‖q.1‖ ‖q.2‖ / 2}

private def segmentExceptional : Set (E × E) :=
  {q | q.1 = 0 ∨ q.2 = 0 ∨ q.1 = q.2 ∨ ¬ LinearIndependent ℝ ![q.1, q.2]}

private def segmentRegionIntegral (σ τ : ℝ) (U W : E → ℝ) (T : Set (E × E)) : ℝ≥0∞ :=
  ∫⁻ q : E × E in T, nn (U q.1 * W q.2) * weightedSegmentKernel σ τ q.1 q.2

private def segmentShellPair (i j : ℤ) : Set (E × E) :=
  (segmentDyadicShell i ×ˢ segmentDyadicShell j) ∩ segmentNearᶜ

private def segmentShellNorm (U : E → ℝ) (i : ℤ) : ℝ≥0∞ :=
  eLpNorm U (4 / 3 : ℝ≥0∞) (volume.restrict (segmentDyadicShell i))

private def segmentShellCoefficient (σ τ : ℝ) (i j : ℤ) : ℝ :=
  (1 + |((i - j : ℤ) : ℝ)|) *
    (segmentDyadicScale i) ^ (σ + 3 / 4) * (segmentDyadicScale j) ^ (τ + 3 / 4) /
      (max (segmentDyadicScale i) (segmentDyadicScale j)) ^ 2

private def segmentDiscreteCoefficient (σ τ : ℝ) (k : ℤ) : ℝ :=
  (1 + |(k : ℝ)|) * if 0 ≤ k then
    (2 : ℝ) ^ (-(τ + 3 / 4) * (k : ℝ)) else
    (2 : ℝ) ^ (-(σ + 3 / 4) * (-(k : ℝ)))

end HFM.Static

end replay_p03_3

section replay_p03_4
-- MODULE P03SegmentPolarLintegral


open MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace HFM.Static

private theorem segment_polar_lintegral (F : E → ℝ≥0∞) (hF : AEMeasurable F volume) :
    (∫⁻ x : E, F x) =
      ∫⁻ a : SegmentSphere, ∫⁻ r : Set.Ioi (0 : ℝ), F (r.1 • (a : E))
        ∂Measure.volumeIoiPow 2 ∂segmentSphereMeasure := by
  let e := homeomorphUnitSphereProd E
  have hp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have hd : Module.finrank ℝ E - 1 = 2 := by norm_num [E]
  have hfsub : AEMeasurable (fun x : ({(0:E)}ᶜ : Set E) => F x)
      ((volume : Measure E).comap Subtype.val) :=
    (aemeasurable_restrict_iff_comap_subtype (measurableSet_singleton (0:E)).compl).1 hF.restrict
  have hfm : AEMeasurable (fun q : SegmentSphere × Set.Ioi (0:ℝ) =>
      F (e.symm q : E))
      ((volume : Measure E).toSphere.prod (Measure.volumeIoiPow 2)) := by
    have hh := (hp.aemeasurable_comp_iff e.measurableEmbedding).1
      (show AEMeasurable ((fun q => F (e.symm q : E)) ∘ e)
        ((volume : Measure E).comap Subtype.val) by simpa only [Function.comp_def,e.symm_apply_apply] using hfsub)
    simpa only [hd] using hh
  calc
    _ = ∫⁻ x : ({(0:E)}ᶜ : Set E), F x ∂((volume : Measure E).comap Subtype.val) := by
      rw [lintegral_subtype_comap (measurableSet_singleton (0:E)).compl,restrict_compl_singleton]
    _ = ∫⁻ q : SegmentSphere × Set.Ioi (0:ℝ), F (e.symm q : E)
        ∂((volume : Measure E).toSphere.prod (Measure.volumeIoiPow 2)) := by
      have hh := hp.lintegral_comp_emb e.measurableEmbedding (fun q => F (e.symm q : E))
      simpa only [Function.comp_def,e,Homeomorph.symm_apply_apply,hd] using hh
    _ = _ := by
      rw [lintegral_prod _ hfm]
      rfl


end HFM.Static

end replay_p03_4

section replay_p03_5
-- MODULE P03SphereCapBound


open MeasureTheory
open scoped ENNReal Pointwise
namespace HFM.Static

/-- Actual induced-sphere measure bound for strictly positive small Gram sines. -/
private theorem sphere_gram_sine_small_cap_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ a : SegmentSphere, ∀ ε : ℝ,
      0 ≤ ε → ε ≤ 1 →
      segmentSphereMeasure
        {b : SegmentSphere |
          0 < segmentGramSine (a : E) (b : E) ∧
          segmentGramSine (a : E) (b : E) ≤ ε} ≤
        nn (K * ε ^ 2) := by
  classical
  have hbasis (a : SegmentSphere) : ∃ B : OrthonormalBasis (Fin 3) ℝ E, B 0 = (a : E) := by
    have ha : ‖(a : E)‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using a.property
    have hon : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (fun _ => (a : E))) := by
      rw [orthonormal_iff_ite]
      intro i j
      have hi : i.val=0 := Set.mem_singleton_iff.mp i.property
      have hj : j.val=0 := Set.mem_singleton_iff.mp j.property
      have he : i=j := Subtype.ext (hi.trans hj.symm)
      subst j
      simp [ha]
    obtain ⟨B,hB⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp [E])
    exact ⟨B,hB 0 (by simp)⟩
  refine ⟨24, by norm_num, ?_⟩
  intro a ε hε hε1
  obtain ⟨B,hB⟩ := hbasis a
  let cap : Set SegmentSphere := {b | 0 < segmentGramSine (a:E) (b:E) ∧ segmentGramSine (a:E) (b:E) ≤ ε}
  have hcap : MeasurableSet cap := by
    have hc : Continuous (fun b : SegmentSphere => segmentGramSine (a:E) (b:E)) := by unfold segmentGramSine dot; fun_prop
    exact (isOpen_lt continuous_const hc).measurableSet.inter (isClosed_le hc continuous_const).measurableSet
  let cone : Set E := Set.Ioo (0:ℝ) 1 • (Subtype.val '' cap)
  let l : Fin 3 → ℝ := fun i => if i=0 then -1 else -ε
  let u : Fin 3 → ℝ := fun i => if i=0 then 1 else ε
  let coords : E → (Fin 3 → ℝ) := fun x => WithLp.ofLp (B.repr x)
  have hmp : MeasurePreserving coords volume volume :=
    (PiLp.volume_preserving_ofLp (ι := Fin 3)).comp B.measurePreserving_repr
  have hcone : cone ⊆ coords ⁻¹' Set.Icc l u := by
    rintro x ⟨r,hr,y,⟨b,hb,rfl⟩,rfl⟩
    have hbn : ‖(b:E)‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using b.property
    have hsum := B.sum_sq_inner_right (b:E)
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,add_zero,hbn,one_pow] at hsum
    have hs : (segmentGramSine (a:E) (b:E))^2 = 1-(dot (a:E) (b:E))^2 := by
      unfold segmentGramSine
      apply Real.sq_sqrt
      have hc := abs_real_inner_le_norm (a:E) (b:E)
      have han : ‖(a:E)‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using a.property
      rw [han,hbn,mul_one] at hc
      dsimp [dot]
      have hh : |inner ℝ (a:E) (b:E)|^2 ≤ (1:ℝ)^2 := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hc
      simpa only [sq_abs,one_pow] using sub_nonneg.mpr hh
    have hperp : ∀ i : Fin 3, i≠0 → |inner ℝ (B i) (b:E)| ≤ ε := by
      intro i hi
      fin_cases i
      · contradiction
      · have hp := hb.2
        have hp0 := hb.1.le
        rw [hB] at hsum
        apply (sq_le_sq₀ (abs_nonneg _) hε).mp
        rw [sq_abs]
        change inner ℝ (B 1) (b:E)^2 ≤ ε^2
        dsimp [dot] at hs
        have hp2 := (sq_le_sq₀ hp0 hε).mpr hp
        nlinarith [sq_nonneg (inner ℝ (B 2) (b:E))]
      · have hp := hb.2
        have hp0 := hb.1.le
        rw [hB] at hsum
        apply (sq_le_sq₀ (abs_nonneg _) hε).mp
        rw [sq_abs]
        change inner ℝ (B 2) (b:E)^2 ≤ ε^2
        dsimp [dot] at hs
        have hp2 := (sq_le_sq₀ hp0 hε).mpr hp
        nlinarith [sq_nonneg (inner ℝ (B 1) (b:E))]
    change l ≤ coords (r • (b:E)) ∧ coords (r • (b:E)) ≤ u
    have hcoord (i : Fin 3) : |coords (r • (b:E)) i| ≤ u i := by
      change |B.repr (r • (b:E)) i| ≤ u i
      rw [B.repr_apply_apply,inner_smul_right,abs_mul,abs_of_pos hr.1]
      by_cases hi : i=0
      · subst i
        have hc := abs_real_inner_le_norm (B 0) (b:E)
        rw [B.orthonormal.norm_eq_one,hbn,mul_one] at hc
        dsimp [u]
        nlinarith [abs_nonneg (inner ℝ (B 0) (b:E)),hr.2]
      · have hh := hperp i hi
        dsimp [u]
        rw [if_neg hi]
        nlinarith [abs_nonneg (inner ℝ (B i) (b:E)),hr.2]
    constructor
    · intro i
      have hh := (abs_le.mp (hcoord i)).1
      simpa only [l,u,neg_ite,neg_neg] using hh
    · intro i; exact (abs_le.mp (hcoord i)).2
  have hvol : (volume : Measure E) cone ≤ nn (8*ε^2) := by
    calc
      _ ≤ volume (coords ⁻¹' Set.Icc l u) := measure_mono hcone
      _ = volume (Set.Icc l u) := hmp.measure_preimage (measurableSet_Icc.nullMeasurableSet)
      _ = nn (8*ε^2) := by
        rw [Real.volume_Icc_pi]
        rw [Fin.prod_univ_three]
        simp only [l,u,Fin.reduceEq,ite_true,ite_false]
        rw [mul_assoc]
        change ENNReal.ofReal (1-(-1)) * (ENNReal.ofReal (ε-(-ε)) * ENNReal.ofReal (ε-(-ε))) = nn (8*ε^2)
        rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ ε-(-ε)),← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1-(-1))]
        unfold nn
        congr 1
        ring
  change (volume : Measure E).toSphere cap ≤ _
  rw [Measure.toSphere_apply' _ hcap]
  have hdim : Module.finrank ℝ E=3 := by simp [E]
  rw [hdim]
  change (3 : ℝ≥0∞) * volume cone ≤ nn (24*ε^2)
  calc
    _ ≤ 3*nn (8*ε^2) := mul_le_mul_of_nonneg_left hvol (by positivity)
    _ = nn (24*ε^2) := by
      unfold nn
      rw [show (3 : ℝ≥0∞)=ENNReal.ofReal (3:ℝ) by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3)]
      congr 1
      ring

end HFM.Static

end replay_p03_5

section replay_p03_6
-- MODULE P03AngularLogSections

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

open MeasureTheory
open scoped ENNReal NNReal
namespace HFM.Static

/-- The concrete angular logarithm is measurable and nonnegative, with uniform
L2 section integrals in BOTH variables for the actual induced sphere measure. -/
private theorem sphere_angular_log_L2_sections :
    Measurable (fun q : SegmentSphere × SegmentSphere => sphereAngularLog q.1 q.2) ∧
    (∀ a b : SegmentSphere, 0 ≤ sphereAngularLog a b) ∧
    ∃ M : ℝ, 0 < M ∧
      (∀ a : SegmentSphere,
        (∫⁻ b : SegmentSphere, nn (sphereAngularLog a b) ^ 2 ∂segmentSphereMeasure) ≤ nn M) ∧
      (∀ b : SegmentSphere,
        (∫⁻ a : SegmentSphere, nn (sphereAngularLog a b) ^ 2 ∂segmentSphereMeasure) ≤ nn M) := by
  have hm : Measurable (fun q : SegmentSphere × SegmentSphere => sphereAngularLog q.1 q.2) := by
    have hs : Measurable (fun q : SegmentSphere × SegmentSphere => segmentGramSine (q.1 : E) (q.2 : E)) := by
      unfold segmentGramSine dot
      fun_prop
    unfold sphereAngularLog segmentAngularLog
    exact Measurable.ite (hs (measurableSet_singleton 0)) measurable_const (measurable_const.add hs.inv.log)
  have hn : ∀ a b : SegmentSphere, 0 ≤ sphereAngularLog a b := by
    intro a b
    have hs0 : 0 ≤ segmentGramSine (a : E) (b : E) := Real.sqrt_nonneg _
    have hs1 : segmentGramSine (a : E) (b : E) ≤ 1 := by
      unfold segmentGramSine
      apply Real.sqrt_le_one.mpr
      nlinarith [sq_nonneg (dot (a : E) (b : E))]
    unfold sphereAngularLog segmentAngularLog
    split_ifs with h
    · exact le_rfl
    · have hsp : 0 < segmentGramSine (a : E) (b : E) := lt_of_le_of_ne hs0 (Ne.symm h)
      have hi : 1 ≤ (segmentGramSine (a : E) (b : E))⁻¹ := (one_le_inv₀ hsp).mpr hs1
      linarith [Real.log_nonneg hi]
  refine ⟨hm,hn,?_⟩
  obtain ⟨K,hK,hcap⟩ := sphere_gram_sine_small_cap_bound
  let μ := segmentSphereMeasure
  have hfin : IsFiniteMeasure μ := by dsimp [μ,segmentSphereMeasure]; infer_instance
  let A : ℝ := ((μ Set.univ).toReal + K + 1) * Real.exp 2
  have hA : 0 < A := by dsimp [A]; positivity
  have htail (a : SegmentSphere) (t : ℝ) (ht : 0 < t) :
      μ {b : SegmentSphere | t < sphereAngularLog a b} ≤ nn (A*Real.exp (-2*t)) := by
    by_cases ht1 : t ≤ 1
    · calc
        _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
        _ = nn ((μ Set.univ).toReal) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ nn (A*Real.exp (-2*t)) := by
          apply ENNReal.ofReal_le_ofReal
          have he : 1 ≤ Real.exp (2-2*t) := Real.one_le_exp (by linarith)
          dsimp [A]
          rw [mul_assoc,← Real.exp_add]
          have he' : 1 ≤ Real.exp (2 + -2*t) := by simpa only [sub_eq_add_neg,neg_mul] using he
          nlinarith [ENNReal.toReal_nonneg (a := μ Set.univ)]
    · have he0 : 0 < Real.exp (1-t) := Real.exp_pos _
      have he1 : Real.exp (1-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hsub : {b : SegmentSphere | t < sphereAngularLog a b} ⊆
          {b | 0 < segmentGramSine (a:E) (b:E) ∧ segmentGramSine (a:E) (b:E) ≤ Real.exp (1-t)} := by
        intro b hb
        have hs0 := Real.sqrt_nonneg (1-(dot (a:E) (b:E))^2)
        have hsne : segmentGramSine (a:E) (b:E) ≠ 0 := by
          intro hs
          simp [sphereAngularLog,segmentAngularLog,hs] at hb
          linarith
        have hsp : 0 < segmentGramSine (a:E) (b:E) := lt_of_le_of_ne hs0 (Ne.symm hsne)
        refine ⟨hsp,?_⟩
        change t < sphereAngularLog a b at hb
        have hh : t < 1-Real.log (segmentGramSine (a:E) (b:E)) := by
          simp only [sphereAngularLog,segmentAngularLog,if_neg hsne,Real.log_inv] at hb
          linarith
        exact (Real.log_le_iff_le_exp hsp).mp (by linarith)
      calc
        _ ≤ μ {b | 0 < segmentGramSine (a:E) (b:E) ∧ segmentGramSine (a:E) (b:E) ≤ Real.exp (1-t)} := measure_mono hsub
        _ ≤ nn (K*(Real.exp (1-t))^2) := hcap a _ he0.le he1
        _ ≤ nn (A*Real.exp (-2*t)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← Real.exp_nat_mul]
          have he : Real.exp (2*(1-t)) = Real.exp 2 * Real.exp (-2*t) := by rw [← Real.exp_add]; congr 1; ring
          norm_num only [Nat.cast_ofNat] at *
          rw [he]
          dsimp [A]
          have hh : K ≤ (μ Set.univ).toReal+K+1 := by linarith [ENNReal.toReal_nonneg (a := μ Set.univ)]
          calc
            _ ≤ ((μ Set.univ).toReal+K+1)*(Real.exp 2*Real.exp (-2*t)) :=
              mul_le_mul_of_nonneg_right hh (by positivity)
            _ = _ := by ring
  have hsection (a : SegmentSphere) :
      (∫⁻ b, nn (sphereAngularLog a b)^2 ∂μ) ≤
        ∫⁻ t in Set.Ioi (0:ℝ), nn (2*A*Real.exp (-t)) := by
    have hma : Measurable (fun b : SegmentSphere => sphereAngularLog a b) := by
      have hs : Measurable (fun b : SegmentSphere => segmentGramSine (a:E) (b:E)) := by
        unfold segmentGramSine dot
        fun_prop
      unfold sphereAngularLog segmentAngularLog
      exact Measurable.ite (hs (measurableSet_singleton 0)) measurable_const (measurable_const.add hs.inv.log)
    have hc := lintegral_comp_eq_lintegral_meas_lt_mul μ
      (ae_of_all _ (hn a)) hma.aemeasurable
      (g := fun t : ℝ => 2*t)
      (fun t _ => (continuous_const.mul continuous_id).intervalIntegrable _ _)
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => mul_nonneg (by norm_num) ht.le))
    have heq : (∫⁻ b, nn (sphereAngularLog a b)^2 ∂μ) =
        ∫⁻ t in Set.Ioi (0:ℝ), μ {b | t < sphereAngularLog a b} * nn (2*t) := by
      calc
        _ = ∫⁻ b, ENNReal.ofReal (∫ t in (0:ℝ)..sphereAngularLog a b, 2*t) ∂μ := by
          apply lintegral_congr
          intro b
          rw [intervalIntegral.integral_const_mul,integral_id]
          simp only [zero_pow (by norm_num : (2:ℕ)≠0),sub_zero]
          unfold nn
          rw [← ENNReal.ofReal_pow (hn a b)]
          congr 1
          ring
        _ = _ := hc
    rw [heq]
    apply lintegral_mono_ae
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro t ht
    calc
      _ ≤ nn (A*Real.exp (-2*t))*nn (2*t) := mul_le_mul_of_nonneg_right (htail a t ht) (by positivity)
      _ = nn (A*Real.exp (-2*t)*(2*t)) := by unfold nn; rw [ENNReal.ofReal_mul (by positivity : 0 ≤ A*Real.exp (-2*t))]
      _ ≤ nn (2*A*Real.exp (-t)) := by
        apply ENNReal.ofReal_le_ofReal
        have hh : t ≤ Real.exp t := (Real.add_one_le_exp t).trans' (by linarith)
        have hex : Real.exp (-2*t)*Real.exp t = Real.exp (-t) := by rw [← Real.exp_add]; congr 1; ring
        have hx := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*A*Real.exp (-2*t) by positivity)
        rw [← mul_assoc] at hx
        nlinarith
  let J : ℝ≥0∞ := ∫⁻ t in Set.Ioi (0:ℝ), nn (2*A*Real.exp (-t))
  have hJ : J < ⊤ := by
    have hi := (integrableOn_exp_neg_Ioi (0:ℝ)).const_mul (2*A)
    exact (lintegral_ofReal_le_lintegral_enorm _).trans_lt hi.hasFiniteIntegral
  refine ⟨J.toReal+1,by positivity,?_,?_⟩
  · intro a
    exact (hsection a).trans (by change J ≤ ENNReal.ofReal (J.toReal+1); exact (le_of_eq (ENNReal.ofReal_toReal hJ.ne).symm).trans (ENNReal.ofReal_le_ofReal (by linarith)))
  · intro b
    have heq : (fun a : SegmentSphere => sphereAngularLog a b) = sphereAngularLog b := by
      funext a
      simp only [sphereAngularLog,segmentAngularLog,segmentGramSine,dot,real_inner_comm]
    rw [show (fun a : SegmentSphere => nn (sphereAngularLog a b)^2) = (fun a => nn (sphereAngularLog b a)^2) by funext a; rw [congrFun heq a]]
    exact (hsection b).trans (by change J ≤ ENNReal.ofReal (J.toReal+1); exact (le_of_eq (ENNReal.ofReal_toReal hJ.ne).symm).trans (ENNReal.ofReal_le_ofReal (by linarith)))

end HFM.Static

end replay_p03_6

section replay_p03_7
-- MODULE P03AngularLogBilinear


open MeasureTheory
open scoped ENNReal NNReal
set_option maxHeartbeats 600000
namespace HFM.Static

private theorem sphere_angular_log_bilinear_four_thirds :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : SegmentSphere → ℝ,
      AEMeasurable f segmentSphereMeasure → AEMeasurable g segmentSphereMeasure →
      (∀ a, 0 ≤ f a) → (∀ b, 0 ≤ g b) →
      eLpNorm f (4 / 3 : ℝ≥0∞) segmentSphereMeasure < ⊤ →
      eLpNorm g (4 / 3 : ℝ≥0∞) segmentSphereMeasure < ⊤ →
      (∫⁻ a : SegmentSphere, ∫⁻ b : SegmentSphere,
        nn (f a * g b * sphereAngularLog a b) ∂segmentSphereMeasure ∂segmentSphereMeasure) ≤
        nn C * eLpNorm f (4 / 3 : ℝ≥0∞) segmentSphereMeasure *
          eLpNorm g (4 / 3 : ℝ≥0∞) segmentSphereMeasure := by
  obtain ⟨hH,hH0,M,hM,hrow,hcol⟩ := sphere_angular_log_L2_sections
  let μ := segmentSphereMeasure
  have hfin : IsFiniteMeasure μ := by dsimp [μ,segmentSphereMeasure]; infer_instance
  let m : ℝ≥0∞ := nn M
  refine ⟨M+1,by positivity,?_⟩
  intro f g hf hg hf0 hg0 _ _
  let X : SegmentSphere → ℝ≥0∞ := fun a => nn (f a)
  let Y : SegmentSphere → ℝ≥0∞ := fun b => nn (g b)
  let H : SegmentSphere × SegmentSphere → ℝ≥0∞ := fun q => nn (sphereAngularLog q.1 q.2)
  let P : SegmentSphere → ℝ≥0∞ := fun a => X a ^ (4/3:ℝ)
  let Q : SegmentSphere → ℝ≥0∞ := fun b => Y b ^ (4/3:ℝ)
  let F : ℝ≥0∞ := ∫⁻ a, P a ∂μ
  let G : ℝ≥0∞ := ∫⁻ b, Q b ∂μ
  have hX : AEMeasurable X μ := hf.ennreal_ofReal
  have hY : AEMeasurable Y μ := hg.ennreal_ofReal
  have hH' : Measurable H := hH.ennreal_ofReal
  have hP : AEMeasurable P μ := hX.pow_const _
  have hQ : AEMeasurable Q μ := hY.pow_const _
  let V : Fin 3 → (SegmentSphere × SegmentSphere) → ℝ≥0∞ :=
    ![fun q => P q.1*Q q.2, fun q => P q.1*H q^2, fun q => Q q.2*H q^2]
  let w : Fin 3 → ℝ := ![1/2,1/4,1/4]
  have hVm (i : Fin 3) : AEMeasurable (V i) (μ.prod μ) := by
    fin_cases i
    · exact hP.comp_fst.mul hQ.comp_snd
    · exact hP.comp_fst.mul (hH'.pow_const 2).aemeasurable
    · exact hQ.comp_snd.mul (hH'.pow_const 2).aemeasurable
  have hbound0 : (∫⁻ q, V 0 q ∂μ.prod μ)=F*G := lintegral_prod_mul hP hQ
  have hbound1 : (∫⁻ q, V 1 q ∂μ.prod μ) ≤ F*m := by
    rw [lintegral_prod _ (hVm 1)]
    calc
      _ = ∫⁻ a, P a * (∫⁻ b, H (a,b)^2 ∂μ) ∂μ := by
        apply lintegral_congr
        intro a
        change (∫⁻ b, P a*H (a,b)^2 ∂μ) = _
        exact lintegral_const_mul (P a) ((hH'.comp (show Measurable (fun b : SegmentSphere => (a,b)) from measurable_const.prodMk measurable_id)).pow_const 2)
      _ ≤ ∫⁻ a, P a*m ∂μ := lintegral_mono (fun a => mul_le_mul_of_nonneg_left (hrow a) (by positivity))
      _ = F*m := lintegral_mul_const'' _ hP
  have hbound2 : (∫⁻ q, V 2 q ∂μ.prod μ) ≤ G*m := by
    rw [lintegral_prod_symm _ (hVm 2)]
    calc
      _ = ∫⁻ b, Q b * (∫⁻ a, H (a,b)^2 ∂μ) ∂μ := by
        apply lintegral_congr
        intro b
        change (∫⁻ a, Q b*H (a,b)^2 ∂μ) = _
        exact lintegral_const_mul (Q b) ((hH'.comp (show Measurable (fun a : SegmentSphere => (a,b)) from measurable_id.prodMk measurable_const)).pow_const 2)
      _ ≤ ∫⁻ b, Q b*m ∂μ := lintegral_mono (fun b => mul_le_mul_of_nonneg_left (hcol b) (by positivity))
      _ = G*m := lintegral_mul_const'' _ hQ
  have hfact (q : SegmentSphere × SegmentSphere) :
      ∏ i : Fin 3, (V i q)^(w i) = X q.1*Y q.2*H q := by
    rw [Fin.prod_univ_three]
    change (P q.1*Q q.2)^(1/2:ℝ)*(P q.1*H q^2)^(1/4:ℝ)*(Q q.2*H q^2)^(1/4:ℝ) = _
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ)≤1/2),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ)≤1/4),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ)≤1/4)]
    simp only [P,Q,← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
    have he (x : ℝ≥0∞) : x^(2/3:ℝ)*x^(1/3:ℝ)=x := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    have hh (x : ℝ≥0∞) : x^(1/2:ℝ)*x^(1/2:ℝ)=x := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    calc
      _ = (X q.1^(2/3:ℝ)*X q.1^(1/3:ℝ))*(Y q.2^(2/3:ℝ)*Y q.2^(1/3:ℝ))*(H q^(1/2:ℝ)*H q^(1/2:ℝ)) := by ring
      _ = _ := by rw [he,he,hh]
  have hholder := ENNReal.lintegral_prod_norm_pow_le (μ := μ.prod μ) Finset.univ
    (f := V) (fun i _ => hVm i) (p := w)
    (by rw [Fin.sum_univ_three]; change (1/2:ℝ)+1/4+1/4=1; norm_num) (by intro i _; fin_cases i <;> norm_num [w])
  have hmain : (∫⁻ q, X q.1*Y q.2*H q ∂μ.prod μ) ≤
      (F*G)^(1/2:ℝ)*(F*m)^(1/4:ℝ)*(G*m)^(1/4:ℝ) := by
    simp only [hfact] at hholder
    apply hholder.trans
    rw [Fin.prod_univ_three]
    change (∫⁻ q, V 0 q ∂μ.prod μ)^(1/2:ℝ)*(∫⁻ q, V 1 q ∂μ.prod μ)^(1/4:ℝ)*(∫⁻ q, V 2 q ∂μ.prod μ)^(1/4:ℝ) ≤ _
    exact mul_le_mul' (mul_le_mul' (ENNReal.rpow_le_rpow (le_of_eq hbound0) (by norm_num)) (ENNReal.rpow_le_rpow hbound1 (by norm_num))) (ENNReal.rpow_le_rpow hbound2 (by norm_num))
  have hnorm (u : SegmentSphere → ℝ) (hu0 : ∀ a, 0 ≤ u a) :
      eLpNorm u (4/3:ℝ≥0∞) μ = (∫⁻ a, nn (u a)^(4/3:ℝ) ∂μ)^(3/4:ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by finiteness)]
    norm_num
    congr 2
    funext a
    rw [Real.enorm_eq_ofReal (hu0 a)]
    rfl
  have halg : (F*G)^(1/2:ℝ)*(F*m)^(1/4:ℝ)*(G*m)^(1/4:ℝ) =
      m^(1/2:ℝ)*F^(3/4:ℝ)*G^(3/4:ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ)≤1/2),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ)≤1/4),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ)≤1/4)]
    calc
      _ = (F^(1/2:ℝ)*F^(1/4:ℝ))*(G^(1/2:ℝ)*G^(1/4:ℝ))*(m^(1/4:ℝ)*m^(1/4:ℝ)) := by ring
      _ = _ := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
          ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
          ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
        norm_num
        ring
  have hm : m^(1/2:ℝ) ≤ nn (M+1) := by
    dsimp [m,nn]
    rw [ENNReal.ofReal_rpow_of_nonneg hM.le (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have hh : Real.sqrt M ≤ M+1 := by nlinarith [Real.sq_sqrt hM.le,Real.sqrt_nonneg M]
    simpa only [Real.sqrt_eq_rpow] using hh
  rw [hnorm f hf0,hnorm g hg0]
  change (∫⁻ a, ∫⁻ b, nn (f a*g b*sphereAngularLog a b) ∂μ ∂μ) ≤ _
  calc
    _ = ∫⁻ q, X q.1*Y q.2*H q ∂μ.prod μ := by
      rw [lintegral_prod _ (by fun_prop)]
      apply lintegral_congr
      intro a
      apply lintegral_congr
      intro b
      dsimp [X,Y,H,nn]
      rw [ENNReal.ofReal_mul (mul_nonneg (hf0 a) (hg0 b)),ENNReal.ofReal_mul (hf0 a)]
    _ ≤ m^(1/2:ℝ)*F^(3/4:ℝ)*G^(3/4:ℝ) := hmain.trans_eq halg
    _ ≤ _ := by gcongr

end HFM.Static

end replay_p03_7

section replay_p03_8
-- MODULE P03ShellAngularBridge


open MeasureTheory
open scoped ENNReal NNReal
namespace HFM.Static

/-- Actual angular-log bilinear integral on two full Euclidean dyadic shells.
The absolute constant precedes the functions and all integer shell indices. -/
private theorem segment_unit_angular_shell_bilinear : ∃ A : ℝ, 0 < A ∧ ∀ (U W : E → ℝ),
      AEMeasurable U volume → AEMeasurable W volume →
      (∀ x, 0 ≤ U x) → (∀ y, 0 ≤ W y) →
      eLpNorm U (4/3 : ℝ≥0∞) volume < ⊤ →
      eLpNorm W (4/3 : ℝ≥0∞) volume < ⊤ → ∀ i j : ℤ,
      (∫⁻ q : E × E in segmentDyadicShell i ×ˢ segmentDyadicShell j,
        nn (U q.1 * W q.2) * nn (segmentAngularLog (unit q.1) (unit q.2))) ≤
      nn (A * segmentDyadicScale i ^ (3/4 : ℝ) * segmentDyadicScale j ^ (3/4 : ℝ)) *
        segmentShellNorm U i * segmentShellNorm W j := by
  classical
  obtain ⟨hsm,hsn,M,hM,hrow,hcol⟩ := sphere_angular_log_L2_sections
  have hum : Measurable unit := by unfold unit; fun_prop
  have hlogm : Measurable (fun q : E × E => segmentAngularLog q.1 q.2) := by
    have hh : Measurable (fun q : E × E => segmentGramSine q.1 q.2) := by
      unfold segmentGramSine dot; fun_prop
    exact Measurable.ite (hh (measurableSet_singleton 0)) measurable_const
      (measurable_const.add hh.inv.log)
  have hkm : Measurable (fun q : E × E =>
      nn (segmentAngularLog (unit q.1) (unit q.2))) :=
    (hlogm.comp ((hum.comp measurable_fst).prodMk (hum.comp measurable_snd))).ennreal_ofReal
  have hsym (x y : E) : segmentAngularLog x y = segmentAngularLog y x := by
    unfold segmentAngularLog segmentGramSine dot
    rw [real_inner_comm x y]
  have hb (a : SegmentSphere) : ‖(a : E)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using a.property
  have hus (r : Set.Ioi (0:ℝ)) (a : SegmentSphere) : unit (r.1 • (a:E)) = (a:E) := by
    have hr : 0 < r.1 := by simpa only [Set.mem_Ioi] using r.property
    simp only [unit, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hb, mul_one,
      smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hsection (i : ℤ) (a : SegmentSphere) :
      (∫⁻ y : E in segmentDyadicShell i,
        nn (segmentAngularLog (a:E) (unit y)) ^ 2) ≤
      nn ((8*M) * segmentDyadicScale i ^ 3) := by
    let R := segmentDyadicScale i
    have hR : 0 < R := by dsimp [R,segmentDyadicScale]; positivity
    let S : Set E := {y | ‖y‖ < 2*R}
    have hS : MeasurableSet S := (isOpen_lt continuous_norm continuous_const).measurableSet
    let F : E → ℝ≥0∞ := S.indicator (fun y => nn (segmentAngularLog (a:E) (unit y)) ^ 2)
    have hFm : Measurable F := by
      apply Measurable.indicator _ hS
      exact ((hlogm.comp (measurable_const.prodMk hum)).ennreal_ofReal).pow_const 2
    have hrad (b : SegmentSphere) :
        (∫⁻ r : Set.Ioi (0:ℝ), F (r.1 • (b:E)) ∂Measure.volumeIoiPow 2) =
        nn (sphereAngularLog a b)^2 * nn ((2*R)^3/3) := by
      let v : Set.Ioi (0:ℝ) := ⟨2*R, by change 0 < 2*R; positivity⟩
      have he : (fun r : Set.Ioi (0:ℝ) => F (r.1 • (b:E))) =
          (Set.Iio v).indicator (fun _ => nn (sphereAngularLog a b)^2) := by
        funext r
        have hn : ‖r.1 • (b:E)‖ = r.1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos r.property, hb, mul_one]
        change (if ‖r.1 • (b:E)‖ < 2*R then _ else _) =
          (if r.1 < 2*R then _ else _)
        simp only [hn, hus, sphereAngularLog]
      rw [he, lintegral_indicator measurableSet_Iio, lintegral_const, Measure.restrict_apply_univ,
        Measure.volumeIoiPow_apply_Iio]
      norm_num [v, nn]
    calc
      _ ≤ ∫⁻ y in S, nn (segmentAngularLog (a:E) (unit y))^2 :=
        lintegral_mono_set (fun _ hy => hy.2)
      _ = ∫⁻ y, F y := (lintegral_indicator hS _).symm
      _ = ∫⁻ b : SegmentSphere, nn (sphereAngularLog a b)^2 * nn ((2*R)^3/3)
          ∂segmentSphereMeasure := by
        rw [segment_polar_lintegral F hFm.aemeasurable]
        exact lintegral_congr hrad
      _ = (∫⁻ b : SegmentSphere, nn (sphereAngularLog a b)^2 ∂segmentSphereMeasure) *
          nn ((2*R)^3/3) := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ ≤ nn M * nn ((2*R)^3/3) := mul_le_mul_left (hrow a) _
      _ ≤ _ := by
        unfold nn
        rw [← ENNReal.ofReal_mul hM.le]
        apply ENNReal.ofReal_le_ofReal
        change M*((2*R)^3/3) ≤ 8*M*R^3
        nlinarith [mul_nonneg hM.le (pow_nonneg hR.le 3)]
  let A : ℝ := (8*M)^(1/4:ℝ) * (8*M)^(1/4:ℝ)
  refine ⟨A, by dsimp [A]; positivity, ?_⟩
  intro U W hU hW hUn hWn hUf hWf i j
  have _ := hUf
  have _ := hWf
  have hI : 0 < segmentDyadicScale i := by unfold segmentDyadicScale; positivity
  have hJ : 0 < segmentDyadicScale j := by unfold segmentDyadicScale; positivity
  have hmeas (k : ℤ) : MeasurableSet (segmentDyadicShell k) :=
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_lt continuous_norm.measurable measurable_const)
  let μ := volume.restrict (segmentDyadicShell i)
  let ν := volume.restrict (segmentDyadicShell j)
  let X : E → ℝ≥0∞ := fun x => nn (U x)
  let Y : E → ℝ≥0∞ := fun y => nn (W y)
  let H : E × E → ℝ≥0∞ := fun q => nn (segmentAngularLog (unit q.1) (unit q.2))
  let P : E → ℝ≥0∞ := fun x => X x ^ (4/3:ℝ)
  let Q : E → ℝ≥0∞ := fun y => Y y ^ (4/3:ℝ)
  let F : ℝ≥0∞ := ∫⁻ x, P x ∂μ
  let G : ℝ≥0∞ := ∫⁻ y, Q y ∂ν
  let m : ℝ≥0∞ := nn ((8*M)*segmentDyadicScale i^3)
  let n : ℝ≥0∞ := nn ((8*M)*segmentDyadicScale j^3)
  have hX : AEMeasurable X μ := hU.restrict.ennreal_ofReal
  have hY : AEMeasurable Y ν := hW.restrict.ennreal_ofReal
  have hP : AEMeasurable P μ := hX.pow_const _
  have hQ : AEMeasurable Q ν := hY.pow_const _
  have hH : Measurable H := hkm
  have hrowE (x : E) (hx : x ≠ 0) : (∫⁻ y, H (x,y)^2 ∂ν) ≤ n := by
    have hu : ‖unit x‖ = 1 := by
      simp [unit, norm_smul,
        norm_ne_zero_iff.mpr hx]
    exact hsection j ⟨unit x, by simpa only [Metric.mem_sphere, dist_zero_right] using hu⟩
  have hcolE (y : E) (hy : y ≠ 0) : (∫⁻ x, H (x,y)^2 ∂μ) ≤ m := by
    have hu : ‖unit y‖ = 1 := by
      simp [unit, norm_smul,
        norm_ne_zero_iff.mpr hy]
    have hh := hsection i ⟨unit y, by simpa only [Metric.mem_sphere, dist_zero_right] using hu⟩
    simpa only [H, hsym (unit y)] using hh
  let V : Fin 3 → (E × E) → ℝ≥0∞ :=
    ![fun q => P q.1*Q q.2, fun q => P q.1*H q^2, fun q => Q q.2*H q^2]
  let w : Fin 3 → ℝ := ![1/2,1/4,1/4]
  have hVm (k : Fin 3) : AEMeasurable (V k) (μ.prod ν) := by
    fin_cases k
    · exact hP.comp_fst.mul hQ.comp_snd
    · exact hP.comp_fst.mul (hH.pow_const 2).aemeasurable
    · exact hQ.comp_snd.mul (hH.pow_const 2).aemeasurable
  have hbound0 : (∫⁻ q, V 0 q ∂μ.prod ν) = F*G := lintegral_prod_mul hP hQ
  have hbound1 : (∫⁻ q, V 1 q ∂μ.prod ν) ≤ F*n := by
    rw [lintegral_prod _ (hVm 1)]
    calc
      _ = ∫⁻ x, P x * (∫⁻ y, H (x,y)^2 ∂ν) ∂μ := by
        apply lintegral_congr
        intro x
        exact lintegral_const_mul (P x) ((hH.comp
          (measurable_const.prodMk measurable_id)).pow_const 2)
      _ ≤ ∫⁻ x, P x*n ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (hmeas i)] with x hx
        have hx0 : x ≠ 0 := norm_pos_iff.mp (hI.trans_le hx.1)
        exact mul_le_mul_right (hrowE x hx0) (P x)
      _ = F*n := lintegral_mul_const'' _ hP
  have hbound2 : (∫⁻ q, V 2 q ∂μ.prod ν) ≤ G*m := by
    rw [lintegral_prod_symm _ (hVm 2)]
    calc
      _ = ∫⁻ y, Q y * (∫⁻ x, H (x,y)^2 ∂μ) ∂ν := by
        apply lintegral_congr
        intro y
        exact lintegral_const_mul (Q y) ((hH.comp
          (measurable_id.prodMk measurable_const)).pow_const 2)
      _ ≤ ∫⁻ y, Q y*m ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (hmeas j)] with y hy
        have hy0 : y ≠ 0 := norm_pos_iff.mp (hJ.trans_le hy.1)
        exact mul_le_mul_right (hcolE y hy0) (Q y)
      _ = G*m := lintegral_mul_const'' _ hQ

  have hfact (q : E × E) :
      ∏ i : Fin 3, (V i q)^(w i) = X q.1*Y q.2*H q := by
    rw [Fin.prod_univ_three]
    change (P q.1*Q q.2)^(1/2:ℝ)*(P q.1*H q^2)^(1/4:ℝ)*(Q q.2*H q^2)^(1/4:ℝ) = _
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ)≤1/2),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ)≤1/4),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ)≤1/4)]
    simp only [P,Q,← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
    have he (x : ℝ≥0∞) : x^(2/3:ℝ)*x^(1/3:ℝ)=x := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    have hh (x : ℝ≥0∞) : x^(1/2:ℝ)*x^(1/2:ℝ)=x := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    calc
      _ = (X q.1^(2/3:ℝ)*X q.1^(1/3:ℝ))*(Y q.2^(2/3:ℝ)*Y q.2^(1/3:ℝ))*(H q^(1/2:ℝ)*H q^(1/2:ℝ)) := by ring
      _ = _ := by rw [he,he,hh]
  have hholder := ENNReal.lintegral_prod_norm_pow_le (μ := μ.prod ν) Finset.univ
    (f := V) (fun i _ => hVm i) (p := w)
    (by rw [Fin.sum_univ_three]; change (1/2:ℝ)+1/4+1/4=1; norm_num) (by intro i _; fin_cases i <;> norm_num [w])
  have hmain : (∫⁻ q, X q.1*Y q.2*H q ∂μ.prod ν) ≤
      (F*G)^(1/2:ℝ)*(F*n)^(1/4:ℝ)*(G*m)^(1/4:ℝ) := by
    simp only [hfact] at hholder
    apply hholder.trans
    rw [Fin.prod_univ_three]
    change (∫⁻ q, V 0 q ∂μ.prod ν)^(1/2:ℝ)*(∫⁻ q, V 1 q ∂μ.prod ν)^(1/4:ℝ)*(∫⁻ q, V 2 q ∂μ.prod ν)^(1/4:ℝ) ≤ _
    exact mul_le_mul' (mul_le_mul' (ENNReal.rpow_le_rpow (le_of_eq hbound0) (by norm_num)) (ENNReal.rpow_le_rpow hbound1 (by norm_num))) (ENNReal.rpow_le_rpow hbound2 (by norm_num))
  have hnorm (u : E → ℝ) (hu0 : ∀ x, 0 ≤ u x) (η : Measure E) :
      eLpNorm u (4/3:ℝ≥0∞) η = (∫⁻ x, nn (u x)^(4/3:ℝ) ∂η)^(3/4:ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by finiteness)]
    norm_num
    congr 2
    funext x
    rw [Real.enorm_eq_ofReal (hu0 x)]
    rfl
  have halg : (F*G)^(1/2:ℝ)*(F*n)^(1/4:ℝ)*(G*m)^(1/4:ℝ) =
      (m^(1/4:ℝ)*n^(1/4:ℝ))*F^(3/4:ℝ)*G^(3/4:ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ)≤1/2),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ)≤1/4),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ)≤1/4)]
    calc
      _ = (m^(1/4:ℝ)*n^(1/4:ℝ))*(F^(1/2:ℝ)*F^(1/4:ℝ))*(G^(1/2:ℝ)*G^(1/4:ℝ)) := by ring
      _ = _ := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
          ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
        norm_num
  have hrpow (R : ℝ) (hR : 0 < R) :
      nn ((8*M)*R^3) ^ (1/4:ℝ) = nn ((8*M)^(1/4:ℝ) * R^(3/4:ℝ)) := by
    unfold nn
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul hR.le]
    norm_num
  have hcoeff : m^(1/4:ℝ)*n^(1/4:ℝ) =
      nn (A*segmentDyadicScale i^(3/4:ℝ)*segmentDyadicScale j^(3/4:ℝ)) := by
    rw [show m = nn ((8*M)*segmentDyadicScale i^3) from rfl,
      show n = nn ((8*M)*segmentDyadicScale j^3) from rfl,
      hrpow _ hI, hrpow _ hJ]
    unfold nn
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [A]
    ring
  have hmain' := hmain.trans_eq halg
  rw [hcoeff] at hmain'
  have hfg : (∫⁻ q : E × E in segmentDyadicShell i ×ˢ segmentDyadicShell j,
      nn (U q.1*W q.2)*nn (segmentAngularLog (unit q.1) (unit q.2))) =
      ∫⁻ q, X q.1*Y q.2*H q ∂μ.prod ν := by
    rw [Measure.prod_restrict]
    apply lintegral_congr
    intro q
    dsimp [X,Y,H,nn]
    rw [ENNReal.ofReal_mul (hUn q.1)]
  rw [hfg]
  change _ ≤ nn (A*segmentDyadicScale i^(3/4:ℝ)*segmentDyadicScale j^(3/4:ℝ)) *
    eLpNorm U (4/3:ℝ≥0∞) μ * eLpNorm W (4/3:ℝ≥0∞) ν
  rw [hnorm U hUn μ, hnorm W hWn ν]
  exact hmain' 


end HFM.Static

end replay_p03_8

section replay_p03_9
-- MODULE P03ScalarInverseSqrtLog

set_option autoImplicit false

open MeasureTheory
namespace HFM.Static

/-- Exact scalar bridge for the actual segment-line logarithmic integral bound.
The shift is unrestricted; real inversion precedes ENNReal.ofReal. -/
private theorem scalar_inverse_sqrt_quadratic_log_bound
    (h r : ℝ) (hh : 0 < h) (hr : 0 < r) (a : ℝ) :
    (∫⁻ θ in Set.Icc (0 : ℝ) 1,
      nn ((Real.sqrt (h ^ 2 + r ^ 2 * (θ - a) ^ 2))⁻¹)) ≤
    nn (4 * r⁻¹ * (1 + Real.log (1 + r / h))) := by
  let g (t : ℝ) := (Real.sqrt (h^2+r^2*t^2))⁻¹
  have hgpos (t : ℝ) : 0 < h^2+r^2*t^2 := by positivity
  have hgc : Continuous g := by
    exact (continuous_const.add (continuous_const.mul (continuous_id.pow 2))).sqrt.inv₀
      (fun t => (Real.sqrt_pos.2 (hgpos t)).ne')
  have hgn (t : ℝ) : 0 ≤ g t := by dsimp [g]; positivity
  have hge (t : ℝ) : g (-t) = g t := by simp [g]
  have hmono (s t : ℝ) (hst : |s| ≤ |t|) : g t ≤ g s := by
    apply (inv_le_inv₀ (Real.sqrt_pos.2 (hgpos t)) (Real.sqrt_pos.2 (hgpos s))).2
    apply Real.sqrt_le_sqrt
    have hs : s^2 ≤ t^2 := by nlinarith [sq_abs s,sq_abs t,abs_nonneg s,abs_nonneg t]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (sq_nonneg r))
  have hshift : (∫ t in (0:ℝ)..1, g (t-a)) ≤ ∫ t in (-1:ℝ)..1, g t := by
    by_cases ha0 : a < 0
    · have hb : (∫ t in (0:ℝ)..1, g (t-a)) ≤ ∫ t in (0:ℝ)..1, g t := by
        apply intervalIntegral.integral_mono_on zero_le_one
          ((hgc.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _) (hgc.intervalIntegrable _ _)
        intro t ht
        apply hmono
        change |t| ≤ |t-a|
        rw [abs_of_nonneg ht.1,abs_of_nonneg (by linarith [ht.1] : 0 ≤ t-a)]
        linarith
      exact hb.trans (intervalIntegral.integral_mono_interval (by norm_num) zero_le_one le_rfl
        (ae_of_all _ hgn) (hgc.intervalIntegrable _ _))
    · by_cases ha1 : 1 < a
      · have hb : (∫ t in (0:ℝ)..1, g (t-a)) ≤ ∫ t in (0:ℝ)..1, g (t-1) := by
          apply intervalIntegral.integral_mono_on zero_le_one
            ((hgc.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)
            ((hgc.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)
          intro t ht
          apply hmono
          change |t-1| ≤ |t-a|
          rw [abs_of_nonpos (by linarith [ht.2] : t-1 ≤ 0),abs_of_nonpos (by linarith [ht.2] : t-a ≤ 0)]
          linarith
        rw [intervalIntegral.integral_comp_sub_right g 1] at hb
        norm_num only [zero_sub,sub_self] at hb
        exact hb.trans (intervalIntegral.integral_mono_interval le_rfl (by norm_num) (by norm_num)
          (ae_of_all _ hgn) (hgc.intervalIntegrable _ _))
      · rw [intervalIntegral.integral_comp_sub_right]
        apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
          (ae_of_all _ hgn) (hgc.intervalIntegrable _ _)
  have hsym : (∫ t in (-1:ℝ)..1, g t) = 2 * ∫ t in (0:ℝ)..1, g t := by
    have he := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := 1) g
    simp only [hge,neg_zero] at he
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hgc.intervalIntegrable (μ := volume) (-1) 0) (hgc.intervalIntegrable (μ := volume) 0 1)
    linarith
  let f (t : ℝ) := 2/(h+r*t)
  have hfc : ContinuousOn f (Set.Icc (0:ℝ) 1) := by
    apply continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    intro t ht
    exact (show 0 < h+r*t by nlinarith [ht.1]).ne'
  have hfi : IntervalIntegrable f volume 0 1 := (by simpa only [Set.uIcc_of_le zero_le_one] using hfc : ContinuousOn f (Set.uIcc 0 1)).intervalIntegrable
  have hmajor : (∫ t in (0:ℝ)..1, g t) ≤ ∫ t in (0:ℝ)..1, f t := by
    apply intervalIntegral.integral_mono_on zero_le_one (hgc.intervalIntegrable _ _) hfi
    intro t ht
    have hs := Real.sq_sqrt (hgpos t).le
    have hp := Real.sqrt_pos.2 (hgpos t)
    have hden : 0 < h+r*t := by nlinarith [ht.1]
    apply (inv_le_iff_one_le_mul₀ hp).2
    change 1 ≤ (2/(h+r*t))*Real.sqrt (h^2+r^2*t^2)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hden).2
    nlinarith [sq_nonneg (h-r*t)]
  have hint : (∫ t in (0:ℝ)..1, f t) = 2*r⁻¹*Real.log (1+r/h) := by
    have hd (t : ℝ) (ht : t ∈ Set.uIcc (0:ℝ) 1) :
        HasDerivAt (fun t : ℝ => 2*r⁻¹*Real.log (h+r*t)) (f t) t := by
      have ht0 : 0 ≤ t := (show t ∈ Set.Icc (0:ℝ) 1 by simpa only [Set.uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] using ht).1
      have hp : 0 < h+r*t := add_pos_of_pos_of_nonneg hh (mul_nonneg hr.le ht0)
      have hh' := (((hasDerivAt_id t).const_mul r).const_add h).log hp.ne'
      have he : (2*r⁻¹)*(r*1/(h+r*t)) = f t := by dsimp [f]; field_simp
      simpa only [id_eq, he] using hh'.const_mul (2*r⁻¹)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hfi]
    simp only [mul_one,mul_zero,add_zero]
    rw [show (1+r/h) = (h+r)/h by field_simp,
      Real.log_div (by positivity : h+r ≠ 0) hh.ne']
    ring
  have hlog : 0 ≤ Real.log (1+r/h) := Real.log_nonneg (by have := div_pos hr hh; linarith)
  have hreal : (∫ t in (0:ℝ)..1, g (t-a)) ≤ 4*r⁻¹*(1+Real.log (1+r/h)) := by
    rw [hsym] at hshift
    rw [hint] at hmajor
    nlinarith [inv_pos.2 hr]
  have hc : Continuous (fun t : ℝ => g (t-a)) := hgc.comp (continuous_id.sub continuous_const)
  have hI : IntegrableOn (fun t : ℝ => g (t-a)) (Set.Icc 0 1) :=
    hc.continuousOn.integrableOn_Icc
  rw [show (∫⁻ θ in Set.Icc (0:ℝ) 1, nn ((Real.sqrt (h^2+r^2*(θ-a)^2))⁻¹)) =
      ENNReal.ofReal (∫ θ in Set.Icc (0:ℝ) 1, g (θ-a)) by
    exact (ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun t => hgn (t-a)))).symm]
  apply ENNReal.ofReal_le_ofReal
  simpa only [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc] using hreal

end HFM.Static

end replay_p03_9

section replay_p03_10
-- MODULE P03SegmentLineLogBound

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal NNReal
namespace HFM.Static

/-- The actual extended parameter integral and segment kernel obey the
supporting-line logarithmic bound away from collinear endpoint pairs. -/
private theorem segment_kernel_line_log_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : E, 0 < ‖x‖ → 0 < ‖y‖ →
      LinearIndependent ℝ ![x, y] →
      0 < segmentLineHeight x y ∧
      (∫⁻ θ in Set.Icc (0 : ℝ) 1, nn (‖segment x y θ‖⁻¹)) ≤
        nn (C * ‖x - y‖⁻¹ * (1 + Real.log (1 + ‖x - y‖ / segmentLineHeight x y))) ∧
      B₀ x y ≤ nn (C * (‖x - y‖ ^ 2)⁻¹ *
        (1 + Real.log (1 + ‖x - y‖ / segmentLineHeight x y))) := by
  have hgeometry (x y : E) (hx : 0 < ‖x‖) (hy : 0 < ‖y‖)
      (hli : LinearIndependent ℝ ![x,y]) :
      0 < segmentLineHeight x y ∧ ∃ a : ℝ, ∀ θ : ℝ,
        ‖segment x y θ‖ = Real.sqrt ((segmentLineHeight x y)^2 + ‖x-y‖^2*(θ-a)^2) := by
    have hx0 : x ≠ 0 := norm_pos_iff.mp hx
    have hy0 : y ≠ 0 := norm_pos_iff.mp hy
    have hnot : ∀ a : ℝ, a • y ≠ x := by
      simpa only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons] using (linearIndependent_fin2.1 hli).2
    have hxy : x ≠ y := by
      intro he
      exact hnot 1 (by simpa using he.symm)
    have hr : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hstrict : |dot x y| < ‖x‖*‖y‖ := by
      apply lt_of_le_of_ne (abs_real_inner_le_norm x y)
      intro he
      have he' : ‖inner ℝ y x‖ = ‖y‖*‖x‖ := by
        simpa only [Real.norm_eq_abs,real_inner_comm,dot,mul_comm] using he
      obtain ⟨a,ha,heq⟩ := (norm_inner_eq_norm_iff hy0 hx0).1 he'
      exact hnot a heq.symm
    have hudot : dot (unit x) (unit y) = dot x y/(‖x‖*‖y‖) := by
      simp only [unit,dot,real_inner_smul_left,real_inner_smul_right,div_eq_mul_inv,mul_inv_rev]
      ring
    have huabs : |dot (unit x) (unit y)| < 1 := by
      rw [hudot,abs_div,abs_of_pos (mul_pos hx hy)]
      exact (div_lt_one (mul_pos hx hy)).2 hstrict
    have hgram : 0 < 1-(dot (unit x) (unit y))^2 := by
      nlinarith [abs_nonneg (dot (unit x) (unit y)),sq_abs (dot (unit x) (unit y))]
    have hh : 0 < segmentLineHeight x y := by
      unfold segmentLineHeight segmentGramSine
      exact div_pos (mul_pos (mul_pos (Real.sqrt_pos.2 hgram) hx) hy) hr
    have hh2 : (segmentLineHeight x y)^2 =
        (‖x‖^2*‖y‖^2-(dot x y)^2)/‖x-y‖^2 := by
      unfold segmentLineHeight segmentGramSine
      rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt hgram.le,hudot]
      field_simp
    have hr2 : ‖x-y‖^2 = ‖x‖^2-2*dot x y+‖y‖^2 := norm_sub_sq_real x y
    refine ⟨hh, (‖x‖^2-dot x y)/‖x-y‖^2, ?_⟩
    intro θ
    have hs : ‖segment x y θ‖^2 =
        (1-θ)^2*‖x‖^2+2*(1-θ)*θ*dot x y+θ^2*‖y‖^2 := by
      unfold segment
      rw [norm_add_sq_real]
      simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,real_inner_smul_right,dot]
      ring
    symm
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg (segment x y θ))).2
    rw [hs,hh2]
    field_simp
    rw [hr2]
    ring
  have hscalar : ∀ (h r : ℝ), 0 < h → 0 < r → ∀ a : ℝ,
      (∫⁻ θ in Set.Icc (0 : ℝ) 1,
        nn ((Real.sqrt (h^2+r^2*(θ-a)^2))⁻¹)) ≤
      nn (4*r⁻¹*(1+Real.log (1+r/h))) := by
    exact fun h r hh hr a => scalar_inverse_sqrt_quadratic_log_bound h r hh hr a
  let C : ℝ := 4
  have hC : 0 < C := by norm_num [C]
  have hbound := hscalar
  refine ⟨C,hC,?_⟩
  intro x y hx hy hli
  obtain ⟨hh,a,ha⟩ := hgeometry x y hx hy hli
  have hnot : ∀ b : ℝ, b • y ≠ x := by
    simpa only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons] using (linearIndependent_fin2.1 hli).2
  have hxy : x ≠ y := by intro he; exact hnot 1 (by simpa using he.symm)
  have hr : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hint : (∫⁻ θ in Set.Icc (0 : ℝ) 1, nn (‖segment x y θ‖⁻¹)) ≤
      nn (C*‖x-y‖⁻¹*(1+Real.log (1+‖x-y‖/segmentLineHeight x y))) := by
    simpa only [ha] using hbound (segmentLineHeight x y) ‖x-y‖ hh hr a
  refine ⟨hh,hint,?_⟩
  unfold B₀
  calc
    _ ≤ nn (‖x-y‖⁻¹)*nn (C*‖x-y‖⁻¹*(1+Real.log (1+‖x-y‖/segmentLineHeight x y))) :=
      mul_le_mul_right hint _
    _ = _ := by
      rw [nn,nn,← ENNReal.ofReal_mul (by positivity : 0 ≤ ‖x-y‖⁻¹)]
      congr 1
      field_simp


end HFM.Static

end replay_p03_10

section replay_p03_11
-- MODULE P03SegmentFarDyadicLogBound

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal NNReal
namespace HFM.Static

/-- Far-region shell corollary, with the genuine angular logarithm and
an absolute coefficient independent of integer shell indices and endpoints. -/
private theorem segment_kernel_far_dyadic_log_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (i j : ℤ) (x y : E),
      x ∈ segmentDyadicShell i → y ∈ segmentDyadicShell j →
      LinearIndependent ℝ ![x, y] → max ‖x‖ ‖y‖ / 2 ≤ ‖x - y‖ →
      B₀ x y ≤ nn (C * ((max (segmentDyadicScale i) (segmentDyadicScale j)) ^ 2)⁻¹ *
        (1 + |((i - j : ℤ) : ℝ)|) * segmentAngularLog (unit x) (unit y)) := by
  obtain ⟨C,hC,hline⟩ := segment_kernel_line_log_bound
  have hlog_numeric : ∃ A : ℝ, 0 < A ∧ ∀ (i j : ℤ) (u v r s : ℝ),
      segmentDyadicScale i ≤ u → u < 2*segmentDyadicScale i →
      segmentDyadicScale j ≤ v → v < 2*segmentDyadicScale j →
      0 < r → r ≤ u+v → 0 < s → s ≤ 1 →
      1+Real.log (1+r/(s*u*v/r)) ≤
        A*(1+|((i-j:ℤ):ℝ)|)*(1+Real.log s⁻¹) := by
    refine ⟨20, by norm_num, ?_⟩
    intro i j u v r s hui hui' hvj hvj' hr hru hs hs1
    let I := segmentDyadicScale i
    let J := segmentDyadicScale j
    let D : ℝ := (2:ℝ)^|i-j|
    have hI : 0 < I := by dsimp [I,segmentDyadicScale]; positivity
    have hJ : 0 < J := by dsimp [J,segmentDyadicScale]; positivity
    have hu : 0 < u := hI.trans_le hui
    have hv : 0 < v := hJ.trans_le hvj
    have hD : 1 ≤ D := one_le_zpow₀ (by norm_num) (abs_nonneg (i-j))
    have hratio : I ≤ D*J ∧ J ≤ D*I := by
      have h1 : (2:ℝ)^(i-j) ≤ D := zpow_le_zpow_right₀ (by norm_num) (le_abs_self (i-j))
      have h2 : (2:ℝ)^(j-i) ≤ D := zpow_le_zpow_right₀ (by norm_num) (by linarith [neg_le_abs (i-j)])
      rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)] at h1 h2
      constructor
      · exact (div_le_iff₀ hJ).1 h1
      · exact (div_le_iff₀ hI).1 h2
    have hsum : (I+J)^2 ≤ 4*(D*(I*J)) := by
      have h1 := mul_le_mul_of_nonneg_right hratio.1 hI.le
      have h2 := mul_le_mul_of_nonneg_right hratio.2 hJ.le
      have h3 := mul_le_mul_of_nonneg_right hD (mul_pos hI hJ).le
      nlinarith
    have hr2 : r^2 ≤ 16*D*(u*v) := by
      have hrr : r ≤ 2*(I+J) := by dsimp [I,J] at *; linarith
      have huv : I*J ≤ u*v := mul_le_mul hui hvj hJ.le hu.le
      have hd := mul_le_mul_of_nonneg_left huv (show 0 ≤ 16*D by positivity)
      nlinarith [sq_nonneg (2*(I+J)-r)]
    have harg : 1+r/(s*u*v/r) ≤ 17*D/s := by
      have he : r/(s*u*v/r) = r^2/(s*(u*v)) := by field_simp
      rw [he]
      apply (le_div_iff₀ hs).2
      have he2 : (1+r^2/(s*(u*v)))*s = s+r^2/(u*v) := by field_simp
      rw [he2]
      have hb : r^2/(u*v) ≤ 16*D := (div_le_iff₀ (mul_pos hu hv)).2 (by nlinarith [hr2])
      nlinarith
    have hargpos : 0 < 1+r/(s*u*v/r) := by positivity
    have hlog := Real.log_le_log hargpos harg
    have hDp : 0 < D := lt_of_lt_of_le zero_lt_one hD
    rw [Real.log_div (by positivity : 17*D ≠ 0) hs.ne',
      Real.log_mul (by norm_num : (17:ℝ) ≠ 0) hDp.ne'] at hlog
    have hlogD : Real.log D = |((i-j:ℤ):ℝ)| * Real.log 2 := by
      dsimp [D]
      rw [Real.log_zpow,Int.cast_abs]
    rw [hlogD] at hlog
    have h17 : Real.log 17 ≤ 16 := by have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<17); linarith
    have h2 : Real.log 2 ≤ 1 := by have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2); linarith
    have hsinv : 0 ≤ Real.log s⁻¹ := Real.log_nonneg ((one_le_inv₀ hs).2 hs1)
    have hprod := mul_le_mul_of_nonneg_left h2 (abs_nonneg (((i-j:ℤ):ℝ)))
    rw [Real.log_inv] at hsinv ⊢
    have hdabs : 0 ≤ |((i-j:ℤ):ℝ)| := abs_nonneg _
    have hcross := mul_nonneg hdabs hsinv
    nlinarith
  obtain ⟨A,hA,hlog⟩ := hlog_numeric
  refine ⟨4*C*A, by positivity, ?_⟩
  intro i j x y hx hy hli hfar
  have hi : 0 < segmentDyadicScale i := by unfold segmentDyadicScale; positivity
  have hj : 0 < segmentDyadicScale j := by unfold segmentDyadicScale; positivity
  have hxi : segmentDyadicScale i ≤ ‖x‖ := hx.1
  have hxi' : ‖x‖ < 2*segmentDyadicScale i := hx.2
  have hyj : segmentDyadicScale j ≤ ‖y‖ := hy.1
  have hyj' : ‖y‖ < 2*segmentDyadicScale j := hy.2
  have hxpos : 0 < ‖x‖ := hi.trans_le hxi
  have hypos : 0 < ‖y‖ := hj.trans_le hyj
  obtain ⟨hh,hraw,hB⟩ := hline x y hxpos hypos hli
  have hr : 0 < ‖x-y‖ := by
    have hm : 0 < max ‖x‖ ‖y‖ := hxpos.trans_le (le_max_left _ _)
    linarith
  let s := segmentGramSine (unit x) (unit y)
  have hs : 0 < s := by
    change 0 < s*‖x‖*‖y‖/‖x-y‖ at hh
    by_contra hn
    have hn' : s ≤ 0 := le_of_not_gt hn
    have he : s*‖x‖*‖y‖/‖x-y‖ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hn' hxpos.le) hypos.le) hr.le
    linarith
  have hs1 : s ≤ 1 := by
    dsimp [s,segmentGramSine]
    apply Real.sqrt_le_one.2
    nlinarith [sq_nonneg (dot (unit x) (unit y))]
  have hangular : segmentAngularLog (unit x) (unit y) = 1+Real.log s⁻¹ := by
    simp only [segmentAngularLog,show segmentGramSine (unit x) (unit y) = s from rfl,
      if_neg hs.ne']
  have hlogpos : 0 ≤ 1+Real.log s⁻¹ := by
    have hh' : 1 ≤ s⁻¹ := (one_le_inv₀ hs).2 hs1
    linarith [Real.log_nonneg hh']
  have hln := hlog i j ‖x‖ ‖y‖ ‖x-y‖ s hxi hxi' hyj hyj' hr
    (norm_sub_le x y) hs hs1
  have hheight : segmentLineHeight x y = s*‖x‖*‖y‖/‖x-y‖ := rfl
  rw [← hheight] at hln
  let M := max (segmentDyadicScale i) (segmentDyadicScale j)
  have hM : 0 < M := hi.trans_le (le_max_left _ _)
  have hscale : M ≤ max ‖x‖ ‖y‖ := max_le_max hxi hyj
  have hrad : M/2 ≤ ‖x-y‖ := (div_le_div_of_nonneg_right hscale (by norm_num)).trans hfar
  have hinv : (‖x-y‖^2)⁻¹ ≤ 4*(M^2)⁻¹ := by
    have hh' : M^2/4 ≤ ‖x-y‖^2 := by nlinarith
    have hh'' := (inv_le_inv₀ (by positivity : 0 < ‖x-y‖^2) (by positivity : 0 < M^2/4)).2 hh'
    exact hh''.trans_eq (by field_simp)
  have hln0 : 0 ≤ 1+Real.log (1+‖x-y‖/segmentLineHeight x y) := by
    have hp := div_pos hr hh
    linarith [Real.log_nonneg (show 1 ≤ 1+‖x-y‖/segmentLineHeight x y by linarith)]
  apply hB.trans
  apply ENNReal.ofReal_le_ofReal
  rw [hangular]
  change C*(‖x-y‖^2)⁻¹*(1+Real.log (1+‖x-y‖/segmentLineHeight x y)) ≤
    (4*C*A)*(M^2)⁻¹*(1+|((i-j:ℤ):ℝ)|)*(1+Real.log s⁻¹)
  calc
    _ ≤ C*(4*(M^2)⁻¹)*(A*(1+|((i-j:ℤ):ℝ)|)*(1+Real.log s⁻¹)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hinv hC.le) hln hln0 (by positivity)
    _ = _ := by ring

end HFM.Static

end replay_p03_11

section replay_p03_12
-- MODULE P03SegmentExceptionalProductNull


open MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace HFM.Static

private theorem segment_exceptional_product_null :
    (volume.prod volume) segmentExceptional = 0 := by
  classical
  have hmeas : MeasurableSet segmentExceptional := by
    have hli : IsOpen {q : E × E | LinearIndependent ℝ ![q.1, q.2]} :=
      isOpen_setOfPred_linearIndependent.preimage (by fun_prop)
    exact ((isClosed_eq continuous_fst continuous_const).measurableSet.union
      ((isClosed_eq continuous_snd continuous_const).measurableSet.union
      ((isClosed_eq continuous_fst continuous_snd).measurableSet.union
      hli.isClosed_compl.measurableSet)))
  apply Measure.measure_prod_null_of_ae_null hmeas
  filter_upwards [show ∀ᵐ x : E ∂volume, x ≠ 0 from by
    rw [ae_iff]
    simp] with x hx
  have hspan : volume (Submodule.span ℝ ({x} : Set E) : Set E) = 0 := by
    apply Measure.addHaar_submodule
    intro heq
    have hd := finrank_span_le_card (R := ℝ) ({x} : Set E)
    rw [heq] at hd
    norm_num [E, finrank_euclideanSpace] at hd
  apply measure_mono_null (t := (Submodule.span ℝ ({x} : Set E) : Set E)) ?_ hspan
  intro y hy
  change x = 0 ∨ y = 0 ∨ x = y ∨ ¬ LinearIndependent ℝ ![x, y] at hy
  rcases hy with h | h | h | h
  · exact (hx h).elim
  · subst y; exact Submodule.zero_mem _
  · subst y; exact Submodule.subset_span (Set.mem_singleton x)
  · by_contra hn
    apply h
    apply linearIndependent_fin2.mpr
    constructor
    · simpa only [Matrix.cons_val_one, Matrix.cons_val_zero] using
        (show y ≠ 0 from fun hy0 => hn (hy0 ▸ Submodule.zero_mem _))
    · intro a ha
      change a • y = x at ha
      by_cases ha0 : a = 0
      · simp only [ha0, zero_smul] at ha
        exact hx ha.symm
      · apply hn
        exact (Submodule.smul_mem_iff _ ha0).mp
          (show a • y ∈ Submodule.span ℝ ({x} : Set E) from by
            rw [ha]
            exact Submodule.subset_span (Set.mem_singleton x))

end HFM.Static

end replay_p03_12

section replay_p03_13
-- MODULE P03SegmentShellPartition


open MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace HFM.Static

private theorem segment_shell_partition :
    (∀ i : ℤ, MeasurableSet (segmentDyadicShell i)) ∧ MeasurableSet segmentNear ∧
    Pairwise (fun i j : ℤ => Disjoint (segmentDyadicShell i) (segmentDyadicShell j)) ∧
    (⋃ i : ℤ, segmentDyadicShell i) = ({0} : Set E)ᶜ := by
  have hp (i : ℤ) : 0 < (2 : ℝ) ^ i := zpow_pos (by norm_num) i
  have hs (i : ℤ) : (2 : ℝ) ^ (i + 1) = 2 * (2 : ℝ) ^ i := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_lt continuous_norm.measurable measurable_const)
  · exact (isOpen_lt (continuous_fst.sub continuous_snd).norm
      ((continuous_fst.norm.max continuous_snd.norm).div_const 2)).measurableSet
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    change (2 : ℝ)^i ≤ ‖x‖ ∧ ‖x‖ < 2 * (2 : ℝ)^i at hxi
    change (2 : ℝ)^j ≤ ‖x‖ ∧ ‖x‖ < 2 * (2 : ℝ)^j at hxj
    rcases lt_or_gt_of_ne hij with hij | hji
    · have hle : i + 1 ≤ j := by omega
      have hh : (2 : ℝ)^(i+1) ≤ (2 : ℝ)^j := zpow_le_zpow_right₀ (by norm_num) hle
      rw [hs] at hh
      linarith [hxi.2, hxj.1]
    · have hle : j + 1 ≤ i := by omega
      have hh : (2 : ℝ)^(j+1) ≤ (2 : ℝ)^i := zpow_le_zpow_right₀ (by norm_num) hle
      rw [hs] at hh
      linarith [hxj.2, hxi.1]
  · ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      have hn : 0 < ‖x‖ := lt_of_lt_of_le (hp i) hi.1
      simpa using (norm_pos_iff.mp hn)
    · intro hx
      have hx0 : x ≠ 0 := by simpa using hx
      obtain ⟨i, hi⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr hx0) (by norm_num : (1:ℝ)<2)
      apply Set.mem_iUnion.mpr
      refine ⟨i, hi.1, ?_⟩
      simpa only [segmentDyadicScale, hs] using hi.2


end HFM.Static

end replay_p03_13

section replay_p03_14
-- MODULE P03SegmentKernelMeasurable

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal NNReal
namespace HFM.Static

/-- Joint measurability of the original extended segment kernel. -/
private theorem segment_kernel_measurable :
    Measurable (fun q : E × E => B₀ q.1 q.2) := by
  have hs : Continuous (fun p : (E × E) × ℝ => segment p.1.1 p.1.2 p.2) := by
    unfold segment
    fun_prop
  have hi : Measurable (fun p : (E × E) × ℝ => nn (‖segment p.1.1 p.1.2 p.2‖⁻¹)) :=
    ENNReal.measurable_ofReal.comp hs.norm.measurable.inv
  have hint : Measurable (fun q : E × E =>
      ∫⁻ θ in Set.Icc (0 : ℝ) 1, nn (‖segment q.1 q.2 θ‖⁻¹)) :=
    hi.lintegral_prod_right'
  have hd : Measurable (fun q : E × E => nn (‖q.1-q.2‖⁻¹)) :=
    ENNReal.measurable_ofReal.comp (measurable_fst.sub measurable_snd).norm.inv
  exact hd.mul hint


end HFM.Static

end replay_p03_14

section replay_p03_15
-- MODULE P03WeightedSegmentKernelMeasurable

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal NNReal
namespace HFM.Static

/-- Joint measurability of the actual product-weighted extended kernel. -/
private theorem weighted_segment_kernel_measurable (σ τ : ℝ) :
    Measurable (fun q : E × E => weightedSegmentKernel σ τ q.1 q.2) := by
  have hw : Measurable (fun q : E × E => nn (‖q.1‖ ^ σ * ‖q.2‖ ^ τ)) := by
    exact ENNReal.measurable_ofReal.comp
      ((measurable_fst.norm.pow_const σ).mul (measurable_snd.norm.pow_const τ))
  exact hw.mul segment_kernel_measurable


end HFM.Static

end replay_p03_15

section replay_p03_16
-- MODULE P03PolarShellBound

open MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace HFM.Static

private theorem segment_polar_shell_bound (σ τ : ℝ)
    (hσ : 0 < σ) (hτ : 0 < τ) (hs : σ + τ = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ U W : E → ℝ,
      AEMeasurable U volume → AEMeasurable W volume →
      (∀ x, 0 ≤ U x) → (∀ x, 0 ≤ W x) →
      eLpNorm U (4 / 3 : ℝ≥0∞) volume < ⊤ →
      eLpNorm W (4 / 3 : ℝ≥0∞) volume < ⊤ → ∀ i j : ℤ,
      segmentRegionIntegral σ τ U W (segmentShellPair i j) ≤
        nn (C * segmentShellCoefficient σ τ i j) * segmentShellNorm U i * segmentShellNorm W j := by
  have hangular : ∃ A : ℝ, 0 < A ∧ ∀ (U W : E → ℝ),
      AEMeasurable U volume → AEMeasurable W volume →
      (∀ x, 0 ≤ U x) → (∀ y, 0 ≤ W y) →
      eLpNorm U (4/3 : ℝ≥0∞) volume < ⊤ →
      eLpNorm W (4/3 : ℝ≥0∞) volume < ⊤ → ∀ i j : ℤ,
      (∫⁻ q : E × E in segmentDyadicShell i ×ˢ segmentDyadicShell j,
        nn (U q.1 * W q.2) * nn (segmentAngularLog (unit q.1) (unit q.2))) ≤
      nn (A * segmentDyadicScale i ^ (3/4 : ℝ) * segmentDyadicScale j ^ (3/4 : ℝ)) *
        segmentShellNorm U i * segmentShellNorm W j := by
    exact segment_unit_angular_shell_bilinear
  obtain ⟨A,hA,hangular⟩ := hangular
  obtain ⟨B,hB,hkernel⟩ := segment_kernel_far_dyadic_log_bound
  refine ⟨2*A*B, by positivity, ?_⟩
  intro U W hU hW hUn hWn hUf hWf i j
  let I := segmentDyadicScale i
  let J := segmentDyadicScale j
  let L := max I J
  let d : ℝ := 1 + |((i-j : ℤ) : ℝ)|
  let T : ℝ := 2 * I ^ σ * J ^ τ * B * (L^2)⁻¹ * d
  have hI : 0 < I := by dsimp [I, segmentDyadicScale]; positivity
  have hJ : 0 < J := by dsimp [J, segmentDyadicScale]; positivity
  have hL : 0 < L := lt_of_lt_of_le hI (le_max_left _ _)
  have hd : 0 < d := by dsimp [d]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hweights (x y : E) (hx : x ∈ segmentDyadicShell i)
      (hy : y ∈ segmentDyadicShell j) :
      ‖x‖ ^ σ * ‖y‖ ^ τ ≤ 2 * I ^ σ * J ^ τ := by
    have hxp : 0 ≤ ‖x‖ := norm_nonneg x
    have hyp : 0 ≤ ‖y‖ := norm_nonneg y
    have h1 := Real.rpow_le_rpow hxp hx.2.le hσ.le
    have h2 := Real.rpow_le_rpow hyp hy.2.le hτ.le
    change ‖x‖ ^ σ ≤ (2*I)^σ at h1
    change ‖y‖ ^ τ ≤ (2*J)^τ at h2
    rw [Real.mul_rpow (by norm_num) hI.le] at h1
    rw [Real.mul_rpow (by norm_num) hJ.le] at h2
    have htwo : (2:ℝ)^σ * (2:ℝ)^τ ≤ 2 := by
      rw [← Real.rpow_add (by norm_num), hs]
      simpa using (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by norm_num : (1/2:ℝ) ≤ 1))
    calc
      _ ≤ ((2:ℝ)^σ * I^σ) * ((2:ℝ)^τ * J^τ) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hyp τ) (by positivity)
      _ = ((2:ℝ)^σ * (2:ℝ)^τ) * (I^σ * J^τ) := by ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right htwo (show 0 ≤ I^σ*J^τ by positivity)]
  obtain ⟨hm, hn, _, _⟩ := segment_shell_partition
  have hset : MeasurableSet (segmentShellPair i j) := ((hm i).prod (hm j)).inter hn.compl
  have hex : ∀ᵐ q : E × E ∂volume, q ∉ segmentExceptional := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_mem_eq]
    rw [Measure.volume_eq_prod]
    exact segment_exceptional_product_null
  have hmajor : segmentRegionIntegral σ τ U W (segmentShellPair i j) ≤
      nn T * (∫⁻ q : E × E in segmentDyadicShell i ×ˢ segmentDyadicShell j,
        nn (U q.1 * W q.2) * nn (segmentAngularLog (unit q.1) (unit q.2))) := by
    calc
      _ ≤ ∫⁻ q : E × E in segmentShellPair i j,
          nn T * (nn (U q.1 * W q.2) * nn (segmentAngularLog (unit q.1) (unit q.2))) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hset, ae_restrict_of_ae hex] with q hq he
        have hli : LinearIndependent ℝ ![q.1,q.2] := by
          by_contra h
          exact he (Or.inr (Or.inr (Or.inr h)))
        have hk := hkernel i j q.1 q.2 hq.1.1 hq.1.2 hli
          (le_of_not_gt hq.2)
        have hw := hweights q.1 q.2 hq.1.1 hq.1.2
        have hh : nn (‖q.1‖ ^ σ * ‖q.2‖ ^ τ) * B₀ q.1 q.2 ≤
            nn T * nn (segmentAngularLog (unit q.1) (unit q.2)) := by
          calc
            _ ≤ nn (2*I^σ*J^τ) * nn (B*(L^2)⁻¹*d*segmentAngularLog (unit q.1) (unit q.2)) :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal hw) hk
            _ = _ := by
              unfold nn
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hT]
              congr 1
              dsimp [T]
              ring
        change nn (U q.1 * W q.2) *
          (nn (‖q.1‖ ^ σ * ‖q.2‖ ^ τ) * B₀ q.1 q.2) ≤ _
        simpa only [mul_assoc, mul_left_comm] using mul_le_mul_right hh (nn (U q.1*W q.2))
      _ = nn T * (∫⁻ q : E × E in segmentShellPair i j,
          nn (U q.1 * W q.2) * nn (segmentAngularLog (unit q.1) (unit q.2))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
        apply mul_le_mul_right
        exact lintegral_mono_set Set.inter_subset_left
  have hang := hangular U W hU hW hUn hWn hUf hWf i j
  have hcoeff : nn T * nn (A * I^(3/4:ℝ) * J^(3/4:ℝ)) =
      nn ((2*A*B) * segmentShellCoefficient σ τ i j) := by
    unfold nn
    rw [← ENNReal.ofReal_mul hT]
    congr 1
    dsimp [T, segmentShellCoefficient, I, J, L, d]
    rw [Real.rpow_add hI, Real.rpow_add hJ]
    ring
  exact hmajor.trans ((mul_le_mul_right hang (nn T)).trans_eq
    (by rw [← mul_assoc, ← mul_assoc, hcoeff]))


end HFM.Static

end replay_p03_16

section replay_p03_17
-- MODULE P03SegmentShellNormMass

open MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace HFM.Static

private theorem segment_shell_norm_mass (U : E → ℝ) (hU : AEMeasurable U volume)
    (hfin : eLpNorm U (4 / 3 : ℝ≥0∞) volume < ⊤) :
    (∑' i : ℤ, (segmentShellNorm U i) ^ (4 / 3 : ℝ)) =
      (eLpNorm U (4 / 3 : ℝ≥0∞) volume) ^ (4 / 3 : ℝ) ∧
    (∑' i : ℤ, (segmentShellNorm U i)^2) ^ (1 / 2 : ℝ) ≤
      eLpNorm U (4 / 3 : ℝ≥0∞) volume := by
  have _ := hU
  have _ := hfin
  obtain ⟨hm, _, hd, hc⟩ := segment_shell_partition
  have hp (μ : Measure E) :
      eLpNorm U (4 / 3 : ℝ≥0∞) μ ^ (4 / 3 : ℝ) =
        ∫⁻ x, ‖U x‖ₑ ^ (4 / 3 : ℝ) ∂μ := by
    simpa using (eLpNorm_nnreal_pow_eq_lintegral
      (f := U) (μ := μ) (p := (4 / 3 : ℝ≥0)) (by norm_num))
  have hmass : (∑' i : ℤ, segmentShellNorm U i ^ (4 / 3 : ℝ)) =
      eLpNorm U (4 / 3 : ℝ≥0∞) volume ^ (4 / 3 : ℝ) := by
    simp only [segmentShellNorm, hp]
    rw [← lintegral_iUnion hm hd, hc, restrict_compl_singleton]
  refine ⟨hmass, ?_⟩
  have hle (i : ℤ) : segmentShellNorm U i ≤ eLpNorm U (4 / 3 : ℝ≥0∞) volume :=
    eLpNorm_restrict_le _ _ _ _
  have hsplit (a : ℝ≥0∞) : a ^ (2 : ℝ) = a ^ (4/3 : ℝ) * a ^ (2/3 : ℝ) := by
    rw [← ENNReal.rpow_add_of_nonneg (4/3) (2/3) (by norm_num : (0:ℝ) ≤ 4/3)
      (by norm_num : (0:ℝ) ≤ 2/3)]
    norm_num
  have hh : (∑' i : ℤ, segmentShellNorm U i ^ (2 : ℝ)) ≤
      eLpNorm U (4 / 3 : ℝ≥0∞) volume ^ (2 : ℝ) := by
    calc
      _ ≤ ∑' i : ℤ, segmentShellNorm U i ^ (4/3 : ℝ) *
          eLpNorm U (4 / 3 : ℝ≥0∞) volume ^ (2/3 : ℝ) := by
        apply ENNReal.tsum_le_tsum
        intro i
        rw [hsplit]
        exact mul_le_mul_right (ENNReal.rpow_le_rpow (hle i) (by norm_num)) _
      _ = _ := by rw [ENNReal.tsum_mul_right, hmass, ← hsplit]
  have hh' := ENNReal.rpow_le_rpow hh (by norm_num : (0:ℝ) ≤ 1/2)
  rw [← ENNReal.rpow_mul] at hh'
  norm_num at hh'
  simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl,
    ENNReal.rpow_natCast] using hh'

end HFM.Static

end replay_p03_17

section replay_p03_18
-- MODULE P03IntegralNearFarPartition

open MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace HFM.Static

private theorem segment_integral_near_far_partition (σ τ : ℝ) (U W : E → ℝ)
    (hU : AEMeasurable U volume) (hW : AEMeasurable W volume)
    (hUn : ∀ x, 0 ≤ U x) (hWn : ∀ x, 0 ≤ W x) :
    (∫⁻ x : E, ∫⁻ y : E, nn (U x * W y * ‖x‖ ^ σ * ‖y‖ ^ τ) * B₀ x y) =
      segmentRegionIntegral σ τ U W Set.univ ∧
    segmentRegionIntegral σ τ U W Set.univ =
      segmentRegionIntegral σ τ U W segmentNear + segmentRegionIntegral σ τ U W segmentNearᶜ ∧
    segmentRegionIntegral σ τ U W segmentNearᶜ =
      ∑' i : ℤ, ∑' j : ℤ, segmentRegionIntegral σ τ U W (segmentShellPair i j) := by
  let F : E × E → ℝ≥0∞ := fun q => nn (U q.1 * W q.2) *
    weightedSegmentKernel σ τ q.1 q.2
  have hF : AEMeasurable F (volume.prod volume) :=
    ((ENNReal.measurable_ofReal.comp_aemeasurable
      (hU.comp_fst.mul hW.comp_snd)).mul
      (weighted_segment_kernel_measurable σ τ).aemeasurable)
  obtain ⟨hm, hn, hd, hc⟩ := segment_shell_partition
  have hfirst : (∫⁻ x : E, ∫⁻ y : E,
      nn (U x * W y * ‖x‖ ^ σ * ‖y‖ ^ τ) * B₀ x y) =
      segmentRegionIntegral σ τ U W Set.univ := by
    rw [segmentRegionIntegral, Measure.restrict_univ]
    change _ = ∫⁻ q, F q ∂(volume.prod volume)
    rw [lintegral_prod _ hF]
    apply lintegral_congr
    intro x
    apply lintegral_congr
    intro y
    dsimp [F, weightedSegmentKernel, nn]
    rw [mul_assoc (U x * W y) (‖x‖ ^ σ) (‖y‖ ^ τ),
      ENNReal.ofReal_mul (mul_nonneg (hUn x) (hWn y)), mul_assoc]
  refine ⟨hfirst, ?_, ?_⟩
  · simpa only [segmentRegionIntegral, Measure.restrict_univ, F, MeasureTheory.Measure.volume_eq_prod] using
      (lintegral_add_compl (μ := volume.prod volume) F hn).symm
  · have hms (k : ℤ × ℤ) : MeasurableSet (segmentShellPair k.1 k.2) :=
      ((hm k.1).prod (hm k.2)).inter hn.compl
    have hds : Pairwise (fun k l : ℤ × ℤ =>
        Disjoint (segmentShellPair k.1 k.2) (segmentShellPair l.1 l.2)) := by
      intro k l hkl
      apply Set.disjoint_left.mpr
      intro q hq hq'
      have heq : k = l := by
        apply Prod.ext
        · by_contra h
          exact Set.disjoint_left.mp (hd h) hq.1.1 hq'.1.1
        · by_contra h
          exact Set.disjoint_left.mp (hd h) hq.1.2 hq'.1.2
      exact hkl heq
    have hcover : (⋃ k : ℤ × ℤ, segmentShellPair k.1 k.2) =
        (({0} : Set E)ᶜ ×ˢ ({0} : Set E)ᶜ) ∩ segmentNearᶜ := by
      ext q
      simp only [Set.mem_iUnion, segmentShellPair, Set.mem_inter_iff, Set.mem_prod]
      constructor
      · rintro ⟨⟨i,j⟩, ⟨hi,hj⟩, hnear⟩
        exact ⟨⟨by rw [← hc]; exact Set.mem_iUnion.mpr ⟨i,hi⟩,
          by rw [← hc]; exact Set.mem_iUnion.mpr ⟨j,hj⟩⟩, hnear⟩
      · rintro ⟨⟨hi,hj⟩, hnear⟩
        rw [← hc] at hi hj
        obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hi
        obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hj
        exact ⟨(i,j), ⟨hi,hj⟩, hnear⟩
    have hfull : (volume.prod volume).restrict
        (({0} : Set E)ᶜ ×ˢ ({0} : Set E)ᶜ) = volume.prod volume := by
      simp only [← Measure.prod_restrict, restrict_compl_singleton]
    have hres : (volume.prod volume).restrict (⋃ k : ℤ × ℤ,
        segmentShellPair k.1 k.2) = (volume.prod volume).restrict segmentNearᶜ := by
      rw [hcover, Set.inter_comm, ← Measure.restrict_restrict hn.compl, hfull]
    change (∫⁻ q in segmentNearᶜ, F q ∂(volume.prod volume)) = _
    rw [← hres, lintegral_iUnion hms hds]
    exact ENNReal.tsum_prod'


end HFM.Static

end replay_p03_18

section replay_p03_19
-- MODULE P03WeightedSegmentNearBound

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal NNReal
namespace HFM.Static

/-- Uniform near-region pointwise bound, with one absolute constant
chosen before the positive exponents whose sum is exactly one half. -/
private theorem weighted_segment_kernel_near_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ σ τ : ℝ, 0 < σ → 0 < τ → σ + τ = 1 / 2 →
      ∀ x y : E, x ≠ y → ‖x - y‖ < max ‖x‖ ‖y‖ / 2 →
        weightedSegmentKernel σ τ x y ≤ nn (C * ‖x - y‖ ^ (-3 / 2 : ℝ)) := by
  refine ⟨2, by norm_num, ?_⟩
  intro σ τ hσ hτ hsum x y hxy hnear
  let r := ‖x-y‖
  let R := max ‖x‖ ‖y‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hR : 0 < R := by change r < R/2 at hnear; linarith
  have hrR : r ≤ R := by change r < R/2 at hnear; linarith
  have hseg : ∀ θ ∈ Set.Icc (0 : ℝ) 1, R/2 ≤ ‖segment x y θ‖ := by
    intro θ hθ
    have hx : ‖x‖ ≤ ‖segment x y θ‖+r := by
      have he : segment x y θ-x = θ • (y-x) := by unfold segment; module
      have hd : ‖segment x y θ-x‖ ≤ r := by
        rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg hθ.1,norm_sub_rev]
        change θ*r ≤ r
        nlinarith [hθ.2]
      exact (norm_le_norm_sub_add x (segment x y θ)).trans (by rw [norm_sub_rev] at hd; linarith)
    have hy : ‖y‖ ≤ ‖segment x y θ‖+r := by
      have he : segment x y θ-y = (1-θ) • (x-y) := by unfold segment; module
      have hd : ‖segment x y θ-y‖ ≤ r := by
        rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [hθ.2])]
        change (1-θ)*r ≤ r
        nlinarith [hθ.1]
      exact (norm_le_norm_sub_add y (segment x y θ)).trans (by rw [norm_sub_rev] at hd; linarith)
    have hm : R ≤ ‖segment x y θ‖+r := max_le hx hy
    change r < R/2 at hnear
    linarith
  have hint : (∫⁻ θ in Set.Icc (0 : ℝ) 1, nn (‖segment x y θ‖⁻¹)) ≤ nn (2/R) := by
    calc
      _ ≤ ∫⁻ θ in Set.Icc (0 : ℝ) 1, nn (2/R) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
        apply ENNReal.ofReal_le_ofReal
        have hs := hseg θ hθ
        have hspos : 0 < ‖segment x y θ‖ := by linarith
        have hi := (inv_le_inv₀ hspos (by positivity : 0 < R/2)).2 hs
        exact hi.trans_eq (by field_simp)
      _ = _ := by simp [nn]
  have hw : ‖x‖^σ*‖y‖^τ ≤ R^(1/2:ℝ) := by
    calc
      _ ≤ R^σ*R^τ := mul_le_mul
        (Real.rpow_le_rpow (norm_nonneg _) (le_max_left _ _) hσ.le)
        (Real.rpow_le_rpow (norm_nonneg _) (le_max_right _ _) hτ.le)
        (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hR.le _)
      _ = _ := by rw [← Real.rpow_add hR,hsum]
  have hp : R^(1/2:ℝ)*(2/R) = 2*R^(-1/2:ℝ) := by
    have he := Real.rpow_add hR (1/2:ℝ) (-1:ℝ)
    norm_num only [Real.rpow_neg_one] at he
    rw [show (-1/2 : ℝ) = -(1/2 : ℝ) by ring, he]
    ring
  have hkernel : (‖x‖^σ*‖y‖^τ) * (r⁻¹*(2/R)) ≤ 2*r^(-3/2:ℝ) := by
    have hpow : R^(-1/2:ℝ) ≤ r^(-1/2:ℝ) :=
      Real.rpow_le_rpow_of_nonpos hr hrR (by norm_num)
    have he : r⁻¹*r^(-1/2:ℝ) = r^(-3/2:ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hr]
      norm_num
    calc
      _ ≤ R^(1/2:ℝ)*(r⁻¹*(2/R)) := mul_le_mul_of_nonneg_right hw (by positivity)
      _ = 2*r⁻¹*R^(-1/2:ℝ) := by nlinarith [congrArg (fun a : ℝ => r⁻¹*a) hp]
      _ ≤ 2*r⁻¹*r^(-1/2:ℝ) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by rw [mul_assoc,he]
  unfold weightedSegmentKernel B₀
  calc
    _ ≤ nn (‖x‖^σ*‖y‖^τ) * (nn r⁻¹ * nn (2/R)) :=
      mul_le_mul_right (mul_le_mul_right hint _) _
    _ = nn ((‖x‖^σ*‖y‖^τ)*(r⁻¹*(2/R))) := by
      simp only [nn,ENNReal.ofReal_mul (by positivity : 0 ≤ r⁻¹),
        ENNReal.ofReal_mul (by positivity : 0 ≤ ‖x‖^σ*‖y‖^τ)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hkernel


end HFM.Static

end replay_p03_19

section replay_p03_20
-- MODULE HFM.P03HLSOperatorData

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal
namespace HFM.Static.HLS

private def positivePart (f : E → ℝ) (x : E) : ℝ≥0∞ := nn (f x)
private def kernel (z : E) : ℝ≥0∞ := nn (‖z‖ ^ (-3 / 2 : ℝ))
private def ballMass (f : E → ℝ) (x : E) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Metric.ball x r, positivePart f y
private def maximal (f : E → ℝ) (x : E) : ℝ≥0∞ :=
  ⨆ q : {q : ℚ // 0 < q}, ballMass f x (q.val : ℝ) / volume (Metric.ball x (q.val : ℝ))
private def potential (f : E → ℝ) (x : E) : ℝ≥0∞ :=
  ∫⁻ y : E, positivePart f y * kernel (x - y)
private def lpNorm (f : E → ℝ) : ℝ≥0∞ := eLpNorm f (4 / 3 : ℝ≥0∞) volume
private def powerMass (f : E → ℝ) : ℝ≥0∞ := ∫⁻ x : E, positivePart f x ^ (4 / 3 : ℝ)
private def unitBallVolume : ℝ := volume.real (Metric.ball (0 : E) 1)

end HFM.Static.HLS

end replay_p03_20

section replay_p03_21
-- MODULE HLSVolumeBallScaling

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal
namespace HFM.Static.HLS

private theorem volume_ball_scaling :
    0 < unitBallVolume ∧ ∀ (x : E) (r : ℝ), 0 < r →
      volume (Metric.ball x r) = nn (unitBallVolume * r ^ 3) ∧
      0 < volume (Metric.ball x r) ∧ volume (Metric.ball x r) < ⊤ := by
  have hc : 0 < Real.pi * 4 / 3 := by positivity
  have hu : unitBallVolume = Real.pi * 4 / 3 := by
    unfold unitBallVolume Measure.real
    rw [EuclideanSpace.volume_ball_fin_three]
    norm_num [ENNReal.toReal_ofReal hc.le]
  refine ⟨by rw [hu]; exact hc, ?_⟩
  intro x r hr
  have hb : volume (Metric.ball x r) = nn (unitBallVolume * r ^ 3) := by
    rw [EuclideanSpace.volume_ball_fin_three, hu]
    unfold nn
    rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (pow_nonneg hr.le 3)]
    congr 1
    ring
  refine ⟨hb, ?_, ?_⟩
  · rw [hb, nn, ENNReal.ofReal_pos, hu]
    positivity
  · rw [hb]
    exact ENNReal.ofReal_lt_top

end HFM.Static.HLS

end replay_p03_21

section replay_p03_22
-- MODULE HLSBallMassMaximal

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal
namespace HFM.Static.HLS

/-- Full real-radius mass comparison with the rational-radius maximal operator. -/
private theorem ballMass_le_maximal (f : E → ℝ) (hf : Measurable f)
    (hn : ∀ x, 0 ≤ f x) (x : E) (r : ℝ) (hr : 0 < r) :
    ballMass f x r ≤ nn (8 * unitBallVolume * r ^ 3) * maximal f x := by
  have _ := hf
  have _ := hn
  obtain ⟨q,hrq,hqr⟩ := exists_rat_btwn (show r < 2*r by linarith)
  have hq : (0:ℚ) < q := by exact_mod_cast (hr.trans hrq)
  let Q : {q : ℚ // 0 < q} := ⟨q,hq⟩
  have hvol := volume_ball_scaling.2 x (q:ℝ) (hr.trans hrq)
  have hrat : ballMass f x (q:ℝ) / volume (Metric.ball x (q:ℝ)) ≤ maximal f x :=
    le_iSup (fun q : {q : ℚ // 0 < q} => ballMass f x (q.val:ℝ) / volume (Metric.ball x (q.val:ℝ))) Q
  have hb : ballMass f x (q:ℝ) ≤ volume (Metric.ball x (q:ℝ))*maximal f x := by
    exact (ENNReal.div_le_iff hvol.2.1.ne' hvol.2.2.ne).1 hrat |>.trans_eq (mul_comm _ _)
  have hvolbound : volume (Metric.ball x (q:ℝ)) ≤ nn (8*unitBallVolume*r^3) := by
    rw [hvol.1]
    apply ENNReal.ofReal_le_ofReal
    have hpow : (q:ℝ)^3 ≤ (2*r)^3 := pow_le_pow_left₀ (hr.trans hrq).le hqr.le 3
    have hm := mul_le_mul_of_nonneg_left hpow volume_ball_scaling.1.le
    nlinarith
  calc
    _ ≤ ballMass f x (q:ℝ) := lintegral_mono_set (Metric.ball_subset_ball hrq.le)
    _ ≤ volume (Metric.ball x (q:ℝ))*maximal f x := hb
    _ ≤ _ := mul_le_mul_left hvolbound _

end HFM.Static.HLS

end replay_p03_22

section replay_p03_23
-- MODULE Tail

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal
namespace HFM.Static.HLS

private lemma radial_tail (δ : ℝ) (hδ : 0 < δ) :
    (∫⁻ z : E, ENNReal.ofReal ((Ici δ).indicator (fun r : ℝ => r ^ (-6 : ℝ)) ‖z‖)) =
      nn (unitBallVolume * δ ^ (-3 : ℝ)) := by
  let f : ℝ → ℝ := (Ici δ).indicator (fun r => r ^ (-6 : ℝ))
  have hf : ∀ r : ℝ, r ^ (Module.finrank ℝ E - 1) • f r =
      (Ici δ).indicator (fun r : ℝ => r ^ (-4 : ℝ)) r := by
    intro r
    by_cases hr : δ ≤ r
    · have rp : 0 < r := hδ.trans_le hr
      norm_num [f, hr, E, finrank_euclideanSpace, smul_eq_mul]
      field_simp
    · simp [f, hr]
  have hi : IntegrableOn (fun r : ℝ => r ^ (-4 : ℝ)) (Ici δ) :=
    (integrableOn_congr_set_ae Ioi_ae_eq_Ici).mp
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hδ)
  have hir : Integrable (fun z : E => f ‖z‖) := by
    rw [integrable_fun_norm_addHaar volume]
    simp_rw [hf]
    exact ((integrable_indicator_iff measurableSet_Ici).mpr hi).integrableOn
  rw [← ofReal_integral_eq_lintegral_ofReal hir]
  · rw [integral_fun_norm_addHaar volume f]
    simp_rw [hf]
    rw [integral_indicator measurableSet_Ici]
    rw [Measure.restrict_restrict measurableSet_Ici]
    have hset : Ici δ ∩ Ioi (0 : ℝ) = Ici δ := by
      ext r
      simp only [mem_inter_iff, mem_Ici, mem_Ioi, and_iff_left_iff_imp]
      exact fun hr => hδ.trans_le hr
    rw [hset, ← setIntegral_congr_set Ioi_ae_eq_Ici]
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) hδ]
    simp only [show Module.finrank ℝ E = 3 by simp [E], nsmul_eq_mul, smul_eq_mul]
    change ENNReal.ofReal ((3 : ℝ) * (unitBallVolume *
      (-δ ^ ((-4 : ℝ) + 1) / ((-4 : ℝ) + 1)))) = nn (unitBallVolume * δ ^ (-3 : ℝ))
    congr 1
    norm_num
    ring
  · exact Filter.Eventually.of_forall fun z => by
      dsimp [f]
      exact indicator_nonneg (fun r hr => Real.rpow_nonneg (hδ.le.trans hr) _) _

/-- Fourth power of the exact kernel outside a positive cutoff. -/
private theorem kernel_fourth_power_far_tail :
    ∃ D : ℝ, 0 < D ∧ ∀ (x : E) (δ : ℝ), 0 < δ →
      (∫⁻ y in {y : E | δ ≤ ‖x - y‖}, kernel (x - y) ^ 4) ≤
        nn (D * δ ^ (-3 : ℝ)) := by
  have hc : 0 ≤ unitBallVolume := ENNReal.toReal_nonneg
  refine ⟨unitBallVolume + 1, by linarith, ?_⟩
  intro x δ hδ
  have hk (z : E) :
      ({z : E | δ ≤ ‖z‖}.indicator (fun z => kernel z ^ 4)) z =
      ENNReal.ofReal ((Ici δ).indicator (fun r : ℝ => r ^ (-6 : ℝ)) ‖z‖) := by
    by_cases hz : δ ≤ ‖z‖
    · rw [indicator_of_mem (show z ∈ {z : E | δ ≤ ‖z‖} from hz)]
      rw [indicator_of_mem (show ‖z‖ ∈ Ici δ from hz)]
      simp only [kernel, nn]
      rw [← ENNReal.ofReal_pow, ← Real.rpow_natCast (‖z‖ ^ (-3 / 2 : ℝ)) 4,
        ← Real.rpow_mul (norm_nonneg z)]
      · norm_num
      · exact Real.rpow_nonneg (norm_nonneg z) _
    · simp [hz, nn, kernel]
  have htrans :
      (∫⁻ y in {y : E | δ ≤ ‖x - y‖}, kernel (x - y) ^ 4) =
      ∫⁻ z : E, ENNReal.ofReal ((Ici δ).indicator (fun r : ℝ => r ^ (-6 : ℝ)) ‖z‖) := by
    have hm : MeasurableSet {y : E | δ ≤ ‖x-y‖} :=
      measurableSet_le measurable_const ((measurable_const.sub measurable_id).norm)
    rw [← lintegral_indicator hm]
    calc
      _ = ∫⁻ y : E, ({z : E | δ ≤ ‖z‖}.indicator (fun z => kernel z ^ 4)) (x-y) := by
        apply lintegral_congr
        intro y
        by_cases hy : δ ≤ ‖x-y‖ <;> simp [hy]
      _ = ∫⁻ z : E, ({z : E | δ ≤ ‖z‖}.indicator (fun z => kernel z ^ 4)) z :=
        lintegral_sub_left_eq_self _ x
      _ = _ := lintegral_congr hk
  rw [htrans, radial_tail δ hδ]
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right (by linarith : unitBallVolume ≤ unitBallVolume + 1)
    (Real.rpow_nonneg hδ.le _)

end HFM.Static.HLS

end replay_p03_23

section replay_p03_24
-- MODULE P03PotentialCutoff

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal
namespace HFM.Static.HLS

private theorem potential_cutoff_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ f : E → ℝ, Measurable f → (∀ x, 0 ≤ f x) →
      lpNorm f < ⊤ → ∀ δ : ℝ, 0 < δ → ∀ x : E,
      potential f x ≤ nn (C * δ ^ (3 / 2 : ℝ)) * maximal f x +
        nn (C * δ ^ (-3 / 4 : ℝ)) * lpNorm f := by
  have hnear : ∃ A : ℝ, 0 < A ∧ ∀ (f : E → ℝ), Measurable f →
   (∀ x, 0 ≤ f x) → ∀ δ : ℝ, 0 < δ → ∀ x : E,
   (∫⁻ y in {y : E | ‖x-y‖ < δ}, positivePart f y * kernel (x-y)) ≤
   nn (A * δ ^ (3/2:ℝ)) * maximal f x := by
    let q : ℝ := (1/2:ℝ) ^ (3/2:ℝ)
    have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
    have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
    have hc : 0 ≤ unitBallVolume := ENNReal.toReal_nonneg
    let A : ℝ := 64 * unitBallVolume * 2 ^ (3/2:ℝ)
    refine ⟨A / (1-q) + 1, ?_, ?_⟩
    · have : 0 ≤ A / (1-q) := div_nonneg (by dsimp [A]; positivity) (by linarith)
      linarith
    intro f hf hn δ hδ x
    let r : ℕ → ℝ := fun n => δ * (1/2:ℝ)^n
    have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
    let a : ℕ → ℝ := fun n => (r n / 2) ^ (-3/2:ℝ)
    have ha (n : ℕ) : 0 ≤ a n := Real.rpow_nonneg (by positivity) _
    let V : ℕ → E → ℝ≥0∞ := fun n => (Metric.ball x (2*r n)).indicator
      (fun y => nn (a n) * positivePart f y)
    have hmV (n : ℕ) : Measurable (V n) := by
      exact (measurable_const.mul hf.ennreal_ofReal).indicator measurableSet_ball
    have hp (y : E) : ({y : E | ‖x-y‖ < δ}.indicator
        (fun y => positivePart f y * kernel (x-y))) y ≤ ∑' n, V n y := by
      by_cases hy : ‖x-y‖ < δ
      · rw [Set.indicator_of_mem (show y ∈ {y : E | ‖x-y‖ < δ} from hy)]
        by_cases hz : ‖x-y‖ = 0
        · simp [kernel, nn, hz]
        have hd : 0 < ‖x-y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
        obtain ⟨n, hlow, hupp⟩ := exists_nat_pow_near_of_lt_one
          (div_pos hd hδ) (by exact (div_le_one hδ).2 hy.le)
          (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
        have hlow' : r n / 2 < ‖x-y‖ := by
          dsimp [r]; rw [pow_succ] at hlow
          have := (lt_div_iff₀ hδ).1 hlow
          nlinarith
        have hupp' : ‖x-y‖ < 2*r n := by
          have := (div_le_iff₀ hδ).1 hupp
          dsimp [r] at *
          nlinarith [hr n]
        have hk : kernel (x-y) ≤ nn (a n) := by
          apply ENNReal.ofReal_le_ofReal
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hlow'.le (by norm_num)
        calc
          _ ≤ nn (a n) * positivePart f y := by simpa [mul_comm] using (mul_le_mul_of_nonneg_left hk (show 0 ≤ positivePart f y from by positivity))
          _ = V n y := by
            symm
            exact Set.indicator_of_mem (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hupp') _
          _ ≤ ∑' n, V n y := ENNReal.le_tsum n
      · rw [Set.indicator_of_notMem (show y ∉ {y : E | ‖x-y‖ < δ} from hy)]
        positivity
    have hb (n : ℕ) : (∫⁻ y, V n y) ≤ nn (A * δ ^ (3/2:ℝ) * q^n) * maximal f x := by
      calc
        _ = nn (a n) * ballMass f x (2*r n) := by
          dsimp only [V]
          rw [lintegral_indicator measurableSet_ball,
            lintegral_const_mul _ (show Measurable (positivePart f) from hf.ennreal_ofReal)]
          rfl
        _ ≤ nn (a n) * (nn (8*unitBallVolume*(2*r n)^3) * maximal f x) :=
          mul_le_mul_of_nonneg_left (ballMass_le_maximal f hf hn x _ (by positivity)) (by positivity)
        _ = _ := by
          rw [← mul_assoc, nn, nn, ← ENNReal.ofReal_mul (ha n)]
          congr 2
          have hrpow : (r n) ^ (-3/2:ℝ) * (r n)^3 = (r n)^(3/2:ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add (hr n)]
            norm_num
          have hi : (2:ℝ)^(-3/2:ℝ) = ((2:ℝ)^(3/2:ℝ))⁻¹ := by
            rw [show (-3/2:ℝ) = -(3/2:ℝ) by ring, Real.rpow_neg (by norm_num)]
          dsimp only [a]
          rw [Real.div_rpow (hr n).le (by norm_num), hi, div_inv_eq_mul, mul_pow]
          calc
            _ = 64 * unitBallVolume * 2^(3/2:ℝ) *
                ((r n)^(-3/2:ℝ) * (r n)^3) := by ring
            _ = _ := by
              rw [hrpow]
              dsimp only [A, r, q]
              rw [Real.mul_rpow hδ.le (by positivity)]
              have hp : (((1/2:ℝ)^n)^(3/2:ℝ)) = ((1/2:ℝ)^(3/2:ℝ))^n := by
                rw [← Real.rpow_natCast_mul (by norm_num),
                  ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
                congr 1
                ring
              rw [hp]
              ring
    calc
      _ ≤ ∫⁻ y, ∑' n, V n y := by
        have hs : MeasurableSet {y : E | ‖x-y‖ < δ} :=
          measurableSet_lt ((measurable_const.sub measurable_id).norm) measurable_const
        rw [← lintegral_indicator hs]
        exact lintegral_mono hp
      _ = ∑' n, ∫⁻ y, V n y := lintegral_tsum (fun n => (hmV n).aemeasurable)
      _ ≤ ∑' n, nn (A * δ ^ (3/2:ℝ) * q^n) * maximal f x := ENNReal.tsum_le_tsum hb
      _ ≤ _ := by
        have hA : 0 ≤ A := by dsimp [A]; positivity
        have hgeo : ∑' n : ℕ, nn (q^n) = nn ((1-q)⁻¹) := by
          unfold nn
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg hq0 n)
            (summable_geometric_of_abs_lt_one (by rwa [abs_of_nonneg hq0]))]
          rw [tsum_geometric_of_abs_lt_one (by rwa [abs_of_nonneg hq0])]
        simp_rw [nn, ENNReal.ofReal_mul (mul_nonneg hA
          (Real.rpow_nonneg hδ.le _))]
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
        change nn (A * δ^(3/2:ℝ)) * (∑' n : ℕ, nn (q^n)) * maximal f x ≤ _
        rw [hgeo, nn, nn, ← ENNReal.ofReal_mul (by positivity)]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply ENNReal.ofReal_le_ofReal
        have : A * δ^(3/2:ℝ) * (1-q)⁻¹ = A/(1-q)*δ^(3/2:ℝ) := by ring
        rw [this]
        nlinarith [Real.rpow_nonneg hδ.le (3/2:ℝ)]
  have hfar : ∃ A : ℝ, 0 < A ∧ ∀ (f : E → ℝ), Measurable f →
   (∀ x, 0 ≤ f x) → ∀ δ : ℝ, 0 < δ → ∀ x : E,
   (∫⁻ y in {y : E | δ ≤ ‖x-y‖}, positivePart f y * kernel (x-y)) ≤
   nn (A * δ ^ (-3/4:ℝ)) * lpNorm f := by
    obtain ⟨D,hD,hbound⟩ := kernel_fourth_power_far_tail
    refine ⟨D^(1/4:ℝ), Real.rpow_pos_of_pos hD _, ?_⟩
    intro f hf hn δ hδ x
    let s := {y : E | δ ≤ ‖x-y‖}
    have hpq : (4/3:ℝ).HolderConjugate 4 := by rw [Real.holderConjugate_iff]; norm_num
    have hk : Measurable (fun y : E => kernel (x-y)) := by
      unfold kernel nn
      fun_prop
    have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict s) hpq
      (show AEMeasurable (positivePart f) _ from hf.ennreal_ofReal.aemeasurable)
      hk.aemeasurable
    have hnorm : (∫⁻ y : E, positivePart f y ^ (4/3:ℝ)) ^ (1/(4/3:ℝ)) = lpNorm f := by
      unfold lpNorm
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by finiteness)]
      norm_num
      congr 2
      funext y
      rw [Real.enorm_eq_ofReal (hn y)]
      rfl
    have hfirst : (∫⁻ y in s, positivePart f y ^ (4/3:ℝ)) ^ (1/(4/3:ℝ)) ≤ lpNorm f := by
      rw [← hnorm]
      exact ENNReal.rpow_le_rpow (lintegral_mono' Measure.restrict_le_self le_rfl) (by norm_num)
    have hsecond : (∫⁻ y in s, kernel (x-y) ^ (4:ℝ)) ^ (1/(4:ℝ)) ≤
        nn (D^(1/4:ℝ) * δ^(-3/4:ℝ)) := by
      have hb := hbound x δ hδ
      have hr := ENNReal.rpow_le_rpow hb (by norm_num : (0:ℝ) ≤ 1/4)
      calc
        _ ≤ nn (D*δ^(-3:ℝ))^(1/4:ℝ) := by simpa only [s, show (4:ℝ) = (4:ℕ) by norm_num, ENNReal.rpow_natCast] using hr
        _ = _ := by
          unfold nn
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            Real.mul_rpow hD.le (by positivity), ← Real.rpow_mul hδ.le]
          norm_num
    exact hh.trans ((mul_le_mul' hfirst hsecond).trans_eq (mul_comm _ _))
  obtain ⟨A,hA,hnear⟩ := hnear
  obtain ⟨B,hB,hfar⟩ := hfar
  refine ⟨A+B, add_pos hA hB, ?_⟩
  intro f hf hn hN δ hδ x
  have _ := hN
  have hs : MeasurableSet {y : E | ‖x-y‖ < δ} :=
    measurableSet_lt ((measurable_const.sub measurable_id).norm) measurable_const
  have hsplit := lintegral_add_compl (μ := (volume : Measure E))
    (fun y => positivePart f y * kernel (x-y)) hs
  have hc : {y : E | ‖x-y‖ < δ}ᶜ = {y : E | δ ≤ ‖x-y‖} := by
    ext y
    change ¬ ‖x-y‖ < δ ↔ δ ≤ ‖x-y‖
    exact not_lt
  rw [hc] at hsplit
  unfold potential
  rw [← hsplit]
  apply add_le_add
  · exact (hnear f hf hn δ hδ x).trans (mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith)
        (Real.rpow_nonneg hδ.le _))) (by positivity))
  · exact (hfar f hf hn δ hδ x).trans (mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith)
        (Real.rpow_nonneg hδ.le _))) (by positivity))

end HFM.Static.HLS

end replay_p03_24

section replay_p03_25
-- MODULE P03Hedberg
set_option autoImplicit false

open MeasureTheory Filter
open scoped ENNReal Topology
namespace HFM.Static.HLS
private theorem potential_hedberg_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ f : E → ℝ, Measurable f → (∀ x, 0 ≤ f x) →
      0 < lpNorm f → lpNorm f < ⊤ →
      ∀ᵐ x : E, potential f x ≤
        nn C * lpNorm f ^ (2 / 3 : ℝ) * maximal f x ^ (1 / 3 : ℝ) := by
  obtain ⟨K,hK,hcut⟩ := potential_cutoff_bound
  refine ⟨2*K, by positivity, ?_⟩
  intro f hf hn hN0 hNtop
  have hNne : lpNorm f ≠ ⊤ := hNtop.ne
  let n : ℝ := (lpNorm f).toReal
  have hn0 : 0 < n := ENNReal.toReal_pos hN0.ne' hNne
  have hN : lpNorm f = nn n := (ENNReal.ofReal_toReal hNne).symm
  apply ae_of_all
  intro x
  by_cases hMtop : maximal f x = ⊤
  · rw [hMtop, ENNReal.top_rpow_of_pos (by norm_num)]
    have hc : nn (2*K) * lpNorm f ^ (2/3:ℝ) ≠ 0 := by
      apply mul_ne_zero
      · exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      · exact (ENNReal.rpow_pos hN0 hNne).ne'
    rw [ENNReal.mul_top hc]
    exact le_top
  by_cases hMzero : maximal f x = 0
  · have hz : potential f x = 0 := by
      have hb : ∀ᶠ δ : ℝ in atTop, potential f x ≤ nn (K * δ^(-3/4:ℝ) * n) := by
        filter_upwards [eventually_gt_atTop (0:ℝ)] with δ hδ
        have h := hcut f hf hn hNtop δ hδ x
        rw [hMzero, mul_zero, zero_add, hN] at h
        simpa only [nn, ← ENNReal.ofReal_mul (by positivity : 0 ≤ K * δ^(-3/4:ℝ))] using h
      have ht : Tendsto (fun δ : ℝ => nn (K * δ^(-3/4:ℝ) * n)) atTop (𝓝 0) := by
        have hr := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/4)
        have ht := (hr.const_mul K).mul_const n
        have ht' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
        simpa only [nn, Function.comp_def, neg_div, mul_zero, zero_mul, ENNReal.ofReal_zero] using ht'
      exact le_antisymm (ge_of_tendsto ht hb) (by positivity)
    simp [hz, hMzero]
  let m : ℝ := (maximal f x).toReal
  have hm0 : 0 < m := ENNReal.toReal_pos hMzero hMtop
  have hM : maximal f x = nn m := (ENNReal.ofReal_toReal hMtop).symm
  let δ : ℝ := (n/m)^(4/9:ℝ)
  have hδ : 0 < δ := Real.rpow_pos_of_pos (div_pos hn0 hm0) _
  have hbalance₁ : δ^(3/2:ℝ) * m = n^(2/3:ℝ) * m^(1/3:ℝ) := by
    dsimp only [δ]
    rw [← Real.rpow_mul (div_pos hn0 hm0).le]
    norm_num
    rw [Real.div_rpow hn0.le hm0.le]
    have hm : m^(2/3:ℝ) * m^(1/3:ℝ) = m := by
      rw [← Real.rpow_add hm0]
      norm_num
    apply (div_mul_eq_mul_div ..).trans
    apply (div_eq_iff (Real.rpow_pos_of_pos hm0 _).ne').2
    calc
      _ = n^(2/3:ℝ) * (m^(2/3:ℝ) * m^(1/3:ℝ)) := by rw [hm]
      _ = _ := by ring
  have hbalance₂ : δ^(-3/4:ℝ) * n = n^(2/3:ℝ) * m^(1/3:ℝ) := by
    dsimp only [δ]
    rw [← Real.rpow_mul (div_pos hn0 hm0).le]
    norm_num
    rw [Real.div_rpow hn0.le hm0.le]
    rw [Real.rpow_neg hn0.le, Real.rpow_neg hm0.le]
    have hn' : n^(1/3:ℝ) * n^(2/3:ℝ) = n := by
      rw [← Real.rpow_add hn0]
      norm_num
    field_simp
    nlinarith only [hn']
  have h := hcut f hf hn hNtop δ hδ x
  rw [hN,hM] at h ⊢
  have heq : nn (K*δ^(3/2:ℝ))*nn m + nn (K*δ^(-3/4:ℝ))*nn n =
      nn (2*K)*nn n^(2/3:ℝ)*nn m^(1/3:ℝ) := by
    unfold nn
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_rpow_of_nonneg hn0.le (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg hm0.le (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    calc
      _ = K*(δ^(3/2:ℝ)*m) + K*(δ^(-3/4:ℝ)*n) := by ring
      _ = _ := by rw [hbalance₁,hbalance₂]; ring
  exact h.trans_eq heq
end HFM.Static.HLS

end replay_p03_25

section replay_p03_26
-- MODULE ExtendedLayercake

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal
namespace HFM.Static.HLS

/-- Weighted layercake at exponent4/3 for an actual extended-valued measurable map.
No finiteness of the map, its distribution or either integral is assumed. -/
private theorem lintegral_rpow_four_thirds_eq_weighted_distribution
    (m : E → ℝ≥0∞) (hm : Measurable m) :
    (∫⁻ x : E, m x ^ (4 / 3 : ℝ)) =
      ∫⁻ t in Set.Ioi (0 : ℝ),
        nn ((4 / 3 : ℝ) * t ^ (1 / 3 : ℝ)) *
          volume {x : E | nn t < m x} := by
  classical
  let w : ℝ → ℝ≥0∞ := fun t => nn ((4 / 3 : ℝ) * t ^ (1 / 3 : ℝ))
  have hw : Measurable w := ENNReal.measurable_ofReal.comp
    (measurable_const.mul (measurable_id.pow_const _))
  have hprimitive (a : ℝ) (ha : 0 ≤ a) :
      (∫ t in (0 : ℝ)..a, (4 / 3 : ℝ) * t ^ (1 / 3 : ℝ)) = a ^ (4 / 3 : ℝ) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
    norm_num [show (1 / 3 : ℝ) + 1 = 4 / 3 by norm_num]
    ring
  have hfinite (a : ℝ) (ha : 0 ≤ a) :
      nn a ^ (4 / 3 : ℝ) =
        ∫⁻ t in Set.Ioi (0 : ℝ), if nn t < nn a then w t else 0 := by
    have hh := lintegral_comp_eq_lintegral_meas_lt_mul
      (Measure.dirac (0 : E))
      (f := fun _ : E => a) (g := fun t : ℝ => (4 / 3 : ℝ) * t ^ (1 / 3 : ℝ))
      (Filter.Eventually.of_forall (fun _ => ha)) measurable_const.aemeasurable
      (fun t ht => (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < 1 / 3)).const_mul _)
      (ae_restrict_mem measurableSet_Ioi |>.mono (fun t ht => by have htt : 0 < t := ht; positivity))
    simp only [lintegral_dirac, hprimitive a ha] at hh
    change ENNReal.ofReal a ^ (4 / 3 : ℝ) = _
    rw [ENNReal.ofReal_rpow_of_nonneg ha (by norm_num), hh]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    by_cases h : t < a
    · have he : nn t < nn a := by exact (ENNReal.ofReal_lt_ofReal_iff (ht.trans h)).mpr h
      dsimp only [nn] at he
      simp [h, he, w, nn]
    · have he : ¬ nn t < nn a := by
        exact not_lt.mpr (ENNReal.ofReal_le_ofReal (le_of_not_gt h))
      simp [h, he]
  have hscalar (a : ℝ≥0∞) : a ^ (4 / 3 : ℝ) =
      ∫⁻ t in Set.Ioi (0 : ℝ), if nn t < a then w t else 0 := by
    by_cases ha : a = ⊤
    · subst a
      rw [ENNReal.top_rpow_of_pos (by norm_num)]
      symm
      apply top_unique
      have hb (n : ℕ) : (n : ℝ≥0∞) ^ (4 / 3 : ℝ) ≤
          ∫⁻ t in Set.Ioi (0 : ℝ), if nn t < ⊤ then w t else 0 := by
        have hn := hfinite (n : ℝ) (by positivity)
        simp only [nn, ENNReal.ofReal_natCast] at hn
        rw [hn]
        apply lintegral_mono
        intro t
        dsimp only
        split_ifs <;> simp_all [nn]
      have hs := iSup_le hb
      have he := Monotone.map_iSup_of_continuousAt
        (g := fun n : ℕ => (n : ℝ≥0∞))
        (ENNReal.continuous_rpow_const (y := (4 / 3 : ℝ))).continuousAt
        (fun a b hab => ENNReal.rpow_le_rpow hab (by norm_num : (0 : ℝ) ≤ 4 / 3))
        (by simp)
      rw [← he, ENNReal.iSup_natCast, ENNReal.top_rpow_of_pos (by norm_num)] at hs
      exact hs
    · have hh := hfinite a.toReal ENNReal.toReal_nonneg
      have he : nn a.toReal = a := ENNReal.ofReal_toReal ha
      rw [he] at hh
      exact hh
  have hprod : Measurable (fun q : E × ℝ =>
      if nn q.2 < m q.1 then w q.2 else 0) :=
    (hw.comp measurable_snd).piecewise
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hm.comp measurable_fst))
      measurable_const
  simp_rw [hscalar]
  rw [lintegral_lintegral_swap hprod.aemeasurable]
  apply lintegral_congr
  intro t
  have he : (fun x : E => if nn t < m x then w t else 0) =
      {x : E | nn t < m x}.indicator (fun _ => w t) := by
    funext x
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [he, lintegral_indicator (measurableSet_lt measurable_const hm)]
  simp only [setLIntegral_const]
  rfl

end HFM.Static.HLS

end replay_p03_26

section replay_p03_27
-- MODULE P03WeightedTail

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal
namespace HFM.Static.HLS

/-- Exact weighted strict-tail identity; valid also when powerMass is infinite.
This contains neither a maximal-operator assumption nor a finite-power premise. -/
private theorem weighted_strict_tail_powerMass_identity
    (f : E → ℝ) (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (C : ℝ) (hC : 0 < C) :
    (∫⁻ t in Set.Ioi (0 : ℝ),
      nn ((4 / 3 : ℝ) * t ^ (1 / 3 : ℝ)) *
        (nn (C / t) * ∫⁻ y in {y : E | t / 2 < f y}, positivePart f y)) =
      nn (C * (4 * 2 ^ (1 / 3 : ℝ))) * powerMass f := by
  let μ := (volume : Measure E).withDensity (positivePart f)
  have hm : Measurable (positivePart f) := by
    exact hf.ennreal_ofReal
  have hprim (x : ℝ) (hx : 0 ≤ x) :
      (∫ t in 0..x, (4 * C / 3) * t ^ (-2 / 3 : ℝ)) =
        4 * C * x ^ (1 / 3 : ℝ) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
    norm_num
    ring
  have hl := lintegral_comp_eq_lintegral_meas_lt_mul μ
    (f := fun y => 2 * f y)
    (g := fun t => (4 * C / 3) * t ^ (-2 / 3 : ℝ))
    (ae_of_all _ (fun y => mul_nonneg (by norm_num) (hn y)))
    ((hf.const_mul 2).aemeasurable)
    (fun t _ => (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _)
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht =>
      mul_nonneg (by positivity) (Real.rpow_nonneg ht.le _)))
  have htail (t : ℝ) :
      μ {y | t < 2 * f y} = ∫⁻ y in {y : E | t / 2 < f y}, positivePart f y := by
    have hs : {y | t < 2 * f y} = {y : E | t / 2 < f y} := by
      ext y
      change (t < 2 * f y) ↔ (t / 2 < f y)
      constructor <;> intro h <;> linarith
    rw [hs]
    exact withDensity_apply _ (measurableSet_lt measurable_const hf)
  have hw (t : ℝ) (ht : 0 < t) :
      nn ((4 / 3 : ℝ) * t ^ (1 / 3 : ℝ)) * nn (C / t) =
        nn ((4 * C / 3) * t ^ (-2 / 3 : ℝ)) := by
    rw [nn, nn, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hr : t ^ (-2 / 3 : ℝ) = t ^ (1 / 3 : ℝ) * t⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht]
      norm_num
    rw [hr]
    ring
  calc
    _ = ∫⁻ t in Set.Ioi (0 : ℝ), μ {y | t < 2 * f y} *
        nn ((4 * C / 3) * t ^ (-2 / 3 : ℝ)) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [htail, ← hw t ht]
      ac_rfl
    _ = ∫⁻ y, nn (4 * C * (2 * f y) ^ (1 / 3 : ℝ)) ∂μ := by
      unfold nn
      rw [← hl]
      apply lintegral_congr
      intro y
      rw [hprim _ (mul_nonneg (by norm_num) (hn y))]
    _ = ∫⁻ y, positivePart f y * nn (4 * C * (2 * f y) ^ (1 / 3 : ℝ)) := by
      exact lintegral_withDensity_eq_lintegral_mul _ hm (by unfold nn; fun_prop)
    _ = ∫⁻ y, nn (C * (4 * 2 ^ (1 / 3 : ℝ))) *
        positivePart f y ^ (4 / 3 : ℝ) := by
      apply lintegral_congr
      intro y
      unfold positivePart nn
      rw [← ENNReal.ofReal_mul (hn y),
        ENNReal.ofReal_rpow_of_nonneg (hn y) (by norm_num),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.mul_rpow (by norm_num) (hn y)]
      have hr : f y ^ (4 / 3 : ℝ) = f y * f y ^ (1 / 3 : ℝ) := by
        rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num,
          Real.rpow_add' (hn y) (by norm_num), Real.rpow_one]
      rw [hr]
      ring
    _ = _ := by
      rw [lintegral_const_mul _ (by unfold positivePart nn; fun_prop)]
      rfl

end HFM.Static.HLS

end replay_p03_27

section replay_p03_28
-- MODULE Weak

set_option autoImplicit false

open MeasureTheory Set Metric
open scoped ENNReal
namespace HFM.Static.HLS

/-- Weak (1,1), only for the finite-L1 input to which the covering argument applies. -/
private theorem maximal_weak_one_one :
    ∃ A : ℝ, 0 < A ∧ ∀ f : E → ℝ, Measurable f → (∀ x, 0 ≤ f x) →
      (∫⁻ x : E, positivePart f x) < ⊤ → ∀ t : ℝ, 0 < t →
      volume {x : E | nn t < maximal f x} ≤
        nn (A / t) * ∫⁻ x : E, positivePart f x := by
  classical
  refine ⟨64, by norm_num, ?_⟩
  intro f _hf _hfn hL t ht
  let L := ∫⁻ x : E, positivePart f x
  let s : Set E := {x : E | nn t < maximal f x}
  have hw : ∀ x : s, ∃ q : {q : ℚ // 0 < q},
      nn t * volume (ball (x : E) (q.val : ℝ)) < ballMass f x (q.val : ℝ) := by
    intro x
    obtain ⟨q, hq⟩ := lt_iSup_iff.mp (show nn t < ⨆ q : {q : ℚ // 0 < q},
      ballMass f x (q.val : ℝ) / volume (ball (x : E) (q.val : ℝ)) from x.property)
    have hv := (volume_ball_scaling.2 x (q.val : ℝ) (by exact_mod_cast q.property))
    exact ⟨q, (ENNReal.lt_div_iff_mul_lt (Or.inl hv.2.1.ne') (Or.inl hv.2.2.ne)).mp hq⟩
  choose q hq using hw
  let r : s → ℝ := fun x => (q x).val
  have hr (x : s) : 0 < r x := by
    dsimp [r]
    exact_mod_cast (q x).property
  have hmass (x : s) : nn t * volume (ball (x : E) (r x)) ≤ L :=
    (hq x).le.trans (lintegral_mono' Measure.restrict_le_self le_rfl)
  have hc := volume_ball_scaling.1
  let R : ℝ := L.toReal / (t * unitBallVolume) + 1
  have hbound (x : s) : r x ≤ R := by
    have hm := hmass x
    rw [(volume_ball_scaling.2 x (r x) (hr x)).1] at hm
    have hp : 0 ≤ t * (unitBallVolume * r x ^ 3) := by
      exact mul_nonneg ht.le (mul_nonneg hc.le (pow_nonneg (hr x).le _))
    rw [nn, nn, ← ENNReal.ofReal_mul ht.le] at hm
    have hh := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hL.ne).mpr hm
    rw [ENNReal.toReal_ofReal hp] at hh
    have hd : 0 ≤ L.toReal / (t * unitBallVolume) := by positivity
    have he : L.toReal / (t * unitBallVolume) * (t * unitBallVolume) = L.toReal :=
      div_mul_cancel₀ _ (by positivity)
    by_contra hx
    have hx' : R < r x := lt_of_not_ge hx
    have hx1 : 1 < r x := by dsimp [R] at hx'; linarith
    have hx3 : r x ≤ r x ^ 3 := by nlinarith [sq_nonneg (r x - 1)]
    have htc : 0 < t * unitBallVolume := by positivity
    have hh' : (t * unitBallVolume) * r x ^ 3 ≤ L.toReal := by nlinarith [hh]
    have hmul := mul_lt_mul_of_pos_right hx' htc
    dsimp [R] at hmul
    nlinarith [mul_le_mul_of_nonneg_left hx3 htc.le]
  obtain ⟨u, _hu, hud, hcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball
      (univ : Set s) (fun x : s => (x : E)) r R (fun x _ => hbound x) 4 (by norm_num)
  have hu : u.Countable := hud.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun x _ => ⟨x, mem_ball_self (hr x)⟩)
  have hs : s ⊆ ⋃ x ∈ u, ball (x : E) (4 * r x) := by
    intro x hx
    obtain ⟨b, hb, hball⟩ := hcover ⟨x, hx⟩ (mem_univ _)
    exact mem_biUnion hb (hball (mem_ball_self (hr ⟨x,hx⟩)))
  have hv4 (x : s) : volume (ball (x : E) (4 * r x)) =
      (64 : ℝ≥0∞) * volume (ball (x : E) (r x)) := by
    rw [(volume_ball_scaling.2 x (4*r x) (mul_pos (by norm_num) (hr x))).1,
      (volume_ball_scaling.2 x (r x) (hr x)).1]
    change ENNReal.ofReal _ = 64 * ENNReal.ofReal _
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 64)]
    congr 1
    ring
  have hsum : (∑' x : u, ballMass f x (r x)) ≤ L := by
    unfold ballMass
    rw [← lintegral_biUnion hu (fun _ _ => measurableSet_ball) hud]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  have hsingle (x : u) : volume (ball (x.val : E) (4 * r x)) ≤
      nn (64/t) * ballMass f x (r x) := by
    rw [hv4]
    have hm : volume (ball (x.val : E) (r x)) ≤ ballMass f x (r x) / nn t := by
      apply (ENNReal.le_div_iff_mul_le (Or.inl (show nn t ≠ 0 from (ENNReal.ofReal_pos.mpr ht).ne'))
        (Or.inl ENNReal.ofReal_ne_top)).mpr
      rw [mul_comm]
      exact (hq x).le
    calc
      _ ≤ 64 * (ballMass f x (r x) / nn t) := mul_le_mul_right hm 64
      _ = _ := by
        change 64 * (ballMass f x (r x) / ENNReal.ofReal t) =
          ENNReal.ofReal (64/t) * ballMass f x (r x)
        rw [ENNReal.ofReal_div_of_pos ht]
        simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  calc
    volume s ≤ volume (⋃ x ∈ u, ball (x : E) (4*r x)) := measure_mono hs
    _ ≤ ∑' x : u, volume (ball (x.val : E) (4*r x)) := measure_biUnion_le volume hu _
    _ ≤ ∑' x : u, nn (64/t) * ballMass f x (r x) := ENNReal.tsum_le_tsum hsingle
    _ = nn (64/t) * ∑' x : u, ballMass f x (r x) := ENNReal.tsum_mul_left
    _ ≤ nn (64/t) * L := mul_le_mul_right hsum _

end HFM.Static.HLS

end replay_p03_28

section replay_p03_29
-- MODULE MaximalAdd

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal
namespace HFM.Static.HLS

private theorem maximal_add_le (f g : E → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hnf : ∀ x, 0 ≤ f x) (hng : ∀ x, 0 ≤ g x) :
    ∀ x : E, maximal (fun y => f y + g y) x ≤ maximal f x + maximal g x := by
  intro x
  apply iSup_le
  intro q
  have hsum : ballMass (fun y => f y + g y) x (q.val : ℝ) =
      ballMass f x (q.val : ℝ) + ballMass g x (q.val : ℝ) := by
    unfold ballMass positivePart nn
    simp_rw [ENNReal.ofReal_add (hnf _) (hng _)]
    exact lintegral_add_aux hf.ennreal_ofReal hg.ennreal_ofReal
  rw [hsum, ENNReal.add_div]
  exact add_le_add (le_iSup (fun q : {q : ℚ // 0 < q} =>
    ballMass f x (q.val : ℝ) / volume (Metric.ball x (q.val : ℝ))) q)
    (le_iSup (fun q : {q : ℚ // 0 < q} =>
    ballMass g x (q.val : ℝ) / volume (Metric.ball x (q.val : ℝ))) q)

end HFM.Static.HLS

end replay_p03_29

section replay_p03_30
-- MODULE HLSMaximalBounded

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal
namespace HFM.Static.HLS

private theorem maximal_le_of_bounded (f : E → ℝ) (hf : Measurable f)
    (hn : ∀ x, 0 ≤ f x) (a : ℝ) (ha : 0 ≤ a) (hbound : ∀ x, f x ≤ a) :
    ∀ x : E, maximal f x ≤ nn a := by
  have _ := hf
  have _ := hn
  have _ := ha
  intro x
  unfold maximal
  apply iSup_le
  intro q
  have hr : 0 < (q.val : ℝ) := by exact_mod_cast q.property
  have hv := (volume_ball_scaling.2 x (q.val : ℝ) hr).2
  have hb : ballMass f x (q.val : ℝ) ≤ nn a * volume (Metric.ball x (q.val : ℝ)) := by
    unfold ballMass
    calc
      _ ≤ ∫⁻ _ in Metric.ball x (q.val : ℝ), nn a := lintegral_mono (fun y => ENNReal.ofReal_le_ofReal (hbound y))
      _ = _ := by simp
  exact (ENNReal.div_le_iff hv.1.ne' hv.2.ne).2 hb

end HFM.Static.HLS

end replay_p03_30

section replay_p03_31
-- MODULE Truncation

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal
namespace HFM.Static.HLS

private theorem maximal_truncation_distribution_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ f : E → ℝ, Measurable f → (∀ x, 0 ≤ f x) →
      powerMass f < ⊤ → ∀ t : ℝ, 0 < t →
      volume {x : E | nn t < maximal f x} ≤
        nn (C / t) * ∫⁻ y in {y : E | t / 2 < f y}, positivePart f y := by
  classical
  obtain ⟨A, hA, hweak⟩ := maximal_weak_one_one
  refine ⟨2 * A, by positivity, ?_⟩
  intro f hf hn hP t ht
  let s : Set E := {y | t / 2 < f y}
  have hs : MeasurableSet s := measurableSet_lt measurable_const hf
  let g : E → ℝ := s.indicator f
  let l : E → ℝ := sᶜ.indicator f
  have hg : Measurable g := hf.indicator hs
  have hl : Measurable l := hf.indicator hs.compl
  have hgn : ∀ y, 0 ≤ g y := fun y => Set.indicator_nonneg (fun y _ => hn y) y
  have hln : ∀ y, 0 ≤ l y := fun y => Set.indicator_nonneg (fun y _ => hn y) y
  have heq : f = fun y => g y + l y := by
    funext y
    dsimp [g, l]
    by_cases hy : y ∈ s <;> simp [hy]
  have hlb : ∀ y, l y ≤ t / 2 := by
    intro y
    dsimp [l]
    by_cases hy : y ∈ s
    · simp [hy]; positivity
    · simp only [Set.indicator_of_mem (Set.mem_compl hy)]
      exact le_of_not_gt hy
  have hM := maximal_le_of_bounded l hl hln (t / 2) (by positivity) hlb
  have hmass : (∫⁻ y, positivePart g y) = ∫⁻ y in s, positivePart f y := by
    rw [← lintegral_indicator hs]
    congr 1
    funext y
    by_cases hy : y ∈ s <;> simp [g, positivePart, nn, hy]
  have hfinite : (∫⁻ y, positivePart g y) < ⊤ := by
    let c : ℝ := (t / 2) ^ (-(1 / 3 : ℝ))
    have hc : 0 ≤ c := Real.rpow_nonneg (by positivity) _
    have hb : ∀ y, positivePart g y ≤ nn c * positivePart f y ^ (4 / 3 : ℝ) := by
      intro y
      by_cases hy : y ∈ s
      · have hfy : 0 < f y := lt_trans (by positivity : 0 < t / 2) hy
        have hpow : (t / 2) ^ (1 / 3 : ℝ) ≤ (f y) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hy.le (by norm_num)
        have hmul : c * (t / 2) ^ (1 / 3 : ℝ) = 1 := by
          dsimp [c]
          rw [← Real.rpow_add (by positivity)]
          norm_num
        have hprod : (f y) ^ (4 / 3 : ℝ) = f y * (f y) ^ (1 / 3 : ℝ) := by
          calc
            _ = (f y) ^ ((1 : ℝ) + 1 / 3) := by congr 1; norm_num
            _ = (f y) ^ (1 : ℝ) * (f y) ^ (1 / 3 : ℝ) := Real.rpow_add hfy _ _
            _ = _ := by rw [Real.rpow_one]
        have hreal : f y ≤ c * (f y) ^ (4 / 3 : ℝ) := by
          rw [hprod]
          nlinarith [mul_le_mul_of_nonneg_left hpow (mul_nonneg hc (hn y))]
        change nn (g y) ≤ _
        rw [show g y = f y by simp [g, hy]]
        dsimp only [positivePart, nn]
        rw [ENNReal.ofReal_rpow_of_nonneg (hn y) (by norm_num : (0 : ℝ) ≤ 4 / 3),
          ← ENNReal.ofReal_mul hc]
        exact ENNReal.ofReal_le_ofReal hreal
      · simp [g, positivePart, nn, hy]
    calc
      _ ≤ ∫⁻ y, nn c * positivePart f y ^ (4 / 3 : ℝ) := lintegral_mono hb
      _ = nn c * powerMass f := by
        rw [lintegral_const_mul' (nn c) _ (show nn c ≠ ⊤ from ENNReal.ofReal_ne_top)]
        rfl
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hP
  have hset : {x : E | nn t < maximal f x} ⊆ {x : E | nn (t / 2) < maximal g x} := by
    intro x hx
    have ha := maximal_add_le g l hg hl hgn hln x
    rw [← heq] at ha
    have hh : nn (t / 2) + nn (t / 2) = nn t := by
      rw [nn, nn, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    have hlt : nn (t / 2) + nn (t / 2) < maximal g x + nn (t / 2) :=
      hh ▸ (hx.trans_le (ha.trans (add_le_add le_rfl (hM x))))
    exact (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).mp hlt
  calc
    _ ≤ volume {x : E | nn (t / 2) < maximal g x} := measure_mono hset
    _ ≤ nn (A / (t / 2)) * ∫⁻ y, positivePart g y := hweak g hg hgn hfinite (t / 2) (by positivity)
    _ = _ := by rw [hmass]; congr 2; field_simp

end HFM.Static.HLS

end replay_p03_31

section replay_p03_32
-- MODULE HLSBallMassJointMeasurable

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal
namespace HFM.Static.HLS

private theorem ballMass_joint_measurable (f : E → ℝ) (hf : Measurable f) :
    Measurable (fun q : E × ℝ => ballMass f q.1 q.2) := by
  let s : Set ((E × ℝ) × E) := {q | dist q.2 q.1.1 < q.1.2}
  have hs : MeasurableSet s :=
    isOpen_lt (continuous_snd.dist continuous_fst.fst) continuous_fst.snd |>.measurableSet
  have hg : Measurable (s.indicator (fun q : (E × ℝ) × E => positivePart f q.2)) :=
    ((ENNReal.measurable_ofReal.comp hf).comp measurable_snd).indicator hs
  have h := hg.lintegral_prod_right' (ν := volume)
  convert h using 1
  funext q
  rw [ballMass, ← lintegral_indicator Metric.isOpen_ball.measurableSet]
  congr 1

end HFM.Static.HLS

end replay_p03_32

section replay_p03_33
-- MODULE HLSMaximalMeasurable

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory
open scoped ENNReal
namespace HFM.Static.HLS

private theorem maximal_measurable (f : E → ℝ) (hf : Measurable f) :
    Measurable (maximal f) := by
  unfold maximal
  apply Measurable.iSup
  intro (q : {q : ℚ // 0 < q})
  have hp : Measurable (fun x : E => (x, (q.val : ℝ))) :=
    measurable_id.prodMk measurable_const
  have hm : Measurable (fun x : E => ballMass f x (q.val : ℝ)) :=
    by
      have hh := (ballMass_joint_measurable f hf).comp hp
      exact hh
  have hv : Measurable (fun x : E => volume (Metric.ball x (q.val : ℝ))) := by
    have he : (fun x : E => volume (Metric.ball x (q.val : ℝ))) =
        fun _ : E => ENNReal.ofReal (q.val : ℝ) ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
      funext x
      exact EuclideanSpace.volume_ball_fin_three x _
    rw [he]
    exact measurable_const
  exact hm.div hv

end HFM.Static.HLS

end replay_p03_33

section replay_p03_34
-- MODULE StrongMoment

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal
namespace HFM.Static.HLS

private theorem maximal_four_thirds_moment :
    ∃ B : ℝ, 0 < B ∧ ∀ f : E → ℝ, Measurable f → (∀ x, 0 ≤ f x) →
      powerMass f < ⊤ →
      (∫⁻ x : E, maximal f x ^ (4 / 3 : ℝ)) ≤ nn B * powerMass f := by
  obtain ⟨C, hC, hdist⟩ := maximal_truncation_distribution_bound
  let D : ℝ := 4 * 2 ^ (1 / 3 : ℝ)
  refine ⟨C * D, by dsimp [D]; positivity, ?_⟩
  intro f hf hn hP
  have hm : Measurable (maximal f) := maximal_measurable f hf
  have hd : ∀ t : ℝ, 0 < t → volume {x : E | nn t < maximal f x} ≤
      nn (C / t) * ∫⁻ y in {y : E | t / 2 < f y}, positivePart f y :=
    hdist f hf hn hP
  have hlayer : (∫⁻ x : E, maximal f x ^ (4 / 3 : ℝ)) =
      ∫⁻ t in Set.Ioi (0 : ℝ),
        nn ((4 / 3 : ℝ) * t ^ (1 / 3 : ℝ)) *
          volume {x : E | nn t < maximal f x} := by
    exact lintegral_rpow_four_thirds_eq_weighted_distribution (maximal f) hm
  have htail : (∫⁻ t in Set.Ioi (0 : ℝ),
      nn ((4 / 3 : ℝ) * t ^ (1 / 3 : ℝ)) *
        (nn (C / t) * ∫⁻ y in {y : E | t / 2 < f y}, positivePart f y)) ≤
      nn (C * D) * powerMass f := by
    exact (weighted_strict_tail_powerMass_identity f hf hn C hC).le
  rw [hlayer]
  apply le_trans (lintegral_mono_ae ?_) htail
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact mul_le_mul_of_nonneg_left (hd t ht) (by positivity)

end HFM.Static.HLS

end replay_p03_34

section replay_p03_35
-- MODULE HLSPowerMass

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal
namespace HFM.Static.HLS

private theorem powerMass_eq_lpNorm_rpow (f : E → ℝ) (hf : Measurable f)
    (hn : ∀ x, 0 ≤ f x) (hfin : lpNorm f < ⊤) :
    powerMass f = lpNorm f ^ (4 / 3 : ℝ) := by
  have he (x : E) : positivePart f x = ‖f x‖ₑ := by
    rw [positivePart, nn, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hn x)]
  have hh := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := volume)
    (p := (4 / 3 : NNReal)) (by norm_num)
  simpa only [lpNorm, powerMass, he, NNReal.coe_div, NNReal.coe_ofNat,
    ENNReal.coe_div (by norm_num : (3 : NNReal) ≠ 0), ENNReal.coe_ofNat] using hh.symm

end HFM.Static.HLS

end replay_p03_35

section replay_p03_36
-- MODULE HLSLpNormZero

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal
namespace HFM.Static.HLS

private theorem lpNorm_zero_iff (f : E → ℝ) (hf : AEMeasurable f volume) :
    lpNorm f = 0 ↔ f =ᵐ[volume] (fun _ => 0) := by
  exact eLpNorm_eq_zero_iff hf.aestronglyMeasurable (by norm_num : (4 / 3 : ℝ≥0∞) ≠ 0)

end HFM.Static.HLS

end replay_p03_36

section replay_p03_37
-- MODULE P03PotentialFourthMoment
set_option autoImplicit false

open MeasureTheory
open scoped ENNReal
namespace HFM.Static.HLS
private theorem potential_fourth_moment :
    ∃ J : ℝ, 0 < J ∧ ∀ f : E → ℝ, Measurable f → (∀ x, 0 ≤ f x) →
      lpNorm f < ⊤ →
      (∫⁻ x : E, potential f x ^ 4) ≤ nn J * lpNorm f ^ 4 := by
  obtain ⟨C,hC,hhed⟩ := potential_hedberg_bound
  obtain ⟨B,hB,hmax⟩ := maximal_four_thirds_moment
  refine ⟨C^4*B, by positivity, ?_⟩
  intro f hf hn hN
  by_cases hz : lpNorm f = 0
  · have hfzero := (lpNorm_zero_iff f hf.aemeasurable).1 hz
    have hpzero (x : E) : potential f x = 0 := by
      unfold potential
      calc
        _ = ∫⁻ y : E, (0:ℝ≥0∞) := by
          apply lintegral_congr_ae
          filter_upwards [hfzero] with y hy
          simp [positivePart, nn, hy]
        _ = 0 := by simp
    simp [hpzero, hz]
  have hpos : 0 < lpNorm f := pos_iff_ne_zero.mpr hz
  have hP := powerMass_eq_lpNorm_rpow f hf hn hN
  have hPfin : powerMass f < ⊤ := by
    rw [hP]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hN.ne
  have hm := hmax f hf hn hPfin
  have hh := hhed f hf hn hpos hN
  have hp : ∀ᵐ x : E, potential f x ^ 4 ≤
      nn C ^ 4 * lpNorm f ^ (8/3:ℝ) * maximal f x ^ (4/3:ℝ) := by
    filter_upwards [hh] with x hx
    have hx' := pow_le_pow_left' hx 4
    calc
      _ ≤ (nn C * lpNorm f^(2/3:ℝ) * maximal f x^(1/3:ℝ))^4 := hx'
      _ = _ := by
        simp only [mul_pow]
        simp only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
  calc
    _ ≤ ∫⁻ x : E, nn C ^ 4 * lpNorm f ^ (8/3:ℝ) * maximal f x ^ (4/3:ℝ) :=
      lintegral_mono_ae hp
    _ = (nn C ^ 4 * lpNorm f ^ (8/3:ℝ)) *
        ∫⁻ x : E, maximal f x ^ (4/3:ℝ) := by
      rw [lintegral_const_mul _ (by have hmmeas := maximal_measurable f hf; fun_prop)]
    _ ≤ (nn C ^ 4 * lpNorm f ^ (8/3:ℝ)) * (nn B * powerMass f) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by
      rw [hP]
      have hr : lpNorm f ^ (8/3:ℝ) * lpNorm f ^ (4/3:ℝ) = lpNorm f^4 := by
        rw [← ENNReal.rpow_add_of_nonneg (8/3:ℝ) (4/3:ℝ) (by norm_num) (by norm_num)]
        norm_num
      unfold nn
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hC.le]
      calc
        _ = (ENNReal.ofReal C)^4 * ENNReal.ofReal B *
          (lpNorm f ^ (8/3:ℝ) * lpNorm f ^ (4/3:ℝ)) := by ring
        _ = _ := by rw [hr]
end HFM.Static.HLS

end replay_p03_37

section replay_p03_38
-- MODULE P03HLSBilinear
set_option autoImplicit false

open MeasureTheory
open scoped ENNReal NNReal
namespace HFM.Static
open HLS
private theorem hls_bilinear_three_halves :
    ∃ C : ℝ, 0 < C ∧ ∀ U W : E → ℝ,
      AEMeasurable U volume → AEMeasurable W volume →
      (∀ x, 0 ≤ U x) → (∀ x, 0 ≤ W x) →
      eLpNorm U (4 / 3 : ℝ≥0∞) volume < ⊤ →
      eLpNorm W (4 / 3 : ℝ≥0∞) volume < ⊤ →
      (∫⁻ x : E, ∫⁻ y : E, nn (U x * W y * ‖x - y‖ ^ (-3 / 2 : ℝ))) ≤
        nn C * eLpNorm U (4 / 3 : ℝ≥0∞) volume *
          eLpNorm W (4 / 3 : ℝ≥0∞) volume := by
  obtain ⟨J,hJ,hfour⟩ := potential_fourth_moment
  refine ⟨J^(1/4:ℝ), Real.rpow_pos_of_pos hJ _, ?_⟩
  have hmain (U W : E → ℝ) (hU : Measurable U) (hW : Measurable W)
      (hUn : ∀ x, 0 ≤ U x) (hWn : ∀ x, 0 ≤ W x)
      (hWfin : HLS.lpNorm W < ⊤) :
      (∫⁻ x : E, ∫⁻ y : E, nn (U x * W y * ‖x-y‖^(-3/2:ℝ))) ≤
        nn (J^(1/4:ℝ)) * HLS.lpNorm U * HLS.lpNorm W := by
    have hk : Measurable (fun q : E × E => positivePart W q.2 * kernel (q.1-q.2)) := by
      unfold positivePart kernel nn
      fun_prop
    have hpot : Measurable (potential W) := hk.lintegral_prod_right
    have hnorm : (∫⁻ x : E, positivePart U x ^ (4/3:ℝ))^(1/(4/3:ℝ)) = HLS.lpNorm U := by
      unfold HLS.lpNorm
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by finiteness)]
      norm_num
      congr 2
      funext x
      rw [Real.enorm_eq_ofReal (hUn x)]
      rfl
    have hpotnorm : (∫⁻ x : E, potential W x ^ (4:ℝ))^(1/4:ℝ) ≤
        nn (J^(1/4:ℝ)) * HLS.lpNorm W := by
      have hh := ENNReal.rpow_le_rpow (hfour W hW hWn hWfin) (by norm_num : (0:ℝ)≤1/4)
      have he : (nn J * HLS.lpNorm W^4)^(1/4:ℝ) = nn (J^(1/4:ℝ)) * HLS.lpNorm W := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
        rw [nn, ENNReal.ofReal_rpow_of_nonneg hJ.le (by norm_num)]
        rfl
      calc
        _ ≤ (nn J * HLS.lpNorm W^4)^(1/4:ℝ) := by
          simpa only [show (4:ℝ) = (4:ℕ) by norm_num, ENNReal.rpow_natCast] using hh
        _ = _ := he
    calc
      _ = ∫⁻ x : E, positivePart U x * potential W x := by
        apply lintegral_congr
        intro x
        calc
          _ = ∫⁻ y : E, positivePart U x * (positivePart W y * kernel (x-y)) := by
            apply lintegral_congr
            intro y
            unfold positivePart kernel nn
            rw [ENNReal.ofReal_mul (mul_nonneg (hUn x) (hWn y)), ENNReal.ofReal_mul (hUn x)]
            ac_rfl
          _ = _ := lintegral_const_mul _ (by
            unfold positivePart kernel nn
            fun_prop)
      _ ≤ HLS.lpNorm U * (nn (J^(1/4:ℝ)) * HLS.lpNorm W) := by
        have hpq : (4/3:ℝ).HolderConjugate 4 := by rw [Real.holderConjugate_iff]; norm_num
        have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
          (show AEMeasurable (positivePart U) _ from hU.ennreal_ofReal.aemeasurable) hpot.aemeasurable
        rw [hnorm] at hh
        exact hh.trans (mul_le_mul_of_nonneg_left hpotnorm (by positivity))
      _ = _ := by ac_rfl
  intro U W hU hW hUn hWn hUf hWf
  let U' : E → ℝ := fun x => max (hU.mk U x) 0
  let W' : E → ℝ := fun x => max (hW.mk W x) 0
  have hU'm : Measurable U' := hU.measurable_mk.max measurable_const
  have hW'm : Measurable W' := hW.measurable_mk.max measurable_const
  have hU'n (x : E) : 0 ≤ U' x := le_max_right _ _
  have hW'n (x : E) : 0 ≤ W' x := le_max_right _ _
  have hUeq : U =ᵐ[volume] U' := by
    filter_upwards [hU.ae_eq_mk] with x hx
    simp only [U', ← hx, max_eq_left (hUn x)]
  have hWeq : W =ᵐ[volume] W' := by
    filter_upwards [hW.ae_eq_mk] with x hx
    simp only [W', ← hx, max_eq_left (hWn x)]
  have hUN : HLS.lpNorm U' = eLpNorm U (4/3:ℝ≥0∞) volume := (eLpNorm_congr_ae hUeq).symm
  have hWN : HLS.lpNorm W' = eLpNorm W (4/3:ℝ≥0∞) volume := (eLpNorm_congr_ae hWeq).symm
  have heq : (∫⁻ x : E, ∫⁻ y : E, nn (U x*W y*‖x-y‖^(-3/2:ℝ))) =
      ∫⁻ x : E, ∫⁻ y : E, nn (U' x*W' y*‖x-y‖^(-3/2:ℝ)) := by
    apply lintegral_congr_ae
    filter_upwards [hUeq] with x hx
    apply lintegral_congr_ae
    filter_upwards [hWeq] with y hy
    rw [hx,hy]
  rw [heq]
  have h := hmain U' W' hU'm hW'm hU'n hW'n (by rwa [hWN])
  simpa only [hUN,hWN] using h
end HFM.Static

end replay_p03_38

section replay_p03_39
-- MODULE DiscreteCoefficients


open MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace HFM.Static

private theorem segment_discrete_coefficient_summable (σ τ : ℝ)
    (hσ : 0 < σ) (hτ : 0 < τ) (hs : σ + τ = 1 / 2) :
    (∀ k : ℤ, 0 ≤ segmentDiscreteCoefficient σ τ k) ∧
    Summable (segmentDiscreteCoefficient σ τ) ∧
    0 < ∑' k : ℤ, segmentDiscreteCoefficient σ τ k ∧
    ∀ i j : ℤ, segmentShellCoefficient σ τ i j = segmentDiscreteCoefficient σ τ (i - j) := by
  have hn (k : ℤ) : 0 ≤ segmentDiscreteCoefficient σ τ k := by
    unfold segmentDiscreteCoefficient
    split_ifs <;> positivity
  have hgeo (a : ℝ) (ha : 0 < a) :
      Summable (fun n : ℕ => (1 + (n : ℝ)) * (2 : ℝ) ^ (-a * (n : ℝ))) := by
    let r : ℝ := (2 : ℝ) ^ (-a)
    have hr : ‖r‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have h₀ := summable_geometric_of_norm_lt_one hr
    have h₁ := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hr
    have hh := h₀.add h₁
    apply hh.congr
    intro n
    dsimp [r]
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    simp only [pow_one, add_mul, one_mul]
  have hp : Summable (fun n : ℕ => segmentDiscreteCoefficient σ τ (n : ℤ)) := by
    convert hgeo (τ + 3 / 4) (by linarith) using 1
    funext n
    simp [segmentDiscreteCoefficient, abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)]
  have hm : Summable (fun n : ℕ => segmentDiscreteCoefficient σ τ (-(n : ℤ))) := by
    convert hgeo (σ + 3 / 4) (by linarith) using 1
    funext n
    by_cases h : n = 0
    · subst n; simp [segmentDiscreteCoefficient]
    · have hh : ¬ (0 : ℤ) ≤ -(n : ℤ) := by omega
      unfold segmentDiscreteCoefficient
      rw [if_neg hh]
      simp [abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)]
  have hsum : Summable (segmentDiscreteCoefficient σ τ) := hp.of_nat_of_neg hm
  refine ⟨hn, hsum, hsum.tsum_pos hn 0 (by norm_num [segmentDiscreteCoefficient]), ?_⟩
  intro i j
  have hscale (k : ℤ) : segmentDyadicScale k = (2 : ℝ) ^ (k : ℝ) := by
    exact (Real.rpow_intCast 2 k).symm
  simp only [segmentShellCoefficient, segmentDiscreteCoefficient, hscale]
  by_cases h : j ≤ i
  · have hi : (j : ℝ) ≤ i := by exact_mod_cast h
    rw [max_eq_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hi),
      if_pos (by omega)]
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul_natCast (by norm_num)]
    rw [mul_assoc, mul_div_assoc, ← Real.rpow_add (by norm_num),
      ← Real.rpow_sub (by norm_num)]
    congr 2
    push_cast
    linear_combination (i : ℝ) * hs
  · have hi : (i : ℝ) ≤ j := by exact_mod_cast (le_of_not_ge h)
    rw [max_eq_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hi), if_neg (by omega)]
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul_natCast (by norm_num)]
    rw [mul_assoc, mul_div_assoc, ← Real.rpow_add (by norm_num),
      ← Real.rpow_sub (by norm_num)]
    congr 2
    push_cast
    linear_combination (j : ℝ) * hs

end HFM.Static

end replay_p03_39

section replay_p03_40
-- MODULE DiscreteConvolution

set_option maxHeartbeats 800000

open MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace HFM.Static

private theorem segment_discrete_convolution_bound (σ τ : ℝ)
    (hσ : 0 < σ) (hτ : 0 < τ) (hs : σ + τ = 1 / 2)
    (u v : ℤ → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (huF : (Function.support u).Finite) (hvF : (Function.support v).Finite) :
    (∑' i : ℤ, ∑' j : ℤ, segmentDiscreteCoefficient σ τ (i-j) * u i * v j) ≤
      (∑' k : ℤ, segmentDiscreteCoefficient σ τ k) *
        Real.sqrt (∑' i : ℤ, (u i)^2) * Real.sqrt (∑' j : ℤ, (v j)^2) := by
  classical
  have _ := hu
  have _ := hv
  obtain ⟨ha, hsum, hpos, _⟩ := segment_discrete_coefficient_summable σ τ hσ hτ hs
  let a := segmentDiscreteCoefficient σ τ
  let S := ∑' k : ℤ, a k
  let s := huF.toFinset
  let t := hvF.toFinset
  have hu0 : ∀ i, i ∉ s → u i = 0 := by
    intro i hi
    exact Function.notMem_support.mp (by simpa [s] using hi)
  have hv0 : ∀ j, j ∉ t → v j = 0 := by
    intro j hj
    exact Function.notMem_support.mp (by simpa [t] using hj)
  have hrow (i : ℤ) : (∑ j ∈ t, a (i-j)) ≤ S := by
    have he : Summable (fun j : ℤ => a (i-j)) := by
      have hh := (Equiv.subLeft i).summable_iff.mpr hsum
      exact hh
    have hb := he.sum_le_tsum t (fun j _ => ha (i-j))
    exact hb.trans_eq ((Equiv.subLeft i).tsum_eq a)
  have hcol (j : ℤ) : (∑ i ∈ s, a (i-j)) ≤ S := by
    have he : Summable (fun i : ℤ => a (i-j)) := by
      have hh := (Equiv.subRight j).summable_iff.mpr hsum
      exact hh
    have hb := he.sum_le_tsum s (fun i _ => ha (i-j))
    exact hb.trans_eq ((Equiv.subRight j).tsum_eq a)
  have hleft : (∑' i : ℤ, ∑' j : ℤ, a (i-j) * u i * v j) =
      ∑ i ∈ s, ∑ j ∈ t, a (i-j) * u i * v j := by
    rw [tsum_eq_sum (s := s) (fun i hi => by simp [hu0 i hi])]
    apply Finset.sum_congr rfl
    intro i hi
    exact tsum_eq_sum (s := t) (fun j hj => by simp [hv0 j hj])
  have hU : (∑' i : ℤ, (u i)^2) = ∑ i ∈ s, (u i)^2 :=
    tsum_eq_sum (s := s) (fun i hi => by simp [hu0 i hi])
  have hV : (∑' j : ℤ, (v j)^2) = ∑ j ∈ t, (v j)^2 :=
    tsum_eq_sum (s := t) (fun j hj => by simp [hv0 j hj])
  change (∑' i : ℤ, ∑' j : ℤ, a (i-j) * u i * v j) ≤ _
  rw [hleft, hU, hV]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (s ×ˢ t)
    (fun q : ℤ × ℤ => Real.sqrt (a (q.1-q.2)) * u q.1)
    (fun q : ℤ × ℤ => Real.sqrt (a (q.1-q.2)) * v q.2)
  have hprod : ∀ i j, (Real.sqrt (a (i-j)) * u i) * (Real.sqrt (a (i-j)) * v j) =
      a (i-j) * u i * v j := by
    intro i j
    calc
      _ = (Real.sqrt (a (i-j)))^2 * u i * v j := by ring
      _ = _ := by rw [Real.sq_sqrt (ha (i-j))]
  simp_rw [hprod] at hcs
  have hsqU : ∀ i j, (Real.sqrt (a (i-j)) * u i)^2 = a (i-j) * (u i)^2 := by
    intro i j
    rw [mul_pow, Real.sq_sqrt (ha (i-j))]
  have hsqV : ∀ i j, (Real.sqrt (a (i-j)) * v j)^2 = a (i-j) * (v j)^2 := by
    intro i j
    rw [mul_pow, Real.sq_sqrt (ha (i-j))]
  simp_rw [hsqU, hsqV] at hcs
  rw [Finset.sum_product] at hcs
  have hbu : (∑ q ∈ s ×ˢ t, a (q.1-q.2) * (u q.1)^2) ≤ S * ∑ i ∈ s, (u i)^2 := by
    rw [Finset.sum_product, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    dsimp only
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
  have hbvv : (∑ q ∈ s ×ˢ t, a (q.1-q.2) * (v q.2)^2) ≤ S * ∑ j ∈ t, (v j)^2 := by
    rw [Finset.sum_product, Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    dsimp only
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
  apply hcs.trans
  calc
    _ ≤ Real.sqrt (S * ∑ i ∈ s, (u i)^2) * Real.sqrt (S * ∑ j ∈ t, (v j)^2) :=
      mul_le_mul (Real.sqrt_le_sqrt hbu) (Real.sqrt_le_sqrt hbvv) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul hpos.le, Real.sqrt_mul hpos.le]
      calc
        _ = (Real.sqrt S)^2 * Real.sqrt (∑ i ∈ s, (u i)^2) * Real.sqrt (∑ j ∈ t, (v j)^2) := by ring
        _ = _ := by rw [Real.sq_sqrt hpos.le]

end HFM.Static

end replay_p03_40

section replay_p03_41
-- MODULE DiscreteConvolutionExtended


open MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace HFM.Static

private theorem segment_discrete_convolution_bound_extended (σ τ : ℝ)
    (hσ : 0 < σ) (hτ : 0 < τ) (hs : σ + τ = 1 / 2) (u v : ℤ → ℝ≥0∞)
    (hu : (∑' i : ℤ, (u i)^2) < ⊤) (hv : (∑' j : ℤ, (v j)^2) < ⊤) :
    (∑' i : ℤ, ∑' j : ℤ, nn (segmentDiscreteCoefficient σ τ (i-j)) * u i * v j) ≤
      nn (∑' k : ℤ, segmentDiscreteCoefficient σ τ k) *
        (∑' i : ℤ, (u i)^2) ^ (1 / 2 : ℝ) * (∑' j : ℤ, (v j)^2) ^ (1 / 2 : ℝ) := by
  classical
  have _ := hu
  have _ := hv
  obtain ⟨ha, hsum, hpos, _⟩ := segment_discrete_coefficient_summable σ τ hσ hτ hs
  let a : ℤ → ℝ≥0∞ := fun k => nn (segmentDiscreteCoefficient σ τ k)
  let S : ℝ≥0∞ := nn (∑' k : ℤ, segmentDiscreteCoefficient σ τ k)
  have hS : (∑' k : ℤ, a k) = S := (ENNReal.ofReal_tsum_of_nonneg ha hsum).symm
  have hrow (i : ℤ) : (∑' j : ℤ, a (i-j)) = S := ((Equiv.subLeft i).tsum_eq a).trans hS
  have hcol (j : ℤ) : (∑' i : ℤ, a (i-j)) = S := ((Equiv.subRight j).tsum_eq a).trans hS
  let F : ℤ × ℤ → ℝ≥0∞ := fun q => a (q.1-q.2) ^ (1 / 2 : ℝ) * u q.1
  let G : ℤ × ℤ → ℝ≥0∞ := fun q => a (q.1-q.2) ^ (1 / 2 : ℝ) * v q.2
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq
    (Measure.count : Measure (ℤ × ℤ)) Real.HolderConjugate.two_two
    (f := F) (g := G) (measurable_of_countable F).aemeasurable (measurable_of_countable G).aemeasurable
  simp only [lintegral_count, Pi.mul_apply] at hcs
  have hsq (b : ℝ≥0∞) : (b ^ (1 / 2 : ℝ)) ^ 2 = b := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hfg (q : ℤ × ℤ) : F q * G q = a (q.1-q.2) * u q.1 * v q.2 := by
    dsimp [F, G]
    calc
      _ = (a (q.1-q.2) ^ (1 / 2 : ℝ)) ^ 2 * u q.1 * v q.2 := by ring
      _ = _ := by rw [hsq]
  have hf (q : ℤ × ℤ) : (F q) ^ (2 : ℝ) = a (q.1-q.2) * (u q.1)^2 := by
    dsimp [F]
    rw [ENNReal.rpow_two, mul_pow, hsq]
  have hg (q : ℤ × ℤ) : (G q) ^ (2 : ℝ) = a (q.1-q.2) * (v q.2)^2 := by
    dsimp [G]
    rw [ENNReal.rpow_two, mul_pow, hsq]
  simp_rw [hfg, hf, hg] at hcs
  have hU : (∑' q : ℤ × ℤ, a (q.1-q.2) * (u q.1)^2) = S * ∑' i : ℤ, (u i)^2 := by
    rw [ENNReal.tsum_prod (f := fun i j : ℤ => a (i-j) * (u i)^2)]
    simp_rw [ENNReal.tsum_mul_right, hrow]
    rw [ENNReal.tsum_mul_left]
  have hV : (∑' q : ℤ × ℤ, a (q.1-q.2) * (v q.2)^2) = S * ∑' j : ℤ, (v j)^2 := by
    rw [ENNReal.tsum_prod (f := fun i j : ℤ => a (i-j) * (v j)^2), ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_right, hcol]
    rw [ENNReal.tsum_mul_left]
  rw [hU, hV, ENNReal.tsum_prod (f := fun i j : ℤ => a (i-j) * u i * v j)] at hcs
  change (∑' i : ℤ, ∑' j : ℤ, a (i-j) * u i * v j) ≤ _
  apply hcs.trans_eq
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    _ = (S ^ (1 / 2 : ℝ)) ^ 2 * (∑' i : ℤ, (u i)^2) ^ (1 / 2 : ℝ) *
        (∑' j : ℤ, (v j)^2) ^ (1 / 2 : ℝ) := by ring
    _ = _ := by rw [hsq]

end HFM.Static

end replay_p03_41


namespace HFM.Static
attribute [local instance] instContinuousENormTensor_framework
theorem lemma_3_3 (σ τ : ℝ) (hσ : 0 < σ) (hτ : 0 < τ) (hsum : σ + τ = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ U W : E → ℝ,
    AEMeasurable U volume → AEMeasurable W volume → (∀ y, 0 ≤ U y) → (∀ y, 0 ≤ W y) →
    (∫⁻ y₁, ∫⁻ y₂, nn (U y₁ * W y₂ * ‖y₁‖ ^ σ * ‖y₂‖ ^ τ) * B₀ y₁ y₂) ≤
      nn C * eLpNorm U (4 / 3) volume * eLpNorm W (4 / 3) volume := by
  obtain ⟨N, hN, hn⟩ := weighted_segment_kernel_near_bound
  obtain ⟨H, hH, hh⟩ := hls_bilinear_three_halves
  obtain ⟨S, hS, hs⟩ := segment_polar_shell_bound σ τ hσ hτ hsum
  obtain ⟨ha, has, hap, hcoef⟩ := segment_discrete_coefficient_summable σ τ hσ hτ hsum
  let D : ℝ := ∑' k : ℤ, segmentDiscreteCoefficient σ τ k
  refine ⟨N*H+S*D, add_pos (mul_pos hN hH) (mul_pos hS hap), ?_⟩
  intro U W hU hW hUn hWn
  by_cases hUz : eLpNorm U (4/3) volume = 0
  · have hz := (eLpNorm_eq_zero_iff hU.aestronglyMeasurable (by norm_num : (4/3 : ℝ≥0∞) ≠ 0)).mp hUz
    have hi : (∫⁻ x : E, ∫⁻ y : E, nn (U x * W y * ‖x‖^σ * ‖y‖^τ) * B₀ x y) = 0 := by
      calc
        _ = ∫⁻ x : E, (0 : ℝ≥0∞) := by
          apply lintegral_congr_ae
          filter_upwards [hz] with x hx
          simp [hx, nn]
        _ = 0 := by simp
    rw [hi]
    exact zero_le
  by_cases hWz : eLpNorm W (4/3) volume = 0
  · have hz := (eLpNorm_eq_zero_iff hW.aestronglyMeasurable (by norm_num : (4/3 : ℝ≥0∞) ≠ 0)).mp hWz
    have hi : (∫⁻ x : E, ∫⁻ y : E, nn (U x * W y * ‖x‖^σ * ‖y‖^τ) * B₀ x y) = 0 := by
      calc
        _ = ∫⁻ x : E, (0 : ℝ≥0∞) := by
          apply lintegral_congr
          intro x
          calc
            _ = ∫⁻ y : E, (0 : ℝ≥0∞) := by
              apply lintegral_congr_ae
              filter_upwards [hz] with y hy
              simp [hy, nn]
            _ = 0 := by simp
        _ = 0 := by simp
    rw [hi]
    exact zero_le
  have hC : nn (N*H+S*D) ≠ 0 := by
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (add_pos (mul_pos hN hH) (mul_pos hS hap)))
  by_cases hUt : eLpNorm U (4/3) volume = ⊤
  · simp [hUt, ENNReal.mul_top hC, ENNReal.top_mul hWz]
  by_cases hWt : eLpNorm W (4/3) volume = ⊤
  · rw [hWt, ENNReal.mul_top (mul_ne_zero hC hUz)]
    exact le_top
  have hUf : eLpNorm U (4/3) volume < ⊤ := lt_top_iff_ne_top.mpr hUt
  have hWf : eLpNorm W (4/3) volume < ⊤ := lt_top_iff_ne_top.mpr hWt
  obtain ⟨heq, hpart, hfar⟩ := segment_integral_near_far_partition σ τ U W hU hW hUn hWn
  have hnear : segmentRegionIntegral σ τ U W segmentNear ≤
      nn (N*H) * eLpNorm U (4/3) volume * eLpNorm W (4/3) volume := by
    let G : E × E → ℝ≥0∞ := fun q => nn (U q.1 * W q.2 * ‖q.1-q.2‖^(-3/2:ℝ))
    have hk : Measurable (fun q : E × E => ‖q.1-q.2‖^(-3/2:ℝ)) := by fun_prop
    have hG : AEMeasurable G (volume.prod volume) :=
      ENNReal.measurable_ofReal.comp_aemeasurable ((hU.comp_fst.mul hW.comp_snd).mul hk.aemeasurable)
    have hpoint (q : E × E) (hq : q ∈ segmentNear) :
        nn (U q.1 * W q.2) * weightedSegmentKernel σ τ q.1 q.2 ≤ nn N * G q := by
      by_cases he : q.1 = q.2
      · simp [weightedSegmentKernel, B₀, he, nn]
      · have hb := mul_le_mul_right (hn σ τ hσ hτ hsum q.1 q.2 he hq) (nn (U q.1 * W q.2))
        have hw : 0 ≤ U q.1 * W q.2 := mul_nonneg (hUn _) (hWn _)
        convert hb using 1
        dsimp only [G, nn]
        rw [ENNReal.ofReal_mul hN.le, ENNReal.ofReal_mul hw]
        ac_rfl
    calc
      _ ≤ ∫⁻ q : E × E in segmentNear, nn N * G q ∂(volume.prod volume) :=
        setLIntegral_mono' segment_shell_partition.2.1 hpoint
      _ ≤ ∫⁻ q : E × E, nn N * G q ∂(volume.prod volume) := setLIntegral_le_lintegral _ _
      _ = nn N * ∫⁻ q : E × E, G q ∂(volume.prod volume) := lintegral_const_mul'' _ hG
      _ = nn N * (∫⁻ x : E, ∫⁻ y : E, nn (U x * W y * ‖x-y‖^(-3/2:ℝ))) := by
        rw [lintegral_prod _ hG]
      _ ≤ nn N * (nn H * eLpNorm U (4/3) volume * eLpNorm W (4/3) volume) :=
        mul_le_mul_right (hh U W hU hW hUn hWn hUf hWf) _
      _ = _ := by simp only [nn, ENNReal.ofReal_mul hN.le]; ac_rfl
  have hfarbound : segmentRegionIntegral σ τ U W segmentNearᶜ ≤
      nn (S*D) * eLpNorm U (4/3) volume * eLpNorm W (4/3) volume := by
    obtain ⟨_, hu⟩ := segment_shell_norm_mass U hU hUf
    obtain ⟨_, hv⟩ := segment_shell_norm_mass W hW hWf
    have huf : (∑' i : ℤ, (segmentShellNorm U i)^2) < ⊤ :=
      (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0:ℝ)<1/2)).mp (hu.trans_lt hUf)
    have hvf : (∑' i : ℤ, (segmentShellNorm W i)^2) < ⊤ :=
      (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0:ℝ)<1/2)).mp (hv.trans_lt hWf)
    rw [hfar]
    calc
      _ ≤ ∑' i : ℤ, ∑' j : ℤ, nn (S * segmentShellCoefficient σ τ i j) * segmentShellNorm U i * segmentShellNorm W j :=
        ENNReal.tsum_le_tsum (fun i => ENNReal.tsum_le_tsum (fun j => hs U W hU hW hUn hWn hUf hWf i j))
      _ = nn S * (∑' i : ℤ, ∑' j : ℤ, nn (segmentDiscreteCoefficient σ τ (i-j)) * segmentShellNorm U i * segmentShellNorm W j) := by
        simp only [hcoef, nn, ENNReal.ofReal_mul hS.le, ← mul_assoc, ← ENNReal.tsum_mul_left]
      _ ≤ nn S * (nn D * (∑' i : ℤ, (segmentShellNorm U i)^2)^(1/2:ℝ) * (∑' j : ℤ, (segmentShellNorm W j)^2)^(1/2:ℝ)) :=
        mul_le_mul_right (segment_discrete_convolution_bound_extended σ τ hσ hτ hsum _ _ huf hvf) _
      _ ≤ nn S * (nn D * eLpNorm U (4/3) volume * eLpNorm W (4/3) volume) :=
        mul_le_mul_right (mul_le_mul' (mul_le_mul_right hu _) hv) _
      _ = _ := by simp only [nn, ENNReal.ofReal_mul hS.le]; ac_rfl
  rw [heq, hpart]
  calc
    _ ≤ nn (N*H) * eLpNorm U (4/3) volume * eLpNorm W (4/3) volume +
        nn (S*D) * eLpNorm U (4/3) volume * eLpNorm W (4/3) volume := add_le_add hnear hfarbound
    _ = _ := by
      have hadd : nn (N*H+S*D) = nn (N*H) + nn (S*D) :=
        ENNReal.ofReal_add (mul_pos hN hH).le (mul_pos hS (show 0 < D from hap)).le
      rw [hadd, add_mul, add_mul]




/-- Extended global moments. -/
def H (g : Density) : ℝ≥0∞ := ∫⁻ x, e (g x)
def mass (g : Density) : ℝ≥0∞ := ∫⁻ x, ρ (g x)
def Y (g : Density) (r : ℕ) : ℝ≥0∞ := ∫⁻ x, mom (g x) (fun p => γ p * L (γ p) ^ r)
def D (g : Density) (X u : E) : ℝ≥0∞ :=
  ∫⁻ y, nn (‖y - X‖⁻¹) * V (g y) (unit (y - X)) (proj (unit (y - X)) u)
/-- Real representatives used only where the accompanying a.e. convergence obligations hold. -/
def density (g : Density) (x : E) : ℝ :=
  HFM.density (fun _ z => g z.1 z.2) 0 x
def current (g : Density) (x : E) : E := ∫ p, g x p • v p
abbrev coulomb := HFM.coulomb
def fieldIntegrand (g : Density) (X y : E) : E := density g y • coulomb (X - y)
def field (g : Density) (X : E) : E :=
  HFM.electricField (fun _ z => g z.1 z.2) 0 X

def outer (a b : E) : Tensor := fun i j => a i * b j
def applyTensor (T : Tensor) (a : E) : E := WithLp.toLp 2 (fun i => ∑ j, T i j * a j)
def contract (T U : Tensor) : ℝ := ∑ i, ∑ j, T i j * U i j
/-- Explicit Hessian of distance off zero, assigned zero at zero. -/
def distanceHessian (y : E) : Tensor :=
  (‖y‖⁻¹) • ((1 : Tensor) - outer (unit y) (unit y))
def bondStressIntegrand (g : Density) (x : E) (θ : ℝ) (r : E) : Tensor :=
  (density g (x - θ • r) * density g (x + (1 - θ) • r) / (2 * ‖r‖ ^ 3)) • outer r r
def stress (g : Density) (x : E) : Tensor :=
  ∫ θ in Set.Icc (0 : ℝ) 1, ∫ r, bondStressIntegrand g x θ r
def bondEnergy (g : Density) (x : E) : ℝ := Matrix.trace (stress g x)
def bondFluxIntegrand (g : Density) (x : E) (θ : ℝ) (r : E) : E :=
  (2 * ‖r‖)⁻¹ • applyTensor ((1 : Tensor) + outer (unit r) (unit r))
    (((1 - θ) * density g (x + (1 - θ) • r)) • current g (x - θ • r) +
      (θ * density g (x - θ • r)) • current g (x + (1 - θ) • r))
def bondFlux (g : Density) (x : E) : E :=
  ∫ θ in Set.Icc (0 : ℝ) 1, ∫ r, bondFluxIntegrand g x θ r
def relativeFlux (g : Density) (u x : E) : E :=
  bondFlux g x - bondEnergy g x • u - applyTensor (stress g x) u

def negativeStress (g : Density) (X u y : E) : ℝ :=
  max (-contract (stress g y) (((1 : Tensor) - outer u u) * distanceHessian (y - X))) 0
def absoluteRelativeFlux (g : Density) (X u y : E) : ℝ :=
  |contract (outer u (relativeFlux g u y)) (distanceHessian (y - X))|
def signedBond (g : Density) (X u y : E) : ℝ :=
  contract (stress g y + bondEnergy g y • outer u u - outer u (bondFlux g y))
    (distanceHessian (y - X))







def I₁ (g : Density) : ℝ≥0∞ := ∫⁻ x, ∫⁻ p, ∫⁻ y, ∫⁻ q,
  nn (γ p * γ q * L (γ p) / ‖x - y‖ * ‖proj (unit (x - y)) (v p - v q)‖ ^ 2 * g x p * g y q)
def W (g : Density) : ℝ≥0∞ := ∫⁻ x, nn (density g x * ‖field g x‖)
def R₁ (g : Density) : ℝ≥0∞ := ∫⁻ x, ∫⁻ p, nn (L (γ p) * |dot (v p) (field g x)| * g x p)
def Φprime (p : E) : ℝ := L (γ p) ^ 2 + 2 * L (γ p)
def QΦ (g : Density) : ℝ≥0∞ := nn (1 / 2) * (∫⁻ x, ∫⁻ p, ∫⁻ y, ∫⁻ q,
  nn (|Φprime p - Φprime q| / ‖x - y‖ ^ 2 *
    (|dot (v p) (unit (x - y))| + |dot (v q) (unit (x - y))|) * g x p * g y q))
def CLog (g : Density) : ℝ≥0∞ := ∫⁻ x, ∫⁻ p, ∫⁻ y, ∫⁻ q,
  nn (|L (γ p) - L (γ q)| / ‖x - y‖ ^ 2 * g x p * g y q)
def averagedRHS (C F : ℝ) (g : Density) (r : ℕ) : ℝ≥0∞ :=
  nn C * (nn F * Y g r * I₁ g) ^ (1 / 2 : ℝ) + nn (C * F) * H g



/-- Named conversion obligation between the canonical Bochner density and the extended moment. -/
theorem density_extended_bridge (g : Density) (x : E)
    (hg : ∀ p, 0 ≤ g x p) (hi : Integrable (g x)) :
    nn (density g x) = ρ (g x) := by
  simpa [nn, density, HFM.density, ρ, mom] using
    ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hg)

/-- Compact momentum support and finite mass ensure the field exists at every target. -/
theorem lemma_3_7_field (g : Density) (F P M : ℝ)
    (hg : BoundedPhase g F) (hP : 4 ≤ P) (hM : mass g ≤ nn M)
    (hsupp : ∀ x p, g x p ≠ 0 → γ p ≤ 2 * P) :
    ∀ X, Integrable (fieldIntegrand g X) := by
  have hF : 0 ≤ F := (hg.nonneg 0 0).trans (hg.bound 0 0)
  let Kp : Set E := Metric.closedBall 0 (2*P)
  let B : E → ℝ := Kp.indicator (fun _ => F)
  have hBi : Integrable B :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  have hBn : ∀ p, 0≤B p := by intro p; by_cases hp : p∈Kp <;> simp [B,hp,hF]
  have hbound : ∀ x p, g x p ≤ B p := by
    intro x p
    by_cases hp : p∈Kp
    · simpa [B,hp] using hg.bound x p
    · have hz : g x p = 0 := by
        by_contra hne
        have hs := hsupp x p hne
        have hn : ‖p‖ ≤ γ p := by
          unfold γ HFM.gamma HFM.bracket
          have hh := Real.sq_sqrt (show 0≤1+‖p‖^2 by positivity)
          have hh0 := Real.sqrt_nonneg (1+‖p‖^2)
          nlinarith [norm_nonneg p]
        exact hp (by simpa [Kp,Metric.mem_closedBall,dist_zero_right] using hn.trans hs)
      simp [hz,B,hp]
  let C := ∫ p, B p
  have hC : 0≤C := integral_nonneg hBn
  have hdn : ∀ x, 0≤density g x := by intro x; exact integral_nonneg (hg.nonneg x)
  have hdb : ∀ x, density g x ≤ C := by
    intro x
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall (hg.nonneg x)) hBi
      (Filter.Eventually.of_forall (hbound x))
  have hdm : AEMeasurable (density g) volume := by
    have h := hg.measurable.aestronglyMeasurable
    rw [Measure.volume_eq_prod] at h
    exact h.integral_prod_right'.aemeasurable
  have hmoment : ∀ x, nn (density g x) ≤ ρ (g x) := by
    intro x
    by_cases hi : Integrable (g x)
    · exact (density_extended_bridge g x (hg.nonneg x) hi).le
    · simp [density,HFM.density,integral_undef hi,nn]
  have hdi : Integrable (density g) := by
    apply (lintegral_ofReal_ne_top_iff_integrable hdm.aestronglyMeasurable
      (Filter.Eventually.of_forall hdn)).mp
    apply ne_of_lt
    exact (lintegral_mono hmoment).trans_lt (hM.trans_lt ENNReal.ofReal_lt_top)
  have hKm : Measurable coulomb := by unfold coulomb HFM.coulomb; fun_prop
  have hKn (z : E) : ‖coulomb z‖ = (‖z‖^2)⁻¹ := by
    by_cases hz : z=0
    · simp [hz,coulomb,HFM.coulomb]
    · have hn := norm_ne_zero_iff.mpr hz
      simp only [coulomb,HFM.coulomb,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg z) 3))]
      field_simp
  have hnear : IntegrableOn coulomb (Metric.ball 0 1) := by
    apply integrableOn_ball_of_norm_le_rpow (C:=1) (α:=2) (by simp [E]) (by norm_num [E])
      ?_ hKm.aestronglyMeasurable
    filter_upwards [] with z
    rw [hKn,one_mul,Real.rpow_neg (norm_nonneg _),Real.rpow_two]
  let K : E → E := (Metric.ball (0:E) 1).indicator coulomb
  have hKi : Integrable K := hnear.integrable_indicator measurableSet_ball
  intro X
  have hKX : Integrable (fun y => K (X-y)) := (integrable_comp_sub_left K X).mpr hKi
  have hi : Integrable (fun y => density g y • K (X-y)) := by
    apply (hKX.norm.const_mul C).mono'
      (hdm.aestronglyMeasurable.smul
        ((hKm.indicator measurableSet_ball).comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    filter_upwards [] with y
    change ‖density g y • K (X-y)‖ ≤ C*‖K (X-y)‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hdn y)]
    exact mul_le_mul_of_nonneg_right (hdb y) (norm_nonneg _)
  have hfar : Integrable (fun y => density g y • (coulomb (X-y)-K (X-y))) := by
    apply hdi.mono' ?_ ?_
    · exact hdm.aestronglyMeasurable.smul
        ((hKm.sub (hKm.indicator measurableSet_ball)).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    · filter_upwards [] with y
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hdn y)]
      apply mul_le_of_le_one_right (hdn y)
      by_cases hy : X-y ∈ Metric.ball (0:E) 1
      · simp [K,hy]
      · have hn : 1≤‖X-y‖ := by simpa only [Metric.mem_ball,dist_zero_right,not_lt] using hy
        simp only [K,Set.indicator_of_notMem hy,sub_zero,hKn]
        exact inv_le_one_of_one_le₀ (by nlinarith)
  apply (hi.add hfar).congr
  filter_upwards [] with y
  change density g y • K (X-y) + density g y • (coulomb (X-y)-K (X-y)) =
    density g y • coulomb (X-y)
  module



/-- F01: polynomial momentum tails absorb every fixed nonnegative logarithmic power. -/
theorem polynomial_log_tail_integrable (b k : ℝ) (hb : 3 < b) (hk : 0 ≤ k) :
    Integrable (fun p : E => (γ p) ^ (-b) * L (γ p) ^ k) := by
  let ε : ℝ := (b - 3) / (2 * (k + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hexp : 3 < b - ε * k := by
    have heq : ε * (2 * (k + 1)) = b - 3 := by
      dsimp [ε]
      field_simp
    nlinarith
  have hint : Integrable (fun p : E => γ p ^ (-(b - ε * k))) := by
    have hd : (Module.finrank ℝ E : ℝ) < b - ε * k := by simpa [E, HFM.Space] using hexp
    convert integrable_rpow_neg_one_add_norm_sq (μ := volume) hd using 1
    funext p
    exact (Real.rpow_div_two_eq_sqrt (-(b - ε * k)) (by positivity)).symm
  apply (hint.const_mul ((1 + 1 / ε) ^ k)).mono'
  · have hg : Continuous (γ : E → ℝ) := by unfold γ HFM.gamma HFM.bracket; fun_prop
    have hgp : ∀ p : E, 0 < γ p := by intro p; unfold γ HFM.gamma HFM.bracket; positivity
    have hL : Continuous (fun p : E => L (γ p)) := by
      unfold L HFM.logWeight
      exact continuous_const.add (hg.log (fun p => ne_of_gt (hgp p)))
    have hLpos : ∀ p : E, 0 < L (γ p) := by
      intro p
      have hg1 : 1 ≤ γ p := by
        unfold γ HFM.gamma HFM.bracket
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        nlinarith [sq_nonneg ‖p‖]
      have := Real.log_nonneg hg1
      unfold L HFM.logWeight
      linarith
    exact ((hg.rpow_const (fun p => Or.inl (ne_of_gt (hgp p)))).mul
      (hL.rpow_const (fun p => Or.inl (ne_of_gt (hLpos p))))).aestronglyMeasurable
  · filter_upwards [] with p
    have hg1 : 1 ≤ γ p := by
      unfold γ HFM.gamma HFM.bracket
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith [sq_nonneg ‖p‖]
    have hgp : 0 < γ p := lt_of_lt_of_le zero_lt_one hg1
    have hpow1 : 1 ≤ γ p ^ ε := Real.one_le_rpow hg1 hε.le
    have hlog : Real.log (γ p) ≤ γ p ^ ε / ε := Real.log_le_rpow_div hgp.le hε
    have hbound : L (γ p) ≤ (1 + 1 / ε) * γ p ^ ε := by
      unfold L HFM.logWeight
      have : 1 + γ p ^ ε / ε ≤ (1 + 1 / ε) * γ p ^ ε := by
        simp only [div_eq_mul_inv, one_mul]
        nlinarith
      linarith
    have hL0 : 0 ≤ L (γ p) := by unfold L HFM.logWeight; linarith [Real.log_nonneg hg1]
    have hkbound := Real.rpow_le_rpow hL0 hbound hk
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hgp.le] at hkbound
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hgp.le _) (Real.rpow_nonneg hL0 _))]
    calc
      γ p ^ (-b) * L (γ p) ^ k ≤ γ p ^ (-b) * ((1 + 1 / ε) ^ k * γ p ^ (ε * k)) :=
        mul_le_mul_of_nonneg_left hkbound (Real.rpow_nonneg hgp.le _)
      _ = (1 + 1 / ε) ^ k * γ p ^ (-(b - ε * k)) := by
        rw [← mul_assoc, mul_comm (γ p ^ (-b)), mul_assoc, ← Real.rpow_add hgp]
        congr 2
        ring

/-- F01: uniform shifted polynomial tail, with the sharp three-dimensional scaling. -/
theorem shifted_tail_bound (b : ℝ) (hb : 3 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N →
      (∫⁻ p : E, nn ((N + γ p) ^ (-b))) ≤ nn (C * N ^ (3 - b)) := by
  let f : E → ℝ := fun p => (1 + ‖p‖) ^ (-b)
  have hf : Integrable f := by
    apply integrable_one_add_norm
    simpa [E] using hb
  let A : ℝ := ∫ p, f p
  have hA : 0 ≤ A := integral_nonneg (fun p => Real.rpow_nonneg (by positivity) _)
  refine ⟨A + 1, by positivity, ?_⟩
  intro N hN
  have hNp : 0 < N := lt_of_lt_of_le zero_lt_one hN
  let g : E → ℝ := fun p => N ^ (-b) * f (N⁻¹ • p)
  have hg : Integrable g := (hf.comp_smul (inv_ne_zero hNp.ne')).const_mul _
  have hgn : ∀ p, 0 ≤ g p := by intro p; dsimp [g, f]; positivity
  have hgeq : ∀ p, g p = (N + ‖p‖) ^ (-b) := by
    intro p
    dsimp [g, f]
    rw [← Real.mul_rpow hNp.le (by positivity)]
    congr 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNp)]
    field_simp
  have hbound : ∀ p, (N + γ p) ^ (-b) ≤ g p := by
    intro p
    rw [hgeq]
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    have hn : ‖p‖ ≤ γ p := by
      unfold HFM.Static.γ HFM.gamma HFM.bracket
      rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
      nlinarith
    linarith
  calc
    (∫⁻ p : E, nn ((N + γ p) ^ (-b))) ≤ ∫⁻ p : E, nn (g p) :=
      lintegral_mono (fun p => ENNReal.ofReal_le_ofReal (hbound p))
    _ = nn (∫ p, g p) := (ofReal_integral_eq_lintegral_ofReal hg (Filter.Eventually.of_forall hgn)).symm
    _ ≤ nn ((A + 1) * N ^ (3 - b)) := by
      apply ENNReal.ofReal_le_ofReal
      have hi : (∫ p, g p) = N ^ (-b) * (N ^ 3 * A) := by
        dsimp [g]
        rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume f hNp.le]
        simp [E, A]
      rw [hi]
      have heq : N ^ (-b) * N ^ (3 : ℕ) = N ^ (3 - b) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hNp]
        congr 1
        ring
      rw [← mul_assoc, heq]
      nlinarith [Real.rpow_pos_of_pos hNp (3-b)]

/-- F01: spatial polynomial integrability has threshold three, not one. -/
theorem polynomial_spatial_integrable (a : ℝ) (ha : 3 < a) :
    Integrable (fun x : E => (γ x) ^ (-a)) := by
  have hdim : (Module.finrank ℝ E : ℝ) < a := by
    simpa [E, HFM.Space] using ha
  have h := integrable_rpow_neg_one_add_norm_sq (μ := volume) hdim
  convert h using 1
  funext x
  unfold γ HFM.gamma HFM.bracket
  exact (Real.rpow_div_two_eq_sqrt (-a) (by positivity)).symm


/-- F01: local Coulomb and potential kernel integrability, including exponents 1 and 2. -/
theorem local_inverse_power_integrable (s : ℝ) (hs : 0 < s) (hs3 : s < 3) (R : ℝ) :
    IntegrableOn (fun x : E => ‖x‖ ^ (-s)) (Metric.ball 0 R) := by
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := s) (by simp [E]) ?_ ?_ ?_
  · simpa [E] using hs3
  · filter_upwards [] with x
    simp [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
  · exact (continuous_norm.measurable.pow_const _).aestronglyMeasurable




end HFM.Static

namespace HFM.Static
open MeasureTheory
private theorem fe_velocity_norm_le (p : E) : ‖v p‖ ≤ 1 := by
  have hg : 0 < gamma p := by unfold gamma bracket; positivity
  have hsq : gamma p ^ 2 = 1 + ‖p‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hp : ‖p‖ ≤ gamma p := by nlinarith [norm_nonneg p]
  change ‖(gamma p)⁻¹ • p‖ ≤ 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hg)]
  exact (inv_mul_le_one₀ hg).mpr hp
private theorem coulomb_norm (x : E) : ‖coulomb x‖ = (‖x‖ ^ 2)⁻¹ := by
  by_cases hx : x = 0
  · simp [hx, coulomb, HFM.coulomb]
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    simp only [coulomb, HFM.coulomb, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg x) 3))]
    field_simp
private theorem density_nonneg (g : Density) (hn : ∀ x p, 0 ≤ g x p) (x : E) :
    0 ≤ density g x := integral_nonneg (hn x)
private theorem density_measurable (g : Density) (hg : AEMeasurable (Function.uncurry g) volume) :
    AEMeasurable (density g) volume := by
  have h := hg.aestronglyMeasurable
  rw [Measure.volume_eq_prod] at h
  exact h.integral_prod_right'.aemeasurable
private theorem density_moment_le (g : Density) (hn : ∀ x p, 0 ≤ g x p) (x : E) :
    nn (density g x) ≤ ρ (g x) := by
  by_cases hi : Integrable (g x)
  · exact (density_extended_bridge g x (hn x) hi).le
  · simp [density, HFM.density, integral_undef hi, nn]
end HFM.Static

section replay_0
-- MODULE StaticKineticDensity

open MeasureTheory
open scoped ENNReal
namespace HFM.Static

/-- Global kinetic-density interpolation for the original actual extended moments.
The absolute constant precedes g,F, and their zero cases are included. -/
private theorem kinetic_density_four_thirds :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Density) (F : ℝ),
      BoundedPhase g F → H g < ⊤ →
      (∫⁻ x : E, (ρ (g x)) ^ (4 / 3 : ℝ)) ≤
        nn (C * F ^ (1 / 3 : ℝ)) * H g := by
  have hsplit (h : E → ℝ) (F R : ℝ) (hnonneg : ∀ p, 0 ≤ h p) (hbound : ∀ p, h p ≤ F) (hR : 0 < R) :
      ρ h ≤ nn F * (nn R ^ 3 * nn (Real.pi * 4 / 3)) + nn (R⁻¹) * e h := by
    have hγ (p : E) : ‖p‖ ≤ γ p := by
      have hs := Real.sq_sqrt (show 0 ≤ 1 + ‖p‖ ^ 2 by positivity)
      have hp := Real.sqrt_nonneg (1 + ‖p‖ ^ 2)
      dsimp [γ, HFM.gamma, HFM.bracket]
      nlinarith [norm_nonneg p]
    have hpt (p : E) : nn (h p) ≤
        (Metric.ball (0 : E) R).indicator (fun _ => nn F) p + nn (R⁻¹) * nn (γ p * h p) := by
      by_cases hp : p ∈ Metric.ball (0 : E) R
      · rw [Set.indicator_of_mem hp]
        exact (ENNReal.ofReal_le_ofReal (hbound p)).trans (le_add_right le_rfl)
      · rw [Set.indicator_of_notMem hp, zero_add]; unfold nn; rw [← ENNReal.ofReal_mul (le_of_lt (inv_pos.mpr hR))]
        apply ENNReal.ofReal_le_ofReal
        have hn : R ≤ ‖p‖ := by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hp
        have hc : 1 ≤ R⁻¹ * γ p := (one_le_inv_mul₀ hR).mpr (hn.trans (hγ p))
        nlinarith [hnonneg p]
    calc
      ρ h = ∫⁻ p, nn (h p) := by simp [ρ, mom]
      _ ≤ ∫⁻ p, (Metric.ball (0 : E) R).indicator (fun _ => nn F) p + nn (R⁻¹) * nn (γ p * h p) := lintegral_mono hpt
      _ = nn F * (nn R ^ 3 * nn (Real.pi * 4 / 3)) + nn (R⁻¹) * e h := by
        rw [lintegral_add_left ((measurable_const.indicator measurableSet_ball)),
          lintegral_indicator_const measurableSet_ball, lintegral_const_mul' (nn (R⁻¹)) _ (show nn (R⁻¹) ≠ ⊤ from ENNReal.ofReal_ne_top)]
        simp [EuclideanSpace.volume_ball_fin_three, e, mom, nn]
  have hlocal (h : E → ℝ) (F : ℝ) (hnonneg : ∀ p, 0 ≤ h p) (hbound : ∀ p, h p ≤ F) (he : e h < ⊤) :
      ρ h ^ (4 / 3 : ℝ) ≤ nn ((128 * (Real.pi * 4 / 3)) ^ (1 / 3 : ℝ) * F ^ (1 / 3 : ℝ)) * e h := by
    have hF : 0 ≤ F := (hnonneg 0).trans (hbound 0)
    have hγ (p : E) : 1 ≤ γ p := by
      have hs := Real.sq_sqrt (show 0 ≤ 1 + ‖p‖ ^ 2 by positivity)
      have hp := Real.sqrt_nonneg (1 + ‖p‖ ^ 2)
      dsimp [γ, HFM.gamma, HFM.bracket]
      nlinarith [sq_nonneg ‖p‖]
    have hre : ρ h ≤ e h := by
      apply lintegral_mono
      intro p
      apply ENNReal.ofReal_le_ofReal
      dsimp
      nlinarith [hγ p, hnonneg p]
    have hrfin : ρ h ≠ ⊤ := ne_top_of_le_ne_top he.ne hre
    by_cases hr0 : ρ h = 0
    · simp [hr0]
    have hr : 0 < (ρ h).toReal := ENNReal.toReal_pos hr0 hrfin
    have hepos : 0 < (e h).toReal := hr.trans_le ((ENNReal.toReal_le_toReal hrfin he.ne).mpr hre)
    let R : ℝ := 4 * (e h).toReal / (ρ h).toReal
    have hR : 0 < R := by dsimp [R]; positivity
    have hs := hsplit h F R hnonneg hbound hR
    have ht : (ρ h).toReal ≤ F * (R ^ 3 * (Real.pi * 4 / 3)) + R⁻¹ * (e h).toReal := by
      have hf : nn F * (nn R ^ 3 * nn (Real.pi * 4 / 3)) + nn (R⁻¹) * e h ≠ ⊤ := by
        unfold nn
        exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top), ENNReal.mul_ne_top ENNReal.ofReal_ne_top he.ne⟩
      have hx := (ENNReal.toReal_le_toReal hrfin hf).mpr hs
      have h1 : nn F * (nn R ^ 3 * nn (Real.pi * 4 / 3)) ≠ ⊤ := (ENNReal.add_ne_top.mp hf).1
      have h2 : nn (R⁻¹) * e h ≠ ⊤ := (ENNReal.add_ne_top.mp hf).2
      rw [ENNReal.toReal_add h1 h2] at hx
      simpa [nn, ENNReal.toReal_mul, ENNReal.toReal_pow, hF, hR.le,
        show 0 ≤ Real.pi * 4 / 3 by positivity, inv_nonneg.mpr hR.le] using hx
    have hpow : (ρ h).toReal ^ 4 ≤ (128 * (Real.pi * 4 / 3)) * F * (e h).toReal ^ 3 := by
      dsimp [R] at ht
      field_simp at ht
      ring_nf at ht ⊢
      nlinarith [show 0 ≤ F * (e h).toReal ^ 3 * Real.pi by positivity]
    have hp := Real.rpow_le_rpow (show 0 ≤ (ρ h).toReal ^ 4 by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hroot : (ρ h).toReal ^ (4 / 3 : ℝ) ≤
        (128 * (Real.pi * 4 / 3)) ^ (1 / 3 : ℝ) * F ^ (1 / 3 : ℝ) * (e h).toReal := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hF] at hp
      have h4 : ((ρ h).toReal ^ 4) ^ (1 / 3 : ℝ) = (ρ h).toReal ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num
      have h3 : ((e h).toReal ^ 3) ^ (1 / 3 : ℝ) = (e h).toReal := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hepos.le]; norm_num
      rwa [h4, h3] at hp
    apply (ENNReal.toReal_le_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hrfin)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top he.ne)).mp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    simpa only [← ENNReal.toReal_rpow] using hroot
  refine ⟨(128 * (Real.pi * 4 / 3)) ^ (1 / 3 : ℝ), by positivity, ?_⟩
  intro g F hg hH
  have hm : AEMeasurable (fun x => e (g x)) volume := by
    have hγ : Measurable (fun q : E × E => γ q.2) := by
      unfold γ HFM.gamma HFM.bracket
      fun_prop
    have hj : AEMeasurable (fun q : E × E => nn (γ q.2 * g q.1 q.2)) volume :=
      (hγ.aemeasurable.mul hg.measurable).ennreal_ofReal
    exact hj.lintegral_prod_right'
  have he : ∀ᵐ x, e (g x) < ⊤ := ae_lt_top' hm hH.ne
  calc
    (∫⁻ x, ρ (g x) ^ (4 / 3 : ℝ)) ≤
        ∫⁻ x, nn ((128 * (Real.pi * 4 / 3)) ^ (1 / 3 : ℝ) * F ^ (1 / 3 : ℝ)) * e (g x) := by
      apply lintegral_mono_ae
      filter_upwards [he] with x hex
      exact hlocal (g x) F (hg.nonneg x) (hg.bound x) hex
    _ = nn ((128 * (Real.pi * 4 / 3)) ^ (1 / 3 : ℝ) * F ^ (1 / 3 : ℝ)) * H g :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
end HFM.Static

end replay_0

section replay_1
-- MODULE StaticYoungPair
open MeasureTheory
open scoped ENNReal
namespace HFM.Static
private theorem young_pair_finite (R K : E → ℝ≥0∞)
    (hR : AEMeasurable R volume) (hK : Measurable K)
    (hR43 : (∫⁻ x : E, R x ^ (4 / 3 : ℝ)) < ⊤)
    (hK2 : (∫⁻ r : E, K r ^ 2) < ⊤) :
    (∫⁻ q : E × E, R q.1 * R q.2 * K (q.1 - q.2)
      ∂((volume : Measure E).prod volume)) < ⊤ := by
  have hmain : ∀ S : E → ℝ≥0∞, Measurable S →
      (∫⁻ x, S x ^ (4/3:ℝ)) < ⊤ →
      (∫⁻ q : E × E, S q.1 * S q.2 * K (q.1-q.2)
        ∂((volume : Measure E).prod volume)) < ⊤ := by
    intro S hS hS43
    let A := ∫⁻ x, S x ^ (4/3:ℝ)
    let C := A ^ (1/2:ℝ) * A ^ (1/2:ℝ)
    have hAt : A ≠ ⊤ := hS43.ne
    have hCt : C ≠ ⊤ := ENNReal.mul_ne_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hAt).ne
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hAt).ne
    have hpow : ∀ a : ℝ≥0∞, (a ^ (2/3:ℝ)) ^ 2 = a ^ (4/3:ℝ) := by
      intro a
      rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
      norm_num
    have hCS : ∀ (f g : E → ℝ≥0∞), Measurable f → Measurable g →
        (∫⁻ x, f x*g x) ≤ (∫⁻ x, f x^2) ^ (1/2:ℝ) * (∫⁻ x, g x^2) ^ (1/2:ℝ) := by
      intro f g hf hg
      simpa only [Pi.mul_apply, ENNReal.rpow_two] using
        ENNReal.lintegral_mul_le_Lp_mul_Lq volume
          (show (2:ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff]) hf.aemeasurable hg.aemeasurable
    have hcorr : ∀ r : E, (∫⁻ y, S (r+y) ^ (2/3:ℝ) * S y ^ (2/3:ℝ)) ≤ C := by
      intro r
      have ht := hCS (fun y => S (r+y) ^ (2/3:ℝ)) (fun y => S y ^ (2/3:ℝ))
        ((hS.comp (measurable_const.add measurable_id)).pow_const _) (hS.pow_const _)
      simp_rw [hpow] at ht
      have htr : (∫⁻ y, S (r+y) ^ (4/3:ℝ)) = A := by
        simpa [A, add_comm] using lintegral_add_right_eq_self (fun y => S y ^ (4/3:ℝ)) r
      simpa only [htr] using ht
    let T : E × E → ℝ≥0∞ := fun q => S q.1 ^ (2/3:ℝ) * S q.2 ^ (2/3:ℝ) * K (q.1-q.2)^2
    have hTm : Measurable T := by dsimp [T]; fun_prop
    have hT : (∫⁻ q, T q ∂((volume : Measure E).prod volume)) < ⊤ := by
      calc
        _ = ∫⁻ y : E, ∫⁻ x : E, S x ^ (2/3:ℝ) * S y ^ (2/3:ℝ) * K (x-y)^2 := by
          exact lintegral_prod_symm _ hTm.aemeasurable
        _ = ∫⁻ y : E, ∫⁻ r : E, S (r+y) ^ (2/3:ℝ) * S y ^ (2/3:ℝ) * K r^2 := by
          apply lintegral_congr
          intro y
          simpa only [add_sub_cancel_right] using
            (lintegral_add_right_eq_self (fun x : E => S x ^ (2/3:ℝ) * S y ^ (2/3:ℝ) * K (x-y)^2) y).symm
        _ = ∫⁻ r : E, ∫⁻ y : E, S (r+y) ^ (2/3:ℝ) * S y ^ (2/3:ℝ) * K r^2 := by
          apply lintegral_lintegral_swap
          exact (show Measurable (fun q : E × E => S (q.2+q.1) ^ (2/3:ℝ) * S q.1 ^ (2/3:ℝ) * K q.2^2) by fun_prop).aemeasurable
        _ ≤ ∫⁻ r : E, C * K r^2 := by
          apply lintegral_mono
          intro r
          change (∫⁻ y : E, (S (r+y) ^ (2/3:ℝ) * S y ^ (2/3:ℝ)) * K r^2) ≤ C * K r^2
          rw [lintegral_mul_const (K r^2) (show Measurable (fun y : E => S (r+y) ^ (2/3:ℝ) * S y ^ (2/3:ℝ)) by fun_prop)]
          exact mul_le_mul_left (hcorr r) _
        _ = C * ∫⁻ r : E, K r^2 := lintegral_const_mul' C _ hCt
        _ < ⊤ := ENNReal.mul_lt_top hCt.lt_top hK2
    let f : E × E → ℝ≥0∞ := fun q => S q.1 ^ (2/3:ℝ) * S q.2 ^ (2/3:ℝ)
    let g : E × E → ℝ≥0∞ := fun q => S q.1 ^ (1/3:ℝ) * S q.2 ^ (1/3:ℝ) * K (q.1-q.2)
    have hfm : Measurable f := by dsimp [f]; fun_prop
    have hgm : Measurable g := by dsimp [g]; fun_prop
    have hf2 : (∫⁻ q, f q^2 ∂((volume : Measure E).prod volume)) < ⊤ := by
      simp only [f, mul_pow, hpow]
      rw [lintegral_prod_mul (hS.pow_const _).aemeasurable (hS.pow_const _).aemeasurable]
      exact ENNReal.mul_lt_top hS43 hS43
    have hg2 : (∫⁻ q, g q^2 ∂((volume : Measure E).prod volume)) < ⊤ := by
      have hp : ∀ a : ℝ≥0∞, (a ^ (1/3:ℝ))^2 = a ^ (2/3:ℝ) := by
        intro a
        rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
        norm_num
      simpa only [g, mul_pow, hp] using hT
    have hfactor : ∀ q : E × E, S q.1 * S q.2 * K (q.1-q.2) = f q * g q := by
      intro q
      have hp : ∀ a : ℝ≥0∞, a ^ (2/3:ℝ) * a ^ (1/3:ℝ) = a := by
        intro a
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
        norm_num
      dsimp [f,g]
      calc
        _ = (S q.1 ^ (2/3:ℝ) * S q.1 ^ (1/3:ℝ)) *
            (S q.2 ^ (2/3:ℝ) * S q.2 ^ (1/3:ℝ)) * K (q.1-q.2) := by rw [hp, hp]
        _ = _ := by ac_rfl
    simp_rw [hfactor]
    apply lt_of_le_of_lt (ENNReal.lintegral_mul_le_Lp_mul_Lq ((volume : Measure E).prod volume)
      (show (2:ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff]) hfm.aemeasurable hgm.aemeasurable)
    simp only [ENNReal.rpow_two]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf2.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hg2.ne)
  have hmk := hR.ae_eq_mk
  have hmk43 : (∫⁻ x, (hR.mk R) x ^ (4/3:ℝ)) < ⊤ := by
    have heq : (∫⁻ x, R x ^ (4/3:ℝ)) = ∫⁻ x, (hR.mk R) x ^ (4/3:ℝ) :=
      lintegral_congr_ae (hmk.fun_comp (fun a => a ^ (4/3:ℝ)))
    exact heq ▸ hR43
  have hpair : (fun q : E × E => R q.1 * R q.2 * K (q.1-q.2)) =ᵐ[((volume : Measure E).prod volume)]
      (fun q : E × E => (hR.mk R) q.1 * (hR.mk R) q.2 * K (q.1-q.2)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hmk, Measure.quasiMeasurePreserving_snd.ae hmk] with q h1 h2
    rw [h1,h2]
  rw [lintegral_congr_ae hpair]
  exact hmain _ hR.measurable_mk hmk43
end HFM.Static

end replay_1

section replay_2
-- MODULE JointProviders

end replay_2

section replay_3
-- MODULE StaticBondEndpointsMeasure

open MeasureTheory
open scoped Matrix.Norms.Elementwise
namespace HFM.Static
local instance : ContinuousENorm Tensor := SeminormedAddGroup.toContinuousENorm

private def bondEndpoints (θ : ℝ) (q : E × E) : E × E :=
  (q.1 - θ • q.2, q.1 + (1 - θ) • q.2)

private theorem bondEndpoints_measurePreserving (θ : ℝ) :
    MeasurePreserving (bondEndpoints θ)
      ((volume : Measure E).prod volume) ((volume : Measure E).prod volume) := by
  have hs : MeasurePreserving (fun q : E × E => (q.1, q.2 + -(θ • q.1)))
      ((volume : Measure E).prod volume) ((volume : Measure E).prod volume) := by
    apply (MeasurePreserving.id (volume : Measure E)).skew_product
      (g := fun r x : E => x + -(θ • r)) (by fun_prop)
    exact Filter.Eventually.of_forall (fun r => map_add_right_eq_self volume (-(θ • r)))
  have hswap : MeasurePreserving (Prod.swap : E × E → E × E)
      ((volume : Measure E).prod volume) ((volume : Measure E).prod volume) :=
    Measure.measurePreserving_swap
  have hS := hswap.comp (hs.comp hswap)
  have hf := (measurePreserving_prod_add (volume : Measure E) volume).comp hS
  convert hf using 1
  funext q
  dsimp [bondEndpoints, Function.comp_def]
  congr 1
  module

end HFM.Static

end replay_3

section replay_4
-- MODULE StaticPairPotential

open MeasureTheory
open scoped Matrix.Norms.Elementwise ENNReal NNReal
namespace HFM.Static

-- Exact elementwise seminormed-group extended norm used by the original target.
local instance : ContinuousENorm Tensor := SeminormedAddGroup.toContinuousENorm


/-- Finite Coulomb pair potential from exactly bounded phase density and finite H.
The density factors remain extended integrals, without a toReal shortcut. -/
private theorem coulomb_pair_potential_finite (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) :
    (∫⁻ y₁ : E, ∫⁻ y₂ : E,
      ρ (g y₁) * ρ (g y₂) * nn (‖y₁ - y₂‖⁻¹)) < ⊤ := by
  have hrho_meas : AEMeasurable (fun x => ρ (g x)) volume := by
    simpa only [ρ, mom, nn, one_mul, Function.uncurry] using hg.measurable.ennreal_ofReal.lintegral_prod_right'
  have hmass : mass g ≤ H g := by
    apply lintegral_mono
    intro x
    apply lintegral_mono
    intro p
    apply ENNReal.ofReal_le_ofReal
    dsimp
    have hgam : 1 ≤ γ p := by
      unfold γ HFM.gamma HFM.bracket
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖p‖])
    simpa using le_mul_of_one_le_left (hg.nonneg x p) hgam
  have hmfin : mass g < ⊤ := hmass.trans_lt hH
  let K : E → ℝ≥0∞ := (Metric.ball (0 : E) 1).indicator (fun r => nn (‖r‖⁻¹))
  have hKm : Measurable K := by
    apply Measurable.indicator _ measurableSet_ball
    unfold nn
    fun_prop
  have hK2 : (∫⁻ r : E, K r ^ 2) < ⊤ := by
    have hi : IntegrableOn (fun r : E => (‖r‖ ^ 2)⁻¹) (Metric.ball 0 1) := by
      apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2)
        (by simp [E]) (by norm_num [E]) ?_ (by fun_prop)
      filter_upwards [] with r
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
        one_mul, Real.rpow_neg (norm_nonneg _), Real.rpow_two]
    have hii := hi.integrable_indicator measurableSet_ball
    have heq : (fun r : E => K r ^ 2) =
        (fun r : E => ENNReal.ofReal ((Metric.ball (0 : E) 1).indicator
          (fun z : E => (‖z‖ ^ 2)⁻¹) r)) := by
      funext r
      by_cases hr : r ∈ Metric.ball (0 : E) 1
      · simp [K, hr, nn, ← ENNReal.ofReal_pow, inv_pow]
      · simp [K, hr]
    rw [heq]
    apply (hasFiniteIntegral_iff_ofReal ?_).mp hii.2
    apply Filter.Eventually.of_forall
    intro r
    by_cases hr : r ∈ Metric.ball (0 : E) 1 <;> simp [hr, inv_nonneg]
  have hpairm : AEMeasurable (fun q : E × E => ρ (g q.1) * ρ (g q.2))
      ((volume : Measure E).prod volume) := hrho_meas.comp_fst.mul hrho_meas.comp_snd
  have hnm : AEMeasurable (fun q : E × E => ρ (g q.1) * ρ (g q.2) * K (q.1 - q.2))
      ((volume : Measure E).prod volume) :=
    hpairm.mul (hKm.comp (measurable_fst.sub measurable_snd)).aemeasurable
  have hnear : (∫⁻ q : E × E, ρ (g q.1) * ρ (g q.2) * K (q.1 - q.2)
      ∂((volume : Measure E).prod volume)) < ⊤ := by
    obtain ⟨C, _, hC⟩ := kinetic_density_four_thirds
    have h43 : (∫⁻ x : E, ρ (g x) ^ (4 / 3 : ℝ)) < ⊤ :=
      (hC g F hg hH).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hH)
    exact young_pair_finite (fun x => ρ (g x)) K hrho_meas hKm h43 hK2
  have hmasspair : (∫⁻ q : E × E, ρ (g q.1) * ρ (g q.2)
      ∂((volume : Measure E).prod volume)) = mass g * mass g := by
    rw [lintegral_prod _ hpairm]
    simp_rw [lintegral_const_mul'' _ hrho_meas]
    rw [lintegral_mul_const'' _ hrho_meas]
    rfl
  have htotal : (∫⁻ q : E × E, ρ (g q.1) * ρ (g q.2) * nn (‖q.1 - q.2‖⁻¹)
      ∂((volume : Measure E).prod volume)) < ⊤ := by
    calc
      _ ≤ ∫⁻ q : E × E, (ρ (g q.1) * ρ (g q.2) * K (q.1 - q.2) +
          ρ (g q.1) * ρ (g q.2)) ∂((volume : Measure E).prod volume) := by
        apply lintegral_mono
        intro q
        by_cases hq : q.1 - q.2 ∈ Metric.ball (0 : E) 1
        · simp only [K, Set.indicator_of_mem hq]
          exact le_self_add
        · have hnorm : 1 ≤ ‖q.1 - q.2‖ := by
            simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hq
          have hk : nn (‖q.1 - q.2‖⁻¹) ≤ 1 := by
            simpa only [nn, ENNReal.ofReal_one] using
              ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ hnorm)
          simp only [K, Set.indicator_of_notMem hq, mul_zero, zero_add]
          exact mul_le_of_le_one_right' hk
      _ = (∫⁻ q : E × E, ρ (g q.1) * ρ (g q.2) * K (q.1 - q.2)
          ∂((volume : Measure E).prod volume)) + mass g * mass g := by
        rw [lintegral_add_left' hnm, hmasspair]
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hnear, ENNReal.mul_lt_top hmfin hmfin⟩
  have htm : AEMeasurable (fun q : E × E => ρ (g q.1) * ρ (g q.2) * nn (‖q.1 - q.2‖⁻¹)) ((volume : Measure E).prod volume) := hpairm.mul (by unfold nn; fun_prop : Measurable (fun q : E × E => nn (‖q.1 - q.2‖⁻¹))).aemeasurable
  rw [lintegral_prod _ htm] at htotal
  exact htotal



end HFM.Static

end replay_4

section replay_5
-- MODULE JointBondProviders

end replay_5

section replay_6
-- MODULE StaticBondIntegrability

open MeasureTheory
open scoped Matrix.Norms.Elementwise ENNReal NNReal
namespace HFM.Static
local instance : ContinuousENorm Tensor := SeminormedAddGroup.toContinuousENorm

theorem bond_integrability_representatives (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) :
    Integrable (fun q : E × (ℝ × E) => bondStressIntegrand g q.1 q.2.1 q.2.2)
      ((volume : Measure E).prod ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume)) ∧
    Integrable (fun q : E × (ℝ × E) => bondFluxIntegrand g q.1 q.2.1 q.2.2)
      ((volume : Measure E).prod ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume)) ∧
    (∀ᵐ x : E,
      IntegrableOn (fun θ : ℝ => ∫ r : E, bondStressIntegrand g x θ r) (Set.Icc 0 1) ∧
      IntegrableOn (fun θ : ℝ => ∫ r : E, bondFluxIntegrand g x θ r) (Set.Icc 0 1) ∧
      ∀ᵐ θ ∂volume.restrict (Set.Icc (0 : ℝ) 1),
        Integrable (bondStressIntegrand g x θ) ∧ Integrable (bondFluxIntegrand g x θ)) := by
  have hdn : ∀ x, 0 ≤ density g x := density_nonneg g hg.nonneg
  have hdm : AEMeasurable (density g) volume := density_measurable g hg.measurable

  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hmp (θ : ℝ) : MeasurePreserving (bondEndpoints θ)
      ((volume : Measure E).prod volume) ((volume : Measure E).prod volume) :=
    bondEndpoints_measurePreserving θ
  have hswap : MeasurePreserving (fun q : E × (ℝ × E) => (q.2.1, (q.1, q.2.2)))
      ((volume : Measure E).prod (ν.prod volume)) (ν.prod ((volume : Measure E).prod volume)) := by
    have h₁ := (measurePreserving_prodAssoc (volume : Measure E) ν (volume : Measure E)).symm
    have h₂ := (Measure.measurePreserving_swap (μ := (volume : Measure E)) (ν := ν)).prod
      (MeasurePreserving.id (volume : Measure E))
    have h₃ := measurePreserving_prodAssoc ν (volume : Measure E) (volume : Measure E)
    exact h₃.comp (h₂.comp h₁)
  have ht : MeasurePreserving
      (fun q : E × (ℝ × E) => (q.2.1, bondEndpoints q.2.1 (q.1, q.2.2)))
      ((volume : Measure E).prod (ν.prod volume)) (ν.prod ((volume : Measure E).prod volume)) := by
    have hh := (MeasurePreserving.id ν).skew_product
      (g := fun θ q => bondEndpoints θ q) (by unfold bondEndpoints; fun_prop)
      (Filter.Eventually.of_forall (fun θ => (hmp θ).map_eq))
    exact hh.comp hswap
  have hrho : AEMeasurable (fun x => ρ (g x)) volume := by
    simpa only [ρ, mom, nn, one_mul, Function.uncurry] using
      hg.measurable.ennreal_ofReal.lintegral_prod_right'
  let Q : E × E → ℝ := fun q => density g q.1 * density g q.2 * ‖q.1 - q.2‖⁻¹
  have hQm : AEMeasurable Q ((volume : Measure E).prod volume) := by
    exact (hdm.comp_fst.mul hdm.comp_snd).mul
      (by fun_prop : Measurable (fun q : E × E => ‖q.1 - q.2‖⁻¹)).aemeasurable
  have hQ : Integrable Q ((volume : Measure E).prod volume) := by
    apply (lintegral_ofReal_ne_top_iff_integrable hQm.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun q => by
        dsimp [Q]
        exact mul_nonneg (mul_nonneg (hdn q.1) (hdn q.2)) (inv_nonneg.mpr (norm_nonneg _))))).mp
    have hfin := coulomb_pair_potential_finite g F hg hH
    have hm : AEMeasurable (fun q : E × E => ρ (g q.1) * ρ (g q.2) * nn (‖q.1-q.2‖⁻¹))
        ((volume : Measure E).prod volume) := (hrho.comp_fst.mul hrho.comp_snd).mul
          (by unfold nn; fun_prop : Measurable (fun q : E × E => nn (‖q.1-q.2‖⁻¹))).aemeasurable
    rw [← lintegral_prod _ hm] at hfin
    apply ne_top_of_le_ne_top hfin.ne
    apply lintegral_mono
    intro q
    dsimp [Q]
    rw [ENNReal.ofReal_mul (mul_nonneg (hdn q.1) (hdn q.2)), ENNReal.ofReal_mul (hdn q.1)]
    exact mul_le_mul_left (mul_le_mul' (density_moment_le g hg.nonneg q.1) (density_moment_le g hg.nonneg q.2)) _
  have hQT : Integrable (fun q : E × (ℝ × E) => Q (bondEndpoints q.2.1 (q.1, q.2.2)))
      ((volume : Measure E).prod (ν.prod volume)) := by
    have hh := hQ.comp_snd ν
    exact ht.integrable_comp_of_integrable hh
  have hmeas : AEMeasurable (fun q : E × E => γ q.2 * g q.1 q.2) volume := by
    exact (by unfold γ HFM.gamma HFM.bracket; fun_prop : Measurable (fun q : E × E => γ q.2)).aemeasurable.mul hg.measurable
  have henergy : Integrable (fun q : E × E => γ q.2 * g q.1 q.2) := by
    apply (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun q => mul_nonneg (Real.sqrt_nonneg _) (hg.nonneg _ _)))).mp
    rw [Measure.volume_eq_prod, lintegral_prod _ (hmeas.ennreal_ofReal)]
    exact hH.ne
  have hfirst : ∀ᵐ x, Integrable (g x) ∧ Integrable (fun p => g x p • v p) := by
    filter_upwards [henergy.prod_right_ae] with x hx
    have hmx := hx.aestronglyMeasurable
    have hgamm : ∀ p : E, 1 ≤ γ p := by
      intro p
      unfold γ HFM.gamma HFM.bracket
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖p‖])
    have hmg : AEMeasurable (g x) volume := by
      have hh : AEMeasurable (fun p => (γ p)⁻¹ * (γ p * g x p)) volume :=
        (by unfold γ HFM.gamma HFM.bracket; fun_prop : Measurable (fun p : E => (γ p)⁻¹)).aemeasurable.mul hmx.aemeasurable
      convert hh using 1
      ext p
      field_simp [ne_of_gt (lt_of_lt_of_le zero_lt_one (hgamm p))]
    have hi : Integrable (g x) := hx.mono' hmg.aestronglyMeasurable (Filter.Eventually.of_forall (fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg x p)]
      exact le_mul_of_one_le_left (hg.nonneg x p) (hgamm p)))
    refine ⟨hi, hi.mono' ?_ ?_⟩
    · exact hmg.aestronglyMeasurable.smul (by
        unfold v HFM.velocity HFM.gamma HFM.bracket
        exact ((Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))).inv₀ (fun p => ne_of_gt (Real.sqrt_pos.mpr (by change 0 < 1 + ‖p‖ ^ 2; positivity)))).smul continuous_id : Continuous v).aestronglyMeasurable
    · filter_upwards [] with p
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg.nonneg x p)]
      have hv : ‖v p‖ ≤ 1 := HFM.Static.fe_velocity_norm_le p
      nlinarith [hg.nonneg x p]
  have hcurrent_bound : ∀ᵐ x, ‖current g x‖ ≤ density g x := by
    filter_upwards [hfirst] with x hx
    have hrep : density g x = ∫ p, g x p := by
      rfl
    rw [hrep]
    apply norm_integral_le_of_norm_le hx.1
    filter_upwards [] with p
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg.nonneg x p)]
    have hv : ‖v p‖ ≤ 1 := HFM.Static.fe_velocity_norm_le p
    nlinarith [hg.nonneg x p]
  have hdA : AEMeasurable (fun q : E × (ℝ × E) => density g (q.1 - q.2.1 • q.2.2))
      ((volume : Measure E).prod (ν.prod volume)) := by
    exact hdm.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst.comp (Measure.quasiMeasurePreserving_snd.comp ht.quasiMeasurePreserving))
  have hdB : AEMeasurable (fun q : E × (ℝ × E) => density g (q.1 + (1-q.2.1) • q.2.2))
      ((volume : Measure E).prod (ν.prod volume)) := by
    exact hdm.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd.comp (Measure.quasiMeasurePreserving_snd.comp ht.quasiMeasurePreserving))
  have hdiff (x r : E) (θ : ℝ) : ‖(bondEndpoints θ (x,r)).1 - (bondEndpoints θ (x,r)).2‖ = ‖r‖ := by
    have hh : (bondEndpoints θ (x,r)).1 - (bondEndpoints θ (x,r)).2 = -r := by
      dsimp [bondEndpoints]; module
    rw [hh, norm_neg]
  have houter (a b : E) : ‖outer a b‖ ≤ ‖a‖ * ‖b‖ := by
    apply (Matrix.norm_le_iff (by positivity)).mpr
    intro i j
    change ‖a i * b j‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (PiLp.norm_apply_le a i) (PiLp.norm_apply_le b j) (norm_nonneg _) (norm_nonneg _)
  have hsbound (x r : E) (θ : ℝ) : ‖bondStressIntegrand g x θ r‖ ≤ Q (bondEndpoints θ (x,r)) := by
    dsimp [bondStressIntegrand]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by have ha := hdn (x-θ•r); have hb := hdn (x+(1-θ)•r); positivity)]
    calc
      _ ≤ (density g (x-θ•r) * density g (x+(1-θ)•r) / (2 * ‖r‖^3)) * (‖r‖ * ‖r‖) :=
        mul_le_mul_of_nonneg_left (houter r r) (by have ha := hdn (x-θ•r); have hb := hdn (x+(1-θ)•r); positivity)
      _ ≤ Q (bondEndpoints θ (x,r)) := by
        dsimp [Q]
        rw [hdiff]
        dsimp [bondEndpoints]
        by_cases hr : r = 0
        · simp [hr]
        · have hn : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
          have he : (density g (x-θ•r) * density g (x+(1-θ)•r) / (2 * ‖r‖^3)) * (‖r‖ * ‖r‖) =
              (density g (x-θ•r) * density g (x+(1-θ)•r) * ‖r‖⁻¹) / 2 := by field_simp
          rw [he]
          have hp : 0 ≤ density g (x-θ•r) * density g (x+(1-θ)•r) * ‖r‖⁻¹ := by have ha := hdn (x-θ•r); have hb := hdn (x+(1-θ)•r); positivity
          linarith
  have hs : Integrable (fun q : E × (ℝ × E) => bondStressIntegrand g q.1 q.2.1 q.2.2)
      ((volume : Measure E).prod (ν.prod volume)) := by
    apply hQT.mono' ?_ (Filter.Eventually.of_forall (fun q => hsbound q.1 q.2.2 q.2.1))
    exact ((hdA.mul hdB).div (by fun_prop : Measurable (fun q : E × (ℝ × E) => 2 * ‖q.2.2‖^3)).aemeasurable).aestronglyMeasurable.smul
      ((by unfold outer; fun_prop : Continuous (fun r : E => outer r r)).comp_aestronglyMeasurable
        (by fun_prop : Measurable (fun q : E × (ℝ × E) => q.2.2)).aestronglyMeasurable)
  have happly (u a : E) : applyTensor ((1 : Tensor) + outer u u) a = a + dot a u • u := by
    ext i
    simp [applyTensor, outer, dot, PiLp.inner_apply, Finset.sum_add_distrib,
      Finset.mul_sum, add_mul, mul_comm, mul_assoc, Matrix.one_apply]
  have hunit (r : E) : ‖unit r‖ ≤ 1 := by
    by_cases hr : r = 0
    · simp [unit, hr]
    · simp [unit, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr)]
  have happlybound (u a : E) (hu : ‖u‖ ≤ 1) : ‖applyTensor ((1 : Tensor) + outer u u) a‖ ≤ 2 * ‖a‖ := by
    rw [happly]
    calc
      _ ≤ ‖a‖ + ‖dot a u • u‖ := norm_add_le _ _
      _ = ‖a‖ + |dot a u| * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖a‖ + (‖a‖ * ‖u‖) * ‖u‖ := by
        gcongr
        exact abs_real_inner_le_norm a u
      _ ≤ 2 * ‖a‖ := by
        have hh : ‖u‖ * ‖u‖ ≤ 1 := by nlinarith [norm_nonneg u]
        nlinarith [mul_le_mul_of_nonneg_left hh (norm_nonneg a)]
  have hcmeas : AEStronglyMeasurable (current g) volume := by
    have hh : AEStronglyMeasurable (fun q : E × E => g q.1 q.2 • v q.2)
        ((volume : Measure E).prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact hg.measurable.aestronglyMeasurable.smul
        (by unfold v HFM.velocity HFM.gamma HFM.bracket; fun_prop : Measurable (fun q : E × E => v q.2)).aestronglyMeasurable
    exact hh.integral_prod_right'
  have hcA : AEStronglyMeasurable (fun q : E × (ℝ × E) => current g (q.1-q.2.1•q.2.2))
      ((volume : Measure E).prod (ν.prod volume)) :=
    hcmeas.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst.comp (Measure.quasiMeasurePreserving_snd.comp ht.quasiMeasurePreserving))
  have hcB : AEStronglyMeasurable (fun q : E × (ℝ × E) => current g (q.1+(1-q.2.1)•q.2.2))
      ((volume : Measure E).prod (ν.prod volume)) :=
    hcmeas.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd.comp (Measure.quasiMeasurePreserving_snd.comp ht.quasiMeasurePreserving))
  have hcbA : ∀ᵐ q : E × (ℝ × E) ∂((volume : Measure E).prod (ν.prod volume)),
      ‖current g (q.1-q.2.1•q.2.2)‖ ≤ density g (q.1-q.2.1•q.2.2) :=
    (Measure.quasiMeasurePreserving_fst.comp (Measure.quasiMeasurePreserving_snd.comp ht.quasiMeasurePreserving)).ae hcurrent_bound
  have hcbB : ∀ᵐ q : E × (ℝ × E) ∂((volume : Measure E).prod (ν.prod volume)),
      ‖current g (q.1+(1-q.2.1)•q.2.2)‖ ≤ density g (q.1+(1-q.2.1)•q.2.2) :=
    (Measure.quasiMeasurePreserving_snd.comp (Measure.quasiMeasurePreserving_snd.comp ht.quasiMeasurePreserving)).ae hcurrent_bound
  have hθ : ∀ᵐ q : E × (ℝ × E) ∂((volume : Measure E).prod (ν.prod volume)),
      q.2.1 ∈ Set.Icc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc))
  have hfbound : ∀ᵐ q : E × (ℝ × E) ∂((volume : Measure E).prod (ν.prod volume)),
      ‖bondFluxIntegrand g q.1 q.2.1 q.2.2‖ ≤ Q (bondEndpoints q.2.1 (q.1,q.2.2)) := by
    filter_upwards [hcbA, hcbB, hθ] with q hA hB hθq
    let a := density g (q.1-q.2.1•q.2.2)
    let b := density g (q.1+(1-q.2.1)•q.2.2)
    have ha : 0 ≤ a := hdn _
    have hb : 0 ≤ b := hdn _
    have hθ0 := hθq.1
    have hθ1 := hθq.2
    have hw : ‖((1-q.2.1)*b) • current g (q.1-q.2.1•q.2.2) +
        (q.2.1*a) • current g (q.1+(1-q.2.1)•q.2.2)‖ ≤ a*b := by
      calc
        _ ≤ ‖((1-q.2.1)*b) • current g (q.1-q.2.1•q.2.2)‖ +
            ‖(q.2.1*a) • current g (q.1+(1-q.2.1)•q.2.2)‖ := norm_add_le _ _
        _ = ((1-q.2.1)*b) * ‖current g (q.1-q.2.1•q.2.2)‖ +
            (q.2.1*a) * ‖current g (q.1+(1-q.2.1)•q.2.2)‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        _ ≤ ((1-q.2.1)*b)*a + (q.2.1*a)*b := by gcongr
        _ = a*b := by ring
    dsimp [bondFluxIntegrand]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ ≤ (2*‖q.2.2‖)⁻¹ * (2 * ‖((1-q.2.1)*b) • current g (q.1-q.2.1•q.2.2) +
          (q.2.1*a) • current g (q.1+(1-q.2.1)•q.2.2)‖) :=
        mul_le_mul_of_nonneg_left (happlybound _ _ (hunit q.2.2)) (by positivity)
      _ ≤ (2*‖q.2.2‖)⁻¹ * (2*(a*b)) := by gcongr
      _ ≤ Q (bondEndpoints q.2.1 (q.1,q.2.2)) := by
        dsimp [Q]
        rw [hdiff]
        change (2*‖q.2.2‖)⁻¹*(2*(a*b)) ≤ a*b*‖q.2.2‖⁻¹
        by_cases hr : q.2.2 = 0
        · simp [hr]
        · apply le_of_eq; field_simp
  have hf : Integrable (fun q : E × (ℝ × E) => bondFluxIntegrand g q.1 q.2.1 q.2.2)
      ((volume : Measure E).prod (ν.prod volume)) := by
    apply hQT.mono' ?_ hfbound
    let w : E × (ℝ × E) → E := fun q =>
      ((1-q.2.1)*density g (q.1+(1-q.2.1)•q.2.2)) • current g (q.1-q.2.1•q.2.2) +
      (q.2.1*density g (q.1-q.2.1•q.2.2)) • current g (q.1+(1-q.2.1)•q.2.2)
    have hwm : AEStronglyMeasurable w ((volume : Measure E).prod (ν.prod volume)) :=
      (((by fun_prop : Measurable (fun q : E × (ℝ × E) => 1-q.2.1)).aemeasurable.mul hdB).aestronglyMeasurable.smul hcA).add
        (((by fun_prop : Measurable (fun q : E × (ℝ × E) => q.2.1)).aemeasurable.mul hdA).aestronglyMeasurable.smul hcB)
    have hum : AEStronglyMeasurable (fun q : E × (ℝ × E) => unit q.2.2)
        ((volume : Measure E).prod (ν.prod volume)) := by
      exact (by unfold unit; fun_prop : Measurable (fun q : E × (ℝ × E) => unit q.2.2)).aestronglyMeasurable
    change AEStronglyMeasurable (fun q => (2*‖q.2.2‖)⁻¹ • applyTensor ((1:Tensor)+outer (unit q.2.2) (unit q.2.2)) (w q)) _
    simp_rw [happly]
    exact (by fun_prop : Measurable (fun q : E × (ℝ × E) => (2*‖q.2.2‖)⁻¹)).aestronglyMeasurable.smul
      (hwm.add (by
        convert ((hwm.inner (𝕜 := ℝ) hum).smul hum) using 1
        rfl))
  refine ⟨hs, hf, ?_⟩
  filter_upwards [hs.prod_right_ae, hf.prod_right_ae] with x hsx hfx
  refine ⟨hsx.integral_prod_left, hfx.integral_prod_left, ?_⟩
  filter_upwards [hsx.prod_right_ae, hfx.prod_right_ae] with θ hsθ hfθ
  exact ⟨hsθ, hfθ⟩
end HFM.Static

end replay_6


namespace HFM.Static
attribute [local instance] instContinuousENormTensor_framework
/-- Analytic well-definedness obligations implicit before (3.15): no total-integral escape. -/
theorem finite_energy_representatives (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) :
    (∀ᵐ x, Integrable (g x) ∧ Integrable (fun p => g x p • v p)) ∧
    (∀ᵐ x, IntegrableOn (fun θ : ℝ => ∫ r, bondStressIntegrand g x θ r) (Set.Icc 0 1) ∧
      IntegrableOn (fun θ : ℝ => ∫ r, bondFluxIntegrand g x θ r) (Set.Icc 0 1) ∧
      ∀ᵐ θ ∂volume.restrict (Set.Icc (0 : ℝ) 1),
        Integrable (bondStressIntegrand g x θ) ∧ Integrable (bondFluxIntegrand g x θ)) ∧
    (∀ᵐ X, Integrable (fieldIntegrand g X)) := by
  have hdn : ∀ x, 0 ≤ density g x := density_nonneg g hg.nonneg
  have hdm : AEMeasurable (density g) volume := density_measurable g hg.measurable

  have hmeas : AEMeasurable (fun q : E × E => γ q.2 * g q.1 q.2) volume := by
    exact (by unfold γ HFM.gamma HFM.bracket; fun_prop : Measurable (fun q : E × E => γ q.2)).aemeasurable.mul hg.measurable
  have henergy : Integrable (fun q : E × E => γ q.2 * g q.1 q.2) := by
    apply (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun q => mul_nonneg (Real.sqrt_nonneg _) (hg.nonneg _ _)))).mp
    rw [Measure.volume_eq_prod, lintegral_prod _ (hmeas.ennreal_ofReal)]
    exact hH.ne
  have hfirst : ∀ᵐ x, Integrable (g x) ∧ Integrable (fun p => g x p • v p) := by
    filter_upwards [henergy.prod_right_ae] with x hx
    have hmx := hx.aestronglyMeasurable
    have hgamm : ∀ p : E, 1 ≤ γ p := by
      intro p
      unfold γ HFM.gamma HFM.bracket
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖p‖])
    have hmg : AEMeasurable (g x) volume := by
      have hh : AEMeasurable (fun p => (γ p)⁻¹ * (γ p * g x p)) volume :=
        (by unfold γ HFM.gamma HFM.bracket; fun_prop : Measurable (fun p : E => (γ p)⁻¹)).aemeasurable.mul hmx.aemeasurable
      convert hh using 1
      ext p
      field_simp [ne_of_gt (lt_of_lt_of_le zero_lt_one (hgamm p))]
    have hi : Integrable (g x) := hx.mono' hmg.aestronglyMeasurable (Filter.Eventually.of_forall (fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg x p)]
      exact le_mul_of_one_le_left (hg.nonneg x p) (hgamm p)))
    refine ⟨hi, hi.mono' ?_ ?_⟩
    · exact hmg.aestronglyMeasurable.smul (by
        unfold v HFM.velocity HFM.gamma HFM.bracket
        exact ((Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))).inv₀ (fun p => ne_of_gt (Real.sqrt_pos.mpr (by change 0 < 1 + ‖p‖ ^ 2; positivity)))).smul continuous_id : Continuous v).aestronglyMeasurable
    · filter_upwards [] with p
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg.nonneg x p)]
      have hv : ‖v p‖ ≤ 1 := HFM.Static.fe_velocity_norm_le p
      nlinarith [hg.nonneg x p]
  have hrho_meas : AEMeasurable (fun x => ρ (g x)) volume := by
    simpa only [ρ, mom, nn, one_mul, Function.uncurry] using hg.measurable.ennreal_ofReal.lintegral_prod_right'
  have hmass : mass g ≤ H g := by
    apply lintegral_mono
    intro x
    apply lintegral_mono
    intro p
    apply ENNReal.ofReal_le_ofReal
    dsimp
    have hgam : 1 ≤ γ p := by
      unfold γ HFM.gamma HFM.bracket
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖p‖])
    simpa using le_mul_of_one_le_left (hg.nonneg x p) hgam
  have hdensity : Integrable (density g) := by
    have hi := integrable_toReal_of_lintegral_ne_top hrho_meas (lt_of_le_of_lt hmass hH).ne
    apply hi.congr
    filter_upwards [hfirst] with x hx
    have he := congrArg ENNReal.toReal (density_extended_bridge g x (hg.nonneg x) hx.1)
    simpa [nn, ENNReal.toReal_ofReal (hdn x)] using he.symm
  have hcurrent_bound : ∀ᵐ x, ‖current g x‖ ≤ density g x := by
    filter_upwards [hfirst] with x hx
    have hrep : density g x = ∫ p, g x p := by
      rfl
    rw [hrep]
    apply norm_integral_le_of_norm_le hx.1
    filter_upwards [] with p
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg.nonneg x p)]
    have hv : ‖v p‖ ≤ 1 := HFM.Static.fe_velocity_norm_le p
    nlinarith [hg.nonneg x p]
  refine ⟨hfirst, ?_, ?_⟩
  · exact (bond_integrability_representatives g F hg hH).2.2
  · have hKmeas : Measurable coulomb := by unfold coulomb HFM.coulomb; fun_prop
    have hKnorm : ∀ x : E, ‖coulomb x‖ = (‖x‖ ^ 2)⁻¹ :=
      HFM.Static.coulomb_norm
    have hnear : IntegrableOn coulomb (Metric.ball 0 1) := by
      apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) (by simp [E]) (by norm_num [E])
        ?_ hKmeas.aestronglyMeasurable
      filter_upwards [] with x
      rw [hKnorm, one_mul, Real.rpow_neg (norm_nonneg _), Real.rpow_two]
    let K : E → E := (Metric.ball (0 : E) 1).indicator coulomb
    have hKi : Integrable K := hnear.integrable_indicator measurableSet_ball
    have hconv := hdensity.ae_convolution_exists (L := ContinuousLinearMap.lsmul ℝ ℝ) hKi
    filter_upwards [hconv] with X hX
    have hfar : Integrable (fun y => density g y • (coulomb (X-y) - K (X-y))) := by
      apply hdensity.mono' ?_ ?_
      · exact hdensity.aestronglyMeasurable.smul
          ((hKmeas.sub (hKmeas.indicator measurableSet_ball)).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      · filter_upwards [] with y
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hdn y)]
        apply mul_le_of_le_one_right (hdn y)
        by_cases hy : X-y ∈ Metric.ball (0 : E) 1
        · simp [K, hy]
        · have hn : 1 ≤ ‖X-y‖ := by simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hy
          simp only [K, Set.indicator_of_notMem hy, sub_zero, hKnorm]
          exact inv_le_one_of_one_le₀ (by nlinarith)
    change Integrable (fun y => density g y • K (X-y)) at hX
    apply (hX.add hfar).congr
    filter_upwards [] with y
    change density g y • K (X-y) + density g y • (coulomb (X-y) - K (X-y)) =
      density g y • coulomb (X-y)
    module

end HFM.Static

noncomputable section
open MeasureTheory WithLp
open scoped ENNReal NNReal
namespace HFM.Static.Lemma37Latitude

open scoped Pointwise
set_option maxHeartbeats 4000000
theorem P04_sphere_latitude_pushforward :
  ∃ K : ℝ, 0 < K ∧ ∀ (ω : E), ‖ω‖ = 1 →
  ∀ f : ℝ → ℝ, Measurable f → (∀ t, 0 ≤ f t) →
  (∫⁻ u : Metric.sphere (0:E) 1, nn (f (dot ω (u:E)))
    ∂(volume : Measure E).toSphere) ≤
    nn K * ∫⁻ t : ℝ in Set.Icc (-1) 1, nn (f t) := by
  classical
  have parameter_density :
  (∀ B : OrthonormalBasis (Fin 3) ℝ E,
  let Φ : ℝ × ℝ → E := fun q => B.repr.symm
    (toLp 2 ![q.1, Real.sqrt (1-q.1^2)*Real.cos q.2,
      Real.sqrt (1-q.1^2)*Real.sin q.2])
  let D : Set (ℝ × ℝ) := (Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi)
  let μ : Measure (ℝ × ℝ) := ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict D
  let ν : Measure (Set.Ioi (0:ℝ)) := (Measure.volumeIoiPow 2).restrict
    (Set.Iio ⟨1, by norm_num⟩)
  let Ψ : (ℝ × ℝ) × Set.Ioi (0:ℝ) → E := fun p => (p.2:ℝ) • Φ p.1
  let C : (ℝ × ℝ) × Set.Ioi (0:ℝ) → E := fun p => toLp 2 ![p.1.1, p.1.2, (p.2:ℝ)]
  let S : Set E := {p | -1 < p 0 ∧ p 0 < 1 ∧
    -Real.pi < p 1 ∧ p 1 < Real.pi ∧ 0 < p 2 ∧ p 2 < 1}
  let G : E → E := fun p => toLp 2 ![p 2*p 0,
    p 2*Real.sqrt (1-(p 0)^2)*Real.cos (p 1),
    p 2*Real.sqrt (1-(p 0)^2)*Real.sin (p 1)]
  Measure.map C (μ.prod ν) =
    ((volume : Measure E).restrict S).withDensity (fun p => nn ((p 2)^2)) : Prop) := by
    intro B
    dsimp only
    let K : (ℝ × ℝ) × ℝ → E := fun p => toLp 2 ![p.1.1, p.1.2, p.2]
    let Q : E ≃ᵐ ((ℝ × ℝ) × ℝ) :=
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm |>.trans
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).trans
          ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow) |>.trans
            MeasurableEquiv.prodComm)
    have hQ : MeasurePreserving Q volume volume := by
      have ha := PiLp.volume_preserving_ofLp (Fin 3)
      have hb := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
      have hc := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
      have hd := Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
        (ν := (volume : Measure (ℝ × ℝ)))
      exact hd.comp (hc.comp (hb.comp ha))
    have hK : K = Q.symm := by
      funext p
      apply Q.injective
      simp [Q, K, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.finTwoArrow]
      rfl
    have hKm : Measurable K := hK ▸ Q.symm.measurable
    have hKpres : MeasurePreserving K volume volume := hK ▸ hQ.symm Q
    have hweight {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
        (f : α → β) (m : Measure α) (w : β → ℝ≥0∞)
        (hf : Measurable f) (hw : Measurable w) :
        Measure.map f (m.withDensity (w ∘ f)) = (Measure.map f m).withDensity w := by
      apply Measure.ext_of_lintegral
      intro z hz
      rw [lintegral_map hz hf]
      change (∫⁻ a, (z ∘ f) a ∂m.withDensity (w ∘ f)) = _
      rw [lintegral_withDensity_eq_lintegral_mul _ (hw.comp hf) (hz.comp hf),
        lintegral_withDensity_eq_lintegral_mul _ hw hz,
        lintegral_map (hw.mul hz) hf]
      rfl
    let R : Set.Ioi (0:ℝ) → ℝ := Subtype.val
    let m : Measure (Set.Ioi (0:ℝ)) := (Measure.comap R volume).restrict
      (Set.Iio ⟨1, by norm_num⟩)
    have hRm : Measurable R := measurable_subtype_coe
    have hRbase : Measure.map R m = (volume : Measure ℝ).restrict (Set.Ioo 0 1) := by
      have he := MeasurableEmbedding.subtype_coe (measurableSet_Ioi : MeasurableSet (Set.Ioi (0:ℝ)))
      have hp : R ⁻¹' Set.Iio (1:ℝ) = Set.Iio (⟨1, by norm_num⟩ : Set.Ioi (0:ℝ)) := rfl
      dsimp [m]
      rw [← hp, ← he.restrict_map, he.map_comap]
      simp only [Subtype.range_coe]
      rw [Measure.restrict_restrict measurableSet_Iio]
      congr 1
      ext r
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioi, Set.mem_Ioo]
      tauto
    have hw : Measurable (fun r : ℝ => nn (r^2)) := by unfold nn; fun_prop
    have hrad : Measure.map R
        ((Measure.volumeIoiPow 2).restrict (Set.Iio (⟨1, by norm_num⟩ : Set.Ioi (0:ℝ)))) =
        ((volume : Measure ℝ).restrict (Set.Ioo 0 1)).withDensity (fun r => nn (r^2)) := by
      change Measure.map R (((Measure.comap R volume).withDensity
        ((fun r : ℝ => nn (r^2)) ∘ R)).restrict _) = _
      rw [restrict_withDensity measurableSet_Iio, hweight R m _ hRm hw, hRbase]
    let a : Measure (ℝ × ℝ) := ((volume : Measure ℝ).prod volume).restrict
      ((Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi))
    let b : Measure (Set.Ioi (0:ℝ)) := (Measure.volumeIoiPow 2).restrict
      (Set.Iio ⟨1, by norm_num⟩)
    let c : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo 0 1)
    let T : Set E := {p | -1 < p 0 ∧ p 0 < 1 ∧ -Real.pi < p 1 ∧
      p 1 < Real.pi ∧ 0 < p 2 ∧ p 2 < 1}
    have hpre : K ⁻¹' T = ((Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi)) ×ˢ
        (Set.Ioo 0 1) := by
      ext p
      simp [K, T, Set.mem_prod, Set.mem_Ioo, and_assoc]
    have hbase : Measure.map K (a.prod c) = (volume : Measure E).restrict T := by
      have hKe : MeasurableEmbedding K := hK ▸ Q.symm.measurableEmbedding
      dsimp [a, c]
      rw [Measure.prod_restrict]
      change Measure.map K ((volume : Measure ((ℝ × ℝ) × ℝ)).restrict _) = _
      rw [← hpre, ← hKe.restrict_map, hKpres.map_eq]
    have hprod : Measure.map (Prod.map id R) (a.prod b) = a.prod (Measure.map R b) := by
      simpa only [Measure.map_id] using
        (Measure.map_prod_map a b measurable_id hRm).symm
    have hwe : Measurable (fun p : E => nn ((p 2)^2)) := by
      unfold nn
      fun_prop
    change Measure.map (K ∘ Prod.map id R) (a.prod b) =
      ((volume : Measure E).restrict T).withDensity (fun p => nn ((p 2)^2))
    rw [← Measure.map_map hKm (measurable_id.prodMap hRm), hprod]
    rw [show Measure.map R b = c.withDensity (fun r => nn (r^2)) from hrad,
      prod_withDensity_right hw]
    change Measure.map K ((a.prod c).withDensity ((fun p : E => nn ((p 2)^2)) ∘ K)) = _
    rw [hweight K (a.prod c) _ hKm hwe, hbase]
  have canonical_jacobian :
  (∀ B : OrthonormalBasis (Fin 3) ℝ E,
  let Φ : ℝ × ℝ → E := fun q => B.repr.symm
    (toLp 2 ![q.1, Real.sqrt (1-q.1^2)*Real.cos q.2,
      Real.sqrt (1-q.1^2)*Real.sin q.2])
  let D : Set (ℝ × ℝ) := (Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi)
  let μ : Measure (ℝ × ℝ) := ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict D
  let ν : Measure (Set.Ioi (0:ℝ)) := (Measure.volumeIoiPow 2).restrict
    (Set.Iio ⟨1, by norm_num⟩)
  let Ψ : (ℝ × ℝ) × Set.Ioi (0:ℝ) → E := fun p => (p.2:ℝ) • Φ p.1
  let C : (ℝ × ℝ) × Set.Ioi (0:ℝ) → E := fun p => toLp 2 ![p.1.1, p.1.2, (p.2:ℝ)]
  let S : Set E := {p | -1 < p 0 ∧ p 0 < 1 ∧
    -Real.pi < p 1 ∧ p 1 < Real.pi ∧ 0 < p 2 ∧ p 2 < 1}
  let G : E → E := fun p => toLp 2 ![p 2*p 0,
    p 2*Real.sqrt (1-(p 0)^2)*Real.cos (p 1),
    p 2*Real.sqrt (1-(p 0)^2)*Real.sin (p 1)]
  ∀ p ∈ S, |(fderiv ℝ G p).det| = (p 2)^2 : Prop) := by
    intro B Φ D μ ν Ψ C S G p hp
    have hpos : 0 < 1 - (p 0)^2 := by
      have ht : -1 < p 0 ∧ p 0 < 1 := ⟨hp.1, hp.2.1⟩
      nlinarith
    let T := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
    let c (i : Fin 3) : E →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp T.toContinuousLinearMap
    have hc (i : Fin 3) : HasFDerivAt (fun x : E => x i) (c i) p := (c i).hasFDerivAt
    have hs := ((hasFDerivAt_const (1:ℝ) p).sub ((hc 0).pow 2)).sqrt hpos.ne'
    let l0 : E →L[ℝ] ℝ := p 2 • c 0 + p 0 • c 2
    let lS : E →L[ℝ] ℝ := (1 / (2 * Real.sqrt (1-(p 0)^2))) • (0 - (2 • (p 0)^1) • c 0)
    let lR : E →L[ℝ] ℝ := p 2 • lS + Real.sqrt (1-(p 0)^2) • c 2
    let l1 : E →L[ℝ] ℝ := (p 2 * Real.sqrt (1-(p 0)^2)) • (-Real.sin (p 1) • c 1) + Real.cos (p 1) • lR
    let l2 : E →L[ℝ] ℝ := (p 2 * Real.sqrt (1-(p 0)^2)) • (Real.cos (p 1) • c 1) + Real.sin (p 1) • lR
    let L : E →L[ℝ] E := T.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![l0, l1, l2])
    have hd0 : HasFDerivAt (fun x : E => x 2*x 0) l0 p := (hc 2).mul (hc 0)
    have hd1 : HasFDerivAt (fun x : E => x 2*Real.sqrt (1-(x 0)^2)*Real.cos (x 1)) l1 p := ((hc 2).mul hs).mul (hc 1).cos
    have hd2 : HasFDerivAt (fun x : E => x 2*Real.sqrt (1-(x 0)^2)*Real.sin (x 1)) l2 p := ((hc 2).mul hs).mul (hc 1).sin
    have hd : HasFDerivAt G L p := by
      apply T.symm.toContinuousLinearMap.hasFDerivAt.comp p
      apply hasFDerivAt_pi.mpr
      intro i
      fin_cases i
      · exact hd0
      · exact hd1
      · exact hd2
    have hsq : (Real.sqrt (1-(p 0)^2))^2 = 1-(p 0)^2 := Real.sq_sqrt hpos.le
    have hsne : Real.sqrt (1-(p 0)^2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hdet : L.toLinearMap.det = -(p 2)^2 := by
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
      rw [Matrix.det_fin_three]
      simp [LinearMap.toMatrix_apply, L, T, l0, l1, l2, lR, lS, c,
        EuclideanSpace.basisFun_apply]
      field_simp
      ring_nf
      rw [hsq]
      have htrig := congrArg (fun z : ℝ => (p 2)^2*z) (Real.sin_sq_add_cos_sq (p 1))
      nlinarith only [htrig]
    rw [hd.fderiv]
    change |L.toLinearMap.det| = _
    rw [hdet, abs_neg, abs_of_nonneg (sq_nonneg _)]
  have canonical_chart_geometry :
  (∀ B : OrthonormalBasis (Fin 3) ℝ E,
  let Φ : ℝ × ℝ → E := fun q => B.repr.symm
    (toLp 2 ![q.1, Real.sqrt (1-q.1^2)*Real.cos q.2,
      Real.sqrt (1-q.1^2)*Real.sin q.2])
  let D : Set (ℝ × ℝ) := (Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi)
  let μ : Measure (ℝ × ℝ) := ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict D
  let ν : Measure (Set.Ioi (0:ℝ)) := (Measure.volumeIoiPow 2).restrict
    (Set.Iio ⟨1, by norm_num⟩)
  let Ψ : (ℝ × ℝ) × Set.Ioi (0:ℝ) → E := fun p => (p.2:ℝ) • Φ p.1
  let C : (ℝ × ℝ) × Set.Ioi (0:ℝ) → E := fun p => toLp 2 ![p.1.1, p.1.2, (p.2:ℝ)]
  let S : Set E := {p | -1 < p 0 ∧ p 0 < 1 ∧
    -Real.pi < p 1 ∧ p 1 < Real.pi ∧ 0 < p 2 ∧ p 2 < 1}
  let G : E → E := fun p => toLp 2 ![p 2*p 0,
    p 2*Real.sqrt (1-(p 0)^2)*Real.cos (p 1),
    p 2*Real.sqrt (1-(p 0)^2)*Real.sin (p 1)]
  Set.InjOn G S ∧ G '' S =ᵐ[volume] Metric.ball (0:E) 1 : Prop) := by
    intro B
    dsimp only
    let S : Set E := {p | -1 < p 0 ∧ p 0 < 1 ∧ -Real.pi < p 1 ∧ p 1 < Real.pi ∧ 0 < p 2 ∧ p 2 < 1}
    let G : E → E := fun p => toLp 2 ![p 2*p 0,
      p 2*Real.sqrt (1-(p 0)^2)*Real.cos (p 1),p 2*Real.sqrt (1-(p 0)^2)*Real.sin (p 1)]
    change Set.InjOn G S ∧ G '' S =ᵐ[volume] Metric.ball (0:E) 1
    have hnorm (x : E) : ‖x‖^2 = (x 0)^2+(x 1)^2+(x 2)^2 := by
      simpa [Fin.sum_univ_succ,add_assoc] using EuclideanSpace.real_norm_sq_eq x
    have hrad (p : E) (hp : p ∈ S) : ‖G p‖ = p 2 := by
      have ht : 0 ≤ 1-(p 0)^2 := by nlinarith [hp.1,hp.2.1]
      have hs := Real.sq_sqrt ht
      have hc := Real.cos_sq_add_sin_sq (p 1)
      have hn := hnorm (G p)
      simp [G] at hn
      have he : ‖G p‖^2 = (p 2)^2 := by
        calc
          _ = (p 2)^2*((p 0)^2+Real.sqrt (1-(p 0)^2)^2*(Real.cos (p 1)^2+Real.sin (p 1)^2)) := by rw [hn]; ring
          _ = _ := by rw [hc,hs]; ring
      exact (sq_eq_sq₀ (norm_nonneg _) hp.2.2.2.2.1.le).mp he
    have hsinj : Set.InjOn G S := by
      intro p hp q hq he
      have hr : p 2 = q 2 := by rw [←hrad p hp,←hrad q hq,he]
      have he0 := congrArg (fun x : E => x 0) he
      have he1 := congrArg (fun x : E => x 1) he
      have he2 := congrArg (fun x : E => x 2) he
      simp [G] at he0 he1 he2
      have ht : p 0 = q 0 := by
        rw [←hr] at he0
        exact mul_left_cancel₀ hp.2.2.2.2.1.ne' he0
      have hs : 0 < Real.sqrt (1-(p 0)^2) := Real.sqrt_pos.mpr (by nlinarith [hp.1,hp.2.1])
      have ha : 0 < p 2*Real.sqrt (1-(p 0)^2) := mul_pos hp.2.2.2.2.1 hs
      have hcos : Real.cos (p 1) = Real.cos (q 1) := by rw [←hr,←ht] at he1; nlinarith
      have hsin : Real.sin (p 1) = Real.sin (q 1) := by rw [←hr,←ht] at he2; nlinarith
      have harg : p 1 = q 1 := by
        have hpθ : p 1 ∈ Set.Ioc (-Real.pi) Real.pi := ⟨hp.2.2.1,hp.2.2.2.1.le⟩
        have hqθ : q 1 ∈ Set.Ioc (-Real.pi) Real.pi := ⟨hq.2.2.1,hq.2.2.2.1.le⟩
        rw [←Complex.arg_cos_add_sin_mul_I hpθ,←Complex.arg_cos_add_sin_mul_I hqθ]
        simp only [←Complex.ofReal_cos,←Complex.ofReal_sin,hcos,hsin]
      ext i
      fin_cases i <;> simp [ht,harg,hr]
    have hsub : G '' S ⊆ Metric.ball (0:E) 1 := by
      rintro x ⟨p,hp,rfl⟩
      simpa [Metric.mem_ball,dist_zero_right,hrad p hp] using hp.2.2.2.2.2
    have hcover (x : E) (hx : x ∈ Metric.ball (0:E) 1) (hx2 : x 2 ≠ 0) : x ∈ G '' S := by
      let r := ‖x‖
      let z : ℂ := ⟨x 1,x 2⟩
      have hr : 0 < r := by
        apply norm_pos_iff.mpr
        intro he
        apply hx2
        simp [he]
      have hr1 : r < 1 := by simpa [r,Metric.mem_ball,dist_zero_right] using hx
      have hn := hnorm x
      have hz0 : z ≠ 0 := by
        intro he
        apply hx2
        exact congrArg Complex.im he
      have hz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hzs : ‖z‖^2 = (x 1)^2+(x 2)^2 := by
        simpa [z,Complex.normSq_apply,pow_two] using Complex.sq_norm z
      have ht : -1 < x 0/r ∧ x 0/r < 1 := by
        constructor
        · apply (lt_div_iff₀ hr).mpr
          nlinarith [sq_pos_of_ne_zero hx2]
        · apply (div_lt_iff₀ hr).mpr
          nlinarith [sq_pos_of_ne_zero hx2]
      have hts : 0 < 1-(x 0/r)^2 := by nlinarith [ht.1,ht.2]
      have hs : r*Real.sqrt (1-(x 0/r)^2) = ‖z‖ := by
        have he := Real.sq_sqrt hts.le
        have hrr : r ≠ 0 := hr.ne'
        have hsq : (r*Real.sqrt (1-(x 0/r)^2))^2 = ‖z‖^2 := by
          rw [mul_pow,he,div_pow]
          field_simp
          dsimp [r] at *
          nlinarith
        exact (sq_eq_sq₀ (mul_nonneg hr.le (Real.sqrt_nonneg _)) hz.le).mp hsq
      let p : E := toLp 2 ![x 0/r,Complex.arg z,r]
      refine ⟨p,?_,?_⟩
      · change -1 < x 0/r ∧ x 0/r < 1 ∧ -Real.pi < Complex.arg z ∧ Complex.arg z < Real.pi ∧ 0 < r ∧ r < 1
        exact ⟨ht.1,ht.2,Complex.neg_pi_lt_arg z,Complex.arg_lt_pi_iff.mpr (Or.inr hx2),hr,hr1⟩
      · have hc := Complex.norm_mul_cos_arg z
        have hsi := Complex.norm_mul_sin_arg z
        ext i
        fin_cases i
        · simp [G,p]
          field_simp
        · change r*Real.sqrt (1-(x 0/r)^2)*Real.cos (Complex.arg z)=x 1
          rw [hs]
          exact hc
        · change r*Real.sqrt (1-(x 0/r)^2)*Real.sin (Complex.arg z)=x 2
          rw [hs]
          exact hsi
    let T : Submodule ℝ E :=
      { carrier := {x | x 2 = 0}
        zero_mem' := rfl
        add_mem' := by
          intro x y hx hy
          change x 2 = 0 at hx
          change y 2 = 0 at hy
          change x 2+y 2=0
          rw [hx,hy]; norm_num
        smul_mem' := by
          intro c x hx
          change x 2=0 at hx
          change c*x 2=0
          rw [hx,mul_zero] }
    have hT : T ≠ ⊤ := by
      intro he
      have hx : (toLp 2 ![0,0,1] : E) ∈ T := by rw [he]; trivial
      change (1:ℝ) = 0 at hx
      norm_num at hx
    have hnull : (volume : Measure E) (T : Set E) = 0 := Measure.addHaar_submodule volume T hT
    have hne : ∀ᵐ x : E ∂volume, x 2 ≠ 0 := by
      change ∀ᵐ x : E ∂volume, x ∉ (T : Set E)
      apply ae_iff.mpr
      simpa using hnull
    refine ⟨hsinj,?_⟩
    filter_upwards [hne] with x hx
    exact propext ⟨fun h => hsub h,fun h => hcover x h hx⟩
  have P04_orthonormal_spherical_volume_chart :
    ∀ B : OrthonormalBasis (Fin 3) ℝ E,
    let Φ : ℝ × ℝ → E := fun q => B.repr.symm
      (toLp 2 ![q.1, Real.sqrt (1-q.1^2)*Real.cos q.2,
        Real.sqrt (1-q.1^2)*Real.sin q.2])
    let D : Set (ℝ × ℝ) := (Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi)
    let μ : Measure (ℝ × ℝ) := ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict D
    let ν : Measure (Set.Ioi (0:ℝ)) := (Measure.volumeIoiPow 2).restrict
      (Set.Iio ⟨1, by norm_num⟩)
    let Ψ : (ℝ × ℝ) × Set.Ioi (0:ℝ) → E := fun p => (p.2:ℝ) • Φ p.1
    Measure.map Ψ (μ.prod ν) =
        (volume : Measure E).restrict (Metric.ball 0 1) := by
    intro B
    let Φ : ℝ × ℝ → E := fun q => B.repr.symm
      (toLp 2 ![q.1, Real.sqrt (1-q.1^2)*Real.cos q.2,
        Real.sqrt (1-q.1^2)*Real.sin q.2])
    let D : Set (ℝ × ℝ) := (Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi)
    let μ : Measure (ℝ × ℝ) := ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict D
    let ν : Measure (Set.Ioi (0:ℝ)) := (Measure.volumeIoiPow 2).restrict
      (Set.Iio ⟨1, by norm_num⟩)
    let Ψ : (ℝ × ℝ) × Set.Ioi (0:ℝ) → E := fun p => (p.2:ℝ) • Φ p.1
    let C : (ℝ × ℝ) × Set.Ioi (0:ℝ) → E := fun p => toLp 2 ![p.1.1, p.1.2, (p.2:ℝ)]
    let S : Set E := {p | -1 < p 0 ∧ p 0 < 1 ∧
      -Real.pi < p 1 ∧ p 1 < Real.pi ∧ 0 < p 2 ∧ p 2 < 1}
    let G : E → E := fun p => toLp 2 ![p 2*p 0,
      p 2*Real.sqrt (1-(p 0)^2)*Real.cos (p 1),
      p 2*Real.sqrt (1-(p 0)^2)*Real.sin (p 1)]
    have hparam : Measure.map C (μ.prod ν) =
        ((volume : Measure E).restrict S).withDensity (fun p => nn ((p 2)^2)) := by
      exact parameter_density B
    have hdiff : ∀ p ∈ S, DifferentiableAt ℝ G p := by
      intro p hp
      have hp0 : -1 < p 0 ∧ p 0 < 1 := ⟨hp.1, hp.2.1⟩
      have hpos : 0 < 1 - (p 0)^2 := by nlinarith [sq_nonneg (p 0 + 1), sq_nonneg (p 0 - 1)]
      have hc (i : Fin 3) : DifferentiableAt ℝ (fun x : E => x i) p :=
        ((ContinuousLinearMap.proj i).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap).differentiableAt
      dsimp [G]
      apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.differentiableAt.comp p
      apply differentiableAt_pi.mpr
      intro i
      fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk]
      all_goals fun_prop (disch := positivity)
    have hdet : ∀ p ∈ S, |(fderiv ℝ G p).det| = (p 2)^2 := by
      exact canonical_jacobian B
    have hcalc : ∀ p ∈ S, DifferentiableAt ℝ G p ∧
        |(fderiv ℝ G p).det| = (p 2)^2 := fun p hp => ⟨hdiff p hp, hdet p hp⟩
    have hnorm : ∀ p ∈ S, ‖G p‖ = p 2 := by
      intro p hp
      have ht : 0 ≤ 1-(p 0)^2 := by nlinarith [hp.1, hp.2.1]
      have hs : ‖G p‖^2 = (p 2)^2 := by
        dsimp [G]
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ, Real.norm_eq_abs, sq_abs, mul_pow]
        rw [Real.sq_sqrt ht]
        have hh := congrArg (fun z : ℝ => (p 2)^2*(1-(p 0)^2)*z)
          (Real.sin_sq_add_cos_sq (p 1))
        nlinarith only [hh]
      have hr : 0 < p 2 := hp.2.2.2.2.1
      nlinarith [norm_nonneg (G p)]
    have hsubset : G '' S ⊆ Metric.ball (0:E) 1 := by
      rintro _ ⟨p, hp, rfl⟩
      simpa [Metric.mem_ball, dist_zero_right, hnorm p hp] using hp.2.2.2.2.2
    have htop : Set.InjOn G S ∧ G '' S =ᵐ[volume] Metric.ball (0:E) 1 := by
      exact canonical_chart_geometry B
    have hC : Measurable C := by dsimp [C]; fun_prop
    have hG : Measurable G := by dsimp [G]; fun_prop
    have hS : MeasurableSet S := by dsimp [S]; measurability
    have hchange := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure E)
      hS.nullMeasurableSet (fun p hp => (hcalc p hp).1.hasFDerivAt.hasFDerivWithinAt) htop.1
    have hdensity : ((volume : Measure E).restrict S).withDensity
        (fun p => ENNReal.ofReal |(fderiv ℝ G p).det|) =
        ((volume : Measure E).restrict S).withDensity (fun p => nn ((p 2)^2)) := by
      apply withDensity_congr_ae
      filter_upwards [ae_restrict_mem hS] with p hp
      rw [(hcalc p hp).2]
      rfl
    rw [hdensity, Measure.restrict_congr_set htop.2] at hchange
    have hball : (B.repr.symm : E → E) ⁻¹' Metric.ball 0 1 = Metric.ball 0 1 := by
      ext p
      simp [Metric.mem_ball, dist_zero_right]
    have hL := B.repr.symm.measurePreserving.restrict_preimage (s := Metric.ball (0:E) 1) measurableSet_ball
    rw [hball] at hL
    have hfunc : Ψ = B.repr.symm ∘ G ∘ C := by
      funext p
      dsimp [Ψ, Φ, G, C, Function.comp_def]
      rw [← LinearIsometryEquiv.map_smul]
      congr 1
      ext i
      fin_cases i <;> simp [mul_assoc]
    change Measure.map Ψ (μ.prod ν) = _
    rw [hfunc, ← Measure.map_map B.repr.symm.continuous.measurable (hG.comp hC),
      ← Measure.map_map hG hC, hparam, hchange]
    exact hL.map_eq
  have P04_orthonormal_sphere_chart_pushforward :
    ∀ B : OrthonormalBasis (Fin 3) ℝ E,
        let Φ : ℝ × ℝ → E := fun q => B.repr.symm
          (toLp 2 ![q.1, Real.sqrt (1-q.1^2)*Real.cos q.2,
            Real.sqrt (1-q.1^2)*Real.sin q.2])
        Measure.map Φ (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
          ((Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi))) =
        Measure.map (Subtype.val : Metric.sphere (0:E) 1 → E)
          (volume : Measure E).toSphere := by
    have hradial : Measure.map (Subtype.val : Metric.sphere (0:E) 1 → E)
        (volume : Measure E).toSphere =
        (3:ℝ≥0∞) • Measure.map (unit : E → E) ((volume : Measure E).restrict (Metric.ball 0 1)) := by
      have hm : Measurable (unit : E → E) := by unfold unit; fun_prop
      ext A hA
      rw [Measure.map_apply measurable_subtype_coe hA,
        Measure.toSphere_apply' _ (hA.preimage measurable_subtype_coe)]
      rw [Measure.smul_apply, Measure.map_apply hm hA, Measure.restrict_apply (hA.preimage hm)]
      simp only [finrank_euclideanSpace_fin, smul_eq_mul]
      congr 1
      have he : Set.Ioo (0:ℝ) 1 • ((Subtype.val : Metric.sphere (0:E) 1 → E) ''
          ((Subtype.val : Metric.sphere (0:E) 1 → E) ⁻¹' A)) =
          ((unit ⁻¹' A) ∩ Metric.ball (0:E) 1) \ {0} := by
        ext y
        constructor
        · rintro ⟨c, hc, z, ⟨u, hu, rfl⟩, rfl⟩
          have hn : ‖(u:E)‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using u.property
          have hnorm : ‖c • (u:E)‖ = c := by simp [norm_smul, hn, abs_of_pos hc.1]
          have hunit : unit (c • (u:E)) = (u:E) := by
            simp [unit, hnorm, smul_smul, hc.1.ne']
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · simpa [Set.mem_preimage, hunit] using hu
          · simpa [Metric.mem_ball, dist_zero_right, hnorm] using hc.2
          · simp only [Set.mem_singleton_iff]
            intro hzero
            have : c = 0 := by simpa [hzero] using hnorm.symm
            linarith [hc.1]
        · rintro ⟨⟨hyA, hyball⟩, hy0⟩
          have hy : y ≠ 0 := by simpa using hy0
          have hn : ‖unit y‖ = 1 := by simp [unit, norm_smul, norm_ne_zero_iff.mpr hy]
          refine ⟨‖y‖, ⟨norm_pos_iff.mpr hy, ?_⟩, unit y, ?_, ?_⟩
          · simpa [Metric.mem_ball, dist_zero_right] using hyball
          · exact ⟨⟨unit y, by simpa [Metric.mem_sphere, dist_zero_right] using hn⟩, hyA, rfl⟩
          · simp [unit, smul_smul, norm_ne_zero_iff.mpr hy]
      rw [he, measure_sdiff_null (measure_singleton _)]
    intro B
    let Φ : ℝ × ℝ → E := fun q => B.repr.symm
      (toLp 2 ![q.1, Real.sqrt (1-q.1^2)*Real.cos q.2,
        Real.sqrt (1-q.1^2)*Real.sin q.2])
    let D : Set (ℝ × ℝ) := (Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi)
    let μ : Measure (ℝ × ℝ) := ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict D
    let ν : Measure (Set.Ioi (0:ℝ)) := (Measure.volumeIoiPow 2).restrict
      (Set.Iio ⟨1, by norm_num⟩)
    let Ψ : (ℝ × ℝ) × Set.Ioi (0:ℝ) → E := fun p => (p.2:ℝ) • Φ p.1
    have hvolume : Measure.map Ψ (μ.prod ν) =
        (volume : Measure E).restrict (Metric.ball 0 1) := by
      exact P04_orthonormal_spherical_volume_chart B
    have hΦ : Continuous Φ := by
      apply B.repr.symm.continuous.comp
      apply (PiLp.continuous_toLp 2 _).comp
      fun_prop
    have hΨ : Measurable Ψ := by dsimp [Ψ]; fun_prop
    have hunit : Measurable (unit : E → E) := by unfold unit; fun_prop
    have hD : MeasurableSet D := measurableSet_Ioo.prod measurableSet_Ioo
    have hnorm (q : ℝ × ℝ) (hq : q ∈ D) : ‖Φ q‖ = 1 := by
      have ht : 0 ≤ 1-q.1^2 := by
        have hh := hq.1
        nlinarith [hh.1, hh.2]
      have hs : ‖Φ q‖^2 = 1 := by
        dsimp [Φ]
        rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ, Real.norm_eq_abs, sq_abs, mul_pow]
        rw [Real.sq_sqrt ht]
        have hh := congrArg (fun z : ℝ => (1-q.1^2)*z) (Real.sin_sq_add_cos_sq q.2)
        nlinarith [hh]
      nlinarith [norm_nonneg (Φ q)]
    have hae : ∀ᵐ p ∂μ.prod ν, p.1 ∈ D := by
      apply (Measure.ae_prod_iff_ae_ae (hD.preimage measurable_fst)).mpr
      filter_upwards [ae_restrict_mem hD] with q hq
      exact Filter.Eventually.of_forall (fun _ => hq)
    have hmaps : Measure.map (unit ∘ Ψ) (μ.prod ν) =
        Measure.map (Φ ∘ Prod.fst) (μ.prod ν) := by
      apply Measure.map_congr
      filter_upwards [hae] with p hp
      have hr : 0 < (p.2:ℝ) := p.2.property
      simp [Ψ, unit, norm_smul, hnorm p.1 hp,
        abs_of_pos hr, smul_smul, hr.ne']
    have hmν : ν Set.univ = (1/3 : ℝ≥0∞) := by
      dsimp [ν]
      rw [Measure.restrict_apply_univ, Measure.volumeIoiPow_apply_Iio]
      norm_num [ENNReal.ofReal_div_of_pos]
    have he : Measure.map unit ((volume : Measure E).restrict (Metric.ball 0 1)) =
        (1/3 : ℝ≥0∞) • Measure.map Φ μ := by
      rw [← hvolume, Measure.map_map hunit hΨ, hmaps,
        ← Measure.map_map hΦ.measurable measurable_fst, Measure.map_fst_prod,
        Measure.map_smul, hmν]
    change Measure.map Φ μ = _
    rw [hradial, he, smul_smul]
    rw [one_div, ENNReal.mul_inv_cancel (by norm_num : (3:ℝ≥0∞) ≠ 0)
      (by simp : (3:ℝ≥0∞) ≠ ⊤), one_smul]
  have hchart : ∀ B : OrthonormalBasis (Fin 3) ℝ E,
      let Φ : ℝ × ℝ → E := fun q => B.repr.symm
        (toLp 2 ![q.1, Real.sqrt (1-q.1^2)*Real.cos q.2,
          Real.sqrt (1-q.1^2)*Real.sin q.2])
      Measure.map Φ (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
        ((Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi))) =
      Measure.map (Subtype.val : Metric.sphere (0:E) 1 → E)
        (volume : Measure E).toSphere := by
    exact P04_orthonormal_sphere_chart_pushforward
  refine ⟨2*Real.pi, by positivity, ?_⟩
  intro ω hω f hf _hfn
  have hv : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (fun _ : Fin 3 => ω)) := by
    rw [orthonormal_subsingleton_iff]
    intro i
    exact hω
  obtain ⟨B, hB⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp :
    Module.finrank ℝ E = Fintype.card (Fin 3))
  have hB0 : B 0 = ω := hB 0 (by simp)
  let Φ : ℝ × ℝ → E := fun q => B.repr.symm
    (toLp 2 ![q.1, Real.sqrt (1-q.1^2)*Real.cos q.2,
      Real.sqrt (1-q.1^2)*Real.sin q.2])
  have hΦ : Continuous Φ := by
    apply B.repr.symm.continuous.comp
    apply (PiLp.continuous_toLp 2 _).comp
    fun_prop
  have hdot (q : ℝ × ℝ) : dot ω (Φ q) = q.1 := by
    rw [dot, ← hB0, ← B.repr_apply_apply]
    simp [Φ]
  have hmeas : Measurable (fun z : E => nn (f (dot ω z))) := by
    apply Measurable.ennreal_ofReal
    exact hf.comp (by unfold dot; fun_prop)
  have hpush : (∫⁻ u : Metric.sphere (0:E) 1, nn (f (dot ω (u:E)))
      ∂(volume : Measure E).toSphere) =
      ∫⁻ q : ℝ × ℝ in (Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi),
        nn (f q.1) ∂(volume : Measure ℝ).prod (volume : Measure ℝ) := by
    rw [← lintegral_map hmeas measurable_subtype_coe, ← hchart B,
      lintegral_map hmeas hΦ.measurable]
    apply lintegral_congr_ae
    filter_upwards with q
    rw [hdot]
  rw [hpush, setLIntegral_prod (fun q : ℝ × ℝ => nn (f q.1))
    ((hf.comp measurable_fst).ennreal_ofReal.aemeasurable)]
  simp only [lintegral_const, Measure.restrict_apply_univ]
  have hlen : (volume : Measure ℝ) (Set.Ioo (-Real.pi) Real.pi) = nn (2*Real.pi) := by
    rw [Real.volume_Ioo]
    congr 1
    ring
  rw [hlen]
  calc
    _ = nn (2*Real.pi) * ∫⁻ t : ℝ in Set.Ioo (-1) 1, nn (f t) := by
      rw [lintegral_mul_const' (nn (2*Real.pi)) (fun t : ℝ => nn (f t)) ENNReal.ofReal_ne_top]
      exact mul_comm _ _
    _ ≤ _ := mul_le_mul_right (lintegral_mono_set Set.Ioo_subset_Icc_self) _

end HFM.Static.Lemma37Latitude
end


set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory
open scoped ENNReal Pointwise
namespace HFM.Static.Lemma37Candidate

/-- Source compact support replaces the dyadic shell upper energy estimate
by one upper estimate for the entire momentum distribution. -/
private theorem compact_energy_le (g : E → ℝ) (F P : ℝ)
    (hg : BoundedMomentum g F)
    (hs : ∀ p, g p ≠ 0 → γ p ≤ 2*P) :
    e g ≤ nn (2*P) * ρ g := by
  calc
    e g ≤ ∫⁻ p, nn (2*P*g p) := by
      apply lintegral_mono
      intro p
      apply ENNReal.ofReal_le_ofReal
      by_cases hp : g p=0
      · simp [hp]
      · exact mul_le_mul_of_nonneg_right (hs p hp) (hg.nonneg p)
    _ = nn (2*P) * ρ g := by
      simp only [nn, ENNReal.ofReal_mul' (hg.nonneg _)]
      simpa [ρ,mom,nn] using
        (lintegral_const_mul' (ENNReal.ofReal (2*P))
          (fun p => ENNReal.ofReal (g p)) ENNReal.ofReal_ne_top)

private theorem cancel_packing_real (r e b A F P V : ℝ)
    (hr : 0≤r) (he : 0≤e) (hA : 0≤A) (hF : 0≤F)
    (hP : 0≤P) (hV : 0≤V) (hebound : e≤2*P*r)
    (hpack : r^4*b ≤ A*F*e^2*V) :
    r^2*b ≤ 4*A*F*P^2*V := by
  by_cases hz : r=0
  · subst r
    simp only [zero_pow (by decide : 2≠0),zero_mul]
    positivity
  · have hrp : 0<r := lt_of_le_of_ne hr (Ne.symm hz)
    have hesq : e^2 ≤ (2*P*r)^2 := sq_le_sq₀ he (by positivity) |>.mpr hebound
    have hcoeff : 0≤A*F*V := by positivity
    have hscaled := mul_le_mul_of_nonneg_left hesq hcoeff
    have hineq : r^2*(r^2*b) ≤ r^2*(4*A*F*P^2*V) := by
      nlinarith [hpack]
    exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hrp)).mp hineq

/-- Geometric comparison needed for the longitudinal estimate in (3.31). -/
private theorem longitudinal_le_beta (u n : E) (hn : ‖n‖=1) (hu : ‖u‖≤1) :
    (dot u n)^2 ≤ Real.sqrt (1-‖proj n u‖^2) := by
  have hd : ‖proj n u‖^2 = ‖u‖^2-(dot u n)^2 := by
    have hi : inner ℝ u (dot u n • n) = dot u n ^ 2 := by
      simp [dot,real_inner_smul_right,pow_two]
    have hs : ‖dot u n • n‖^2 = dot u n^2 := by
      simp [norm_smul,hn,Real.norm_eq_abs,sq_abs]
    have hh := norm_sub_sq_real u (dot u n • n)
    rw [hi,hs] at hh
    dsimp [proj]
    nlinarith [hh]
  have hun : 0≤‖u‖ := norm_nonneg u
  have hus : ‖u‖^2≤1 := by nlinarith
  have hb : 0≤1-‖proj n u‖^2 := by nlinarith [sq_nonneg (dot u n)]
  have hb1 : 1-‖proj n u‖^2≤1 := by nlinarith [sq_nonneg ‖proj n u‖]
  have hs := Real.sq_sqrt hb
  have hs0 := Real.sqrt_nonneg (1-‖proj n u‖^2)
  have hs1 : Real.sqrt (1-‖proj n u‖^2)≤1 := by nlinarith
  nlinarith

/-- The logarithmic target factor is decreasing after division by target
energy; this is the scalar comparison (3.34) without differentiating sqrt. -/
private theorem log_ratio_antitone (a b : ℝ) (ha : 1≤a) (hab : a≤b) :
    L b / b^2 ≤ L a / a^2 := by
  have hap : 0<a := lt_of_lt_of_le zero_lt_one ha
  have hbp : 0<b := hap.trans_le hab
  have ht : 0<b/a := div_pos hbp hap
  have hlog : Real.log b = Real.log a + Real.log (b/a) := by
    rw [Real.log_div hbp.ne' hap.ne']
    ring
  have hlogratio : Real.log (b/a) ≤ b/a-1 := Real.log_le_sub_one_of_pos ht
  have hloga : 0≤Real.log a := Real.log_nonneg ha
  have ht1 : 1≤b/a := (one_le_div hap).mpr hab
  have hsq : b/a-1≤(b/a)^2-1 := by nlinarith
  have hcoef : 0≤((b/a)^2-1)*Real.log a := mul_nonneg (by nlinarith) hloga
  apply (div_le_div_iff₀ (sq_pos_of_pos hbp) (sq_pos_of_pos hap)).mpr
  unfold L HFM.logWeight
  rw [hlog]
  have he : (b/a)^2*a^2=b^2 := by field_simp
  nlinarith

/-- The outer region contributes exactly the mass allowance in (3.32),
independently of the target position and the momentum cutoff. -/
private theorem far_mass_bound (g : Density) (F M : ℝ)
    (hg : BoundedPhase g F) (hM : mass g≤nn M) (X : E) :
    (∫⁻ y in {y : E | 1≤‖y-X‖}, nn (density g y/‖y-X‖^2)) ≤ nn M := by
  have hdn (y : E) : 0≤density g y := integral_nonneg (hg.nonneg y)
  have hdρ (y : E) : nn (density g y)≤ρ (g y) := by
    by_cases hi : Integrable (g y)
    · exact (density_extended_bridge g y (hg.nonneg y) hi).le
    · simp [density,HFM.density,integral_undef hi,nn]
  calc
    _ ≤ ∫⁻ y in {y : E | 1≤‖y-X‖}, nn (density g y) := by
      apply setLIntegral_mono' (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).measurableSet
      intro y hy
      apply ENNReal.ofReal_le_ofReal
      change 1≤‖y-X‖ at hy
      exact div_le_self (hdn y) (by nlinarith [norm_nonneg (y-X)] : 1≤‖y-X‖^2)
    _ ≤ ∫⁻ y, nn (density g y) := lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ mass g := lintegral_mono hdρ
    _ ≤ nn M := hM

/-- Actual Bochner field evaluation is dominated by the positive Coulomb
integral; this uses the all-target convergence theorem, not an AE target. -/
private theorem field_norm_positive_bound (g : Density) (F P M : ℝ)
    (hg : BoundedPhase g F) (hP : 4≤P) (hM : mass g≤nn M)
    (hs : ∀ x p, g x p≠0 → γ p≤2*P) (X : E) :
    nn ‖field g X‖ ≤ ∫⁻ y, nn (density g y/‖y-X‖^2) := by
  have hi := lemma_3_7_field g F P M hg hP hM hs X
  have hn : ∀ y, 0≤density g y := fun y => integral_nonneg (hg.nonneg y)
  have hk (z : E) : ‖coulomb z‖=(‖z‖^2)⁻¹ := by
    by_cases hz : z=0
    · simp [hz,coulomb,HFM.coulomb]
    · have hnorm := norm_ne_zero_iff.mpr hz
      simp only [coulomb,HFM.coulomb,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg z) 3))]
      field_simp
  have hnorm (y : E) : ‖fieldIntegrand g X y‖=density g y/‖y-X‖^2 := by
    rw [fieldIntegrand,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hn y),hk,norm_sub_rev]
    rfl
  have hfield : field g X=∫ y, fieldIntegrand g X y := rfl
  rw [hfield]
  calc
    _ ≤ nn (∫ y, ‖fieldIntegrand g X y‖) :=
      ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
    _ = ∫⁻ y, nn ‖fieldIntegrand g X y‖ :=
      ofReal_integral_eq_lintegral_ofReal hi.norm (Filter.Eventually.of_forall (fun y => norm_nonneg _))
    _ = _ := by simp_rw [hnorm]

/-- Exact radius scaling for the near inverse-square Coulomb integral. -/
private theorem inverse_square_ball_scaling (r : ℝ) (hr : 0<r) :
    (∫ z : E in Metric.ball 0 r, (‖z‖^2)⁻¹) =
      r*(∫ z : E in Metric.ball 0 1, (‖z‖^2)⁻¹) := by
  have hset : r • Metric.ball (0:E) 1=Metric.ball (0:E) r := by
    ext z
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
    simp only [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr)]
    rw [inv_mul_lt_iff₀ hr, mul_one]
  have hh := Measure.setIntegral_comp_smul_of_pos (volume : Measure E)
    (fun z : E => (‖z‖^2)⁻¹) (Metric.ball 0 1) hr
  rw [hset] at hh
  have hfun (z : E) : (‖r • z‖^2)⁻¹ = (r^2)⁻¹*(‖z‖^2)⁻¹ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_pow,mul_inv]
  simp_rw [hfun] at hh
  rw [integral_const_mul] at hh
  have hdim : Module.finrank ℝ E=3 := by simp [E,HFM.Space]
  rw [hdim,smul_eq_mul] at hh
  have hmul := congrArg (fun t : ℝ => r^3*t) hh
  field_simp at hmul
  simpa only [one_div] using hmul.symm

/-- Quantitative compact-source density bound, valid for every spatial
section despite joint measurability being only almost everywhere. -/
private theorem density_compact_bound (g : Density) (F P : ℝ)
    (hg : BoundedPhase g F) (hP : 0<P)
    (hs : ∀ x p, g x p≠0 → γ p≤2*P) :
    ∀ x, density g x≤(32*Real.pi/3)*F*P^3 := by
  have hF : 0≤F := (hg.nonneg 0 0).trans (hg.bound 0 0)
  let B : E → ℝ := (Metric.closedBall (0:E) (2*P)).indicator (fun _ => F)
  have hBi : Integrable B :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  have hdom (x p : E) : g x p≤B p := by
    by_cases hp : p∈Metric.closedBall (0:E) (2*P)
    · simpa [B,hp] using hg.bound x p
    · have hz : g x p=0 := by
        by_contra hne
        have hγ := hs x p hne
        have hnorm : ‖p‖≤γ p := by
          unfold γ HFM.gamma HFM.bracket
          have hsq := Real.sq_sqrt (show 0≤1+‖p‖^2 by positivity)
          have hn := Real.sqrt_nonneg (1+‖p‖^2)
          nlinarith [norm_nonneg p]
        exact hp (by simpa [Metric.mem_closedBall,dist_zero_right] using hnorm.trans hγ)
      simp [hz,B,hp]
  intro x
  have hi := integral_mono_of_nonneg (Filter.Eventually.of_forall (hg.nonneg x)) hBi
    (Filter.Eventually.of_forall (hdom x))
  have hB : (∫ p, B p)=(32*Real.pi/3)*F*P^3 := by
    rw [show B=(Metric.closedBall (0:E) (2*P)).indicator (fun _ => F) from rfl,
      integral_indicator measurableSet_closedBall,integral_const]
    simp only [Measure.real,Measure.restrict_apply_univ]
    rw [EuclideanSpace.volume_closedBall_fin_three]
    rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
    simp only [smul_eq_mul]
    ring
  exact hi.trans_eq hB

/-- Actual finite near-region integral, with the exact eta=P^-2 scale
from (3.32). The integral over the unit ball is an absolute constant. -/
private theorem near_bound (g : Density) (F P : ℝ)
    (hg : BoundedPhase g F) (hP : 4≤P)
    (hs : ∀ x p, g x p≠0 → γ p≤2*P) (X : E) :
    (∫ y : E in {y | ‖X-y‖<P^(-2:ℤ)}, density g y/‖X-y‖^2) ≤
      ((32*Real.pi/3)*(∫ z : E in Metric.ball 0 1, (‖z‖^2)⁻¹))*F*P := by
  have hPp : 0<P := by linarith
  have hF : 0≤F := (hg.nonneg 0 0).trans (hg.bound 0 0)
  let r := P^(-2:ℤ)
  have hr : 0<r := by dsimp [r]; positivity
  let k : E → ℝ := (Metric.ball (0:E) r).indicator (fun z => (‖z‖^2)⁻¹)
  have hki : Integrable k := by
    have hi := local_inverse_power_integrable 2 (by norm_num) (by norm_num) r
    have he : (fun z : E => ‖z‖^(-(2:ℝ)))=(fun z => (‖z‖^2)⁻¹) := by
      funext z
      rw [Real.rpow_neg (norm_nonneg z),Real.rpow_two]
    rw [he] at hi
    exact hi.integrable_indicator measurableSet_ball
  let C := (32*Real.pi/3)*F*P^3
  have hC : 0≤C := by dsimp [C]; positivity
  have hdom (y : E) : 0≤density g y := integral_nonneg (hg.nonneg y)
  have hdb := density_compact_bound g F P hg hPp hs
  have htrans : (∫ y : E, k (X-y))=r*(∫ z : E in Metric.ball 0 1, (‖z‖^2)⁻¹) := by
    rw [integral_sub_left_eq_self k volume X]
    rw [show k=(Metric.ball (0:E) r).indicator (fun z => (‖z‖^2)⁻¹) from rfl,
      integral_indicator measurableSet_ball]
    exact inverse_square_ball_scaling r hr
  have hmain : (∫ y in {y : E | ‖X-y‖<r}, density g y/‖X-y‖^2) ≤
      ∫ y, C*k (X-y) := by
    have hset : MeasurableSet {y : E | ‖X-y‖<r} :=
      (isOpen_lt ((continuous_const : Continuous (fun _ : E => X)).sub continuous_id).norm continuous_const).measurableSet
    rw [← integral_indicator hset]
    apply integral_mono_of_nonneg
    · filter_upwards [] with y
      by_cases hy : ‖X-y‖<r <;> simp [hy,hdom,div_nonneg]
    · exact (hki.comp_sub_left X).const_mul C
    · filter_upwards [] with y
      by_cases hy : ‖X-y‖<r
      · have hk : k (X-y)=(‖X-y‖^2)⁻¹ := by simp [k,Metric.mem_ball,dist_zero_right,hy]
        rw [Set.indicator_of_mem (show y ∈ {y : E | ‖X-y‖<r} from hy),hk,div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hdb y) (by positivity)
      · have hk : k (X-y)=0 := by simp [k,Metric.mem_ball,dist_zero_right,hy]
        simp [hy,hk]
  rw [integral_const_mul,htrans] at hmain
  have he : C*(r*(∫ z : E in Metric.ball 0 1, (‖z‖^2)⁻¹))=
      ((32*Real.pi/3)*(∫ z : E in Metric.ball 0 1, (‖z‖^2)⁻¹))*F*P := by
    dsimp [C,r]
    simp only [zpow_neg]
    field_simp
    <;> ring
  exact hmain.trans_eq he

/-- Extended cancellation form of (3.31), using the full compact source. -/
private theorem compact_packing_beta : ∃ C : ℝ, 0<C ∧
    ∀ (g : E → ℝ) (F P : ℝ) (n u : E),
    BoundedMomentum g F → 0≤P → ρ g<⊤ → ‖n‖=1 → ‖u‖<1 →
    (∀ p, g p≠0 → γ p≤2*P) →
    ρ g^2 * nn (Real.sqrt (1-‖proj n u‖^2)) ≤
      nn C*nn F*nn (P^2)*V g n (proj n u) := by
  obtain ⟨C,hC,hpack⟩ := lemma_3_1
  refine ⟨4*C,by positivity,?_⟩
  intro g F P n u hg hP hr hn hu hs
  have he := compact_energy_le g F P hg hs
  have hef : e g<⊤ := he.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hr)
  have hnorm : ‖proj n u‖≤‖u‖ := by
    have hh := norm_sub_sq_real u (dot u n • n)
    have hi : inner ℝ u (dot u n • n)=dot u n^2 := by
      simp [dot,real_inner_smul_right,pow_two]
    have hs : ‖dot u n • n‖^2=dot u n^2 := by
      simp [norm_smul,hn,Real.norm_eq_abs,sq_abs]
    rw [hi,hs] at hh
    dsimp [proj]
    nlinarith [sq_nonneg (dot u n),norm_nonneg (u-dot u n • n),norm_nonneg u]
  have hperp : dot (proj n u) n=0 := by
    simp [dot,proj,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hn]
  have hb := (hpack g F n (proj n u) hg hef hn hperp (hnorm.trans_lt hu)).2.1
  by_cases hz : ρ g=0
  · simp [hz]
  have hscaled : ρ g^2*(ρ g^2*nn (Real.sqrt (1-‖proj n u‖^2))) ≤
      ρ g^2*(nn C*nn F*(nn (2*P))^2*V g n (proj n u)) := by
    calc
      _ = ρ g^4*nn (Real.sqrt (1-‖proj n u‖^2)) := by ring
      _ ≤ nn C*nn F*e g^2*V g n (proj n u) := hb
      _ ≤ nn C*nn F*(nn (2*P)*ρ g)^2*V g n (proj n u) :=
        mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' he 2)) le_rfl
      _ = _ := by ring
  have hc := (ENNReal.mul_le_mul_iff_right
    (pow_ne_zero 2 hz) (ENNReal.pow_ne_top hr.ne)).mp hscaled
  have heq : nn C*nn F*(nn (2*P))^2*V g n (proj n u) =
      nn (4*C)*nn F*nn (P^2)*V g n (proj n u) := by
    have hcoef : nn C*(nn (2*P))^2=nn (4*C)*nn (P^2) := by
      unfold nn
      rw [←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul hC.le,
        ←ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    calc
      _ = (nn C*(nn (2*P))^2)*nn F*V g n (proj n u) := by ring
      _ = _ := by rw [hcoef]; ring
  exact hc.trans_eq heq

end HFM.Static.Lemma37Candidate


set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Static.Lemma37Middle

/-- Cauchy–Schwarz instantiated at the two exact middle-region factors.
No estimate of the field or dissipation is assumed here. -/
private theorem inverse_sqrt_log (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L) :
    (∫⁻ t : ℝ in Set.Icc (-L) L, nn ((Real.sqrt (δ^2+t^2))⁻¹)) ≤
      nn (4*Real.log (1+L/δ)) := by
  let g : ℝ → ℝ := fun t => (Real.sqrt (δ^2+t^2))⁻¹
  have hgpos (t : ℝ) : 0 < δ^2+t^2 := by positivity
  have hgc : Continuous g :=
    (continuous_const.add (continuous_id.pow 2)).sqrt.inv₀
      (fun t => (Real.sqrt_pos.2 (hgpos t)).ne')
  have hgn (t : ℝ) : 0 ≤ g t := by dsimp [g]; positivity
  have hge (t : ℝ) : g (-t) = g t := by simp [g]
  have hsym : (∫ t in (-L)..L, g t) = 2*∫ t in (0:ℝ)..L, g t := by
    have he := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := L) g
    simp only [hge,neg_zero] at he
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hgc.intervalIntegrable (μ := volume) (-L) 0) (hgc.intervalIntegrable (μ := volume) 0 L)
    linarith
  let f : ℝ → ℝ := fun t => 2/(δ+t)
  have hfc : ContinuousOn f (Set.Icc (0:ℝ) L) := by
    apply continuousOn_const.div (continuousOn_const.add continuousOn_id)
    intro t ht
    exact (show 0 < δ+t by linarith [ht.1]).ne'
  have hfi : IntervalIntegrable f volume 0 L :=
    (by simpa only [Set.uIcc_of_le hL.le] using hfc : ContinuousOn f (Set.uIcc 0 L)).intervalIntegrable
  have hmajor : (∫ t in (0:ℝ)..L, g t) ≤ ∫ t in (0:ℝ)..L, f t := by
    apply intervalIntegral.integral_mono_on hL.le (hgc.intervalIntegrable _ _) hfi
    intro t ht
    have hs := Real.sq_sqrt (hgpos t).le
    have hp := Real.sqrt_pos.2 (hgpos t)
    have hden : 0 < δ+t := by linarith [ht.1]
    apply (inv_le_iff_one_le_mul₀ hp).2
    change 1 ≤ (2/(δ+t))*Real.sqrt (δ^2+t^2)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hden).2
    nlinarith [sq_nonneg (δ-t)]
  have hint : (∫ t in (0:ℝ)..L, f t) = 2*Real.log (1+L/δ) := by
    have hd (t : ℝ) (ht : t ∈ Set.uIcc (0:ℝ) L) :
        HasDerivAt (fun t : ℝ => 2*Real.log (δ+t)) (f t) t := by
      have ht0 : 0 ≤ t := (show t ∈ Set.Icc (0:ℝ) L by simpa only [Set.uIcc_of_le hL.le] using ht).1
      have hp : 0 < δ+t := by linarith
      have hh := ((hasDerivAt_id t).const_add δ).log hp.ne'
      have he : 2*(1/(δ+t)) = f t := by dsimp [f]; ring
      simpa only [id_eq,he] using hh.const_mul 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hfi]
    simp only [add_zero]
    rw [show (1+L/δ) = (δ+L)/δ by field_simp,
      Real.log_div (by positivity : δ+L ≠ 0) hδ.ne']
    ring
  have hreal : (∫ t in (-L)..L, g t) ≤ 4*Real.log (1+L/δ) := by
    rw [hsym]
    rw [hint] at hmajor
    linarith
  have hI : IntegrableOn g (Set.Icc (-L) L) := hgc.continuousOn.integrableOn_Icc
  rw [show (∫⁻ t : ℝ in Set.Icc (-L) L, nn ((Real.sqrt (δ^2+t^2))⁻¹)) =
      ENNReal.ofReal (∫ t in Set.Icc (-L) L, g t) by
    exact (ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hgn)).symm]
  apply ENNReal.ofReal_le_ofReal
  simpa only [intervalIntegral.integral_of_le (by linarith : -L ≤ L),integral_Icc_eq_integral_Ioc] using hreal

private theorem polar_integral (F : E → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ y : E, F y) = ∫⁻ u : Metric.sphere (0:E) 1,
      (∫⁻ R : Set.Ioi (0:ℝ), F (R.1 • (u:E)) ∂Measure.volumeIoiPow 2)
        ∂(volume : Measure E).toSphere := by
  let e := homeomorphUnitSphereProd E
  have hm := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have he : (∫⁻ y : ({0}ᶜ : Set E), F (y:E) ∂(volume : Measure E).comap Subtype.val) =
      ∫⁻ q : Metric.sphere (0:E) 1 × Set.Ioi (0:ℝ), F ((e.symm q : ({0}ᶜ : Set E)):E)
        ∂(volume : Measure E).toSphere.prod (Measure.volumeIoiPow 2) := by
    simpa [e] using hm.lintegral_comp_emb e.measurableEmbedding
      (fun q => F ((e.symm q : ({0}ᶜ : Set E)):E))
  calc
    _ = ∫⁻ y : ({0}ᶜ : Set E), F (y:E) ∂(volume : Measure E).comap Subtype.val := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl]
      rw [Measure.restrict_eq_self_of_ae_mem (by simpa using (volume : Measure E).ae_ne (0:E))]
    _ = ∫⁻ q : Metric.sphere (0:E) 1 × Set.Ioi (0:ℝ), F ((e.symm q : ({0}ᶜ : Set E)):E)
        ∂(volume : Measure E).toSphere.prod (Measure.volumeIoiPow 2) := he
    _ = _ := by
      rw [lintegral_prod _ (show AEMeasurable (fun q : Metric.sphere (0:E) 1 × Set.Ioi (0:ℝ) => F ((e.symm q : ({0}ᶜ : Set E)):E))
        ((volume : Measure E).toSphere.prod (Measure.volumeIoiPow 2)) from
        ((hF.comp measurable_subtype_coe).comp e.symm.measurable).aemeasurable)]
      apply lintegral_congr
      intro u
      simp only [e,homeomorphUnitSphereProd_symm_apply_coe]

private theorem middle_cauchy (S : Set E) (a b : E → ℝ≥0∞)
    (ha : AEMeasurable a (volume.restrict S))
    (hb : AEMeasurable b (volume.restrict S)) :
    (∫⁻ y in S, a y*b y)^2 ≤
      (∫⁻ y in S, (a y)^2)*(∫⁻ y in S, (b y)^2) := by
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq
    (volume.restrict S) Real.HolderConjugate.two_two ha hb
  simp only [Pi.mul_apply, ENNReal.rpow_two] at hh
  have hp := pow_le_pow_left₀ zero_le hh 2
  have hs (x : ℝ≥0∞) : (x^(1/2:ℝ))^2=x := by
    rw [← ENNReal.rpow_two,← ENNReal.rpow_mul]
    norm_num
  simpa only [mul_pow,hs] using hp

/-- The pointwise factorization giving the beta-weighted middle integral. -/
private theorem middle_factor (r β V : ℝ) (hr : 0<r) (hβ : 0<β) (hV : 0≤V) :
    nn (Real.sqrt (V/(r^4*β))) =
      nn (Real.sqrt (V/r))*nn (Real.sqrt (1/(r^3*β))) := by
  unfold nn
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (div_nonneg hV hr.le)]
  congr 2
  field_simp
  <;> ring

/-- Relativistic beta has a strictly positive quadratic denominator, so
no null-set or division-by-zero convention enters the middle region. -/
private theorem relativistic_beta_identity (p n : E) (hn : ‖n‖=1) :
    1-‖proj n (v p)‖^2=((γ p)⁻¹)^2+(dot (v p) n)^2 := by
  have hp : 0<γ p := by unfold γ HFM.gamma HFM.bracket; positivity
  have hgs : γ p^2=1+‖p‖^2 := by
    unfold γ HFM.gamma HFM.bracket
    exact Real.sq_sqrt (by positivity)
  have hv : ‖v p‖^2=‖p‖^2/(γ p)^2 := by
    simp [v,HFM.velocity,γ,norm_smul,Real.norm_eq_abs,abs_of_pos hp,div_eq_mul_inv, mul_pow, inv_pow, mul_comm]
  have hi : inner ℝ (v p) (dot (v p) n • n)=dot (v p) n^2 := by
    simp [dot,real_inner_smul_right,pow_two]
  have hnorm : ‖dot (v p) n • n‖^2=dot (v p) n^2 := by
    simp [norm_smul,hn,Real.norm_eq_abs,sq_abs]
  have hproj := norm_sub_sq_real (v p) (dot (v p) n • n)
  rw [hi,hnorm] at hproj
  change ‖proj n (v p)‖^2=_ at hproj
  have hone : 1-‖v p‖^2=((γ p)⁻¹)^2 := by
    rw [hv]
    field_simp
    nlinarith [hgs]
  nlinarith

/-- Exact homogeneous direction needed in the radial/sphere splitting. -/
private theorem unit_positive_smul_sphere (R : ℝ) (hR : 0<R)
    (u : Metric.sphere (0:E) 1) : unit (R • (u:E))=(u:E) := by
  have hu : ‖(u:E)‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using u.property
  unfold unit
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR,hu,mul_one,smul_smul,inv_mul_cancel₀ hR.ne',one_smul]

private theorem radial_beta_factor (R : ℝ) (hR : 0<R)
    (u : Metric.sphere (0:E) 1) (p : E) :
    nn (R^2)*nn (1/(‖R • (u:E)‖^3*
      Real.sqrt (1-‖proj (unit (R • (u:E))) (v p)‖^2))) =
    nn (R⁻¹)*nn ((Real.sqrt (1-‖proj (u:E) (v p)‖^2))⁻¹) := by
  have hu : ‖(u:E)‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using u.property
  rw [unit_positive_smul_sphere R hR u,norm_smul,Real.norm_eq_abs,abs_of_pos hR,hu,mul_one]
  unfold nn
  rw [← ENNReal.ofReal_mul (sq_nonneg R),← ENNReal.ofReal_mul (inv_nonneg.mpr hR.le)]
  congr 1
  field_simp
  <;> ring

private theorem closed_annulus_transport (a : ℝ) (ha : 0<a) (ha1 : a≤1)
    (f : Metric.sphere (0:E) 1 → ℝ≥0∞) (hf : Measurable f) (y : E) :
    (∫⁻ x : E in {x | a≤‖x-y‖ ∧ ‖x-y‖≤1},
      nn (‖x-y‖⁻¹ ^ 3) * if h : x-y = 0 then 0 else
        f ⟨unit (x-y), by
          have hnorm : ‖unit (x-y)‖ = 1 := by
            simp [unit, norm_smul, norm_ne_zero_iff.mpr h]
          simpa [Metric.mem_sphere, dist_zero_right] using hnorm⟩) =
      nn (Real.log a⁻¹) * ∫⁻ n : Metric.sphere (0:E) 1, f n
        ∂(volume : Measure E).toSphere := by
  have hradial : (∫⁻ r : Set.Ioi (0:ℝ),
      (Set.Icc a 1).indicator (fun t : ℝ => nn (t⁻¹ ^ 3)) r
        ∂Measure.volumeIoiPow 2) = nn (Real.log a⁻¹) := by
    have hm : Measurable (fun r : Set.Ioi (0:ℝ) =>
        (Set.Icc a 1).indicator (fun t : ℝ => nn (t⁻¹ ^ 3)) r) := by
      have hm : Measurable (fun t : ℝ => nn (t⁻¹ ^ 3)) := by unfold nn; fun_prop
      exact (hm.indicator measurableSet_Icc).comp measurable_subtype_coe
    rw [Measure.volumeIoiPow,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm]
    have he : (fun r : Set.Ioi (0:ℝ) =>
        ENNReal.ofReal (r.1 ^ 2) * (Set.Icc a 1).indicator
          (fun t : ℝ => nn (t⁻¹ ^ 3)) r) =
        fun r : Set.Ioi (0:ℝ) => (Set.Icc a 1).indicator
          (fun t : ℝ => nn (t⁻¹)) r := by
      funext r
      by_cases hr : (r : ℝ) ∈ Set.Icc a 1
      · simp only [Set.indicator_of_mem hr]
        unfold nn
        rw [← ENNReal.ofReal_mul (sq_nonneg r.1)]
        congr 1
        field_simp
      · simp [hr]
    change (∫⁻ r : Set.Ioi (0:ℝ),
        ENNReal.ofReal (r.1 ^ 2) * (Set.Icc a 1).indicator
          (fun t : ℝ => nn (t⁻¹ ^ 3)) r ∂Measure.comap Subtype.val volume) = _
    rw [he, lintegral_subtype_comap measurableSet_Ioi,
      lintegral_indicator measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc]
    have hset : Set.Icc a 1 ∩ Set.Ioi (0:ℝ) = Set.Icc a 1 :=
      Set.inter_eq_left.mpr (fun _ ht => lt_of_lt_of_le ha ht.1)
    rw [hset]
    have hc : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc a 1) :=
      continuousOn_id.inv₀ (fun t ht => ne_of_gt (lt_of_lt_of_le ha ht.1))
    change (∫⁻ t : ℝ in Set.Icc a 1, ENNReal.ofReal t⁻¹) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact inv_nonneg.mpr (le_trans ha.le ht.1))]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha1,
      integral_inv_of_pos ha zero_lt_one]
    simp [nn]
  let R : Set.Ioi (0:ℝ) → ℝ≥0∞ := fun r =>
    (Set.Icc a 1).indicator (fun t : ℝ => nn (t⁻¹ ^ 3)) r
  let G : E → ℝ≥0∞ := ({x : E | a≤‖x‖ ∧ ‖x‖≤1}).indicator
    (fun x => nn (‖x‖⁻¹ ^ 3) * if h : x = 0 then 0 else
      f ⟨unit x, by
        have hnorm : ‖unit x‖ = 1 := by simp [unit, norm_smul, norm_ne_zero_iff.mpr h]
        simpa [Metric.mem_sphere, dist_zero_right] using hnorm⟩)
  let P : Metric.sphere (0:E) 1 × Set.Ioi (0:ℝ) → ℝ≥0∞ :=
    fun z => f z.1 * R z.2
  have hRm : Measurable R := by
    have hm : Measurable (fun t : ℝ => nn (t⁻¹ ^ 3)) := by unfold nn; fun_prop
    exact (hm.indicator measurableSet_Icc).comp measurable_subtype_coe
  have hF : Measurable (fun n : Metric.sphere (0:E) 1 => f n) := hf
  have heq (x : ({0}ᶜ : Set E)) :
      P (homeomorphUnitSphereProd E x) = G x := by
    simp only [P, R, homeomorphUnitSphereProd_apply_snd_coe]
    by_cases hx : a≤‖(x:E)‖ ∧ ‖(x:E)‖≤1
    · have hxn : (x:E) ≠ 0 := by
        intro hz
        have : ‖(x:E)‖=0 := by rw [hz]; simp
        rw [this] at hx
        linarith
      rw [Set.indicator_of_mem (show ‖(x:E)‖ ∈ Set.Icc a 1 from hx)]
      dsimp only [G]
      rw [Set.indicator_of_mem (show (x:E) ∈ {x : E | a≤‖x‖ ∧ ‖x‖≤1} from hx),dif_neg hxn]
      apply Eq.trans (mul_comm _ _)
      congr 1
      apply congrArg f
      apply Subtype.ext
      simp only [homeomorphUnitSphereProd_apply_fst_coe,unit,smul_eq_mul]
    · simp [G, Set.indicator, hx]
  have hremove : (∫⁻ x : ({0}ᶜ : Set E), G x
      ∂Measure.comap Subtype.val volume) = ∫⁻ x : E, G x := by
    rw [lintegral_subtype_comap (measurableSet_singleton (0:E)).compl,
      restrict_compl_singleton]
  have hp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
    |>.lintegral_comp_emb (Homeomorph.measurableEmbedding _) P
  have hpolar : (∫⁻ x : E, G x) =
      (∫⁻ n : Metric.sphere (0:E) 1, f n ∂(volume : Measure E).toSphere)
        * nn (Real.log a⁻¹) := by
    calc
      _ = ∫⁻ x : ({0}ᶜ : Set E), G x ∂Measure.comap Subtype.val volume := hremove.symm
      _ = ∫⁻ x : ({0}ᶜ : Set E), P (homeomorphUnitSphereProd E x)
          ∂Measure.comap Subtype.val volume :=
        lintegral_congr (fun x => (heq x).symm)
      _ = ∫⁻ z, P z ∂((volume : Measure E).toSphere.prod
          (Measure.volumeIoiPow 2)) := by simpa [E] using hp
      _ = _ := by
        rw [lintegral_prod_mul hF.aemeasurable hRm.aemeasurable]
        rw [hradial]
  have hsy : MeasurableSet {x : E | a≤‖x-y‖ ∧ ‖x-y‖≤1} := by measurability
  rw [← lintegral_indicator hsy]
  have ht : ({x : E | a≤‖x-y‖ ∧ ‖x-y‖≤1}).indicator
      (fun x => nn (‖x-y‖⁻¹ ^ 3) * if h : x-y = 0 then 0 else
        f ⟨unit (x-y), by
          have hnorm : ‖unit (x-y)‖ = 1 := by
            simp [unit, norm_smul, norm_ne_zero_iff.mpr h]
          simpa [Metric.mem_sphere, dist_zero_right] using hnorm⟩) =
      fun x : E => G (x-y) := by
    rfl
  rw [ht, lintegral_sub_right_eq_self, hpolar, mul_comm]

/-- The exact positive radial kernel on the middle annulus factors into
logarithmic radius and the angular relativistic beta kernel. -/
private theorem polar_middle_kernel (η : ℝ) (hη : 0<η) (hη1 : η<1)
    (p : E) :
    (∫⁻ y : E in {y | η<‖y‖ ∧ ‖y‖<1},
      nn (1/(‖y‖^3*Real.sqrt (1-‖proj (unit y) (v p)‖^2)))) =
    (∫⁻ u : Metric.sphere (0:E) 1,
      nn ((Real.sqrt (1-‖proj (u:E) (v p)‖^2))⁻¹) ∂(volume : Measure E).toSphere) * nn (Real.log (1/η)) := by
  let β : Metric.sphere (0:E) 1 → ℝ := fun u =>
    Real.sqrt (1-‖proj (u:E) (v p)‖^2)
  let f : Metric.sphere (0:E) 1 → ℝ≥0∞ := fun u => nn ((β u)⁻¹)
  have hβ (u : Metric.sphere (0:E) 1) : 0<β u := by
    dsimp [β]
    have hu : ‖(u:E)‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using u.property
    rw [relativistic_beta_identity p (u:E) hu]
    have hp : 0 < γ p := by unfold γ HFM.gamma HFM.bracket; positivity
    exact Real.sqrt_pos.mpr
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos (inv_pos.mpr hp)) (sq_nonneg _))
  have hf : Measurable f := by
    have hcont : Continuous β := by
      dsimp [β]
      unfold proj dot
      fun_prop
    exact ENNReal.measurable_ofReal.comp (hcont.inv₀ (fun u => (hβ u).ne')).measurable
  let F : E → ℝ≥0∞ := fun x => nn (‖x‖⁻¹ ^ 3) * if h : x = 0 then 0 else
    f ⟨unit x, by
      have hnorm : ‖unit x‖=1 := by simp [unit,norm_smul,norm_ne_zero_iff.mpr h]
      simpa [Metric.mem_sphere,dist_zero_right] using hnorm⟩
  have hpt (x : E) (hx : η<‖x‖ ∧ ‖x‖<1) :
      nn (1/(‖x‖^3*Real.sqrt (1-‖proj (unit x) (v p)‖^2))) = F x := by
    have hr : 0<‖x‖ := lt_trans hη hx.1
    have hu : ‖unit x‖=1 := by
      simp [unit,norm_smul,Real.norm_eq_abs,abs_of_pos hr,hr.ne']
    have hβx : 0<Real.sqrt (1-‖proj (unit x) (v p)‖^2) := by
      rw [relativistic_beta_identity p (unit x) hu]
      have hp : 0 < γ p := by unfold γ HFM.gamma HFM.bracket; positivity
      exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos (inv_pos.mpr hp)) (sq_nonneg _))
    have hx0 : x ≠ 0 := norm_pos_iff.mp hr
    simp only [F,dif_neg hx0,f,β]
    unfold nn
    rw [← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hr.le) 3)]
    congr 1
    simp only [one_div,mul_inv_rev,inv_pow]
    ring
  have hset : {x : E | η<‖x‖ ∧ ‖x‖<1} ⊆
      {x : E | η≤‖x‖ ∧ ‖x‖≤1} := by
    intro x hx
    exact ⟨le_of_lt hx.1,le_of_lt hx.2⟩
  calc
    _ = ∫⁻ x : E in {x : E | η<‖x‖ ∧ ‖x‖<1},
        F x := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (by measurability : MeasurableSet
        {x : E | η<‖x‖ ∧ ‖x‖<1})] with x hx
      exact hpt x hx
    _ = ∫⁻ x : E in {x : E | η≤‖x‖ ∧ ‖x‖≤1}, F x := by
      apply setLIntegral_congr
      have hηnull := Measure.addHaar_sphere (volume : Measure E) (0:E) η
      have h1null := Measure.addHaar_sphere (volume : Measure E) (0:E) (1:ℝ)
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hηnull,
        measure_eq_zero_iff_ae_notMem.mp h1null] with x hxη hx1
      have hneη : ‖x‖ ≠ η := by simpa [Metric.mem_sphere,dist_zero_right] using hxη
      have hne1 : ‖x‖ ≠ 1 := by simpa [Metric.mem_sphere,dist_zero_right] using hx1
      exact propext ⟨fun h => ⟨h.1.le,h.2.le⟩, fun h =>
        ⟨lt_of_le_of_ne h.1 hneη.symm,lt_of_le_of_ne h.2 hne1⟩⟩
    _ = nn (Real.log η⁻¹) * ∫⁻ u : Metric.sphere (0:E) 1, f u
        ∂(volume : Measure E).toSphere := by
      simpa [F,f,one_div,mul_comm] using
        (closed_annulus_transport η hη hη1.le (fun u => f u) hf 0)
    _ = _ := by simp [f,β,one_div,mul_comm]

end HFM.Static.Lemma37Middle


noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Static.Lemma37Sections
private theorem ae_section_integrable (g : Density) (F M : ℝ)
    (hg : BoundedPhase g F) (hm : mass g ≤ nn M) :
    ∀ᵐ x, BoundedMomentum (g x) F ∧ ρ (g x) < ⊤ ∧ Integrable (g x) := by
  have hs := hg.measurable.aestronglyMeasurable
  rw [Measure.volume_eq_prod] at hs
  have hsec := hs.prodMk_left
  have hrho : AEMeasurable (fun x => ρ (g x)) volume := by
    simpa only [ρ, mom, nn, one_mul, Function.uncurry] using
      hg.measurable.ennreal_ofReal.lintegral_prod_right'
  have hfinite : mass g < ⊤ := hm.trans_lt ENNReal.ofReal_lt_top
  have hf : ∀ᵐ x, ρ (g x) < ⊤ := ae_lt_top' hrho hfinite.ne
  filter_upwards [hsec, hf] with x hx hxf
  refine ⟨⟨hx.aemeasurable, hg.nonneg x, hg.bound x⟩, hxf, ?_⟩
  apply (lintegral_ofReal_ne_top_iff_integrable hx
    (Filter.Eventually.of_forall (hg.nonneg x))).mp
  simpa only [ρ, mom, nn, one_mul, Function.uncurry] using hxf.ne
end HFM.Static.Lemma37Sections

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Static.Lemma37Sections
private theorem projected_V_aemeasurable (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (X u : E) :
    AEMeasurable (fun y => V (g y) (unit (y-X)) (proj (unit (y-X)) u)) volume := by
  have hk : Measurable (fun z : E × E =>
      γ z.2 * ‖proj (unit (z.1-X)) (v z.2) - proj (unit (z.1-X)) u‖ ^ 2) := by
    unfold v HFM.velocity
    dsimp only
    unfold γ HFM.gamma HFM.bracket proj unit dot
    fun_prop
  have h := (hk.aemeasurable.mul hg.measurable).ennreal_ofReal.lintegral_prod_right'
  simpa only [V, mom, nn, Function.uncurry, Pi.mul_apply] using h
end HFM.Static.Lemma37Sections

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Static.Lemma37Cauchy
private theorem weighted_cauchy {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f a b : α → ℝ≥0∞) (A : ℝ≥0∞)
    (ha : AEMeasurable a μ) (hb : AEMeasurable b μ)
    (hpoint : ∀ᵐ y ∂μ, f y ^ 2 ≤ A * a y * b y) :
    (∫⁻ y, f y ∂μ) ≤ A ^ (1 / 2 : ℝ) *
      ((∫⁻ y, a y ∂μ) * (∫⁻ y, b y ∂μ)) ^ (1 / 2 : ℝ) := by
  have hhalf (z : ℝ≥0∞) : (z ^ 2) ^ (1 / 2 : ℝ) = z := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have hpoint' : ∀ᵐ y ∂μ,
      f y ≤ A ^ (1 / 2 : ℝ) * (a y ^ (1 / 2 : ℝ) * b y ^ (1 / 2 : ℝ)) := by
    filter_upwards [hpoint] with y hy
    have hh := ENNReal.rpow_le_rpow hy (by norm_num : (0:ℝ) ≤ 1/2)
    simpa only [hhalf, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2),
      mul_assoc] using hh
  calc
    (∫⁻ y, f y ∂μ) ≤ ∫⁻ y, A ^ (1 / 2 : ℝ) *
        (a y ^ (1 / 2 : ℝ) * b y ^ (1 / 2 : ℝ)) ∂μ := lintegral_mono_ae hpoint'
    _ = A ^ (1 / 2 : ℝ) *
        ∫⁻ y, a y ^ (1 / 2 : ℝ) * b y ^ (1 / 2 : ℝ) ∂μ :=
      lintegral_const_mul'' _ ((ha.pow_const _).mul (hb.pow_const _))
    _ ≤ A ^ (1 / 2 : ℝ) *
        (((∫⁻ y, a y ∂μ) ^ (1 / 2 : ℝ)) *
         ((∫⁻ y, b y ∂μ) ^ (1 / 2 : ℝ))) := by
      apply mul_le_mul' le_rfl
      have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
        (ha.pow_const (1/2:ℝ)) (hb.pow_const (1/2:ℝ))
      have hs (z : ℝ≥0∞) : (z ^ (1 / 2 : ℝ)) ^ (2:ℝ) = z := by
        rw [← ENNReal.rpow_mul]
        norm_num
      simpa only [Pi.mul_apply, hs] using hh
    _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)]
end HFM.Static.Lemma37Cauchy

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Static.Lemma37Weights
private theorem radial_weighted_square (ρ V A : ℝ≥0∞) (r β : ℝ)
    (hr : 0 < r) (hβ : 0 < β) (hp : ρ ^ 2 * nn β ≤ A * V) :
    (ρ * nn ((r ^ 2)⁻¹)) ^ 2 ≤
      A * (nn (r⁻¹) * V) * nn ((r ^ 3 * β)⁻¹) := by
  let t : ℝ := (r ^ 4 * β)⁻¹
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have h1 : nn β * nn t = (nn ((r ^ 2)⁻¹)) ^ 2 := by
    unfold nn
    rw [← ENNReal.ofReal_mul hβ.le, ← ENNReal.ofReal_pow (by positivity)]
    congr 1
    dsimp [t]
    field_simp
    <;> ring
  have h2 : nn t = nn (r⁻¹) * nn ((r ^ 3 * β)⁻¹) := by
    unfold nn
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [t]
    field_simp
    <;> ring
  calc
    (ρ * nn ((r ^ 2)⁻¹)) ^ 2 = (ρ ^ 2 * nn β) * nn t := by rw [mul_assoc, h1, mul_pow]
    _ ≤ (A * V) * nn t := mul_le_mul' hp le_rfl
    _ = _ := by rw [h2]; ring
end HFM.Static.Lemma37Weights

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Static.Lemma37Field
private theorem field_dot_positive_bound (g : Density) (F P M : ℝ)
    (hg : BoundedPhase g F) (hP : 4 ≤ P) (hM : mass g ≤ nn M)
    (hs : ∀ x p, g x p ≠ 0 → γ p ≤ 2 * P) (X u : E) :
    nn |dot u (field g X)| ≤
      ∫⁻ y, nn (density g y * |dot u (unit (y-X))| / ‖y-X‖^2) := by
  have hi := lemma_3_7_field g F P M hg hP hM hs X
  have hn : ∀ y, 0 ≤ density g y := fun y => integral_nonneg (hg.nonneg y)
  have hpoint (y : E) : |dot u (fieldIntegrand g X y)| =
      density g y * |dot u (unit (y-X))| / ‖y-X‖^2 := by
    by_cases hz : y-X=0
    · have hy : y=X := sub_eq_zero.mp hz
      subst y
      simp [fieldIntegrand, coulomb, HFM.coulomb, unit, dot]
    · have hr : 0 < ‖y-X‖ := norm_pos_iff.mpr hz
      have hs : X-y= -(y-X) := by abel
      simp only [fieldIntegrand, coulomb, HFM.coulomb, dot,
        real_inner_smul_right, abs_mul, abs_of_nonneg (hn y), unit,
        norm_sub_rev X y, abs_inv, abs_pow, abs_norm,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg (y-X))), hs,
        inner_neg_right, abs_neg, norm_neg]
      field_simp
      <;> ring
  have hfield : dot u (field g X)=∫ y, dot u (fieldIntegrand g X y) := by
    exact (integral_inner hi u).symm
  rw [hfield]
  calc
    _ ≤ nn (∫ y, |dot u (fieldIntegrand g X y)|) := by
      apply ENNReal.ofReal_le_ofReal
      exact abs_integral_le_integral_abs
    _ = ∫⁻ y, nn |dot u (fieldIntegrand g X y)| := by
      apply ofReal_integral_eq_lintegral_ofReal
      · have hinner : Integrable (fun y => inner ℝ u (fieldIntegrand g X y)) := hi.const_inner u
        simpa only [Real.norm_eq_abs, dot] using hinner.norm
      · exact Filter.Eventually.of_forall (fun y => abs_nonneg _)
    _ = _ := by simp_rw [hpoint]
end HFM.Static.Lemma37Field

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Static.Lemma37Split
private theorem near_middle_far (f : E → ℝ≥0∞) (X : E) (η : ℝ) (hη : η ≤ 1) :
    (∫⁻ y, f y) =
      (∫⁻ y in {y : E | ‖y-X‖ < η}, f y) +
      (∫⁻ y in {y : E | η ≤ ‖y-X‖ ∧ ‖y-X‖ < 1}, f y) +
      (∫⁻ y in {y : E | 1 ≤ ‖y-X‖}, f y) := by
  let A := {y : E | ‖y-X‖ < η}
  let B := {y : E | η ≤ ‖y-X‖ ∧ ‖y-X‖ < 1}
  let C := {y : E | 1 ≤ ‖y-X‖}
  have hB : MeasurableSet B :=
    ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).measurableSet).inter
      ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).measurableSet)
  have hC : MeasurableSet C :=
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).measurableSet
  have hAB : Disjoint A B := by
    rw [Set.disjoint_left]
    intro y ha hb
    exact (not_lt_of_ge hb.1) ha
  have hABC : Disjoint (A ∪ B) C := by
    rw [Set.disjoint_left]
    intro y hy hc
    rcases hy with ha | hb
    · exact (not_lt_of_ge (hc.trans' hη)) ha
    · exact (not_lt_of_ge hc) hb.2
  have hall : (A ∪ B) ∪ C = Set.univ := by
    ext y
    simp only [A, B, C, Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    by_cases h1 : ‖y-X‖ < η
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : ‖y-X‖ < 1
      · exact Or.inl (Or.inr ⟨le_of_not_gt h1, h2⟩)
      · exact Or.inr (le_of_not_gt h2)
  rw [← setLIntegral_univ, ← hall, lintegral_union hC hABC, lintegral_union hB hAB]
end HFM.Static.Lemma37Split

namespace HFM.Static.Lemma37Middle
private theorem angular_beta_log : ∃ C : ℝ, 0<C ∧ ∀ p : E, 2≤γ p →
    (∫⁻ n : Metric.sphere (0:E) 1,
      nn ((Real.sqrt (1-‖proj (n:E) (v p)‖^2))⁻¹)
        ∂(volume : Measure E).toSphere) ≤ nn (C*L (γ p)) := by
  obtain ⟨K,hK,hlatitude⟩ := Lemma37Latitude.P04_sphere_latitude_pushforward
  refine ⟨16*K,by positivity,?_⟩
  intro p hp
  have hgp : 0<γ p := by linarith
  have hgs : γ p^2=1+‖p‖^2 := by
    unfold γ HFM.gamma HFM.bracket
    exact Real.sq_sqrt (by positivity)
  have hv : ‖v p‖^2=‖p‖^2/(γ p)^2 := by
    simp [v,HFM.velocity,γ,norm_smul,Real.norm_eq_abs,abs_of_pos hgp,
      div_eq_mul_inv,mul_pow,inv_pow,mul_comm]
  have hvlow : 1/2≤‖v p‖ := by
    have hmult : ‖v p‖^2*(γ p)^2=‖p‖^2 := (eq_div_iff (pow_ne_zero 2 hgp.ne')).mp hv
    have hqq : 4≤(γ p)^2 := by nlinarith
    have hvfrac : (3/4:ℝ)≤‖v p‖^2 := by
      have hx : (3/4:ℝ)*(γ p)^2≤‖p‖^2 := by nlinarith
      exact (le_div_iff₀ (sq_pos_of_pos hgp)).mpr hx |>.trans_eq hv.symm
    nlinarith [norm_nonneg (v p)]
  have hvp : 0<‖v p‖ := by linarith
  let ω : E := ‖v p‖⁻¹ • v p
  have hω : ‖ω‖=1 := by simp [ω,norm_smul,abs_of_pos (inv_pos.mpr hvp),hvp.ne']
  have hdot (n : E) : dot (v p) n=‖v p‖*dot ω n := by
    simp [ω,dot,real_inner_smul_left,hvp.ne']
  let f : ℝ → ℝ := fun t => 2*(Real.sqrt (((γ p)⁻¹)^2+t^2))⁻¹
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hfn (t : ℝ) : 0≤f t := by dsimp [f]; positivity
  have hpoint (n : Metric.sphere (0:E) 1) :
      nn ((Real.sqrt (1-‖proj (n:E) (v p)‖^2))⁻¹) ≤ nn (f (dot ω (n:E))) := by
    have hn : ‖(n:E)‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using n.property
    rw [relativistic_beta_identity p (n:E) hn,hdot]
    apply ENNReal.ofReal_le_ofReal
    dsimp [f]
    have h1 : 0<Real.sqrt (((γ p)⁻¹)^2+dot ω (n:E)^2) := by positivity
    have h2 : 0<Real.sqrt (((γ p)⁻¹)^2+(‖v p‖*dot ω (n:E))^2) := by positivity
    have hsq1 := Real.sq_sqrt (show 0≤((γ p)⁻¹)^2+dot ω (n:E)^2 by positivity)
    have hsq2 := Real.sq_sqrt (show 0≤((γ p)⁻¹)^2+(‖v p‖*dot ω (n:E))^2 by positivity)
    have hm : dot ω (n:E)^2 ≤ 4*(‖v p‖*dot ω (n:E))^2 := by
      nlinarith [mul_nonneg (show 0≤4*‖v p‖^2-1 by nlinarith) (sq_nonneg (dot ω (n:E)))]
    apply (inv_le_iff_one_le_mul₀ h2).mpr
    have hrr : Real.sqrt (((γ p)⁻¹)^2+dot ω (n:E)^2) ≤
        2*Real.sqrt (((γ p)⁻¹)^2+(‖v p‖*dot ω (n:E))^2) := by nlinarith [sq_nonneg ((γ p)⁻¹)]
    rw [show 2*(Real.sqrt (((γ p)⁻¹)^2+dot ω (n:E)^2))⁻¹ *
      Real.sqrt (((γ p)⁻¹)^2+(‖v p‖*dot ω (n:E))^2) =
      (2*Real.sqrt (((γ p)⁻¹)^2+(‖v p‖*dot ω (n:E))^2)) /
      Real.sqrt (((γ p)⁻¹)^2+dot ω (n:E)^2) by ring]
    exact (one_le_div h1).mpr hrr
  have hinter : (∫⁻ t : ℝ in Set.Icc (-1) 1, nn (f t)) ≤ nn (8*Real.log (1+γ p)) := by
    have hh := inverse_sqrt_log ((γ p)⁻¹) 1 (inv_pos.mpr hgp) zero_lt_one
    simp only [one_div,inv_inv] at hh
    dsimp [f]
    simp_rw [nn,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply (mul_le_mul' le_rfl hh).trans_eq
    unfold nn
    rw [←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
    congr 1
    ring
  have hlog : Real.log (1+γ p)≤2*L (γ p) := by
    have h1 : 1+γ p≤2*γ p := by linarith
    have hh := Real.log_le_log (by positivity : 0<1+γ p) h1
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hgp.ne'] at hh
    have hlog2 : Real.log 2≤1 := by convert Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2) using 1 <;> norm_num
    have hl : 0≤Real.log (γ p) := Real.log_nonneg (by linarith)
    unfold L HFM.logWeight
    linarith
  calc
    _ ≤ ∫⁻ n : Metric.sphere (0:E) 1, nn (f (dot ω (n:E))) ∂(volume : Measure E).toSphere := lintegral_mono hpoint
    _ ≤ nn K * ∫⁻ t : ℝ in Set.Icc (-1) 1, nn (f t) := hlatitude ω hω f hf hfn
    _ ≤ nn K * nn (8*Real.log (1+γ p)) := mul_le_mul' le_rfl hinter
    _ = nn (K*(8*Real.log (1+γ p))) := (ENNReal.ofReal_mul hK.le).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith)

end HFM.Static.Lemma37Middle


namespace HFM.Static.Lemma37Assembly
private theorem compact_packing_ae : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F P M : ℝ), BoundedPhase g F → 0 ≤ P →
    mass g ≤ nn M → (∀ x p, g x p ≠ 0 → γ p ≤ 2*P) →
    ∀ X u, ‖u‖ < 1 → ∀ᵐ y,
    (ρ (g y)^2 * nn (Real.sqrt (1-‖proj (unit (y-X)) u‖^2)) ≤
      nn C * nn F * nn (P^2) * V (g y) (unit (y-X)) (proj (unit (y-X)) u)) ∧
    ((ρ (g y) * nn |dot u (unit (y-X))|)^2 ≤
      nn C * nn F * nn (P^2) * V (g y) (unit (y-X)) (proj (unit (y-X)) u)) := by
  obtain ⟨C, hC, hpack⟩ := Lemma37Candidate.compact_packing_beta
  refine ⟨C, hC, ?_⟩
  intro g F P M hg hP hm hs X u hu
  filter_upwards [Lemma37Sections.ae_section_integrable g F M hg hm, volume.ae_ne X]
    with y hy hyX
  have hn : ‖unit (y-X)‖=1 := by
    simp [unit, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyX))]
  have hp := hpack (g y) F P (unit (y-X)) u hy.1 hP hy.2.1 hn hu (hs y)
  refine ⟨hp, ?_⟩
  calc
    (ρ (g y) * nn |dot u (unit (y-X))|)^2 =
        ρ (g y)^2 * nn ((dot u (unit (y-X)))^2) := by
      rw [mul_pow]
      congr 1
      unfold nn
      rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    _ ≤ ρ (g y)^2 * nn (Real.sqrt (1-‖proj (unit (y-X)) u‖^2)) :=
      mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
        (Lemma37Candidate.longitudinal_le_beta u (unit (y-X)) hn hu.le))
    _ ≤ _ := hp
end HFM.Static.Lemma37Assembly


namespace HFM.Static.Lemma37Assembly
private theorem middle_integral_bound (g : Density) (F : ℝ) (hg : BoundedPhase g F)
    (f : E → ℝ≥0∞) (X u : E) (η : ℝ) (hη : 0 < η) (β : E → ℝ) (hβm : Measurable β)
    (hβ : ∀ y, η ≤ ‖y-X‖ → ‖y-X‖ < 1 → 0 < β y) (A : ℝ≥0∞)
    (hp : ∀ᵐ y, f y^2 * nn (β y) ≤
      A * V (g y) (unit (y-X)) (proj (unit (y-X)) u)) :
    (∫⁻ y in {y : E | η ≤ ‖y-X‖ ∧ ‖y-X‖ < 1},
      f y * nn ((‖y-X‖^2)⁻¹)) ≤
    A^(1/2:ℝ) * (D g X u *
      (∫⁻ y in {y : E | η ≤ ‖y-X‖ ∧ ‖y-X‖ < 1},
        nn ((‖y-X‖^3 * β y)⁻¹)))^(1/2:ℝ) := by
  let S := {y : E | η ≤ ‖y-X‖ ∧ ‖y-X‖ < 1}
  let W := fun y => V (g y) (unit (y-X)) (proj (unit (y-X)) u)
  let a := fun y => nn (‖y-X‖⁻¹) * W y
  let b := fun y => nn ((‖y-X‖^3 * β y)⁻¹)
  have hS : MeasurableSet S :=
    ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).measurableSet).inter
      ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).measurableSet)
  have ha : AEMeasurable a volume := by
    apply AEMeasurable.mul
    · unfold nn; fun_prop
    · exact Lemma37Sections.projected_V_aemeasurable g F hg X u
  have hb : Measurable b := by
    dsimp [b]
    unfold nn
    exact ((by fun_prop : Measurable (fun y : E => ‖y-X‖^3)).mul hβm).inv.ennreal_ofReal
  have hh := Lemma37Cauchy.weighted_cauchy (volume.restrict S)
    (fun y => f y * nn ((‖y-X‖^2)⁻¹)) a b A
    ha.restrict hb.aemeasurable.restrict ?_
  · exact hh.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
      (mul_le_mul' (lintegral_mono' Measure.restrict_le_self le_rfl) le_rfl)
      (by norm_num : (0:ℝ)≤1/2)))
  · filter_upwards [ae_restrict_of_ae hp, ae_restrict_mem hS] with y hy hys
    exact Lemma37Weights.radial_weighted_square (f y) (W y) A
      ‖y-X‖ (β y) (hη.trans_le hys.1) (hβ y hys.1 hys.2) hy
end HFM.Static.Lemma37Assembly


namespace HFM.Static.Lemma37Assembly
private theorem target_log_comparison (P Q : ℝ) (hP : 4 ≤ P) (hQ : P/2 ≤ Q) :
    P / Q * Real.sqrt (L Q) ≤ 2 * Real.sqrt (L P) := by
  have hPp : 0 < P := by linarith
  have hQp : 0 < Q := by linarith
  have hPa : 1 ≤ P/2 := by linarith
  have hLP : 0 ≤ L P := by
    unfold L HFM.logWeight
    exact add_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hLQ : 0 ≤ L Q := by
    unfold L HFM.logWeight
    exact add_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hLa : L (P/2) ≤ L P := by
    unfold L HFM.logWeight
    exact add_le_add_right (Real.log_le_log (show 0<P/2 by positivity) (show P/2≤P by linarith)) 1
  have hratio := Lemma37Candidate.log_ratio_antitone (P/2) Q hPa hQ
  have hratio' : L Q * P^2 ≤ 4 * L P * Q^2 := by
    have hh := (div_le_div_iff₀ (sq_pos_of_pos hQp)
      (sq_pos_of_pos (show 0<P/2 by positivity))).mp hratio
    nlinarith [mul_le_mul_of_nonneg_right hLa (sq_nonneg Q)]
  have hsP := Real.sq_sqrt hLP
  have hsQ := Real.sq_sqrt hLQ
  have hsq : (P / Q * Real.sqrt (L Q))^2 ≤ (2 * Real.sqrt (L P))^2 := by
    calc
      _ = (P^2*L Q)/Q^2 := by rw [mul_pow,hsQ,div_pow]; ring
      _ ≤ 4*L P := (div_le_iff₀ (sq_pos_of_pos hQp)).mpr (by nlinarith [hratio'])
      _ = _ := by rw [mul_pow,hsP]; ring
  nlinarith [mul_nonneg (div_nonneg hPp.le hQp.le) (Real.sqrt_nonneg (L Q)),
    Real.sqrt_nonneg (L P)]
end HFM.Static.Lemma37Assembly


namespace HFM.Static.Lemma37Assembly
private theorem directional_integrand_le (g : Density) (hg : ∀ x p, 0 ≤ g x p)
    (X u y : E) (hu : ‖u‖ ≤ 1) :
    nn (density g y * |dot u (unit (y-X))| / ‖y-X‖^2) ≤
      nn (density g y / ‖y-X‖^2) := by
  have hn : ‖unit (y-X)‖ ≤ 1 := by
    by_cases h : y-X=0
    · simp [unit,h]
    · simp [unit,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have hd : |dot u (unit (y-X))| ≤ 1 :=
    (abs_real_inner_le_norm u (unit (y-X))).trans
      ((mul_le_mul hu hn (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
  apply ENNReal.ofReal_le_ofReal
  exact div_le_div_of_nonneg_right
    (by simpa using mul_le_mul_of_nonneg_left hd (show 0 ≤ density g y from integral_nonneg (hg y))) (sq_nonneg _)

private theorem near_lintegral_bound (g : Density) (F P M : ℝ)
    (hg : BoundedPhase g F) (hP : 4 ≤ P) (hM : mass g ≤ nn M)
    (hs : ∀ x p, g x p ≠ 0 → γ p ≤ 2*P) (X : E) :
    (∫⁻ y in {y : E | ‖y-X‖<P^(-2:ℤ)}, nn (density g y/‖y-X‖^2)) ≤
      nn ((((32*Real.pi/3)*(∫ z : E in Metric.ball 0 1, (‖z‖^2)⁻¹)))*F*P) := by
  have hi := lemma_3_7_field g F P M hg hP hM hs X
  have hdn : ∀ y, 0 ≤ density g y := fun y => integral_nonneg (hg.nonneg y)
  have hk (z : E) : ‖coulomb z‖=(‖z‖^2)⁻¹ := by
    by_cases hz : z=0
    · simp [hz,coulomb,HFM.coulomb]
    · have hnorm := norm_ne_zero_iff.mpr hz
      simp only [coulomb,HFM.coulomb,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg z) 3))]
      field_simp
  have he (y : E) : ‖fieldIntegrand g X y‖=density g y/‖y-X‖^2 := by
    rw [fieldIntegrand,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hdn y),hk,norm_sub_rev]
    rfl
  have hscalar : Integrable (fun y => density g y/‖y-X‖^2) := by
    simpa only [he] using hi.norm
  unfold nn
  rw [← ofReal_integral_eq_lintegral_ofReal hscalar.integrableOn
    (Filter.Eventually.of_forall (fun y => div_nonneg (hdn y) (sq_nonneg _)))]
  apply ENNReal.ofReal_le_ofReal
  simpa only [norm_sub_rev] using Lemma37Candidate.near_bound g F P hg hP hs X
end HFM.Static.Lemma37Assembly


namespace HFM.Static.Lemma37Assembly
private theorem middle_beta_kernel (X u : E) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    (∫⁻ y : E in {y | η ≤ ‖y-X‖ ∧ ‖y-X‖ < 1},
      nn ((‖y-X‖^3 * Real.sqrt (1-‖proj (unit (y-X)) u‖^2))⁻¹)) ≤
    nn (Real.log η⁻¹) *
      (∫⁻ n : Metric.sphere (0:E) 1,
        nn ((Real.sqrt (1-‖proj (n:E) u‖^2))⁻¹) ∂(volume : Measure E).toSphere) := by
  let f : Metric.sphere (0:E) 1 → ℝ≥0∞ := fun n =>
    nn ((Real.sqrt (1-‖proj (n:E) u‖^2))⁻¹)
  have hf : Measurable f := by unfold f nn proj dot; fun_prop
  have hC : MeasurableSet {y : E | η ≤ ‖y-X‖ ∧ ‖y-X‖ ≤ 1} :=
    ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).measurableSet).inter
      ((isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet)
  calc
    _ ≤ ∫⁻ y : E in {y | η ≤ ‖y-X‖ ∧ ‖y-X‖ ≤ 1},
        nn ((‖y-X‖^3 * Real.sqrt (1-‖proj (unit (y-X)) u‖^2))⁻¹) := by
      apply lintegral_mono_set
      intro y hy
      exact ⟨hy.1,hy.2.le⟩
    _ = ∫⁻ y : E in {y | η ≤ ‖y-X‖ ∧ ‖y-X‖ ≤ 1},
        nn (‖y-X‖⁻¹ ^ 3) * if h : y-X=0 then 0 else
          f ⟨unit (y-X), by
            simpa [Metric.mem_sphere,dist_zero_right,unit,norm_smul,
              norm_ne_zero_iff.mpr h]⟩ := by
      apply setLIntegral_congr_fun hC
      intro y hy
      have hr : 0<‖y-X‖ := hη.trans_le hy.1
      have hz : y-X ≠ 0 := norm_ne_zero_iff.mp hr.ne'
      simp only [dif_neg hz, f]
      unfold nn
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_inv, ← inv_pow]
    _ = _ := Lemma37Middle.closed_annulus_transport η hη hη1 f hf X
end HFM.Static.Lemma37Assembly


namespace HFM.Static.Lemma37Assembly
private theorem density_weighted_moment_le (g : Density) (hg : ∀ x p, 0 ≤ g x p)
    (X y : E) (w : ℝ) (hw : 0 ≤ w) :
    nn (density g y * w / ‖y-X‖^2) ≤
      (ρ (g y) * nn w) * nn ((‖y-X‖^2)⁻¹) := by
  have hd : 0 ≤ density g y := integral_nonneg (hg y)
  have hρ : nn (density g y) ≤ ρ (g y) := by
    by_cases hi : Integrable (g y)
    · exact (density_extended_bridge g y (hg y) hi).le
    · simp [density,HFM.density,integral_undef hi,nn]
  have he : nn (density g y * w / ‖y-X‖^2) =
      (nn (density g y) * nn w) * nn ((‖y-X‖^2)⁻¹) := by
    unfold nn
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (mul_nonneg hd hw), ENNReal.ofReal_mul hd]
  rw [he]
  exact mul_le_mul' (mul_le_mul' hρ le_rfl) le_rfl
end HFM.Static.Lemma37Assembly


namespace HFM.Static.Lemma37Assembly
private theorem common_angular_constant : ∃ K : ℝ, 0 < K ∧
    (volume : Measure E).toSphere Set.univ ≤ nn K ∧
    ∀ p : E, 2 ≤ γ p →
    (∫⁻ n : Metric.sphere (0:E) 1,
      nn ((Real.sqrt (1-‖proj (n:E) (v p)‖^2))⁻¹) ∂(volume : Measure E).toSphere) ≤
      nn (K * L (γ p)) := by
  obtain ⟨C,hC,hbound⟩ := Lemma37Middle.angular_beta_log
  let S := ((volume : Measure E).toSphere Set.univ).toReal
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  have hfin : (volume : Measure E).toSphere Set.univ ≠ ⊤ := measure_ne_top _ _
  have hC' : C ≤ C+S+1 := by linarith
  refine ⟨C+S+1, by positivity, ?_, ?_⟩
  · rw [show (volume : Measure E).toSphere Set.univ=nn S from
      (ENNReal.ofReal_toReal hfin).symm]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · intro p hp
    have hL : 0 ≤ L (γ p) := by
      unfold L HFM.logWeight
      exact add_nonneg (by norm_num) (Real.log_nonneg (by linarith))
    exact (hbound p hp).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hC' hL))
end HFM.Static.Lemma37Assembly


namespace HFM.Static.Lemma37Assembly
private theorem proj_unit_norm_le (n u : E) (hn : ‖n‖=1) : ‖proj n u‖≤‖u‖ := by
  have hh := norm_sub_sq_real u (dot u n • n)
  have hi : inner ℝ u (dot u n • n)=dot u n^2 := by
    simp [dot,real_inner_smul_right,pow_two]
  have hs : ‖dot u n • n‖^2=dot u n^2 := by
    simp [norm_smul,hn,Real.norm_eq_abs,sq_abs]
  rw [hi,hs] at hh
  dsimp [proj]
  nlinarith [sq_nonneg (dot u n),norm_nonneg (u-dot u n • n),norm_nonneg u]
private theorem beta_positive (u n : E) (hn : ‖n‖=1) (hu : ‖u‖<1) :
    0 < Real.sqrt (1-‖proj n u‖^2) := by
  apply Real.sqrt_pos.mpr
  have hp := (proj_unit_norm_le n u hn).trans_lt hu
  nlinarith [norm_nonneg (proj n u)]
private theorem velocity_norm_lt_one (p : E) : ‖v p‖<1 := by
  have hγ : 0 < γ p := by unfold γ HFM.gamma HFM.bracket; positivity
  have hs : γ p^2=1+‖p‖^2 := by
    unfold γ HFM.gamma HFM.bracket
    exact Real.sq_sqrt (by positivity)
  have hn : ‖p‖<γ p := by nlinarith [norm_nonneg p]
  have he : ‖v p‖=‖p‖/(γ p) := by
    simp [v,HFM.velocity,norm_smul,Real.norm_eq_abs,abs_of_pos hγ,div_eq_mul_inv,mul_comm]
  rw [he]
  exact (div_lt_one hγ).mpr hn
end HFM.Static.Lemma37Assembly


namespace HFM.Static.Lemma37Assembly
private theorem rescale_three_terms (R N B m a : ℝ) (d : ℝ≥0∞) (ha : 0 < a)
    (h : nn R ≤ nn N + nn B * d + nn m) :
    nn (R/a) ≤ nn (N/a) + nn (B/a) * d + nn (m/a) := by
  have he (x : ℝ) : nn (x/a) = nn x * nn (a⁻¹) := by
    unfold nn
    rw [div_eq_mul_inv, ENNReal.ofReal_mul' (inv_nonneg.mpr ha.le)]
  simp only [he]
  calc
    nn R * nn (a⁻¹) ≤ (nn N + nn B*d + nn m) * nn (a⁻¹) := mul_le_mul' h le_rfl
    _ = _ := by ring
end HFM.Static.Lemma37Assembly


namespace HFM.Static.Lemma37Assembly
private theorem norm_middle_coefficient (C K F P Q : ℝ)
    (hC : 0≤C) (hK : 0≤K) (hF : 0≤F) (hP : 4≤P) (hQ : P/2≤Q) :
    Real.sqrt (C*F*P^2*K*L P*L Q)/Q ≤
      (2*Real.sqrt (C*K))*Real.sqrt F*L P := by
  have hPp : 0<P := by linarith
  have hQp : 0<Q := by linarith
  have hLP : 0≤L P := by
    unfold L HFM.logWeight
    exact add_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hLQ : 0≤L Q := by
    unfold L HFM.logWeight
    exact add_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have he : Real.sqrt (C*F*P^2*K*L P*L Q)=
      P*Real.sqrt (C*K)*Real.sqrt F*Real.sqrt (L P)*Real.sqrt (L Q) := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    simp only [mul_pow, Real.sq_sqrt (mul_nonneg hC hK), Real.sq_sqrt hF,
      Real.sq_sqrt hLP, Real.sq_sqrt hLQ]
    ring
  rw [he]
  calc
    _ = (Real.sqrt (C*K)*Real.sqrt F*Real.sqrt (L P)) *
        (P/Q*Real.sqrt (L Q)) := by ring
    _ ≤ (Real.sqrt (C*K)*Real.sqrt F*Real.sqrt (L P)) *
        (2*Real.sqrt (L P)) :=
      mul_le_mul_of_nonneg_left (target_log_comparison P Q hP hQ) (by positivity)
    _ = (2*Real.sqrt (C*K))*Real.sqrt F*(Real.sqrt (L P))^2 := by ring
    _ = _ := by rw [Real.sq_sqrt hLP]
private theorem longitudinal_middle_coefficient (C K F P : ℝ)
    (hC : 0≤C) (hK : 0≤K) (hF : 0≤F) (hP : 0<P) (hL : 0≤L P) :
    Real.sqrt (C*F*P^2*K*L P)/P = Real.sqrt (C*K)*Real.sqrt (F*L P) := by
  have he : Real.sqrt (C*F*P^2*K*L P)=P*Real.sqrt (C*K)*Real.sqrt (F*L P) := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    simp only [mul_pow, Real.sq_sqrt (mul_nonneg hC hK), Real.sq_sqrt (mul_nonneg hF hL)]
    ring
  rw [he]
  field_simp
end HFM.Static.Lemma37Assembly


namespace HFM.Static.Lemma37Assembly
private theorem middle_kernel_constants : ∃ K : ℝ, 0 < K ∧
    ∀ (P : ℝ), 4 ≤ P → ∀ X : E,
    ((∫⁻ y : E in {y | P^(-2:ℤ) ≤ ‖y-X‖ ∧ ‖y-X‖ < 1},
      nn ((‖y-X‖^3)⁻¹)) ≤ nn (K*L P)) ∧
    (∀ p : E, P/2 ≤ γ p →
      (∫⁻ y : E in {y | P^(-2:ℤ) ≤ ‖y-X‖ ∧ ‖y-X‖ < 1},
        nn ((‖y-X‖^3 * Real.sqrt (1-‖proj (unit (y-X)) (v p)‖^2))⁻¹)) ≤
          nn (K*L P*L (γ p))) := by
  obtain ⟨K,hK,hS,hangular⟩ := common_angular_constant
  refine ⟨2*K,by positivity,?_⟩
  intro P hP X
  have hPp : 0<P := by linarith
  have hLP : 0≤L P := by
    unfold L HFM.logWeight
    exact add_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hη : 0<P^(-2:ℤ) := by positivity
  have he : P^(-2:ℤ)=(P^2)⁻¹ := by simp
  have hη1 : P^(-2:ℤ)≤1 := by
    rw [he,inv_eq_one_div]
    exact (div_le_one (sq_pos_of_pos hPp)).mpr (by nlinarith)
  have hlog : Real.log ((P^(-2:ℤ))⁻¹) ≤ 2*L P := by
    rw [he, inv_inv, Real.log_pow]
    unfold L HFM.logWeight
    norm_num
  constructor
  · have hi := middle_beta_kernel X (0:E) (P^(-2:ℤ)) hη hη1
    simp only [proj, dot, inner_zero_left, zero_smul, sub_zero, norm_zero,
      zero_pow (by norm_num : (2:ℕ) ≠ 0), sub_zero, Real.sqrt_one,
      mul_one, inv_one, nn, ENNReal.ofReal_one, lintegral_one] at hi
    have hh := hi.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hlog) hS)
    have hc : nn (2*L P)*nn K=nn ((2*K)*L P) := by
      unfold nn
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    exact hh.trans_eq hc
  · intro p hp
    have hQ : 2≤γ p := by linarith
    have hLQ : 0≤L (γ p) := by
      unfold L HFM.logWeight
      exact add_nonneg (by norm_num) (Real.log_nonneg (by linarith))
    have hi := middle_beta_kernel X (v p) (P^(-2:ℤ)) hη hη1
    have hh := hi.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hlog) (hangular p hQ))
    have hc : nn (2*L P)*nn (K*L (γ p))=nn ((2*K)*L P*L (γ p)) := by
      unfold nn
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    exact hh.trans_eq hc
end HFM.Static.Lemma37Assembly


namespace HFM.Static.Lemma37Assembly
private theorem root_product_ofReal (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (d : ℝ≥0∞) :
    (nn a)^(1/2:ℝ) * (d*nn b)^(1/2:ℝ) =
      nn (Real.sqrt (a*b)) * d^(1/2:ℝ) := by
  calc
    _ = (nn a*(d*nn b))^(1/2:ℝ) :=
      (ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ)≤1/2)).symm
    _ = ((nn a*nn b)*d)^(1/2:ℝ) := by congr 1; ring
    _ = (nn (a*b))^(1/2:ℝ) * d^(1/2:ℝ) := by
      rw [show nn a*nn b=nn (a*b) by unfold nn; rw [ENNReal.ofReal_mul ha]]
      exact ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    _ = _ := by
      unfold nn
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg ha hb) (by norm_num),
        ← Real.sqrt_eq_rpow]
end HFM.Static.Lemma37Assembly


namespace HFM.Static.Lemma37Assembly
private theorem middle_results : ∃ C K : ℝ, 0<C ∧ 0<K ∧
    ∀ (g : Density) (F P M : ℝ), BoundedPhase g F → 4≤P → mass g≤nn M →
    (∀ x p, g x p ≠ 0 → γ p≤2*P) →
    (∀ X u, ‖u‖<1 →
      (∫⁻ y in {y : E | P^(-2:ℤ)≤‖y-X‖ ∧ ‖y-X‖<1},
        (ρ (g y)*nn |dot u (unit (y-X))|)*nn ((‖y-X‖^2)⁻¹)) ≤
      nn (Real.sqrt (C*F*P^2*K*L P)) * D g X u^(1/2:ℝ)) ∧
    (∀ X p, P/2≤γ p →
      (∫⁻ y in {y : E | P^(-2:ℤ)≤‖y-X‖ ∧ ‖y-X‖<1},
        ρ (g y)*nn ((‖y-X‖^2)⁻¹)) ≤
      nn (Real.sqrt (C*F*P^2*K*L P*L (γ p))) * D g X (v p)^(1/2:ℝ)) := by
  obtain ⟨C,hC,hpacking⟩ := compact_packing_ae
  obtain ⟨K,hK,hkernel⟩ := middle_kernel_constants
  refine ⟨C,K,hC,hK,?_⟩
  intro g F P M hg hP hm hs
  have hP0 : 0≤P := by linarith
  have hF : 0≤F := (hg.nonneg 0 0).trans (hg.bound 0 0)
  have hLP : 0≤L P := by
    unfold L HFM.logWeight
    exact add_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hη : 0<P^(-2:ℤ) := by positivity
  have hA : nn C*nn F*nn (P^2)=nn (C*F*P^2) := by
    unfold nn
    rw [ENNReal.ofReal_mul (mul_nonneg hC.le hF), ENNReal.ofReal_mul hC.le]
  constructor
  · intro X u hu
    have hpa := hpacking g F P M hg hP0 hm hs X u hu
    have hp : ∀ᵐ y, (ρ (g y)*nn |dot u (unit (y-X))|)^2 * nn (1:ℝ) ≤
        nn (C*F*P^2)*V (g y) (unit (y-X)) (proj (unit (y-X)) u) := by
      filter_upwards [hpa] with y hy
      simpa only [show nn (1:ℝ)=1 by norm_num [nn], mul_one, hA] using hy.2
    have hi := middle_integral_bound g F hg
      (fun y => ρ (g y)*nn |dot u (unit (y-X))|) X u (P^(-2:ℤ)) hη
      (fun _ => 1) measurable_const (by intros; norm_num) (nn (C*F*P^2)) hp
    simp only [mul_one] at hi
    have hh := hi.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
      (mul_le_mul' le_rfl (hkernel P hP X).1) (by norm_num : (0:ℝ)≤1/2)))
    rw [root_product_ofReal _ _ (by positivity) (by positivity)] at hh
    convert hh using 1 <;> congr 3 <;> ring
  · intro X p hp
    have hv := velocity_norm_lt_one p
    have hpa := hpacking g F P M hg hP0 hm hs X (v p) hv
    have hβm : Measurable (fun y : E => Real.sqrt (1-‖proj (unit (y-X)) (v p)‖^2)) := by
      unfold proj unit dot
      fun_prop
    have hβ (y : E) (hy : P^(-2:ℤ)≤‖y-X‖) (_ : ‖y-X‖<1) :
        0<Real.sqrt (1-‖proj (unit (y-X)) (v p)‖^2) := by
      have hr : 0<‖y-X‖ := hη.trans_le hy
      apply beta_positive (v p) (unit (y-X)) _ hv
      simp [unit,norm_smul,inv_mul_cancel₀ hr.ne']
    have hpa' : ∀ᵐ y, ρ (g y)^2 *
        nn (Real.sqrt (1-‖proj (unit (y-X)) (v p)‖^2)) ≤
        nn (C*F*P^2)*V (g y) (unit (y-X)) (proj (unit (y-X)) (v p)) := by
      filter_upwards [hpa] with y hy
      simpa only [hA] using hy.1
    have hi := middle_integral_bound g F hg (fun y => ρ (g y)) X (v p)
      (P^(-2:ℤ)) hη _ hβm hβ (nn (C*F*P^2)) hpa'
    have hh := hi.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
      (mul_le_mul' le_rfl ((hkernel P hP X).2 p hp)) (by norm_num : (0:ℝ)≤1/2)))
    have hLQ : 0≤L (γ p) := by
      unfold L HFM.logWeight
      exact add_nonneg (by norm_num) (Real.log_nonneg (by linarith))
    rw [root_product_ofReal _ _ (by positivity) (by positivity)] at hh
    convert hh using 1 <;> congr 3 <;> ring
end HFM.Static.Lemma37Assembly


namespace HFM.Static.Lemma37Assembly
private theorem total_results : ∃ N C K : ℝ, 0≤N ∧ 0<C ∧ 0<K ∧
    ∀ (g : Density) (F P M : ℝ), BoundedPhase g F → 4≤P → mass g≤nn M →
    (∀ x p, g x p ≠ 0 → γ p≤2*P) →
    (∀ X u, ‖u‖<1 → nn |dot u (field g X)| ≤
      nn (N*F*P) + nn (Real.sqrt (C*F*P^2*K*L P)) * D g X u^(1/2:ℝ) + nn M) ∧
    (∀ X p, P/2≤γ p → nn ‖field g X‖ ≤
      nn (N*F*P) + nn (Real.sqrt (C*F*P^2*K*L P*L (γ p))) * D g X (v p)^(1/2:ℝ) + nn M) := by
  obtain ⟨C,K,hC,hK,hmid⟩ := middle_results
  let N := (32*Real.pi/3)*(∫ z : E in Metric.ball 0 1, (‖z‖^2)⁻¹)
  have hN : 0≤N := by
    dsimp [N]
    apply mul_nonneg (by positivity)
    exact integral_nonneg (fun z => by positivity)
  refine ⟨N,C,K,hN,hC,hK,?_⟩
  intro g F P M hg hP hm hs
  have hη1 : P^(-2:ℤ)≤1 := by
    rw [show P^(-2:ℤ)=(P^2)⁻¹ by simp, inv_eq_one_div]
    exact (div_le_one (sq_pos_of_pos (show 0<P by linarith))).mpr (by nlinarith)
  have hmiddles := hmid g F P M hg hP hm hs
  constructor
  · intro X u hu
    let T := fun y => nn (density g y*|dot u (unit (y-X))|/‖y-X‖^2)
    have hn : (∫⁻ y in {y : E | ‖y-X‖<P^(-2:ℤ)}, T y) ≤ nn (N*F*P) := by
      calc
        _ ≤ ∫⁻ y in {y : E | ‖y-X‖<P^(-2:ℤ)}, nn (density g y/‖y-X‖^2) :=
          lintegral_mono (fun y => directional_integrand_le g hg.nonneg X u y hu.le)
        _ ≤ _ := near_lintegral_bound g F P M hg hP hm hs X
    have hm' : (∫⁻ y in {y : E | P^(-2:ℤ)≤‖y-X‖ ∧ ‖y-X‖<1}, T y) ≤
        nn (Real.sqrt (C*F*P^2*K*L P))*D g X u^(1/2:ℝ) := by
      calc
        _ ≤ ∫⁻ y in {y : E | P^(-2:ℤ)≤‖y-X‖ ∧ ‖y-X‖<1},
            (ρ (g y)*nn |dot u (unit (y-X))|)*nn ((‖y-X‖^2)⁻¹) :=
          lintegral_mono (fun y => density_weighted_moment_le g hg.nonneg X y _ (abs_nonneg _))
        _ ≤ _ := hmiddles.1 X u hu
    have hf : (∫⁻ y in {y : E | 1≤‖y-X‖}, T y) ≤ nn M := by
      calc
        _ ≤ ∫⁻ y in {y : E | 1≤‖y-X‖}, nn (density g y/‖y-X‖^2) :=
          lintegral_mono (fun y => directional_integrand_le g hg.nonneg X u y hu.le)
        _ ≤ _ := Lemma37Candidate.far_mass_bound g F M hg hm X
    exact (Lemma37Field.field_dot_positive_bound g F P M hg hP hm hs X u).trans
      ((Lemma37Split.near_middle_far T X (P^(-2:ℤ)) hη1).le.trans
        (add_le_add (add_le_add hn hm') hf))
  · intro X p hp
    let T := fun y => nn (density g y/‖y-X‖^2)
    have hn : (∫⁻ y in {y : E | ‖y-X‖<P^(-2:ℤ)}, T y) ≤ nn (N*F*P) :=
      near_lintegral_bound g F P M hg hP hm hs X
    have hm' : (∫⁻ y in {y : E | P^(-2:ℤ)≤‖y-X‖ ∧ ‖y-X‖<1}, T y) ≤
        nn (Real.sqrt (C*F*P^2*K*L P*L (γ p)))*D g X (v p)^(1/2:ℝ) := by
      calc
        _ ≤ ∫⁻ y in {y : E | P^(-2:ℤ)≤‖y-X‖ ∧ ‖y-X‖<1},
            ρ (g y)*nn ((‖y-X‖^2)⁻¹) := by
          apply lintegral_mono
          intro y
          simpa only [mul_one,show nn (1:ℝ)=1 by norm_num [nn]] using
            density_weighted_moment_le g hg.nonneg X y 1 (by norm_num)
        _ ≤ _ := hmiddles.2 X p hp
    have hf : (∫⁻ y in {y : E | 1≤‖y-X‖}, T y) ≤ nn M :=
      Lemma37Candidate.far_mass_bound g F M hg hm X
    exact (Lemma37Candidate.field_norm_positive_bound g F P M hg hP hm hs X).trans
      ((Lemma37Split.near_middle_far T X (P^(-2:ℤ)) hη1).le.trans
        (add_le_add (add_le_add hn hm') hf))
end HFM.Static.Lemma37Assembly


namespace HFM.Static.Lemma37Assembly
private theorem lemma_3_7_complete : ∃ C : ℝ, 0 < C ∧ ∀ (g : Density) (F P M : ℝ),
    BoundedPhase g F → 4 ≤ P → 0 ≤ M → mass g ≤ nn M →
    (∀ x p, g x p ≠ 0 → γ p ≤ 2 * P) →
    (∀ X u, ‖u‖ < 1 →
      nn (|dot u (field g X)| / P) ≤ nn (C * F) +
        nn C * (nn (F * L P) * D g X u) ^ (1 / 2 : ℝ) + nn (M / P)) ∧
    (∀ X pstar, P / 2 ≤ γ pstar →
      nn (‖field g X‖ / γ pstar) ≤ nn (C * F) +
        nn (C * Real.sqrt F * L P) * D g X (v pstar) ^ (1 / 2 : ℝ) + nn (2 * M / P)) := by
  obtain ⟨N,A,K,hN,hA,hK,hbound⟩ := total_results
  let C := 2*N+2*Real.sqrt (A*K)+1
  have hroot : 0≤Real.sqrt (A*K) := Real.sqrt_nonneg _
  have hC : 0<C := by dsimp [C]; positivity
  have hCN : N≤C := by dsimp [C]; linarith
  have hCN2 : 2*N≤C := by dsimp [C]; linarith
  have hCR : Real.sqrt (A*K)≤C := by dsimp [C]; linarith
  have hCR2 : 2*Real.sqrt (A*K)≤C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro g F P M hg hP hM hm hs
  have hPp : 0<P := by linarith
  have hF : 0≤F := (hg.nonneg 0 0).trans (hg.bound 0 0)
  have hLP : 0≤L P := by
    unfold L HFM.logWeight
    exact add_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hb := hbound g F P M hg hP hm hs
  constructor
  · intro X u hu
    have hi := rescale_three_terms _ _ _ _ P (D g X u^(1/2:ℝ)) hPp (hb.1 X u hu)
    have hn : N*F*P/P≤C*F := by
      rw [mul_div_cancel_right₀ _ hPp.ne']
      exact mul_le_mul_of_nonneg_right hCN hF
    have hc := longitudinal_middle_coefficient A K F P hA.le hK.le hF hPp hLP
    have hcoeff : nn (Real.sqrt (A*F*P^2*K*L P)/P)*D g X u^(1/2:ℝ) ≤
        nn C*(nn (F*L P)*D g X u)^(1/2:ℝ) := by
      rw [hc, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      have hsq : (nn (F*L P))^(1/2:ℝ)=nn (Real.sqrt (F*L P)) := by
        unfold nn
        rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hF hLP) (by norm_num), ← Real.sqrt_eq_rpow]
      rw [hsq,show nn (Real.sqrt (A*K)*Real.sqrt (F*L P))=
        nn (Real.sqrt (A*K))*nn (Real.sqrt (F*L P)) by
          unfold nn; rw [ENNReal.ofReal_mul hroot]]
      have hh : nn (Real.sqrt (A*K))*nn (Real.sqrt (F*L P)) ≤
          nn C*nn (Real.sqrt (F*L P)) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hCR) le_rfl
      calc
        _ ≤ (nn C*nn (Real.sqrt (F*L P)))*D g X u^(1/2:ℝ) := mul_le_mul' hh le_rfl
        _ = _ := by ring
    exact hi.trans (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hn) hcoeff) le_rfl)
  · intro X p hp
    have hQp : 0<γ p := by linarith
    have hi := rescale_three_terms _ _ _ _ (γ p) (D g X (v p)^(1/2:ℝ)) hQp (hb.2 X p hp)
    have hn : N*F*P/(γ p)≤C*F := by
      apply (div_le_iff₀ hQp).mpr
      have h1 := mul_le_mul_of_nonneg_left hp (mul_nonneg hN hF)
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCN2 hF) hQp.le
      nlinarith
    have hc := (norm_middle_coefficient A K F P (γ p) hA.le hK.le hF hP hp).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCR2 (Real.sqrt_nonneg F)) hLP)
    have hm' : M/(γ p)≤2*M/P := by
      apply (div_le_div_iff₀ hQp hPp).mpr
      nlinarith [mul_le_mul_of_nonneg_left hp hM]
    exact hi.trans (add_le_add
      (add_le_add (ENNReal.ofReal_le_ofReal hn)
        (mul_le_mul' (ENNReal.ofReal_le_ofReal hc) le_rfl))
      (ENNReal.ofReal_le_ofReal hm'))
end HFM.Static.Lemma37Assembly

end

namespace HFM.Static
/-- Lemma 3.7 (3.29)–(3.30), distinct source cutoff P and target energy gamma(pstar). -/
theorem lemma_3_7 : ∃ C : ℝ, 0 < C ∧ ∀ (g : Density) (F P M : ℝ),
    BoundedPhase g F → 4 ≤ P → 0 ≤ M → mass g ≤ nn M →
    (∀ x p, g x p ≠ 0 → γ p ≤ 2 * P) →
    (∀ X u, ‖u‖ < 1 →
      nn (|dot u (field g X)| / P) ≤ nn (C * F) +
        nn C * (nn (F * L P) * D g X u) ^ (1 / 2 : ℝ) + nn (M / P)) ∧
    (∀ X pstar, P / 2 ≤ γ pstar →
      nn (‖field g X‖ / γ pstar) ≤ nn (C * F) +
        nn (C * Real.sqrt F * L P) * D g X (v pstar) ^ (1 / 2 : ℝ) + nn (2 * M / P))  := by
  exact Lemma37Assembly.lemma_3_7_complete

#print axioms lemma_3_7
end HFM.Static

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Static.SensitiveShell
theorem shell_moments_integrable(g : E → ℝ) (F R : ℝ)
    (hg : BoundedMomentum g F) (hR : 1 ≤ R)
    (hsupp : ∀ p, g p ≠ 0 → R ≤ γ p ∧ γ p ≤ 2 * R) :
    0 ≤ F ∧ Integrable g ∧ Integrable (fun p : E => γ p * g p) ∧
      ρ g < ⊤ ∧ e g < ⊤ := by
  have hF : 0 ≤ F := (hg.nonneg 0).trans (hg.bound 0)
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  have hnorm (p : E) : ‖p‖ ≤ γ p := by
    unfold γ HFM.gamma HFM.bracket
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖p‖])
  have hB (p : E) (hp : g p ≠ 0) : p ∈ Metric.closedBall (0 : E) (2*R) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hnorm p).trans (hsupp p hp).2
  have hconst (C : ℝ) : Integrable ((Metric.closedBall (0 : E) (2*R)).indicator (fun _ : E => C)) :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  have hi : Integrable g := by
    apply (hconst F).mono' hg.measurable.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro p
    by_cases hp : g p = 0
    · by_cases hb : p ∈ Metric.closedBall (0 : E) (2*R)
      · simp only [hp, norm_zero, Set.indicator_of_mem hb]
        exact hF
      · simp [hp, hb]
    · rw [Set.indicator_of_mem (hB p hp), Real.norm_eq_abs, abs_of_nonneg (hg.nonneg p)]
      exact hg.bound p
  have he : Integrable (fun p : E => γ p * g p) := by
    apply (hconst (2*R*F)).mono' ?_ ?_
    · exact ((by unfold γ HFM.gamma HFM.bracket; fun_prop : Measurable γ).aemeasurable.mul hg.measurable).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro p
      by_cases hp : g p = 0
      · by_cases hb : p ∈ Metric.closedBall (0 : E) (2*R)
        · simp only [hp, mul_zero, norm_zero, Set.indicator_of_mem hb]
          positivity
        · simp [hp, hb]
      · rw [Set.indicator_of_mem (hB p hp), Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (show 0 ≤ γ p from Real.sqrt_nonneg _) (hg.nonneg p))]
        exact mul_le_mul (hsupp p hp).2 (hg.bound p) (hg.nonneg p) (by positivity)
  refine ⟨hF, hi, he, ?_, ?_⟩
  · change (∫⁻ p : E, nn (1 * g p)) < ⊤
    simpa only [nn, one_mul] using
      (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
        (Filter.Eventually.of_forall hg.nonneg)).mpr hi |>.lt_top
  · exact ((lintegral_ofReal_ne_top_iff_integrable he.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => mul_nonneg (show 0 ≤ γ p from Real.sqrt_nonneg _) (hg.nonneg p)))).mpr he).lt_top
  
theorem shell_moments_bounds(g : E → ℝ) (F R : ℝ)
    (hg : BoundedMomentum g F) (hR : 1 ≤ R)
    (hsupp : ∀ p, g p ≠ 0 → R ≤ γ p ∧ γ p ≤ 2 * R) :
    e g ≤ nn (2 * R) * ρ g ∧
      (∀ n : E, ‖n‖ = 1 → J g n ≤ ρ g ∧ J g n < ⊤) ∧
      (∫⁻ p : E, nn (g p / γ p)) ≤ nn ((R ^ 2)⁻¹) * e g := by
  have hi := shell_moments_integrable g F R hg hR hsupp
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hgam (p : E) : 0 < γ p := by
    unfold γ HFM.gamma HFM.bracket
    exact Real.sqrt_pos.mpr (by positivity)
  have hv (p : E) : ‖v p‖ ≤ 1 := by
    have hn : ‖p‖ ≤ γ p := by
      unfold γ HFM.gamma HFM.bracket
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖p‖])
    rw [v, HFM.velocity, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hgam p).le)]
    exact (inv_mul_le_one₀ (hgam p)).mpr hn
  have hrho : ρ g = ∫⁻ p : E, nn (g p) := by simp only [ρ, mom, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hrho]
    change (∫⁻ p : E, nn (γ p * g p)) ≤ nn (2*R) * ∫⁻ p : E, nn (g p)
    rw [← lintegral_const_mul' (nn (2*R)) _ (show nn (2*R) ≠ ⊤ from ENNReal.ofReal_ne_top)]
    apply lintegral_mono
    intro p
    dsimp only [nn]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*R)]
    apply ENNReal.ofReal_le_ofReal
    by_cases hp : g p = 0
    · simp [hp]
    · exact mul_le_mul_of_nonneg_right (hsupp p hp).2 (hg.nonneg p)
  · intro n hn
    have hJ : J g n ≤ ρ g := by
      rw [hrho]
      apply lintegral_mono
      intro p
      apply ENNReal.ofReal_le_ofReal
      have hd : |dot (v p) n| ≤ 1 := by
        calc
          _ ≤ ‖v p‖ * ‖n‖ := abs_real_inner_le_norm _ _
          _ ≤ 1 := by simpa only [hn, mul_one] using hv p
      exact mul_le_of_le_one_left (hg.nonneg p) hd
    exact ⟨hJ, hJ.trans_lt hi.2.2.2.1⟩
  · change (∫⁻ p : E, nn (g p / γ p)) ≤ nn ((R^2)⁻¹) * ∫⁻ p : E, nn (γ p * g p)
    rw [← lintegral_const_mul' (nn ((R^2)⁻¹)) _ (show nn ((R^2)⁻¹) ≠ ⊤ from ENNReal.ofReal_ne_top)]
    apply lintegral_mono
    intro p
    dsimp only [nn]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (R^2)⁻¹)]
    apply ENNReal.ofReal_le_ofReal
    by_cases hp : g p = 0
    · simp [hp]
    · have hsq : R^2 ≤ γ p ^ 2 := by nlinarith [(hsupp p hp).1]
      apply (div_le_iff₀ (hgam p)).mpr
      have hh : 1 ≤ (R^2)⁻¹ * γ p ^ 2 := (one_le_inv_mul₀ (sq_pos_of_pos hR0)).mpr hsq
      nlinarith [mul_nonneg (hg.nonneg p) (sub_nonneg.mpr hh)]
  
/-- Sensitive density bound after cancelling the finite shell mass. -/
theorem sensitive_density_square : ∃ C : ℝ, 0 < C ∧
    ∀ (g : E → ℝ) (F P : ℝ) (n u : E),
    BoundedMomentum g F → 1 ≤ P → ‖n‖ = 1 → dot u n = 0 → ‖u‖ < 1 →
    (∀ p, g p ≠ 0 → P ≤ γ p ∧ γ p ≤ 2 * P) →
    ρ g ^ 2 * nn (Real.sqrt (1 - ‖u‖ ^ 2)) ≤
      nn C * nn F * nn (P ^ 2) * V g n u := by
  obtain ⟨C,hC,hpack⟩ := lemma_3_1
  refine ⟨4*C, by positivity, ?_⟩
  intro g F P n u hg hP hn hun hu hsupp
  have hi := shell_moments_integrable g F P hg hP hsupp
  have hm := shell_moments_bounds g F P hg hP hsupp
  have hb := (hpack g F n u hg hi.2.2.2.2 hn hun hu).2.1
  by_cases hr : ρ g = 0
  · simp [hr]
  let D := nn C * nn F * nn (2*P)^2 * V g n u
  have hs : ρ g^2 * (ρ g^2 * nn (Real.sqrt (1-‖u‖^2))) ≤ ρ g^2 * D := by
    calc
      _ = ρ g^4 * nn (Real.sqrt (1-‖u‖^2)) := by ring
      _ ≤ nn C * nn F * e g^2 * V g n u := hb
      _ ≤ nn C * nn F * (nn (2*P)*ρ g)^2 * V g n u :=
        mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hm.1 2)) le_rfl
      _ = _ := by dsimp [D]; ring
  have hc : ρ g^2 * nn (Real.sqrt (1-‖u‖^2)) ≤ D :=
    (ENNReal.mul_le_mul_iff_right (pow_ne_zero 2 hr)
      (ENNReal.pow_ne_top hi.2.2.2.1.ne)).mp hs
  have hcoef : nn C * nn (2*P)^2 = nn (4*C) * nn (P^2) := by
    have hp : 0 ≤ P := le_trans zero_le_one hP
    change ENNReal.ofReal C * ENNReal.ofReal (2*P)^2 =
      ENNReal.ofReal (4*C) * ENNReal.ofReal (P^2)
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hC.le,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  calc
    _ ≤ D := hc
    _ = _ := by dsimp [D]; calc
      _ = (nn C * nn (2*P)^2) * nn F * V g n u := by ring
      _ = _ := by rw [hcoef]; ring
theorem weighted_lintegral_cauchy_schwarz(w : E → ℝ) (hw : AEMeasurable w volume)
    (hwpos : ∀ q, 0 < w q) (g : E → ℝ) (A : E → ℝ≥0∞)
    (hg : AEMeasurable g volume) (hg_nonneg : ∀ q, 0 ≤ g q)
    (hA : AEMeasurable A volume) :
    (∫⁻ q, nn (g q) * A q) ^ 2 ≤
      (∫⁻ q, nn (g q / w q)) * (∫⁻ q, nn (w q * g q) * (A q) ^ 2) := by
  let f (q : E) : ℝ≥0∞ := nn (g q / w q) ^ (1 / (2 : ℝ))
  let k (q : E) : ℝ≥0∞ := nn (w q * g q) ^ (1 / (2 : ℝ)) * A q
  have hf : AEMeasurable f volume :=
    ((hg.div hw).ennreal_ofReal).pow_const _
  have hk : AEMeasurable k volume :=
    (((hw.mul hg).ennreal_ofReal).pow_const _).mul hA
  have hsquare (a : ℝ≥0∞) : (a ^ (1 / (2 : ℝ))) ^ 2 = a := by
    simpa [one_div] using ENNReal.rpow_inv_natCast_pow (n := 2) (by decide) a
  have hprod (q : E) : nn (g q / w q) * nn (w q * g q) = (nn (g q)) ^ 2 := by
    unfold nn
    rw [← ENNReal.ofReal_mul (div_nonneg (hg_nonneg q) (hwpos q).le),
      ← ENNReal.ofReal_pow (hg_nonneg q)]
    congr 1
    field_simp [(hwpos q).ne']
  have hfactor (q : E) : f q * nn (w q * g q) ^ (1 / (2 : ℝ)) = nn (g q) := by
    dsimp [f]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),hprod]
    simpa [one_div] using ENNReal.pow_rpow_inv_natCast (n := 2) (by decide) (nn (g q))
  have hf2 (q : E) : f q ^ (2 : ℝ) = nn (g q / w q) := by
    rw [ENNReal.rpow_two]
    exact hsquare _
  have hk2 (q : E) : k q ^ (2 : ℝ) = nn (w q * g q) * (A q)^2 := by
    rw [ENNReal.rpow_two]
    dsimp [k]
    rw [mul_pow,hsquare]
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq volume
    (Real.HolderConjugate.two_two) hf hk
  have hm : (f*k) = (fun q => nn (g q) * A q) := by
    funext q
    change f q * (nn (w q * g q) ^ (1 / (2 : ℝ)) * A q) = _
    rw [← mul_assoc,hfactor]
  rw [hm] at hh
  simp_rw [hf2,hk2] at hh
  have hh2 := pow_le_pow_left' hh 2
  simpa only [mul_pow,hsquare] using hh2
theorem projected_velocity_geometry(n q : E) (hn : ‖n‖ = 1) :
    let u := proj n (v q)
    dot u n = 0 ∧
      ‖u‖ < 1 ∧
      ‖u‖ ≤ 1 ∧
      |dot (v q) n| ≤ Real.sqrt (1 - ‖u‖ ^ 2) ∧
      0 ≤ |dot (v q) n| ∧
      |dot (v q) n| ≤ 1 := by
  have hg : 0 < γ q := Real.sqrt_pos.2 (by positivity)
  have hqg : ‖q‖ < γ q := (Real.lt_sqrt (norm_nonneg q)).2 (by nlinarith [sq_nonneg ‖q‖])
  have hspeed : ‖v q‖ < 1 := by
    rw [v, HFM.velocity, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hg), inv_mul_eq_div]
    exact (div_lt_one hg).2 hqg
  have hperp : dot (proj n (v q)) n = 0 := by
    simp only [proj, dot, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
    ring
  have hpyth : ‖proj n (v q)‖ ^ 2 + (dot (v q) n) ^ 2 = ‖v q‖ ^ 2 := by
    rw [proj, norm_sub_sq_real]
    simp only [real_inner_smul_right, norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs]
    unfold dot
    ring
  have hu : ‖proj n (v q)‖ < 1 := by
    nlinarith [norm_nonneg (v q), norm_nonneg (proj n (v q)), sq_nonneg (dot (v q) n)]
  have hgap : 0 ≤ 1 - ‖proj n (v q)‖ ^ 2 := by
    nlinarith [norm_nonneg (proj n (v q))]
  have hlong : |dot (v q) n| ≤ Real.sqrt (1 - ‖proj n (v q)‖ ^ 2) := by
    apply (Real.le_sqrt (abs_nonneg _) hgap).2
    rw [sq_abs]
    nlinarith [norm_nonneg (v q)]
  have hlong1 : |dot (v q) n| ≤ 1 := by
    apply abs_le_one_iff_mul_self_le_one.2
    nlinarith [norm_nonneg (v q), sq_nonneg ‖proj n (v q)‖]
  exact ⟨hperp, hu, hu.le, hlong, abs_nonneg _, hlong1⟩
  
theorem sensitive_gap_identity (n q : E) (hn : ‖n‖ = 1) :
    Real.sqrt (1 - ‖proj n (v q)‖ ^ 2) =
      Real.sqrt ((γ q ^ 2)⁻¹ + |dot (v q) n| ^ 2) := by
  have hg : 0 < γ q := Real.sqrt_pos.2 (by positivity)
  have hgsq : γ q ^ 2 = 1 + ‖q‖ ^ 2 := by
    exact Real.sq_sqrt (by positivity)
  have hv : ‖v q‖ ^ 2 = (γ q ^ 2)⁻¹ * ‖q‖ ^ 2 := by
    rw [v, HFM.velocity, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
  have hpyth : ‖proj n (v q)‖ ^ 2 + (dot (v q) n) ^ 2 = ‖v q‖ ^ 2 := by
    rw [proj, norm_sub_sq_real]
    simp only [real_inner_smul_right, norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs]
    unfold dot
    ring
  have hinv : (γ q ^ 2)⁻¹ * (γ q ^ 2) = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hg.ne')
  congr 1
  rw [sq_abs]
  have hinvsum : (γ q^2)⁻¹ + (γ q^2)⁻¹*‖q‖^2 = 1 := by
    calc
      _ = (γ q^2)⁻¹*(1+‖q‖^2) := by ring
      _ = (γ q^2)⁻¹*(γ q^2) := by rw [hgsq]
      _ = 1 := hinv
  linarith

theorem pairShell_variance_lintegral_identity(g₁ g₂ : E → ℝ) (F₁ F₂ : ℝ) (n : E)
    (hg₁ : BoundedMomentum g₁ F₁) (hg₂ : BoundedMomentum g₂ F₂) :
    (∫⁻ q, nn (γ q * g₂ q) * V g₁ n (proj n (v q))) =
      pairShell g₁ g₂ n := by
  have hγ : Continuous γ := by unfold γ HFM.gamma HFM.bracket; fun_prop
  have hγpos (p : E) : 0 < γ p := by unfold γ HFM.gamma HFM.bracket; positivity
  have hv : Continuous v := by
    unfold v HFM.velocity
    exact (hγ.inv₀ (fun p => (hγpos p).ne')).smul continuous_id
  have hproj : Continuous (proj n) := by unfold proj dot; fun_prop
  have hsub (a b : E) : proj n (a-b) = proj n a-proj n b := by
    simp only [proj,dot,inner_sub_left,sub_smul]
    module
  let f (p q : E) : ℝ≥0∞ :=
    nn (γ p * γ q * g₁ p * g₂ q * ‖proj n (v p-v q)‖^2)
  have hk : Continuous (fun z : E × E => ‖proj n (v z.1-v z.2)‖^2) :=
    (hproj.comp ((hv.comp continuous_fst).sub (hv.comp continuous_snd))).norm.pow 2
  have hm : AEMeasurable (Function.uncurry f) (volume.prod volume) := by
    exact (((((hγ.comp continuous_fst).aemeasurable.mul
      (hγ.comp continuous_snd).aemeasurable).mul hg₁.measurable.comp_fst).mul
      hg₂.measurable.comp_snd).mul hk.aemeasurable).ennreal_ofReal
  have hout (q : E) : nn (γ q * g₂ q) * V g₁ n (proj n (v q)) = ∫⁻ p, f p q := by
    unfold V mom
    rw [← lintegral_const_mul' _ _ (by exact ENNReal.ofReal_ne_top)]
    apply lintegral_congr_ae
    exact ae_of_all _ fun p => by
      change ENNReal.ofReal (γ q*g₂ q) * ENNReal.ofReal
        (γ p*‖proj n (v p)-proj n (v q)‖^2*g₁ p) = ENNReal.ofReal _
      rw [← ENNReal.ofReal_mul (mul_nonneg (hγpos q).le (hg₂.nonneg q))]
      congr 1
      rw [hsub]
      ring
  calc
    _ = ∫⁻ q, ∫⁻ p, f p q := lintegral_congr_ae (ae_of_all _ hout)
    _ = ∫⁻ p, ∫⁻ q, f p q := (lintegral_lintegral_swap hm).symm
    _ = pairShell g₁ g₂ n := rfl
/-- Local density pairing, with the exact positive angular denominator. -/
theorem local_density_pair : ∃ C : ℝ, 0 < C ∧
    ∀ (g₁ g₂ : E → ℝ) (F P : ℝ) (n : E),
    BoundedMomentum g₁ F → BoundedMomentum g₂ F → 1 ≤ P → ‖n‖ = 1 →
    (∀ p, g₁ p ≠ 0 → P ≤ γ p ∧ γ p ≤ 2 * P) →
    (ρ g₁ * ρ g₂)^2 ≤
      nn C * nn F * nn (P^2) * pairShell g₁ g₂ n *
        (∫⁻ q, nn (g₂ q / (γ q * Real.sqrt ((γ q ^ 2)⁻¹ + |dot (v q) n| ^ 2)))) := by
  obtain ⟨C,hC,hbound⟩ := sensitive_density_square
  refine ⟨C,hC,?_⟩
  intro g₁ g₂ F P n hg₁ hg₂ hP hn hs₁
  let b (q : E) : ℝ := Real.sqrt (1-‖proj n (v q)‖^2)
  let w (q : E) : ℝ := γ q*b q
  let K : ℝ≥0∞ := nn C * nn F * nn (P^2)
  have hγ : Continuous γ := by unfold γ HFM.gamma HFM.bracket; fun_prop
  have hγpos (q : E) : 0 < γ q := by unfold γ HFM.gamma HFM.bracket; positivity
  have hv : Continuous v := by
    unfold v HFM.velocity
    exact (hγ.inv₀ (fun q => (hγpos q).ne')).smul continuous_id
  have hproj : Continuous (proj n) := by unfold proj dot; fun_prop
  have hb : Continuous b := by dsimp [b]; fun_prop
  have hw : Continuous w := hγ.mul hb
  have hbpos (q : E) : 0 < b q := by
    have hu := (projected_velocity_geometry n q hn).2.1
    dsimp [b]
    apply Real.sqrt_pos.mpr
    nlinarith [norm_nonneg (proj n (v q))]
  have hwpos (q : E) : 0 < w q := mul_pos (hγpos q) (hbpos q)
  have hCS := weighted_lintegral_cauchy_schwarz w hw.aemeasurable hwpos g₂
    (fun _ => ρ g₁) hg₂.measurable hg₂.nonneg aemeasurable_const
  have hident : (∫⁻ q, nn (g₂ q)*ρ g₁) = ρ g₁*ρ g₂ := by
    change (∫⁻ q, ENNReal.ofReal (g₂ q)*ρ g₁) = _
    rw [lintegral_mul_const'' _ hg₂.measurable.ennreal_ofReal]
    simp only [ρ,mom,nn,one_mul]
    ring
  rw [hident] at hCS
  have hsecond : (∫⁻ q, nn (w q*g₂ q)*ρ g₁^2) ≤ K*pairShell g₁ g₂ n := by
    rw [← pairShell_variance_lintegral_identity g₁ g₂ F F n hg₁ hg₂,
      ← lintegral_const_mul' K _ (by exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)]
    apply lintegral_mono
    intro q
    change nn (w q*g₂ q)*ρ g₁^2 ≤ K*(nn (γ q*g₂ q)*V g₁ n (proj n (v q)))
    have hg := projected_velocity_geometry n q hn
    have hp := hbound g₁ F P n (proj n (v q)) hg₁ hP hn hg.1 hg.2.1 hs₁
    change ρ g₁^2 * nn (b q) ≤ K*V g₁ n (proj n (v q)) at hp
    calc
      _ = nn (γ q*g₂ q) * (ρ g₁^2 * nn (b q)) := by
        have hx : nn (w q*g₂ q) = nn (γ q*g₂ q)*nn (b q) := by
          unfold nn
          rw [← ENNReal.ofReal_mul (mul_nonneg (hγpos q).le (hg₂.nonneg q))]
          congr 1
          dsimp [w]
          ring
        rw [hx]
        ring
      _ ≤ nn (γ q*g₂ q) * (K*V g₁ n (proj n (v q))) := mul_le_mul' le_rfl hp
      _ = _ := by ring
  calc
    _ ≤ (∫⁻ q, nn (g₂ q/w q)) * (∫⁻ q, nn (w q*g₂ q)*ρ g₁^2) := hCS
    _ ≤ (∫⁻ q, nn (g₂ q/w q)) * (K*pairShell g₁ g₂ n) := mul_le_mul' le_rfl hsecond
    _ = _ := by
      have heq : (fun q => nn (g₂ q/w q)) =
          (fun q => nn (g₂ q/(γ q*Real.sqrt ((γ q^2)⁻¹+|dot (v q) n|^2)))) := by
        funext q
        simp only [w,b,sensitive_gap_identity n q hn]
      rw [heq]
      dsimp [K]
      ring
end HFM.Static.SensitiveShell

noncomputable section
open scoped ENNReal
namespace HFM.Static.EnergyShell

/-- Natural-indexed energy scale, starting at gamma=1. -/
def scale (j : ℕ) : ℝ := (2 : ℝ) ^ j

def logScale (j : ℕ) : ℝ := L (scale j)

/-- Strict upper boundary prevents double counting adjacent shells. -/
def shell (j : ℕ) : Set E := {p | scale j ≤ γ p ∧ γ p < 2 * scale j}

def piece (g : Density) (j : ℕ) : Density :=
  fun x => (shell j).indicator (g x)

def energy (g : Density) (j : ℕ) : ℝ≥0∞ := H (piece g j)

/-- Literal original pairShell, with the actual unit direction including its
original value at x=y; no replacement momentum-pair owner is imported. -/
def pairKernel (g : Density) (j k : ℕ) (x y : E) : ℝ≥0∞ :=
  pairShell (piece g j x) (piece g k y) (unit (x - y))

end HFM.Static.EnergyShell

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Static.EnergyShell

/-- Positive angular denominator; no division by the speed is introduced. -/
def beta (q n : E) : ℝ :=
  Real.sqrt ((γ q ^ 2)⁻¹ + |dot (v q) n| ^ 2)

/-- Actual extended momentum integral, without taking a real representative. -/
def angularMoment (g : Density) (k : ℕ) (y n : E) : ℝ≥0∞ :=
  ∫⁻ q : E, nn (piece g k y q / (γ q * beta q n))

/-- Shell-dependent spatial inner cutoff, in the original real convention. -/
def eta (k : ℕ) : ℝ := (scale k ^ 2)⁻¹ / logScale k

end HFM.Static.EnergyShell

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace HFM.Static.EnergyShell

/-- Exact half-open partition of the whole momentum space. -/
theorem shell_partition :
    (∀ j, MeasurableSet (shell j)) ∧
    (∀ i j : ℕ, i ≠ j → Disjoint (shell i) (shell j)) ∧
    (⋃ j : ℕ, shell j) = Set.univ := by
  have hc : Continuous γ := by
    exact Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))
  have hsep (i j : ℕ) (hij : i < j) : Disjoint (shell i) (shell j) := by
    apply Set.disjoint_left.mpr
    intro p hi hj
    have hp : (2:ℝ)^(i+1) ≤ 2^j := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hij)
    have hh : γ p < (2:ℝ)^(i+1) := by
      simpa only [scale,pow_succ,mul_comm] using hi.2
    exact (not_lt_of_ge (hj.1.trans' hp)) hh
  refine ⟨?_,?_,?_⟩
  · intro j
    exact (measurableSet_le measurable_const hc.measurable).inter
      (measurableSet_lt hc.measurable measurable_const)
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hsep i j h
    · exact (hsep j i h).symm
  · apply Set.eq_univ_iff_forall.mpr
    intro p
    have hg : 1 ≤ γ p := by
      dsimp [γ,HFM.gamma,HFM.bracket]
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith [sq_nonneg ‖p‖]
    obtain ⟨j,hlo,hhi⟩ := exists_nat_pow_near hg (show (1:ℝ)<2 by norm_num)
    apply Set.mem_iUnion.mpr
    refine ⟨j,hlo,?_⟩
    simpa only [scale,pow_succ,mul_comm] using hhi

end HFM.Static.EnergyShell

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Static.EnergyShell

/-- The logarithmic radial length is controlled uniformly over shells. -/
theorem eta_properties : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
    0 < eta k ∧ eta k ≤ 1 ∧
      Real.log ((eta k)⁻¹) ≤ C * logScale k := by
  refine ⟨3, by norm_num, ?_⟩
  intro k
  have hs : 1 ≤ scale k := by unfold scale; exact one_le_pow₀ (by norm_num)
  have hsp : 0 < scale k := lt_of_lt_of_le zero_lt_one hs
  have hl : 0 ≤ Real.log (scale k) := Real.log_nonneg hs
  have hL : 1 ≤ logScale k := by unfold logScale L HFM.logWeight; linarith
  have hLp : 0 < logScale k := lt_of_lt_of_le zero_lt_one hL
  have hep : 0 < eta k := by unfold eta; positivity
  refine ⟨hep, ?_, ?_⟩
  · unfold eta
    exact div_le_one_of_le₀ (le_trans (inv_le_one_of_one_le₀ (one_le_pow₀ hs)) hL) (le_of_lt hLp)
  · have hi : (eta k)⁻¹ = scale k ^ 2 * logScale k := by
      unfold eta
      field_simp
    rw [hi, Real.log_mul (by positivity : scale k ^ 2 ≠ 0) (ne_of_gt hLp), Real.log_pow]
    have hb := Real.log_le_sub_one_of_pos hLp
    unfold logScale L HFM.logWeight at *
    norm_num at *
    linarith

end HFM.Static.EnergyShell

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Static.EnergyShell

/-- Finite real inner-region gap kernel, with an explicit summability obligation. -/
theorem inner_gap_kernel_summable_bound : ∃ C : ℝ, 0 < C ∧
    Summable (fun m : ℕ => (1 + (m : ℝ)) * (2 : ℝ) ^ (-3 * (m : ℝ))) ∧
    (∑' m : ℕ, (1 + (m : ℝ)) * (2 : ℝ) ^ (-3 * (m : ℝ))) ≤ C := by
  let r : ℝ := (2 : ℝ) ^ (-3 : ℝ)
  have hr : ‖r‖ < 1 := by norm_num [r, Real.rpow_neg, Real.rpow_natCast]
  have he (m : ℕ) : (2 : ℝ) ^ (-3 * (m : ℝ)) = r ^ m := by
    rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
  have hs : Summable (fun m : ℕ => (1 + (m : ℝ)) * (2 : ℝ) ^ (-3 * (m : ℝ))) := by
    have h0 := summable_geometric_of_norm_lt_one hr
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hr
    simpa only [he, pow_one, add_mul, one_mul] using h0.add h1
  refine ⟨max 1 (∑' m : ℕ, (1 + (m : ℝ)) * (2 : ℝ) ^ (-3 * (m : ℝ))),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), hs, le_max_right _ _⟩

end HFM.Static.EnergyShell

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Static.EnergyShell

/-- Finite real intermediate-region gap kernel. -/
theorem intermediate_gap_kernel_summable_bound : ∃ C : ℝ, 0 < C ∧
    Summable (fun m : ℕ => (1 + (m : ℝ)) * (2 : ℝ) ^ (-(m : ℝ))) ∧
    (∑' m : ℕ, (1 + (m : ℝ)) * (2 : ℝ) ^ (-(m : ℝ))) ≤ C := by
  have hpow : ∀ m : ℕ, (2 : ℝ) ^ (-(m : ℝ)) = (1 / 2 : ℝ) ^ m := by
    intro m
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    simp only [one_div, inv_pow]
  have hsum : HasSum (fun m : ℕ => (1 + (m : ℝ)) * (2 : ℝ) ^ (-(m : ℝ))) 4 := by
    convert! hasSum_choose_mul_geometric_of_norm_lt_one 1
      (r := (1 / 2 : ℝ)) (by norm_num) using 1
    · ext m
      simp [hpow, add_comm]
    · norm_num
  exact ⟨4, by norm_num, hsum.summable, hsum.tsum_eq.le⟩


end HFM.Static.EnergyShell


noncomputable section
open MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace HFM.Static.EnergyShell

theorem shell_boundedPhase_energy (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) :
    ∀ j, BoundedPhase (piece g j) F ∧ energy g j ≤ H g ∧ energy g j < ⊤ := by
  have hc : Continuous γ :=
    Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))
  intro j
  have hs : MeasurableSet (shell j) :=
    (measurableSet_le measurable_const hc.measurable).inter
      (measurableSet_lt hc.measurable measurable_const)
  have hp (x p : E) : 0 ≤ piece g j x p ∧ piece g j x p ≤ g x p := by
    by_cases h : p ∈ shell j
    · simpa [piece,h] using And.intro (hg.nonneg x p) (le_refl (g x p))
    · simp only [piece,Set.indicator_of_notMem h]
      exact ⟨le_rfl,hg.nonneg x p⟩
  have hm : AEMeasurable (Function.uncurry (piece g j)) volume := by
    have hh := hg.measurable.indicator (hs.preimage measurable_snd)
    convert hh using 1
    funext q
    by_cases h : q.2 ∈ shell j <;> simp [Function.uncurry,piece,h]
  have he : energy g j ≤ H g := by
    apply lintegral_mono
    intro x
    apply lintegral_mono
    intro p
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hp x p).2 (Real.sqrt_nonneg _))
  exact ⟨⟨hm,fun x p => (hp x p).1,fun x p => (hp x p).2.trans (hg.bound x p)⟩,
    he,he.trans_lt hH⟩

end HFM.Static.EnergyShell
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace HFM.Static.EnergyShell

theorem simultaneous_momentum_slices (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) :
    ∀ᵐ x : E ∂volume,
      (BoundedMomentum (g x) F ∧ e (g x) < ⊤) ∧
      ∀ j : ℕ, BoundedMomentum (piece g j x) F ∧ e (piece g j x) < ⊤ := by
  have hslice (u : Density) (hu : BoundedPhase u F) (hHu : H u < ⊤) :
      ∀ᵐ x : E ∂volume, BoundedMomentum (u x) F ∧ e (u x) < ⊤ := by
    have hum : AEMeasurable (Function.uncurry u) ((volume : Measure E).prod volume) := by
      have hh := hu.measurable
      rw [Measure.volume_eq_prod] at hh
      exact hh
    have hm : AEMeasurable (fun q : E × E => nn (γ q.2 * u q.1 q.2))
        ((volume : Measure E).prod volume) := by
      exact ((by unfold γ HFM.gamma HFM.bracket; fun_prop : Measurable (fun q : E × E => γ q.2)).aemeasurable.mul hum).ennreal_ofReal
    have hem : AEMeasurable (fun x => e (u x)) volume := hm.lintegral_prod_right'
    have hfinite : ∀ᵐ x : E ∂volume, e (u x) < ⊤ := ae_lt_top' hem hHu.ne
    filter_upwards [hum.aestronglyMeasurable.prodMk_left,hfinite] with x hx hxe
    exact ⟨⟨hx.aemeasurable,hu.nonneg x,hu.bound x⟩,hxe⟩
  have hall : ∀ᵐ x : E ∂volume, ∀ j : ℕ,
      BoundedMomentum (piece g j x) F ∧ e (piece g j x) < ⊤ := by
    apply ae_all_iff.mpr
    intro j
    have hj := shell_boundedPhase_energy g F hg hH j
    exact hslice (piece g j) hj.1 hj.2.2
  filter_upwards [hslice g hg hH,hall] with x hx hj
  exact ⟨hx,hj⟩

end HFM.Static.EnergyShell

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Static.EnergyShell

/-- Source (3.25), simultaneously for all shell pairs and almost all x,y. -/
theorem local_density_pair_ae : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ), BoundedPhase g F → H g < ⊤ →
      ∀ᵐ x : E, ∀ᵐ y : E, ∀ j k : ℕ, x ≠ y →
      (ρ (piece g j x)*ρ (piece g k y))^2 ≤
        nn C*nn F*nn (scale j^2)*pairKernel g j k x y*
          angularMoment g k y (unit (x-y)) := by
  obtain ⟨C,hC,hpair⟩ := SensitiveShell.local_density_pair
  refine ⟨C,hC,?_⟩
  intro g F hg hH
  have hs := simultaneous_momentum_slices g F hg hH
  filter_upwards [hs] with x hx
  filter_upwards [hs] with y hy
  intro j k hxy
  have hn : ‖unit (x-y)‖ = 1 := by
    simp [unit,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))]
  have hj : 1 ≤ scale j := by unfold scale; exact one_le_pow₀ (by norm_num)
  have hsupp : ∀ p, piece g j x p ≠ 0 → scale j ≤ γ p ∧ γ p ≤ 2*scale j := by
    intro p hp
    have hm : p ∈ shell j := by
      by_contra h
      simp [piece,h] at hp
    exact ⟨hm.1,hm.2.le⟩
  exact hpair (piece g j x) (piece g k y) F (scale j) (unit (x-y))
    (hx.2 j).1 (hy.2 k).1 hj hn hsupp

/-- Current lemma 3.2 specialized to actual phase shells, AE simultaneously. -/
theorem local_longitudinal_pair_ae : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ), BoundedPhase g F → H g < ⊤ →
      ∀ᵐ x : E, ∀ᵐ y : E, ∀ j k : ℕ, j ≤ k → x ≠ y →
      (J (piece g j x) (unit (x-y))*ρ (piece g k y)+
        ρ (piece g j x)*J (piece g k y) (unit (x-y)))^2 ≤
        nn C*nn F*nn ((scale j/scale k)^2)*pairKernel g j k x y*e (piece g k y) := by
  obtain ⟨C,hC,hpair⟩ := lemma_3_2
  refine ⟨C,hC,?_⟩
  intro g F hg hH
  have hs := simultaneous_momentum_slices g F hg hH
  filter_upwards [hs] with x hx
  filter_upwards [hs] with y hy
  intro j k hjk hxy
  have hn : ‖unit (x-y)‖ = 1 := by
    simp [unit,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))]
  have hj : 1 ≤ scale j := by unfold scale; exact one_le_pow₀ (by norm_num)
  have hjk' : scale j ≤ scale k := by unfold scale; exact pow_le_pow_right₀ (by norm_num) hjk
  have hsupp (i : ℕ) (z : E) : ∀ p, piece g i z p ≠ 0 → scale i ≤ γ p ∧ γ p ≤ 2*scale i := by
    intro p hp
    have hm : p ∈ shell i := by
      by_contra h
      simp [piece,h] at hp
    exact ⟨hm.1,hm.2.le⟩
  have hp := hpair (piece g j x) (piece g k y) F (scale j) (scale k) (unit (x-y))
    (hx.2 j).1 (hy.2 k).1 hj hjk' hn (hsupp j x) (hsupp k y)
  calc
    _ ≤ _ := hp
    _ = _ := by simp only [pairKernel,Function.uncurry]; ring
end HFM.Static.EnergyShell

noncomputable section
set_option maxHeartbeats 500000
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal BigOperators
namespace HFM.Static.EnergyShell
theorem pairKernel_joint_aemeasurable (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) :
    ∀ j k : ℕ,
      AEMeasurable (Function.uncurry (pairKernel g j k)) (volume.prod volume) := by
  have hgamma : Measurable (γ : E → ℝ) := by unfold γ HFM.gamma HFM.bracket; fun_prop
  have hgm : AEMeasurable (Function.uncurry g) (volume.prod volume) := by
    have hh := hg.measurable
    rw [Measure.volume_eq_prod] at hh
    exact hh
  have hpiece (j : ℕ) : AEMeasurable (Function.uncurry (piece g j)) (volume.prod volume) := by
    have hs : MeasurableSet (shell j) :=
      (measurableSet_le measurable_const hgamma).inter
        (measurableSet_lt hgamma measurable_const)
    have he : Function.uncurry (piece g j) = (Prod.snd ⁻¹' shell j).indicator (Function.uncurry g) := by
      funext z
      by_cases hz : z.2 ∈ shell j <;> simp [piece, Function.uncurry_def, Set.indicator, hz]
    rw [he]
    exact hgm.indicator (hs.preimage measurable_snd)
  intro j k
  have hfst : QuasiMeasurePreserving (Prod.fst : E × E → E) (volume.prod volume) volume :=
    Measure.quasiMeasurePreserving_fst
  have hsnd : QuasiMeasurePreserving (Prod.snd : E × E → E) (volume.prod volume) volume :=
    Measure.quasiMeasurePreserving_snd
  have hmapa : QuasiMeasurePreserving
      (Prod.map (Prod.fst : E × E → E) (Prod.fst : E × E → E))
      ((volume.prod volume).prod (volume.prod volume)) (volume.prod volume) := MeasureTheory.QuasiMeasurePreserving.prodMap hfst hfst
  have hmapb : QuasiMeasurePreserving
      (Prod.map (Prod.snd : E × E → E) (Prod.snd : E × E → E))
      ((volume.prod volume).prod (volume.prod volume)) (volume.prod volume) := MeasureTheory.QuasiMeasurePreserving.prodMap hsnd hsnd
  have hga := (hpiece j).comp_quasiMeasurePreserving hmapa
  have hgb := (hpiece k).comp_quasiMeasurePreserving hmapb
  change AEMeasurable (fun z : (E × E) × (E × E) => piece g j z.1.1 z.2.1) _ at hga
  change AEMeasurable (fun z : (E × E) × (E × E) => piece g k z.1.2 z.2.2) _ at hgb
  have hv : Measurable (v : E → E) := by unfold v HFM.velocity; fun_prop
  have hu : Measurable (unit : E → E) := by unfold unit; fun_prop
  have hn : Measurable (fun z : (E × E) × (E × E) =>
      ‖proj (unit (z.1.1 - z.1.2)) (v z.2.1 - v z.2.2)‖ ^ 2) := by
    unfold proj dot
    fun_prop
  let I : (E × E) × (E × E) → ℝ≥0∞ := fun z =>
    nn (γ z.2.1 * γ z.2.2 * piece g j z.1.1 z.2.1 * piece g k z.1.2 z.2.2 *
      ‖proj (unit (z.1.1 - z.1.2)) (v z.2.1 - v z.2.2)‖ ^ 2)
  have hI : AEMeasurable I ((volume.prod volume).prod (volume.prod volume)) := by
    have hp : Measurable (fun z : (E × E) × (E × E) => γ z.2.1) := hgamma.comp (measurable_fst.comp measurable_snd)
    have hq : Measurable (fun z : (E × E) × (E × E) => γ z.2.2) := hgamma.comp (measurable_snd.comp measurable_snd)
    exact ((((hp.mul hq).aemeasurable.mul hga).mul hgb).mul hn.aemeasurable).ennreal_ofReal
  have hassoc := (measurePreserving_prodAssoc ((volume : Measure E).prod (volume : Measure E)) (volume : Measure E) (volume : Measure E)).quasiMeasurePreserving
  have hJ := hI.comp_quasiMeasurePreserving hassoc
  have hinner := hJ.lintegral_prod_right'
  have hout := hinner.lintegral_prod_right'
  exact hout

end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell
/-- Joint angular-moment measurability for the literal original shell. -/
theorem angularMoment_joint_aemeasurable (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (k : ℕ) :
    AEMeasurable (fun z : E × E => angularMoment g k z.2 (unit (z.1-z.2)))
      ((volume : Measure E).prod volume) := by
  have hgm : AEMeasurable (Function.uncurry g) ((volume : Measure E).prod volume) := by
    have hh := hg.measurable
    rw [Measure.volume_eq_prod] at hh
    exact hh
  have hpiece : AEMeasurable (Function.uncurry (piece g k))
      ((volume : Measure E).prod volume) := by
    exact hgm.indicator ((shell_partition.1 k).preimage measurable_snd)
  have hmap : QuasiMeasurePreserving
      (Prod.map (Prod.snd : E × E → E) (id : E → E))
      (((volume : Measure E).prod volume).prod volume)
      ((volume : Measure E).prod volume) :=
    MeasureTheory.QuasiMeasurePreserving.prodMap
      Measure.quasiMeasurePreserving_snd (QuasiMeasurePreserving.id volume)
  have hw := hpiece.comp_quasiMeasurePreserving hmap
  have hd : Measurable (fun z : (E × E) × E =>
      γ z.2 * beta z.2 (unit (z.1.1-z.1.2))) := by
    simp only [γ,HFM.gamma,HFM.bracket,beta,v,HFM.velocity,unit,dot]
    fun_prop
  have hi : AEMeasurable (fun z : (E × E) × E =>
      nn (piece g k z.1.2 z.2 /
        (γ z.2 * beta z.2 (unit (z.1.1-z.1.2)))))
      (((volume : Measure E).prod volume).prod volume) :=
    (hw.div hd.aemeasurable).ennreal_ofReal
  exact hi.lintegral_prod_right'
end HFM.Static.EnergyShell

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Static.SensitiveShell

/-- Nonnegative integral Cauchy from a pointwise squared kernel bound.
No finiteness of the three factors is imposed. -/
theorem integral_square_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (a b c : α → ℝ≥0∞) (K : ℝ≥0∞)
    (hb : AEMeasurable b μ) (hc : AEMeasurable c μ)
    (hpoint : ∀ᵐ x ∂μ, a x ^ 2 ≤ K * b x * c x) :
    (∫⁻ x, a x ∂μ) ^ 2 ≤ K * (∫⁻ x, b x ∂μ) * (∫⁻ x, c x ∂μ) := by
  have hsquare (z : ℝ≥0∞) : (z ^ (1/(2:ℝ)))^2 = z := by
    simpa [one_div] using ENNReal.rpow_inv_natCast_pow (n := 2) (by decide) z
  have hroot (z : ℝ≥0∞) : (z^2) ^ (1/(2:ℝ)) = z := by
    simpa [one_div] using ENNReal.pow_rpow_inv_natCast (n := 2) (by decide) z
  let f := fun x => b x ^ (1/(2:ℝ))
  let g := fun x => c x ^ (1/(2:ℝ))
  have hf : AEMeasurable f μ := hb.pow_const _
  have hg : AEMeasurable g μ := hc.pow_const _
  have hlinear : ∀ᵐ x ∂μ, a x ≤ K^(1/(2:ℝ)) * (f x*g x) := by
    filter_upwards [hpoint] with x hx
    have hh := ENNReal.rpow_le_rpow hx (by norm_num : (0:ℝ) ≤ 1/2)
    rw [hroot] at hh
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)] at hh
    simpa only [f,g,mul_assoc] using hh
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
  have hf2 (x : α) : f x ^ (2:ℝ) = b x := by rw [ENNReal.rpow_two]; exact hsquare _
  have hg2 (x : α) : g x ^ (2:ℝ) = c x := by rw [ENNReal.rpow_two]; exact hsquare _
  simp_rw [hf2,hg2] at hholder
  have hh : (∫⁻ x, a x ∂μ) ≤ K^(1/(2:ℝ)) *
      ((∫⁻ x, b x ∂μ)^(1/(2:ℝ)) * (∫⁻ x, c x ∂μ)^(1/(2:ℝ))) := by
    calc
      _ ≤ ∫⁻ x, K^(1/(2:ℝ))*(f x*g x) ∂μ := lintegral_mono_ae hlinear
      _ = K^(1/(2:ℝ)) * ∫⁻ x, f x*g x ∂μ := lintegral_const_mul'' _ (hf.mul hg)
      _ ≤ _ := mul_le_mul' le_rfl hholder
  have hsq := pow_le_pow_left' hh 2
  simpa only [mul_pow,hsquare,mul_assoc] using hsq

/-- Annular kernel splitting: r^(-2) = sqrt(r^(-1) r^(-3)). -/
theorem radial_integral_square_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (a b c r : α → ℝ≥0∞) (K : ℝ≥0∞)
    (hb : AEMeasurable (fun x => r x*b x) μ)
    (hc : AEMeasurable (fun x => r x^3*c x) μ)
    (hpoint : ∀ᵐ x ∂μ, a x^2 ≤ K*b x*c x) :
    (∫⁻ x, r x^2*a x ∂μ)^2 ≤
      K*(∫⁻ x, r x*b x ∂μ)*(∫⁻ x, r x^3*c x ∂μ) := by
  apply integral_square_bound μ _ _ _ K hb hc
  filter_upwards [hpoint] with x hx
  calc
    _ = r x^4*(a x^2) := by ring
    _ ≤ r x^4*(K*b x*c x) := mul_le_mul' le_rfl hx
    _ = _ := by ring

/-- The same Cauchy bound for shell series, including infinite factors. -/
theorem tsum_square_bound (a b c : ℕ → ℝ≥0∞) (K : ℝ≥0∞)
    (hpoint : ∀ i, a i^2 ≤ K*b i*c i) :
    (∑' i, a i)^2 ≤ K*(∑' i, b i)*(∑' i, c i) := by
  have hh := integral_square_bound Measure.count a b c K
    (measurable_of_countable b).aemeasurable (measurable_of_countable c).aemeasurable
    (Filter.Eventually.of_forall hpoint)
  simpa only [lintegral_count] using hh
end HFM.Static.SensitiveShell

namespace HFM.Static.EnergyShell

/-- The literal closed spatial annulus used in source (3.27)--(3.28). -/
def annulus (k : ℕ) : Set (E × E) :=
  {z | eta k ≤ ‖z.1-z.2‖ ∧ ‖z.1-z.2‖ ≤ 1}

theorem annulus_measurable (k : ℕ) : MeasurableSet (annulus k) := by
  unfold annulus
  measurability

/-- Cauchy on the actual phase density pair, before inserting angular costs.
All three integrals are extended; no extra finiteness assumption is used. -/
theorem density_annulus_cauchy : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ), BoundedPhase g F → H g < ⊤ → ∀ j k : ℕ,
      (∫⁻ z : E × E in annulus k,
        nn (‖z.1-z.2‖⁻¹)^2*(ρ (piece g j z.1)*ρ (piece g k z.2))
        ∂((volume : Measure E).prod volume))^2 ≤
      (nn C*nn F*nn (scale j^2))*
        (∫⁻ z : E × E in annulus k,
          nn (‖z.1-z.2‖⁻¹)*pairKernel g j k z.1 z.2
          ∂((volume : Measure E).prod volume))*
        (∫⁻ z : E × E in annulus k,
          nn (‖z.1-z.2‖⁻¹)^3*angularMoment g k z.2 (unit (z.1-z.2))
          ∂((volume : Measure E).prod volume)) := by
  obtain ⟨C,hC,hpair⟩ := SensitiveShell.local_density_pair
  obtain ⟨_,_,heta⟩ := eta_properties
  refine ⟨C,hC,?_⟩
  intro g F hg hH j k
  let μ := ((volume : Measure E).prod volume).restrict (annulus k)
  have hp := (pairKernel_joint_aemeasurable g F hg hH j k).restrict (s := annulus k)
  have ha := (angularMoment_joint_aemeasurable g F hg k).restrict (s := annulus k)
  have hr : Measurable (fun z : E × E => nn (‖z.1-z.2‖⁻¹)) := by
    unfold nn
    fun_prop
  apply SensitiveShell.radial_integral_square_bound μ _ _ _ _ _
    (hr.aemeasurable.mul hp) ((hr.aemeasurable.pow_const 3).mul ha)
  have hs := simultaneous_momentum_slices g F hg hH
  have hx : ∀ᵐ z : E × E ∂μ,
      (BoundedMomentum (g z.1) F ∧ e (g z.1) < ⊤) ∧
      ∀ i, BoundedMomentum (piece g i z.1) F ∧ e (piece g i z.1) < ⊤ :=
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hs)
  have hy : ∀ᵐ z : E × E ∂μ,
      (BoundedMomentum (g z.2) F ∧ e (g z.2) < ⊤) ∧
      ∀ i, BoundedMomentum (piece g i z.2) F ∧ e (piece g i z.2) < ⊤ :=
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_snd.ae hs)
  filter_upwards [hx,hy,ae_restrict_mem (annulus_measurable k)] with z hz₁ hz₂ hzA
  have hnz : z.1-z.2 ≠ 0 := by
    intro he
    have hh := hzA.1
    rw [he,norm_zero] at hh
    exact (not_le_of_gt (heta k).1) hh
  have hn : ‖unit (z.1-z.2)‖ = 1 := by
    simp [unit,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hnz)]
  have hj : 1 ≤ scale j := by unfold scale; exact one_le_pow₀ (by norm_num)
  have hsupp : ∀ p, piece g j z.1 p ≠ 0 → scale j ≤ γ p ∧ γ p ≤ 2*scale j := by
    intro p hp
    have hm : p ∈ shell j := by
      by_contra h
      simp [piece,h] at hp
    exact ⟨hm.1,hm.2.le⟩
  exact hpair (piece g j z.1) (piece g k z.2) F (scale j) (unit (z.1-z.2))
    (hz₁.2 j).1 (hz₂.2 k).1 hj hn hsupp
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell
theorem longitudinal_annulus_cauchy : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ), BoundedPhase g F → H g < ⊤ → ∀ j k : ℕ, j ≤ k →
      (∫⁻ z : E × E in annulus k,
        nn (‖z.1-z.2‖⁻¹)^2*(J (piece g j z.1) (unit (z.1-z.2))*ρ (piece g k z.2)+
          ρ (piece g j z.1)*J (piece g k z.2) (unit (z.1-z.2)))
        ∂((volume : Measure E).prod volume))^2 ≤
      (nn C*nn F*nn ((scale j/scale k)^2))*
        (∫⁻ z : E × E in annulus k,
          nn (‖z.1-z.2‖⁻¹)*pairKernel g j k z.1 z.2
          ∂((volume : Measure E).prod volume))*
        (∫⁻ z : E × E in annulus k,
          nn (‖z.1-z.2‖⁻¹)^3*e (piece g k z.2)
          ∂((volume : Measure E).prod volume)) := by
  obtain ⟨C,hC,hpair⟩ := lemma_3_2
  obtain ⟨_,_,heta⟩ := eta_properties
  refine ⟨C,hC,?_⟩
  intro g F hg hH j k hjk
  let μ := ((volume : Measure E).prod volume).restrict (annulus k)
  have hp := (pairKernel_joint_aemeasurable g F hg hH j k).restrict (s := annulus k)
  have hgm : AEMeasurable (Function.uncurry g) ((volume : Measure E).prod volume) := by
    have hh := hg.measurable
    rw [Measure.volume_eq_prod] at hh
    exact hh
  have hpiece : AEMeasurable (Function.uncurry (piece g k))
      ((volume : Measure E).prod volume) :=
    hgm.indicator ((shell_partition.1 k).preimage measurable_snd)
  have hγ : Measurable (fun z : E × E => γ z.2) := by
    unfold γ HFM.gamma HFM.bracket
    fun_prop
  have he : AEMeasurable (fun y => e (piece g k y)) volume :=
    ((hγ.aemeasurable.mul hpiece).ennreal_ofReal).lintegral_prod_right'
  have ha : AEMeasurable (fun z : E × E => e (piece g k z.2)) μ :=
    (he.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).restrict (s := annulus k)
  have hr : Measurable (fun z : E × E => nn (‖z.1-z.2‖⁻¹)) := by
    unfold nn
    fun_prop
  apply SensitiveShell.radial_integral_square_bound μ _ _ _ _ _
    (hr.aemeasurable.mul hp) ((hr.aemeasurable.pow_const 3).mul ha)
  have hs := simultaneous_momentum_slices g F hg hH
  have hx : ∀ᵐ z : E × E ∂μ,
      (BoundedMomentum (g z.1) F ∧ e (g z.1) < ⊤) ∧
      ∀ i, BoundedMomentum (piece g i z.1) F ∧ e (piece g i z.1) < ⊤ :=
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hs)
  have hy : ∀ᵐ z : E × E ∂μ,
      (BoundedMomentum (g z.2) F ∧ e (g z.2) < ⊤) ∧
      ∀ i, BoundedMomentum (piece g i z.2) F ∧ e (piece g i z.2) < ⊤ :=
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_snd.ae hs)
  filter_upwards [hx,hy,ae_restrict_mem (annulus_measurable k)] with z hz₁ hz₂ hzA
  have hnz : z.1-z.2 ≠ 0 := by
    intro he
    have hh := hzA.1
    rw [he,norm_zero] at hh
    exact (not_le_of_gt (heta k).1) hh
  have hn : ‖unit (z.1-z.2)‖ = 1 := by
    simp [unit,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hnz)]
  have hj : 1 ≤ scale j := by unfold scale; exact one_le_pow₀ (by norm_num)
  have hjk' : scale j ≤ scale k := by
    unfold scale
    exact pow_le_pow_right₀ (by norm_num) hjk
  have hsupp (i : ℕ) (x : E) : ∀ p, piece g i x p ≠ 0 →
      scale i ≤ γ p ∧ γ p ≤ 2*scale i := by
    intro p hp
    have hm : p ∈ shell i := by
      by_contra h
      simp [piece,h] at hp
    exact ⟨hm.1,hm.2.le⟩
  have hh := hpair (piece g j z.1) (piece g k z.2) F (scale j) (scale k)
    (unit (z.1-z.2)) (hz₁.2 j).1 (hz₂.2 k).1 hj hjk' hn (hsupp j z.1) (hsupp k z.2)
  calc
    _ ≤ _ := hh
    _ = _ := by simp only [pairKernel,Function.uncurry]; ring
end HFM.Static.EnergyShell
noncomputable section
open MeasureTheory WithLp
open scoped ENNReal NNReal Pointwise
namespace HFM.Static
set_option maxHeartbeats 1200000

theorem canonical_chart_geometry :
(∀ B : OrthonormalBasis (Fin 3) ℝ E,
let Φ : ℝ × ℝ → E := fun q => B.repr.symm
  (toLp 2 ![q.1, Real.sqrt (1-q.1^2)*Real.cos q.2,
    Real.sqrt (1-q.1^2)*Real.sin q.2])
let D : Set (ℝ × ℝ) := (Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi)
let μ : Measure (ℝ × ℝ) := ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict D
let ν : Measure (Set.Ioi (0:ℝ)) := (Measure.volumeIoiPow 2).restrict
  (Set.Iio ⟨1, by norm_num⟩)
let Ψ : (ℝ × ℝ) × Set.Ioi (0:ℝ) → E := fun p => (p.2:ℝ) • Φ p.1
let C : (ℝ × ℝ) × Set.Ioi (0:ℝ) → E := fun p => toLp 2 ![p.1.1, p.1.2, (p.2:ℝ)]
let S : Set E := {p | -1 < p 0 ∧ p 0 < 1 ∧
  -Real.pi < p 1 ∧ p 1 < Real.pi ∧ 0 < p 2 ∧ p 2 < 1}
let G : E → E := fun p => toLp 2 ![p 2*p 0,
  p 2*Real.sqrt (1-(p 0)^2)*Real.cos (p 1),
  p 2*Real.sqrt (1-(p 0)^2)*Real.sin (p 1)]
Set.InjOn G S ∧ G '' S =ᵐ[volume] Metric.ball (0:E) 1 : Prop) := by
  intro B
  dsimp only
  let S : Set E := {p | -1 < p 0 ∧ p 0 < 1 ∧ -Real.pi < p 1 ∧ p 1 < Real.pi ∧ 0 < p 2 ∧ p 2 < 1}
  let G : E → E := fun p => toLp 2 ![p 2*p 0,
    p 2*Real.sqrt (1-(p 0)^2)*Real.cos (p 1),p 2*Real.sqrt (1-(p 0)^2)*Real.sin (p 1)]
  change Set.InjOn G S ∧ G '' S =ᵐ[volume] Metric.ball (0:E) 1
  have hnorm (x : E) : ‖x‖^2 = (x 0)^2+(x 1)^2+(x 2)^2 := by
    simpa [Fin.sum_univ_succ,add_assoc] using EuclideanSpace.real_norm_sq_eq x
  have hrad (p : E) (hp : p ∈ S) : ‖G p‖ = p 2 := by
    have ht : 0 ≤ 1-(p 0)^2 := by nlinarith [hp.1,hp.2.1]
    have hs := Real.sq_sqrt ht
    have hc := Real.cos_sq_add_sin_sq (p 1)
    have hn := hnorm (G p)
    simp [G] at hn
    have he : ‖G p‖^2 = (p 2)^2 := by
      calc
        _ = (p 2)^2*((p 0)^2+Real.sqrt (1-(p 0)^2)^2*(Real.cos (p 1)^2+Real.sin (p 1)^2)) := by rw [hn]; ring
        _ = _ := by rw [hc,hs]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) hp.2.2.2.2.1.le).mp he
  have hsinj : Set.InjOn G S := by
    intro p hp q hq he
    have hr : p 2 = q 2 := by rw [←hrad p hp,←hrad q hq,he]
    have he0 := congrArg (fun x : E => x 0) he
    have he1 := congrArg (fun x : E => x 1) he
    have he2 := congrArg (fun x : E => x 2) he
    simp [G] at he0 he1 he2
    have ht : p 0 = q 0 := by
      rw [←hr] at he0
      exact mul_left_cancel₀ hp.2.2.2.2.1.ne' he0
    have hs : 0 < Real.sqrt (1-(p 0)^2) := Real.sqrt_pos.mpr (by nlinarith [hp.1,hp.2.1])
    have ha : 0 < p 2*Real.sqrt (1-(p 0)^2) := mul_pos hp.2.2.2.2.1 hs
    have hcos : Real.cos (p 1) = Real.cos (q 1) := by rw [←hr,←ht] at he1; nlinarith
    have hsin : Real.sin (p 1) = Real.sin (q 1) := by rw [←hr,←ht] at he2; nlinarith
    have harg : p 1 = q 1 := by
      have hpθ : p 1 ∈ Set.Ioc (-Real.pi) Real.pi := ⟨hp.2.2.1,hp.2.2.2.1.le⟩
      have hqθ : q 1 ∈ Set.Ioc (-Real.pi) Real.pi := ⟨hq.2.2.1,hq.2.2.2.1.le⟩
      rw [←Complex.arg_cos_add_sin_mul_I hpθ,←Complex.arg_cos_add_sin_mul_I hqθ]
      simp only [←Complex.ofReal_cos,←Complex.ofReal_sin,hcos,hsin]
    ext i
    fin_cases i <;> simp [ht,harg,hr]
  have hsub : G '' S ⊆ Metric.ball (0:E) 1 := by
    rintro x ⟨p,hp,rfl⟩
    simpa [Metric.mem_ball,dist_zero_right,hrad p hp] using hp.2.2.2.2.2
  have hcover (x : E) (hx : x ∈ Metric.ball (0:E) 1) (hx2 : x 2 ≠ 0) : x ∈ G '' S := by
    let r := ‖x‖
    let z : ℂ := ⟨x 1,x 2⟩
    have hr : 0 < r := by
      apply norm_pos_iff.mpr
      intro he
      apply hx2
      simp [he]
    have hr1 : r < 1 := by simpa [r,Metric.mem_ball,dist_zero_right] using hx
    have hn := hnorm x
    have hz0 : z ≠ 0 := by
      intro he
      apply hx2
      exact congrArg Complex.im he
    have hz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hzs : ‖z‖^2 = (x 1)^2+(x 2)^2 := by
      simpa [z,Complex.normSq_apply,pow_two] using Complex.sq_norm z
    have ht : -1 < x 0/r ∧ x 0/r < 1 := by
      constructor
      · apply (lt_div_iff₀ hr).mpr
        nlinarith [sq_pos_of_ne_zero hx2]
      · apply (div_lt_iff₀ hr).mpr
        nlinarith [sq_pos_of_ne_zero hx2]
    have hts : 0 < 1-(x 0/r)^2 := by nlinarith [ht.1,ht.2]
    have hs : r*Real.sqrt (1-(x 0/r)^2) = ‖z‖ := by
      have he := Real.sq_sqrt hts.le
      have hrr : r ≠ 0 := hr.ne'
      have hsq : (r*Real.sqrt (1-(x 0/r)^2))^2 = ‖z‖^2 := by
        rw [mul_pow,he,div_pow]
        field_simp
        dsimp [r] at *
        nlinarith
      exact (sq_eq_sq₀ (mul_nonneg hr.le (Real.sqrt_nonneg _)) hz.le).mp hsq
    let p : E := toLp 2 ![x 0/r,Complex.arg z,r]
    refine ⟨p,?_,?_⟩
    · change -1 < x 0/r ∧ x 0/r < 1 ∧ -Real.pi < Complex.arg z ∧ Complex.arg z < Real.pi ∧ 0 < r ∧ r < 1
      exact ⟨ht.1,ht.2,Complex.neg_pi_lt_arg z,Complex.arg_lt_pi_iff.mpr (Or.inr hx2),hr,hr1⟩
    · have hc := Complex.norm_mul_cos_arg z
      have hsi := Complex.norm_mul_sin_arg z
      ext i
      fin_cases i
      · simp [G,p]
        field_simp
      · change r*Real.sqrt (1-(x 0/r)^2)*Real.cos (Complex.arg z)=x 1
        rw [hs]
        exact hc
      · change r*Real.sqrt (1-(x 0/r)^2)*Real.sin (Complex.arg z)=x 2
        rw [hs]
        exact hsi
  let T : Submodule ℝ E :=
    { carrier := {x | x 2 = 0}
      zero_mem' := rfl
      add_mem' := by
        intro x y hx hy
        change x 2 = 0 at hx
        change y 2 = 0 at hy
        change x 2+y 2=0
        rw [hx,hy]; norm_num
      smul_mem' := by
        intro c x hx
        change x 2=0 at hx
        change c*x 2=0
        rw [hx,mul_zero] }
  have hT : T ≠ ⊤ := by
    intro he
    have hx : (toLp 2 ![0,0,1] : E) ∈ T := by rw [he]; trivial
    change (1:ℝ) = 0 at hx
    norm_num at hx
  have hnull : (volume : Measure E) (T : Set E) = 0 := Measure.addHaar_submodule volume T hT
  have hne : ∀ᵐ x : E ∂volume, x 2 ≠ 0 := by
    change ∀ᵐ x : E ∂volume, x ∉ (T : Set E)
    apply ae_iff.mpr
    simpa using hnull
  refine ⟨hsinj,?_⟩
  filter_upwards [hne] with x hx
  exact propext ⟨fun h => hsub h,fun h => hcover x h hx⟩


end HFM.Static
noncomputable section
open MeasureTheory WithLp
open scoped ENNReal NNReal Pointwise
namespace HFM.Static

theorem canonical_jacobian :
(∀ B : OrthonormalBasis (Fin 3) ℝ E,
let Φ : ℝ × ℝ → E := fun q => B.repr.symm
  (toLp 2 ![q.1, Real.sqrt (1-q.1^2)*Real.cos q.2,
    Real.sqrt (1-q.1^2)*Real.sin q.2])
let D : Set (ℝ × ℝ) := (Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi)
let μ : Measure (ℝ × ℝ) := ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict D
let ν : Measure (Set.Ioi (0:ℝ)) := (Measure.volumeIoiPow 2).restrict
  (Set.Iio ⟨1, by norm_num⟩)
let Ψ : (ℝ × ℝ) × Set.Ioi (0:ℝ) → E := fun p => (p.2:ℝ) • Φ p.1
let C : (ℝ × ℝ) × Set.Ioi (0:ℝ) → E := fun p => toLp 2 ![p.1.1, p.1.2, (p.2:ℝ)]
let S : Set E := {p | -1 < p 0 ∧ p 0 < 1 ∧
  -Real.pi < p 1 ∧ p 1 < Real.pi ∧ 0 < p 2 ∧ p 2 < 1}
let G : E → E := fun p => toLp 2 ![p 2*p 0,
  p 2*Real.sqrt (1-(p 0)^2)*Real.cos (p 1),
  p 2*Real.sqrt (1-(p 0)^2)*Real.sin (p 1)]
∀ p ∈ S, |(fderiv ℝ G p).det| = (p 2)^2 : Prop) := by
  intro B Φ D μ ν Ψ C S G p hp
  have hpos : 0 < 1 - (p 0)^2 := by
    have ht : -1 < p 0 ∧ p 0 < 1 := ⟨hp.1, hp.2.1⟩
    nlinarith
  let T := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  let c (i : Fin 3) : E →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp T.toContinuousLinearMap
  have hc (i : Fin 3) : HasFDerivAt (fun x : E => x i) (c i) p := (c i).hasFDerivAt
  have hs := ((hasFDerivAt_const (1:ℝ) p).sub ((hc 0).pow 2)).sqrt hpos.ne'
  let l0 : E →L[ℝ] ℝ := p 2 • c 0 + p 0 • c 2
  let lS : E →L[ℝ] ℝ := (1 / (2 * Real.sqrt (1-(p 0)^2))) • (0 - (2 • (p 0)^1) • c 0)
  let lR : E →L[ℝ] ℝ := p 2 • lS + Real.sqrt (1-(p 0)^2) • c 2
  let l1 : E →L[ℝ] ℝ := (p 2 * Real.sqrt (1-(p 0)^2)) • (-Real.sin (p 1) • c 1) + Real.cos (p 1) • lR
  let l2 : E →L[ℝ] ℝ := (p 2 * Real.sqrt (1-(p 0)^2)) • (Real.cos (p 1) • c 1) + Real.sin (p 1) • lR
  let L : E →L[ℝ] E := T.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![l0, l1, l2])
  have hd0 : HasFDerivAt (fun x : E => x 2*x 0) l0 p := (hc 2).mul (hc 0)
  have hd1 : HasFDerivAt (fun x : E => x 2*Real.sqrt (1-(x 0)^2)*Real.cos (x 1)) l1 p := ((hc 2).mul hs).mul (hc 1).cos
  have hd2 : HasFDerivAt (fun x : E => x 2*Real.sqrt (1-(x 0)^2)*Real.sin (x 1)) l2 p := ((hc 2).mul hs).mul (hc 1).sin
  have hd : HasFDerivAt G L p := by
    apply T.symm.toContinuousLinearMap.hasFDerivAt.comp p
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hd0
    · exact hd1
    · exact hd2
  have hsq : (Real.sqrt (1-(p 0)^2))^2 = 1-(p 0)^2 := Real.sq_sqrt hpos.le
  have hsne : Real.sqrt (1-(p 0)^2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hdet : L.toLinearMap.det = -(p 2)^2 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    rw [Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, L, T, l0, l1, l2, lR, lS, c,
      EuclideanSpace.basisFun_apply]
    field_simp
    ring_nf
    rw [hsq]
    have htrig := congrArg (fun z : ℝ => (p 2)^2*z) (Real.sin_sq_add_cos_sq (p 1))
    nlinarith only [htrig]
  rw [hd.fderiv]
  change |L.toLinearMap.det| = _
  rw [hdet, abs_neg, abs_of_nonneg (sq_nonneg _)]
end HFM.Static
noncomputable section
open MeasureTheory WithLp
open scoped ENNReal NNReal Pointwise
namespace HFM.Static

theorem parameter_density :
(∀ B : OrthonormalBasis (Fin 3) ℝ E,
let Φ : ℝ × ℝ → E := fun q => B.repr.symm
  (toLp 2 ![q.1, Real.sqrt (1-q.1^2)*Real.cos q.2,
    Real.sqrt (1-q.1^2)*Real.sin q.2])
let D : Set (ℝ × ℝ) := (Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi)
let μ : Measure (ℝ × ℝ) := ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict D
let ν : Measure (Set.Ioi (0:ℝ)) := (Measure.volumeIoiPow 2).restrict
  (Set.Iio ⟨1, by norm_num⟩)
let Ψ : (ℝ × ℝ) × Set.Ioi (0:ℝ) → E := fun p => (p.2:ℝ) • Φ p.1
let C : (ℝ × ℝ) × Set.Ioi (0:ℝ) → E := fun p => toLp 2 ![p.1.1, p.1.2, (p.2:ℝ)]
let S : Set E := {p | -1 < p 0 ∧ p 0 < 1 ∧
  -Real.pi < p 1 ∧ p 1 < Real.pi ∧ 0 < p 2 ∧ p 2 < 1}
let G : E → E := fun p => toLp 2 ![p 2*p 0,
  p 2*Real.sqrt (1-(p 0)^2)*Real.cos (p 1),
  p 2*Real.sqrt (1-(p 0)^2)*Real.sin (p 1)]
Measure.map C (μ.prod ν) =
  ((volume : Measure E).restrict S).withDensity (fun p => nn ((p 2)^2)) : Prop) := by
  intro B
  dsimp only
  let K : (ℝ × ℝ) × ℝ → E := fun p => toLp 2 ![p.1.1, p.1.2, p.2]
  let Q : E ≃ᵐ ((ℝ × ℝ) × ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm |>.trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).trans
        ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow) |>.trans
          MeasurableEquiv.prodComm)
  have hQ : MeasurePreserving Q volume volume := by
    have ha := PiLp.volume_preserving_ofLp (Fin 3)
    have hb := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
    have hc := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
    have hd := Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (ℝ × ℝ)))
    exact hd.comp (hc.comp (hb.comp ha))
  have hK : K = Q.symm := by
    funext p
    apply Q.injective
    simp [Q, K, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.finTwoArrow]
    rfl
  have hKm : Measurable K := hK ▸ Q.symm.measurable
  have hKpres : MeasurePreserving K volume volume := hK ▸ hQ.symm Q
  have hweight {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
      (f : α → β) (m : Measure α) (w : β → ℝ≥0∞)
      (hf : Measurable f) (hw : Measurable w) :
      Measure.map f (m.withDensity (w ∘ f)) = (Measure.map f m).withDensity w := by
    apply Measure.ext_of_lintegral
    intro z hz
    rw [lintegral_map hz hf]
    change (∫⁻ a, (z ∘ f) a ∂m.withDensity (w ∘ f)) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ (hw.comp hf) (hz.comp hf),
      lintegral_withDensity_eq_lintegral_mul _ hw hz,
      lintegral_map (hw.mul hz) hf]
    rfl
  let R : Set.Ioi (0:ℝ) → ℝ := Subtype.val
  let m : Measure (Set.Ioi (0:ℝ)) := (Measure.comap R volume).restrict
    (Set.Iio ⟨1, by norm_num⟩)
  have hRm : Measurable R := measurable_subtype_coe
  have hRbase : Measure.map R m = (volume : Measure ℝ).restrict (Set.Ioo 0 1) := by
    have he := MeasurableEmbedding.subtype_coe (measurableSet_Ioi : MeasurableSet (Set.Ioi (0:ℝ)))
    have hp : R ⁻¹' Set.Iio (1:ℝ) = Set.Iio (⟨1, by norm_num⟩ : Set.Ioi (0:ℝ)) := rfl
    dsimp [m]
    rw [← hp, ← he.restrict_map, he.map_comap]
    simp only [Subtype.range_coe]
    rw [Measure.restrict_restrict measurableSet_Iio]
    congr 1
    ext r
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioi, Set.mem_Ioo]
    tauto
  have hw : Measurable (fun r : ℝ => nn (r^2)) := by unfold nn; fun_prop
  have hrad : Measure.map R
      ((Measure.volumeIoiPow 2).restrict (Set.Iio (⟨1, by norm_num⟩ : Set.Ioi (0:ℝ)))) =
      ((volume : Measure ℝ).restrict (Set.Ioo 0 1)).withDensity (fun r => nn (r^2)) := by
    change Measure.map R (((Measure.comap R volume).withDensity
      ((fun r : ℝ => nn (r^2)) ∘ R)).restrict _) = _
    rw [restrict_withDensity measurableSet_Iio, hweight R m _ hRm hw, hRbase]
  let a : Measure (ℝ × ℝ) := ((volume : Measure ℝ).prod volume).restrict
    ((Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi))
  let b : Measure (Set.Ioi (0:ℝ)) := (Measure.volumeIoiPow 2).restrict
    (Set.Iio ⟨1, by norm_num⟩)
  let c : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo 0 1)
  let T : Set E := {p | -1 < p 0 ∧ p 0 < 1 ∧ -Real.pi < p 1 ∧
    p 1 < Real.pi ∧ 0 < p 2 ∧ p 2 < 1}
  have hpre : K ⁻¹' T = ((Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi)) ×ˢ
      (Set.Ioo 0 1) := by
    ext p
    simp [K, T, Set.mem_prod, Set.mem_Ioo, and_assoc]
  have hbase : Measure.map K (a.prod c) = (volume : Measure E).restrict T := by
    have hKe : MeasurableEmbedding K := hK ▸ Q.symm.measurableEmbedding
    dsimp [a, c]
    rw [Measure.prod_restrict]
    change Measure.map K ((volume : Measure ((ℝ × ℝ) × ℝ)).restrict _) = _
    rw [← hpre, ← hKe.restrict_map, hKpres.map_eq]
  have hprod : Measure.map (Prod.map id R) (a.prod b) = a.prod (Measure.map R b) := by
    simpa only [Measure.map_id] using
      (Measure.map_prod_map a b measurable_id hRm).symm
  have hwe : Measurable (fun p : E => nn ((p 2)^2)) := by
    unfold nn
    fun_prop
  change Measure.map (K ∘ Prod.map id R) (a.prod b) =
    ((volume : Measure E).restrict T).withDensity (fun p => nn ((p 2)^2))
  rw [← Measure.map_map hKm (measurable_id.prodMap hRm), hprod]
  rw [show Measure.map R b = c.withDensity (fun r => nn (r^2)) from hrad,
    prod_withDensity_right hw]
  change Measure.map K ((a.prod c).withDensity ((fun p : E => nn ((p 2)^2)) ∘ K)) = _
  rw [hweight K (a.prod c) _ hKm hwe, hbase]


end HFM.Static
noncomputable section
open MeasureTheory WithLp
open scoped ENNReal NNReal Pointwise
namespace HFM.Static
theorem P04_orthonormal_spherical_volume_chart :
  ∀ B : OrthonormalBasis (Fin 3) ℝ E,
  let Φ : ℝ × ℝ → E := fun q => B.repr.symm
    (toLp 2 ![q.1, Real.sqrt (1-q.1^2)*Real.cos q.2,
      Real.sqrt (1-q.1^2)*Real.sin q.2])
  let D : Set (ℝ × ℝ) := (Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi)
  let μ : Measure (ℝ × ℝ) := ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict D
  let ν : Measure (Set.Ioi (0:ℝ)) := (Measure.volumeIoiPow 2).restrict
    (Set.Iio ⟨1, by norm_num⟩)
  let Ψ : (ℝ × ℝ) × Set.Ioi (0:ℝ) → E := fun p => (p.2:ℝ) • Φ p.1
  Measure.map Ψ (μ.prod ν) =
      (volume : Measure E).restrict (Metric.ball 0 1) := by
  intro B
  let Φ : ℝ × ℝ → E := fun q => B.repr.symm
    (toLp 2 ![q.1, Real.sqrt (1-q.1^2)*Real.cos q.2,
      Real.sqrt (1-q.1^2)*Real.sin q.2])
  let D : Set (ℝ × ℝ) := (Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi)
  let μ : Measure (ℝ × ℝ) := ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict D
  let ν : Measure (Set.Ioi (0:ℝ)) := (Measure.volumeIoiPow 2).restrict
    (Set.Iio ⟨1, by norm_num⟩)
  let Ψ : (ℝ × ℝ) × Set.Ioi (0:ℝ) → E := fun p => (p.2:ℝ) • Φ p.1
  let C : (ℝ × ℝ) × Set.Ioi (0:ℝ) → E := fun p => toLp 2 ![p.1.1, p.1.2, (p.2:ℝ)]
  let S : Set E := {p | -1 < p 0 ∧ p 0 < 1 ∧
    -Real.pi < p 1 ∧ p 1 < Real.pi ∧ 0 < p 2 ∧ p 2 < 1}
  let G : E → E := fun p => toLp 2 ![p 2*p 0,
    p 2*Real.sqrt (1-(p 0)^2)*Real.cos (p 1),
    p 2*Real.sqrt (1-(p 0)^2)*Real.sin (p 1)]
  have hparam : Measure.map C (μ.prod ν) =
      ((volume : Measure E).restrict S).withDensity (fun p => nn ((p 2)^2)) := by
    exact parameter_density B
  have hdiff : ∀ p ∈ S, DifferentiableAt ℝ G p := by
    intro p hp
    have hp0 : -1 < p 0 ∧ p 0 < 1 := ⟨hp.1, hp.2.1⟩
    have hpos : 0 < 1 - (p 0)^2 := by nlinarith [sq_nonneg (p 0 + 1), sq_nonneg (p 0 - 1)]
    have hc (i : Fin 3) : DifferentiableAt ℝ (fun x : E => x i) p :=
      ((ContinuousLinearMap.proj i).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap).differentiableAt
    dsimp [G]
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.differentiableAt.comp p
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk]
    all_goals fun_prop (disch := positivity)
  have hdet : ∀ p ∈ S, |(fderiv ℝ G p).det| = (p 2)^2 := by
    exact canonical_jacobian B
  have hcalc : ∀ p ∈ S, DifferentiableAt ℝ G p ∧
      |(fderiv ℝ G p).det| = (p 2)^2 := fun p hp => ⟨hdiff p hp, hdet p hp⟩
  have hnorm : ∀ p ∈ S, ‖G p‖ = p 2 := by
    intro p hp
    have ht : 0 ≤ 1-(p 0)^2 := by nlinarith [hp.1, hp.2.1]
    have hs : ‖G p‖^2 = (p 2)^2 := by
      dsimp [G]
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
        Matrix.cons_val_zero, Matrix.cons_val_succ, Real.norm_eq_abs, sq_abs, mul_pow]
      rw [Real.sq_sqrt ht]
      have hh := congrArg (fun z : ℝ => (p 2)^2*(1-(p 0)^2)*z)
        (Real.sin_sq_add_cos_sq (p 1))
      nlinarith only [hh]
    have hr : 0 < p 2 := hp.2.2.2.2.1
    nlinarith [norm_nonneg (G p)]
  have hsubset : G '' S ⊆ Metric.ball (0:E) 1 := by
    rintro _ ⟨p, hp, rfl⟩
    simpa [Metric.mem_ball, dist_zero_right, hnorm p hp] using hp.2.2.2.2.2
  have htop : Set.InjOn G S ∧ G '' S =ᵐ[volume] Metric.ball (0:E) 1 := by
    exact canonical_chart_geometry B
  have hC : Measurable C := by dsimp [C]; fun_prop
  have hG : Measurable G := by dsimp [G]; fun_prop
  have hS : MeasurableSet S := by dsimp [S]; measurability
  have hchange := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure E)
    hS.nullMeasurableSet (fun p hp => (hcalc p hp).1.hasFDerivAt.hasFDerivWithinAt) htop.1
  have hdensity : ((volume : Measure E).restrict S).withDensity
      (fun p => ENNReal.ofReal |(fderiv ℝ G p).det|) =
      ((volume : Measure E).restrict S).withDensity (fun p => nn ((p 2)^2)) := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem hS] with p hp
    rw [(hcalc p hp).2]
    rfl
  rw [hdensity, Measure.restrict_congr_set htop.2] at hchange
  have hball : (B.repr.symm : E → E) ⁻¹' Metric.ball 0 1 = Metric.ball 0 1 := by
    ext p
    simp [Metric.mem_ball, dist_zero_right]
  have hL := B.repr.symm.measurePreserving.restrict_preimage (s := Metric.ball (0:E) 1) measurableSet_ball
  rw [hball] at hL
  have hfunc : Ψ = B.repr.symm ∘ G ∘ C := by
    funext p
    dsimp [Ψ, Φ, G, C, Function.comp_def]
    rw [← LinearIsometryEquiv.map_smul]
    congr 1
    ext i
    fin_cases i <;> simp [mul_assoc]
  change Measure.map Ψ (μ.prod ν) = _
  rw [hfunc, ← Measure.map_map B.repr.symm.continuous.measurable (hG.comp hC),
    ← Measure.map_map hG hC, hparam, hchange]
  exact hL.map_eq
end HFM.Static
noncomputable section
open MeasureTheory WithLp
open scoped ENNReal NNReal Pointwise
namespace HFM.Static
theorem P04_orthonormal_sphere_chart_pushforward :
  ∀ B : OrthonormalBasis (Fin 3) ℝ E,
      let Φ : ℝ × ℝ → E := fun q => B.repr.symm
        (toLp 2 ![q.1, Real.sqrt (1-q.1^2)*Real.cos q.2,
          Real.sqrt (1-q.1^2)*Real.sin q.2])
      Measure.map Φ (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
        ((Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi))) =
      Measure.map (Subtype.val : Metric.sphere (0:E) 1 → E)
        (volume : Measure E).toSphere := by
  have hradial : Measure.map (Subtype.val : Metric.sphere (0:E) 1 → E)
      (volume : Measure E).toSphere =
      (3:ℝ≥0∞) • Measure.map (unit : E → E) ((volume : Measure E).restrict (Metric.ball 0 1)) := by
    have hm : Measurable (unit : E → E) := by unfold unit; fun_prop
    ext A hA
    rw [Measure.map_apply measurable_subtype_coe hA,
      Measure.toSphere_apply' _ (hA.preimage measurable_subtype_coe)]
    rw [Measure.smul_apply, Measure.map_apply hm hA, Measure.restrict_apply (hA.preimage hm)]
    simp only [finrank_euclideanSpace_fin, smul_eq_mul]
    congr 1
    have he : Set.Ioo (0:ℝ) 1 • ((Subtype.val : Metric.sphere (0:E) 1 → E) ''
        ((Subtype.val : Metric.sphere (0:E) 1 → E) ⁻¹' A)) =
        ((unit ⁻¹' A) ∩ Metric.ball (0:E) 1) \ {0} := by
      ext y
      constructor
      · rintro ⟨c, hc, z, ⟨u, hu, rfl⟩, rfl⟩
        have hn : ‖(u:E)‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using u.property
        have hnorm : ‖c • (u:E)‖ = c := by simp [norm_smul, hn, abs_of_pos hc.1]
        have hunit : unit (c • (u:E)) = (u:E) := by
          simp [unit, hnorm, smul_smul, hc.1.ne']
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · simpa [Set.mem_preimage, hunit] using hu
        · simpa [Metric.mem_ball, dist_zero_right, hnorm] using hc.2
        · simp only [Set.mem_singleton_iff]
          intro hzero
          have : c = 0 := by simpa [hzero] using hnorm.symm
          linarith [hc.1]
      · rintro ⟨⟨hyA, hyball⟩, hy0⟩
        have hy : y ≠ 0 := by simpa using hy0
        have hn : ‖unit y‖ = 1 := by simp [unit, norm_smul, norm_ne_zero_iff.mpr hy]
        refine ⟨‖y‖, ⟨norm_pos_iff.mpr hy, ?_⟩, unit y, ?_, ?_⟩
        · simpa [Metric.mem_ball, dist_zero_right] using hyball
        · exact ⟨⟨unit y, by simpa [Metric.mem_sphere, dist_zero_right] using hn⟩, hyA, rfl⟩
        · simp [unit, smul_smul, norm_ne_zero_iff.mpr hy]
    rw [he, measure_sdiff_null (measure_singleton _)]
  intro B
  let Φ : ℝ × ℝ → E := fun q => B.repr.symm
    (toLp 2 ![q.1, Real.sqrt (1-q.1^2)*Real.cos q.2,
      Real.sqrt (1-q.1^2)*Real.sin q.2])
  let D : Set (ℝ × ℝ) := (Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi)
  let μ : Measure (ℝ × ℝ) := ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict D
  let ν : Measure (Set.Ioi (0:ℝ)) := (Measure.volumeIoiPow 2).restrict
    (Set.Iio ⟨1, by norm_num⟩)
  let Ψ : (ℝ × ℝ) × Set.Ioi (0:ℝ) → E := fun p => (p.2:ℝ) • Φ p.1
  have hvolume : Measure.map Ψ (μ.prod ν) =
      (volume : Measure E).restrict (Metric.ball 0 1) := by
    exact P04_orthonormal_spherical_volume_chart B
  have hΦ : Continuous Φ := by
    apply B.repr.symm.continuous.comp
    apply (PiLp.continuous_toLp 2 _).comp
    fun_prop
  have hΨ : Measurable Ψ := by dsimp [Ψ]; fun_prop
  have hunit : Measurable (unit : E → E) := by unfold unit; fun_prop
  have hD : MeasurableSet D := measurableSet_Ioo.prod measurableSet_Ioo
  have hnorm (q : ℝ × ℝ) (hq : q ∈ D) : ‖Φ q‖ = 1 := by
    have ht : 0 ≤ 1-q.1^2 := by
      have hh := hq.1
      nlinarith [hh.1, hh.2]
    have hs : ‖Φ q‖^2 = 1 := by
      dsimp [Φ]
      rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
        Matrix.cons_val_zero, Matrix.cons_val_succ, Real.norm_eq_abs, sq_abs, mul_pow]
      rw [Real.sq_sqrt ht]
      have hh := congrArg (fun z : ℝ => (1-q.1^2)*z) (Real.sin_sq_add_cos_sq q.2)
      nlinarith [hh]
    nlinarith [norm_nonneg (Φ q)]
  have hae : ∀ᵐ p ∂μ.prod ν, p.1 ∈ D := by
    apply (Measure.ae_prod_iff_ae_ae (hD.preimage measurable_fst)).mpr
    filter_upwards [ae_restrict_mem hD] with q hq
    exact Filter.Eventually.of_forall (fun _ => hq)
  have hmaps : Measure.map (unit ∘ Ψ) (μ.prod ν) =
      Measure.map (Φ ∘ Prod.fst) (μ.prod ν) := by
    apply Measure.map_congr
    filter_upwards [hae] with p hp
    have hr : 0 < (p.2:ℝ) := p.2.property
    simp [Ψ, unit, norm_smul, hnorm p.1 hp,
      abs_of_pos hr, smul_smul, hr.ne']
  have hmν : ν Set.univ = (1/3 : ℝ≥0∞) := by
    dsimp [ν]
    rw [Measure.restrict_apply_univ, Measure.volumeIoiPow_apply_Iio]
    norm_num [ENNReal.ofReal_div_of_pos]
  have he : Measure.map unit ((volume : Measure E).restrict (Metric.ball 0 1)) =
      (1/3 : ℝ≥0∞) • Measure.map Φ μ := by
    rw [← hvolume, Measure.map_map hunit hΨ, hmaps,
      ← Measure.map_map hΦ.measurable measurable_fst, Measure.map_fst_prod,
      Measure.map_smul, hmν]
  change Measure.map Φ μ = _
  rw [hradial, he, smul_smul]
  rw [one_div, ENNReal.mul_inv_cancel (by norm_num : (3:ℝ≥0∞) ≠ 0)
    (by simp : (3:ℝ≥0∞) ≠ ⊤), one_smul]

end HFM.Static
noncomputable section
open MeasureTheory WithLp
open scoped ENNReal NNReal
namespace HFM.Static
theorem Lemma36_P04_sphere_latitude_pushforward :
  ∃ K : ℝ, 0 < K ∧ ∀ (ω : E), ‖ω‖ = 1 →
  ∀ f : ℝ → ℝ, Measurable f → (∀ t, 0 ≤ f t) →
  (∫⁻ u : Metric.sphere (0:E) 1, nn (f (dot ω (u:E)))
    ∂(volume : Measure E).toSphere) ≤
    nn K * ∫⁻ t : ℝ in Set.Icc (-1) 1, nn (f t) := by
  classical
  have hchart : ∀ B : OrthonormalBasis (Fin 3) ℝ E,
      let Φ : ℝ × ℝ → E := fun q => B.repr.symm
        (toLp 2 ![q.1, Real.sqrt (1-q.1^2)*Real.cos q.2,
          Real.sqrt (1-q.1^2)*Real.sin q.2])
      Measure.map Φ (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
        ((Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi))) =
      Measure.map (Subtype.val : Metric.sphere (0:E) 1 → E)
        (volume : Measure E).toSphere := by
    exact P04_orthonormal_sphere_chart_pushforward
  refine ⟨2*Real.pi, by positivity, ?_⟩
  intro ω hω f hf _hfn
  have hv : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (fun _ : Fin 3 => ω)) := by
    rw [orthonormal_subsingleton_iff]
    intro i
    exact hω
  obtain ⟨B, hB⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp :
    Module.finrank ℝ E = Fintype.card (Fin 3))
  have hB0 : B 0 = ω := hB 0 (by simp)
  let Φ : ℝ × ℝ → E := fun q => B.repr.symm
    (toLp 2 ![q.1, Real.sqrt (1-q.1^2)*Real.cos q.2,
      Real.sqrt (1-q.1^2)*Real.sin q.2])
  have hΦ : Continuous Φ := by
    apply B.repr.symm.continuous.comp
    apply (PiLp.continuous_toLp 2 _).comp
    fun_prop
  have hdot (q : ℝ × ℝ) : dot ω (Φ q) = q.1 := by
    rw [dot, ← hB0, ← B.repr_apply_apply]
    simp [Φ]
  have hmeas : Measurable (fun z : E => nn (f (dot ω z))) := by
    apply Measurable.ennreal_ofReal
    exact hf.comp (by unfold dot; fun_prop)
  have hpush : (∫⁻ u : Metric.sphere (0:E) 1, nn (f (dot ω (u:E)))
      ∂(volume : Measure E).toSphere) =
      ∫⁻ q : ℝ × ℝ in (Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi),
        nn (f q.1) ∂(volume : Measure ℝ).prod (volume : Measure ℝ) := by
    rw [← lintegral_map hmeas measurable_subtype_coe, ← hchart B,
      lintegral_map hmeas hΦ.measurable]
    apply lintegral_congr_ae
    filter_upwards with q
    rw [hdot]
  rw [hpush, setLIntegral_prod (fun q : ℝ × ℝ => nn (f q.1))
    ((hf.comp measurable_fst).ennreal_ofReal.aemeasurable)]
  simp only [lintegral_const, Measure.restrict_apply_univ]
  have hlen : (volume : Measure ℝ) (Set.Ioo (-Real.pi) Real.pi) = nn (2*Real.pi) := by
    rw [Real.volume_Ioo]
    congr 1
    ring
  rw [hlen]
  calc
    _ = nn (2*Real.pi) * ∫⁻ t : ℝ in Set.Ioo (-1) 1, nn (f t) := by
      rw [lintegral_mul_const' (nn (2*Real.pi)) (fun t : ℝ => nn (f t)) ENNReal.ofReal_ne_top]
      exact mul_comm _ _
    _ ≤ _ := mul_le_mul_right (lintegral_mono_set Set.Ioo_subset_Icc_self) _

end HFM.Static
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
namespace HFM.Static
theorem P04_scalar_quadratic_sqrt_log_integral :
  ∃ K : ℝ, 0 < K ∧ ∀ (a b δ : ℝ), 0 < b → 0 < δ →
  (∫⁻ t : ℝ in Set.Icc (-b) b,
    nn ((a^2+t^2)/Real.sqrt (δ^2+t^2))) ≤
    nn (K*(b^2+a^2*Real.log (1+b/δ))) := by
  refine ⟨4, by norm_num, ?_⟩
  intro a b δ hb hδ
  let f : ℝ → ℝ := fun t => (Real.sqrt (δ^2+t^2))⁻¹
  let g : ℝ → ℝ := fun t => (a^2+t^2)/Real.sqrt (δ^2+t^2)
  have hpos (t : ℝ) : 0 < δ^2+t^2 := by nlinarith [sq_pos_of_pos hδ, sq_nonneg t]
  have hspos (t : ℝ) : 0 < Real.sqrt (δ^2+t^2) := Real.sqrt_pos.mpr (hpos t)
  have hf : Continuous f := by
    apply Continuous.inv₀
    · fun_prop
    · intro t; exact (hspos t).ne'
  have hg : Continuous g := by
    apply Continuous.div
    · fun_prop
    · fun_prop
    · intro t; exact (hspos t).ne'
  have hd (t : ℝ) : HasDerivAt (fun t => Real.arsinh (t/δ)) (f t) t := by
    have h := (Real.hasDerivAt_arsinh (t/δ)).comp t ((hasDerivAt_id t).div_const δ)
    have hscale : Real.sqrt (1+(t/δ)^2) = Real.sqrt (δ^2+t^2)/δ := by
      rw [show 1+(t/δ)^2 = (δ^2+t^2)/δ^2 by field_simp]
      rw [Real.sqrt_div (hpos t).le, Real.sqrt_sq hδ.le]
    have he : (Real.sqrt (1+(t/δ)^2))⁻¹ * (1/δ) = f t := by
      dsimp [f]
      rw [hscale]
      field_simp
    simpa only [Function.comp_def, id_eq, he] using h
  have hI : (∫ t in (-b)..b, f t) = 2 * Real.arsinh (b/δ) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hf.intervalIntegrable _ _)]
    rw [neg_div, Real.arsinh_neg]
    ring
  have hq : 0 < b/δ := div_pos hb hδ
  have hsqrt : Real.sqrt (1+(b/δ)^2) ≤ 1+b/δ := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> nlinarith
  have hlog : Real.arsinh (b/δ) ≤ 2*Real.log (1+b/δ) := by
    unfold Real.arsinh
    calc
      Real.log (b/δ+Real.sqrt (1+(b/δ)^2)) ≤ Real.log ((1+b/δ)^2) :=
        Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (b/δ)])
      _ = _ := by rw [Real.log_pow]; norm_num
  have hIf : (∫ t in (-b)..b, f t) ≤ 4*Real.log (1+b/δ) := by rw [hI]; linarith
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc (-b) b) : g t ≤ a^2*f t+b := by
    have habs : |t| ≤ b := abs_le.mpr ht
    have hs : |t| ≤ Real.sqrt (δ^2+t^2) := by
      rw [← Real.sqrt_sq_eq_abs t]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg δ])
    have hsq : t^2 ≤ b*Real.sqrt (δ^2+t^2) := by
      calc
        t^2 = |t| * |t| := by nlinarith [sq_abs t]
        _ ≤ b*Real.sqrt (δ^2+t^2) := mul_le_mul habs hs (abs_nonneg t) hb.le
    calc
      g t = a^2*f t + t^2/Real.sqrt (δ^2+t^2) := by dsimp [g, f]; rw [add_div]; rfl
      _ ≤ _ := add_le_add le_rfl ((div_le_iff₀ (hspos t)).mpr hsq)
  have hab : -b ≤ b := by linarith
  have hmajor : Continuous (fun t => a^2*f t+b) := (continuous_const.mul hf).add continuous_const
  have hbound : (∫ t in (-b)..b, g t) ≤ 4*(b^2+a^2*Real.log (1+b/δ)) := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) hab (hg.intervalIntegrable _ _)
      (hmajor.intervalIntegrable _ _) hpoint
    rw [intervalIntegral.integral_add (f := fun t : ℝ => a^2*f t) (g := fun _ : ℝ => b)
      ((continuous_const.mul hf).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const] at hm
    have hmul := mul_le_mul_of_nonneg_left hIf (sq_nonneg a)
    simp only [smul_eq_mul] at hm
    nlinarith [sq_nonneg b]
  have hint : IntegrableOn g (Set.Icc (-b) b) := hg.integrableOn_Icc
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Icc (-b) b)] g :=
    Filter.Eventually.of_forall (fun t => by dsimp [g]; positivity)
  change (∫⁻ t : ℝ in Set.Icc (-b) b, ENNReal.ofReal (g t)) ≤ ENNReal.ofReal _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact hbound

end HFM.Static

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace HFM.Static.EnergyShell

/-- Closed-annulus transport for the actual unnormalized spherical measure. -/
theorem angular_radial_transport : ∀ (a : ℝ), 0 < a → a ≤ 1 →
    ∀ f : E → ℝ≥0∞, Measurable f → ∀ y : E,
    (∫⁻ x : E in {x | a ≤ ‖x-y‖ ∧ ‖x-y‖ ≤ 1},
      nn (‖x-y‖⁻¹^3) * f (unit (x-y))) =
      nn (Real.log a⁻¹) *
        ∫⁻ n : Metric.sphere (0:E) 1, f (n:E) ∂(volume : Measure E).toSphere := by
  intro a ha ha1 f hf y
  have hradial : (∫⁻ r : Ioi (0:ℝ), (Icc a 1).indicator (fun t : ℝ => nn (t⁻¹^3)) r ∂Measure.volumeIoiPow 2) = nn (Real.log a⁻¹) := by
    have hm : Measurable (fun r : Ioi (0:ℝ) => (Icc a 1).indicator (fun t : ℝ => nn (t⁻¹^3)) r) := by
      exact ((by unfold nn; fun_prop : Measurable (fun t : ℝ => nn (t⁻¹^3))).indicator measurableSet_Icc).comp measurable_subtype_coe
    rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm]
    have he : (fun r : Ioi (0:ℝ) => (ENNReal.ofReal (r.val ^ 2) * (Icc a 1).indicator (fun t : ℝ => nn (t⁻¹^3)) r)) =
        fun r : Ioi (0:ℝ) => (Icc a 1).indicator (fun t : ℝ => nn t⁻¹) r := by
      funext r
      by_cases hr : (r:ℝ) ∈ Icc a 1
      · simp only [indicator_of_mem hr]
        unfold nn
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        field_simp
      · simp [hr]
    change (∫⁻ r : Ioi (0:ℝ), (ENNReal.ofReal (r.val ^ 2) * (Icc a 1).indicator (fun t : ℝ => nn (t⁻¹^3)) r) ∂Measure.comap Subtype.val volume) = _
    rw [he, lintegral_subtype_comap measurableSet_Ioi, lintegral_indicator measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc]
    have hset : Icc a 1 ∩ Ioi (0:ℝ) = Icc a 1 := inter_eq_left.mpr (fun _ h => lt_of_lt_of_le ha h.1)
    rw [hset]
    have hc : ContinuousOn (fun t : ℝ => t⁻¹) (Icc a 1) :=
      continuousOn_id.inv₀ (fun t ht => ne_of_gt (lt_of_lt_of_le ha ht.1))
    change (∫⁻ t : ℝ in Icc a 1, ENNReal.ofReal t⁻¹) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact inv_nonneg.mpr (le_trans ha.le ht.1))]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha1, integral_inv_of_pos ha zero_lt_one]
    simp [nn]
  let R : Set.Ioi (0:ℝ) → ℝ≥0∞ := fun r => (Set.Icc a 1).indicator (fun t : ℝ => nn (t⁻¹^3)) r
  let G : E → ℝ≥0∞ := ({x : E | a ≤ ‖x‖ ∧ ‖x‖ ≤ 1}).indicator (fun x => nn (‖x‖⁻¹^3) * f (unit x))
  let P : Metric.sphere (0:E) 1 × Set.Ioi (0:ℝ) → ℝ≥0∞ := fun z => f (z.1:E) * R z.2
  have hRm : Measurable R := by
    exact ((by unfold nn; fun_prop : Measurable (fun t : ℝ => nn (t⁻¹^3))).indicator measurableSet_Icc).comp measurable_subtype_coe
  have hF : Measurable (fun n : Metric.sphere (0:E) 1 => f (n:E)) := hf.comp measurable_subtype_coe
  have heq (x : ({0}ᶜ : Set E)) : P (homeomorphUnitSphereProd E x) = G x := by
    simp only [P, R, homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
    by_cases hx : a ≤ ‖(x:E)‖ ∧ ‖(x:E)‖ ≤ 1
    · simp [G, Set.indicator, hx, unit, mul_comm]
    · simp [G, Set.indicator, hx]
  have hremove : (∫⁻ x : ({0}ᶜ : Set E), G x ∂Measure.comap Subtype.val volume) = ∫⁻ x : E, G x := by
    rw [lintegral_subtype_comap (measurableSet_singleton (0:E)).compl, restrict_compl_singleton]
  have hp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
    (Homeomorph.measurableEmbedding _) P
  have hpolar : (∫⁻ x : E, G x) =
      (∫⁻ n : Metric.sphere (0:E) 1, f (n:E) ∂(volume : Measure E).toSphere) * nn (Real.log a⁻¹) := by
    calc
      _ = ∫⁻ x : ({0}ᶜ : Set E), G x ∂Measure.comap Subtype.val volume := hremove.symm
      _ = ∫⁻ x : ({0}ᶜ : Set E), P (homeomorphUnitSphereProd E x) ∂Measure.comap Subtype.val volume :=
        lintegral_congr (fun x => (heq x).symm)
      _ = ∫⁻ z, P z ∂((volume : Measure E).toSphere.prod (Measure.volumeIoiPow 2)) := by
        simpa [E] using hp
      _ = _ := by
        rw [lintegral_prod_mul hF.aemeasurable hRm.aemeasurable]
        rw [hradial]
  have hsy : MeasurableSet {x : E | a ≤ ‖x-y‖ ∧ ‖x-y‖ ≤ 1} := by measurability
  rw [← lintegral_indicator hsy]
  have ht : ({x : E | a ≤ ‖x-y‖ ∧ ‖x-y‖ ≤ 1}).indicator
      (fun x => nn (‖x-y‖⁻¹^3) * f (unit (x-y))) = fun x : E => G (x-y) := by rfl
  rw [ht, lintegral_sub_right_eq_self, hpolar, mul_comm]

end HFM.Static.EnergyShell

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Static.EnergyShell

/-- Actual unnormalized Lebesgue-polar sphere measure, including q=0. -/
theorem beta_inverse_sphere_bound : ∃ C : ℝ, 0 < C ∧ ∀ q : E,
    (∫⁻ n : Metric.sphere (0 : E) 1,
      nn ((beta q (n : E))⁻¹) ∂(volume : Measure E).toSphere) ≤
      nn (C * L (γ q)) := by
  have hgamma (q : E) : 1 ≤ γ q := by
    unfold γ HFM.gamma HFM.bracket
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖q‖])
  have hpositive (q n : E) : 0 < beta q n := by
    unfold beta
    have hg : 0 < γ q := lt_of_lt_of_le zero_lt_one (hgamma q)
    positivity
  have hpoint (q n : E) : (beta q n)⁻¹ ≤ γ q := by
    have hg : 0 < γ q := lt_of_lt_of_le zero_lt_one (hgamma q)
    apply (inv_le_comm₀ (hpositive q n) hg).mpr
    unfold beta
    apply Real.le_sqrt_of_sq_le
    rw [inv_pow]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hsmall : ∀ q : E, ‖q‖ ≤ 1 →
      (∫⁻ n : Metric.sphere (0 : E) 1,
        nn ((beta q (n : E))⁻¹) ∂(volume : Measure E).toSphere) ≤
        nn 2 * (volume : Measure E).toSphere Set.univ := by
    intro q hq
    have hg2 : γ q ≤ 2 := by
      unfold γ HFM.gamma HFM.bracket
      apply Real.sqrt_le_iff.mpr
      constructor
      · norm_num
      · nlinarith [norm_nonneg q]
    calc
      _ ≤ ∫⁻ _n : Metric.sphere (0 : E) 1, nn (2 : ℝ) ∂(volume : Measure E).toSphere :=
        lintegral_mono (fun n => ENNReal.ofReal_le_ofReal (le_trans (hpoint q n) hg2))
      _ = _ := by simp
  have hzero :
      (∫⁻ n : Metric.sphere (0 : E) 1,
        nn ((beta (0 : E) (n : E))⁻¹) ∂(volume : Measure E).toSphere) =
        (volume : Measure E).toSphere Set.univ := by
    simp [beta,γ,HFM.gamma,HFM.bracket,v,HFM.velocity,dot,nn]
  have hlarge : ∃ C : ℝ, 0 < C ∧ ∀ q : E, 1 < ‖q‖ →
      (∫⁻ n : Metric.sphere (0 : E) 1,
        nn ((beta q (n : E))⁻¹) ∂(volume : Measure E).toSphere) ≤
        nn (C * L (γ q)) := by
    obtain ⟨K, hK, hlatitude⟩ := Lemma36_P04_sphere_latitude_pushforward
    obtain ⟨D, hD, hscalar⟩ := P04_scalar_quadratic_sqrt_log_integral
    refine ⟨4*K*D, by positivity, ?_⟩
    intro q hq
    have hqp : 0 < ‖q‖ := by linarith
    have hgp : 0 < γ q := lt_of_lt_of_le zero_lt_one (hgamma q)
    have hgsq : γ q ^ 2 = 1 + ‖q‖ ^ 2 := by
      unfold γ HFM.gamma HFM.bracket
      exact Real.sq_sqrt (by positivity)
    let δ := (γ q)⁻¹
    let ω := unit q
    let s := ‖q‖ / γ q
    have hδ : 0 < δ := inv_pos.mpr hgp
    have hω : ‖ω‖ = 1 := by
      dsimp [ω, unit]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hqp), inv_mul_cancel₀ hqp.ne']
    have hssq : (1:ℝ)/2 ≤ s^2 := by
      dsimp [s]
      rw [div_pow, le_div_iff₀ (sq_pos_of_pos hgp), hgsq]
      nlinarith
    have hdot (n : E) : dot (v q) n = s * dot ω n := by
      dsimp [v,HFM.velocity,dot,s,ω,unit]
      simp only [inner_smul_left, RCLike.conj_to_real]
      field_simp
    let f : ℝ → ℝ := fun t => 2 * ((1+t^2) / Real.sqrt (δ^2+t^2))
    have hden (t : ℝ) : 0 < Real.sqrt (δ^2+t^2) := by positivity
    have hf : Measurable f := by
      apply Measurable.const_mul
      apply Measurable.div
      · fun_prop
      · fun_prop
    have hfn (t : ℝ) : 0 ≤ f t := by dsimp [f]; positivity
    have hdom (n : E) : (beta q n)⁻¹ ≤ f (dot ω n) := by
      let t := dot ω n
      have hlow : Real.sqrt (δ^2+t^2)/2 ≤ beta q n := by
        unfold beta
        apply Real.le_sqrt_of_sq_le
        rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ δ^2+t^2), hdot]
        have hid : (γ q ^ 2)⁻¹ = δ^2 := by dsimp [δ]; rw [inv_pow]
        rw [hid, sq_abs, mul_pow]
        have hm := mul_le_mul_of_nonneg_right hssq (sq_nonneg t)
        change (δ^2+t^2)/2^2 ≤ δ^2+s^2*t^2
        nlinarith [sq_nonneg δ]
      have hinv : (beta q n)⁻¹ ≤ 2 / Real.sqrt (δ^2+t^2) := by
        calc
          _ ≤ (Real.sqrt (δ^2+t^2)/2)⁻¹ :=
            (inv_le_inv₀ (hpositive q n) (by positivity)).mpr hlow
          _ = _ := by field_simp
      dsimp [f]
      calc
        _ ≤ 2 / Real.sqrt (δ^2+t^2) := hinv
        _ ≤ 2 * ((1+t^2) / Real.sqrt (δ^2+t^2)) := by
          have := div_le_div_of_nonneg_right (show (1:ℝ) ≤ 1+t^2 by nlinarith [sq_nonneg t]) (hden t).le
          simpa only [div_eq_mul_inv, mul_one, one_mul] using (mul_le_mul_of_nonneg_left this (by norm_num : (0:ℝ) ≤ 2))
    have hscalar' : (∫⁻ t : ℝ in Set.Icc (-1) 1, nn (f t)) ≤
        nn (2 * D * (1 + Real.log (1 + γ q))) := by
      have hs := hscalar 1 1 δ (by norm_num) hδ
      have he : (fun t : ℝ => nn (f t)) = fun t => nn 2 * nn ((1+t^2)/Real.sqrt (δ^2+t^2)) := by
        funext t
        exact ENNReal.ofReal_mul (by norm_num)
      rw [he, lintegral_const_mul' _ _ (show nn (2:ℝ) ≠ ⊤ from ENNReal.ofReal_ne_top)]
      have hs' : (∫⁻ t : ℝ in Set.Icc (-1) 1, nn ((1+t^2)/Real.sqrt (δ^2+t^2))) ≤
          nn (D * (1+Real.log (1+γ q))) := by
        simpa [δ] using hs
      calc
        _ ≤ nn 2 * nn (D * (1+Real.log (1+γ q))) := mul_le_mul le_rfl hs' zero_le zero_le
        _ = _ := by
          unfold nn
          rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
          congr 1
          ring
    have hlog : 1+Real.log (1+γ q) ≤ 2*L (γ q) := by
      have hl := Real.log_nonneg (hgamma q)
      have hm := Real.log_le_log (by positivity : 0 < 1+γ q)
        (show 1+γ q ≤ 2*γ q by linarith [hgamma q])
      rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hgp.ne'] at hm
      have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      unfold L HFM.logWeight
      linarith
    calc
      _ ≤ ∫⁻ n : Metric.sphere (0 : E) 1, nn (f (dot ω (n:E))) ∂(volume : Measure E).toSphere :=
        lintegral_mono (fun n => ENNReal.ofReal_le_ofReal (hdom n))
      _ ≤ nn K * ∫⁻ t : ℝ in Set.Icc (-1) 1, nn (f t) := hlatitude ω hω f hf hfn
      _ ≤ nn K * nn (2*D*(1+Real.log (1+γ q))) := mul_le_mul le_rfl hscalar' zero_le zero_le
      _ = nn (K*(2*D*(1+Real.log (1+γ q)))) := (ENNReal.ofReal_mul hK.le).symm
      _ ≤ nn (4*K*D*L (γ q)) := by
        apply ENNReal.ofReal_le_ofReal
        nlinarith [mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2*K*D)]
  obtain ⟨C, hC, hc⟩ := hlarge
  let S := (volume : Measure E).toSphere.real Set.univ
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  have hSr : nn S = (volume : Measure E).toSphere Set.univ := by
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  refine ⟨C + 2 * S + 1, by positivity, ?_⟩
  intro q
  have hL : 1 ≤ L (γ q) := by
    unfold L HFM.logWeight
    have := Real.log_nonneg (hgamma q)
    linarith
  by_cases hq : ‖q‖ ≤ 1
  · calc
      _ ≤ nn 2 * (volume : Measure E).toSphere Set.univ := hsmall q hq
      _ = nn (2 * S) := by rw [← hSr]; exact (ENNReal.ofReal_mul (by norm_num)).symm
      _ ≤ nn ((C + 2 * S + 1) * L (γ q)) := by
        apply ENNReal.ofReal_le_ofReal
        nlinarith [mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ C + 2 * S + 1)]
  · exact le_trans (hc q (lt_of_not_ge hq)) (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 2 * S + 1) (by linarith)))

end HFM.Static.EnergyShell

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Static.EnergyShell

/-- Original y-then-x annulus integral of the actual extended Mk. -/
theorem angularMoment_annulus_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ), BoundedPhase g F → H g < ⊤ → ∀ k : ℕ,
      (∫⁻ y : E, ∫⁻ x : E in {x | eta k ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ 1},
        nn (‖x - y‖⁻¹ ^ 3) * angularMoment g k y (unit (x - y))) ≤
        nn (C * logScale k ^ 2 / scale k ^ 2) * energy g k := by
  have hscale (k : ℕ) : 1 ≤ scale k := by unfold scale; exact one_le_pow₀ (by norm_num)
  have hgp (q : E) : 0 < γ q := by unfold γ HFM.gamma HFM.bracket; positivity
  have hL (k : ℕ) : 1 ≤ logScale k := by
    unfold logScale L HFM.logWeight
    have := Real.log_nonneg (hscale k)
    linarith
  have hshell (k : ℕ) (q : E) (hq : q ∈ shell k) :
      L (γ q) / γ q ^ 2 ≤ 2 * logScale k / scale k ^ 2 := by
    have hsp : 0 < scale k := lt_of_lt_of_le zero_lt_one (hscale k)
    have hs : scale k ≤ γ q ∧ γ q < 2 * scale k := hq
    have hm := Real.log_le_log (hgp q) hs.2.le
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hsp.ne'] at hm
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    have hlower := Real.log_nonneg (hscale k)
    have hupper : L (γ q) ≤ 2 * logScale k := by simp only [logScale,L,HFM.logWeight] at *; linarith
    calc
      _ ≤ (2 * logScale k) / γ q ^ 2 := div_le_div_of_nonneg_right hupper (sq_nonneg _)
      _ ≤ _ := div_le_div_of_nonneg_left (by linarith [hL k]) (sq_pos_of_pos hsp)
        (by nlinarith [sq_nonneg (γ q - scale k)])
  obtain ⟨B, hB, hbeta⟩ := beta_inverse_sphere_bound
  obtain ⟨A, hA, heta⟩ := eta_properties
  have hangular (g : Density) (F : ℝ) (hg : BoundedPhase g F) (k : ℕ) :
      ∀ᵐ y : E, (∫⁻ n : Metric.sphere (0:E) 1,
        angularMoment g k y (n:E) ∂(volume : Measure E).toSphere) ≤
          nn (2*B*logScale k / scale k^2) * e (piece g k y) := by
    have hum : AEMeasurable (Function.uncurry g) ((volume : Measure E).prod volume) := by
      have hh := hg.measurable
      rw [Measure.volume_eq_prod] at hh
      exact hh
    filter_upwards [hum.aestronglyMeasurable.prodMk_left] with y hy
    have hsm : MeasurableSet (shell k) := shell_partition.1 k
    have hw : AEMeasurable (piece g k y) volume := hy.aemeasurable.indicator hsm
    have hwn (q : E) : 0 ≤ piece g k y q := by
      unfold piece
      exact Set.indicator_nonneg (fun q _ => hg.nonneg y q) q
    have hbetap (q n : E) : 0 < beta q n := by
      unfold beta
      have := hgp q
      positivity
    have hm : AEMeasurable (fun z : Metric.sphere (0:E) 1 × E =>
        nn (piece g k y z.2 / γ z.2) * nn ((beta z.2 (z.1:E))⁻¹))
        ((volume : Measure E).toSphere.prod volume) := by
      have hfirst : AEMeasurable (fun z : Metric.sphere (0:E) 1 × E => nn (piece g k y z.2 / γ z.2))
          ((volume : Measure E).toSphere.prod volume) :=
        (hw.div (by unfold γ HFM.gamma HFM.bracket; fun_prop : Measurable γ).aemeasurable).ennreal_ofReal.comp_snd
      have hm2 : Measurable (fun z : Metric.sphere (0:E) 1 × E => nn ((beta z.2 (z.1:E))⁻¹)) := by
        unfold nn beta v HFM.velocity dot γ HFM.gamma HFM.bracket
        fun_prop
      exact hfirst.mul hm2.aemeasurable
    have he (q n : E) : nn (piece g k y q / (γ q * beta q n)) =
        nn (piece g k y q / γ q) * nn ((beta q n)⁻¹) := by
      unfold nn
      rw [← ENNReal.ofReal_mul (div_nonneg (hwn q) (hgp q).le)]
      congr 1
      field_simp
    calc
      _ = ∫⁻ n : Metric.sphere (0:E) 1, ∫⁻ q : E,
          nn (piece g k y q / γ q) * nn ((beta q (n:E))⁻¹) ∂volume ∂(volume : Measure E).toSphere := by
        apply lintegral_congr
        intro n
        apply lintegral_congr
        intro q
        exact he q n
      _ = ∫⁻ q : E, ∫⁻ n : Metric.sphere (0:E) 1,
          nn (piece g k y q / γ q) * nn ((beta q (n:E))⁻¹) ∂(volume : Measure E).toSphere :=
        lintegral_lintegral_swap hm
      _ ≤ ∫⁻ q : E, nn (piece g k y q / γ q) * nn (B * L (γ q)) := by
        apply lintegral_mono
        intro q
        dsimp only
        rw [lintegral_const_mul' _ _ (show nn (piece g k y q / γ q) ≠ ⊤ from ENNReal.ofReal_ne_top)]
        exact mul_le_mul le_rfl (hbeta q) zero_le zero_le
      _ ≤ ∫⁻ q : E, nn (2*B*logScale k / scale k^2) * nn (γ q * piece g k y q) := by
        apply lintegral_mono
        intro q
        dsimp only
        unfold nn
        rw [← ENNReal.ofReal_mul (div_nonneg (hwn q) (hgp q).le),
          ← ENNReal.ofReal_mul (show 0 ≤ 2*B*logScale k/scale k^2 from
            div_nonneg (mul_nonneg (by positivity) (by linarith [hL k])) (sq_nonneg _))]
        apply ENNReal.ofReal_le_ofReal
        by_cases hq : q ∈ shell k
        · have hh := mul_le_mul_of_nonneg_left (hshell k q hq)
            (show 0 ≤ B * γ q * piece g k y q from mul_nonneg (mul_nonneg hB.le (hgp q).le) (hwn q))
          convert hh using 1 <;> first | rfl | field_simp
        · simp [piece, Set.indicator_of_notMem hq]
      _ = _ := by
        rw [lintegral_const_mul' _ _ (show nn (2*B*logScale k/scale k^2) ≠ ⊤ from ENNReal.ofReal_ne_top)]
        rfl
  have hpolar (g : Density) (F : ℝ) (hg : BoundedPhase g F) (k : ℕ) :
      (∫⁻ y : E, ∫⁻ x : E in {x | eta k ≤ ‖x-y‖ ∧ ‖x-y‖ ≤ 1},
        nn (‖x-y‖⁻¹^3) * angularMoment g k y (unit (x-y))) ≤
        nn (Real.log (eta k)⁻¹) *
          ∫⁻ y : E, ∫⁻ n : Metric.sphere (0:E) 1,
            angularMoment g k y (n:E) ∂(volume : Measure E).toSphere := by
    have htransport : ∀ (a : ℝ), 0 < a → a ≤ 1 → ∀ f : E → ℝ≥0∞,
        Measurable f → ∀ y : E,
        (∫⁻ x : E in {x | a ≤ ‖x-y‖ ∧ ‖x-y‖ ≤ 1}, nn (‖x-y‖⁻¹^3) * f (unit (x-y))) =
          nn (Real.log a⁻¹) * ∫⁻ n : Metric.sphere (0:E) 1, f (n:E) ∂(volume : Measure E).toSphere := by
      exact angular_radial_transport
    have hum : AEMeasurable (Function.uncurry g) ((volume : Measure E).prod volume) := by
      have hh := hg.measurable
      rw [Measure.volume_eq_prod] at hh
      exact hh
    have hmeas : ∀ᵐ y : E, Measurable (angularMoment g k y) := by
      filter_upwards [hum.aestronglyMeasurable.prodMk_left] with y hy
      have hsm : MeasurableSet (shell k) := shell_partition.1 k
      have hw : AEMeasurable (piece g k y) volume := hy.aemeasurable.indicator hsm
      let w := hw.mk (piece g k y)
      have hm : Measurable (fun z : E × E => nn (w z.2 / (γ z.2 * beta z.2 z.1))) := by
        apply Measurable.ennreal_ofReal
        apply Measurable.div
        · exact hw.measurable_mk.comp measurable_snd
        · simp only [beta,v,HFM.velocity,dot,γ,HFM.gamma,HFM.bracket]
          fun_prop
      have hh : angularMoment g k y = fun n : E => ∫⁻ q : E, nn (w q / (γ q * beta q n)) := by
        funext n
        apply lintegral_congr_ae
        filter_upwards [hw.ae_eq_mk] with q hq
        rw [hq]
      rw [hh]
      exact hm.lintegral_prod_right
    apply le_of_eq
    calc
      _ = ∫⁻ y : E, nn (Real.log (eta k)⁻¹) *
          ∫⁻ n : Metric.sphere (0:E) 1, angularMoment g k y (n:E) ∂(volume : Measure E).toSphere := by
        apply lintegral_congr_ae
        filter_upwards [hmeas] with y hy
        exact htransport (eta k) (heta k).1 (heta k).2.1 (angularMoment g k y) hy y
      _ = _ := by
        rw [lintegral_const_mul' _ _ (show nn (Real.log (eta k)⁻¹) ≠ ⊤ from ENNReal.ofReal_ne_top)]
  refine ⟨2*B*A, by positivity, ?_⟩
  intro g F hg _ k
  have hsp : 0 < scale k := lt_of_lt_of_le zero_lt_one (hscale k)
  have hlogp : 0 ≤ Real.log (eta k)⁻¹ := Real.log_nonneg ((one_le_inv₀ (heta k).1).mpr (heta k).2.1)
  have hb : (∫⁻ y : E, ∫⁻ n : Metric.sphere (0:E) 1,
      angularMoment g k y (n:E) ∂(volume : Measure E).toSphere) ≤
        nn (2*B*logScale k/scale k^2) * energy g k := by
    calc
      _ ≤ ∫⁻ y : E, nn (2*B*logScale k/scale k^2) * e (piece g k y) :=
        lintegral_mono_ae (hangular g F hg k)
      _ = _ := by rw [lintegral_const_mul' _ _ (show nn (2*B*logScale k/scale k^2) ≠ ⊤ from ENNReal.ofReal_ne_top)]; rfl
  calc
    _ ≤ _ := hpolar g F hg k
    _ ≤ nn (Real.log (eta k)⁻¹) * (nn (2*B*logScale k/scale k^2) * energy g k) :=
      mul_le_mul le_rfl hb zero_le zero_le
    _ = nn (Real.log (eta k)⁻¹ * (2*B*logScale k/scale k^2)) * energy g k := by
      unfold nn
      rw [← mul_assoc, ← ENNReal.ofReal_mul hlogp]
    _ ≤ _ := by
      apply mul_le_mul _ le_rfl zero_le zero_le
      apply ENNReal.ofReal_le_ofReal
      have hh := mul_le_mul_of_nonneg_right (heta k).2.2
        (show 0 ≤ 2*B*logScale k/scale k^2 by exact div_nonneg (mul_nonneg (by positivity) (by linarith [hL k])) (sq_nonneg _))
      calc
        _ ≤ (A*logScale k)*(2*B*logScale k/scale k^2) := hh
        _ = _ := by ring

end HFM.Static.EnergyShell

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace HFM.Static.EnergyShell
theorem P06_radial_annulus_integral (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
  (∫⁻ x : E in {x | a ≤ ‖x‖ ∧ ‖x‖ ≤ 1}, nn (‖x‖⁻¹ ^ 3)) =
    nn (3 * (volume : Measure E).real (Metric.ball 0 1) * Real.log a⁻¹) := by
  let f : ℝ → ℝ := (Icc a 1).indicator (fun r => r⁻¹ ^ 3)
  have hw : (fun r : ℝ => r ^ 2 * f r) = (Icc a 1).indicator (fun r => r⁻¹) := by
    funext r
    by_cases hr : r ∈ Icc a 1
    · have hr0 : r ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hr.1)
      simp only [f, indicator_of_mem hr]
      field_simp
    · simp [f, indicator_of_notMem hr]
  have hc : ContinuousOn (fun r : ℝ => r⁻¹) (Icc a 1) :=
    continuousOn_id.inv₀ (fun r hr => ne_of_gt (lt_of_lt_of_le ha hr.1))
  have hi : Integrable ((Icc a 1).indicator (fun r : ℝ => r⁻¹)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr hc.integrableOn_Icc
  have hrad : IntegrableOn (fun r : ℝ => r ^ 2 * f r) (Ioi 0) := by
    rw [hw]
    exact hi.integrableOn
  have hfi : Integrable (fun x : E => f ‖x‖) := by
    apply (integrable_fun_norm_addHaar (volume : Measure E)).mpr
    simpa [E] using hrad
  have hp := integral_fun_norm_addHaar (volume : Measure E) f
  simp only [E, finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub,
    smul_eq_mul, nsmul_eq_mul] at hp
  rw [hw] at hp
  have hright : (∫ r : ℝ in Ioi 0, (Icc a 1).indicator (fun r : ℝ => r⁻¹) r) =
      Real.log a⁻¹ := by
    rw [integral_indicator measurableSet_Icc]
    rw [Measure.restrict_restrict measurableSet_Icc]
    have hset : Icc a 1 ∩ Ioi 0 = Icc a 1 := inter_eq_left.mpr (fun r hr => lt_of_lt_of_le ha hr.1)
    rw [hset, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha1,
      integral_inv_of_pos ha zero_lt_one]
    simp
  rw [hright] at hp
  have heq : (fun x : E => f ‖x‖) =
      ({x : E | a ≤ ‖x‖ ∧ ‖x‖ ≤ 1}).indicator (fun x => ‖x‖⁻¹ ^ 3) := by
    funext x
    rfl
  have hm : MeasurableSet {x : E | a ≤ ‖x‖ ∧ ‖x‖ ≤ 1} := by measurability
  have hn : 0 ≤ᵐ[volume] fun x : E => f ‖x‖ := by
    filter_upwards with x
    dsimp [f]
    by_cases hx : ‖x‖ ∈ Icc a 1
    · simp only [indicator_of_mem hx]
      positivity
    · simp [hx]
  change (∫⁻ x : E in {x | a ≤ ‖x‖ ∧ ‖x‖ ≤ 1}, ENNReal.ofReal (‖x‖⁻¹ ^ 3)) = _
  rw [← lintegral_indicator hm]
  have he : ({x : E | a ≤ ‖x‖ ∧ ‖x‖ ≤ 1}).indicator (fun x => ENNReal.ofReal (‖x‖⁻¹ ^ 3)) =
      fun x : E => ENNReal.ofReal (f ‖x‖) := by
    funext x
    by_cases hx : a ≤ ‖x‖ ∧ ‖x‖ ≤ 1 <;> simp [f, indicator, mem_Icc, hx]
  rw [he, ← ofReal_integral_eq_lintegral_ofReal hfi hn, hp]
  congr 1
  norm_num
  ring
end HFM.Static.EnergyShell

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace HFM.Static.EnergyShell
/-- The same annulus and measure order with the actual shell energy slice. -/
theorem energy_annulus_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ), BoundedPhase g F → H g < ⊤ → ∀ k : ℕ,
      (∫⁻ y : E, ∫⁻ x : E in {x | eta k ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ 1},
        nn (‖x - y‖⁻¹ ^ 3) * e (piece g k y)) ≤
        nn (C * logScale k) * energy g k := by
  obtain ⟨B, hB, heta⟩ := eta_properties
  let V := (volume : Measure E).real (Metric.ball 0 1)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨3 * V * B + 1, by positivity, ?_⟩
  intro g F _ _ k
  obtain ⟨ha, ha1, hlog⟩ := heta k
  have hL : 0 ≤ logScale k := by
    unfold logScale L HFM.logWeight scale
    have h : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have := Real.log_nonneg h
    linarith
  have hbound : nn (3 * V * Real.log (eta k)⁻¹) ≤ nn ((3 * V * B + 1) * logScale k) := by
    apply ENNReal.ofReal_le_ofReal
    nlinarith [mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 3 * V)]
  have hinner (y : E) :
      (∫⁻ x : E in {x | eta k ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ 1}, nn (‖x - y‖⁻¹ ^ 3)) =
        nn (3 * V * Real.log (eta k)⁻¹) := by
    have hs : MeasurableSet {x : E | eta k ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ 1} := by measurability
    have hs0 : MeasurableSet {x : E | eta k ≤ ‖x‖ ∧ ‖x‖ ≤ 1} := by measurability
    rw [← lintegral_indicator hs]
    have he : ({x : E | eta k ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ 1}).indicator
        (fun x => nn (‖x - y‖⁻¹ ^ 3)) =
        fun x : E => ({z : E | eta k ≤ ‖z‖ ∧ ‖z‖ ≤ 1}).indicator
          (fun z => nn (‖z‖⁻¹ ^ 3)) (x - y) := by rfl
    rw [he, lintegral_sub_right_eq_self, lintegral_indicator hs0, P06_radial_annulus_integral (eta k) ha ha1]
  calc
    _ = ∫⁻ y : E, nn (3 * V * Real.log (eta k)⁻¹) * e (piece g k y) := by
      apply lintegral_congr
      intro y
      rw [lintegral_mul_const _ (by unfold nn; fun_prop), hinner]
    _ = nn (3 * V * Real.log (eta k)⁻¹) * energy g k := by
      rw [lintegral_const_mul' _ _ (show nn (3 * V * Real.log (eta k)⁻¹) ≠ ⊤ from ENNReal.ofReal_ne_top)]
      rfl
    _ ≤ _ := mul_le_mul hbound le_rfl zero_le zero_le
end HFM.Static.EnergyShell


namespace HFM.Static.EnergyShell
/-- Angular annulus cost in the same joint measure as the pair Cauchy estimate. -/
theorem angular_annulus_cost_product : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ), BoundedPhase g F → H g < ⊤ → ∀ k : ℕ,
      (∫⁻ z : E × E in annulus k,
        nn (‖z.1-z.2‖⁻¹)^3*angularMoment g k z.2 (unit (z.1-z.2))
        ∂((volume : Measure E).prod volume)) ≤
      nn (C*logScale k^2/scale k^2)*energy g k := by
  obtain ⟨C,hC,hbound⟩ := angularMoment_annulus_bound
  refine ⟨C,hC,?_⟩
  intro g F hg hH k
  have hr : Measurable (fun z : E × E => nn (‖z.1-z.2‖⁻¹)^3) := by
    unfold nn
    fun_prop
  have ha := angularMoment_joint_aemeasurable g F hg k
  rw [← lintegral_indicator (annulus_measurable k)]
  rw [lintegral_prod_symm ((annulus k).indicator (fun z : E × E =>
    nn (‖z.1-z.2‖⁻¹)^3*angularMoment g k z.2 (unit (z.1-z.2))))
    ((hr.aemeasurable.mul ha).indicator (annulus_measurable k))]
  have heq : (∫⁻ y : E, ∫⁻ x : E,
      (annulus k).indicator (fun z : E × E =>
        nn (‖z.1-z.2‖⁻¹)^3*angularMoment g k z.2 (unit (z.1-z.2))) (x,y)) =
      ∫⁻ y : E, ∫⁻ x : E in {x | eta k ≤ ‖x-y‖ ∧ ‖x-y‖ ≤ 1},
        nn (‖x-y‖⁻¹)^3*angularMoment g k y (unit (x-y)) := by
    apply lintegral_congr
    intro y
    change (∫⁻ x : E, {x : E | eta k ≤ ‖x-y‖ ∧ ‖x-y‖ ≤ 1}.indicator
      (fun x => nn (‖x-y‖⁻¹)^3*angularMoment g k y (unit (x-y))) x) = _
    rw [lintegral_indicator (by measurability)]
  rw [heq]
  have hpow (x y : E) : nn (‖x-y‖⁻¹^3) = nn (‖x-y‖⁻¹)^3 := by
    exact ENNReal.ofReal_pow (by positivity) 3
  simpa only [hpow] using hbound g F hg hH k
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell
/-- Same interaction as the verified triangular budget bundle. -/
def interaction (g : Density) (j k : ℕ) : ℝ≥0∞ :=
  nn (logScale k) * (∫⁻ x : E, ∫⁻ y : E,
    {z : E × E | ‖z.1-z.2‖ ≤ 1}.indicator
      (fun z => nn (‖z.1-z.2‖⁻¹)*pairKernel g j k z.1 z.2) (x,y))

theorem annulus_interaction_le (g : Density) (F : ℝ) (hg : BoundedPhase g F)
    (hH : H g < ⊤) (j k : ℕ) :
    nn (logScale k)*(∫⁻ z : E × E in annulus k,
      nn (‖z.1-z.2‖⁻¹)*pairKernel g j k z.1 z.2
      ∂((volume : Measure E).prod volume)) ≤ interaction g j k := by
  have hr : Measurable (fun z : E × E => nn (‖z.1-z.2‖⁻¹)) := by
    unfold nn
    fun_prop
  have hi := hr.aemeasurable.mul (pairKernel_joint_aemeasurable g F hg hH j k)
  have hm : MeasurableSet {z : E × E | ‖z.1-z.2‖ ≤ 1} := by measurability
  unfold interaction
  apply mul_le_mul' le_rfl
  calc
    _ ≤ ∫⁻ z : E × E in {z | ‖z.1-z.2‖ ≤ 1},
        nn (‖z.1-z.2‖⁻¹)*pairKernel g j k z.1 z.2
        ∂((volume : Measure E).prod volume) := lintegral_mono_set fun z hz => hz.2
    _ = _ := by
      rw [← lintegral_indicator hm]
      exact lintegral_prod ({z : E × E | ‖z.1-z.2‖ ≤ 1}.indicator
        (fun z => nn (‖z.1-z.2‖⁻¹)*pairKernel g j k z.1 z.2)) (hi.indicator hm)
end HFM.Static.EnergyShell

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators
namespace HFM.Static.EnergyShell
theorem phase_pair_integrand_swap (g : Density) (x y p q : E) :
    unit (y - x) = -unit (x - y) ∧
    nn (γ p * γ q / ‖x - y‖ *
      ‖proj (unit (x - y)) (v p - v q)‖ ^ 2 * g x p * g y q) =
    nn (γ q * γ p / ‖y - x‖ *
      ‖proj (unit (y - x)) (v q - v p)‖ ^ 2 * g y q * g x p) := by
  have hu : unit (y - x) = -unit (x - y) := by
    change ‖y - x‖⁻¹ • (y - x) = -(‖x - y‖⁻¹ • (x - y))
    rw [norm_sub_rev y x, show y - x = -(x - y) by abel, smul_neg]
  have hp (n a : E) : proj (-n) (-a) = -proj n a := by
    simp only [proj, dot, inner_neg_left, inner_neg_right, neg_neg, smul_neg]
    abel
  refine ⟨hu, ?_⟩
  rw [hu, show v q - v p = -(v p - v q) by abel, hp, norm_neg, norm_sub_rev y x]
  congr 1
  ring

end HFM.Static.EnergyShell

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators
namespace HFM.Static.EnergyShell
set_option maxHeartbeats 800000
theorem interaction_I1_swap (g : Density) (F : ℝ) (hg : BoundedPhase g F) :
    I₁ g = ∫⁻ x : E, ∫⁻ p : E, ∫⁻ y : E, ∫⁻ q : E,
      nn (γ p * γ q * L (γ q) / ‖x - y‖ *
        ‖proj (unit (x - y)) (v p - v q)‖ ^ 2 * g x p * g y q) := by
  let μ : Measure (E × E) := volume.prod volume
  let K (z w : E × E) :=
    nn (γ z.2 * γ w.2 * L (γ z.2) / ‖z.1-w.1‖ *
      ‖proj (unit (z.1-w.1)) (v z.2-v w.2)‖^2 * g z.1 z.2 * g w.1 w.2)
  have hga : AEMeasurable (fun z : (E × E) × (E × E) => g z.1.1 z.1.2) (μ.prod μ) :=
    hg.measurable.comp_fst
  have hgb : AEMeasurable (fun z : (E × E) × (E × E) => g z.2.1 z.2.2) (μ.prod μ) :=
    hg.measurable.comp_snd
  have hK : AEMeasurable (Function.uncurry K) (μ.prod μ) := by
    let T (z : (E × E) × (E × E)) :=
      γ z.1.2 * γ z.2.2 * L (γ z.1.2) / ‖z.1.1-z.2.1‖ *
        ‖proj (unit (z.1.1-z.2.1)) (v z.1.2-v z.2.2)‖^2
    have hT : Measurable T := by
      dsimp [T]
      simp only [L,proj,unit,v,γ,dot]
      first | (simp only [HFM.gamma, HFM.bracket, HFM.velocity, HFM.logWeight]; fun_prop) | fun_prop
    exact ENNReal.measurable_ofReal.comp_aemeasurable ((hT.aemeasurable.mul hga).mul hgb)
  have hright (z : E × E) : AEMeasurable (K z) μ := by
    have hg' : AEMeasurable (fun w : E × E => g w.1 w.2) μ := hg.measurable
    dsimp [K]
    simp only [nn, L, proj, unit, v, γ, dot]
    first | (simp only [HFM.gamma, HFM.bracket, HFM.velocity, HFM.logWeight]; fun_prop) | fun_prop
  have hleft (z : E × E) : AEMeasurable (fun w => K w z) μ := by
    have hg' : AEMeasurable (fun w : E × E => g w.1 w.2) μ := hg.measurable
    dsimp [K]
    simp only [nn, L, proj, unit, v, γ, dot]
    first | (simp only [HFM.gamma, HFM.bracket, HFM.velocity, HFM.logWeight]; fun_prop) | fun_prop
  have hpack (f : (E × E) → (E × E) → ℝ≥0∞)
      (hf : AEMeasurable (Function.uncurry f) (μ.prod μ))
      (hs : ∀ z, AEMeasurable (f z) μ) :
      (∫⁻ z, ∫⁻ w, f z w ∂μ ∂μ) =
        ∫⁻ x, ∫⁻ p, ∫⁻ y, ∫⁻ q, f (x,p) (y,q) := by
    have hi := hf.lintegral_prod_right'
    rw [show (∫⁻ z, ∫⁻ w, f z w ∂μ ∂μ) =
        ∫⁻ x, ∫⁻ p, ∫⁻ w, f (x,p) w ∂μ by exact lintegral_prod _ hi]
    apply lintegral_congr
    intro x
    apply lintegral_congr
    intro p
    exact lintegral_prod _ (hs (x,p))
  have hLp (p : E) : 0 ≤ L (γ p) := by
    have hγ : 1 ≤ γ p := by
      unfold γ HFM.gamma HFM.bracket
      have he := Real.sq_sqrt (show 0 ≤ 1+‖p‖^2 by positivity)
      have hp := Real.sqrt_nonneg (1+‖p‖^2)
      nlinarith [sq_nonneg ‖p‖]
    exact add_nonneg (by norm_num) (Real.log_nonneg hγ)
  have hpoint (x p y q : E) :
      K (y,q) (x,p) = nn (γ p * γ q * L (γ q) / ‖x-y‖ *
        ‖proj (unit (x-y)) (v p-v q)‖^2 * g x p * g y q) := by
    have hs := (phase_pair_integrand_swap g x y p q).2
    have hm := congrArg (fun a : ℝ≥0∞ => nn (L (γ q)) * a) hs.symm
    unfold nn at hm ⊢
    rw [← ENNReal.ofReal_mul (hLp q), ← ENNReal.ofReal_mul (hLp q)] at hm
    dsimp [K]
    unfold nn
    convert hm using 1 <;> congr 1 <;> ring
  calc
    I₁ g = ∫⁻ z, ∫⁻ w, K z w ∂μ ∂μ := (hpack K hK hright).symm
    _ = ∫⁻ z, ∫⁻ w, K w z ∂μ ∂μ := lintegral_lintegral_swap hK
    _ = ∫⁻ x, ∫⁻ p, ∫⁻ y, ∫⁻ q, K (y,q) (x,p) :=
      hpack (fun z w => K w z) hK.prod_swap hleft
    _ = _ := by
      apply lintegral_congr; intro x
      apply lintegral_congr; intro p
      apply lintegral_congr; intro y
      apply lintegral_congr; intro q
      exact hpoint x p y q
end HFM.Static.EnergyShell

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal BigOperators
namespace HFM.Static.EnergyShell
set_option maxHeartbeats 1200000
theorem triangular_interaction_budget :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Density) (F : ℝ), BoundedPhase g F →
      (∑' j : ℕ, ∑' k : {k : ℕ // j ≤ k}, interaction g j k.val) ≤ nn C * I₁ g := by
  refine ⟨1, by norm_num, ?_⟩
  intro g F hg
  let μ : Measure (E × E) := volume.prod volume
  have hsection {α β T : Type} [MeasurableSpace α] [MeasurableSpace β]
      [MeasurableSpace T] {ν : Measure α} {η : Measure β} [SFinite η]
      {f : α × β → T} (hf : AEMeasurable f (ν.prod η)) :
      ∀ᵐ x ∂ν, AEMeasurable (fun y => f (x,y)) η := by
    filter_upwards [Measure.ae_ae_of_ae_prod hf.ae_eq_mk] with x hx
    have hx' : (fun y => f (x,y)) =ᵐ[η] (fun y => hf.mk f (x,y)) := hx
    exact ((hf.measurable_mk.comp (measurable_prodMk_left (x := x))).aemeasurable).congr hx'.symm
  have hpack (f : (E × E) → (E × E) → ℝ≥0∞)
      (hf : AEMeasurable (Function.uncurry f) (μ.prod μ)) :
      (∫⁻ z, Function.uncurry f z ∂μ.prod μ) =
        ∫⁻ x, ∫⁻ y, ∫⁻ p, ∫⁻ q, f (x,y) (p,q) := by
    rw [lintegral_prod _ hf, lintegral_prod _ hf.lintegral_prod_right']
    have hs := Measure.ae_ae_of_ae_prod (hsection hf)
    apply lintegral_congr_ae
    filter_upwards [hs] with x hx
    apply lintegral_congr_ae
    filter_upwards [hx] with y hy
    exact lintegral_prod _ hy
  have hshuffle (f : (E × E) → (E × E) → ℝ≥0∞)
      (hf : AEMeasurable (Function.uncurry f) (μ.prod μ)) :
      (∫⁻ x, ∫⁻ y, ∫⁻ p, ∫⁻ q, f (x,y) (p,q)) =
        ∫⁻ x, ∫⁻ p, ∫⁻ y, ∫⁻ q, f (x,y) (p,q) := by
    have h1 := hf.comp_quasiMeasurePreserving
      (measurePreserving_prodAssoc μ (volume : Measure E) (volume : Measure E)).quasiMeasurePreserving
    have h2 := h1.lintegral_prod_right'
    have h3 := h2.comp_quasiMeasurePreserving
      (measurePreserving_prodAssoc (volume : Measure E) (volume : Measure E) (volume : Measure E)).symm.quasiMeasurePreserving
    apply lintegral_congr_ae
    filter_upwards [hsection h3] with x hx
    exact lintegral_lintegral_swap hx
  have hγ (p : E) : 0 ≤ γ p := Real.sqrt_nonneg _
  have hscale (j : ℕ) : 0 < scale j := by unfold scale; positivity
  have hlog (j : ℕ) : 0 ≤ logScale j := by
    unfold logScale L
    exact add_nonneg (by norm_num) (Real.log_nonneg (one_le_pow₀ (by norm_num)))
  have hpiece (j : ℕ) : AEMeasurable (Function.uncurry (piece g j)) μ := by
    have he : Function.uncurry (piece g j) = (Prod.snd ⁻¹' shell j).indicator (Function.uncurry g) := by
      funext z
      by_cases hz : z.2 ∈ shell j <;> simp [piece, Function.uncurry_def, Set.indicator, hz]
    rw [he]
    exact hg.measurable.indicator ((shell_partition.1 j).preimage measurable_snd)
  let A (j k : ℕ) (z w : E × E) := nn (γ w.1 * γ w.2 * logScale k / ‖z.1-z.2‖ *
    ‖proj (unit (z.1-z.2)) (v w.1-v w.2)‖^2 * piece g j z.1 w.1 * piece g k z.2 w.2)
  let B (z w : E × E) := nn (γ w.1 * γ w.2 * L (γ w.2) / ‖z.1-z.2‖ *
    ‖proj (unit (z.1-z.2)) (v w.1-v w.2)‖^2 * g z.1 w.1 * g z.2 w.2)
  have hfst : QuasiMeasurePreserving (Prod.fst : E × E → E) μ volume := Measure.quasiMeasurePreserving_fst
  have hsnd : QuasiMeasurePreserving (Prod.snd : E × E → E) μ volume := Measure.quasiMeasurePreserving_snd
  have hmaps₁ := MeasureTheory.QuasiMeasurePreserving.prodMap hfst hfst
  have hmaps₂ := MeasureTheory.QuasiMeasurePreserving.prodMap hsnd hsnd
  have hA (j k : ℕ) : AEMeasurable (Function.uncurry (A j k)) (μ.prod μ) := by
    have ha := (hpiece j).comp_quasiMeasurePreserving hmaps₁
    have hb := (hpiece k).comp_quasiMeasurePreserving hmaps₂
    let T (z : (E × E) × (E × E)) := γ z.2.1 * γ z.2.2 * logScale k / ‖z.1.1-z.1.2‖ *
      ‖proj (unit (z.1.1-z.1.2)) (v z.2.1-v z.2.2)‖^2
    have ht : Measurable T := by dsimp [T]; simp only [proj,unit,v,γ,dot]; first | (simp only [HFM.gamma, HFM.bracket, HFM.velocity, HFM.logWeight]; fun_prop) | fun_prop
    exact ((ht.aemeasurable.mul ha).mul hb).ennreal_ofReal
  have hB : AEMeasurable (Function.uncurry B) (μ.prod μ) := by
    have ha := hg.measurable.comp_quasiMeasurePreserving hmaps₁
    have hb := hg.measurable.comp_quasiMeasurePreserving hmaps₂
    let T (z : (E × E) × (E × E)) := γ z.2.1 * γ z.2.2 * L (γ z.2.2) / ‖z.1.1-z.1.2‖ *
      ‖proj (unit (z.1.1-z.1.2)) (v z.2.1-v z.2.2)‖^2
    have ht : Measurable T := by dsimp [T]; simp only [L,proj,unit,v,γ,dot]; first | (simp only [HFM.gamma, HFM.bracket, HFM.velocity, HFM.logWeight]; fun_prop) | fun_prop
    exact ((ht.aemeasurable.mul ha).mul hb).ennreal_ofReal
  have hsingle (z w : E × E) : (∑' j, ∑' k, A j k z w) ≤ B z w := by
    obtain ⟨_,hd,hcover⟩ := shell_partition
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (show w.1 ∈ ⋃ j, shell j by rw [hcover]; trivial)
    obtain ⟨l,hl⟩ := Set.mem_iUnion.mp (show w.2 ∈ ⋃ j, shell j by rw [hcover]; trivial)
    have hzj (j : ℕ) (hj : j ≠ i) : ∀ k, A j k z w = 0 := by
      have hn : w.1 ∉ shell j := fun h => Set.disjoint_left.mp (hd j i hj) h hi
      intro k
      simp [A,piece,Set.indicator_of_notMem hn,nn]
    have hzk (k : ℕ) (hk : k ≠ l) : A i k z w = 0 := by
      have hn : w.2 ∉ shell k := fun h => Set.disjoint_left.mp (hd k l hk) h hl
      simp [A,piece,Set.indicator_of_notMem hn,nn]
    rw [tsum_eq_single i (fun j hj => by simp [hzj j hj]), tsum_eq_single l hzk]
    have hweight : logScale l ≤ L (γ w.2) := by
      exact add_le_add_right (Real.log_le_log (hscale l) hl.1) 1 |>.trans_eq (by simp [L,HFM.logWeight])
    apply ENNReal.ofReal_le_ofReal
    simp only [piece,Set.indicator_of_mem hi,Set.indicator_of_mem hl]
    gcongr
    · exact hg.nonneg _ _
    · exact hg.nonneg _ _
    · exact mul_nonneg (hγ _) (hγ _)
  have hinter (j k : ℕ) : interaction g j k ≤ ∫⁻ z, Function.uncurry (A j k) z ∂μ.prod μ := by
    rw [hpack (A j k) (hA j k)]
    unfold interaction
    calc
      _ ≤ nn (logScale k) * (∫⁻ x, ∫⁻ y, nn (‖x-y‖⁻¹) * pairKernel g j k x y) := by
        gcongr with x y
        exact Set.indicator_le_self _ _ (x,y)
      _ = _ := by
        rw [← lintegral_const_mul' (nn (logScale k)) _ ENNReal.ofReal_ne_top]
        apply lintegral_congr; intro x
        rw [← lintegral_const_mul' (nn (logScale k)) _ ENNReal.ofReal_ne_top]
        apply lintegral_congr; intro y
        unfold pairKernel pairShell
        rw [← mul_assoc]
        have hc : nn (logScale k) * nn (‖x-y‖⁻¹) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
        rw [← lintegral_const_mul' (nn (logScale k) * nn (‖x-y‖⁻¹)) _ hc]
        apply lintegral_congr; intro p
        rw [← lintegral_const_mul' (nn (logScale k) * nn (‖x-y‖⁻¹)) _ hc]
        apply lintegral_congr; intro q
        dsimp [A]
        unfold nn
        rw [← ENNReal.ofReal_mul (hlog k), ← ENNReal.ofReal_mul (mul_nonneg (hlog k) (inv_nonneg.mpr (norm_nonneg _)))]
        congr 1
        ring
  calc
    _ ≤ ∑' j : ℕ, ∑' k : ℕ, interaction g j k := ENNReal.tsum_le_tsum fun j =>
      ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _
    _ ≤ ∑' j : ℕ, ∑' k : ℕ, ∫⁻ z, Function.uncurry (A j k) z ∂μ.prod μ :=
      ENNReal.tsum_le_tsum fun j => ENNReal.tsum_le_tsum fun k => hinter j k
    _ = ∫⁻ z, ∑' j : ℕ, ∑' k : ℕ, Function.uncurry (A j k) z ∂μ.prod μ := by
      simp_rw [← lintegral_tsum (fun k => hA _ k)]
      exact (lintegral_tsum (fun j => AEMeasurable.tsum (hA j))).symm
    _ ≤ ∫⁻ z, Function.uncurry B z ∂μ.prod μ := lintegral_mono (fun z => hsingle z.1 z.2)
    _ = I₁ g := by
      rw [hpack B hB, hshuffle B hB, interaction_I1_swap g F hg]
    _ = nn 1 * I₁ g := by simp [nn]
end HFM.Static.EnergyShell


noncomputable section
open MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace HFM.Static.EnergyShell

theorem pointwise_piece_tsum (g : Density) :
    ∀ x p, (∑' j : ℕ, nn (piece g j x p)) = nn (g x p) := by
  obtain ⟨_,hd,hcover⟩ := shell_partition
  intro x p
  have hp : p ∈ ⋃ j : ℕ, shell j := by rw [hcover]; exact Set.mem_univ p
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hp
  calc
    _ = nn (piece g j x p) := tsum_eq_single j (fun i hij => by
      have hi : p ∉ shell i := fun h => Set.disjoint_left.mp (hd i j hij) h hj
      simp [piece,Set.indicator_of_notMem hi,nn])
    _ = nn (g x p) := by simp [piece,Set.indicator_of_mem hj]

end HFM.Static.EnergyShell

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace HFM.Static.EnergyShell

theorem shell_energy_tsum (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) :
    (∑' j : ℕ, energy g j) = H g := by
  have _ := hH
  have hm := shell_partition.1
  have hγ : Measurable γ := by unfold γ HFM.gamma HFM.bracket; fun_prop
  have hγn (p : E) : 0 ≤ γ p := Real.sqrt_nonneg _
  have hgphase : AEMeasurable (Function.uncurry g) (volume.prod volume) := by
    have hh := hg.measurable
    rw [Measure.volume_eq_prod] at hh
    exact hh
  let f : ℕ → E × E → ℝ≥0∞ := fun j q => nn (γ q.2 * piece g j q.1 q.2)
  have hf (j : ℕ) : AEMeasurable (f j) (volume.prod volume) := by
    have hs : MeasurableSet {q : E × E | q.2 ∈ shell j} := (hm j).preimage measurable_snd
    have hp : AEMeasurable (fun q : E × E => piece g j q.1 q.2) (volume.prod volume) := by
      convert hgphase.indicator hs using 1
      funext q
      by_cases hq : q.2 ∈ shell j <;> simp [piece,Set.indicator,hq,Function.uncurry]
    exact ENNReal.measurable_ofReal.comp_aemeasurable ((hγ.comp measurable_snd).aemeasurable.mul hp)
  have he (j : ℕ) : energy g j = ∫⁻ q : E × E, f j q ∂(volume.prod volume) := by
    rw [lintegral_prod _ (hf j)]
    rfl
  have hsum (q : E × E) : (∑' j : ℕ, f j q) = nn (γ q.2 * g q.1 q.2) := by
    calc
      _ = ∑' j : ℕ, nn (γ q.2)*nn (piece g j q.1 q.2) := by
        congr 1
        funext j
        exact ENNReal.ofReal_mul (hγn q.2)
      _ = nn (γ q.2)*(∑' j : ℕ, nn (piece g j q.1 q.2)) := ENNReal.tsum_mul_left
      _ = nn (γ q.2)*nn (g q.1 q.2) := by rw [pointwise_piece_tsum g q.1 q.2]
      _ = _ := (ENNReal.ofReal_mul (hγn q.2)).symm
  have hbase : AEMeasurable (fun q : E × E => nn (γ q.2 * g q.1 q.2)) (volume.prod volume) :=
    ENNReal.measurable_ofReal.comp_aemeasurable ((hγ.comp measurable_snd).aemeasurable.mul hgphase)
  calc
    _ = ∑' j : ℕ, ∫⁻ q : E × E, f j q ∂(volume.prod volume) := by simp only [he]
    _ = ∫⁻ q : E × E, ∑' j : ℕ, f j q ∂(volume.prod volume) := (lintegral_tsum hf).symm
    _ = ∫⁻ q : E × E, nn (γ q.2*g q.1 q.2) ∂(volume.prod volume) := lintegral_congr hsum
    _ = H g := by rw [lintegral_prod _ hbase]; rfl

end HFM.Static.EnergyShell

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace HFM.Static.EnergyShell

theorem shell_logarithmic_energy_budget (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) :
    ∀ r : ℕ, r = 1 ∨ r = 2 →
      (∑' j : ℕ, nn (logScale j ^ r) * energy g j) ≤ Y g r := by
  have _ := hH
  intro r hr
  have _ := hr
  obtain ⟨hm,hd,hcover⟩ := shell_partition
  have hγ : Measurable γ := by unfold γ HFM.gamma HFM.bracket; fun_prop
  have hgphase : AEMeasurable (Function.uncurry g) (volume.prod volume) := by
    have hh := hg.measurable
    rw [Measure.volume_eq_prod] at hh
    exact hh
  let f : ℕ → E × E → ℝ≥0∞ := fun j q => nn (logScale j^r)*nn (γ q.2*piece g j q.1 q.2)
  have hfbase (j : ℕ) : AEMeasurable (fun q : E × E => nn (γ q.2*piece g j q.1 q.2)) (volume.prod volume) := by
    have hs : MeasurableSet {q : E × E | q.2 ∈ shell j} := (hm j).preimage measurable_snd
    have hp : AEMeasurable (fun q : E × E => piece g j q.1 q.2) (volume.prod volume) := by
      convert hgphase.indicator hs using 1
      funext q
      by_cases hq : q.2 ∈ shell j <;> simp [piece,Set.indicator,hq,Function.uncurry]
    exact ENNReal.measurable_ofReal.comp_aemeasurable ((hγ.comp measurable_snd).aemeasurable.mul hp)
  have hf (j : ℕ) : AEMeasurable (f j) (volume.prod volume) :=
    aemeasurable_const.mul (hfbase j)
  have he (j : ℕ) : nn (logScale j^r)*energy g j = ∫⁻ q : E × E, f j q ∂(volume.prod volume) := by
    dsimp only [f, nn]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    exact (lintegral_prod _ (hfbase j)).symm
  have hsum (q : E × E) : (∑' j : ℕ, f j q) ≤ nn ((γ q.2*L (γ q.2)^r)*g q.1 q.2) := by
    have hp : q.2 ∈ ⋃ j : ℕ, shell j := by rw [hcover]; exact Set.mem_univ _
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hp
    have hsingle : (∑' i : ℕ, f i q)=f j q := tsum_eq_single j (fun i hij => by
      have hi : q.2 ∉ shell i := fun h => Set.disjoint_left.mp (hd i j hij) h hj
      simp [f,piece,Set.indicator_of_notMem hi,nn])
    rw [hsingle]
    have hs1 : 1 ≤ scale j := one_le_pow₀ (by norm_num : (1:ℝ)≤2)
    have hsp : 0 < scale j := lt_of_lt_of_le zero_lt_one hs1
    have hgp : 0 < γ q.2 := hsp.trans_le hj.1
    have hlog : logScale j ≤ L (γ q.2) := by
      change 1+Real.log (scale j) ≤ 1+Real.log (γ q.2)
      exact add_le_add_right (Real.log_le_log hsp hj.1) _
    have hlogn : 0 ≤ logScale j := by
      have hl := Real.log_nonneg hs1
      change 0 ≤ 1+Real.log (scale j)
      linarith
    have hpow : logScale j^r ≤ L (γ q.2)^r := pow_le_pow_left₀ hlogn hlog r
    have hn : 0 ≤ L (γ q.2)^r := pow_nonneg (hlogn.trans hlog) _
    calc
      f j q = nn (logScale j^r)*nn (γ q.2*g q.1 q.2) := by simp only [f,piece,Set.indicator_of_mem hj]
      _ ≤ nn (L (γ q.2)^r)*nn (γ q.2*g q.1 q.2) := mul_le_mul_left (ENNReal.ofReal_le_ofReal hpow) _
      _ = nn ((L (γ q.2)^r)*(γ q.2*g q.1 q.2)) := (ENNReal.ofReal_mul hn).symm
      _ = _ := by congr 1; ring
  have hbase : AEMeasurable (fun q : E × E => nn ((γ q.2*L (γ q.2)^r)*g q.1 q.2)) (volume.prod volume) := by
    have hw : Measurable (fun q : E × E => γ q.2*L (γ q.2)^r) := by unfold γ HFM.gamma HFM.bracket L HFM.logWeight; fun_prop
    exact ENNReal.measurable_ofReal.comp_aemeasurable (hw.aemeasurable.mul hgphase)
  calc
    _ = ∑' j : ℕ, ∫⁻ q : E × E, f j q ∂(volume.prod volume) := by simp only [he]
    _ = ∫⁻ q : E × E, ∑' j : ℕ, f j q ∂(volume.prod volume) := (lintegral_tsum hf).symm
    _ ≤ ∫⁻ q : E × E, nn ((γ q.2*L (γ q.2)^r)*g q.1 q.2) ∂(volume.prod volume) := lintegral_mono hsum
    _ = Y g r := by rw [lintegral_prod _ hbase]; rfl

end HFM.Static.EnergyShell

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators
namespace HFM.Static.EnergyShell

theorem shell_log_sum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (j k : ℕ) (p q : E), j ≤ k →
      p ∈ shell j → q ∈ shell k → L (γ p) + L (γ q) ≤ C * logScale k := by
  refine ⟨6, by norm_num, ?_⟩
  intro j k p q hjk hp hq
  have hs : 1 ≤ scale k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hsp : 0 < scale k := lt_of_lt_of_le zero_lt_one hs
  have hmono : scale j ≤ scale k := by
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjk
  have hgp : 0 < γ p := lt_of_lt_of_le (pow_pos (by norm_num : (0 : ℝ) < 2) j : (0 : ℝ) < scale j) hp.1
  have hgq : 0 < γ q := lt_of_lt_of_le hsp hq.1
  have hpbound : γ p ≤ 2 * scale k := le_trans (le_of_lt hp.2) (by linarith)
  have hqbound : γ q ≤ 2 * scale k := le_of_lt hq.2
  have hlogp := Real.log_le_log hgp hpbound
  have hlogq := Real.log_le_log hgq hqbound
  have heq : Real.log (2 * scale k) = Real.log 2 + Real.log (scale k) :=
    Real.log_mul (by norm_num) (ne_of_gt hsp)
  have hlog : 0 ≤ Real.log (scale k) := Real.log_nonneg hs
  have htwo : Real.log 2 ≤ 2 := Real.log_le_self (by norm_num)
  dsimp [L,HFM.logWeight,logScale] at *
  rw [heq] at hlogp hlogq
  linarith

end HFM.Static.EnergyShell
noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators
namespace HFM.Static.EnergyShell

theorem shell_log_difference_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (j k : ℕ) (p q : E), j ≤ k →
      p ∈ shell j → q ∈ shell k →
      |L (γ p) - L (γ q)| ≤ C * (1 + (k - j : ℕ)) := by
  refine ⟨2, by norm_num, ?_⟩
  intro j k p q hjk hp hq
  have bounds : ∀ (i : ℕ) (z : E), z ∈ shell i →
      (i : ℝ) * Real.log 2 ≤ Real.log (γ z) ∧
      Real.log (γ z) ≤ (i + 1 : ℝ) * Real.log 2 := by
    intro i z hz
    have hs : 0 < scale i := pow_pos (by norm_num : (0 : ℝ) < 2) i
    have hg : 0 < γ z := lt_of_lt_of_le hs hz.1
    have hlo := Real.log_le_log hs hz.1
    have hhi := Real.log_le_log hg (le_of_lt hz.2)
    have heq : Real.log (2 * scale i) = Real.log 2 + Real.log (scale i) :=
      Real.log_mul (by norm_num) (ne_of_gt hs)
    rw [heq] at hhi
    simp only [scale, Real.log_pow] at hlo hhi
    constructor
    · exact hlo
    · nlinarith
  obtain ⟨hpl, hpu⟩ := bounds j p hp
  obtain ⟨hql, hqu⟩ := bounds k q hq
  have hcast : (k : ℝ) - (j : ℝ) = ((k-j : ℕ) : ℝ) := by
    rw [Nat.cast_sub hjk]
  have hd : (0 : ℝ) ≤ ((k-j : ℕ) : ℝ) := by positivity
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl2 : Real.log 2 ≤ 2 := Real.log_le_self (by norm_num)
  have hprod : (1 + ((k-j : ℕ) : ℝ)) * Real.log 2 ≤
      2 * (1 + ((k-j : ℕ) : ℝ)) := by nlinarith
  apply abs_le.mpr
  dsimp [L,HFM.logWeight]
  constructor <;> nlinarith

end HFM.Static.EnergyShell
noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators
namespace HFM.Static.EnergyShell

theorem shell_PhiPrime_difference_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (j k : ℕ) (p q : E), j ≤ k →
      p ∈ shell j → q ∈ shell k →
      |Φprime p - Φprime q| ≤ C * (1 + (k - j : ℕ)) * logScale k := by
  obtain ⟨A, hA, hsum⟩ := shell_log_sum_bound
  obtain ⟨B, hB, hdiff⟩ := shell_log_difference_bound
  refine ⟨B * (A + 2), by positivity, ?_⟩
  intro j k p q hjk hp hq
  have hs : 1 ≤ logScale k := by
    have hscale : 1 ≤ scale k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have := Real.log_nonneg hscale
    dsimp [logScale,L,HFM.logWeight]
    linarith
  have nonneg : ∀ i z, z ∈ shell i → 0 ≤ L (γ z) := by
    intro i z hz
    have hscale : (1 : ℝ) ≤ scale i := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hlog := Real.log_nonneg (le_trans hscale hz.1)
    dsimp [L,HFM.logWeight]
    linarith
  have hp0 := nonneg j p hp
  have hq0 := nonneg k q hq
  have hf : 0 ≤ L (γ p) + L (γ q) + 2 := by linarith
  have hsum' : L (γ p) + L (γ q) + 2 ≤ (A + 2) * logScale k := by
    have := hsum j k p q hjk hp hq
    nlinarith
  have hdiff' := hdiff j k p q hjk hp hq
  have hfactor : Φprime p - Φprime q =
      (L (γ p) - L (γ q)) * (L (γ p) + L (γ q) + 2) := by
    dsimp [Φprime]
    ring
  rw [hfactor, abs_mul, abs_of_nonneg hf]
  calc
    _ ≤ (B * (1 + ((k-j : ℕ) : ℝ))) * ((A+2) * logScale k) :=
      mul_le_mul hdiff' hsum' hf (by positivity)
    _ = B * (A+2) * (1 + ((k-j : ℕ) : ℝ)) * logScale k := by ring

end HFM.Static.EnergyShell

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Static.EnergyShell

/-- Fixed shell-gap Cauchy summation from the actual triangular interaction
budget and actual logarithmic moment, with extended factors throughout. -/
theorem fixed_gap_square_sum : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ), BoundedPhase g F → H g < ⊤ →
    ∀ (m r : ℕ), r = 1 ∨ r = 2 →
    (∑' j : ℕ, (nn (logScale (j+m)^r)*energy g (j+m)*interaction g j (j+m))^(1/(2:ℝ)))^2 ≤
      nn C*Y g r*I₁ g := by
  obtain ⟨C,hC,hbudget⟩ := triangular_interaction_budget
  refine ⟨C,hC,?_⟩
  intro g F hg hH m r hr
  let b := fun j => nn (logScale (j+m)^r)*energy g (j+m)
  let c := fun j => interaction g j (j+m)
  let a := fun j => (b j*c j)^(1/(2:ℝ))
  have hb : (∑' j, b j) ≤ Y g r := by
    exact (ENNReal.tsum_comp_le_tsum_of_injective (f := fun j : ℕ => j+m)
      (fun i j h => Nat.add_right_cancel h)
      (fun j => nn (logScale j^r)*energy g j)).trans
      (shell_logarithmic_energy_budget g F hg hH r hr)
  have hc : (∑' j, c j) ≤ nn C*I₁ g := by
    apply le_trans (ENNReal.tsum_le_tsum fun j => ?_) (hbudget g F hg)
    exact ENNReal.le_tsum (f := fun k : {k : ℕ // j ≤ k} => interaction g j k.val)
      ⟨j+m, by omega⟩
  have hpoint (j : ℕ) : a j^2 ≤ (1:ℝ≥0∞)*b j*c j := by
    dsimp [a]
    rw [one_mul]
    exact le_of_eq (by simpa [one_div] using
      ENNReal.rpow_inv_natCast_pow (n := 2) (by decide) (b j*c j))
  have hh := SensitiveShell.tsum_square_bound a b c 1 hpoint
  calc
    _ ≤ (1:ℝ≥0∞)*(∑' j, b j)*(∑' j, c j) := hh
    _ ≤ (1:ℝ≥0∞)*Y g r*(nn C*I₁ g) := mul_le_mul' (mul_le_mul' le_rfl hb) hc
    _ = _ := by ring
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell

def densityAnnulus (g : Density) (j k : ℕ) : ℝ≥0∞ :=
  ∫⁻ z : E × E in annulus k,
    nn (‖z.1-z.2‖⁻¹)^2*(ρ (piece g j z.1)*ρ (piece g k z.2))
    ∂((volume : Measure E).prod volume)

theorem density_annulus_square_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ), BoundedPhase g F → H g < ⊤ → ∀ j k : ℕ,
      densityAnnulus g j k ^ 2 ≤
        nn (C*F*(scale j/scale k)^2*logScale k)*energy g k*interaction g j k := by
  obtain ⟨A,hA,hcauchy⟩ := density_annulus_cauchy
  obtain ⟨B,hB,hangular⟩ := angular_annulus_cost_product
  refine ⟨A*B,by positivity,?_⟩
  intro g F hg hH j k
  have hF : 0 ≤ F := (hg.nonneg 0 0).trans (hg.bound 0 0)
  have hP : 0 < scale j := by unfold scale; positivity
  have hQ : 0 < scale k := by unfold scale; positivity
  have hL : 0 < logScale k := by
    have hs : 1 ≤ scale k := by unfold scale; exact one_le_pow₀ (by norm_num)
    have hh := Real.log_nonneg hs
    unfold logScale L HFM.logWeight
    linarith
  have hL0 : nn (logScale k) ≠ 0 := by
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hL)
  have hLt : nn (logScale k) ≠ ⊤ := ENNReal.ofReal_ne_top
  let X := ∫⁻ z : E × E in annulus k,
    nn (‖z.1-z.2‖⁻¹)*pairKernel g j k z.1 z.2
    ∂((volume : Measure E).prod volume)
  let Z := ∫⁻ z : E × E in annulus k,
    nn (‖z.1-z.2‖⁻¹)^3*angularMoment g k z.2 (unit (z.1-z.2))
    ∂((volume : Measure E).prod volume)
  have hc : densityAnnulus g j k^2 ≤ (nn A*nn F*nn (scale j^2))*X*Z :=
    hcauchy g F hg hH j k
  have hx : nn (logScale k)*X ≤ interaction g j k :=
    annulus_interaction_le g F hg hH j k
  have hz : Z ≤ nn (B*logScale k^2/scale k^2)*energy g k :=
    hangular g F hg hH k
  have hcoef : (nn A*nn F*nn (scale j^2))*nn (B*logScale k^2/scale k^2) =
      nn (logScale k)*nn ((A*B)*F*(scale j/scale k)^2*logScale k) := by
    unfold nn
    rw [← ENNReal.ofReal_mul hA.le,
      ← ENNReal.ofReal_mul (mul_nonneg hA.le hF),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ A*F*scale j^2),
      ← ENNReal.ofReal_mul hL.le]
    congr 1
    field_simp [hQ.ne'] <;> ring
  apply (ENNReal.mul_le_mul_iff_right hL0 hLt).mp
  calc
    _ ≤ nn (logScale k)*((nn A*nn F*nn (scale j^2))*X*Z) :=
      mul_le_mul' le_rfl hc
    _ = (nn A*nn F*nn (scale j^2))*(nn (logScale k)*X)*Z := by ring
    _ ≤ (nn A*nn F*nn (scale j^2))*interaction g j k*
        (nn (B*logScale k^2/scale k^2)*energy g k) :=
      mul_le_mul' (mul_le_mul' le_rfl hx) hz
    _ = nn (logScale k)*(nn ((A*B)*F*(scale j/scale k)^2*logScale k)*
        energy g k*interaction g j k) := by
      calc
        _ = ((nn A*nn F*nn (scale j^2))*nn (B*logScale k^2/scale k^2))*
            energy g k*interaction g j k := by ring
        _ = _ := by rw [hcoef]; ring
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell
theorem shell_energy_aemeasurable (g : Density) (F : ℝ) (hg : BoundedPhase g F) (k : ℕ) :
    AEMeasurable (fun y => e (piece g k y)) volume := by
  have hgm : AEMeasurable (Function.uncurry g) ((volume : Measure E).prod volume) := by
    have hh := hg.measurable
    rw [Measure.volume_eq_prod] at hh
    exact hh
  have hp : AEMeasurable (Function.uncurry (piece g k)) ((volume : Measure E).prod volume) :=
    hgm.indicator ((shell_partition.1 k).preimage measurable_snd)
  have hγ : Measurable (fun z : E × E => γ z.2) := by
    unfold γ HFM.gamma HFM.bracket
    fun_prop
  exact ((hγ.aemeasurable.mul hp).ennreal_ofReal).lintegral_prod_right'

theorem energy_annulus_cost_product : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ), BoundedPhase g F → H g < ⊤ → ∀ k : ℕ,
      (∫⁻ z : E × E in annulus k,
        nn (‖z.1-z.2‖⁻¹)^3*e (piece g k z.2)
        ∂((volume : Measure E).prod volume)) ≤
      nn (C*logScale k)*energy g k := by
  obtain ⟨C,hC,hbound⟩ := energy_annulus_bound
  refine ⟨C,hC,?_⟩
  intro g F hg hH k
  have hr : Measurable (fun z : E × E => nn (‖z.1-z.2‖⁻¹)^3) := by
    unfold nn
    fun_prop
  have he := (shell_energy_aemeasurable g F hg k).comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E)) (ν := (volume : Measure E)))
  rw [← lintegral_indicator (annulus_measurable k)]
  rw [lintegral_prod_symm ((annulus k).indicator (fun z : E × E =>
    nn (‖z.1-z.2‖⁻¹)^3*e (piece g k z.2)))
    ((hr.aemeasurable.mul he).indicator (annulus_measurable k))]
  have heq : (∫⁻ y : E, ∫⁻ x : E,
      (annulus k).indicator (fun z : E × E =>
        nn (‖z.1-z.2‖⁻¹)^3*e (piece g k z.2)) (x,y)) =
      ∫⁻ y : E, ∫⁻ x : E in {x | eta k ≤ ‖x-y‖ ∧ ‖x-y‖ ≤ 1},
        nn (‖x-y‖⁻¹)^3*e (piece g k y) := by
    apply lintegral_congr
    intro y
    change (∫⁻ x : E, {x : E | eta k ≤ ‖x-y‖ ∧ ‖x-y‖ ≤ 1}.indicator
      (fun x => nn (‖x-y‖⁻¹)^3*e (piece g k y)) x) = _
    rw [lintegral_indicator (by measurability)]
  rw [heq]
  have hpow (x y : E) : nn (‖x-y‖⁻¹^3) = nn (‖x-y‖⁻¹)^3 := by
    exact ENNReal.ofReal_pow (by positivity) 3
  simpa only [hpow] using hbound g F hg hH k

def longitudinalAnnulus (g : Density) (j k : ℕ) : ℝ≥0∞ :=
  ∫⁻ z : E × E in annulus k,
    nn (‖z.1-z.2‖⁻¹)^2*
      (J (piece g j z.1) (unit (z.1-z.2))*ρ (piece g k z.2)+
        ρ (piece g j z.1)*J (piece g k z.2) (unit (z.1-z.2)))
    ∂((volume : Measure E).prod volume)

theorem longitudinal_annulus_square_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ), BoundedPhase g F → H g < ⊤ → ∀ j k : ℕ, j ≤ k →
      longitudinalAnnulus g j k ^ 2 ≤
        nn (C*F*(scale j/scale k)^2)*energy g k*interaction g j k := by
  obtain ⟨A,hA,hcauchy⟩ := longitudinal_annulus_cauchy
  obtain ⟨B,hB,henergy⟩ := energy_annulus_cost_product
  refine ⟨A*B,by positivity,?_⟩
  intro g F hg hH j k hjk
  have hF : 0 ≤ F := (hg.nonneg 0 0).trans (hg.bound 0 0)
  have hL : 0 < logScale k := by
    have hs : 1 ≤ scale k := by unfold scale; exact one_le_pow₀ (by norm_num)
    have hh := Real.log_nonneg hs
    unfold logScale L HFM.logWeight
    linarith
  have hL0 : nn (logScale k) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hL)
  have hLt : nn (logScale k) ≠ ⊤ := ENNReal.ofReal_ne_top
  let X := ∫⁻ z : E × E in annulus k,
    nn (‖z.1-z.2‖⁻¹)*pairKernel g j k z.1 z.2
    ∂((volume : Measure E).prod volume)
  let Z := ∫⁻ z : E × E in annulus k,
    nn (‖z.1-z.2‖⁻¹)^3*e (piece g k z.2)
    ∂((volume : Measure E).prod volume)
  have hc : longitudinalAnnulus g j k^2 ≤
      (nn A*nn F*nn ((scale j/scale k)^2))*X*Z := hcauchy g F hg hH j k hjk
  have hx : nn (logScale k)*X ≤ interaction g j k := annulus_interaction_le g F hg hH j k
  have hz : Z ≤ nn (B*logScale k)*energy g k := henergy g F hg hH k
  have hcoef : (nn A*nn F*nn ((scale j/scale k)^2))*nn (B*logScale k) =
      nn (logScale k)*nn ((A*B)*F*(scale j/scale k)^2) := by
    unfold nn
    rw [← ENNReal.ofReal_mul hA.le,
      ← ENNReal.ofReal_mul (mul_nonneg hA.le hF),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ A*F*(scale j/scale k)^2),
      ← ENNReal.ofReal_mul hL.le]
    congr 1
    ring
  apply (ENNReal.mul_le_mul_iff_right hL0 hLt).mp
  calc
    _ ≤ nn (logScale k)*((nn A*nn F*nn ((scale j/scale k)^2))*X*Z) := mul_le_mul' le_rfl hc
    _ = (nn A*nn F*nn ((scale j/scale k)^2))*(nn (logScale k)*X)*Z := by ring
    _ ≤ (nn A*nn F*nn ((scale j/scale k)^2))*interaction g j k*
        (nn (B*logScale k)*energy g k) := mul_le_mul' (mul_le_mul' le_rfl hx) hz
    _ = nn (logScale k)*(nn ((A*B)*F*(scale j/scale k)^2)*energy g k*interaction g j k) := by
      calc
        _ = ((nn A*nn F*nn ((scale j/scale k)^2))*nn (B*logScale k))*
            energy g k*interaction g j k := by ring
        _ = _ := by rw [hcoef]; ring
end HFM.Static.EnergyShell

namespace HFM.Static.SensitiveShell
theorem square_bound_root (a K f d z : ℝ≥0∞)
    (h : a^2 ≤ K*f*d^2*z) :
    a ≤ K^(1/(2:ℝ))*f^(1/(2:ℝ))*d*z^(1/(2:ℝ)) := by
  have hh := ENNReal.rpow_le_rpow h (by norm_num : (0:ℝ) ≤ 1/2)
  have hr (b : ℝ≥0∞) : (b^2)^(1/(2:ℝ)) = b := by
    simpa [one_div] using ENNReal.pow_rpow_inv_natCast (n := 2) (by decide) b
  rw [hr,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2),hr] at hh
  exact hh
end HFM.Static.SensitiveShell

namespace HFM.Static.EnergyShell
theorem density_annulus_sqrt_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ), BoundedPhase g F → H g < ⊤ → ∀ j k : ℕ,
      densityAnnulus g j k ≤ nn C*(nn F)^(1/(2:ℝ))*nn (scale j/scale k)*
        (nn (logScale k)*energy g k*interaction g j k)^(1/(2:ℝ)) := by
  obtain ⟨C,hC,hsquare⟩ := density_annulus_square_bound
  refine ⟨C^(1/(2:ℝ)),by positivity,?_⟩
  intro g F hg hH j k
  have hF : 0 ≤ F := (hg.nonneg 0 0).trans (hg.bound 0 0)
  have hP : 0 < scale j := by unfold scale; positivity
  have hQ : 0 < scale k := by unfold scale; positivity
  have hL : 0 ≤ logScale k := by
    have hs : 1 ≤ scale k := by unfold scale; exact one_le_pow₀ (by norm_num)
    have hh := Real.log_nonneg hs
    unfold logScale L HFM.logWeight
    linarith
  have hd : 0 ≤ scale j/scale k := div_nonneg hP.le hQ.le
  have heq : nn (C*F*(scale j/scale k)^2*logScale k)*energy g k*interaction g j k =
      nn C*nn F*(nn (scale j/scale k))^2*(nn (logScale k)*energy g k*interaction g j k) := by
    unfold nn
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C*F*(scale j/scale k)^2),
      ENNReal.ofReal_mul (mul_nonneg hC.le hF), ENNReal.ofReal_mul hC.le,
      ENNReal.ofReal_pow hd]
    ring
  have hh := hsquare g F hg hH j k
  rw [heq] at hh
  have hb := SensitiveShell.square_bound_root _ _ _ _ _ hh
  simp only [nn] at hb ⊢
  rw [ENNReal.ofReal_rpow_of_nonneg hC.le (by norm_num : (0:ℝ) ≤ 1/2)] at hb
  exact hb
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell
theorem longitudinal_annulus_sqrt_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ), BoundedPhase g F → H g < ⊤ → ∀ j k : ℕ, j ≤ k →
      longitudinalAnnulus g j k ≤ nn C*(nn F)^(1/(2:ℝ))*nn (scale j/scale k)*
        (energy g k*interaction g j k)^(1/(2:ℝ)) := by
  obtain ⟨C,hC,hsquare⟩ := longitudinal_annulus_square_bound
  refine ⟨C^(1/(2:ℝ)),by positivity,?_⟩
  intro g F hg hH j k hjk
  have hF : 0 ≤ F := (hg.nonneg 0 0).trans (hg.bound 0 0)
  have hP : 0 < scale j := by unfold scale; positivity
  have hQ : 0 < scale k := by unfold scale; positivity
  have hL : 0 ≤ logScale k := by
    have hs : 1 ≤ scale k := by unfold scale; exact one_le_pow₀ (by norm_num)
    have hh := Real.log_nonneg hs
    unfold logScale L HFM.logWeight
    linarith
  have hd : 0 ≤ scale j/scale k := div_nonneg hP.le hQ.le
  have heq : nn (C*F*(scale j/scale k)^2)*energy g k*interaction g j k =
      nn C*nn F*(nn (scale j/scale k))^2*(energy g k*interaction g j k) := by
    unfold nn
    rw [ENNReal.ofReal_mul (mul_nonneg hC.le hF), ENNReal.ofReal_mul hC.le,
      ENNReal.ofReal_pow hd]
    ring
  have hh := hsquare g F hg hH j k hjk
  rw [heq] at hh
  have hb := SensitiveShell.square_bound_root _ _ _ _ _ hh
  simp only [nn] at hb ⊢
  rw [ENNReal.ofReal_rpow_of_nonneg hC.le (by norm_num : (0:ℝ) ≤ 1/2)] at hb
  exact hb
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell
theorem scale_ratio_gap (j m : ℕ) : scale j/scale (j+m) = (2:ℝ)^(-(m:ℝ)) := by
  rw [Real.rpow_neg (by norm_num),Real.rpow_natCast]
  unfold scale
  rw [pow_add]
  field_simp

/-- Summation in the shell gap after weighted shell Cauchy, valid for infinite moments. -/
theorem gap_weighted_sqrt_sum : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ), BoundedPhase g F → H g < ⊤ →
    ∀ r : ℕ, r = 1 ∨ r = 2 →
      (∑' m : ℕ, nn ((1+(m:ℝ))*(2:ℝ)^(-(m:ℝ)))*
        ∑' j : ℕ, (nn (logScale (j+m)^r)*energy g (j+m)*interaction g j (j+m))^(1/(2:ℝ))) ≤
      nn C*(Y g r*I₁ g)^(1/(2:ℝ)) := by
  obtain ⟨A,hA,hgap⟩ := fixed_gap_square_sum
  obtain ⟨B,hB,hsum,hbound⟩ := intermediate_gap_kernel_summable_bound
  refine ⟨B*A^(1/(2:ℝ)),by positivity,?_⟩
  intro g F hg hH r hr
  have hroot (z : ℝ≥0∞) : (z^2)^(1/(2:ℝ)) = z := by
    simpa [one_div] using ENNReal.pow_rpow_inv_natCast (n := 2) (by decide) z
  have hfixed (m : ℕ) :
      (∑' j : ℕ, (nn (logScale (j+m)^r)*energy g (j+m)*interaction g j (j+m))^(1/(2:ℝ))) ≤
      (nn A*Y g r*I₁ g)^(1/(2:ℝ)) := by
    have hh := ENNReal.rpow_le_rpow (hgap g F hg hH m r hr)
      (by norm_num : (0:ℝ) ≤ 1/2)
    rwa [hroot] at hh
  have hsumNN : (∑' m : ℕ, nn ((1+(m:ℝ))*(2:ℝ)^(-(m:ℝ)))) ≤ nn B := by
    calc
      _ = ENNReal.ofReal (∑' m : ℕ, (1+(m:ℝ))*(2:ℝ)^(-(m:ℝ))) := by
        exact (ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsum).symm
      _ ≤ nn B := ENNReal.ofReal_le_ofReal hbound
  calc
    _ ≤ ∑' m : ℕ, nn ((1+(m:ℝ))*(2:ℝ)^(-(m:ℝ)))*
        (nn A*Y g r*I₁ g)^(1/(2:ℝ)) :=
      ENNReal.tsum_le_tsum fun m => mul_le_mul' le_rfl (hfixed m)
    _ = (∑' m : ℕ, nn ((1+(m:ℝ))*(2:ℝ)^(-(m:ℝ))))*
        (nn A*Y g r*I₁ g)^(1/(2:ℝ)) := ENNReal.tsum_mul_right
    _ ≤ nn B*(nn A*Y g r*I₁ g)^(1/(2:ℝ)) := mul_le_mul' hsumNN le_rfl
    _ = nn (B*A^(1/(2:ℝ)))*(Y g r*I₁ g)^(1/(2:ℝ)) := by
      rw [mul_assoc (nn A), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)]
      simp only [nn]
      rw [ENNReal.ofReal_rpow_of_nonneg hA.le (by norm_num : (0:ℝ) ≤ 1/2),
        ← mul_assoc,← ENNReal.ofReal_mul hB.le]
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell
/-- The measurable half-open shells split any nonnegative momentum moment,
including a nonmeasurable section, since restriction is a measure identity. -/
theorem moment_shell_tsum (g : Density) (x : E) (w : E → ℝ) :
    (∑' j : ℕ, mom (piece g j x) w) = mom (g x) w := by
  obtain ⟨hm,hd,hcover⟩ := shell_partition
  have hs := @lintegral_iUnion E ℕ _ (volume : Measure E) _ shell hm
    (by intro i j hij; exact hd i j hij) (fun p => nn (w p*g x p))
  rw [hcover,Measure.restrict_univ] at hs
  calc
    _ = ∑' j : ℕ, ∫⁻ p : E in shell j, nn (w p*g x p) := by
      congr 1
      funext j
      rw [← lintegral_indicator (hm j)]
      unfold mom
      apply lintegral_congr
      intro p
      by_cases hp : p ∈ shell j
      · simp [piece,hp]
      · simp [piece,hp,nn]
    _ = _ := hs.symm

theorem shell_density_aemeasurable (g : Density) (F : ℝ) (hg : BoundedPhase g F) (j : ℕ) :
    AEMeasurable (fun x => ρ (piece g j x)) volume := by
  have hgm : AEMeasurable (Function.uncurry g) ((volume : Measure E).prod volume) := by
    have hh := hg.measurable
    rw [Measure.volume_eq_prod] at hh
    exact hh
  have hp : AEMeasurable (Function.uncurry (piece g j)) ((volume : Measure E).prod volume) :=
    hgm.indicator ((shell_partition.1 j).preimage measurable_snd)
  simpa only [ρ,mom,one_mul,nn,Function.uncurry] using hp.ennreal_ofReal.lintegral_prod_right'
end HFM.Static.EnergyShell

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Static.EnergyShell

/-- Exact shell-density cost contract isolated from the original hcost. -/
theorem inner_density_cost_bound
    (g : Density) (F : ℝ) (hg : BoundedPhase g F) (hH : H g < ⊤)
    (j k : ℕ) (hjk : j ≤ k)
    (r A : ℝ) (hr : 0 < r) (hA : 0 ≤ A)
    (hdens : ∀ x : E, ρ (piece g j x) ≤ nn A) :
    (∫⁻ x : E, ∫⁻ y : E in {y | ‖x-y‖ < r},
      nn (‖x-y‖⁻¹ ^ 2) * ρ (piece g j x) * ρ (piece g k y)) ≤
    nn (4 * Real.pi * r * A) * mass (piece g k) := by
  have hkernel : (∫⁻ x : E in Metric.ball (0 : E) r,
      nn (‖x‖⁻¹ ^ 2)) = nn (4 * Real.pi * r) := by
    have hdim : Module.finrank ℝ E = 3 := by simp [E]
    have hcancel (t : ℝ) (ht : 0 < t) : t ^ (Module.finrank ℝ E - 1) * (t⁻¹ ^ 2) = 1 := by
      rw [hdim]; norm_num; field_simp
    have hi : IntegrableOn (fun x : E => ‖x‖⁻¹ ^ 2) (Metric.ball (0 : E) r) := by
      apply (integrableOn_fun_norm_addHaar (E := E) (f := fun t : ℝ => t⁻¹ ^ 2) volume).2
      apply (integrableOn_const (μ := volume) (s := Set.Ioo (0 : ℝ) r) (C := (1 : ℝ)) (hs := by simp) (hC := by simp)).congr_fun
      · intro t ht
        simpa [smul_eq_mul] using (hcancel t ht.1).symm
      · exact measurableSet_Ioo
    have hc : (fun t : ℝ => t ^ (Module.finrank ℝ E - 1) •
        (Set.Iio r).indicator (fun t : ℝ => t⁻¹ ^ 2) t) =ᵐ[volume.restrict (Set.Ioi 0)]
        (Set.Ioo 0 r).indicator (fun _ => (1 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      by_cases htr : t < r
      · rw [Set.indicator_of_mem (show t ∈ Set.Iio r from htr), Set.indicator_of_mem (show t ∈ Set.Ioo 0 r from ⟨ht, htr⟩)]
        exact hcancel t ht
      · simp [Set.indicator_of_notMem, htr]
    have heval : (∫ x : E in Metric.ball (0 : E) r, ‖x‖⁻¹ ^ 2) = 4 * Real.pi * r := by
      calc
        _ = ∫ x : E, (Set.Iio r).indicator (fun t : ℝ => t⁻¹ ^ 2) ‖x‖ := by
          rw [← integral_indicator measurableSet_ball]
          apply integral_congr_ae
          filter_upwards with x
          simp [Set.indicator, Metric.mem_ball, dist_zero_right]
        _ = _ := by
          rw [integral_fun_norm_addHaar volume, integral_congr_ae hc]
          rw [setIntegral_indicator measurableSet_Ioo]
          simp [Set.inter_eq_right.mpr (show Set.Ioo (0 : ℝ) r ⊆ Set.Ioi 0 from fun _ h => h.1),
            integral_const, hdim, EuclideanSpace.volume_ball_fin_three, Measure.real,
            ENNReal.toReal_ofReal, hr.le, smul_eq_mul]
          rw [ENNReal.toReal_ofReal (by positivity)]
          ring
    unfold nn
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun x => sq_nonneg _)), heval]
  have hγ : Measurable γ := by unfold γ HFM.gamma HFM.bracket; fun_prop
  have hs (l : ℕ) : MeasurableSet (shell l) :=
    (measurableSet_le measurable_const hγ).inter (measurableSet_lt hγ measurable_const)
  have hp : AEMeasurable (Function.uncurry (piece g k)) (volume.prod volume) := by
    have hm := hg.measurable
    rw [Measure.volume_eq_prod] at hm
    change AEMeasurable ((Prod.snd ⁻¹' shell k).indicator (Function.uncurry g)) _
    exact hm.indicator ((hs k).preimage measurable_snd)
  have hρ : AEMeasurable (fun y => ρ (piece g k y)) volume := by
    unfold ρ mom
    simp only [one_mul]
    have hh : AEMeasurable (Function.uncurry (fun x p : E => nn (piece g k x p))) (volume.prod volume) :=
      ENNReal.measurable_ofReal.comp_aemeasurable hp
    exact hh.lintegral_prod_right
  let K : E → ℝ≥0∞ := (Metric.ball (0 : E) r).indicator (fun z => nn (‖z‖⁻¹ ^ 2))
  have hKm : Measurable K := by
    apply Measurable.indicator _ measurableSet_ball
    unfold nn
    fun_prop
  have hKi : (∫⁻ z, K z) = nn (4 * Real.pi * r) := by
    rw [lintegral_indicator measurableSet_ball]
    exact hkernel
  have htranslate (y : E) : (∫⁻ x, K (x-y)) = nn (4 * Real.pi * r) := by
    rw [lintegral_sub_right_eq_self K y, hKi]
  have hprod : AEMeasurable (Function.uncurry (fun x y : E => K (x-y) * ρ (piece g k y)))
      (volume.prod volume) := by
    exact (hKm.comp (measurable_fst.sub measurable_snd)).aemeasurable.mul hρ.comp_snd
  calc
    _ ≤ ∫⁻ x : E, ∫⁻ y : E, nn A * (K (x-y) * ρ (piece g k y)) := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← lintegral_indicator (measurableSet_lt (by fun_prop) measurable_const)]
      apply lintegral_mono
      intro y
      dsimp only
      by_cases hxy : ‖x-y‖ < r
      · simp only [Set.indicator_of_mem (show y ∈ {y : E | ‖x-y‖ < r} from hxy)]
        have hk : K (x-y) = nn (‖x-y‖⁻¹ ^ 2) := by
          exact Set.indicator_of_mem (by simpa [Metric.mem_ball, dist_zero_right] using hxy) _
        rw [hk]
        calc
          _ ≤ nn (‖x-y‖⁻¹ ^ 2) * nn A * ρ (piece g k y) :=
            by gcongr; exact hdens x
          _ = _ := by ring
      · simp only [Set.indicator_of_notMem (show y ∉ {y : E | ‖x-y‖ < r} from hxy)]
        exact bot_le
    _ = nn A * (∫⁻ x : E, ∫⁻ y : E, K (x-y) * ρ (piece g k y)) := by
      simp_rw [lintegral_const_mul' (nn A) _ (ENNReal.ofReal_ne_top)]
    _ = nn A * (∫⁻ y : E, ∫⁻ x : E, K (x-y) * ρ (piece g k y)) := by
      rw [lintegral_lintegral_swap hprod]
    _ = nn A * (nn (4 * Real.pi * r) * mass (piece g k)) := by
      apply congrArg (fun z => nn A * z)
      have heval (y : E) : (∫⁻ x : E, K (x-y) * ρ (piece g k y)) = nn (4 * Real.pi * r) * ρ (piece g k y) := by
        calc
          _ = (∫⁻ x : E, K (x-y)) * ρ (piece g k y) := by
            apply lintegral_mul_const
            exact hKm.comp (measurable_id.sub_const y)
          _ = _ := by rw [htranslate]
      simp_rw [heval]
      rw [lintegral_const_mul'' _ hρ]
      rfl
    _ = _ := by
      unfold nn
      rw [← mul_assoc, ← ENNReal.ofReal_mul hA]
      congr 1
      congr 1
      ring


end HFM.Static.EnergyShell

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Static.EnergyShell

/-- Actual fixed x-then-y inner-region density cost. -/
theorem inner_density_shell_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ), BoundedPhase g F → H g < ⊤ →
    ∀ (j k : ℕ), j ≤ k →
      (∫⁻ x : E, ∫⁻ y : E in {y | ‖x-y‖ < eta k},
        nn (‖x-y‖⁻¹ ^ 2) * ρ (piece g j x) * ρ (piece g k y)) ≤
      nn (C * F * (2 : ℝ) ^ (-3 * ((k-j : ℕ) : ℝ)) / logScale k) * energy g k := by
  have hscale (j : ℕ) : 0 < scale j := by unfold scale; positivity
  have hgamma (p : E) : ‖p‖ ≤ γ p := by
    have hs := Real.sq_sqrt (show 0 ≤ 1+‖p‖^2 by positivity)
    have hn := Real.sqrt_nonneg (1+‖p‖^2)
    unfold γ HFM.gamma HFM.bracket
    nlinarith [norm_nonneg p]
  refine ⟨128 * Real.pi^2 / 3, by positivity, ?_⟩
  intro g F hg hH
  have hF : 0 ≤ F := (hg.nonneg 0 0).trans (hg.bound 0 0)
  have hnon (j : ℕ) (x p : E) : 0 ≤ piece g j x p := by
    unfold piece
    exact Set.indicator_nonneg (fun p _ => hg.nonneg x p) p
  have hrho (j : ℕ) (x : E) : ρ (piece g j x) ≤ nn (F * (32 * Real.pi / 3) * scale j ^ 3) := by
    have hb (p : E) : nn (piece g j x p) ≤
        (Metric.ball (0:E) (2*scale j)).indicator (fun _ => nn F) p := by
      by_cases hp : p ∈ shell j
      · have hball : p ∈ Metric.ball (0:E) (2*scale j) := by
          simpa [Metric.mem_ball, dist_zero_right] using (hgamma p).trans_lt hp.2
        simp only [piece, Set.indicator_of_mem hp, Set.indicator_of_mem hball]
        exact ENNReal.ofReal_le_ofReal (hg.bound x p)
      · simp only [piece, Set.indicator_of_notMem hp, nn, ENNReal.ofReal_zero]
        exact bot_le
    calc
      _ = ∫⁻ p, nn (piece g j x p) := by simp [ρ, mom]
      _ ≤ ∫⁻ p, (Metric.ball (0:E) (2*scale j)).indicator (fun _ => nn F) p := lintegral_mono hb
      _ = nn (F * (32 * Real.pi / 3) * scale j ^ 3) := by
        rw [lintegral_indicator_const measurableSet_ball]
        rw [EuclideanSpace.volume_ball_fin_three]
        change nn F * (nn (2*scale j)^3 * nn (Real.pi * 4/3)) = _
        have hsj : 0 ≤ 2*scale j := mul_nonneg (by norm_num) (hscale j).le
        unfold nn
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul hF]
        congr 1
        ring
  have hm (k : ℕ) : mass (piece g k) ≤ nn ((scale k)⁻¹) * energy g k := by
    have hp (x p : E) : nn (piece g k x p) ≤ nn ((scale k)⁻¹) * nn (γ p * piece g k x p) := by
      unfold nn
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 (hscale k).le)]
      apply ENNReal.ofReal_le_ofReal
      by_cases hp : p ∈ shell k
      · have hle := mul_le_mul_of_nonneg_right hp.1 (hnon k x p)
        apply (le_inv_mul_iff₀ (hscale k)).2
        nlinarith [hle]
      · simp [piece, hp]
    calc
      mass (piece g k) ≤ ∫⁻ x, ∫⁻ p, nn ((scale k)⁻¹) * nn (γ p * piece g k x p) := by
        apply lintegral_mono
        intro x
        simpa [ρ, mom] using lintegral_mono (hp x)
      _ = nn ((scale k)⁻¹) * energy g k := by
        simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, energy, H, e, mom, nn]
  have hlogpos (k : ℕ) : 0 < logScale k := by
    have hs : 1 ≤ scale k := by unfold scale; exact one_le_pow₀ (by norm_num)
    have hl := Real.log_nonneg hs
    unfold logScale L HFM.logWeight
    linarith
  have hetapos (k : ℕ) : 0 < eta k := by
    unfold eta
    exact div_pos (inv_pos.2 (sq_pos_of_pos (hscale k))) (hlogpos k)
  intro j k hjk
  have hcost (r A : ℝ) (hr : 0 < r) (hA : 0 ≤ A)
      (hdens : ∀ x : E, ρ (piece g j x) ≤ nn A) :
      (∫⁻ x : E, ∫⁻ y : E in {y | ‖x-y‖ < r},
        nn (‖x-y‖⁻¹ ^ 2) * ρ (piece g j x) * ρ (piece g k y)) ≤
      nn (4 * Real.pi * r * A) * mass (piece g k) := by
    exact inner_density_cost_bound g F hg hH j k hjk r A hr hA hdens
  have hpow : (2 : ℝ) ^ (-3 * ((k-j : ℕ) : ℝ)) = ((2 : ℝ) ^ (k-j))⁻¹ ^ 3 := by
    rw [show -3 * ((k-j : ℕ):ℝ) = -((3*(k-j):ℕ):ℝ) by push_cast; ring,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    rw [inv_pow, ← pow_mul]
    congr 2
    omega
  have hscales : scale k = scale j * scale (k-j) := by
    unfold scale
    rw [← pow_add, Nat.add_sub_of_le hjk]
  have hcoef : (4 * Real.pi * eta k * (F * (32 * Real.pi / 3) * scale j ^ 3)) *
      (scale k)⁻¹ = (128 * Real.pi^2 / 3) * F *
        (2 : ℝ)^(-3*((k-j : ℕ):ℝ)) / logScale k := by
    rw [hpow]
    unfold eta
    rw [hscales]
    change _ = (128 * Real.pi^2 / 3)*F*(scale (k-j))⁻¹^3/logScale k
    have hsj := (hscale j).ne'
    have hsg := (hscale (k-j)).ne'
    have hl := (hlogpos k).ne'
    field_simp
    ring
  have hsjpos := hscale j
  have hepos := hetapos k
  calc
    _ ≤ nn (4 * Real.pi * eta k * (F * (32 * Real.pi / 3) * scale j ^ 3)) *
        mass (piece g k) := hcost (eta k) _ (hetapos k) (by positivity) (hrho j)
    _ ≤ nn (4 * Real.pi * eta k * (F * (32 * Real.pi / 3) * scale j ^ 3)) *
        (nn ((scale k)⁻¹) * energy g k) := mul_le_mul' le_rfl (hm k)
    _ = _ := by
      rw [← mul_assoc]
      unfold nn
      rw [← ENNReal.ofReal_mul (by positivity), hcoef]



end HFM.Static.EnergyShell


noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Static.EnergyShell

/-- Exact double shell expansion for extended nonnegative pair integrals.
It uses product-measure AE measurability, never all-section measurability. -/
theorem pair_partition_tsum {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (f : α → ℝ≥0∞)
    (piece : ℕ → α → ℝ≥0∞) (K : α × α → ℝ≥0∞)
    (hp : ∀ j, AEMeasurable (piece j) μ)
    (hK : AEMeasurable K (μ.prod μ))
    (hsum : ∀ a, (∑' j, piece j a) = f a) :
    (∫⁻ z : α × α, K z*f z.1*f z.2 ∂(μ.prod μ)) =
      ∑' j : ℕ, ∑' k : ℕ,
        ∫⁻ z : α × α, K z*piece j z.1*piece k z.2 ∂(μ.prod μ) := by
  have hm (j k : ℕ) : AEMeasurable
      (fun z : α × α => K z*piece j z.1*piece k z.2) (μ.prod μ) :=
    (hK.mul (hp j).comp_fst).mul (hp k).comp_snd
  calc
    _ = ∫⁻ z : α × α, ∑' j : ℕ, ∑' k : ℕ,
        K z*piece j z.1*piece k z.2 ∂(μ.prod μ) := by
      apply lintegral_congr
      intro z
      simp only [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,hsum]
    _ = ∑' j : ℕ, ∫⁻ z : α × α, ∑' k : ℕ,
        K z*piece j z.1*piece k z.2 ∂(μ.prod μ) :=
      lintegral_tsum (fun j => AEMeasurable.ennreal_tsum (hm j))
    _ = _ := by
      congr 1
      funext j
      exact lintegral_tsum (hm j)
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell
/-- Direct surjective reindex, avoiding generic tail-series elaboration. -/
theorem symmetric_shell_sum_le (f : ℕ → ℕ → ℝ≥0∞) (hsym : ∀ j k, f j k = f k j) :
    (∑' j, ∑' k, f j k) ≤ 2*(∑' m : ℕ, ∑' j : ℕ, f j (j+m)) := by
  let index : (ℕ × ℕ) × Bool → ℕ × ℕ := fun z =>
    if z.2 then (z.1.2,z.1.2+z.1.1) else (z.1.2+z.1.1,z.1.2)
  have hsurj : Function.Surjective index := by
    intro z
    by_cases h : z.1 ≤ z.2
    · refine ⟨((z.2-z.1,z.1),true),?_⟩
      simp only [index,if_true]
      ext <;> simp <;> omega
    · refine ⟨((z.1-z.2,z.2),false),?_⟩
      simp only [index,Bool.false_eq_true,if_false]
      ext <;> simp <;> omega
  calc
    _ = ∑' z : ℕ × ℕ, f z.1 z.2 := ENNReal.tsum_prod.symm
    _ ≤ ∑' z : (ℕ × ℕ) × Bool, f (index z).1 (index z).2 :=
      ENNReal.tsum_le_tsum_comp_of_surjective hsurj (fun z => f z.1 z.2)
    _ = ∑' m : ℕ, ∑' j : ℕ, (f j (j+m)+f (j+m) j) := by
      rw [ENNReal.tsum_prod']
      rw [ENNReal.tsum_prod']
      apply tsum_congr
      intro m
      apply tsum_congr
      intro j
      simp [tsum_fintype,index,add_comm]
    _ = 2*(∑' m : ℕ, ∑' j : ℕ, f j (j+m)) := by
      have hs (j m : ℕ) : f (j+m) j = f j (j+m) := hsym _ _
      simp_rw [hs]
      simp_rw [ENNReal.tsum_add]
      ring
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell

def nearDensity (g : Density) (j k : ℕ) : ℝ≥0∞ :=
  ∫⁻ z : E × E in {z | ‖z.1-z.2‖ ≤ 1},
    nn (‖z.1-z.2‖⁻¹)^2*(ρ (piece g j z.1)*ρ (piece g k z.2))
    ∂((volume : Measure E).prod volume)

def innerDensity (g : Density) (j k : ℕ) : ℝ≥0∞ :=
  ∫⁻ z : E × E in {z | ‖z.1-z.2‖ < eta k},
    nn (‖z.1-z.2‖⁻¹)^2*(ρ (piece g j z.1)*ρ (piece g k z.2))
    ∂((volume : Measure E).prod volume)

theorem near_density_split (g : Density) (j k : ℕ) :
    nearDensity g j k ≤ innerDensity g j k+densityAnnulus g j k := by
  unfold nearDensity innerDensity densityAnnulus
  have hsub : {z : E × E | ‖z.1-z.2‖ ≤ 1} ⊆
      {z : E × E | ‖z.1-z.2‖ < eta k} ∪ annulus k := by
    intro z hz
    by_cases h : ‖z.1-z.2‖ < eta k
    · exact Or.inl h
    · exact Or.inr ⟨le_of_not_gt h,hz⟩
  exact (lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)

theorem inner_density_product_eq (g : Density) (F : ℝ) (hg : BoundedPhase g F) (j k : ℕ) :
    innerDensity g j k = ∫⁻ x : E, ∫⁻ y : E in {y | ‖x-y‖ < eta k},
      nn (‖x-y‖⁻¹^2)*ρ (piece g j x)*ρ (piece g k y) := by
  have hj := (shell_density_aemeasurable g F hg j).comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E)) (ν := (volume : Measure E)))
  have hk := (shell_density_aemeasurable g F hg k).comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E)) (ν := (volume : Measure E)))
  have hr : Measurable (fun z : E × E => nn (‖z.1-z.2‖⁻¹)^2) := by
    unfold nn
    fun_prop
  have hm : MeasurableSet {z : E × E | ‖z.1-z.2‖ < eta k} := by measurability
  unfold innerDensity
  rw [← lintegral_indicator hm]
  rw [lintegral_prod ({z : E × E | ‖z.1-z.2‖ < eta k}.indicator
    (fun z => nn (‖z.1-z.2‖⁻¹)^2*(ρ (piece g j z.1)*ρ (piece g k z.2))))
    ((hr.aemeasurable.mul (hj.mul hk)).indicator hm)]
  apply lintegral_congr
  intro x
  have hx : MeasurableSet {y : E | ‖x-y‖ < eta k} := by measurability
  have heq : (fun y : E => {z : E × E | ‖z.1-z.2‖ < eta k}.indicator
      (fun z => nn (‖z.1-z.2‖⁻¹)^2*(ρ (piece g j z.1)*ρ (piece g k z.2))) (x,y)) =
      {y : E | ‖x-y‖ < eta k}.indicator
      (fun y => nn (‖x-y‖⁻¹)^2*(ρ (piece g j x)*ρ (piece g k y))) := rfl
  rw [heq,lintegral_indicator hx]
  apply lintegral_congr
  intro y
  rw [show nn (‖x-y‖⁻¹^2) = nn (‖x-y‖⁻¹)^2 from ENNReal.ofReal_pow (by positivity) 2]
  ring
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell
theorem inner_shell_gap_sum : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ), BoundedPhase g F → H g < ⊤ →
      (∑' m : ℕ, nn ((1+(m:ℝ))*(2:ℝ)^(-3*(m:ℝ)))*
        ∑' j : ℕ, energy g (j+m)) ≤ nn C*H g := by
  obtain ⟨C,hC,hsum,hbound⟩ := inner_gap_kernel_summable_bound
  refine ⟨C,hC,?_⟩
  intro g F hg hH
  have hb (m : ℕ) : (∑' j : ℕ, energy g (j+m)) ≤ H g := by
    exact (ENNReal.tsum_comp_le_tsum_of_injective
      (f := fun j : ℕ => j+m) (fun i j hij => Nat.add_right_cancel hij)
      (energy g)).trans_eq (shell_energy_tsum g F hg hH)
  have hc : (∑' m : ℕ, nn ((1+(m:ℝ))*(2:ℝ)^(-3*(m:ℝ)))) ≤ nn C := by
    calc
      _ = ENNReal.ofReal (∑' m : ℕ, (1+(m:ℝ))*(2:ℝ)^(-3*(m:ℝ))) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsum).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hbound
  calc
    _ ≤ ∑' m : ℕ, nn ((1+(m:ℝ))*(2:ℝ)^(-3*(m:ℝ)))*H g :=
      ENNReal.tsum_le_tsum fun m => mul_le_mul' le_rfl (hb m)
    _ = (∑' m : ℕ, nn ((1+(m:ℝ))*(2:ℝ)^(-3*(m:ℝ))))*H g := ENNReal.tsum_mul_right
    _ ≤ _ := mul_le_mul' hc le_rfl
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell
theorem density_annulus_ordered_sum : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ), BoundedPhase g F → H g < ⊤ →
      (∑' m : ℕ, ∑' j : ℕ, densityAnnulus g j (j+m)) ≤
      nn C*(nn F*Y g 1*I₁ g)^(1/(2:ℝ)) := by
  obtain ⟨A,hA,hann⟩ := density_annulus_sqrt_bound
  obtain ⟨B,hB,hgap⟩ := gap_weighted_sqrt_sum
  refine ⟨A*B,by positivity,?_⟩
  intro g F hg hH
  have hcoeff (m : ℕ) : nn ((2:ℝ)^(-(m:ℝ))) ≤
      nn ((1+(m:ℝ))*(2:ℝ)^(-(m:ℝ))) := by
    apply ENNReal.ofReal_le_ofReal
    nlinarith [Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (-(m:ℝ))]
  have hbound := hgap g F hg hH 1 (Or.inl rfl)
  calc
    _ ≤ ∑' m : ℕ, ∑' j : ℕ,
        nn A*(nn F)^(1/(2:ℝ))*nn ((1+(m:ℝ))*(2:ℝ)^(-(m:ℝ)))*
          (nn (logScale (j+m))*energy g (j+m)*interaction g j (j+m))^(1/(2:ℝ)) := by
      apply ENNReal.tsum_le_tsum
      intro m
      apply ENNReal.tsum_le_tsum
      intro j
      have hh := hann g F hg hH j (j+m)
      rw [scale_ratio_gap] at hh
      exact hh.trans (mul_le_mul' (mul_le_mul' le_rfl (hcoeff m)) le_rfl)
    _ = nn A*(nn F)^(1/(2:ℝ))*
        (∑' m : ℕ, nn ((1+(m:ℝ))*(2:ℝ)^(-(m:ℝ)))*
          ∑' j : ℕ, (nn (logScale (j+m)^1)*energy g (j+m)*interaction g j (j+m))^(1/(2:ℝ))) := by
      simp only [pow_one]
      simp_rw [mul_assoc,ENNReal.tsum_mul_left]
    _ ≤ nn A*(nn F)^(1/(2:ℝ))*(nn B*(Y g 1*I₁ g)^(1/(2:ℝ))) :=
      mul_le_mul' le_rfl hbound
    _ = _ := by
      rw [show nn F*Y g 1*I₁ g = nn F*(Y g 1*I₁ g) by ring,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)]
      unfold nn
      rw [ENNReal.ofReal_mul hA.le]
      simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)]
      ring
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell
theorem inner_density_ordered_sum : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ), BoundedPhase g F → H g < ⊤ →
      (∑' m : ℕ, ∑' j : ℕ, innerDensity g j (j+m)) ≤ nn (C*F)*H g := by
  obtain ⟨A,hA,hinner⟩ := inner_density_shell_bound
  obtain ⟨B,hB,hgap⟩ := inner_shell_gap_sum
  refine ⟨A*B,by positivity,?_⟩
  intro g F hg hH
  have hF : 0 ≤ F := (hg.nonneg 0 0).trans (hg.bound 0 0)
  have hlocal (j m : ℕ) : innerDensity g j (j+m) ≤
      nn (A*F)*nn ((1+(m:ℝ))*(2:ℝ)^(-3*(m:ℝ)))*energy g (j+m) := by
    have hi := hinner g F hg hH j (j+m) (by omega)
    rw [← inner_density_product_eq g F hg j (j+m)] at hi
    simp only [Nat.add_sub_cancel_left] at hi
    refine hi.trans (mul_le_mul' ?_ le_rfl)
    unfold nn
    rw [← ENNReal.ofReal_mul (mul_nonneg hA.le hF)]
    apply ENNReal.ofReal_le_ofReal
    have hL : 1 ≤ logScale (j+m) := by
      have hs : 1 ≤ scale (j+m) := by unfold scale; exact one_le_pow₀ (by norm_num)
      have hh := Real.log_nonneg hs
      unfold logScale L HFM.logWeight
      linarith
    have hp : 0 ≤ (2:ℝ)^(-3*(m:ℝ)) := by positivity
    apply (div_le_iff₀ (by linarith : 0 < logScale (j+m))).mpr
    have hfac : 1 ≤ (1+(m:ℝ))*logScale (j+m) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hfac (mul_nonneg (mul_nonneg hA.le hF) hp)]
  calc
    _ ≤ ∑' m : ℕ, ∑' j : ℕ,
        nn (A*F)*nn ((1+(m:ℝ))*(2:ℝ)^(-3*(m:ℝ)))*energy g (j+m) :=
      ENNReal.tsum_le_tsum fun m => ENNReal.tsum_le_tsum fun j => hlocal j m
    _ = nn (A*F)*(∑' m : ℕ, nn ((1+(m:ℝ))*(2:ℝ)^(-3*(m:ℝ)))*
        ∑' j : ℕ, energy g (j+m)) := by
      simp_rw [mul_assoc,ENNReal.tsum_mul_left]
    _ ≤ nn (A*F)*(nn B*H g) := mul_le_mul' le_rfl (hgap g F hg hH)
    _ = _ := by
      unfold nn
      rw [← mul_assoc,← ENNReal.ofReal_mul (mul_nonneg hA.le hF)]
      congr 1
      ring

theorem near_density_ordered_sum : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ), BoundedPhase g F → H g < ⊤ →
      (∑' m : ℕ, ∑' j : ℕ, nearDensity g j (j+m)) ≤ averagedRHS C F g 1 := by
  obtain ⟨A,hA,hinner⟩ := inner_density_ordered_sum
  obtain ⟨B,hB,hann⟩ := density_annulus_ordered_sum
  refine ⟨A+B,by positivity,?_⟩
  intro g F hg hH
  have hF : 0 ≤ F := (hg.nonneg 0 0).trans (hg.bound 0 0)
  calc
    _ ≤ ∑' m : ℕ, ∑' j : ℕ, (innerDensity g j (j+m)+densityAnnulus g j (j+m)) :=
      ENNReal.tsum_le_tsum fun m => ENNReal.tsum_le_tsum fun j => near_density_split g j (j+m)
    _ = (∑' m : ℕ, ∑' j : ℕ, innerDensity g j (j+m))+
        (∑' m : ℕ, ∑' j : ℕ, densityAnnulus g j (j+m)) := by simp_rw [ENNReal.tsum_add]
    _ ≤ nn (A*F)*H g+nn B*(nn F*Y g 1*I₁ g)^(1/(2:ℝ)) :=
      add_le_add (hinner g F hg hH) (hann g F hg hH)
    _ ≤ _ := by
      unfold averagedRHS
      rw [add_comm]
      apply add_le_add
      · exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
      · exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by nlinarith)) le_rfl
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell

theorem density_pair_shell_reconstruction (g : Density) (F : ℝ) (hg : BoundedPhase g F)
    (K : E × E → ℝ≥0∞) (hK : AEMeasurable K ((volume : Measure E).prod volume)) :
    (∫⁻ z : E × E, K z*ρ (g z.1)*ρ (g z.2)
      ∂((volume : Measure E).prod volume)) =
      ∑' j : ℕ, ∑' k : ℕ,
        ∫⁻ z : E × E, K z*ρ (piece g j z.1)*ρ (piece g k z.2)
          ∂((volume : Measure E).prod volume) := by
  apply pair_partition_tsum volume (fun x => ρ (g x))
    (fun j x => ρ (piece g j x)) K
  · exact fun j => shell_density_aemeasurable g F hg j
  · exact hK
  · intro x
    exact moment_shell_tsum g x (fun _ => 1)

theorem near_density_symmetric (g : Density) (F : ℝ) (hg : BoundedPhase g F) :
    ∀ j k : ℕ, nearDensity g j k = nearDensity g k j := by
  intro j k
  have hj := shell_density_aemeasurable g F hg j
  have hk := shell_density_aemeasurable g F hg k
  have hr : Measurable (fun z : E × E => nn (‖z.1-z.2‖⁻¹)^2) := by
    unfold nn
    fun_prop
  have hm : MeasurableSet {z : E × E | ‖z.1-z.2‖ ≤ 1} := by measurability
  have hi : AEMeasurable (fun z : E × E =>
      nn (‖z.1-z.2‖⁻¹)^2*(ρ (piece g j z.1)*ρ (piece g k z.2)))
      ((volume : Measure E).prod volume) :=
    hr.aemeasurable.mul (hj.comp_fst.mul hk.comp_snd)
  unfold nearDensity
  rw [← lintegral_indicator hm,← lintegral_indicator hm]
  calc
    _ = ∫⁻ z : E × E, {z : E × E | ‖z.1-z.2‖ ≤ 1}.indicator
        (fun z => nn (‖z.1-z.2‖⁻¹)^2*(ρ (piece g j z.1)*ρ (piece g k z.2))) z.swap
          ∂((volume : Measure E).prod volume) :=
      (lintegral_prod_swap _).symm
    _ = _ := by
      apply lintegral_congr
      intro z
      by_cases hz : ‖z.1-z.2‖ ≤ 1
      · have hz' : ‖z.2-z.1‖ ≤ 1 := by simpa only [norm_sub_rev] using hz
        simp [Set.indicator,hz,hz',Prod.swap,norm_sub_rev,mul_comm,mul_left_comm,mul_assoc]
      · have hz' : ¬‖z.2-z.1‖ ≤ 1 := by simpa only [norm_sub_rev] using hz
        simp [Set.indicator,hz,hz',Prod.swap,norm_sub_rev]
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell
theorem near_density_pair_le_ordered (g : Density) (F : ℝ) (hg : BoundedPhase g F) :
    (∫⁻ z : E × E in {z | ‖z.1-z.2‖ ≤ 1},
      nn (‖z.1-z.2‖⁻¹)^2*ρ (g z.1)*ρ (g z.2)
        ∂((volume : Measure E).prod volume)) ≤
      2*(∑' m : ℕ, ∑' j : ℕ, nearDensity g j (j+m)) := by
  have hm : MeasurableSet {z : E × E | ‖z.1-z.2‖ ≤ 1} := by measurability
  let K : E × E → ℝ≥0∞ := {z : E × E | ‖z.1-z.2‖ ≤ 1}.indicator
    (fun z => nn (‖z.1-z.2‖⁻¹)^2)
  have hK : Measurable K := by
    apply Measurable.indicator _ hm
    unfold nn
    fun_prop
  have hs := density_pair_shell_reconstruction g F hg K hK.aemeasurable
  have hterm (j k : ℕ) : (∫⁻ z : E × E, K z*ρ (piece g j z.1)*ρ (piece g k z.2)
      ∂((volume : Measure E).prod volume)) = nearDensity g j k := by
    unfold nearDensity
    rw [← lintegral_indicator hm]
    apply lintegral_congr
    intro z
    by_cases hz : ‖z.1-z.2‖ ≤ 1
    · simp [K,Set.indicator,hz,mul_assoc]
    · simp [K,Set.indicator,hz]
  simp_rw [hterm] at hs
  have heq : (∫⁻ z : E × E in {z | ‖z.1-z.2‖ ≤ 1},
      nn (‖z.1-z.2‖⁻¹)^2*ρ (g z.1)*ρ (g z.2)
        ∂((volume : Measure E).prod volume)) =
      ∑' j : ℕ, ∑' k : ℕ, nearDensity g j k := by
    rw [← hs]
    rw [← lintegral_indicator hm]
    apply lintegral_congr
    intro z
    by_cases hz : ‖z.1-z.2‖ ≤ 1
    · simp [K,Set.indicator,hz,mul_assoc]
    · simp [K,Set.indicator,hz]
  rw [heq]
  exact symmetric_shell_sum_le (nearDensity g) (near_density_symmetric g F hg)
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell
theorem current_le_density (f : E → ℝ) (hnon : ∀ p, 0 ≤ f p) (z : E) :
    J f (unit z) ≤ ρ f := by
  have hunit : ‖unit z‖ ≤ 1 := by
    by_cases hz : z = 0
    · simp [unit,hz]
    · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      simp [unit,norm_smul,inv_mul_cancel₀ hn]
  unfold J ρ mom
  apply lintegral_mono
  intro p
  apply ENNReal.ofReal_le_ofReal
  have hγp : 0 < γ p := by unfold γ HFM.gamma HFM.bracket; positivity
  have hn : ‖p‖ ≤ γ p := by
    unfold γ HFM.gamma HFM.bracket
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hv : ‖v p‖ ≤ 1 := by
    unfold v HFM.velocity
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hγp)]
    exact (inv_mul_le_one₀ hγp).mpr hn
  have hd : |dot (v p) (unit z)| ≤ 1 :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul hv hunit (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  exact mul_le_mul_of_nonneg_right hd (hnon p)

def nearLongitudinal (g : Density) (j k : ℕ) : ℝ≥0∞ :=
  ∫⁻ z : E × E in {z | ‖z.1-z.2‖ ≤ 1},
    nn (‖z.1-z.2‖⁻¹)^2*
      (J (piece g j z.1) (unit (z.1-z.2))*ρ (piece g k z.2)+
        ρ (piece g j z.1)*J (piece g k z.2) (unit (z.1-z.2)))
    ∂((volume : Measure E).prod volume)

theorem near_longitudinal_split (g : Density) (F : ℝ) (hg : BoundedPhase g F) (j k : ℕ) :
    nearLongitudinal g j k ≤ 2*innerDensity g j k+longitudinalAnnulus g j k := by
  let f := fun z : E × E => nn (‖z.1-z.2‖⁻¹)^2*
    (J (piece g j z.1) (unit (z.1-z.2))*ρ (piece g k z.2)+
      ρ (piece g j z.1)*J (piece g k z.2) (unit (z.1-z.2)))
  have hsub : {z : E × E | ‖z.1-z.2‖ ≤ 1} ⊆
      {z : E × E | ‖z.1-z.2‖ < eta k} ∪ annulus k := by
    intro z hz
    by_cases h : ‖z.1-z.2‖ < eta k
    · exact Or.inl h
    · exact Or.inr ⟨le_of_not_gt h,hz⟩
  have hi : (∫⁻ z : E × E in {z | ‖z.1-z.2‖ < eta k}, f z
      ∂((volume : Measure E).prod volume)) ≤ 2*innerDensity g j k := by
    unfold innerDensity
    rw [← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤)]
    apply lintegral_mono
    intro z
    have hj := current_le_density (piece g j z.1)
      (fun p => Set.indicator_nonneg (fun p _ => hg.nonneg z.1 p) p) (z.1-z.2)
    have hk := current_le_density (piece g k z.2)
      (fun p => Set.indicator_nonneg (fun p _ => hg.nonneg z.2 p) p) (z.1-z.2)
    calc
      f z ≤ nn (‖z.1-z.2‖⁻¹)^2*
          (ρ (piece g j z.1)*ρ (piece g k z.2)+ρ (piece g j z.1)*ρ (piece g k z.2)) :=
        mul_le_mul' le_rfl (add_le_add (mul_le_mul' hj le_rfl) (mul_le_mul' le_rfl hk))
      _ = _ := by ring
  exact ((lintegral_mono_set hsub).trans (lintegral_union_le f _ _)).trans
    (add_le_add hi le_rfl)
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell
theorem longitudinal_annulus_weighted_ordered_sum : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ), BoundedPhase g F → H g < ⊤ →
      (∑' m : ℕ, ∑' j : ℕ,
        nn ((1+(m:ℝ))*logScale (j+m))*longitudinalAnnulus g j (j+m)) ≤
      nn C*(nn F*Y g 2*I₁ g)^(1/(2:ℝ)) := by
  obtain ⟨A,hA,hann⟩ := longitudinal_annulus_sqrt_bound
  obtain ⟨B,hB,hgap⟩ := gap_weighted_sqrt_sum
  refine ⟨A*B,by positivity,?_⟩
  intro g F hg hH
  have hL (k : ℕ) : 0 ≤ logScale k := by
    have hs : 1 ≤ scale k := by unfold scale; exact one_le_pow₀ (by norm_num)
    have hh := Real.log_nonneg hs
    unfold logScale L HFM.logWeight
    linarith
  have hweight (j m : ℕ) : nn ((1+(m:ℝ))*logScale (j+m))*longitudinalAnnulus g j (j+m) ≤
      nn A*(nn F)^(1/(2:ℝ))*nn ((1+(m:ℝ))*(2:ℝ)^(-(m:ℝ)))*
        (nn (logScale (j+m)^2)*energy g (j+m)*interaction g j (j+m))^(1/(2:ℝ)) := by
    have hh := hann g F hg hH j (j+m) (by omega)
    rw [scale_ratio_gap] at hh
    refine (mul_le_mul' le_rfl hh).trans_eq ?_
    have hroot : (nn (logScale (j+m))^2)^(1/(2:ℝ)) = nn (logScale (j+m)) := by
      simpa [one_div] using ENNReal.pow_rpow_inv_natCast (n := 2) (by decide) (nn (logScale (j+m)))
    rw [show nn (logScale (j+m)^2) = nn (logScale (j+m))^2 from ENNReal.ofReal_pow (hL _) 2,
      mul_assoc (nn (logScale (j+m))^2),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2),hroot]
    unfold nn
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 1+(m:ℝ)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 1+(m:ℝ))]
    simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)]
    ring
  calc
    _ ≤ ∑' m : ℕ, ∑' j : ℕ,
        nn A*(nn F)^(1/(2:ℝ))*nn ((1+(m:ℝ))*(2:ℝ)^(-(m:ℝ)))*
          (nn (logScale (j+m)^2)*energy g (j+m)*interaction g j (j+m))^(1/(2:ℝ)) :=
      ENNReal.tsum_le_tsum fun m => ENNReal.tsum_le_tsum fun j => hweight j m
    _ = nn A*(nn F)^(1/(2:ℝ))*
        (∑' m : ℕ, nn ((1+(m:ℝ))*(2:ℝ)^(-(m:ℝ)))*
          ∑' j : ℕ, (nn (logScale (j+m)^2)*energy g (j+m)*interaction g j (j+m))^(1/(2:ℝ))) := by
      simp_rw [mul_assoc,ENNReal.tsum_mul_left]
    _ ≤ nn A*(nn F)^(1/(2:ℝ))*(nn B*(Y g 2*I₁ g)^(1/(2:ℝ))) :=
      mul_le_mul' le_rfl (hgap g F hg hH 2 (Or.inr rfl))
    _ = _ := by
      rw [show nn F*Y g 2*I₁ g = nn F*(Y g 2*I₁ g) by ring,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)]
      unfold nn
      rw [ENNReal.ofReal_mul hA.le]
      simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)]
      ring
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell
theorem inner_density_weighted_ordered_sum : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ), BoundedPhase g F → H g < ⊤ →
      (∑' m : ℕ, ∑' j : ℕ,
        nn ((1+(m:ℝ))*logScale (j+m))*innerDensity g j (j+m)) ≤ nn (C*F)*H g := by
  obtain ⟨A,hA,hinner⟩ := inner_density_shell_bound
  obtain ⟨B,hB,hgap⟩ := inner_shell_gap_sum
  refine ⟨A*B,by positivity,?_⟩
  intro g F hg hH
  have hF : 0 ≤ F := (hg.nonneg 0 0).trans (hg.bound 0 0)
  have hL (k : ℕ) : 0 < logScale k := by
    have hs : 1 ≤ scale k := by unfold scale; exact one_le_pow₀ (by norm_num)
    have hh := Real.log_nonneg hs
    unfold logScale L HFM.logWeight
    linarith
  have hlocal (j m : ℕ) :
      nn ((1+(m:ℝ))*logScale (j+m))*innerDensity g j (j+m) ≤
      nn (A*F)*nn ((1+(m:ℝ))*(2:ℝ)^(-3*(m:ℝ)))*energy g (j+m) := by
    have hi := hinner g F hg hH j (j+m) (by omega)
    rw [← inner_density_product_eq g F hg j (j+m)] at hi
    simp only [Nat.add_sub_cancel_left] at hi
    refine (mul_le_mul' le_rfl hi).trans_eq ?_
    rw [← mul_assoc]
    unfold nn
    rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (hL _).le),
      ← ENNReal.ofReal_mul (mul_nonneg hA.le hF)]
    congr 1
    field_simp [(hL (j+m)).ne']
  calc
    _ ≤ ∑' m : ℕ, ∑' j : ℕ,
        nn (A*F)*nn ((1+(m:ℝ))*(2:ℝ)^(-3*(m:ℝ)))*energy g (j+m) :=
      ENNReal.tsum_le_tsum fun m => ENNReal.tsum_le_tsum fun j => hlocal j m
    _ = nn (A*F)*(∑' m : ℕ, nn ((1+(m:ℝ))*(2:ℝ)^(-3*(m:ℝ)))*
        ∑' j : ℕ, energy g (j+m)) := by simp_rw [mul_assoc,ENNReal.tsum_mul_left]
    _ ≤ nn (A*F)*(nn B*H g) := mul_le_mul' le_rfl (hgap g F hg hH)
    _ = _ := by
      unfold nn
      rw [← mul_assoc,← ENNReal.ofReal_mul (mul_nonneg hA.le hF)]
      congr 1
      ring
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell
theorem near_longitudinal_weighted_ordered_sum : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ), BoundedPhase g F → H g < ⊤ →
      (∑' m : ℕ, ∑' j : ℕ,
        nn ((1+(m:ℝ))*logScale (j+m))*nearLongitudinal g j (j+m)) ≤ averagedRHS C F g 2 := by
  obtain ⟨A,hA,hinner⟩ := inner_density_weighted_ordered_sum
  obtain ⟨B,hB,hann⟩ := longitudinal_annulus_weighted_ordered_sum
  refine ⟨2*A+B,by positivity,?_⟩
  intro g F hg hH
  have hF : 0 ≤ F := (hg.nonneg 0 0).trans (hg.bound 0 0)
  calc
    _ ≤ ∑' m : ℕ, ∑' j : ℕ,
        (2*(nn ((1+(m:ℝ))*logScale (j+m))*innerDensity g j (j+m))+
          nn ((1+(m:ℝ))*logScale (j+m))*longitudinalAnnulus g j (j+m)) := by
      apply ENNReal.tsum_le_tsum
      intro m
      apply ENNReal.tsum_le_tsum
      intro j
      have hh := mul_le_mul' (le_refl (nn ((1+(m:ℝ))*logScale (j+m)))) (near_longitudinal_split g F hg j (j+m))
      simpa only [mul_add,mul_assoc,mul_left_comm,mul_comm] using hh
    _ = 2*(∑' m : ℕ, ∑' j : ℕ,
          nn ((1+(m:ℝ))*logScale (j+m))*innerDensity g j (j+m))+
        (∑' m : ℕ, ∑' j : ℕ,
          nn ((1+(m:ℝ))*logScale (j+m))*longitudinalAnnulus g j (j+m)) := by
      simp_rw [ENNReal.tsum_add,ENNReal.tsum_mul_left]
    _ ≤ 2*(nn (A*F)*H g)+nn B*(nn F*Y g 2*I₁ g)^(1/(2:ℝ)) :=
      add_le_add (mul_le_mul' le_rfl (hinner g F hg hH)) (hann g F hg hH)
    _ ≤ _ := by
      unfold averagedRHS
      rw [add_comm]
      apply add_le_add
      · exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
      · unfold nn
        rw [← mul_assoc,show (2:ℝ≥0∞)=ENNReal.ofReal (2:ℝ) by norm_num,
          ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by nlinarith)) le_rfl
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell
/-- The literal phase kernel owner used for shell partition and canonical commutators. -/
def phasePairCost (K : (E × E) × (E × E) → ℝ≥0∞) (g : Density) : ℝ≥0∞ :=
  ∫⁻ z : (E × E) × (E × E), K z*nn (g z.1.1 z.1.2)*nn (g z.2.1 z.2.2)
    ∂(((volume : Measure E).prod volume).prod ((volume : Measure E).prod volume))

theorem phase_pair_shell_reconstruction (g : Density) (F : ℝ) (hg : BoundedPhase g F)
    (K : (E × E) × (E × E) → ℝ≥0∞)
    (hK : AEMeasurable K
      (((volume : Measure E).prod volume).prod ((volume : Measure E).prod volume))) :
    phasePairCost K g = ∑' j : ℕ, ∑' k : ℕ,
      ∫⁻ z : (E × E) × (E × E), K z*nn (piece g j z.1.1 z.1.2)*nn (piece g k z.2.1 z.2.2)
        ∂(((volume : Measure E).prod volume).prod ((volume : Measure E).prod volume)) := by
  have hgm : AEMeasurable (Function.uncurry g) ((volume : Measure E).prod volume) := by
    have hh := hg.measurable
    rw [Measure.volume_eq_prod] at hh
    exact hh
  apply pair_partition_tsum ((volume : Measure E).prod volume)
    (fun z => nn (g z.1 z.2)) (fun j z => nn (piece g j z.1 z.2)) K
  · intro j
    exact (hgm.indicator ((shell_partition.1 j).preimage measurable_snd)).ennreal_ofReal
  · exact hK
  · intro z
    exact pointwise_piece_tsum g z.1 z.2
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell
theorem phase_integral_iterated (f : (E × E) × (E × E) → ℝ≥0∞)
    (hf : AEMeasurable f
      (((volume : Measure E).prod volume).prod ((volume : Measure E).prod volume))) :
    (∫⁻ z, f z ∂(((volume : Measure E).prod volume).prod ((volume : Measure E).prod volume))) =
      ∫⁻ x : E, ∫⁻ p : E, ∫⁻ y : E, ∫⁻ q : E, f ((x,p),(y,q)) := by
  have hsection {α β T : Type} [MeasurableSpace α] [MeasurableSpace β]
      [MeasurableSpace T] {ν : Measure α} {η : Measure β} [SFinite η]
      {f : α × β → T} (hh : AEMeasurable f (ν.prod η)) :
      ∀ᵐ x ∂ν, AEMeasurable (fun y => f (x,y)) η := by
    filter_upwards [Measure.ae_ae_of_ae_prod hh.ae_eq_mk] with x hx
    have hx' : (fun y => f (x,y)) =ᵐ[η] (fun y => hh.mk f (x,y)) := hx
    exact ((hh.measurable_mk.comp (measurable_prodMk_left (x := x))).aemeasurable).congr hx'.symm
  rw [lintegral_prod _ hf,lintegral_prod _ hf.lintegral_prod_right']
  have hs := Measure.ae_ae_of_ae_prod (hsection hf)
  apply lintegral_congr_ae
  filter_upwards [hs] with x hx
  apply lintegral_congr_ae
  filter_upwards [hx] with p hp
  exact lintegral_prod _ hp
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell
def logPairKernel (z : (E × E) × (E × E)) : ℝ≥0∞ :=
  nn (|L (γ z.1.2)-L (γ z.2.2)|/‖z.1.1-z.2.1‖^2)

def phiPairKernel (z : (E × E) × (E × E)) : ℝ≥0∞ :=
  nn ((1/2:ℝ)*|Φprime z.1.2-Φprime z.2.2|/‖z.1.1-z.2.1‖^2*
    (|dot (v z.1.2) (unit (z.1.1-z.2.1))|+
      |dot (v z.2.2) (unit (z.1.1-z.2.1))|))

theorem canonical_log_phase (g : Density) (F : ℝ) (hg : BoundedPhase g F) :
    CLog g = phasePairCost logPairKernel g := by
  have hgm : AEMeasurable (Function.uncurry g) ((volume : Measure E).prod volume) := by
    have hh := hg.measurable
    rw [Measure.volume_eq_prod] at hh
    exact hh
  have hK : Measurable logPairKernel := by
    unfold logPairKernel nn L HFM.logWeight γ HFM.gamma HFM.bracket
    fun_prop
  have hm : AEMeasurable (fun z : (E × E) × (E × E) =>
      logPairKernel z*nn (g z.1.1 z.1.2)*nn (g z.2.1 z.2.2))
      (((volume : Measure E).prod volume).prod ((volume : Measure E).prod volume)) :=
    (hK.aemeasurable.mul hgm.ennreal_ofReal.comp_fst).mul hgm.ennreal_ofReal.comp_snd
  unfold phasePairCost
  rw [phase_integral_iterated _ hm]
  unfold CLog
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro p
  apply lintegral_congr
  intro y
  apply lintegral_congr
  intro q
  unfold logPairKernel nn
  rw [ENNReal.ofReal_mul (mul_nonneg (div_nonneg (abs_nonneg _) (sq_nonneg _)) (hg.nonneg x p)),
    ENNReal.ofReal_mul (div_nonneg (abs_nonneg _) (sq_nonneg _))]
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell
theorem canonical_phi_phase (g : Density) (F : ℝ) (hg : BoundedPhase g F) :
    QΦ g = phasePairCost phiPairKernel g := by
  have hgm : AEMeasurable (Function.uncurry g) ((volume : Measure E).prod volume) := by
    have hh := hg.measurable
    rw [Measure.volume_eq_prod] at hh
    exact hh
  have hK : Measurable phiPairKernel := by
    have hgamma : Measurable (γ : E → ℝ) := by unfold γ HFM.gamma HFM.bracket; fun_prop
    have hv : Measurable (v : E → E) := by unfold v HFM.velocity; fun_prop
    have hu : Measurable (unit : E → E) := by unfold unit; fun_prop
    unfold phiPairKernel nn Φprime L HFM.logWeight dot
    fun_prop
  have hm : AEMeasurable (fun z : (E × E) × (E × E) =>
      phiPairKernel z*nn (g z.1.1 z.1.2)*nn (g z.2.1 z.2.2))
      (((volume : Measure E).prod volume).prod ((volume : Measure E).prod volume)) :=
    (hK.aemeasurable.mul hgm.ennreal_ofReal.comp_fst).mul hgm.ennreal_ofReal.comp_snd
  unfold phasePairCost
  rw [phase_integral_iterated _ hm]
  unfold QΦ nn
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro p
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro y
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro q
  have hc : 0 ≤ (1/2:ℝ)*|Φprime p-Φprime q|/‖x-y‖^2*
      (|dot (v p) (unit (x-y))|+|dot (v q) (unit (x-y))|) := by positivity
  unfold phiPairKernel nn
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2),
    ← ENNReal.ofReal_mul hc,
    ← ENNReal.ofReal_mul (mul_nonneg hc (hg.nonneg x p))]
  congr 1
  ring
end HFM.Static.EnergyShell

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Static.FieldPair

theorem density_le_rho (g : Density) (hn : ∀ x p, 0 ≤ g x p) (x : E) :
    nn (density g x) ≤ ρ (g x) := by
  by_cases hi : Integrable (g x)
  · exact (density_extended_bridge g x (hn x) hi).le
  · simp [density,HFM.density,integral_undef hi,nn]

theorem coulomb_norm (z : E) : ‖coulomb z‖ = (‖z‖^2)⁻¹ := by
  by_cases hz : z=0
  · simp [hz,coulomb,HFM.coulomb]
  · have hn := norm_ne_zero_iff.mpr hz
    simp only [coulomb,HFM.coulomb,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg z) 3))]
    field_simp

/-- The canonical field representative is bounded by the literal density pair,
even if a Bochner integral is assigned its default value. -/
theorem work_le_density_pair (g : Density) (hn : ∀ x p, 0 ≤ g x p) :
    W g ≤ ∫⁻ x : E, ∫⁻ y : E,
      nn ((‖x-y‖^2)⁻¹) * ρ (g x) * ρ (g y) := by
  have hdn (x : E) : 0 ≤ density g x := integral_nonneg (hn x)
  have hfield (x : E) : nn ‖field g x‖ ≤
      ∫⁻ y : E, nn ((‖x-y‖^2)⁻¹)*ρ (g y) := by
    have hh : nn ‖field g x‖ ≤ ∫⁻ y : E, nn ‖fieldIntegrand g x y‖ := by
      simpa only [field,HFM.electricField,fieldIntegrand,density,nn,ofReal_norm] using
        (enorm_integral_le_lintegral_enorm (fieldIntegrand g x))
    refine hh.trans (lintegral_mono fun y => ?_)
    have hid : ‖fieldIntegrand g x y‖ = density g y * (‖x-y‖^2)⁻¹ := by
      simp only [fieldIntegrand,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hdn y),coulomb_norm]
    rw [hid]
    change ENNReal.ofReal (density g y * (‖x-y‖^2)⁻¹) ≤ _
    rw [ENNReal.ofReal_mul (hdn y)]
    calc
      _ ≤ ρ (g y)*nn ((‖x-y‖^2)⁻¹) := mul_le_mul' (density_le_rho g hn y) le_rfl
      _ = _ := mul_comm _ _
  unfold W
  apply lintegral_mono
  intro x
  change ENNReal.ofReal (density g x*‖field g x‖) ≤ _
  rw [ENNReal.ofReal_mul (hdn x)]
  calc
    _ ≤ nn (density g x) * (∫⁻ y : E, nn ((‖x-y‖^2)⁻¹)*ρ (g y)) :=
      mul_le_mul' le_rfl (hfield x)
    _ = ∫⁻ y : E, nn (density g x)*(nn ((‖x-y‖^2)⁻¹)*ρ (g y)) :=
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ _ := lintegral_mono fun y => by
      calc
        _ ≤ ρ (g x)*(nn ((‖x-y‖^2)⁻¹)*ρ (g y)) :=
          mul_le_mul' (density_le_rho g hn x) le_rfl
        _ = _ := by ring

theorem coulomb_unit (z : E) : coulomb z = (‖z‖^2)⁻¹ • unit z := by
  by_cases hz : z = 0
  · simp [hz,coulomb,HFM.coulomb,unit]
  · have hn := norm_ne_zero_iff.mpr hz
    unfold coulomb HFM.coulomb unit
    rw [smul_smul]
    congr 1
    field_simp

/-- Direction is retained before applying the integral triangle inequality. -/
theorem field_direction_le_pair (g : Density) (hn : ∀ x p, 0 ≤ g x p)
    (x p : E) :
    nn (|dot (v p) (field g x)|) ≤ ∫⁻ y : E,
      nn ((‖x-y‖^2)⁻¹*|dot (v p) (unit (x-y))|)*ρ (g y) := by
  have hf : field g x = ∫ y, fieldIntegrand g x y := rfl
  by_cases hi : Integrable (fieldIntegrand g x)
  · have heq : dot (v p) (field g x) = ∫ y, dot (v p) (fieldIntegrand g x y) := by
      rw [hf]
      simpa only [dot,innerSL_apply_apply] using
        ((innerSL ℝ (v p)).integral_comp_comm hi).symm
    rw [heq]
    have hh : nn (|∫ y, dot (v p) (fieldIntegrand g x y)|) ≤
        ∫⁻ y, nn (|dot (v p) (fieldIntegrand g x y)|) := by
      simpa only [nn,← ofReal_norm,Real.norm_eq_abs] using
        (enorm_integral_le_lintegral_enorm (fun y => dot (v p) (fieldIntegrand g x y)))
    refine hh.trans (lintegral_mono fun y => ?_)
    have hdn : 0 ≤ density g y := integral_nonneg (hn y)
    have hid : |dot (v p) (fieldIntegrand g x y)| =
        density g y * ((‖x-y‖^2)⁻¹*|dot (v p) (unit (x-y))|) := by
      simp only [fieldIntegrand,coulomb_unit,dot,inner_smul_right,abs_mul,
        abs_of_nonneg hdn,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖x-y‖))]
    rw [hid]
    change ENNReal.ofReal (density g y * _) ≤ _
    rw [ENNReal.ofReal_mul hdn]
    calc
      _ ≤ ρ (g y)*nn ((‖x-y‖^2)⁻¹*|dot (v p) (unit (x-y))|) :=
        mul_le_mul' (density_le_rho g hn y) le_rfl
      _ = _ := mul_comm _ _
  · rw [hf,integral_undef hi]
    simp [dot,nn]

/-- The canonical logarithmic work is bounded by its directional pair kernel. -/
theorem logarithmic_work_le_pair (g : Density) (hn : ∀ x p, 0 ≤ g x p) :
    R₁ g ≤ ∫⁻ x : E, ∫⁻ p : E, ∫⁻ y : E,
      nn (L (γ p)*g x p)*
        (nn ((‖x-y‖^2)⁻¹*|dot (v p) (unit (x-y))|)*ρ (g y)) := by
  unfold R₁
  apply lintegral_mono
  intro x
  apply lintegral_mono
  intro p
  dsimp only
  have hγ : 1 ≤ γ p := by
    unfold γ HFM.gamma HFM.bracket
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖p‖])
  have hL : 0 ≤ L (γ p) := by
    have hh := Real.log_nonneg hγ
    unfold L HFM.logWeight
    linarith
  have hfac : nn (L (γ p)*|dot (v p) (field g x)| *g x p) =
      nn (L (γ p)*g x p)*nn (|dot (v p) (field g x)|) := by
    unfold nn
    rw [← ENNReal.ofReal_mul (mul_nonneg hL (hn x p))]
    congr 1
    ring
  rw [hfac]
  calc
    _ ≤ nn (L (γ p)*g x p) * (∫⁻ y : E,
        nn ((‖x-y‖^2)⁻¹*|dot (v p) (unit (x-y))|)*ρ (g y)) :=
      mul_le_mul' le_rfl (field_direction_le_pair g hn x p)
    _ = _ := (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
end HFM.Static.FieldPair

namespace HFM.Static.EnergyShell
theorem density_aemeasurable (g : Density) (F : ℝ) (hg : BoundedPhase g F) :
    AEMeasurable (fun x => ρ (g x)) volume := by
  have hgm : AEMeasurable (Function.uncurry g) ((volume : Measure E).prod volume) := by
    have hh := hg.measurable
    rw [Measure.volume_eq_prod] at hh
    exact hh
  simpa only [ρ,mom,one_mul,nn,Function.uncurry] using hgm.ennreal_ofReal.lintegral_prod_right'

theorem spatial_far_density_le_mass_sq (g : Density) (F : ℝ) (hg : BoundedPhase g F) :
    (∫⁻ z : E × E in {z | 1 < ‖z.1-z.2‖},
      nn (‖z.1-z.2‖⁻¹)^2*ρ (g z.1)*ρ (g z.2)
        ∂((volume : Measure E).prod volume)) ≤ mass g^2 := by
  have hρ := density_aemeasurable g F hg
  have hm : MeasurableSet {z : E × E | 1 < ‖z.1-z.2‖} := by measurability
  calc
    _ ≤ ∫⁻ z : E × E in {z | 1 < ‖z.1-z.2‖}, ρ (g z.1)*ρ (g z.2)
        ∂((volume : Measure E).prod volume) := by
      apply setLIntegral_mono_ae' hm
      filter_upwards with z hz
      have hi : ‖z.1-z.2‖⁻¹ ≤ 1 := by
        exact (inv_le_one₀ (lt_trans zero_lt_one hz)).mpr hz.le
      have hn : nn (‖z.1-z.2‖⁻¹) ≤ 1 := by
        exact (ENNReal.ofReal_le_ofReal hi).trans_eq (by simp [nn])
      have hs : nn (‖z.1-z.2‖⁻¹)^2 ≤ 1 := by simpa using pow_le_pow_left' hn 2
      simpa only [one_mul] using mul_le_mul' (mul_le_mul' hs le_rfl) le_rfl
    _ ≤ ∫⁻ z : E × E, ρ (g z.1)*ρ (g z.2)
        ∂((volume : Measure E).prod volume) := by simpa only [Measure.restrict_univ] using (lintegral_mono_set (Set.subset_univ _) : _ ≤ ∫⁻ z : E × E in Set.univ, ρ (g z.1)*ρ (g z.2) ∂((volume : Measure E).prod volume))
    _ = _ := by rw [lintegral_prod_mul hρ hρ]; simp only [mass,pow_two]

theorem root_work_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ), BoundedPhase g F → H g < ⊤ →
      W g ≤ averagedRHS C F g 1+mass g^2 := by
  obtain ⟨C,hC,hnear⟩ := near_density_ordered_sum
  refine ⟨2*C,by positivity,?_⟩
  intro g F hg hH
  let f : E × E → ℝ≥0∞ := fun z => nn (‖z.1-z.2‖⁻¹)^2*ρ (g z.1)*ρ (g z.2)
  have hρ := density_aemeasurable g F hg
  have hr : Measurable (fun z : E × E => nn (‖z.1-z.2‖⁻¹)^2) := by
    unfold nn
    fun_prop
  have hf : AEMeasurable f ((volume : Measure E).prod volume) :=
    (hr.aemeasurable.mul hρ.comp_fst).mul hρ.comp_snd
  have hW : W g ≤ ∫⁻ z : E × E, f z ∂((volume : Measure E).prod volume) := by
    have hh := FieldPair.work_le_density_pair g hg.nonneg
    rw [lintegral_prod _ hf]
    convert hh using 1
    apply lintegral_congr
    intro x
    apply lintegral_congr
    intro y
    have he : nn ((‖x-y‖^2)⁻¹) = nn (‖x-y‖⁻¹)^2 := by
      rw [← inv_pow]
      exact ENNReal.ofReal_pow (by positivity) 2
    simp only [f,he]
  have hm : MeasurableSet {z : E × E | ‖z.1-z.2‖ ≤ 1} := by measurability
  calc
    _ ≤ ∫⁻ z : E × E, f z ∂((volume : Measure E).prod volume) := hW
    _ = (∫⁻ z : E × E in {z | ‖z.1-z.2‖ ≤ 1}, f z ∂((volume : Measure E).prod volume))+
        (∫⁻ z : E × E in {z | 1 < ‖z.1-z.2‖}, f z ∂((volume : Measure E).prod volume)) := by
      simpa only [Set.compl_setOf,not_le] using (lintegral_add_compl f hm).symm
    _ ≤ 2*(∑' m : ℕ, ∑' j : ℕ, nearDensity g j (j+m))+mass g^2 :=
      add_le_add (near_density_pair_le_ordered g F hg) (spatial_far_density_le_mass_sq g F hg)
    _ ≤ 2*averagedRHS C F g 1+mass g^2 :=
      add_le_add (mul_le_mul' le_rfl (hnear g F hg hH)) le_rfl
    _ = _ := by
      unfold averagedRHS nn
      have htwo : (2:ℝ≥0∞) = ENNReal.ofReal (2:ℝ) := by norm_num
      rw [htwo,show 2*C*F = 2*(C*F) by ring,
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      ring
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell
def workPairKernel (z : (E × E) × (E × E)) : ℝ≥0∞ :=
  nn (L (γ z.1.2)*|dot (v z.1.2) (unit (z.1.1-z.2.1))|/‖z.1.1-z.2.1‖^2)

theorem canonical_work_phase_le (g : Density) (F : ℝ) (hg : BoundedPhase g F) :
    R₁ g ≤ phasePairCost workPairKernel g := by
  have hgm : AEMeasurable (Function.uncurry g) ((volume : Measure E).prod volume) := by
    have hh := hg.measurable
    rw [Measure.volume_eq_prod] at hh
    exact hh
  have hK : Measurable workPairKernel := by
    have hgamma : Measurable (γ : E → ℝ) := by unfold γ HFM.gamma HFM.bracket; fun_prop
    have hv : Measurable (v : E → E) := by unfold v HFM.velocity; fun_prop
    have hu : Measurable (unit : E → E) := by unfold unit; fun_prop
    unfold workPairKernel nn L HFM.logWeight dot
    fun_prop
  have hm : AEMeasurable (fun z : (E × E) × (E × E) =>
      workPairKernel z*nn (g z.1.1 z.1.2)*nn (g z.2.1 z.2.2))
      (((volume : Measure E).prod volume).prod ((volume : Measure E).prod volume)) :=
    (hK.aemeasurable.mul hgm.ennreal_ofReal.comp_fst).mul hgm.ennreal_ofReal.comp_snd
  unfold phasePairCost
  rw [phase_integral_iterated _ hm]
  refine (FieldPair.logarithmic_work_le_pair g hg.nonneg).trans_eq ?_
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro p
  apply lintegral_congr
  intro y
  have hγ : 1 ≤ γ p := by
    unfold γ HFM.gamma HFM.bracket
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖p‖])
  have hL : 0 ≤ L (γ p) := by
    have hh := Real.log_nonneg hγ
    change 0 ≤ 1+Real.log (γ p)
    linarith
  unfold ρ mom
  simp only [one_mul]
  unfold nn
  rw [← mul_assoc,← lintegral_const_mul' _ _
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  apply lintegral_congr
  intro q
  unfold workPairKernel nn
  simp only [div_eq_mul_inv]
  rw [ENNReal.ofReal_mul (mul_nonneg hL (abs_nonneg _)),
    ENNReal.ofReal_mul hL,ENNReal.ofReal_mul hL,
    ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _))]
  ring
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell
theorem phase_integral_shuffle (f : (E × E) → (E × E) → ℝ≥0∞)
      (hf : AEMeasurable (Function.uncurry f) (((volume : Measure E).prod volume).prod ((volume : Measure E).prod volume))) :
      (∫⁻ x, ∫⁻ y, ∫⁻ p, ∫⁻ q, f (x,y) (p,q)) =
        ∫⁻ x, ∫⁻ p, ∫⁻ y, ∫⁻ q, f (x,y) (p,q) := by
  have hsection {α β T : Type} [MeasurableSpace α] [MeasurableSpace β]
      [MeasurableSpace T] {ν : Measure α} {η : Measure β} [SFinite η]
      {f : α × β → T} (hf : AEMeasurable f (ν.prod η)) :
      ∀ᵐ x ∂ν, AEMeasurable (fun y => f (x,y)) η := by
    filter_upwards [Measure.ae_ae_of_ae_prod hf.ae_eq_mk] with x hx
    have hx' : (fun y => f (x,y)) =ᵐ[η] (fun y => hf.mk f (x,y)) := hx
    exact ((hf.measurable_mk.comp (measurable_prodMk_left (x := x))).aemeasurable).congr hx'.symm

  have h1 := hf.comp_quasiMeasurePreserving
    (measurePreserving_prodAssoc ((volume : Measure E).prod volume) (volume : Measure E) (volume : Measure E)).quasiMeasurePreserving
  have h2 := h1.lintegral_prod_right'
  have h3 := h2.comp_quasiMeasurePreserving
    (measurePreserving_prodAssoc (volume : Measure E) (volume : Measure E) (volume : Measure E)).symm.quasiMeasurePreserving
  apply lintegral_congr_ae
  filter_upwards [hsection h3] with x hx
  exact lintegral_lintegral_swap hx
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell

def longitudinalPhaseKernel (z : (E × E) × (E × E)) : ℝ≥0∞ :=
  nn ((|dot (v z.1.2) (unit (z.1.1-z.2.1))|+
    |dot (v z.2.2) (unit (z.1.1-z.2.1))|)/‖z.1.1-z.2.1‖^2)

theorem log_kernel_shell_bound : ∃ C : ℝ, 0 < C ∧
    ∀ j k : ℕ, ∀ x p y q : E, j ≤ k → p ∈ shell j → q ∈ shell k →
    logPairKernel ((x,p),(y,q)) ≤ nn (C*(1+((k-j:ℕ):ℝ)))*nn (‖x-y‖⁻¹)^2 := by
  obtain ⟨C,hC,hbound⟩ := shell_log_difference_bound
  refine ⟨C,hC,?_⟩
  intro j k x p y q hjk hp hq
  have hc : 0 ≤ C*(1+((k-j:ℕ):ℝ)) := by positivity
  have hh := div_le_div_of_nonneg_right (hbound j k p q hjk hp hq) (sq_nonneg ‖x-y‖)
  apply (ENNReal.ofReal_le_ofReal hh).trans_eq
  unfold nn
  rw [div_eq_mul_inv,ENNReal.ofReal_mul hc,← inv_pow,ENNReal.ofReal_pow (inv_nonneg.mpr (norm_nonneg _))]

theorem phi_kernel_shell_bound : ∃ C : ℝ, 0 < C ∧
    ∀ j k : ℕ, ∀ x p y q : E, j ≤ k → p ∈ shell j → q ∈ shell k →
    phiPairKernel ((x,p),(y,q)) ≤
      nn (C*(1+((k-j:ℕ):ℝ))*logScale k)*longitudinalPhaseKernel ((x,p),(y,q)) := by
  obtain ⟨C,hC,hbound⟩ := shell_PhiPrime_difference_bound
  refine ⟨C,hC,?_⟩
  intro j k x p y q hjk hp hq
  have hL : 0 ≤ logScale k := by
    unfold logScale L HFM.logWeight
    have hh := Real.log_nonneg (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) : 1 ≤ scale k)
    change 0 ≤ Real.log (scale k) at hh
    linarith
  have hc : 0 ≤ C*(1+((k-j:ℕ):ℝ))*logScale k := by positivity
  have hd : (1/2:ℝ)*|Φprime p-Φprime q| ≤ C*(1+((k-j:ℕ):ℝ))*logScale k := by
    have hh := hbound j k p q hjk hp hq
    nlinarith [abs_nonneg (Φprime p-Φprime q)]
  have hb : 0 ≤ (|dot (v p) (unit (x-y))|+|dot (v q) (unit (x-y))|)/‖x-y‖^2 := by positivity
  unfold phiPairKernel longitudinalPhaseKernel nn
  rw [← ENNReal.ofReal_mul hc]
  apply ENNReal.ofReal_le_ofReal
  have hh := mul_le_mul_of_nonneg_right hd hb
  convert hh using 1 <;> first | rfl | ring
end HFM.Static.EnergyShell


namespace HFM.Static.EnergyShell
theorem work_kernel_shell_bound : ∃ C : ℝ, 0 < C ∧
    ∀ j k : ℕ, ∀ x p y q : E, j ≤ k → p ∈ shell j → q ∈ shell k →
    workPairKernel ((x,p),(y,q)) ≤
      nn (C*(1+((k-j:ℕ):ℝ))*logScale k)*longitudinalPhaseKernel ((x,p),(y,q)) := by
  obtain ⟨C,hC,hbound⟩ := shell_log_sum_bound
  refine ⟨C,hC,?_⟩
  intro j k x p y q hjk hp hq
  have hγ (z : E) : 1 ≤ γ z := by
    unfold γ HFM.gamma HFM.bracket
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖z‖])
  have hL (z : E) : 0 ≤ L (γ z) := by
    have hh := Real.log_nonneg (hγ z)
    change 0 ≤ 1+Real.log (γ z)
    linarith
  have hlog : 0 ≤ logScale k := by
    have hh := Real.log_nonneg (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) : 1 ≤ scale k)
    change 0 ≤ 1+Real.log (scale k)
    change 0 ≤ Real.log (scale k) at hh
    linarith
  have hc : 0 ≤ C*(1+((k-j:ℕ):ℝ))*logScale k := by positivity
  have hcoeff : L (γ p) ≤ C*(1+((k-j:ℕ):ℝ))*logScale k := by
    have hh := hbound j k p q hjk hp hq
    have hbase : L (γ p) ≤ C*logScale k := by linarith [hL q]
    apply hbase.trans
    have hh := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 1+((k-j:ℕ):ℝ) from le_add_of_nonneg_right (Nat.cast_nonneg _)) (mul_nonneg hC.le hlog)
    convert hh using 1 <;> ring
  unfold workPairKernel longitudinalPhaseKernel nn
  rw [← ENNReal.ofReal_mul hc]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_div_of_nonneg_right
    (mul_le_mul hcoeff (show |dot (v p) (unit (x-y))| ≤ |dot (v p) (unit (x-y))|+|dot (v q) (unit (x-y))| from le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _) hc)
    (sq_nonneg ‖x-y‖)).trans_eq
  ring
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell

theorem momentum_longitudinal_product (g₁ g₂ : E → ℝ) (n : E)
    (hm₁ : AEMeasurable g₁ volume) (hm₂ : AEMeasurable g₂ volume)
    (hn₁ : ∀ p, 0 ≤ g₁ p) (hn₂ : ∀ q, 0 ≤ g₂ q) :
    (∫⁻ p : E, ∫⁻ q : E,
      nn ((|dot (v p) n|+|dot (v q) n|)*g₁ p*g₂ q)) =
      J g₁ n*ρ g₂+ρ g₁*J g₂ n := by
  have hgamma : Measurable (γ : E → ℝ) := by unfold γ HFM.gamma HFM.bracket; fun_prop
  have hv : Measurable (v : E → E) := by unfold v HFM.velocity; fun_prop
  have hd : Measurable (fun p : E => |dot (v p) n|) := by unfold dot; fun_prop
  have ha := (hd.aemeasurable.mul hm₁).ennreal_ofReal
  change AEMeasurable (fun p : E => ENNReal.ofReal (|dot (v p) n| *g₁ p)) volume at ha
  have hb := hm₁.ennreal_ofReal
  have hc := hm₂.ennreal_ofReal
  have he := (hd.aemeasurable.mul hm₂).ennreal_ofReal
  have hpoint (p q : E) : nn ((|dot (v p) n|+|dot (v q) n|)*g₁ p*g₂ q) =
      nn (|dot (v p) n| *g₁ p)*nn (g₂ q)+nn (g₁ p)*nn (|dot (v q) n| *g₂ q) := by
    unfold nn
    rw [← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (hn₁ p)),
      ← ENNReal.ofReal_mul (hn₁ p),← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (abs_nonneg _) (hn₁ p)) (hn₂ q))
        (mul_nonneg (hn₁ p) (mul_nonneg (abs_nonneg _) (hn₂ q)))]
    congr 1
    ring
  simp_rw [hpoint]
  have hinner (p : E) : (∫⁻ q : E,
      nn (|dot (v p) n| *g₁ p)*nn (g₂ q)+nn (g₁ p)*nn (|dot (v q) n| *g₂ q)) =
      nn (|dot (v p) n| *g₁ p)*ρ g₂+nn (g₁ p)*J g₂ n := by
    unfold nn
    rw [lintegral_add_left' (hc.const_mul _),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp only [ρ,J,mom,one_mul,nn]
  simp_rw [hinner]
  unfold nn
  rw [lintegral_add_left' (ha.mul_const _),lintegral_mul_const'' _ ha,lintegral_mul_const'' _ hb]
  simp only [ρ,J,mom,one_mul,nn]
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell

theorem current_neg_direction (f : E → ℝ) (n : E) : J f (-n) = J f n := by
  unfold J mom
  apply lintegral_congr
  intro p
  simp only [dot,inner_neg_right,abs_neg]

theorem near_longitudinal_symmetric (g : Density) (j k : ℕ) :
    nearLongitudinal g j k = nearLongitudinal g k j := by
  have hm : MeasurableSet {z : E × E | ‖z.1-z.2‖ ≤ 1} := by measurability
  unfold nearLongitudinal
  rw [← lintegral_indicator hm,← lintegral_indicator hm]
  calc
    _ = ∫⁻ z : E × E, {z : E × E | ‖z.1-z.2‖ ≤ 1}.indicator
        (fun z => nn (‖z.1-z.2‖⁻¹)^2*
          (J (piece g j z.1) (unit (z.1-z.2))*ρ (piece g k z.2)+
            ρ (piece g j z.1)*J (piece g k z.2) (unit (z.1-z.2)))) z.swap
        ∂((volume : Measure E).prod volume) := (lintegral_prod_swap _).symm
    _ = _ := by
      apply lintegral_congr
      intro z
      have hu : unit (z.2-z.1) = -unit (z.1-z.2) :=
        (phase_pair_integrand_swap g z.1 z.2 0 0).1
      by_cases hz : ‖z.1-z.2‖ ≤ 1
      · have hz' : ‖z.2-z.1‖ ≤ 1 := by simpa only [norm_sub_rev] using hz
        simp [Set.indicator,hz,hz',Prod.swap,hu,current_neg_direction,norm_sub_rev,
          mul_comm,mul_left_comm,mul_assoc,add_comm]
      · have hz' : ¬‖z.2-z.1‖ ≤ 1 := by simpa only [norm_sub_rev] using hz
        simp [Set.indicator,hz,hz',Prod.swap,norm_sub_rev]
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell

theorem longitudinal_phase_product (f₁ f₂ : E → ℝ) (x y : E)
    (hm₁ : AEMeasurable f₁ volume) (hm₂ : AEMeasurable f₂ volume)
    (hn₁ : ∀ p, 0 ≤ f₁ p) (hn₂ : ∀ q, 0 ≤ f₂ q) :
    (∫⁻ p : E, ∫⁻ q : E, longitudinalPhaseKernel ((x,p),(y,q))*nn (f₁ p)*nn (f₂ q)) =
      nn (‖x-y‖⁻¹)^2*(J f₁ (unit (x-y))*ρ f₂+ρ f₁*J f₂ (unit (x-y))) := by
  rw [← momentum_longitudinal_product f₁ f₂ (unit (x-y)) hm₁ hm₂ hn₁ hn₂]
  have hc : nn (‖x-y‖⁻¹)^2 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rw [← lintegral_const_mul' _ _ hc]
  apply lintegral_congr
  intro p
  rw [← lintegral_const_mul' _ _ hc]
  apply lintegral_congr
  intro q
  have hd : 0 ≤ |dot (v p) (unit (x-y))|+|dot (v q) (unit (x-y))| := by positivity
  unfold longitudinalPhaseKernel nn
  rw [← ENNReal.ofReal_mul (div_nonneg hd (sq_nonneg _)),
    ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg hd (sq_nonneg _)) (hn₁ p)),
    ← ENNReal.ofReal_pow (inv_nonneg.mpr (norm_nonneg _)),
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  simp only [div_eq_mul_inv,inv_pow]
  ring
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell

def shellPhaseCost (K : (E × E) × (E × E) → ℝ≥0∞)
    (g : Density) (j k : ℕ) : ℝ≥0∞ :=
  ∫⁻ z : (E × E) × (E × E), K z*nn (piece g j z.1.1 z.1.2)*nn (piece g k z.2.1 z.2.2)
    ∂(((volume : Measure E).prod volume).prod ((volume : Measure E).prod volume))

def nearPhaseKernel (K : (E × E) × (E × E) → ℝ≥0∞) :
    (E × E) × (E × E) → ℝ≥0∞ :=
  {z : (E × E) × (E × E) | ‖z.1.1-z.2.1‖ ≤ 1}.indicator K

theorem shell_phase_comparison (g : Density) (j k : ℕ)
    (K T : (E × E) × (E × E) → ℝ≥0∞) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (hbound : ∀ x p y q : E, p ∈ shell j → q ∈ shell k →
      K ((x,p),(y,q)) ≤ c*T ((x,p),(y,q))) :
    shellPhaseCost (nearPhaseKernel K) g j k ≤
      c*shellPhaseCost (nearPhaseKernel T) g j k := by
  unfold shellPhaseCost
  rw [← lintegral_const_mul' _ _ hc]
  apply lintegral_mono
  intro z
  by_cases hp : z.1.2 ∈ shell j
  · by_cases hq : z.2.2 ∈ shell k
    · by_cases hz : ‖z.1.1-z.2.1‖ ≤ 1
      · have hh := mul_le_mul' (mul_le_mul' (hbound z.1.1 z.1.2 z.2.1 z.2.2 hp hq) (le_refl (nn (piece g j z.1.1 z.1.2)))) (le_refl (nn (piece g k z.2.1 z.2.2)))
        simpa only [nearPhaseKernel,Set.indicator,Set.mem_setOf_eq,if_pos hz,mul_assoc] using hh
      · simp [nearPhaseKernel,Set.indicator,hz]
    · simp [piece,hq,nn]
  · simp [piece,hp,nn]
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell

theorem longitudinal_shell_phase_eq (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) (j k : ℕ) :
    shellPhaseCost (nearPhaseKernel longitudinalPhaseKernel) g j k = nearLongitudinal g j k := by
  let μ : Measure (E × E) := volume.prod volume
  have hgamma : Measurable (γ : E → ℝ) := by unfold γ HFM.gamma HFM.bracket; fun_prop
  have hv : Measurable (v : E → E) := by unfold v HFM.velocity; fun_prop
  have hu : Measurable (unit : E → E) := by unfold unit; fun_prop
  have hK : Measurable longitudinalPhaseKernel := by
    unfold longitudinalPhaseKernel nn dot
    fun_prop
  have hnear : Measurable (nearPhaseKernel longitudinalPhaseKernel) := by
    apply hK.indicator
    measurability
  have hgm : AEMeasurable (Function.uncurry g) μ := by
    have hh := hg.measurable
    rw [Measure.volume_eq_prod] at hh
    exact hh
  have hpiece (i : ℕ) : AEMeasurable (Function.uncurry (piece g i)) μ :=
    hgm.indicator ((shell_partition.1 i).preimage measurable_snd)
  let P : (E × E) × (E × E) → ℝ≥0∞ := fun z =>
    nearPhaseKernel longitudinalPhaseKernel z*
      nn (piece g j z.1.1 z.1.2)*nn (piece g k z.2.1 z.2.2)
  have hP : AEMeasurable P (μ.prod μ) :=
    (hnear.aemeasurable.mul (hpiece j).ennreal_ofReal.comp_fst).mul (hpiece k).ennreal_ofReal.comp_snd
  let A : (E × E) × (E × E) → ℝ≥0∞ := fun z => P ((z.1.1,z.2.1),(z.1.2,z.2.2))
  have hfst : QuasiMeasurePreserving (Prod.fst : E × E → E) μ volume :=
    Measure.quasiMeasurePreserving_fst
  have hsnd : QuasiMeasurePreserving (Prod.snd : E × E → E) μ volume :=
    Measure.quasiMeasurePreserving_snd
  have hga := (hpiece j).ennreal_ofReal.comp_quasiMeasurePreserving (MeasureTheory.QuasiMeasurePreserving.prodMap hfst hfst)
  have hgb := (hpiece k).ennreal_ofReal.comp_quasiMeasurePreserving (MeasureTheory.QuasiMeasurePreserving.prodMap hsnd hsnd)
  have hKA : Measurable (fun z : (E × E) × (E × E) =>
      nearPhaseKernel longitudinalPhaseKernel ((z.1.1,z.2.1),(z.1.2,z.2.2))) :=
    hnear.comp (by fun_prop)
  have hA : AEMeasurable A (μ.prod μ) := (hKA.aemeasurable.mul hga).mul hgb
  have hsections : ∀ᵐ z ∂μ, AEMeasurable (fun w : E × E => A (z,w)) μ := by
    filter_upwards [Measure.ae_ae_of_ae_prod hA.ae_eq_mk] with z hz
    have hz' : (fun w : E × E => A (z,w)) =ᵐ[μ] (fun w => hA.mk A (z,w)) := hz
    exact ((hA.measurable_mk.comp (measurable_prodMk_left (x := z))).aemeasurable).congr hz'.symm
  let B : E × E → ℝ≥0∞ := fun z =>
    {z : E × E | ‖z.1-z.2‖ ≤ 1}.indicator
      (fun z => nn (‖z.1-z.2‖⁻¹)^2*
        (J (piece g j z.1) (unit (z.1-z.2))*ρ (piece g k z.2)+
          ρ (piece g j z.1)*J (piece g k z.2) (unit (z.1-z.2)))) z
  have hs := simultaneous_momentum_slices g F hg hH
  have hsprod : ∀ᵐ z : E × E ∂μ,
      (BoundedMomentum (piece g j z.1) F) ∧ (BoundedMomentum (piece g k z.2) F) := by
    filter_upwards [hfst.ae hs,hsnd.ae hs] with z hx hy
    exact ⟨(hx.2 j).1,(hy.2 k).1⟩
  have heq : (fun z : E × E => ∫⁻ w : E × E, A (z,w) ∂μ) =ᵐ[μ] B := by
    filter_upwards [hsections,hsprod] with z hz hs
    rw [lintegral_prod _ hz]
    by_cases hr : ‖z.1-z.2‖ ≤ 1
    · change (∫⁻ p : E, ∫⁻ q : E,
        nearPhaseKernel longitudinalPhaseKernel ((z.1,p),(z.2,q))*
          nn (piece g j z.1 p)*nn (piece g k z.2 q)) = _
      simp only [nearPhaseKernel,Set.indicator,Set.mem_setOf_eq,if_pos hr]
      rw [longitudinal_phase_product _ _ z.1 z.2 hs.1.measurable hs.2.measurable hs.1.nonneg hs.2.nonneg]
      simp only [B,Set.indicator,Set.mem_setOf_eq,if_pos hr]
    · simp [A,P,nearPhaseKernel,B,Set.indicator,hr]
  have hm : MeasurableSet {z : E × E | ‖z.1-z.2‖ ≤ 1} := by measurability
  calc
    shellPhaseCost (nearPhaseKernel longitudinalPhaseKernel) g j k =
        ∫⁻ x : E, ∫⁻ p : E, ∫⁻ y : E, ∫⁻ q : E, P ((x,p),(y,q)) :=
      phase_integral_iterated P hP
    _ = ∫⁻ x : E, ∫⁻ y : E, ∫⁻ p : E, ∫⁻ q : E, A ((x,y),(p,q)) :=
      (phase_integral_shuffle (fun z w => A (z,w)) hA).symm
    _ = ∫⁻ z, A z ∂μ.prod μ := (phase_integral_iterated A hA).symm
    _ = ∫⁻ z, ∫⁻ w, A (z,w) ∂μ ∂μ := lintegral_prod _ hA
    _ = ∫⁻ z, B z ∂μ := lintegral_congr_ae heq
    _ = nearLongitudinal g j k := by
      unfold B nearLongitudinal
      exact lintegral_indicator hm _
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell

def farPhaseKernel (K : (E × E) × (E × E) → ℝ≥0∞) :
    (E × E) × (E × E) → ℝ≥0∞ :=
  {z : (E × E) × (E × E) | 1 < ‖z.1.1-z.2.1‖}.indicator K

theorem phase_cost_split (K : (E × E) × (E × E) → ℝ≥0∞) (g : Density) :
    phasePairCost K g = phasePairCost (nearPhaseKernel K) g+phasePairCost (farPhaseKernel K) g := by
  let S : Set ((E × E) × (E × E)) := {z | ‖z.1.1-z.2.1‖ ≤ 1}
  let f : (E × E) × (E × E) → ℝ≥0∞ := fun z => K z*nn (g z.1.1 z.1.2)*nn (g z.2.1 z.2.2)
  let μ : Measure ((E × E) × (E × E)) :=
    ((volume : Measure E).prod volume).prod ((volume : Measure E).prod volume)
  have hm : MeasurableSet S := by measurability
  have hnear : phasePairCost (nearPhaseKernel K) g = ∫⁻ z in S, f z ∂μ := by
    rw [← lintegral_indicator hm]
    apply lintegral_congr
    intro z
    by_cases hz : ‖z.1.1-z.2.1‖ ≤ 1 <;> simp [phasePairCost,nearPhaseKernel,S,f,Set.indicator,hz]
  have hfar : phasePairCost (farPhaseKernel K) g = ∫⁻ z in Sᶜ, f z ∂μ := by
    rw [← lintegral_indicator hm.compl]
    apply lintegral_congr
    intro z
    by_cases hz : ‖z.1.1-z.2.1‖ ≤ 1
    · have ht : ¬ 1 < ‖z.1.1-z.2.1‖ := not_lt_of_ge hz
      simp [farPhaseKernel,S,f,Set.indicator,hz,ht]
    · have ht : 1 < ‖z.1.1-z.2.1‖ := lt_of_not_ge hz
      simp [farPhaseKernel,S,f,Set.indicator,hz,ht]
  rw [hnear,hfar]
  exact (lintegral_add_compl f hm).symm
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell
theorem momentum_density_product (f₁ f₂ : E → ℝ) (c : ℝ≥0∞)
    (hm₁ : AEMeasurable f₁ volume) (hm₂ : AEMeasurable f₂ volume) :
    (∫⁻ p : E, ∫⁻ q : E, c*nn (f₁ p)*nn (f₂ q)) = c*ρ f₁*ρ f₂ := by
  unfold nn
  simp_rw [lintegral_const_mul'' _ hm₂.ennreal_ofReal]
  rw [lintegral_mul_const'' _ (hm₁.ennreal_ofReal.const_mul c),
    lintegral_const_mul'' _ hm₁.ennreal_ofReal]
  simp only [ρ,mom,one_mul,nn]
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell

theorem spatial_shell_phase_eq (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) (j k : ℕ)
    (T : E × E → ℝ≥0∞) (hT : Measurable T) :
    shellPhaseCost (fun z => T (z.1.1,z.2.1)) g j k =
      ∫⁻ z : E × E, T z*ρ (piece g j z.1)*ρ (piece g k z.2)
        ∂((volume : Measure E).prod volume) := by
  let μ : Measure (E × E) := volume.prod volume
  have hnear : Measurable (fun z : (E × E) × (E × E) => T (z.1.1,z.2.1)) := hT.comp (by fun_prop)
  have hgm : AEMeasurable (Function.uncurry g) μ := by
    have hh := hg.measurable
    rw [Measure.volume_eq_prod] at hh
    exact hh
  have hpiece (i : ℕ) : AEMeasurable (Function.uncurry (piece g i)) μ :=
    hgm.indicator ((shell_partition.1 i).preimage measurable_snd)
  let P : (E × E) × (E × E) → ℝ≥0∞ := fun z =>
    T (z.1.1,z.2.1)*
      nn (piece g j z.1.1 z.1.2)*nn (piece g k z.2.1 z.2.2)
  have hP : AEMeasurable P (μ.prod μ) :=
    (hnear.aemeasurable.mul (hpiece j).ennreal_ofReal.comp_fst).mul (hpiece k).ennreal_ofReal.comp_snd
  let A : (E × E) × (E × E) → ℝ≥0∞ := fun z => P ((z.1.1,z.2.1),(z.1.2,z.2.2))
  have hfst : QuasiMeasurePreserving (Prod.fst : E × E → E) μ volume :=
    Measure.quasiMeasurePreserving_fst
  have hsnd : QuasiMeasurePreserving (Prod.snd : E × E → E) μ volume :=
    Measure.quasiMeasurePreserving_snd
  have hga := (hpiece j).ennreal_ofReal.comp_quasiMeasurePreserving (MeasureTheory.QuasiMeasurePreserving.prodMap hfst hfst)
  have hgb := (hpiece k).ennreal_ofReal.comp_quasiMeasurePreserving (MeasureTheory.QuasiMeasurePreserving.prodMap hsnd hsnd)
  have hKA : Measurable (fun z : (E × E) × (E × E) =>
      T (z.1.1,z.1.2)) :=
    hT.comp measurable_fst
  have hA : AEMeasurable A (μ.prod μ) := (hKA.aemeasurable.mul hga).mul hgb
  have hsections : ∀ᵐ z ∂μ, AEMeasurable (fun w : E × E => A (z,w)) μ := by
    filter_upwards [Measure.ae_ae_of_ae_prod hA.ae_eq_mk] with z hz
    have hz' : (fun w : E × E => A (z,w)) =ᵐ[μ] (fun w => hA.mk A (z,w)) := hz
    exact ((hA.measurable_mk.comp (measurable_prodMk_left (x := z))).aemeasurable).congr hz'.symm
  let B : E × E → ℝ≥0∞ := fun z => T z*ρ (piece g j z.1)*ρ (piece g k z.2)
  have hs := simultaneous_momentum_slices g F hg hH
  have hsprod : ∀ᵐ z : E × E ∂μ,
      (BoundedMomentum (piece g j z.1) F) ∧ (BoundedMomentum (piece g k z.2) F) := by
    filter_upwards [hfst.ae hs,hsnd.ae hs] with z hx hy
    exact ⟨(hx.2 j).1,(hy.2 k).1⟩
  have heq : (fun z : E × E => ∫⁻ w : E × E, A (z,w) ∂μ) =ᵐ[μ] B := by
    filter_upwards [hsections,hsprod] with z hz hs
    rw [lintegral_prod _ hz]
    change (∫⁻ p : E, ∫⁻ q : E,
      T z*nn (piece g j z.1 p)*nn (piece g k z.2 q)) = _
    exact momentum_density_product _ _ (T z) hs.1.measurable hs.2.measurable
  calc
    shellPhaseCost (fun z => T (z.1.1,z.2.1)) g j k =
        ∫⁻ x : E, ∫⁻ p : E, ∫⁻ y : E, ∫⁻ q : E, P ((x,p),(y,q)) :=
      phase_integral_iterated P hP
    _ = ∫⁻ x : E, ∫⁻ y : E, ∫⁻ p : E, ∫⁻ q : E, A ((x,y),(p,q)) :=
      (phase_integral_shuffle (fun z w => A (z,w)) hA).symm
    _ = ∫⁻ z, A z ∂μ.prod μ := (phase_integral_iterated A hA).symm
    _ = ∫⁻ z, ∫⁻ w, A (z,w) ∂μ ∂μ := lintegral_prod _ hA
    _ = ∫⁻ z, B z ∂μ := lintegral_congr_ae heq
    _ = _ := rfl
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell
theorem density_annulus_gap_weighted_sum : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ), BoundedPhase g F → H g < ⊤ →
      (∑' m : ℕ, ∑' j : ℕ, nn (1+(m:ℝ))*densityAnnulus g j (j+m)) ≤
      nn C*(nn F*Y g 1*I₁ g)^(1/(2:ℝ)) := by
  obtain ⟨A,hA,hann⟩ := density_annulus_sqrt_bound
  obtain ⟨B,hB,hgap⟩ := gap_weighted_sqrt_sum
  refine ⟨A*B,by positivity,?_⟩
  intro g F hg hH
  have hbound := hgap g F hg hH 1 (Or.inl rfl)
  calc
    _ ≤ ∑' m : ℕ, ∑' j : ℕ,
        nn A*(nn F)^(1/(2:ℝ))*nn ((1+(m:ℝ))*(2:ℝ)^(-(m:ℝ)))*
          (nn (logScale (j+m))*energy g (j+m)*interaction g j (j+m))^(1/(2:ℝ)) := by
      apply ENNReal.tsum_le_tsum
      intro m
      apply ENNReal.tsum_le_tsum
      intro j
      have hh := hann g F hg hH j (j+m)
      rw [scale_ratio_gap] at hh
      refine (mul_le_mul' (le_refl (nn (1+(m:ℝ)))) hh).trans_eq ?_
      unfold nn
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 1+(m:ℝ))]
      ring
    _ = nn A*(nn F)^(1/(2:ℝ))*
        (∑' m : ℕ, nn ((1+(m:ℝ))*(2:ℝ)^(-(m:ℝ)))*
          ∑' j : ℕ, (nn (logScale (j+m)^1)*energy g (j+m)*interaction g j (j+m))^(1/(2:ℝ))) := by
      simp only [pow_one]
      simp_rw [mul_assoc,ENNReal.tsum_mul_left]
    _ ≤ nn A*(nn F)^(1/(2:ℝ))*(nn B*(Y g 1*I₁ g)^(1/(2:ℝ))) :=
      mul_le_mul' le_rfl hbound
    _ = _ := by
      rw [show nn F*Y g 1*I₁ g = nn F*(Y g 1*I₁ g) by ring,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)]
      unfold nn
      rw [ENNReal.ofReal_mul hA.le]
      simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)]
      ring
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell
theorem near_density_gap_weighted_sum : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ), BoundedPhase g F → H g < ⊤ →
      (∑' m : ℕ, ∑' j : ℕ, nn (1+(m:ℝ))*nearDensity g j (j+m)) ≤ averagedRHS C F g 1 := by
  obtain ⟨A,hA,hinner⟩ := inner_density_weighted_ordered_sum
  obtain ⟨B,hB,hann⟩ := density_annulus_gap_weighted_sum
  refine ⟨A+B,by positivity,?_⟩
  intro g F hg hH
  have hF : 0 ≤ F := (hg.nonneg 0 0).trans (hg.bound 0 0)
  have hweight (j m : ℕ) : nn (1+(m:ℝ)) ≤ nn ((1+(m:ℝ))*logScale (j+m)) := by
    have hs : 1 ≤ scale (j+m) := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    have hh := Real.log_nonneg hs
    have hL : 1 ≤ logScale (j+m) := by
      change 1 ≤ 1+Real.log (scale (j+m))
      linarith
    apply ENNReal.ofReal_le_ofReal
    exact le_mul_of_one_le_right (by positivity) hL
  calc
    _ ≤ ∑' m : ℕ, ∑' j : ℕ,
        (nn ((1+(m:ℝ))*logScale (j+m))*innerDensity g j (j+m)+
          nn (1+(m:ℝ))*densityAnnulus g j (j+m)) := by
      apply ENNReal.tsum_le_tsum
      intro m
      apply ENNReal.tsum_le_tsum
      intro j
      calc
        _ ≤ nn (1+(m:ℝ))*(innerDensity g j (j+m)+densityAnnulus g j (j+m)) :=
          mul_le_mul' le_rfl (near_density_split g j (j+m))
        _ ≤ _ := by
          rw [mul_add]
          exact add_le_add (mul_le_mul' (hweight j m) le_rfl) le_rfl
    _ = (∑' m : ℕ, ∑' j : ℕ,
          nn ((1+(m:ℝ))*logScale (j+m))*innerDensity g j (j+m))+
        (∑' m : ℕ, ∑' j : ℕ, nn (1+(m:ℝ))*densityAnnulus g j (j+m)) := by
      simp_rw [ENNReal.tsum_add]
    _ ≤ nn (A*F)*H g+nn B*(nn F*Y g 1*I₁ g)^(1/(2:ℝ)) :=
      add_le_add (hinner g F hg hH) (hann g F hg hH)
    _ ≤ _ := by
      unfold averagedRHS
      rw [add_comm]
      apply add_le_add
      · exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
      · exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by nlinarith)) le_rfl
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell

theorem near_kernel_measurable (K : (E × E) × (E × E) → ℝ≥0∞) (hK : Measurable K) :
    Measurable (nearPhaseKernel K) := by
  apply hK.indicator
  measurability

theorem symmetric_shell_phase_cost (g : Density) (K : (E × E) × (E × E) → ℝ≥0∞)
    (hK : ∀ z, K z.swap = K z) (j k : ℕ) :
    shellPhaseCost (nearPhaseKernel K) g j k = shellPhaseCost (nearPhaseKernel K) g k j := by
  unfold shellPhaseCost
  calc
    _ = ∫⁻ z : (E × E) × (E × E),
        nearPhaseKernel K z.swap*nn (piece g j z.2.1 z.2.2)*nn (piece g k z.1.1 z.1.2)
          ∂(((volume : Measure E).prod volume).prod ((volume : Measure E).prod volume)) :=
      (lintegral_prod_swap _).symm
    _ = _ := by
      apply lintegral_congr
      intro z
      have heq : nearPhaseKernel K z.swap = nearPhaseKernel K z := by
        unfold nearPhaseKernel
        simp only [Set.indicator,Set.mem_setOf_eq,Prod.swap,norm_sub_rev]
        have hh := hK z
        change K (z.2,z.1) = K z at hh
        rw [hh]
      rw [heq]
      ring

theorem symmetric_near_phase_ordered_sum (g : Density) (F : ℝ) (hg : BoundedPhase g F)
    (K : (E × E) × (E × E) → ℝ≥0∞) (hm : Measurable K)
    (hK : ∀ z, K z.swap = K z) :
    phasePairCost (nearPhaseKernel K) g ≤
      2*(∑' m : ℕ, ∑' j : ℕ, shellPhaseCost (nearPhaseKernel K) g j (j+m)) := by
  rw [phase_pair_shell_reconstruction g F hg _ (near_kernel_measurable K hm).aemeasurable]
  exact symmetric_shell_sum_le (shellPhaseCost (nearPhaseKernel K) g)
    (symmetric_shell_phase_cost g K hK)
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell

theorem averagedRHS_scale (A B F : ℝ) (g : Density) (r : ℕ) (hA : 0 ≤ A) :
    nn A*averagedRHS B F g r = averagedRHS (A*B) F g r := by
  unfold averagedRHS nn
  rw [show A*B*F = A*(B*F) by ring,ENNReal.ofReal_mul hA,ENNReal.ofReal_mul hA]
  ring

theorem near_phi_bound : ∃ C : ℝ, 0 < C ∧ ∀ (g : Density) (F : ℝ),
    BoundedPhase g F → H g < ⊤ →
    phasePairCost (nearPhaseKernel phiPairKernel) g ≤ averagedRHS C F g 2 := by
  obtain ⟨A,hA,hkernel⟩ := phi_kernel_shell_bound
  obtain ⟨B,hB,hsum⟩ := near_longitudinal_weighted_ordered_sum
  refine ⟨(2*A)*B,by positivity,?_⟩
  intro g F hg hH
  have hgamma : Measurable (γ : E → ℝ) := by unfold γ HFM.gamma HFM.bracket; fun_prop
  have hv : Measurable (v : E → E) := by unfold v HFM.velocity; fun_prop
  have hu : Measurable (unit : E → E) := by unfold unit; fun_prop
  have hm : Measurable phiPairKernel := by
    unfold phiPairKernel nn Φprime L HFM.logWeight dot
    fun_prop
  have hswap (z : (E × E) × (E × E)) : phiPairKernel z.swap = phiPairKernel z := by
    have hu : unit (z.2.1-z.1.1) = -unit (z.1.1-z.2.1) :=
      (phase_pair_integrand_swap g z.1.1 z.2.1 0 0).1
    unfold phiPairKernel
    simp only [Prod.swap]
    rw [hu,norm_sub_rev z.2.1 z.1.1,abs_sub_comm]
    simp only [dot,inner_neg_right,abs_neg]
    congr 1
    ring
  have hlocal (j m : ℕ) : shellPhaseCost (nearPhaseKernel phiPairKernel) g j (j+m) ≤
      nn A*(nn ((1+(m:ℝ))*logScale (j+m))*nearLongitudinal g j (j+m)) := by
    have hh := shell_phase_comparison g j (j+m) phiPairKernel longitudinalPhaseKernel
      (nn (A*(1+(m:ℝ))*logScale (j+m))) ENNReal.ofReal_ne_top
      (fun x p y q hp hq => by
        simpa only [Nat.add_sub_cancel_left] using (hkernel j (j+m) x p y q (by omega) hp hq))
    rw [longitudinal_shell_phase_eq g F hg hH] at hh
    convert hh using 1
    unfold nn
    rw [show A*(1+(m:ℝ))*logScale (j+m) = A*((1+(m:ℝ))*logScale (j+m)) by ring,
      ENNReal.ofReal_mul hA.le]
    ring
  calc
    _ ≤ 2*(∑' m : ℕ, ∑' j : ℕ, shellPhaseCost (nearPhaseKernel phiPairKernel) g j (j+m)) :=
      symmetric_near_phase_ordered_sum g F hg phiPairKernel hm hswap
    _ ≤ 2*(∑' m : ℕ, ∑' j : ℕ,
        nn A*(nn ((1+(m:ℝ))*logScale (j+m))*nearLongitudinal g j (j+m))) :=
      mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun m => ENNReal.tsum_le_tsum fun j => hlocal j m)
    _ = nn (2*A)*(∑' m : ℕ, ∑' j : ℕ,
        nn ((1+(m:ℝ))*logScale (j+m))*nearLongitudinal g j (j+m)) := by
      simp_rw [ENNReal.tsum_mul_left]
      unfold nn
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
      ring
    _ ≤ nn (2*A)*averagedRHS B F g 2 := mul_le_mul' le_rfl (hsum g F hg hH)
    _ = _ := averagedRHS_scale (2*A) B F g 2 (by positivity)
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell

def symWorkPairKernel (z : (E × E) × (E × E)) : ℝ≥0∞ :=
  workPairKernel z+workPairKernel z.swap

theorem sym_work_kernel_swap (z : (E × E) × (E × E)) :
    symWorkPairKernel z.swap = symWorkPairKernel z := by
  simp only [symWorkPairKernel,Prod.swap_swap,add_comm]

theorem work_kernel_le_sym (z : (E × E) × (E × E)) :
    workPairKernel z ≤ symWorkPairKernel z := le_add_of_nonneg_right bot_le

theorem sym_work_kernel_shell_bound : ∃ C : ℝ, 0 < C ∧
    ∀ j k : ℕ, ∀ x p y q : E, j ≤ k → p ∈ shell j → q ∈ shell k →
    symWorkPairKernel ((x,p),(y,q)) ≤
      nn (C*(1+((k-j:ℕ):ℝ))*logScale k)*longitudinalPhaseKernel ((x,p),(y,q)) := by
  obtain ⟨C,hC,hbound⟩ := shell_log_sum_bound
  refine ⟨C,hC,?_⟩
  intro j k x p y q hjk hp hq
  have hγ (z : E) : 1 ≤ γ z := by
    unfold γ HFM.gamma HFM.bracket
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖z‖])
  have hL (z : E) : 0 ≤ L (γ z) := by
    have hh := Real.log_nonneg (hγ z)
    change 0 ≤ 1+Real.log (γ z)
    linarith
  have hlog : 0 ≤ logScale k := by
    have hh := Real.log_nonneg (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) : 1 ≤ scale k)
    change 0 ≤ 1+Real.log (scale k)
    change 0 ≤ Real.log (scale k) at hh
    linarith
  have hc : 0 ≤ C*(1+((k-j:ℕ):ℝ))*logScale k := by positivity
  have hcoeff : L (γ p)+L (γ q) ≤ C*(1+((k-j:ℕ):ℝ))*logScale k := by
    refine (hbound j k p q hjk hp hq).trans ?_
    have hh := mul_le_mul_of_nonneg_right
      (show (1:ℝ) ≤ 1+((k-j:ℕ):ℝ) from le_add_of_nonneg_right (Nat.cast_nonneg _))
      (mul_nonneg hC.le hlog)
    convert hh using 1 <;> first | rfl | ring
  have hu : unit (y-x) = -unit (x-y) :=
    (phase_pair_integrand_swap (fun _ _ => 0) x y 0 0).1
  have hn₁ : 0 ≤ L (γ p)*|dot (v p) (unit (x-y))|/‖x-y‖^2 := div_nonneg (mul_nonneg (hL p) (abs_nonneg _)) (sq_nonneg _)
  have hn₂ : 0 ≤ L (γ q)*|dot (v q) (unit (x-y))|/‖x-y‖^2 := div_nonneg (mul_nonneg (hL q) (abs_nonneg _)) (sq_nonneg _)
  unfold symWorkPairKernel workPairKernel longitudinalPhaseKernel nn
  simp only [Prod.swap]
  rw [hu,norm_sub_rev y x,show |dot (v q) (-unit (x-y))| = |dot (v q) (unit (x-y))| by simp [dot]]
  rw [← ENNReal.ofReal_add hn₁ hn₂,← ENNReal.ofReal_mul hc]
  apply ENNReal.ofReal_le_ofReal
  have hs : L (γ p)*|dot (v p) (unit (x-y))|+L (γ q)*|dot (v q) (unit (x-y))| ≤
      (L (γ p)+L (γ q))*(|dot (v p) (unit (x-y))|+|dot (v q) (unit (x-y))|) := by
    nlinarith [mul_nonneg (hL p) (abs_nonneg (dot (v q) (unit (x-y)))),
      mul_nonneg (hL q) (abs_nonneg (dot (v p) (unit (x-y))))]
  have hh := div_le_div_of_nonneg_right
    (hs.trans (mul_le_mul_of_nonneg_right hcoeff (by positivity))) (sq_nonneg ‖x-y‖)
  convert hh using 1 <;> first | rfl | ring
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell
theorem near_sym_work_bound : ∃ C : ℝ, 0 < C ∧ ∀ (g : Density) (F : ℝ),
    BoundedPhase g F → H g < ⊤ →
    phasePairCost (nearPhaseKernel symWorkPairKernel) g ≤ averagedRHS C F g 2 := by
  obtain ⟨A,hA,hkernel⟩ := sym_work_kernel_shell_bound
  obtain ⟨B,hB,hsum⟩ := near_longitudinal_weighted_ordered_sum
  refine ⟨(2*A)*B,by positivity,?_⟩
  intro g F hg hH
  have hgamma : Measurable (γ : E → ℝ) := by unfold γ HFM.gamma HFM.bracket; fun_prop
  have hv : Measurable (v : E → E) := by unfold v HFM.velocity; fun_prop
  have hu : Measurable (unit : E → E) := by unfold unit; fun_prop
  have hmwork : Measurable workPairKernel := by
    unfold workPairKernel nn L HFM.logWeight dot
    fun_prop
  have hm : Measurable symWorkPairKernel := hmwork.add (hmwork.comp measurable_swap)
  have hswap := sym_work_kernel_swap
  have hlocal (j m : ℕ) : shellPhaseCost (nearPhaseKernel symWorkPairKernel) g j (j+m) ≤
      nn A*(nn ((1+(m:ℝ))*logScale (j+m))*nearLongitudinal g j (j+m)) := by
    have hh := shell_phase_comparison g j (j+m) symWorkPairKernel longitudinalPhaseKernel
      (nn (A*(1+(m:ℝ))*logScale (j+m))) ENNReal.ofReal_ne_top
      (fun x p y q hp hq => by
        simpa only [Nat.add_sub_cancel_left] using (hkernel j (j+m) x p y q (by omega) hp hq))
    rw [longitudinal_shell_phase_eq g F hg hH] at hh
    convert hh using 1
    unfold nn
    rw [show A*(1+(m:ℝ))*logScale (j+m) = A*((1+(m:ℝ))*logScale (j+m)) by ring,
      ENNReal.ofReal_mul hA.le]
    ring
  calc
    _ ≤ 2*(∑' m : ℕ, ∑' j : ℕ, shellPhaseCost (nearPhaseKernel symWorkPairKernel) g j (j+m)) :=
      symmetric_near_phase_ordered_sum g F hg symWorkPairKernel hm hswap
    _ ≤ 2*(∑' m : ℕ, ∑' j : ℕ,
        nn A*(nn ((1+(m:ℝ))*logScale (j+m))*nearLongitudinal g j (j+m))) :=
      mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun m => ENNReal.tsum_le_tsum fun j => hlocal j m)
    _ = nn (2*A)*(∑' m : ℕ, ∑' j : ℕ,
        nn ((1+(m:ℝ))*logScale (j+m))*nearLongitudinal g j (j+m)) := by
      simp_rw [ENNReal.tsum_mul_left]
      unfold nn
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
      ring
    _ ≤ nn (2*A)*averagedRHS B F g 2 := mul_le_mul' le_rfl (hsum g F hg hH)
    _ = _ := averagedRHS_scale (2*A) B F g 2 (by positivity)
end HFM.Static.EnergyShell

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Static.FarPair

/-- Full four-variable pair cost on the strict far spatial region. -/
def unweighted (g : Density) : ℝ≥0∞ := ∫⁻ x : E, ∫⁻ p : E, ∫⁻ y : E, ∫⁻ q : E,
  if 1 < ‖x - y‖ then nn (g x p * g y q / ‖x - y‖ ^ 2) else 0

def work (g : Density) : ℝ≥0∞ := ∫⁻ x : E, ∫⁻ p : E, ∫⁻ y : E, ∫⁻ q : E,
  if 1 < ‖x - y‖ then
    nn (L (γ p) * |dot (v p) (unit (x - y))| * g x p * g y q / ‖x - y‖ ^ 2)
  else 0

def phiCommutator (g : Density) : ℝ≥0∞ := ∫⁻ x : E, ∫⁻ p : E, ∫⁻ y : E, ∫⁻ q : E,
  if 1 < ‖x - y‖ then
    nn ((1 / 2 : ℝ) * |Φprime p - Φprime q| *
      (|dot (v p) (unit (x - y))| + |dot (v q) (unit (x - y))|) *
      g x p * g y q / ‖x - y‖ ^ 2)
  else 0

def logCommutator (g : Density) : ℝ≥0∞ := ∫⁻ x : E, ∫⁻ p : E, ∫⁻ y : E, ∫⁻ q : E,
  if 1 < ‖x - y‖ then
    nn (|L (γ p) - L (γ q)| * g x p * g y q / ‖x - y‖ ^ 2)
  else 0

end HFM.Static.FarPair

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Static.FarPair
set_option maxHeartbeats 1200000

theorem commutators_le_mass_mul_Y_two : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ), BoundedPhase g F →
      phiCommutator g + logCommutator g ≤ nn C * mass g * Y g 2 := by
  refine ⟨8, by norm_num, ?_⟩
  intro g F hg
  let μ : Measure (E × E) := volume.prod volume
  let w (p : E) := γ p * L (γ p)^2
  have hγ (p : E) : 1 ≤ γ p := by
    unfold γ HFM.gamma HFM.bracket
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg ‖p‖]
  have hγp (p : E) : 0 < γ p := lt_of_lt_of_le (by norm_num) (hγ p)
  have hL (p : E) : 1 ≤ L (γ p) := by
    exact le_add_of_nonneg_right (Real.log_nonneg (hγ p))
  have hw (p : E) : 0 ≤ w p := mul_nonneg (hγp p).le (sq_nonneg _)
  have hLw (p : E) : L (γ p) ≤ w p := by
    have h := hL p
    have hh := hγ p
    have hs : 0 ≤ L (γ p)^2 := sq_nonneg _
    dsimp [w]
    nlinarith
  have hPhi (p : E) : 0 ≤ Φprime p ∧ Φprime p ≤ 3*w p := by
    have h := hL p
    have hh := hγ p
    have hs : 0 ≤ L (γ p)^2 := sq_nonneg _
    dsimp [Φprime,w]
    constructor <;> nlinarith
  have hv (p : E) : ‖v p‖ ≤ 1 := by
    have hn : ‖p‖ ≤ γ p := by
      unfold γ HFM.gamma HFM.bracket
      rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
      nlinarith
    unfold v HFM.velocity
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hγp p))]
    exact (inv_mul_le_one₀ (hγp p)).mpr hn
  have hu (a : E) : ‖unit a‖ ≤ 1 := by
    unfold unit
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    by_cases ha : ‖a‖ = 0
    · simp [ha]
    · rw [inv_mul_cancel₀ ha]
  have hd (p a : E) : |dot (v p) (unit a)| ≤ 1 := by
    calc
      _ ≤ ‖v p‖ * ‖unit a‖ := abs_real_inner_le_norm _ _
      _ ≤ 1*1 := mul_le_mul (hv p) (hu a) (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hphi (p q a : E) :
      (1/2:ℝ)*|Φprime p-Φprime q| *
      (|dot (v p) (unit a)|+|dot (v q) (unit a)|) ≤ 3*(w p+w q) := by
    have hdiff : |Φprime p-Φprime q| ≤ 3*(w p+w q) := by
      calc
        _ ≤ |Φprime p-0|+|0-Φprime q| := abs_sub_le _ _ _
        _ = Φprime p+Φprime q := by simp [abs_of_nonneg (hPhi p).1,abs_of_nonneg (hPhi q).1]
        _ ≤ _ := by linarith [(hPhi p).2,(hPhi q).2]
    have hp := hd p a
    have hq := hd q a
    have hh : 0 ≤ |Φprime p-Φprime q| := abs_nonneg _
    nlinarith
  have hlog (p q : E) : |L (γ p)-L (γ q)| ≤ w p+w q := by
    calc
      _ ≤ |L (γ p)-0|+|0-L (γ q)| := abs_sub_le _ _ _
      _ = L (γ p)+L (γ q) := by
        simp [abs_of_nonneg (le_trans (by norm_num) (hL p)),abs_of_nonneg (le_trans (by norm_num) (hL q))]
      _ ≤ _ := add_le_add (hLw p) (hLw q)
  let a (z : E × E) := nn (g z.1 z.2)
  let b (z : E × E) := nn (w z.2 * g z.1 z.2)
  have ha : AEMeasurable a μ := by
    have hh := hg.measurable
    rw [Measure.volume_eq_prod] at hh
    exact hh.ennreal_ofReal
  have hwmeas : Measurable w := by dsimp [w,L,γ,HFM.gamma,HFM.bracket,HFM.logWeight]; fun_prop
  have hb : AEMeasurable b μ :=
    ((hwmeas.comp measurable_snd).aemeasurable.mul (by
      have hh := hg.measurable
      rw [Measure.volume_eq_prod] at hh
      exact hh)).ennreal_ofReal
  let R (z t : E × E) := b z * a t + a z * b t
  have hR : AEMeasurable (Function.uncurry R) (μ.prod μ) :=
    (hb.comp_fst.mul ha.comp_snd).add (ha.comp_fst.mul hb.comp_snd)
  have hRs (z : E × E) : AEMeasurable (R z) μ :=
    (ha.const_mul _).add (hb.const_mul _)
  have hpack : (∫⁻ z, ∫⁻ t, R z t ∂μ ∂μ) =
      ∫⁻ x, ∫⁻ p, ∫⁻ y, ∫⁻ q, R (x,p) (y,q) := by
    rw [show (∫⁻ z, ∫⁻ t, R z t ∂μ ∂μ) = ∫⁻ x, ∫⁻ p, ∫⁻ t, R (x,p) t ∂μ by
      exact lintegral_prod _ hR.lintegral_prod_right']
    apply lintegral_congr; intro x
    apply lintegral_congr; intro p
    exact lintegral_prod _ (hRs (x,p))
  have hamass : (∫⁻ z, a z ∂μ) = mass g := by
    rw [lintegral_prod _ ha]
    simp [mass,ρ,mom,a]
  have hbY : (∫⁻ z, b z ∂μ) = Y g 2 := by
    rw [lintegral_prod _ hb]
    rfl
  have hbase : (∫⁻ x, ∫⁻ p, ∫⁻ y, ∫⁻ q, R (x,p) (y,q)) =
      Y g 2 * mass g + mass g * Y g 2 := by
    rw [← hpack]
    have hinner (z : E × E) : (∫⁻ t, R z t ∂μ) =
        b z * (∫⁻ t, a t ∂μ) + a z * (∫⁻ t, b t ∂μ) := by
      dsimp [R]
      rw [lintegral_add_left' (ha.const_mul _), lintegral_const_mul'' _ ha,lintegral_const_mul'' _ hb]
    simp_rw [hinner]
    rw [lintegral_add_left' (hb.mul_const _),lintegral_mul_const'' _ hb,lintegral_mul_const'' _ ha,hamass,hbY]
  have hfactor (x p y q : E) (c : ℝ) (hc : 0 ≤ c) :
      nn (c*(w p+w q)*g x p*g y q) = nn c * R (x,p) (y,q) := by
    have hgp := hg.nonneg x p
    have hgq := hg.nonneg y q
    have hwp := hw p
    have hwq := hw q
    dsimp [R,a,b]
    unfold nn
    rw [← ENNReal.ofReal_mul (mul_nonneg (hw p) (hg.nonneg x p)),
      ← ENNReal.ofReal_mul (hg.nonneg x p),
      ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul hc]
    congr 1
    ring
  have hpbound : phiCommutator g ≤ nn 3 * (Y g 2 * mass g + mass g * Y g 2) := by
    rw [← hbase]
    unfold phiCommutator
    calc
      _ ≤ ∫⁻ x, ∫⁻ p, ∫⁻ y, ∫⁻ q, nn 3 * R (x,p) (y,q) := by
        apply lintegral_mono; intro x
        apply lintegral_mono; intro p
        apply lintegral_mono; intro y
        apply lintegral_mono; intro q
        dsimp only
        have hgp := hg.nonneg x p
        have hgq := hg.nonneg y q
        split_ifs with hxy
        · rw [← hfactor x p y q 3 (by norm_num)]
          apply ENNReal.ofReal_le_ofReal
          calc
            _ ≤ (1/2:ℝ)*|Φprime p-Φprime q| * (|dot (v p) (unit (x-y))|+|dot (v q) (unit (x-y))|)*g x p*g y q := by
              apply div_le_self (by positivity)
              nlinarith [norm_nonneg (x-y)]
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hphi p q (x-y)) (hg.nonneg x p)) (hg.nonneg y q)
        · exact bot_le
      _ = _ := by simp_rw [lintegral_const_mul' (nn 3) _ ENNReal.ofReal_ne_top]
  have hlbound : logCommutator g ≤ Y g 2 * mass g + mass g * Y g 2 := by
    rw [← hbase]
    unfold logCommutator
    apply lintegral_mono; intro x
    apply lintegral_mono; intro p
    apply lintegral_mono; intro y
    apply lintegral_mono; intro q
    dsimp only
    have hgp := hg.nonneg x p
    have hgq := hg.nonneg y q
    split_ifs with hxy
    · have hf := hfactor x p y q 1 (by norm_num)
      simp only [nn,ENNReal.ofReal_one,one_mul] at hf
      rw [← hf]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ |L (γ p)-L (γ q)| *g x p*g y q := by
          apply div_le_self (by positivity)
          nlinarith [norm_nonneg (x-y)]
        _ ≤ _ := by
          simpa using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hlog p q) (hg.nonneg x p)) (hg.nonneg y q)
    · exact bot_le
  calc
    _ ≤ nn 3 * (Y g 2 * mass g + mass g * Y g 2) + (Y g 2 * mass g + mass g * Y g 2) := add_le_add hpbound hlbound
    _ = _ := by norm_num [nn]; ring
end HFM.Static.FarPair


noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Static.FarPair

theorem unweighted_le_mass_sq (g : Density) (F : ℝ) (hg : BoundedPhase g F) :
    unweighted g ≤ (mass g) ^ 2 := by
  by_cases hmass : mass g = ⊤
  · simp [hmass]
  have hmassdef : mass g = ∫⁻ x, ∫⁻ p, nn (g x p) := by
    simp [mass, ρ, mom]
  have hpoint (x p y q : E) :
      (if 1 < ‖x-y‖ then nn (g x p * g y q / ‖x-y‖^2) else 0) ≤
        nn (g x p) * nn (g y q) := by
    split_ifs with hxy
    · unfold nn
      rw [← ENNReal.ofReal_mul (hg.nonneg x p)]
      apply ENNReal.ofReal_le_ofReal
      apply div_le_self (mul_nonneg (hg.nonneg x p) (hg.nonneg y q))
      nlinarith [norm_nonneg (x-y)]
    · exact bot_le
  have hinner (x p : E) :
      (∫⁻ y, ∫⁻ q, nn (g x p) * nn (g y q)) = nn (g x p) * mass g := by
    rw [hmassdef]
    simp_rw [lintegral_const_mul' (nn (g x p)) _ ENNReal.ofReal_ne_top]
  calc
    unweighted g ≤ ∫⁻ x, ∫⁻ p, ∫⁻ y, ∫⁻ q, nn (g x p) * nn (g y q) := by
      apply lintegral_mono; intro x
      apply lintegral_mono; intro p
      apply lintegral_mono; intro y
      exact lintegral_mono (hpoint x p y)
    _ = ∫⁻ x, ∫⁻ p, nn (g x p) * mass g := by simp_rw [hinner]
    _ = (mass g)^2 := by
      simp_rw [lintegral_mul_const' (mass g) _ hmass]
      rw [← hmassdef, pow_two]
end HFM.Static.FarPair

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Static.FarPair

theorem work_le_mass_mul_Y_one (g : Density) (F : ℝ) (hg : BoundedPhase g F) :
    work g ≤ mass g * Y g 1 := by
  have hγ (p : E) : 1 ≤ γ p := by
    unfold γ HFM.gamma HFM.bracket
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖p‖])
  have hγp (p : E) : 0 < γ p := lt_of_lt_of_le zero_lt_one (hγ p)
  have hL (p : E) : 0 ≤ L (γ p) := by
    have hh := Real.log_nonneg (hγ p)
    unfold L HFM.logWeight
    linarith
  have hunit (z : E) : ‖unit z‖ ≤ 1 := by
    by_cases hz : z = 0
    · simp [unit,hz]
    · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      simp [unit,norm_smul,inv_mul_cancel₀ hn]
  have hv (p : E) : ‖v p‖ ≤ 1 := by
    have hn : ‖p‖ ≤ γ p := by unfold γ HFM.gamma HFM.bracket; exact Real.le_sqrt_of_sq_le (by nlinarith)
    have he : ‖v p‖ = ‖p‖ / γ p := by
      unfold v HFM.velocity
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hγp p)),div_eq_mul_inv,mul_comm]
    rw [he]
    exact (div_le_one (hγp p)).2 hn
  have hdot (p z : E) : |dot (v p) (unit z)| ≤ γ p := by
    have hh := abs_real_inner_le_norm (v p) (unit z)
    calc
      _ ≤ ‖v p‖*‖unit z‖ := hh
      _ ≤ ‖v p‖*1 := mul_le_mul_of_nonneg_left (hunit z) (norm_nonneg _)
      _ ≤ γ p := by simpa only [mul_one] using (hv p).trans (hγ p)
  let w : E → E → ℝ≥0∞ := fun x p => nn (γ p * L (γ p) * g x p)
  have hpoint (x p y q : E) :
      (if 1 < ‖x-y‖ then nn (L (γ p)*|dot (v p) (unit (x-y))| *g x p*g y q/‖x-y‖^2) else 0)
        ≤ w x p * nn (g y q) := by
    by_cases hxy : 1 < ‖x-y‖
    · rw [if_pos hxy]
      have hLp := hL p
      have hγpp := (hγp p).le
      have hgp := hg.nonneg x p
      have hgq := hg.nonneg y q
      have hn : 0 ≤ L (γ p)*|dot (v p) (unit (x-y))| *g x p*g y q := by positivity
      have hc : L (γ p)*|dot (v p) (unit (x-y))| *g x p*g y q ≤ γ p*L (γ p)*g x p*g y q := by
        have hh := mul_le_mul_of_nonneg_left (hdot p (x-y)) (hL p)
        have hh' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hgp) hgq
        nlinarith
      have hd : 1 ≤ ‖x-y‖^2 := by nlinarith
      have hb : L (γ p)*|dot (v p) (unit (x-y))| *g x p*g y q/‖x-y‖^2 ≤ γ p*L (γ p)*g x p*g y q := by
        apply le_trans _ hc
        apply (div_le_iff₀ (sq_pos_of_pos (lt_trans zero_lt_one hxy))).2
        nlinarith [mul_nonneg hn (sub_nonneg.mpr hd)]
      dsimp only [w,nn]
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ γ p*L (γ p)*g x p)]
      exact ENNReal.ofReal_le_ofReal hb
    · rw [if_neg hxy]
      exact zero_le
  have hphase : AEMeasurable (Function.uncurry g) (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using hg.measurable
  have hw : AEMeasurable (Function.uncurry w) (volume.prod volume) := by
    have hm : Measurable (fun z : E × E => γ z.2*L (γ z.2)) := by unfold γ HFM.gamma HFM.bracket L HFM.logWeight; fun_prop
    exact ENNReal.measurable_ofReal.comp_aemeasurable (hm.aemeasurable.mul hphase)
  have hinner (x p : E) : (∫⁻ y : E, ∫⁻ q : E, w x p * nn (g y q)) = w x p * mass g := by
    dsimp only [w,nn]
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp only [mass,ρ,mom,one_mul,nn]
  have hfactor : (∫⁻ x : E, ∫⁻ p : E, w x p * mass g) = Y g 1 * mass g := by
    have hwm : AEMeasurable (fun z : E × E => w z.1 z.2*mass g) (volume.prod volume) := hw.mul_const _
    have hw' : AEMeasurable (fun z : E × E => w z.1 z.2) (volume.prod volume) := hw
    rw [← lintegral_prod _ hwm,lintegral_mul_const'' _ hw',lintegral_prod _ hw']
    congr 1
    simp only [Y,mom,pow_one,w,mul_assoc]
  calc
    work g ≤ ∫⁻ x : E, ∫⁻ p : E, ∫⁻ y : E, ∫⁻ q : E, w x p*nn (g y q) := by
      apply lintegral_mono
      intro x
      apply lintegral_mono
      intro p
      apply lintegral_mono
      intro y
      apply lintegral_mono
      intro q
      exact hpoint x p y q
    _ = ∫⁻ x : E, ∫⁻ p : E, w x p*mass g := by simp only [hinner]
    _ = Y g 1*mass g := hfactor
    _ = mass g*Y g 1 := mul_comm _ _

end HFM.Static.FarPair


namespace HFM.Static.EnergyShell

theorem phase_pair_cost_iterated (g : Density) (F : ℝ) (hg : BoundedPhase g F)
    (K : (E × E) × (E × E) → ℝ≥0∞) (hK : Measurable K) :
    phasePairCost K g = ∫⁻ x : E, ∫⁻ p : E, ∫⁻ y : E, ∫⁻ q : E,
      K ((x,p),(y,q))*nn (g x p)*nn (g y q) := by
  have hgm : AEMeasurable (Function.uncurry g) ((volume : Measure E).prod volume) := by
    have hh := hg.measurable
    rw [Measure.volume_eq_prod] at hh
    exact hh
  exact phase_integral_iterated _ ((hK.aemeasurable.mul hgm.ennreal_ofReal.comp_fst).mul hgm.ennreal_ofReal.comp_snd)

theorem far_kernel_measurable (K : (E × E) × (E × E) → ℝ≥0∞) (hK : Measurable K) :
    Measurable (farPhaseKernel K) := by
  apply hK.indicator
  measurability

theorem canonical_far_work (g : Density) (F : ℝ) (hg : BoundedPhase g F) :
    phasePairCost (farPhaseKernel workPairKernel) g = FarPair.work g := by
  have hgamma : Measurable (γ : E → ℝ) := by unfold γ HFM.gamma HFM.bracket; fun_prop
  have hv : Measurable (v : E → E) := by unfold v HFM.velocity; fun_prop
  have hu : Measurable (unit : E → E) := by unfold unit; fun_prop
  have hK : Measurable workPairKernel := by unfold workPairKernel nn L HFM.logWeight dot; fun_prop
  rw [phase_pair_cost_iterated g F hg _ (far_kernel_measurable _ hK)]
  unfold FarPair.work
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro p
  apply lintegral_congr
  intro y
  apply lintegral_congr
  intro q
  by_cases hz : 1 < ‖x-y‖
  · simp only [farPhaseKernel,Set.indicator,Set.mem_setOf_eq,if_pos hz]
    have hγ : 1 ≤ γ p := by
      unfold γ HFM.gamma HFM.bracket
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖p‖])
    have hL : 0 ≤ L (γ p) := by
      have hh := Real.log_nonneg hγ
      change 0 ≤ 1+Real.log (γ p)
      linarith
    have hc : 0 ≤ L (γ p)*|dot (v p) (unit (x-y))|/‖x-y‖^2 :=
      div_nonneg (mul_nonneg hL (abs_nonneg _)) (sq_nonneg _)
    unfold workPairKernel nn
    rw [← ENNReal.ofReal_mul hc,← ENNReal.ofReal_mul (mul_nonneg hc (hg.nonneg x p))]
    congr 1
    ring
  · simp [farPhaseKernel,Set.indicator,hz]
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell

theorem averagedRHS_mono_constant (C D F : ℝ) (g : Density) (r : ℕ)
    (hCD : C ≤ D) (hF : 0 ≤ F) : averagedRHS C F g r ≤ averagedRHS D F g r := by
  unfold averagedRHS
  exact add_le_add
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hCD) le_rfl)
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCD hF)) le_rfl)

theorem phase_pair_cost_mono (g : Density) (K T : (E × E) × (E × E) → ℝ≥0∞)
    (hKT : ∀ z, K z ≤ T z) : phasePairCost K g ≤ phasePairCost T g := by
  apply lintegral_mono
  intro z
  exact mul_le_mul' (mul_le_mul' (hKT z) le_rfl) le_rfl

theorem root_logarithmic_work_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ), BoundedPhase g F → H g < ⊤ →
      R₁ g ≤ averagedRHS C F g 2+nn C*mass g*Y g 1 := by
  obtain ⟨A,hA,hnear⟩ := near_sym_work_bound
  refine ⟨A+1,by positivity,?_⟩
  intro g F hg hH
  have hF : 0 ≤ F := (hg.nonneg 0 0).trans (hg.bound 0 0)
  have hnear_mono : phasePairCost (nearPhaseKernel workPairKernel) g ≤
      phasePairCost (nearPhaseKernel symWorkPairKernel) g := by
    apply phase_pair_cost_mono
    intro z
    by_cases hz : ‖z.1.1-z.2.1‖ ≤ 1
    · simpa only [nearPhaseKernel,Set.indicator,Set.mem_setOf_eq,if_pos hz] using work_kernel_le_sym z
    · simp [nearPhaseKernel,Set.indicator,hz]
  calc
    R₁ g ≤ phasePairCost workPairKernel g := canonical_work_phase_le g F hg
    _ = phasePairCost (nearPhaseKernel workPairKernel) g+FarPair.work g := by
      rw [phase_cost_split,canonical_far_work g F hg]
    _ ≤ averagedRHS A F g 2+mass g*Y g 1 :=
      add_le_add (hnear_mono.trans (hnear g F hg hH)) (FarPair.work_le_mass_mul_Y_one g F hg)
    _ ≤ _ := by
      apply add_le_add (averagedRHS_mono_constant _ _ _ g 2 (by linarith) hF)
      have hc : (1:ℝ≥0∞) ≤ nn (A+1) := by
        simpa only [nn,ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : (1:ℝ) ≤ A+1)
      simpa only [one_mul] using mul_le_mul' (mul_le_mul' hc (le_refl (mass g))) (le_refl (Y g 1))
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell

def densityPhaseKernel (z : (E × E) × (E × E)) : ℝ≥0∞ := nn (‖z.1.1-z.2.1‖⁻¹)^2

theorem density_shell_phase_eq (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) (j k : ℕ) :
    shellPhaseCost (nearPhaseKernel densityPhaseKernel) g j k = nearDensity g j k := by
  let T : E × E → ℝ≥0∞ := {z : E × E | ‖z.1-z.2‖ ≤ 1}.indicator (fun z => nn (‖z.1-z.2‖⁻¹)^2)
  have hm : MeasurableSet {z : E × E | ‖z.1-z.2‖ ≤ 1} := by measurability
  have hT : Measurable T := by
    apply Measurable.indicator _ hm
    unfold nn
    fun_prop
  have hK : nearPhaseKernel densityPhaseKernel = (fun z => T (z.1.1,z.2.1)) := by
    funext z
    simp only [nearPhaseKernel,densityPhaseKernel,T,Set.indicator,Set.mem_setOf_eq]
  rw [hK,spatial_shell_phase_eq g F hg hH j k T hT]
  unfold nearDensity
  rw [← lintegral_indicator hm]
  apply lintegral_congr
  intro z
  by_cases hz : ‖z.1-z.2‖ ≤ 1 <;> simp [T,Set.indicator,hz,mul_assoc]
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell
theorem near_log_bound_one : ∃ C : ℝ, 0 < C ∧ ∀ (g : Density) (F : ℝ),
    BoundedPhase g F → H g < ⊤ →
    phasePairCost (nearPhaseKernel logPairKernel) g ≤ averagedRHS C F g 1 := by
  obtain ⟨A,hA,hkernel⟩ := log_kernel_shell_bound
  obtain ⟨B,hB,hsum⟩ := near_density_gap_weighted_sum
  refine ⟨(2*A)*B,by positivity,?_⟩
  intro g F hg hH
  have hgamma : Measurable (γ : E → ℝ) := by unfold γ HFM.gamma HFM.bracket; fun_prop
  have hv : Measurable (v : E → E) := by unfold v HFM.velocity; fun_prop
  have hu : Measurable (unit : E → E) := by unfold unit; fun_prop
  have hm : Measurable logPairKernel := by
    unfold logPairKernel nn L HFM.logWeight γ HFM.gamma HFM.bracket
    fun_prop
  have hswap (z : (E × E) × (E × E)) : logPairKernel z.swap = logPairKernel z := by
    unfold logPairKernel
    simp only [Prod.swap]
    rw [norm_sub_rev z.2.1 z.1.1,abs_sub_comm]
  have hlocal (j m : ℕ) : shellPhaseCost (nearPhaseKernel logPairKernel) g j (j+m) ≤
      nn A*(nn (1+(m:ℝ))*nearDensity g j (j+m)) := by
    have hh := shell_phase_comparison g j (j+m) logPairKernel densityPhaseKernel
      (nn (A*(1+(m:ℝ)))) ENNReal.ofReal_ne_top
      (fun x p y q hp hq => by
        simpa only [Nat.add_sub_cancel_left,densityPhaseKernel] using (hkernel j (j+m) x p y q (by omega) hp hq))
    rw [density_shell_phase_eq g F hg hH] at hh
    convert hh using 1
    unfold nn
    rw [ENNReal.ofReal_mul hA.le]
    ring
  calc
    _ ≤ 2*(∑' m : ℕ, ∑' j : ℕ, shellPhaseCost (nearPhaseKernel logPairKernel) g j (j+m)) :=
      symmetric_near_phase_ordered_sum g F hg logPairKernel hm hswap
    _ ≤ 2*(∑' m : ℕ, ∑' j : ℕ,
        nn A*(nn (1+(m:ℝ))*nearDensity g j (j+m))) :=
      mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun m => ENNReal.tsum_le_tsum fun j => hlocal j m)
    _ = nn (2*A)*(∑' m : ℕ, ∑' j : ℕ,
        nn (1+(m:ℝ))*nearDensity g j (j+m)) := by
      simp_rw [ENNReal.tsum_mul_left]
      unfold nn
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
      ring
    _ ≤ nn (2*A)*averagedRHS B F g 1 := mul_le_mul' le_rfl (hsum g F hg hH)
    _ = _ := averagedRHS_scale (2*A) B F g 1 (by positivity)
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell
theorem canonical_far_phi (g : Density) (F : ℝ) (hg : BoundedPhase g F) :
    phasePairCost (farPhaseKernel phiPairKernel) g = FarPair.phiCommutator g := by
  have hgamma : Measurable (γ : E → ℝ) := by unfold γ HFM.gamma HFM.bracket; fun_prop
  have hv : Measurable (v : E → E) := by unfold v HFM.velocity; fun_prop
  have hu : Measurable (unit : E → E) := by unfold unit; fun_prop
  have hK : Measurable phiPairKernel := by unfold phiPairKernel nn Φprime L HFM.logWeight dot; fun_prop
  rw [phase_pair_cost_iterated g F hg _ (far_kernel_measurable _ hK)]
  unfold FarPair.phiCommutator
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro p
  apply lintegral_congr
  intro y
  apply lintegral_congr
  intro q
  by_cases hz : 1 < ‖x-y‖
  · simp only [farPhaseKernel,Set.indicator,Set.mem_setOf_eq,if_pos hz]
    have hc : 0 ≤ (1/2:ℝ)*|Φprime p-Φprime q|/‖x-y‖^2*(|dot (v p) (unit (x-y))|+|dot (v q) (unit (x-y))|) := by positivity
    unfold phiPairKernel nn
    rw [← ENNReal.ofReal_mul hc,← ENNReal.ofReal_mul (mul_nonneg hc (hg.nonneg x p))]
    congr 1
    ring
  · simp [farPhaseKernel,Set.indicator,hz]

theorem canonical_far_log (g : Density) (F : ℝ) (hg : BoundedPhase g F) :
    phasePairCost (farPhaseKernel logPairKernel) g = FarPair.logCommutator g := by
  have hgamma : Measurable (γ : E → ℝ) := by unfold γ HFM.gamma HFM.bracket; fun_prop
  have hv : Measurable (v : E → E) := by unfold v HFM.velocity; fun_prop
  have hu : Measurable (unit : E → E) := by unfold unit; fun_prop
  have hK : Measurable logPairKernel := by unfold logPairKernel nn L HFM.logWeight γ HFM.gamma HFM.bracket; fun_prop
  rw [phase_pair_cost_iterated g F hg _ (far_kernel_measurable _ hK)]
  unfold FarPair.logCommutator
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro p
  apply lintegral_congr
  intro y
  apply lintegral_congr
  intro q
  by_cases hz : 1 < ‖x-y‖
  · simp only [farPhaseKernel,Set.indicator,Set.mem_setOf_eq,if_pos hz]
    have hc : 0 ≤ |L (γ p)-L (γ q)|/‖x-y‖^2 := by positivity
    unfold logPairKernel nn
    rw [← ENNReal.ofReal_mul hc,← ENNReal.ofReal_mul (mul_nonneg hc (hg.nonneg x p))]
    congr 1
    ring
  · simp [farPhaseKernel,Set.indicator,hz]
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell

theorem averagedRHS_add (A B F : ℝ) (g : Density) (r : ℕ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hF : 0 ≤ F) :
    averagedRHS A F g r+averagedRHS B F g r = averagedRHS (A+B) F g r := by
  unfold averagedRHS nn
  rw [ENNReal.ofReal_add hA hB,show (A+B)*F = A*F+B*F by ring,
    ENNReal.ofReal_add (mul_nonneg hA hF) (mul_nonneg hB hF)]
  ring

theorem averagedRHS_one_le_two (C F : ℝ) (g : Density) (hg : ∀ x p, 0 ≤ g x p) :
    averagedRHS C F g 1 ≤ averagedRHS C F g 2 := by
  have hY : Y g 1 ≤ Y g 2 := by
    apply lintegral_mono
    intro x
    apply lintegral_mono
    intro p
    apply ENNReal.ofReal_le_ofReal
    dsimp
    simp only [pow_one]
    have hγ : 1 ≤ γ p := by
      unfold γ HFM.gamma HFM.bracket
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖p‖])
    have hL : 1 ≤ L (γ p) := le_add_of_nonneg_right (Real.log_nonneg hγ)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)) (hg x p)
  unfold averagedRHS
  exact add_le_add (mul_le_mul' le_rfl
    (ENNReal.rpow_le_rpow (mul_le_mul' (mul_le_mul' le_rfl hY) le_rfl) (by norm_num))) le_rfl

end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell

theorem root_commutators_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ), BoundedPhase g F → H g < ⊤ →
      QΦ g+CLog g ≤ averagedRHS C F g 2+nn C*mass g*Y g 2 := by
  obtain ⟨A,hA,hphi⟩ := near_phi_bound
  obtain ⟨B,hB,hlog⟩ := near_log_bound_one
  obtain ⟨D,hD,hfar⟩ := FarPair.commutators_le_mass_mul_Y_two
  refine ⟨A+B+D,by positivity,?_⟩
  intro g F hg hH
  have hF : 0 ≤ F := (hg.nonneg 0 0).trans (hg.bound 0 0)
  calc
    QΦ g+CLog g =
        (phasePairCost (nearPhaseKernel phiPairKernel) g+
          phasePairCost (nearPhaseKernel logPairKernel) g)+
        (FarPair.phiCommutator g+FarPair.logCommutator g) := by
      rw [canonical_phi_phase g F hg,canonical_log_phase g F hg,
        phase_cost_split phiPairKernel,phase_cost_split logPairKernel,
        canonical_far_phi g F hg,canonical_far_log g F hg]
      ring
    _ ≤ (averagedRHS A F g 2+averagedRHS B F g 2)+nn D*mass g*Y g 2 :=
      add_le_add (add_le_add (hphi g F hg hH)
        ((hlog g F hg hH).trans (averagedRHS_one_le_two B F g hg.nonneg))) (hfar g F hg)
    _ = averagedRHS (A+B) F g 2+nn D*mass g*Y g 2 := by
      rw [averagedRHS_add A B F g 2 hA.le hB.le hF]
    _ ≤ _ := add_le_add
      (averagedRHS_mono_constant (A+B) _ F g 2 (by linarith) hF)
      (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl) le_rfl)
end HFM.Static.EnergyShell

namespace HFM.Static.EnergyShell
/-- The complete frozen lemma 3.6 header, assembled from its three exact cost inequalities. -/
theorem lemma_3_6_candidate : ∃ C : ℝ, 0 < C ∧ ∀ (g : Density) (F : ℝ),
    BoundedPhase g F → H g < ⊤ →
    ((averagedRHS C F g 1 + mass g ^ 2 < ⊤ →
      W g ≤ averagedRHS C F g 1 + mass g ^ 2) ∧
     (averagedRHS C F g 2 + nn C * mass g * Y g 1 < ⊤ →
      R₁ g ≤ averagedRHS C F g 2 + nn C * mass g * Y g 1) ∧
     (averagedRHS C F g 2 + nn C * mass g * Y g 2 < ⊤ →
      QΦ g + CLog g ≤ averagedRHS C F g 2 + nn C * mass g * Y g 2)) := by
  obtain ⟨A,hA,hW⟩ := root_work_bound
  obtain ⟨B,hB,hR⟩ := root_logarithmic_work_bound
  obtain ⟨D,hD,hQ⟩ := root_commutators_bound
  refine ⟨A+B+D,by positivity,?_⟩
  intro g F hg hH
  have hF : 0 ≤ F := (hg.nonneg 0 0).trans (hg.bound 0 0)
  refine ⟨fun _ => ?_,fun _ => ?_,fun _ => ?_⟩
  · exact (hW g F hg hH).trans (add_le_add
      (averagedRHS_mono_constant A _ F g 1 (by linarith) hF) le_rfl)
  · exact (hR g F hg hH).trans (add_le_add
      (averagedRHS_mono_constant B _ F g 2 (by linarith) hF)
      (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl) le_rfl))
  · exact (hQ g F hg hH).trans (add_le_add
      (averagedRHS_mono_constant D _ F g 2 (by linarith) hF)
      (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl) le_rfl))
end HFM.Static.EnergyShell
end

namespace HFM.Static
/-- Lemma 3.6: each conclusion has its own RHS finiteness implication. -/
theorem lemma_3_6 : ∃ C : ℝ, 0 < C ∧ ∀ (g : Density) (F : ℝ),
    BoundedPhase g F → H g < ⊤ →
    ((averagedRHS C F g 1 + mass g ^ 2 < ⊤ →
      W g ≤ averagedRHS C F g 1 + mass g ^ 2) ∧
     (averagedRHS C F g 2 + nn C * mass g * Y g 1 < ⊤ →
      R₁ g ≤ averagedRHS C F g 2 + nn C * mass g * Y g 1) ∧
     (averagedRHS C F g 2 + nn C * mass g * Y g 2 < ⊤ →
      QΦ g + CLog g ≤ averagedRHS C F g 2 + nn C * mass g * Y g 2))  := by
  exact EnergyShell.lemma_3_6_candidate

#print axioms lemma_3_6
end HFM.Static
