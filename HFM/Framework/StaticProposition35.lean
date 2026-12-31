import Mathlib.Algebra.Order.Star.Real
import HFM.Framework.StaticLemma34
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Group.Prod
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology Matrix.Norms.Elementwise

section replay_0

namespace HFM.Static

/-- Pure matrix high-energy stress negative-part estimate with the source's
exact coefficient 1/2 and actual product/contraction order. -/
private theorem P05_stress_matrix_majorant_high
    (S : Tensor) (hS : S.PosSemidef) (y pstar : E)
    (hy : y ≠ 0) (hQ : 2 ≤ γ pstar) :
    max (-contract S
      (((1 : Tensor) - outer (v pstar) (v pstar)) * distanceHessian y)) 0 ≤
      Matrix.trace S * α (unit (v pstar)) y / (2 * ‖y‖) := by
  have hrank (u n x : E) (hu : ‖u‖ ≤ 1) (hn : ‖n‖ = 1) :
      -(‖x‖^2 - (dot u x)^2 - (dot n x)^2 + dot u n * dot u x * dot n x) ≤
        |dot u n| / 2 * ‖x‖^2 := by
    let z := proj n x
    let w := proj n u
    have hp (a : E) : ‖proj n a‖^2 + (dot a n)^2 = ‖a‖^2 := by
      simp only [proj, norm_sub_sq_real, inner_smul_right, norm_smul,
        Real.norm_eq_abs, hn, mul_one, sq_abs, dot]
      ring
    have hw : ‖w‖ ≤ 1 := by
      dsimp [w]
      have := hp u
      nlinarith [norm_nonneg (proj n u), norm_nonneg u, sq_nonneg (dot u n)]
    have hnx : dot n x = dot x n := real_inner_comm _ _
    have hux : dot u x = dot w z + dot u n * dot x n := by
      dsimp [w, z, proj, dot]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
        inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow]
      rw [real_inner_comm n x]
      ring
    have hcross : |dot w z| ≤ ‖z‖ := by
      have h := abs_real_inner_le_norm w z
      dsimp [dot]
      exact h.trans (by nlinarith [norm_nonneg z])
    have hproj := hp x
    change ‖z‖^2 + (dot x n)^2 = ‖x‖^2 at hproj
    have huunit : ‖w‖^2 + (dot u n)^2 ≤ 1 := by
      have := hp u
      change ‖w‖^2 + (dot u n)^2 = ‖u‖^2 at this
      nlinarith [norm_nonneg u]
    have hcs := abs_real_inner_le_norm w z
    change |dot w z| ≤ ‖w‖ * ‖z‖ at hcs
    have hsq : (dot w z)^2 ≤ (1-(dot u n)^2)*‖z‖^2 := by
      have h1 : (dot w z)^2 ≤ ‖w‖^2 * ‖z‖^2 := by
        nlinarith [sq_abs (dot w z), abs_nonneg (dot w z),
          norm_nonneg w, norm_nonneg z]
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1-‖w‖^2-(dot u n)^2) (sq_nonneg ‖z‖)]
    have hbound : |dot u n * dot x n * dot w z| ≤
        |dot u n| / 2 * ‖x‖^2 := by
      rw [abs_mul, abs_mul]
      have h2 : |dot x n| * |dot w z| ≤ ‖x‖^2 / 2 := by
        nlinarith [sq_nonneg (|dot x n| - ‖z‖), sq_abs (dot x n),
          mul_nonneg (abs_nonneg (dot x n)) (sub_nonneg.mpr hcross)]
      nlinarith [mul_nonneg (abs_nonneg (dot u n)) (sub_nonneg.mpr h2)]
    rw [hnx, hux]
    nlinarith only [hproj, hsq, hbound, le_abs_self (dot u n * dot x n * dot w z)]
  have hlift (M : Tensor) (c : ℝ)
      (h : ∀ x : E, -contract (outer x x) M ≤ c * ‖x‖^2) :
      -contract S M ≤ c * Matrix.trace S := by
    let b := hS.isHermitian.eigenvectorBasis
    let l := hS.isHermitian.eigenvalues
    have hentry (i j : Fin 3) : S i j = ∑ k, l k * (b k) i * (b k) j := by
      have hs := congrArg (fun A : Tensor => A i j) hS.isHermitian.spectral_theorem
      simpa [Matrix.mul_apply,
        Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal, b, l, mul_comm, mul_left_comm, mul_assoc] using hs
    have heq : contract S M = ∑ k, l k * contract (outer (b k) (b k)) M := by
      unfold contract
      simp_rw [hentry, Finset.sum_mul, Finset.mul_sum]
      conv_lhs =>
        arg 2
        ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      congr 1
      ext k
      congr 1
      ext i
      apply Finset.sum_congr rfl
      intro j _
      simp only [outer]
      ring
    rw [heq, hS.isHermitian.trace_eq_sum_eigenvalues, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro k _
    have hb : ‖b k‖ = 1 := hS.isHermitian.eigenvectorBasis.orthonormal.1 k
    have hk := mul_le_mul_of_nonneg_left (h (b k)) (hS.eigenvalues_nonneg k)
    simp only [hb, one_pow, mul_one] at hk
    dsimp [l]
    nlinarith only [hk]
  have hidentity (x u n : E) : contract (outer x x)
      (((1 : Tensor) - outer u u) * ((1 : Tensor) - outer n n)) =
      ‖x‖^2 - (dot u x)^2 - (dot n x)^2 + dot u n * dot u x * dot n x := by
    simp [contract, outer, Matrix.mul_apply, Fin.sum_univ_succ,
      dot, PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq]
    ring
  have hQpos : 0 < γ pstar := by linarith
  have hQne : γ pstar ≠ 0 := ne_of_gt hQpos
  have hδ : 0 < (γ pstar)⁻¹ := inv_pos.mpr hQpos
  have hδhalf : (γ pstar)⁻¹ ≤ 1/2 := by
    simpa only [one_div] using (inv_le_inv₀ hQpos (by norm_num : (0:ℝ)<2)).mpr hQ
  have hQsq : (γ pstar)^2 = 1 + ‖pstar‖^2 := Real.sq_sqrt (by positivity)
  have hvnorm : ‖v pstar‖ = (γ pstar)⁻¹ * ‖pstar‖ := by
    simp only [v, HFM.velocity, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
  have hvnormsq : ‖v pstar‖^2 = 1 - ((γ pstar)⁻¹)^2 := by
    rw [hvnorm]
    field_simp
    nlinarith
  have hvpos : 0 < ‖v pstar‖ := by
    nlinarith [norm_nonneg (v pstar), sq_nonneg ((γ pstar)⁻¹-1/2)]
  have hvle : ‖v pstar‖ ≤ 1 := by nlinarith [sq_nonneg ((γ pstar)⁻¹), norm_nonneg (v pstar)]
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hn : ‖unit y‖ = 1 := by
    simp only [unit, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hypos), inv_mul_cancel₀ (ne_of_gt hypos)]
  have hαeq : α (unit (v pstar)) y = |dot (unit (v pstar)) (unit y)| := by
    simp only [α, unit, dot, inner_smul_right, abs_mul, abs_inv,
      abs_of_pos hypos, div_eq_mul_inv]
    ring
  have hdotscale : dot (v pstar) (unit y) =
      ‖v pstar‖ * dot (unit (v pstar)) (unit y) := by
    simp only [dot, unit, real_inner_smul_left]
    field_simp [ne_of_gt hvpos]
  have hαle : |dot (v pstar) (unit y)| ≤ α (unit (v pstar)) y := by
    rw [hdotscale, abs_mul, abs_of_pos hvpos, hαeq]
    exact mul_le_of_le_one_left (abs_nonneg _) hvle
  have hαnonneg : 0 ≤ α (unit (v pstar)) y := by rw [hαeq]; positivity
  have hcore : -contract S (((1:Tensor)-outer (v pstar) (v pstar)) *
      ((1:Tensor)-outer (unit y) (unit y))) ≤
      α (unit (v pstar)) y / 2 * Matrix.trace S := by
    have h := hlift (((1:Tensor)-outer (v pstar) (v pstar)) *
      ((1:Tensor)-outer (unit y) (unit y))) (|dot (v pstar) (unit y)|/2)
      (fun x => by rw [hidentity]; exact hrank _ _ _ hvle hn)
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hS.trace_nonneg)
  have hscale (A B : Tensor) (r : ℝ) :
      contract S (A * (r • B)) = r * contract S (A * B) := by
    simp [contract, Matrix.mul_apply, Finset.mul_sum, mul_left_comm]
  rw [distanceHessian, hscale]
  apply max_le
  · have h := mul_le_mul_of_nonneg_left hcore (inv_nonneg.mpr (norm_nonneg y))
    convert h using 1 <;> ring
  · exact div_nonneg (mul_nonneg hS.trace_nonneg hαnonneg) (by positivity)

end HFM.Static
end replay_0

section replay_1

namespace HFM.Static

/-- A single positive constant is fixed before every low-energy matrix/point. -/
private theorem P05_stress_matrix_majorant_low : ∃ C : ℝ, 0 < C ∧
    ∀ (S : Tensor), S.PosSemidef → ∀ (y pstar : E),
      y ≠ 0 → 1 ≤ γ pstar → γ pstar < 2 →
      max (-contract S
        (((1 : Tensor) - outer (v pstar) (v pstar)) * distanceHessian y)) 0 ≤
        C * Matrix.trace S / ‖y‖ := by
  refine ⟨2, by norm_num, ?_⟩
  intro S hS y pstar hy hQ1 _hQ2
  have hpos : 0 < γ pstar := by linarith
  have hδpos : 0 < (γ pstar)⁻¹ := inv_pos.mpr hpos
  have hgamma : (γ pstar)^2 = 1 + ‖pstar‖^2 :=
    Real.sq_sqrt (by positivity)
  have hspeed : ‖v pstar‖ ≤ 1 := by
    have hnv : ‖v pstar‖ = (γ pstar)⁻¹ * ‖pstar‖ := by
      simp only [v, HFM.velocity, norm_smul, Real.norm_eq_abs, abs_of_pos hδpos]
    have hsquare : ‖v pstar‖^2 = 1 - ((γ pstar)⁻¹)^2 := by
      rw [hnv]
      field_simp
      nlinarith only [hgamma]
    nlinarith only [hsquare, sq_nonneg ((γ pstar)⁻¹), norm_nonneg (v pstar)]
  have hnypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hnormal : ‖unit y‖ = 1 := by
    simp [unit, norm_smul, ne_of_gt hnypos]
  let M : Tensor := ((1:Tensor) - outer (v pstar) (v pstar)) *
    ((1:Tensor) - outer (unit y) (unit y))
  have hrankBound (x : E) : -contract (outer x x) M ≤ 2 * ‖x‖^2 := by
    have hux : |dot (v pstar) x| ≤ ‖x‖ := by
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) hspeed)
    have hnx : |dot (unit y) x| ≤ ‖x‖ := by
      simpa only [dot, hnormal, one_mul] using abs_real_inner_le_norm (unit y) x
    have hun : |dot (v pstar) (unit y)| ≤ 1 := by
      exact (abs_real_inner_le_norm _ _).trans (by simpa only [hnormal, mul_one] using hspeed)
    have hprod : |dot (v pstar) x| * |dot (unit y) x| ≤ ‖x‖^2 := by
      simpa only [pow_two] using mul_le_mul hux hnx (abs_nonneg _) (norm_nonneg _)
    have hcross : |dot (v pstar) (unit y) * dot (v pstar) x * dot (unit y) x| ≤ ‖x‖^2 := by
      rw [abs_mul, abs_mul, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hprod (abs_nonneg _)).trans
        (mul_le_of_le_one_left (sq_nonneg _) hun)
    have ha2 : (dot (v pstar) x)^2 ≤ ‖x‖^2 := by
      nlinarith only [hux, sq_abs (dot (v pstar) x), abs_nonneg (dot (v pstar) x), norm_nonneg x]
    have hb2 : (dot (unit y) x)^2 ≤ ‖x‖^2 := by
      nlinarith only [hnx, sq_abs (dot (unit y) x), abs_nonneg (dot (unit y) x), norm_nonneg x]
    have halgebra : contract (outer x x) M = ‖x‖^2 - (dot (v pstar) x)^2 -
        (dot (unit y) x)^2 + dot (v pstar) (unit y) * dot (v pstar) x * dot (unit y) x := by
      simp [M, contract, outer, Matrix.mul_apply, Fin.sum_univ_succ,
        EuclideanSpace.real_norm_sq_eq, dot, PiLp.inner_apply]
      ring
    rw [halgebra]
    nlinarith only [ha2, hb2, hcross, neg_abs_le
      (dot (v pstar) (unit y) * dot (v pstar) x * dot (unit y) x)]
  let basisS := hS.isHermitian.eigenvectorBasis
  let lambdaS := hS.isHermitian.eigenvalues
  have hSpectralEntries (i j : Fin 3) :
      S i j = ∑ k, lambdaS k * (basisS k) i * (basisS k) j := by
    have hspectrum := congrArg (fun T : Tensor => T i j) hS.isHermitian.spectral_theorem
    simpa [Matrix.mul_apply, Matrix.diagonal, Matrix.conjTranspose_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply, lambdaS, basisS,
      mul_assoc, mul_left_comm, mul_comm] using hspectrum
  have hcontractExpansion : contract S M =
      ∑ k, lambdaS k * contract (outer (basisS k) (basisS k)) M := by
    simp [contract, hSpectralEntries, Fin.sum_univ_succ, outer]
    ring
  have hmatrix : -contract S M ≤ 2 * Matrix.trace S := by
    rw [hcontractExpansion, hS.isHermitian.trace_eq_sum_eigenvalues,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro k _
    have hnorm : ‖basisS k‖ = 1 := hS.isHermitian.eigenvectorBasis.orthonormal.1 k
    have hk := mul_le_mul_of_nonneg_left (hrankBound (basisS k)) (hS.eigenvalues_nonneg k)
    simp only [hnorm, one_pow, mul_one] at hk
    dsimp [lambdaS]
    nlinarith only [hk]
  have hHessianScale : contract S
      (((1:Tensor) - outer (v pstar) (v pstar)) * distanceHessian y) =
      ‖y‖⁻¹ * contract S M := by
    simp [distanceHessian, M, contract, Matrix.mul_apply, Finset.mul_sum, mul_left_comm]
  rw [hHessianScale]
  apply max_le
  · have hres := mul_le_mul_of_nonneg_left hmatrix (inv_nonneg.mpr (norm_nonneg y))
    convert hres using 1 <;> ring
  · exact div_nonneg (mul_nonneg (by norm_num) hS.trace_nonneg) (norm_nonneg _)


end HFM.Static
end replay_1

section replay_2
open MeasureTheory
open scoped ENNReal NNReal
namespace HFM.Static

private theorem P05_segment_inverse_square (y₁ y₂ : E) :
    B₀ y₁ y₂ ^ 2 ≤ A₀ y₁ y₂ := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0:ℝ) 1)
  let f : ℝ → ℝ≥0∞ := fun t => nn (‖segment y₁ y₂ t‖⁻¹)
  have hf : AEMeasurable f μ := by
    have hm : Measurable f := by dsimp [f,nn,segment]; fun_prop
    exact hm.aemeasurable
  have hμ : μ Set.univ = 1 := by simp [μ]
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf
    (aemeasurable_const : AEMeasurable (fun _ : ℝ => (1:ℝ≥0∞)) μ)
  have hle : (∫⁻ t, f t ∂μ) ≤ (∫⁻ t, f t^2 ∂μ)^(1/2:ℝ) := by
    simpa only [Pi.mul_apply,mul_one,ENNReal.rpow_two,ENNReal.one_rpow,one_pow,lintegral_const,hμ,one_mul,mul_one] using hcs
  have hsquare : (∫⁻ t, f t ∂μ)^2 ≤ ∫⁻ t, f t^2 ∂μ := by
    calc
      _ ≤ ((∫⁻ t, f t^2 ∂μ)^(1/2:ℝ))^2 := pow_le_pow_left₀ zero_le hle 2
      _ = _ := by rw [← ENNReal.rpow_two,← ENNReal.rpow_mul]; norm_num
  have hid (z : E) : (nn (‖z‖⁻¹))^2 = nn ((‖z‖^2)⁻¹) := by
    simp only [nn,← ENNReal.ofReal_pow (inv_nonneg.mpr (norm_nonneg z)),inv_pow]
  unfold B₀ A₀
  rw [mul_pow,hid]
  apply mul_le_mul_right
  simpa only [μ,f,hid] using hsquare

end HFM.Static
end replay_2

section centered
namespace HFM.Static.Endpoint
/-- Literal centered original bond kernel; no absolute value before cancellation. -/
private def centeredBondKernel (g : Density) (u y : E) (θ : ℝ) (r : E) : E :=
  (2 * ‖r‖)⁻¹ • applyTensor ((1 : Tensor) + outer (unit r) (unit r))
    (((1-θ) * density g (y+(1-θ)•r)) •
      (current g (y-θ•r) - density g (y-θ•r) • u) +
     (θ * density g (y-θ•r)) •
      (current g (y+(1-θ)•r) - density g (y+(1-θ)•r) • u))
end HFM.Static.Endpoint
open MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise
namespace HFM.Static
local instance : ContinuousENorm Tensor := SeminormedAddGroup.toContinuousENorm
private theorem P05_relative_flux_centered_representation (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) (u : E) :
    ∀ᵐ y : E ∂volume,
      relativeFlux g u y =
        ∫ θ : ℝ in Set.Icc 0 1, ∫ r : E, Endpoint.centeredBondKernel g u y θ r := by
  classical
  let L : Tensor →ₗ[ℝ] E := {
    toFun := fun T => Matrix.trace T • u + applyTensor T u
    map_add' := by
      intro A B
      ext i
      simp [applyTensor, Matrix.trace, Finset.sum_add_distrib, add_mul]
      ring
    map_smul' := by
      intro a A
      ext i
      fin_cases i <;> simp [applyTensor, Matrix.trace, Fin.sum_univ_succ] <;> ring }
  let C : Tensor →L[ℝ] E := L.toContinuousLinearMap
  have hC (T : Tensor) : C T = Matrix.trace T • u + applyTensor T u := rfl
  have hkernel (y : E) (θ : ℝ) (r : E) :
      Endpoint.centeredBondKernel g u y θ r =
        bondFluxIntegrand g y θ r - C (bondStressIntegrand g y θ r) := by
    have hs : ‖r‖^2 = ∑ i : Fin 3, r i * r i := by
      simpa [pow_two] using EuclideanSpace.real_norm_sq_eq r
    by_cases hr : r=0
    · subst r
      ext i
      simp [Endpoint.centeredBondKernel, bondFluxIntegrand, bondStressIntegrand, hC, applyTensor, outer, unit]
    · have hn : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
      ext i
      fin_cases i <;>
        simp [Endpoint.centeredBondKernel, bondFluxIntegrand, bondStressIntegrand,
          hC, applyTensor, Matrix.trace, outer, unit, Fin.sum_univ_succ, Matrix.one_apply]
      all_goals
        field_simp [hn]
        simp [Fin.sum_univ_succ] at hs
        rw [hs]
        ring

  filter_upwards [(finite_energy_representatives g F hg hH).2.1] with y hy
  have hCi : IntegrableOn (fun θ : ℝ => C (∫ r, bondStressIntegrand g y θ r)) (Set.Icc 0 1) :=
    C.integrable_comp hy.1
  have hinner : ∀ᵐ θ ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      (∫ r, Endpoint.centeredBondKernel g u y θ r) =
        (∫ r, bondFluxIntegrand g y θ r) - C (∫ r, bondStressIntegrand g y θ r) := by
    filter_upwards [hy.2.2] with θ hθ
    simp_rw [hkernel]
    calc
      _ = (∫ r, bondFluxIntegrand g y θ r) - (∫ r, C (bondStressIntegrand g y θ r)) := integral_sub hθ.2 (C.integrable_comp hθ.1)
      _ = _ := congrArg (fun z => (∫ r, bondFluxIntegrand g y θ r) - z) (C.integral_comp_comm hθ.1)
  calc
    relativeFlux g u y = bondFlux g y - C (stress g y) := by
      rw [hC]
      dsimp [relativeFlux, bondEnergy]
      module
    _ = (∫ θ : ℝ in Set.Icc 0 1, ∫ r, bondFluxIntegrand g y θ r) -
        (∫ θ : ℝ in Set.Icc 0 1, C (∫ r, bondStressIntegrand g y θ r)) := by
      exact congrArg (fun z => bondFlux g y - z) (C.integral_comp_comm hy.1).symm
    _ = ∫ θ : ℝ in Set.Icc 0 1,
        ((∫ r, bondFluxIntegrand g y θ r) - C (∫ r, bondStressIntegrand g y θ r)) :=
      (integral_sub hy.2.1 hCi).symm
    _ = _ := integral_congr_ae (by filter_upwards [hinner] with θ hθ; exact hθ.symm)
end HFM.Static
end centered

namespace HFM.Static
private theorem centered_current_speed (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) (u : E) :
    ∀ᵐ y, nn (‖current g y - density g y • u‖) ≤
      mom (g y) (fun p => ‖v p-u‖) := by
  filter_upwards [(finite_energy_representatives g F hg hH).1] with y hy
  have he : current g y - density g y • u = ∫ p, g y p • (v p-u) := by
    change (∫ p, g y p • v p) - (∫ p, g y p) • u = _
    rw [← integral_smul_const, ← integral_sub hy.2 (hy.1.smul_const u)]
    apply integral_congr_ae
    filter_upwards [] with p
    module
  rw [he]
  have hi : Integrable (fun p => g y p • (v p-u)) := by
    have hz : Integrable (fun p => g y p • v p - g y p • u) :=
      hy.2.sub (hy.1.smul_const u)
    simpa only [smul_sub] using hz
  calc
    nn (‖∫ p, g y p • (v p-u)‖) ≤ nn (∫ p, ‖g y p • (v p-u)‖) :=
      ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
    _ = ∫⁻ p, nn (‖g y p • (v p-u)‖) :=
      ofReal_integral_eq_lintegral_ofReal hi.norm (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
    _ = _ := by
      apply lintegral_congr
      intro p
      simp [mom, nn, norm_smul, abs_of_nonneg (hg.nonneg y p), mul_comm]
private theorem centered_flux_nested_majorant (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) (X u : E) :
    (∫⁻ y, nn (‖relativeFlux g u y‖ / ‖y-X‖)) ≤
      ∫⁻ y, ∫⁻ θ : ℝ in Set.Icc 0 1, ∫⁻ r,
        nn (‖Endpoint.centeredBondKernel g u y θ r‖ / ‖y-X‖) := by
  apply lintegral_mono_ae
  filter_upwards [P05_relative_flux_centered_representation g F hg hH u] with y hy
  rw [hy]
  have ho : nn (‖∫ θ : ℝ in Set.Icc 0 1, ∫ r, Endpoint.centeredBondKernel g u y θ r‖) ≤
      ∫⁻ θ : ℝ in Set.Icc 0 1, nn (‖∫ r, Endpoint.centeredBondKernel g u y θ r‖) := by
    simpa only [nn, ofReal_norm] using
      (enorm_integral_le_lintegral_enorm (fun θ : ℝ => ∫ r, Endpoint.centeredBondKernel g u y θ r)
        (μ := volume.restrict (Set.Icc (0:ℝ) 1)))
  have hi (θ : ℝ) : nn (‖∫ r, Endpoint.centeredBondKernel g u y θ r‖) ≤
      ∫⁻ r, nn (‖Endpoint.centeredBondKernel g u y θ r‖) := by
    simpa only [nn, ofReal_norm] using
      (enorm_integral_le_lintegral_enorm (fun r => Endpoint.centeredBondKernel g u y θ r))
  have hb := ho.trans (lintegral_mono hi)
  have hw := mul_le_mul_left hb (nn (‖y-X‖⁻¹))
  simpa only [div_eq_mul_inv, nn, ENNReal.ofReal_mul (norm_nonneg _),
    lintegral_mul_const' _ _ ENNReal.ofReal_ne_top] using hw
private theorem centered_kernel_norm_bound (g : Density) (u y r : E) (θ : ℝ)
    (hθ : θ ∈ Set.Icc (0:ℝ) 1) (hn : ∀ x, 0 ≤ density g x) :
    ‖Endpoint.centeredBondKernel g u y θ r‖ ≤
      ‖r‖⁻¹ * (((1-θ)*density g (y+(1-θ)•r)) *
        ‖current g (y-θ•r) - density g (y-θ•r) • u‖ +
        (θ*density g (y-θ•r)) *
        ‖current g (y+(1-θ)•r) - density g (y+(1-θ)•r) • u‖) := by
  have hunit (z : E) : ‖unit z‖ ≤ 1 := by
    by_cases hz : z=0
    · simp [hz, unit]
    · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      simp [unit, norm_smul, hn]
  have happly (n w : E) : applyTensor ((1 : Tensor) + outer n n) w =
      w + dot n w • n := by
    ext i
    fin_cases i <;> simp [applyTensor, outer, dot, PiLp.inner_apply, Fin.sum_univ_succ, Matrix.one_apply] <;> ring
  have happly_bound (z w : E) :
      ‖applyTensor ((1 : Tensor) + outer (unit z) (unit z)) w‖ ≤ 2 * ‖w‖ := by
    rw [happly]
    have hd : |dot (unit z) w| ≤ ‖w‖ :=
      (abs_real_inner_le_norm (unit z) w).trans (by nlinarith [hunit z, norm_nonneg w])
    calc
      _ ≤ ‖w‖ + ‖dot (unit z) w • unit z‖ := norm_add_le _ _
      _ = ‖w‖ + |dot (unit z) w| * ‖unit z‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 2 * ‖w‖ := by
        have hm := mul_le_mul hd (hunit z) (norm_nonneg (unit z)) (norm_nonneg w)
        nlinarith
  have ha : 0 ≤ (1-θ)*density g (y+(1-θ)•r) := mul_nonneg (sub_nonneg.mpr hθ.2) (hn _)
  have hb : 0 ≤ θ*density g (y-θ•r) := mul_nonneg hθ.1 (hn _)
  unfold Endpoint.centeredBondKernel
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (mul_nonneg (by norm_num) (norm_nonneg r)))]
  calc
    _ ≤ (2*‖r‖)⁻¹ * (2 * ‖(((1-θ)*density g (y+(1-θ)•r)) •
        (current g (y-θ•r) - density g (y-θ•r) • u) +
        (θ*density g (y-θ•r)) •
        (current g (y+(1-θ)•r) - density g (y+(1-θ)•r) • u))‖) :=
      mul_le_mul_of_nonneg_left (happly_bound _ _) (by positivity)
    _ = ‖r‖⁻¹ * ‖(((1-θ)*density g (y+(1-θ)•r)) •
        (current g (y-θ•r) - density g (y-θ•r) • u) +
        (θ*density g (y-θ•r)) •
        (current g (y+(1-θ)•r) - density g (y+(1-θ)•r) • u))‖ := by
      rw [mul_inv_rev]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (norm_nonneg r))
      exact (norm_add_le _ _).trans (by simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]; rfl)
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


private theorem endpoint_pair_transport (a : E × E → ℝ≥0∞)
    (ha : AEMeasurable a ((volume : Measure E).prod volume)) (X : E) :
    (∫⁻ x : E, ∫⁻ θ : ℝ in Set.Icc 0 1, ∫⁻ r : E,
      a (bondEndpoints θ (x,r)) * nn (‖r‖⁻¹) * nn (‖x-X‖⁻¹)) =
    ∫⁻ y₁ : E, ∫⁻ y₂ : E, a (y₁,y₂) * B₀ (y₁-X) (y₂-X) := by
  let ν : Measure ℝ := volume.restrict (Set.Icc (0:ℝ) 1)
  let f : ℝ × (E × E) → ℝ≥0∞ := fun z =>
    a z.2 * nn (‖z.2.1-z.2.2‖⁻¹) * nn (‖segment z.2.1 z.2.2 z.1-X‖⁻¹)
  have hf : AEMeasurable f (ν.prod ((volume : Measure E).prod volume)) := by
    exact (ha.comp_snd.mul (by unfold nn; fun_prop : Measurable
      (fun z : ℝ × (E × E) => nn (‖z.2.1-z.2.2‖⁻¹))).aemeasurable).mul
      (by unfold nn segment; fun_prop : Measurable
        (fun z : ℝ × (E × E) => nn (‖segment z.2.1 z.2.2 z.1-X‖⁻¹))).aemeasurable
  let T : E × (ℝ × E) → ℝ × (E × E) := fun z =>
    (z.2.1, bondEndpoints z.2.1 (z.1,z.2.2))
  have ht : MeasurePreserving T ((volume : Measure E).prod (ν.prod volume))
      (ν.prod ((volume : Measure E).prod volume)) := by
    have hs : MeasurePreserving (fun z : E × (ℝ × E) => (z.2.1,(z.1,z.2.2)))
        ((volume : Measure E).prod (ν.prod volume)) (ν.prod ((volume : Measure E).prod volume)) := by
      exact (measurePreserving_prodAssoc ν (volume : Measure E) (volume : Measure E)).comp
        (((Measure.measurePreserving_swap (μ := (volume : Measure E)) (ν := ν)).prod
          (MeasurePreserving.id (volume : Measure E))).comp
            (measurePreserving_prodAssoc (volume : Measure E) ν (volume : Measure E)).symm)
    have hh := (MeasurePreserving.id ν).skew_product
      (g := fun θ z => bondEndpoints θ z) (by unfold bondEndpoints; fun_prop)
      (Filter.Eventually.of_forall (fun θ => (bondEndpoints_measurePreserving θ).map_eq))
    exact hh.comp hs
  have he (x r : E) (θ : ℝ) : f (T (x,(θ,r))) =
      a (bondEndpoints θ (x,r)) * nn (‖r‖⁻¹) * nn (‖x-X‖⁻¹) := by
    have hs : segment (bondEndpoints θ (x,r)).1 (bondEndpoints θ (x,r)).2 θ = x := by
      unfold segment bondEndpoints
      module
    have hd : (bondEndpoints θ (x,r)).1-(bondEndpoints θ (x,r)).2 = -r := by
      unfold bondEndpoints
      module
    simp only [f,T,hs,hd,norm_neg]
  have hcomp := hf.comp_quasiMeasurePreserving ht.quasiMeasurePreserving
  have hl : (∫⁻ x : E, ∫⁻ θ : ℝ in Set.Icc 0 1, ∫⁻ r : E,
      a (bondEndpoints θ (x,r)) * nn (‖r‖⁻¹) * nn (‖x-X‖⁻¹)) =
      ∫⁻ z, f (T z) ∂((volume : Measure E).prod (ν.prod volume)) := by
    rw [lintegral_prod (fun z => f (T z)) hcomp]
    apply lintegral_congr_ae
    filter_upwards [hcomp.aestronglyMeasurable.prodMk_left] with x hx
    rw [lintegral_prod (fun z : ℝ × E => f (T (x,z))) hx.aemeasurable]
    apply lintegral_congr
    intro θ
    apply lintegral_congr
    intro r
    exact (he x r θ).symm
  rw [hl]
  have hm : AEMeasurable f (Measure.map T ((volume : Measure E).prod (ν.prod volume))) := by
    rw [ht.map_eq]
    exact hf
  rw [← lintegral_map' hm ht.measurable.aemeasurable,ht.map_eq,lintegral_prod_symm _ hf]
  have hinner (z : E × E) : (∫⁻ θ : ℝ, f (θ,z) ∂ν) =
      a z * B₀ (z.1-X) (z.2-X) := by
    have hs (θ : ℝ) : segment (z.1-X) (z.2-X) θ = segment z.1 z.2 θ-X := by
      unfold segment
      module
    have hd : (z.1-X)-(z.2-X) = z.1-z.2 := by abel
    unfold B₀
    simp_rw [hd,hs]
    dsimp [f]
    rw [lintegral_const_mul'' _ (by unfold nn segment; fun_prop :
      AEMeasurable (fun θ : ℝ => nn (‖segment z.1 z.2 θ-X‖⁻¹)) ν)]
    exact mul_assoc _ _ _
  simp_rw [hinner]
  apply lintegral_prod
  exact ha.mul (by unfold B₀ nn segment; fun_prop)
private theorem centered_flux_endpoint_majorant (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) (X u : E) :
    (∫⁻ y, nn (‖relativeFlux g u y‖ / ‖y-X‖)) ≤
      ∫⁻ y₁ : E, ∫⁻ y₂ : E,
        (mom (g y₁) (fun p => ‖v p-u‖) * ρ (g y₂) +
         ρ (g y₁) * mom (g y₂) (fun p => ‖v p-u‖)) * B₀ (y₁-X) (y₂-X) := by
  have hn (x : E) : 0 ≤ density g x := integral_nonneg (hg.nonneg x)
  have hd : AEMeasurable (density g) volume := by
    have h := hg.measurable.aestronglyMeasurable
    rw [Measure.volume_eq_prod] at h
    exact h.integral_prod_right'.aemeasurable
  have hj : AEMeasurable (current g) volume := by
    have h : AEStronglyMeasurable (fun z : E × E => g z.1 z.2 • v z.2) volume :=
      hg.measurable.aestronglyMeasurable.smul (by
        unfold v HFM.velocity HFM.gamma HFM.bracket
        fun_prop)
    rw [Measure.volume_eq_prod] at h
    exact h.integral_prod_right'.aemeasurable
  let c : E → ℝ := fun y => ‖current g y-density g y • u‖
  have hc : AEMeasurable c volume := (hj.sub (hd.smul_const u)).norm
  let a : E × E → ℝ≥0∞ := fun z => nn (c z.1*density g z.2+density g z.1*c z.2)
  have ha : AEMeasurable a ((volume : Measure E).prod volume) :=
    ((hc.comp_fst.mul hd.comp_snd).add (hd.comp_fst.mul hc.comp_snd)).ennreal_ofReal
  have hp (x r : E) (θ : ℝ) (hθ : θ ∈ Set.Icc (0:ℝ) 1) :
      nn (‖Endpoint.centeredBondKernel g u x θ r‖ / ‖x-X‖) ≤
        a (bondEndpoints θ (x,r)) * nn (‖r‖⁻¹) * nn (‖x-X‖⁻¹) := by
    have hb := centered_kernel_norm_bound g u x r θ hθ hn
    have hc1 : 0 ≤ c (x-θ•r) := norm_nonneg _
    have hc2 : 0 ≤ c (x+(1-θ)•r) := norm_nonneg _
    have hm : ((1-θ)*density g (x+(1-θ)•r))*c (x-θ•r) +
        (θ*density g (x-θ•r))*c (x+(1-θ)•r) ≤
        c (x-θ•r)*density g (x+(1-θ)•r)+density g (x-θ•r)*c (x+(1-θ)•r) := by
      nlinarith only [mul_nonneg hθ.1 (mul_nonneg (hn (x+(1-θ)•r)) hc1),
        mul_nonneg (sub_nonneg.mpr hθ.2) (mul_nonneg (hn (x-θ•r)) hc2)]
    have ht := hb.trans (mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr (norm_nonneg r)))
    have hdiv := div_le_div_of_nonneg_right ht (norm_nonneg (x-X))
    apply (ENNReal.ofReal_le_ofReal hdiv).trans_eq
    dsimp [a,bondEndpoints,nn]
    rw [div_eq_mul_inv]
    have hs : 0 ≤ c (x-θ•r)*density g (x+(1-θ)•r)+density g (x-θ•r)*c (x+(1-θ)•r) :=
      add_nonneg (mul_nonneg hc1 (hn _)) (mul_nonneg (hn _) hc2)
    rw [ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (norm_nonneg r)) hs),
      ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg r))]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  calc
    _ ≤ _ := centered_flux_nested_majorant g F hg hH X u
    _ ≤ ∫⁻ x : E, ∫⁻ θ : ℝ in Set.Icc 0 1, ∫⁻ r : E,
        a (bondEndpoints θ (x,r))*nn (‖r‖⁻¹)*nn (‖x-X‖⁻¹) := by
      apply lintegral_mono
      intro x
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
      exact lintegral_mono (fun r => hp x r θ hθ)
    _ = ∫⁻ y₁ : E, ∫⁻ y₂ : E, a (y₁,y₂)*B₀ (y₁-X) (y₂-X) :=
      endpoint_pair_transport a ha X
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [(finite_energy_representatives g F hg hH).1,
        centered_current_speed g F hg hH u] with y₁ hy₁ hc₁
      apply lintegral_mono_ae
      filter_upwards [(finite_energy_representatives g F hg hH).1,
        centered_current_speed g F hg hH u] with y₂ hy₂ hc₂
      apply mul_le_mul_left
      have hr₁ := density_extended_bridge g y₁ (hg.nonneg y₁) hy₁.1
      have hr₂ := density_extended_bridge g y₂ (hg.nonneg y₂) hy₂.1
      dsimp [a]
      rw [nn, ENNReal.ofReal_add (mul_nonneg (norm_nonneg _) (hn _))
        (mul_nonneg (hn _) (norm_nonneg _)),
        ENNReal.ofReal_mul (norm_nonneg _),ENNReal.ofReal_mul (hn _)]
      change nn (c y₁)*nn (density g y₂)+nn (density g y₁)*nn (c y₂) ≤ _
      rw [hr₁,hr₂]
      exact add_le_add (mul_le_mul_left hc₁ _) (mul_le_mul_right hc₂ _)
private theorem absolute_flux_endpoint_majorant (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) (X pstar : E) :
    (∫⁻ y, nn (absoluteRelativeFlux g X (v pstar) y)) ≤
      nn 2 * (∫⁻ y₁ : E, ∫⁻ y₂ : E,
        (mom (g y₁) (fun p => ‖v p-v pstar‖) * ρ (g y₂) +
         ρ (g y₁) * mom (g y₂) (fun p => ‖v p-v pstar‖)) * B₀ (y₁-X) (y₂-X)) := by
  have hcontract (u w z : E) :
      contract (outer u w) (distanceHessian z) =
      ‖z‖⁻¹ * (dot u w - dot u (unit z) * dot w (unit z)) := by
    simp [contract, outer, distanceHessian, dot, PiLp.inner_apply,
      Fin.sum_univ_succ]
    ring
  have hunit (z : E) : ‖unit z‖ ≤ 1 := by
    by_cases hz : z=0
    · simp [hz, unit]
    · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      simp [unit, norm_smul, hn]
  have hcontract_bound (u w z : E) :
      |contract (outer u w) (distanceHessian z)| ≤ 2 * ‖u‖ * ‖w‖ / ‖z‖ := by
    rw [hcontract, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z))]
    have h1 : |dot u w| ≤ ‖u‖*‖w‖ := abs_real_inner_le_norm u w
    have h2 : |dot u (unit z)| ≤ ‖u‖ := by
      exact (abs_real_inner_le_norm u (unit z)).trans (by nlinarith [hunit z, norm_nonneg u])
    have h3 : |dot w (unit z)| ≤ ‖w‖ := by
      exact (abs_real_inner_le_norm w (unit z)).trans (by nlinarith [hunit z, norm_nonneg w])
    have h4 : |dot u (unit z) * dot w (unit z)| ≤ ‖u‖*‖w‖ := by
      rw [abs_mul]
      exact mul_le_mul h2 h3 (abs_nonneg _) (norm_nonneg _)
    have hh := (abs_sub (dot u w) (dot u (unit z)*dot w (unit z))).trans (add_le_add h1 h4)
    have ht := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (norm_nonneg z))
    calc
      _ ≤ ‖z‖⁻¹ * (‖u‖*‖w‖ + ‖u‖*‖w‖) := ht
      _ = _ := by ring
  have hv (p : E) : ‖v p‖ ≤ 1 := by
    have hg : 0 < gamma p := by unfold gamma bracket; positivity
    have hsq : gamma p ^ 2 = 1 + ‖p‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hp : ‖p‖ ≤ gamma p := by nlinarith [norm_nonneg p]
    change ‖(gamma p)⁻¹ • p‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hg)]
    exact (inv_mul_le_one₀ hg).mpr hp
  have hp (y : E) : absoluteRelativeFlux g X (v pstar) y ≤
      2 * (‖relativeFlux g (v pstar) y‖ / ‖y-X‖) := by
    have h := hcontract_bound (v pstar) (relativeFlux g (v pstar) y) (y-X)
    change |contract (outer (v pstar) (relativeFlux g (v pstar) y)) (distanceHessian (y-X))| ≤ _
    apply h.trans
    have hm : 2 * ‖v pstar‖ * ‖relativeFlux g (v pstar) y‖ ≤ 2 * ‖relativeFlux g (v pstar) y‖ := by
      nlinarith [mul_nonneg (norm_nonneg (relativeFlux g (v pstar) y)) (sub_nonneg.mpr (hv pstar))]
    simpa [div_eq_mul_inv, mul_assoc] using mul_le_mul_of_nonneg_right hm (inv_nonneg.mpr (norm_nonneg (y-X)))
  calc
    _ ≤ ∫⁻ y : E, nn (2 * (‖relativeFlux g (v pstar) y‖ / ‖y-X‖)) :=
      lintegral_mono (fun y => ENNReal.ofReal_le_ofReal (hp y))
    _ = nn 2 * (∫⁻ y : E, nn (‖relativeFlux g (v pstar) y‖ / ‖y-X‖)) := by
      simp_rw [nn, ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right (centered_flux_endpoint_majorant g F hg hH X (v pstar)) (nn 2)
private theorem angular_segment_jensen (ω y₁ y₂ : E) :
    (nn (‖y₁-y₂‖⁻¹) * (∫⁻ θ : ℝ in Set.Icc 0 1,
      nn (α ω (segment y₁ y₂ θ) / ‖segment y₁ y₂ θ‖)))^2 ≤ A ω y₁ y₂ := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0:ℝ) 1)
  let f : ℝ → ℝ≥0∞ := fun t => nn (α ω (segment y₁ y₂ t) / ‖segment y₁ y₂ t‖)
  have hf : AEMeasurable f μ := by
    have hm : Measurable f := by dsimp [f,nn,segment,α,dot]; fun_prop
    exact hm.aemeasurable
  have hμ : μ Set.univ = 1 := by simp [μ]
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf
    (aemeasurable_const : AEMeasurable (fun _ : ℝ => (1:ℝ≥0∞)) μ)
  have hle : (∫⁻ t, f t ∂μ) ≤ (∫⁻ t, f t^2 ∂μ)^(1/2:ℝ) := by
    simpa only [Pi.mul_apply,mul_one,ENNReal.rpow_two,ENNReal.one_rpow,one_pow,lintegral_const,hμ,one_mul,mul_one] using hcs
  have hsquare : (∫⁻ t, f t ∂μ)^2 ≤ ∫⁻ t, f t^2 ∂μ := by
    calc
      _ ≤ ((∫⁻ t, f t^2 ∂μ)^(1/2:ℝ))^2 := pow_le_pow_left₀ zero_le hle 2
      _ = _ := by rw [← ENNReal.rpow_two,← ENNReal.rpow_mul]; norm_num
  have hid (z : E) : (nn (α ω z / ‖z‖))^2 = nn (|dot ω z|^2/‖z‖^4) := by
    rw [nn, ← ENNReal.ofReal_pow (by unfold α; positivity)]
    congr 1
    unfold α
    by_cases hz : ‖z‖ = 0
    · simp [hz]
    · field_simp
  have hdist : (nn (‖y₁-y₂‖⁻¹))^2 = nn ((‖y₁-y₂‖^2)⁻¹) := by
    simp only [nn, ← ENNReal.ofReal_pow (inv_nonneg.mpr (norm_nonneg _)),inv_pow]
  unfold A
  rw [mul_pow,hdist]
  apply mul_le_mul_right
  simpa only [μ,f,hid] using hsquare
open MeasureTheory
open scoped ENNReal NNReal

private theorem P05_relativistic_direction_comparison (pstar : E) (hQ : 2 ≤ γ pstar) :
    ‖unit (v pstar)‖ = 1 ∧
    0 < (γ pstar)⁻¹ ∧ (γ pstar)⁻¹ ≤ 1 / 2 ∧
    Real.log (2 / (γ pstar)⁻¹) ≤ L (γ pstar) ∧ 1 ≤ L (γ pstar) ∧
    ∀ n : E, ‖n‖ = 1 →
      d ((γ pstar)⁻¹) (unit (v pstar)) n / 2 ≤
        Real.sqrt (1 - ‖proj n (v pstar)‖ ^ 2) ∧
      Real.sqrt (1 - ‖proj n (v pstar)‖ ^ 2) ≤
        d ((γ pstar)⁻¹) (unit (v pstar)) n ∧
      Real.sqrt (1 - ‖proj n (v pstar)‖ ^ 2) ≤
        α (unit (v pstar)) n + (γ pstar)⁻¹ := by
  have hQpos : 0 < γ pstar := by linarith
  have hQne : γ pstar ≠ 0 := ne_of_gt hQpos
  have hQsq : (γ pstar) ^ 2 = 1 + ‖pstar‖ ^ 2 := by
    exact Real.sq_sqrt (by positivity)
  have hδ : 0 < (γ pstar)⁻¹ := inv_pos.mpr hQpos
  have hδhalf : (γ pstar)⁻¹ ≤ 1 / 2 := by
    simpa only [one_div] using (inv_le_inv₀ hQpos (by norm_num : (0:ℝ)<2)).mpr hQ
  have hvnorm : ‖v pstar‖ = (γ pstar)⁻¹ * ‖pstar‖ := by
    simp only [v, HFM.velocity, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
  have hvnormsq : ‖v pstar‖ ^ 2 = 1 - ((γ pstar)⁻¹) ^ 2 := by
    rw [hvnorm]
    field_simp
    nlinarith
  have hvpos : 0 < ‖v pstar‖ := by
    nlinarith [norm_nonneg (v pstar), sq_nonneg ((γ pstar)⁻¹ - 1/2)]
  have hunit : ‖unit (v pstar)‖ = 1 := by
    simp only [unit, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hvpos), inv_mul_cancel₀ (ne_of_gt hvpos)]
  refine ⟨hunit, hδ, hδhalf, ?_, ?_, ?_⟩
  · have heq : 2 / (γ pstar)⁻¹ = 2 * γ pstar := by simp
    rw [heq, Real.log_mul (by norm_num) hQne]
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    dsimp [L,HFM.logWeight]
    linarith
  · have := Real.log_nonneg (show 1 ≤ γ pstar by linarith)
    dsimp [L,HFM.logWeight]
    linarith
  · intro n hn
    have hinner : |dot (unit (v pstar)) n| ≤ 1 := by
      simpa only [dot, hunit, hn, mul_one] using
        abs_real_inner_le_norm (unit (v pstar)) n
    have hα : α (unit (v pstar)) n = |dot (unit (v pstar)) n| := by
      simp only [α, hn, div_one]
    have hαnonneg : 0 ≤ α (unit (v pstar)) n := by rw [hα]; positivity
    have hαle : α (unit (v pstar)) n ≤ 1 := by rw [hα]; exact hinner
    have hdotscale : dot (v pstar) n = ‖v pstar‖ * dot (unit (v pstar)) n := by
      simp only [dot, unit, real_inner_smul_left]
      field_simp [ne_of_gt hvpos]
    have hproj : ‖proj n (v pstar)‖ ^ 2 + (dot (v pstar) n) ^ 2 = ‖v pstar‖ ^ 2 := by
      simp only [proj, norm_sub_sq_real, inner_smul_right, norm_smul,
        Real.norm_eq_abs, hn, mul_one, sq_abs, dot]
      ring
    have hdefect : 1 - ‖proj n (v pstar)‖ ^ 2 =
        ((γ pstar)⁻¹) ^ 2 + (1 - ((γ pstar)⁻¹) ^ 2) *
          (α (unit (v pstar)) n) ^ 2 := by
      rw [hdotscale, mul_pow] at hproj
      rw [hα, sq_abs]
      nlinarith
    have hdefectnonneg : 0 ≤ 1 - ‖proj n (v pstar)‖ ^ 2 := by
      rw [hdefect]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (by nlinarith only [hδhalf, hδ]) (sq_nonneg _))
    have hs : 0 ≤ Real.sqrt (1 - ‖proj n (v pstar)‖ ^ 2) := Real.sqrt_nonneg _
    have hs2 := Real.sq_sqrt hdefectnonneg
    have hd : 0 ≤ d ((γ pstar)⁻¹) (unit (v pstar)) n := Real.sqrt_nonneg _
    have hd2 : (d ((γ pstar)⁻¹) (unit (v pstar)) n) ^ 2 =
        ((γ pstar)⁻¹) ^ 2 + (α (unit (v pstar)) n) ^ 2 := by
      exact Real.sq_sqrt (by positivity)
    have hδsq : ((γ pstar)⁻¹) ^ 2 ≤ 1 / 4 := by nlinarith
    have hαsq : (α (unit (v pstar)) n) ^ 2 ≤ 1 := by nlinarith
    have hprod : ((γ pstar)⁻¹)^2 * (α (unit (v pstar)) n)^2 ≤
        (α (unit (v pstar)) n)^2 / 4 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1/4 - ((γ pstar)⁻¹)^2)
        (sq_nonneg (α (unit (v pstar)) n))]
    constructor
    · nlinarith only [hdefect, hs2, hd2, hprod, hs, hd,
        sq_nonneg ((γ pstar)⁻¹), sq_nonneg (α (unit (v pstar)) n)]
    constructor
    · nlinarith only [hdefect, hs2, hd2, hs, hd, mul_nonneg (sq_nonneg ((γ pstar)⁻¹))
        (sq_nonneg (α (unit (v pstar)) n))]
    · nlinarith only [hdefect, hs2, hs, hαnonneg, hδ, mul_nonneg hδ.le hαnonneg,
        mul_nonneg (sq_nonneg ((γ pstar)⁻¹)) (sq_nonneg (α (unit (v pstar)) n))]


open MeasureTheory
open scoped ENNReal NNReal

private theorem P05_relativistic_direction_low (pstar n : E)
    (hQ1 : 1 ≤ γ pstar) (hQ2 : γ pstar < 2) (hn : ‖n‖ = 1) :
    1 / 2 ≤ Real.sqrt (1 - ‖proj n (v pstar)‖ ^ 2) := by
  have hγpos : 0 < γ pstar := by linarith
  have hγne : γ pstar ≠ 0 := hγpos.ne'
  have hγsq : (γ pstar)^2 = 1+‖pstar‖^2 := by
    unfold γ
    exact Real.sq_sqrt (by positivity)
  have hv : ‖v pstar‖^2 + ((γ pstar)⁻¹)^2 = 1 := by
    rw [v, HFM.velocity, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hγpos)]
    field_simp
    nlinarith [hγsq]
  have hp : ‖proj n (v pstar)‖^2 = ‖v pstar‖^2 - (dot (v pstar) n)^2 := by
    simp only [proj, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, hn, mul_one, sq_abs]
    unfold dot
    ring
  have hi : 1/2 ≤ (γ pstar)⁻¹ := by
    have h := (inv_le_inv₀ (by norm_num : (0:ℝ) < 2) hγpos).mpr hQ2.le
    norm_num at h ⊢
    exact h
  have hdef : (1/2:ℝ)^2 ≤ 1 - ‖proj n (v pstar)‖^2 := by
    nlinarith [sq_nonneg (dot (v pstar) n), sq_nonneg ((γ pstar)⁻¹ - 1/2)]
  exact (Real.le_sqrt (by norm_num) (by nlinarith [hdef])).mpr hdef

open MeasureTheory
open scoped ENNReal NNReal

private theorem P05_velocity_defect_geometry :
    ∃ C : ℝ, 0 < C ∧ ∀ (n a b : E), ‖n‖ = 1 → ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      ‖a - b‖ ≤ C * (Real.sqrt (1 - ‖proj n b‖ ^ 2) +
        ‖proj n (a - b)‖ ^ (1 / 2 : ℝ)) := by
  refine ⟨4, by norm_num, ?_⟩
  intro n a b hn ha hb
  have hp (x : E) : ‖proj n x‖ ^ 2 + (dot x n) ^ 2 = ‖x‖ ^ 2 := by
    simp only [proj, norm_sub_sq_real, inner_smul_right, norm_smul,
      Real.norm_eq_abs, hn, mul_one, sq_abs, dot]
    ring
  have hpa : ‖proj n a‖ ≤ 1 := by
    have := hp a
    nlinarith [sq_nonneg (dot a n), norm_nonneg (proj n a), norm_nonneg a]
  have hpb : ‖proj n b‖ ≤ 1 := by
    have := hp b
    nlinarith [sq_nonneg (dot b n), norm_nonneg (proj n b), norm_nonneg b]
  have hsub : proj n (a - b) = proj n a - proj n b := by
    simp only [proj, dot, inner_sub_left, sub_smul]
    abel
  let D := ‖proj n (a - b)‖
  let s := Real.sqrt (1 - ‖proj n b‖ ^ 2)
  let t := Real.sqrt D
  have hD : 0 ≤ D := norm_nonneg _
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - ‖proj n b‖ ^ 2 := by
    apply Real.sq_sqrt
    nlinarith [norm_nonneg (proj n b)]
  have ht2 : t ^ 2 = D := Real.sq_sqrt hD
  have hD2 : D ≤ 2 := by
    dsimp [D]
    rw [hsub]
    exact (norm_sub_le _ _).trans (by linarith)
  have hnormdiff : ‖proj n b‖ - ‖proj n a‖ ≤ D := by
    dsimp [D]
    rw [hsub]
    simpa only [norm_sub_rev] using norm_sub_norm_le (proj n b) (proj n a)
  have hpb2 : ‖proj n b‖ ^ 2 - ‖proj n a‖ ^ 2 ≤ 2 * D := by
    nlinarith [norm_nonneg (proj n a), norm_nonneg (proj n b),
      mul_nonneg (sub_nonneg.mpr hnormdiff)
        (add_nonneg (norm_nonneg (proj n a)) (norm_nonneg (proj n b))),
      mul_nonneg (by linarith : 0 ≤ 2 - ‖proj n a‖ - ‖proj n b‖) hD]
  have hbn : |dot b n| ≤ s := by
    have := hp b
    nlinarith [sq_abs (dot b n), abs_nonneg (dot b n), norm_nonneg b]
  have han : |dot a n| ≤ s + 2 * t := by
    have := hp a
    nlinarith [sq_abs (dot a n), abs_nonneg (dot a n), norm_nonneg a,
      mul_nonneg hs ht]
  have hDt : D ≤ 2 * t := by
    nlinarith [sq_nonneg (t - 1)]
  have hdecomp : a - b = proj n (a - b) + (dot a n - dot b n) • n := by
    simp only [proj, dot, inner_sub_left]
    abel
  calc
    ‖a - b‖ ≤ D + |dot a n - dot b n| := by
      rw [hdecomp]
      simpa only [norm_smul, Real.norm_eq_abs, hn, mul_one] using
        norm_add_le (proj n (a - b)) ((dot a n - dot b n) • n)
    _ ≤ D + (|dot a n| + |dot b n|) := by
      gcongr
      exact abs_sub _ _
    _ ≤ 4 * (s + t) := by nlinarith
    _ = 4 * (Real.sqrt (1 - ‖proj n b‖ ^ 2) + ‖proj n (a - b)‖ ^ (1 / 2 : ℝ)) := by
      simp only [s, t, D, Real.sqrt_eq_rpow]


private theorem common_momentum_slices (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) (X : E) :
    ∀ᵐ y, y ≠ X ∧ BoundedMomentum (g y) F ∧ e (g y) < ⊤ := by
  have hem : AEMeasurable (fun y => e (g y)) volume := by
    have hm : AEMeasurable (fun z : E × E => γ z.2*g z.1 z.2) volume := by
      apply AEMeasurable.mul _ hg.measurable
      unfold γ HFM.gamma HFM.bracket
      fun_prop
    simpa only [e,mom,nn,Function.uncurry] using hm.ennreal_ofReal.lintegral_prod_right'
  have hm := hg.measurable.aestronglyMeasurable
  rw [Measure.volume_eq_prod] at hm
  filter_upwards [ae_lt_top' hem hH.ne,hm.prodMk_left,(volume : Measure E).ae_ne X] with y hy hm hyX
  exact ⟨hyX,⟨hm.aemeasurable,hg.nonneg y,hg.bound y⟩,hy⟩
private theorem target_projection_geometry (pstar n : E) (hn : ‖n‖ = 1) :
    dot (proj n (v pstar)) n = 0 ∧ ‖proj n (v pstar)‖ < 1 := by
  have hg : 0 < gamma pstar := by unfold gamma bracket; positivity
  have hsq : gamma pstar ^ 2 = 1 + ‖pstar‖^2 := Real.sq_sqrt (by positivity)
  have hv : ‖v pstar‖^2 + (gamma pstar)⁻¹^2 = 1 := by
    change ‖(gamma pstar)⁻¹ • pstar‖^2 + (gamma pstar)⁻¹^2 = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hg)]
    field_simp
    nlinarith
  have hp : ‖proj n (v pstar)‖^2 = ‖v pstar‖^2-(dot (v pstar) n)^2 := by
    simp only [proj,norm_sub_sq_real,inner_smul_right,norm_smul,Real.norm_eq_abs,hn,mul_one,sq_abs]
    unfold dot
    ring
  constructor
  · simp [proj,dot,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hn]
  · nlinarith [sq_pos_of_pos (inv_pos.mpr hg),sq_nonneg (dot (v pstar) n),norm_nonneg (proj n (v pstar))]
private theorem relative_speed_halfMoment_majorant : ∃ C : ℝ, 0 < C ∧
    ∀ (g : E → ℝ) (F : ℝ) (n pstar : E), BoundedMomentum g F → ‖n‖ = 1 →
      mom g (fun p => ‖v p-v pstar‖) ≤
        nn C * (nn (Real.sqrt (1-‖proj n (v pstar)‖^2)) * ρ g +
          halfMoment g n (proj n (v pstar))) := by
  obtain ⟨C,hC,hgeom⟩ := P05_velocity_defect_geometry
  refine ⟨C,hC,?_⟩
  intro g F n pstar hg hn
  have hv (p : E) : ‖v p‖ ≤ 1 := by
    have hγ : 0 < γ p := by unfold γ HFM.gamma HFM.bracket; positivity
    have hγsq : (γ p)^2 = 1+‖p‖^2 := Real.sq_sqrt (by positivity)
    have hp : ‖p‖ ≤ γ p := by nlinarith [norm_nonneg p]
    change ‖(γ p)⁻¹ • p‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hγ)]
    exact (inv_mul_le_one₀ hγ).mpr hp
  have hproj (p : E) : proj n (v p-v pstar) = proj n (v p)-proj n (v pstar) := by
    simp only [proj,dot,inner_sub_left,sub_smul]
    abel
  have hmeas : AEMeasurable (fun p : E => nn (g p)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hg.measurable
  calc
    _ ≤ ∫⁻ p, nn C * (nn (Real.sqrt (1-‖proj n (v pstar)‖^2)) * nn (g p) +
        nn (‖proj n (v p)-proj n (v pstar)‖^(1/2:ℝ)*g p)) := by
      apply lintegral_mono
      intro p
      change nn (‖v p-v pstar‖*g p) ≤ _
      have hs := mul_le_mul_of_nonneg_right
        (hgeom n (v p) (v pstar) hn (hv p) (hv pstar)) (hg.nonneg p)
      rw [hproj] at hs
      calc
        _ ≤ nn (C*((Real.sqrt (1-‖proj n (v pstar)‖^2) +
            ‖proj n (v p)-proj n (v pstar)‖^(1/2:ℝ))*g p)) :=
          ENNReal.ofReal_le_ofReal (by nlinarith only [hs])
        _ = _ := by
          unfold nn
          rw [ENNReal.ofReal_mul hC.le,add_mul,
            ENNReal.ofReal_add (mul_nonneg (Real.sqrt_nonneg _) (hg.nonneg p))
              (mul_nonneg (by positivity) (hg.nonneg p)),
            ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    _ = _ := by
      rw [lintegral_const_mul' (nn C) _ ENNReal.ofReal_ne_top,
        lintegral_add_left' (hmeas.const_mul _)]
      rw [lintegral_const_mul' (nn (Real.sqrt (1-‖proj n (v pstar)‖^2))) _ ENNReal.ofReal_ne_top]
      have hsecond : (∫⁻ p : E, nn (‖proj n (v p)-proj n (v pstar)‖^(1/2:ℝ)*g p)) =
          halfMoment g n (proj n (v pstar)) := by rfl
      rw [hsecond]
      change nn C * ((nn (Real.sqrt (1-‖proj n (v pstar)‖^2)) *
        (∫⁻ p : E, nn (g p))) + halfMoment g n (proj n (v pstar))) =
        nn C * ((nn (Real.sqrt (1-‖proj n (v pstar)‖^2)) *
        (∫⁻ p : E, nn (1*g p))) + halfMoment g n (proj n (v pstar)))
      simp [ρ, mom]

#print axioms relative_speed_halfMoment_majorant

private theorem slice_halfMoment_interpolation : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ) (X pstar : E), BoundedPhase g F → H g < ⊤ →
    ∀ᵐ y, halfMoment (g y) (unit (y-X)) (proj (unit (y-X)) (v pstar)) ≤
      nn C * nn F^(1/4:ℝ) * e (g y)^(5/16:ℝ) *
        V (g y) (unit (y-X)) (proj (unit (y-X)) (v pstar))^(7/16:ℝ) := by
  obtain ⟨C,hC,hpacking⟩ := lemma_3_1
  refine ⟨C,hC,?_⟩
  intro g F X pstar hg hH
  filter_upwards [common_momentum_slices g F hg hH X] with y hy
  have hn : ‖unit (y-X)‖ = 1 := by
    simp [unit,norm_smul,ne_of_gt (norm_pos_iff.mpr (sub_ne_zero.mpr hy.1))]
  have hgeom := target_projection_geometry pstar (unit (y-X)) hn
  exact (hpacking (g y) F (unit (y-X)) (proj (unit (y-X)) (v pstar))
    hy.2.1 hy.2.2 hn hgeom.1 hgeom.2).2.2.1
local instance : ContinuousENorm Tensor := SeminormedAddGroup.toContinuousENorm
private theorem stress_posSemidef (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) :
    ∀ᵐ y, (stress g y).PosSemidef := by
  have hd (x : E) : 0 ≤ density g x := integral_nonneg (hg.nonneg x)
  classical
  have preserve {α : Type} [MeasurableSpace α] (μ : Measure α) (f : α → Tensor)
      (hf : Integrable f μ) (hpos : ∀ᵐ x ∂μ, (f x).PosSemidef) :
      (∫ x, f x ∂μ).PosSemidef := by
  
    let ev (i j : Fin 3) : Tensor →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.proj i : Tensor →L[ℝ] (Fin 3 → ℝ))
    have heval (i j : Fin 3) : (∫ x, f x ∂μ) i j = ∫ x, (f x) i j ∂μ :=
      (ev i j).integral_comp_comm hf |>.symm
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · apply Matrix.isHermitian_iff_isSymm.mpr
      ext i j
      simp only [Matrix.transpose_apply, heval]
      apply integral_congr_ae
      filter_upwards [hpos] with x hx
      exact congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp hx.1) i) j
    · intro w
      let q : Tensor →L[ℝ] ℝ := ∑ i : Fin 3, ∑ j : Fin 3, (w i * w j) • ev i j
      have hq (M : Tensor) : q M = star w ⬝ᵥ M.mulVec w := by
        simp only [q]
        change (∑ i : Fin 3, ∑ j : Fin 3, (w i * w j) * M i j) = _
        simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_comm, mul_left_comm]
      rw [← hq]
      have hcomm : q (∫ x, f x ∂μ) = ∫ x, q (f x) ∂μ :=
        (q.integral_comp_comm hf).symm
      rw [hcomm]
      apply integral_nonneg_of_ae
      filter_upwards [hpos] with x hx
      rw [hq]
      exact hx.dotProduct_mulVec_nonneg w
  have pointwise (x : E) (θ : ℝ) (r : E) : (bondStressIntegrand g x θ r).PosSemidef := by
    have ho : (outer r r).PosSemidef := by
      convert Matrix.posSemidef_vecMulVec_self_star (fun i => r i) using 1
      ext i j
      simp [outer, Matrix.vecMulVec]
    exact ho.smul (show 0 ≤ density g (x-θ•r) * density g (x+(1-θ)•r) / (2*‖r‖^3) by
      exact div_nonneg (mul_nonneg (hd _) (hd _)) (by positivity))
  filter_upwards [(finite_energy_representatives g F hg hH).2.1] with x hx
  apply preserve _ _ hx.1
  filter_upwards [hx.2.2] with θ hθ
  exact preserve volume _ hθ.1 (Filter.Eventually.of_forall (pointwise x θ))
private theorem alpha_unit (ω z : E) (hz : z ≠ 0) : α ω (unit z) = α ω z := by
  have hn := norm_ne_zero_iff.mpr hz
  simp [α,unit,dot,inner_smul_right,norm_smul,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),hn,div_eq_mul_inv,mul_comm]
private theorem slice_relative_speed_high : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ) (X pstar : E), BoundedPhase g F → H g < ⊤ →
    2 ≤ γ pstar → ∀ᵐ y,
      mom (g y) (fun p => ‖v p-v pstar‖) ≤ nn C *
        (nn (α (unit (v pstar)) (y-X)+(γ pstar)⁻¹) * ρ (g y) +
          halfMoment (g y) (unit (y-X)) (proj (unit (y-X)) (v pstar))) := by
  obtain ⟨C,hC,hmajor⟩ := relative_speed_halfMoment_majorant
  refine ⟨C,hC,?_⟩
  intro g F X pstar hg hH hQ
  have hgeom := P05_relativistic_direction_comparison pstar hQ
  filter_upwards [common_momentum_slices g F hg hH X] with y hy
  have hne : y-X ≠ 0 := sub_ne_zero.mpr hy.1
  have hn : ‖unit (y-X)‖ = 1 := by
    simp [unit,norm_smul,ne_of_gt (norm_pos_iff.mpr hne)]
  have ha : α (unit (v pstar)) (unit (y-X)) = α (unit (v pstar)) (y-X) :=
    alpha_unit (unit (v pstar)) (y-X) hne
  have hs := (hgeom.2.2.2.2.2 (unit (y-X)) hn).2.2
  rw [ha] at hs
  have hrad : nn (Real.sqrt (1-‖proj (unit (y-X)) (v pstar)‖^2)) * ρ (g y) ≤
      nn (α (unit (v pstar)) (y-X)+(γ pstar)⁻¹) * ρ (g y) := by
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hs) (show 0 ≤ ρ (g y) from bot_le)
  exact (hmajor (g y) F (unit (y-X)) pstar hy.2.1 hn).trans
    (mul_le_mul' le_rfl (add_le_add hrad le_rfl))

#print axioms slice_relative_speed_high

private theorem slice_sensitive_high : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ) (X pstar : E), BoundedPhase g F → H g < ⊤ → 2 ≤ γ pstar →
    ∀ᵐ y, ρ (g y)^4 * nn (d ((γ pstar)⁻¹) (unit (v pstar)) (y-X)) ≤
      nn (C*F) * e (g y)^2 * V (g y) (unit (y-X)) (proj (unit (y-X)) (v pstar)) := by
  obtain ⟨C,hC,hpacking⟩ := lemma_3_1
  refine ⟨2*C,by positivity,?_⟩
  intro g F X pstar hg hH hQ
  have hF : 0 ≤ F := (hg.nonneg 0 0).trans (hg.bound 0 0)
  filter_upwards [common_momentum_slices g F hg hH X] with y hy
  have hz : y-X ≠ 0 := sub_ne_zero.mpr hy.1
  have hn : ‖unit (y-X)‖ = 1 := by simp [unit,norm_smul,norm_ne_zero_iff.mpr hz]
  have hgeom := target_projection_geometry pstar (unit (y-X)) hn
  have hpack := (hpacking (g y) F (unit (y-X)) (proj (unit (y-X)) (v pstar))
    hy.2.1 hy.2.2 hn hgeom.1 hgeom.2).2.1
  have hdir := (P05_relativistic_direction_comparison pstar hQ).2.2.2.2.2 (unit (y-X)) hn
  have hd : d ((γ pstar)⁻¹) (unit (v pstar)) (y-X) ≤
      2*Real.sqrt (1-‖proj (unit (y-X)) (v pstar)‖^2) := by
    have he : d ((γ pstar)⁻¹) (unit (v pstar)) (unit (y-X)) =
        d ((γ pstar)⁻¹) (unit (v pstar)) (y-X) := by
      unfold d
      rw [alpha_unit _ _ hz]
    rw [he] at hdir
    linarith [hdir.1]
  calc
    _ ≤ ρ (g y)^4 * nn (2*Real.sqrt (1-‖proj (unit (y-X)) (v pstar)‖^2)) :=
      mul_le_mul_right (ENNReal.ofReal_le_ofReal hd) _
    _ = nn 2 * (ρ (g y)^4 * nn (Real.sqrt (1-‖proj (unit (y-X)) (v pstar)‖^2))) := by
      simp only [nn,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
      ring
    _ ≤ nn 2 * (nn C*nn F*e (g y)^2*V (g y) (unit (y-X)) (proj (unit (y-X)) (v pstar))) :=
      mul_le_mul_right hpack _
    _ = _ := by
      simp only [nn,ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0:ℝ)≤2) hC.le),ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
      ring
private theorem endpoint_pair_transport_test (a : E × E → ℝ≥0∞)
    (ha : AEMeasurable a ((volume : Measure E).prod volume)) (φ : E → ℝ) (hφ : Measurable φ) :
    (∫⁻ x : E, ∫⁻ θ : ℝ in Set.Icc 0 1, ∫⁻ r : E,
      a (bondEndpoints θ (x,r)) * nn (‖r‖⁻¹) * nn (φ x)) =
    ∫⁻ y₁ : E, ∫⁻ y₂ : E, a (y₁,y₂) * nn (‖y₁-y₂‖⁻¹) * (∫⁻ θ : ℝ in Set.Icc 0 1, nn (φ (segment y₁ y₂ θ))) := by
  let ν : Measure ℝ := volume.restrict (Set.Icc (0:ℝ) 1)
  let f : ℝ × (E × E) → ℝ≥0∞ := fun z =>
    a z.2 * nn (‖z.2.1-z.2.2‖⁻¹) * nn (φ (segment z.2.1 z.2.2 z.1))
  have hf : AEMeasurable f (ν.prod ((volume : Measure E).prod volume)) := by
    exact (ha.comp_snd.mul (by unfold nn; fun_prop : Measurable
      (fun z : ℝ × (E × E) => nn (‖z.2.1-z.2.2‖⁻¹))).aemeasurable).mul
      (by unfold nn segment; fun_prop : Measurable
        (fun z : ℝ × (E × E) => nn (φ (segment z.2.1 z.2.2 z.1)))).aemeasurable
  let T : E × (ℝ × E) → ℝ × (E × E) := fun z =>
    (z.2.1, bondEndpoints z.2.1 (z.1,z.2.2))
  have ht : MeasurePreserving T ((volume : Measure E).prod (ν.prod volume))
      (ν.prod ((volume : Measure E).prod volume)) := by
    have hs : MeasurePreserving (fun z : E × (ℝ × E) => (z.2.1,(z.1,z.2.2)))
        ((volume : Measure E).prod (ν.prod volume)) (ν.prod ((volume : Measure E).prod volume)) := by
      exact (measurePreserving_prodAssoc ν (volume : Measure E) (volume : Measure E)).comp
        (((Measure.measurePreserving_swap (μ := (volume : Measure E)) (ν := ν)).prod
          (MeasurePreserving.id (volume : Measure E))).comp
            (measurePreserving_prodAssoc (volume : Measure E) ν (volume : Measure E)).symm)
    have hh := (MeasurePreserving.id ν).skew_product
      (g := fun θ z => bondEndpoints θ z) (by unfold bondEndpoints; fun_prop)
      (Filter.Eventually.of_forall (fun θ => (bondEndpoints_measurePreserving θ).map_eq))
    exact hh.comp hs
  have he (x r : E) (θ : ℝ) : f (T (x,(θ,r))) =
      a (bondEndpoints θ (x,r)) * nn (‖r‖⁻¹) * nn (φ x) := by
    have hs : segment (bondEndpoints θ (x,r)).1 (bondEndpoints θ (x,r)).2 θ = x := by
      unfold segment bondEndpoints
      module
    have hd : (bondEndpoints θ (x,r)).1-(bondEndpoints θ (x,r)).2 = -r := by
      unfold bondEndpoints
      module
    simp only [f,T,hs,hd,norm_neg]
  have hcomp := hf.comp_quasiMeasurePreserving ht.quasiMeasurePreserving
  have hl : (∫⁻ x : E, ∫⁻ θ : ℝ in Set.Icc 0 1, ∫⁻ r : E,
      a (bondEndpoints θ (x,r)) * nn (‖r‖⁻¹) * nn (φ x)) =
      ∫⁻ z, f (T z) ∂((volume : Measure E).prod (ν.prod volume)) := by
    rw [lintegral_prod (fun z => f (T z)) hcomp]
    apply lintegral_congr_ae
    filter_upwards [hcomp.aestronglyMeasurable.prodMk_left] with x hx
    rw [lintegral_prod (fun z : ℝ × E => f (T (x,z))) hx.aemeasurable]
    apply lintegral_congr
    intro θ
    apply lintegral_congr
    intro r
    exact (he x r θ).symm
  rw [hl]
  have hm : AEMeasurable f (Measure.map T ((volume : Measure E).prod (ν.prod volume))) := by
    rw [ht.map_eq]
    exact hf
  rw [← lintegral_map' hm ht.measurable.aemeasurable,ht.map_eq,lintegral_prod_symm _ hf]
  have hp : Measurable (fun z : ℝ × (E × E) => nn (φ (segment z.2.1 z.2.2 z.1))) :=
    (hφ.comp (by unfold segment; fun_prop)).ennreal_ofReal
  have hinner (z : E × E) : (∫⁻ θ : ℝ, f (θ,z) ∂ν) =
      a z * nn (‖z.1-z.2‖⁻¹) * (∫⁻ θ : ℝ, nn (φ (segment z.1 z.2 θ)) ∂ν) := by
    dsimp [f]
    exact lintegral_const_mul'' _ ((hφ.comp (by unfold segment; fun_prop)).ennreal_ofReal).aemeasurable
  simp_rw [hinner]
  apply lintegral_prod
  exact (ha.mul (by unfold nn; fun_prop : Measurable (fun z : E × E => nn (‖z.1-z.2‖⁻¹))).aemeasurable).mul
    (hp.aemeasurable.lintegral_prod_left' (μ := ν))
private theorem bondEnergy_positive_nested (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) :
    ∀ᵐ x, nn (bondEnergy g x) = ∫⁻ θ : ℝ in Set.Icc 0 1, ∫⁻ r : E,
      nn (density g (x-θ•r)*density g (x+(1-θ)•r)*‖r‖⁻¹/2) := by
  let ev (i j : Fin 3) : Tensor →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj i : Tensor →L[ℝ] (Fin 3 → ℝ))
  let tr : Tensor →L[ℝ] ℝ := ∑ i : Fin 3, ev i i
  have htr (M : Tensor) : tr M = Matrix.trace M := by simp only [tr]; rfl
  have ht (x r : E) (θ : ℝ) : tr (bondStressIntegrand g x θ r) =
      density g (x-θ•r)*density g (x+(1-θ)•r)*‖r‖⁻¹/2 := by
    rw [htr,bondStressIntegrand,Matrix.trace_smul]
    have ho : Matrix.trace (outer r r) = ‖r‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [Matrix.trace,Matrix.diag,outer,pow_two]
    rw [ho]
    by_cases hr : r=0
    · simp [hr]
    · have hn : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
      have hcancel : ‖r‖ ^ 3 * ‖r‖⁻¹ ^ 3 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hn]
        norm_num
      simp only [smul_eq_mul]
      field_simp [hn]
  have hn (x r : E) (θ : ℝ) : 0 ≤ tr (bondStressIntegrand g x θ r) := by
    rw [ht]
    exact div_nonneg (mul_nonneg (mul_nonneg (integral_nonneg (hg.nonneg _))
      (integral_nonneg (hg.nonneg _))) (inv_nonneg.mpr (norm_nonneg _))) (by norm_num)
  filter_upwards [(finite_energy_representatives g F hg hH).2.1] with x hx
  have he : bondEnergy g x = ∫ θ : ℝ in Set.Icc 0 1, tr (∫ r, bondStressIntegrand g x θ r) := by
    change tr (∫ θ : ℝ in Set.Icc 0 1, ∫ r, bondStressIntegrand g x θ r) = _
    exact (tr.integral_comp_comm hx.1).symm
  have hinner : ∀ᵐ θ ∂volume.restrict (Set.Icc (0:ℝ) 1),
      tr (∫ r, bondStressIntegrand g x θ r) = ∫ r, tr (bondStressIntegrand g x θ r) := by
    filter_upwards [hx.2.2] with θ hθ
    exact (tr.integral_comp_comm hθ.1).symm
  rw [he]
  change ENNReal.ofReal (∫ θ : ℝ, tr (∫ r, bondStressIntegrand g x θ r)
      ∂volume.restrict (Set.Icc (0:ℝ) 1)) = _
  have houter_nonneg : 0 ≤ᵐ[volume.restrict (Set.Icc (0:ℝ) 1)]
      (fun θ : ℝ => tr (∫ r, bondStressIntegrand g x θ r)) := by
    filter_upwards [hinner] with θ hθ
    rw [hθ]
    exact integral_nonneg (fun r => hn x r θ)
  have houter := ofReal_integral_eq_lintegral_ofReal
    (μ := volume.restrict (Set.Icc (0:ℝ) 1)) (tr.integrable_comp hx.1) houter_nonneg
  change _ = ∫⁻ θ : ℝ in Set.Icc (0:ℝ) 1, nn (tr (∫ r, bondStressIntegrand g x θ r)) at houter
  calc
    _ = ∫⁻ θ : ℝ in Set.Icc (0:ℝ) 1, nn (tr (∫ r, bondStressIntegrand g x θ r)) := houter
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hx.2.2,hinner] with θ hθ heθ
      rw [heθ]
      change ENNReal.ofReal (∫ r, tr (bondStressIntegrand g x θ r)) = _
      have hconv := ofReal_integral_eq_lintegral_ofReal (tr.integrable_comp hθ.1)
        (Filter.Eventually.of_forall (fun r => hn x r θ))
      change _ = ∫⁻ r, nn (tr (bondStressIntegrand g x θ r)) at hconv
      calc
        _ = ∫⁻ r, nn (tr (bondStressIntegrand g x θ r)) := hconv
        _ = _ := by
          apply lintegral_congr
          intro r
          rw [ht]
#print axioms bondEnergy_positive_nested
#print axioms endpoint_pair_transport_test
#print axioms alpha_unit
#print axioms slice_sensitive_high
#print axioms stress_posSemidef
#print axioms common_momentum_slices
#print axioms target_projection_geometry
#print axioms slice_halfMoment_interpolation
#print axioms P05_relativistic_direction_comparison
#print axioms P05_relativistic_direction_low
#print axioms P05_velocity_defect_geometry
private theorem weighted_pair_cauchy (R En Q : E → ℝ≥0∞) (K : E × E → ℝ≥0∞)
    (hE : AEMeasurable En volume) (hQ : AEMeasurable Q volume)
    (hK : AEMeasurable K ((volume : Measure E).prod volume))
    (hR : ∀ y, R y = En y ^ (1/2:ℝ) * Q y ^ (1/2:ℝ)) :
    (∫⁻ z : E × E, R z.1 * R z.2 * K z ∂((volume : Measure E).prod volume))^2 ≤
      (∫⁻ y, En y)^2 *
        (∫⁻ z : E × E, Q z.1 * Q z.2 * (K z)^2 ∂((volume : Measure E).prod volume)) := by
  let μ : Measure (E × E) := (volume : Measure E).prod volume
  let f : E × E → ℝ≥0∞ := fun z => (En z.1 * En z.2)^(1/2:ℝ)
  let g : E × E → ℝ≥0∞ := fun z => (Q z.1 * Q z.2)^(1/2:ℝ) * K z
  have hf : AEMeasurable f μ := (hE.comp_fst.mul hE.comp_snd).pow_const _
  have hg : AEMeasurable g μ := ((hQ.comp_fst.mul hQ.comp_snd).pow_const _).mul hK
  have hfg (z : E × E) : f z*g z = R z.1*R z.2*K z := by
    dsimp [f,g]
    rw [hR,hR,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ)≤1/2),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ)≤1/2)]
    ring
  have hs (x : ℝ≥0∞) : (x^(1/2:ℝ))^2 = x := by
    rw [← ENNReal.rpow_two,← ENNReal.rpow_mul]
    norm_num
  have hf2 (z : E × E) : (f z)^2 = En z.1*En z.2 := hs _
  have hg2 (z : E × E) : (g z)^2 = Q z.1*Q z.2*(K z)^2 := by
    dsimp [g]
    rw [mul_pow,hs]
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
  simp only [Pi.mul_apply, ENNReal.rpow_two] at hcs
  have hh := pow_le_pow_left₀ zero_le hcs 2
  simp only [mul_pow,hs,hf2,hg2,hfg] at hh
  have heq : (∫⁻ z : E × E, En z.1*En z.2 ∂μ) = (∫⁻ y, En y)^2 := by
    rw [lintegral_prod_mul hE hE,pow_two]
  rwa [heq] at hh
private theorem kinetic_density_factorization (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) :
    ∀ᵐ y, nn (density g y) = (e (g y))^(1/2:ℝ) *
      nn (density g y^2/(e (g y)).toReal)^(1/2:ℝ) := by
  have hem : AEMeasurable (fun y => e (g y)) volume := by
    have hm : AEMeasurable (fun z : E × E => γ z.2*g z.1 z.2) volume := by
      apply AEMeasurable.mul _ hg.measurable
      unfold γ HFM.gamma HFM.bracket
      fun_prop
    simpa only [e,mom,nn,Function.uncurry] using hm.ennreal_ofReal.lintegral_prod_right'
  have hfinite : ∀ᵐ y, e (g y) < ⊤ := ae_lt_top' hem hH.ne
  have hr (y : E) : ρ (g y) ≤ e (g y) := by
    apply lintegral_mono
    intro p
    apply ENNReal.ofReal_le_ofReal
    have hgam : 1 ≤ γ p := by
      unfold γ HFM.gamma HFM.bracket
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖p‖])
    simpa using le_mul_of_one_le_left (hg.nonneg y p) hgam
  filter_upwards [hfinite,(finite_energy_representatives g F hg hH).1] with y hy hi
  have hd : 0 ≤ density g y := integral_nonneg (hg.nonneg y)
  have hbridge := density_extended_bridge g y (hg.nonneg y) hi.1
  by_cases hz : e (g y) = 0
  · have hzrho : nn (density g y) = 0 := le_antisymm (by rw [hbridge]; simpa [hz] using hr y) zero_le
    have hdz : density g y = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp hzrho) hd
    simp [hz,hdz,nn]
  · have hep : 0 < (e (g y)).toReal := ENNReal.toReal_pos hz hy.ne
    have heq : e (g y)*nn (density g y^2/(e (g y)).toReal) = nn (density g y)^2 := by
      nth_rw 1 [← ENNReal.ofReal_toReal hy.ne]
      rw [nn,nn,← ENNReal.ofReal_mul hep.le,← ENNReal.ofReal_pow hd]
      congr 1
      field_simp
    have hs (x : ℝ≥0∞) : (x^(1/2:ℝ))^2 = x := by
      rw [← ENNReal.rpow_two,← ENNReal.rpow_mul]
      norm_num
    apply ENNReal.rpow_left_injective (by norm_num : (2:ℝ) ≠ 0)
    simp only [ENNReal.rpow_two]
    rw [mul_pow,hs,hs,heq]
private theorem weighted_pair_cauchy_ae (R En Q : E → ℝ≥0∞) (K : E × E → ℝ≥0∞)
    (hE : AEMeasurable En volume) (hQ : AEMeasurable Q volume)
    (hK : AEMeasurable K ((volume : Measure E).prod volume))
    (hR : ∀ᵐ y, R y = En y ^ (1/2:ℝ) * Q y ^ (1/2:ℝ)) :
    (∫⁻ z : E × E, R z.1*R z.2*K z ∂((volume : Measure E).prod volume))^2 ≤
      (∫⁻ y, En y)^2 *
        (∫⁻ z : E × E, Q z.1*Q z.2*(K z)^2 ∂((volume : Measure E).prod volume)) := by
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E))
    (ν := (volume : Measure E))).ae hR
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E))
    (ν := (volume : Measure E))).ae hR
  have he : (∫⁻ z : E × E, R z.1*R z.2*K z ∂((volume : Measure E).prod volume)) =
      ∫⁻ z : E × E, (En z.1^(1/2:ℝ)*Q z.1^(1/2:ℝ))*
        (En z.2^(1/2:ℝ)*Q z.2^(1/2:ℝ))*K z ∂((volume : Measure E).prod volume) := by
    apply lintegral_congr_ae
    filter_upwards [h1,h2] with z hz1 hz2
    rw [hz1,hz2]
  rw [he]
  exact weighted_pair_cauchy _ En Q K hE hQ hK (fun _ => rfl)
private theorem angular_density_cauchy (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) (ω : E) :
    (∫⁻ y₁ : E, ∫⁻ y₂ : E, nn (density g y₁)*nn (density g y₂)*
      (nn (‖y₁-y₂‖⁻¹)*(∫⁻ θ : ℝ in Set.Icc 0 1,
        nn (α ω (segment y₁ y₂ θ)/‖segment y₁ y₂ θ‖))))^2 ≤
    (H g)^2 * (∫⁻ y₁ : E, ∫⁻ y₂ : E,
      nn ((density g y₁^2/(e (g y₁)).toReal)*(density g y₂^2/(e (g y₂)).toReal))*A ω y₁ y₂) := by
  let μ : Measure (E × E) := (volume : Measure E).prod volume
  let En : E → ℝ≥0∞ := fun y => e (g y)
  let Q : E → ℝ≥0∞ := fun y => nn (density g y^2/(e (g y)).toReal)
  let R : E → ℝ≥0∞ := fun y => nn (density g y)
  let K : E × E → ℝ≥0∞ := fun z => nn (‖z.1-z.2‖⁻¹)*
    (∫⁻ θ : ℝ in Set.Icc 0 1, nn (α ω (segment z.1 z.2 θ)/‖segment z.1 z.2 θ‖))
  have hd : AEMeasurable (density g) volume := by
    have h := hg.measurable.aestronglyMeasurable
    rw [Measure.volume_eq_prod] at h
    exact h.integral_prod_right'.aemeasurable
  have hem : AEMeasurable En volume := by
    have hm : AEMeasurable (fun z : E × E => γ z.2*g z.1 z.2) volume := by
      apply AEMeasurable.mul _ hg.measurable
      unfold γ HFM.gamma HFM.bracket
      fun_prop
    simpa only [En,e,mom,nn,Function.uncurry] using hm.ennreal_ofReal.lintegral_prod_right'
  have hQ : AEMeasurable Q volume := (hd.pow_const 2 |>.div hem.ennreal_toReal).ennreal_ofReal
  have hR : AEMeasurable R volume := hd.ennreal_ofReal
  have hphi : Measurable (fun z : ℝ × (E × E) =>
      nn (α ω (segment z.2.1 z.2.2 z.1)/‖segment z.2.1 z.2.2 z.1‖)) := by
    unfold nn α dot segment
    fun_prop
  have hK : AEMeasurable K μ :=
    (by unfold nn; fun_prop : Measurable (fun z : E × E => nn (‖z.1-z.2‖⁻¹))).aemeasurable.mul
      (hphi.aemeasurable.lintegral_prod_left' (μ := volume.restrict (Set.Icc (0:ℝ) 1)))
  have hcs := weighted_pair_cauchy_ae R En Q K hem hQ hK (kinetic_density_factorization g F hg hH)
  have hleft : (∫⁻ z : E × E, R z.1*R z.2*K z ∂μ) =
      ∫⁻ y₁ : E, ∫⁻ y₂ : E, R y₁*R y₂*K (y₁,y₂) :=
    lintegral_prod _ ((hR.comp_fst.mul hR.comp_snd).mul hK)
  rw [hleft] at hcs
  apply hcs.trans
  apply mul_le_mul_right
  calc
    (∫⁻ z : E × E, Q z.1*Q z.2*(K z)^2 ∂μ) ≤
        ∫⁻ z : E × E, Q z.1*Q z.2*A ω z.1 z.2 ∂μ := by
      apply lintegral_mono
      intro z
      exact mul_le_mul_right (angular_segment_jensen ω z.1 z.2) _
    _ = _ := by
      have he (z : E × E) : Q z.1*Q z.2 =
          nn ((density g z.1^2/(e (g z.1)).toReal)*(density g z.2^2/(e (g z.2)).toReal)) := by
        dsimp [Q,nn]
        rw [ENNReal.ofReal_mul (by positivity)]
      simp_rw [he]
      apply lintegral_prod
      have hp : Measurable (fun z : ℝ × (E × E) =>
          nn (|dot ω (segment z.2.1 z.2.2 z.1)|^2/‖segment z.2.1 z.2.2 z.1‖^4)) := by
        unfold nn dot segment
        fun_prop
      have hA : AEMeasurable (fun z : E × E => A ω z.1 z.2) μ :=
        (by unfold nn; fun_prop : Measurable (fun z : E × E => nn ((‖z.1-z.2‖^2)⁻¹))).aemeasurable.mul
          (hp.aemeasurable.lintegral_prod_left' (μ := volume.restrict (Set.Icc (0:ℝ) 1)))
      exact ((hQ.comp_fst.mul hQ.comp_snd).congr (Filter.Eventually.of_forall he)).mul hA
#print axioms angular_density_cauchy
#print axioms weighted_pair_cauchy_ae
#print axioms kinetic_density_factorization
#print axioms weighted_pair_cauchy
#print axioms angular_segment_jensen
#print axioms absolute_flux_endpoint_majorant
#print axioms centered_flux_endpoint_majorant
#print axioms endpoint_pair_transport
#print axioms centered_kernel_norm_bound
#print axioms centered_flux_nested_majorant
#print axioms P05_stress_matrix_majorant_high
#print axioms P05_stress_matrix_majorant_low
#print axioms P05_segment_inverse_square
#print axioms P05_relative_flux_centered_representation
#print axioms centered_current_speed
end HFM.Static

namespace HFM.Static

private theorem negative_stress_high_pointwise (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) (X pstar : E)
    (hQ : 2 ≤ γ pstar) :
    ∀ᵐ y, nn (negativeStress g X (v pstar) y) ≤
      nn (bondEnergy g y * α (unit (v pstar)) (y-X) / (2 * ‖y-X‖)) := by
  filter_upwards [stress_posSemidef g F hg hH] with y hS
  by_cases hy : y = X
  · have hz : contract (stress g X) (0 : Tensor) = 0 := by simp [contract]
    simp [negativeStress, hy, distanceHessian, bondEnergy, nn, α, unit, hz]
  · have hmat := P05_stress_matrix_majorant_high (stress g y) hS (y-X) pstar
      (sub_ne_zero.mpr hy) hQ
    have htrace : 0 ≤ Matrix.trace (stress g y) := hS.trace_nonneg
    have hα : 0 ≤ α (unit (v pstar)) (y-X) := by unfold α; positivity
    apply ENNReal.ofReal_le_ofReal
    simpa [negativeStress, bondEnergy, sub_ne_zero.mpr hy] using hmat

private theorem bondEnergy_weighted_endpoint (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) (φ : E → ℝ) (hφ : Measurable φ) :
    (∫⁻ x, nn (bondEnergy g x) * nn (φ x)) =
      ∫⁻ y₁ : E, ∫⁻ y₂ : E,
        nn (density g y₁ * density g y₂ / 2) * nn (‖y₁-y₂‖⁻¹) *
          (∫⁻ θ : ℝ in Set.Icc 0 1, nn (φ (segment y₁ y₂ θ))) := by
  let a : E × E → ℝ≥0∞ := fun z => nn (density g z.1 * density g z.2 / 2)
  have hd : AEMeasurable (density g) volume := by
    have h := hg.measurable.aestronglyMeasurable
    rw [Measure.volume_eq_prod] at h
    exact h.integral_prod_right'.aemeasurable
  have ha : AEMeasurable a ((volume : Measure E).prod volume) := by
    dsimp [a]
    exact ((hd.comp_fst.mul hd.comp_snd).div_const 2).ennreal_ofReal
  have hprod (x r : E) (θ : ℝ) :
      nn (density g (x-θ•r) * density g (x+(1-θ)•r) * ‖r‖⁻¹ / 2) =
        a (bondEndpoints θ (x,r)) * nn (‖r‖⁻¹) := by
    have h1 : 0 ≤ density g (x-θ•r) := integral_nonneg (hg.nonneg _)
    have h2 : 0 ≤ density g (x+(1-θ)•r) := integral_nonneg (hg.nonneg _)
    have heq : density g (x-θ•r) * density g (x+(1-θ)•r) * ‖r‖⁻¹ / 2 =
        (density g (x-θ•r) * density g (x+(1-θ)•r) / 2) * ‖r‖⁻¹ := by ring
    change ENNReal.ofReal _ = _
    rw [heq, ENNReal.ofReal_mul (div_nonneg (mul_nonneg h1 h2) (by norm_num))]
    rfl
  have hrep : ∀ᵐ x, nn (bondEnergy g x) =
      ∫⁻ θ : ℝ in Set.Icc 0 1, ∫⁻ r : E,
        nn (density g (x-θ•r) * density g (x+(1-θ)•r) * ‖r‖⁻¹ / 2) :=
    bondEnergy_positive_nested g F hg hH
  calc
    _ = ∫⁻ x, ∫⁻ θ : ℝ in Set.Icc 0 1, ∫⁻ r : E,
        a (bondEndpoints θ (x,r)) * nn (‖r‖⁻¹) * nn (φ x) := by
      apply lintegral_congr_ae
      filter_upwards [hrep] with x hx
      rw [hx]
      have hmove : (∫⁻ θ : ℝ in Set.Icc 0 1, ∫⁻ r : E,
          nn (density g (x-θ•r) * density g (x+(1-θ)•r) * ‖r‖⁻¹ / 2)) * nn (φ x) =
          ∫⁻ θ : ℝ in Set.Icc 0 1, ∫⁻ r : E,
            nn (density g (x-θ•r) * density g (x+(1-θ)•r) * ‖r‖⁻¹ / 2) * nn (φ x) := by
        calc
          _ = ∫⁻ θ : ℝ in Set.Icc 0 1,
              (∫⁻ r : E, nn (density g (x-θ•r) * density g (x+(1-θ)•r) * ‖r‖⁻¹ / 2)) * nn (φ x) := by
            symm
            exact lintegral_mul_const' (nn (φ x)) _ ENNReal.ofReal_ne_top
          _ = _ := by
            apply lintegral_congr
            intro θ
            symm
            exact lintegral_mul_const' (nn (φ x)) _ ENNReal.ofReal_ne_top
      rw [hmove]
      apply lintegral_congr
      intro θ
      apply lintegral_congr
      intro r
      simpa [mul_assoc] using congrArg (fun z : ℝ≥0∞ => z * nn (φ x)) (hprod x r θ)
    _ = _ := endpoint_pair_transport_test a ha φ hφ

private theorem negative_stress_high_integral_le_angular (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) (X pstar : E) (hQ : 2 ≤ γ pstar) :
    (∫⁻ y, nn (negativeStress g X (v pstar) y)) ≤
      nn (1/2:ℝ) *
        (∫⁻ y₁ : E, ∫⁻ y₂ : E, nn (density g y₁) * nn (density g y₂) *
          (nn (‖y₁-y₂‖⁻¹) * (∫⁻ θ : ℝ in Set.Icc 0 1,
            nn (α (unit (v pstar)) (segment y₁ y₂ θ-X) / ‖segment y₁ y₂ θ-X‖)))) := by
  let φ : E → ℝ := fun y => α (unit (v pstar)) (y-X) / ‖y-X‖
  have hφ : Measurable φ := by
    dsimp [φ, α, unit, dot]
    fun_prop
  have hpoint := negative_stress_high_pointwise g F hg hH X pstar hQ
  have henergy : ∀ᵐ y, 0 ≤ bondEnergy g y := by
    filter_upwards [stress_posSemidef g F hg hH] with y hy
    exact hy.trace_nonneg
  have hsplit : ∀ᵐ y,
      nn (bondEnergy g y * φ y / 2) =
        nn (bondEnergy g y) * nn (φ y) * nn (1/2:ℝ) := by
    filter_upwards [henergy] with y he
    have hα : 0 ≤ α (unit (v pstar)) (y-X) := by unfold α; positivity
    have hreal : bondEnergy g y * α (unit (v pstar)) (y-X) / (2 * ‖y-X‖) =
        bondEnergy g y * φ y / 2 := by
      by_cases hy : y = X
      · simp [φ, hy, α]
      · dsimp [φ]
        field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)]
    have hφnonneg : 0 ≤ φ y := by
      dsimp [φ]
      exact div_nonneg hα (norm_nonneg _)
    change nn (bondEnergy g y * φ y / 2) = _
    unfold nn
    rw [show bondEnergy g y * φ y / 2 = (bondEnergy g y * φ y) * (1/2) by ring,
      ENNReal.ofReal_mul (mul_nonneg he hφnonneg), ENNReal.ofReal_mul he]
  have hpair : (∫⁻ y₁ : E, ∫⁻ y₂ : E,
        nn (density g y₁ * density g y₂ / 2) * nn (‖y₁-y₂‖⁻¹) *
          (∫⁻ θ : ℝ in Set.Icc 0 1, nn (φ (segment y₁ y₂ θ)))) =
      nn (1/2:ℝ) * (∫⁻ y₁ : E, ∫⁻ y₂ : E,
        nn (density g y₁) * nn (density g y₂) *
          (nn (‖y₁-y₂‖⁻¹) *
            (∫⁻ θ : ℝ in Set.Icc 0 1, nn (φ (segment y₁ y₂ θ))))) := by
    have hfactor (y₁ y₂ : E) : nn (density g y₁ * density g y₂ / 2) =
        nn (1/2:ℝ) * nn (density g y₁) * nn (density g y₂) := by
      have h1 : 0 ≤ density g y₁ := integral_nonneg (hg.nonneg _)
      have h2 : 0 ≤ density g y₂ := integral_nonneg (hg.nonneg _)
      unfold nn
      calc
        ENNReal.ofReal (density g y₁ * density g y₂ / 2) =
            ENNReal.ofReal ((1/2:ℝ) * density g y₁ * density g y₂) := by congr 1 <;> ring
        _ = ENNReal.ofReal (1/2:ℝ) * ENNReal.ofReal (density g y₁) *
            ENNReal.ofReal (density g y₂) := by
          rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) h1),
            ENNReal.ofReal_mul (by positivity)]
    calc
      _ = ∫⁻ y₁ : E, ∫⁻ y₂ : E, nn (1/2:ℝ) *
            (nn (density g y₁) * nn (density g y₂) *
              (nn (‖y₁-y₂‖⁻¹) * (∫⁻ θ : ℝ in Set.Icc 0 1, nn (φ (segment y₁ y₂ θ))))) := by
        apply lintegral_congr
        intro y₁
        apply lintegral_congr
        intro y₂
        rw [hfactor]
        ac_rfl
      _ = _ := by
        simp_rw [lintegral_const_mul' (nn (1/2:ℝ)) _ ENNReal.ofReal_ne_top]
  calc
    _ ≤ ∫⁻ y, nn (bondEnergy g y * φ y / 2) := by
      apply lintegral_mono_ae
      filter_upwards [hpoint,henergy,hsplit] with y hp he hs
      have hreal : bondEnergy g y * α (unit (v pstar)) (y-X) / (2 * ‖y-X‖) =
          bondEnergy g y * φ y / 2 := by
        by_cases hy : y = X
        · simp [φ, hy, α]
        · dsimp [φ]
          field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)]
      have hnn : nn (bondEnergy g y * α (unit (v pstar)) (y-X) / (2 * ‖y-X‖)) =
          nn (bondEnergy g y * φ y / 2) := congrArg nn hreal
      rw [hs]
      exact hp.trans_eq (hnn.trans hs)
    _ = nn (1/2:ℝ) * (∫⁻ y, nn (bondEnergy g y) * nn (φ y)) := by
      rw [← lintegral_const_mul' (nn (1/2:ℝ)) _ ENNReal.ofReal_ne_top]
      apply lintegral_congr_ae
      filter_upwards [hsplit] with y hy
      rw [hy]
      ac_rfl
    _ ≤ _ := by
      rw [bondEnergy_weighted_endpoint g F hg hH φ hφ]
      calc
        _ = nn (1/2:ℝ) * (nn (1/2:ℝ) *
              (∫⁻ y₁ : E, ∫⁻ y₂ : E, nn (density g y₁) * nn (density g y₂) *
                (nn (‖y₁-y₂‖⁻¹) * (∫⁻ θ : ℝ in Set.Icc 0 1,
                  nn (φ (segment y₁ y₂ θ)))))) := congrArg (fun z => nn (1/2:ℝ) * z) hpair
        _ ≤ _ := by
          have hc : nn (1/2:ℝ) ≤ 1 := by
            rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
            exact ENNReal.ofReal_le_ofReal (by norm_num)
          calc
            _ ≤ nn (1/2:ℝ) * (1 *
                (∫⁻ y₁ : E, ∫⁻ y₂ : E, nn (density g y₁) * nn (density g y₂) *
                  (nn (‖y₁-y₂‖⁻¹) * (∫⁻ θ : ℝ in Set.Icc 0 1,
                    nn (φ (segment y₁ y₂ θ)))))) :=
              mul_le_mul_right (mul_le_mul_left hc _) _
            _ = _ := by simp [φ]

private theorem shifted_angular_segment_jensen (ω X y₁ y₂ : E) :
    (nn (‖y₁-y₂‖⁻¹) * (∫⁻ θ : ℝ in Set.Icc 0 1,
      nn (α ω (segment y₁ y₂ θ-X) / ‖segment y₁ y₂ θ-X‖)))^2 ≤
      A ω (y₁-X) (y₂-X) := by
  have hs (θ : ℝ) : segment (y₁-X) (y₂-X) θ = segment y₁ y₂ θ-X := by
    unfold segment
    module
  have hd : (y₁-X)-(y₂-X) = y₁-y₂ := by module
  simpa only [hs, hd] using angular_segment_jensen ω (y₁-X) (y₂-X)

private theorem shifted_angular_density_cauchy (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) (ω X : E) :
    (∫⁻ y₁ : E, ∫⁻ y₂ : E, nn (density g y₁)*nn (density g y₂)*
      (nn (‖y₁-y₂‖⁻¹)*(∫⁻ θ : ℝ in Set.Icc 0 1,
        nn (α ω (segment y₁ y₂ θ-X)/‖segment y₁ y₂ θ-X‖))))^2 ≤
    (H g)^2 * (∫⁻ y₁ : E, ∫⁻ y₂ : E,
      nn ((density g y₁^2/(e (g y₁)).toReal)*(density g y₂^2/(e (g y₂)).toReal))*
        A ω (y₁-X) (y₂-X)) := by
  let μ : Measure (E × E) := (volume : Measure E).prod volume
  let En : E → ℝ≥0∞ := fun y => e (g y)
  let Q : E → ℝ≥0∞ := fun y => nn (density g y^2/(e (g y)).toReal)
  let R : E → ℝ≥0∞ := fun y => nn (density g y)
  let K : E × E → ℝ≥0∞ := fun z => nn (‖z.1-z.2‖⁻¹)*
    (∫⁻ θ : ℝ in Set.Icc 0 1, nn (α ω (segment z.1 z.2 θ-X)/‖segment z.1 z.2 θ-X‖))
  have hd : AEMeasurable (density g) volume := by
    have h := hg.measurable.aestronglyMeasurable
    rw [Measure.volume_eq_prod] at h
    exact h.integral_prod_right'.aemeasurable
  have hem : AEMeasurable En volume := by
    have hm : AEMeasurable (fun z : E × E => γ z.2*g z.1 z.2) volume := by
      apply AEMeasurable.mul _ hg.measurable
      unfold γ HFM.gamma HFM.bracket
      fun_prop
    simpa only [En,e,mom,nn,Function.uncurry] using hm.ennreal_ofReal.lintegral_prod_right'
  have hQ : AEMeasurable Q volume := (hd.pow_const 2 |>.div hem.ennreal_toReal).ennreal_ofReal
  have hR : AEMeasurable R volume := hd.ennreal_ofReal
  have hphi : Measurable (fun z : ℝ × (E × E) =>
      nn (α ω (segment z.2.1 z.2.2 z.1-X)/‖segment z.2.1 z.2.2 z.1-X‖)) := by
    unfold nn α dot segment
    fun_prop
  have hK : AEMeasurable K μ :=
    (by unfold nn; fun_prop : Measurable (fun z : E × E => nn (‖z.1-z.2‖⁻¹))).aemeasurable.mul
      (hphi.aemeasurable.lintegral_prod_left' (μ := volume.restrict (Set.Icc (0:ℝ) 1)))
  have hcs := weighted_pair_cauchy_ae R En Q K hem hQ hK (kinetic_density_factorization g F hg hH)
  have hleft : (∫⁻ z : E × E, R z.1*R z.2*K z ∂μ) =
      ∫⁻ y₁ : E, ∫⁻ y₂ : E, R y₁*R y₂*K (y₁,y₂) :=
    lintegral_prod _ ((hR.comp_fst.mul hR.comp_snd).mul hK)
  rw [hleft] at hcs
  apply hcs.trans
  apply mul_le_mul_right
  calc
    (∫⁻ z : E × E, Q z.1*Q z.2*(K z)^2 ∂μ) ≤
        ∫⁻ z : E × E, Q z.1*Q z.2*A ω (z.1-X) (z.2-X) ∂μ := by
      apply lintegral_mono
      intro z
      exact mul_le_mul_right (shifted_angular_segment_jensen ω X z.1 z.2) _
    _ = _ := by
      have he (z : E × E) : Q z.1*Q z.2 =
          nn ((density g z.1^2/(e (g z.1)).toReal)*(density g z.2^2/(e (g z.2)).toReal)) := by
        dsimp [Q,nn]
        rw [ENNReal.ofReal_mul (by positivity)]
      simp_rw [he]
      apply lintegral_prod
      have hp : Measurable (fun z : ℝ × (E × E) =>
          nn (|dot ω (segment (z.2.1-X) (z.2.2-X) z.1)|^2/
            ‖segment (z.2.1-X) (z.2.2-X) z.1‖^4)) := by
        unfold nn dot segment
        fun_prop
      have hA : AEMeasurable (fun z : E × E => A ω (z.1-X) (z.2-X)) μ :=
        (by unfold nn; fun_prop : Measurable (fun z : E × E =>
          nn ((‖(z.1-X)-(z.2-X)‖^2)⁻¹))).aemeasurable.mul
          (hp.aemeasurable.lintegral_prod_left' (μ := volume.restrict (Set.Icc (0:ℝ) 1)))
      exact ((hQ.comp_fst.mul hQ.comp_snd).congr (Filter.Eventually.of_forall he)).mul hA

private theorem shifted_angular_lemma34 (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (ω X : E) (δ C : ℝ)
    (h34 : ∀ (ω : E) (δ : ℝ) (q : E → ℝ),
      ‖ω‖ = 1 → 0 < δ → δ ≤ 1 / 2 → AEMeasurable q volume → (∀ y, 0 ≤ q y) →
      (∫⁻ y₁, ∫⁻ y₂, nn (q y₁ * q y₂) * A ω y₁ y₂) ≤
        nn (C * Real.log (2 / δ)) * (∫⁻ y, nn (q y ^ 2 * d δ ω y / ‖y‖)) ∧
      (∫⁻ y₁, ∫⁻ y₂, nn (q y₁ * q y₂ * (α ω y₁ ^ 2 + α ω y₂ ^ 2 + δ ^ 2)) * A₀ y₁ y₂) ≤
        nn (C * Real.log (2 / δ)) * (∫⁻ y, nn (q y ^ 2 * d δ ω y / ‖y‖)))
    (hω : ‖ω‖ = 1) (hδ : 0 < δ) (hδ2 : δ ≤ 1/2) :
    (∫⁻ y₁ : E, ∫⁻ y₂ : E,
      nn ((density g y₁^2/(e (g y₁)).toReal)*(density g y₂^2/(e (g y₂)).toReal))*
        A ω (y₁-X) (y₂-X)) ≤
      nn (C * Real.log (2 / δ)) *
        (∫⁻ y : E, nn ((density g y^2/(e (g y)).toReal)^2 * d δ ω (y-X) / ‖y-X‖)) := by
  let q : E → ℝ := fun y => density g (y+X)^2/(e (g (y+X))).toReal
  have hd : AEMeasurable (density g) volume := by
    have h := hg.measurable.aestronglyMeasurable
    rw [Measure.volume_eq_prod] at h
    exact h.integral_prod_right'.aemeasurable
  have hem : AEMeasurable (fun y => e (g y)) volume := by
    have hm : AEMeasurable (fun z : E × E => γ z.2*g z.1 z.2) volume := by
      apply AEMeasurable.mul _ hg.measurable
      unfold γ HFM.gamma HFM.bracket
      fun_prop
    simpa only [e,mom,nn,Function.uncurry] using hm.ennreal_ofReal.lintegral_prod_right'
  have hq0 : AEMeasurable (fun y => density g y^2/(e (g y)).toReal) volume :=
    (hd.pow_const 2).div hem.ennreal_toReal
  have hq : AEMeasurable q volume := by
    dsimp [q]
    exact hq0.comp_quasiMeasurePreserving (measurePreserving_add_right volume X).quasiMeasurePreserving
  have hqn (y : E) : 0 ≤ q y := by dsimp [q]; positivity
  have h := (h34 ω δ q hω hδ hδ2 hq hqn).1
  have hleft : (∫⁻ y₁ : E, ∫⁻ y₂ : E,
      nn ((density g y₁^2/(e (g y₁)).toReal)*(density g y₂^2/(e (g y₂)).toReal))*
        A ω (y₁-X) (y₂-X)) =
      ∫⁻ y₁ : E, ∫⁻ y₂ : E, nn (q y₁*q y₂) * A ω y₁ y₂ := by
    calc
      _ = ∫⁻ y₁ : E, ∫⁻ y₂ : E,
          nn ((density g (y₁+X)^2/(e (g (y₁+X))).toReal)*
              (density g (y₂+X)^2/(e (g (y₂+X))).toReal))*A ω y₁ y₂ := by
        calc
          _ = ∫⁻ y₁ : E, ∫⁻ y₂ : E,
              nn ((density g (y₁+X)^2/(e (g (y₁+X))).toReal)*
                  (density g y₂^2/(e (g y₂)).toReal))*A ω y₁ (y₂-X) := by
            symm
            simpa only [add_sub_cancel_right] using
              (lintegral_add_right_eq_self (fun y₁ : E => ∫⁻ y₂ : E,
                nn ((density g y₁^2/(e (g y₁)).toReal)*
                  (density g y₂^2/(e (g y₂)).toReal))*A ω (y₁-X) (y₂-X)) X)
          _ = _ := by
            apply lintegral_congr
            intro y₁
            symm
            simpa only [add_sub_cancel_right] using
              (lintegral_add_right_eq_self (fun y₂ : E =>
                nn ((density g (y₁+X)^2/(e (g (y₁+X))).toReal)*
                  (density g y₂^2/(e (g y₂)).toReal))*A ω y₁ (y₂-X)) X)
      _ = _ := rfl
  have hright : (∫⁻ y : E, nn ((density g y^2/(e (g y)).toReal)^2 * d δ ω (y-X) / ‖y-X‖)) =
      ∫⁻ y : E, nn (q y ^ 2 * d δ ω y / ‖y‖) := by
    symm
    simpa [q] using (lintegral_add_right_eq_self
      (fun y : E => nn ((density g y^2/(e (g y)).toReal)^2 * d δ ω (y-X) / ‖y-X‖)) X)
  rw [hleft, hright]
  exact h

private theorem sensitive_quotient_high : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ) (X pstar : E), BoundedPhase g F → H g < ⊤ → 2 ≤ γ pstar →
    ∀ᵐ y, nn ((density g y^2/(e (g y)).toReal)^2 *
      d ((γ pstar)⁻¹) (unit (v pstar)) (y-X)) ≤
        nn (C*F) * V (g y) (unit (y-X)) (proj (unit (y-X)) (v pstar)) := by
  obtain ⟨C,hC,hbound⟩ := slice_sensitive_high
  refine ⟨C,hC,?_⟩
  intro g F X pstar hg hH hQ
  have hem : AEMeasurable (fun y => e (g y)) volume := by
    have hm : AEMeasurable (fun z : E × E => γ z.2*g z.1 z.2) volume := by
      apply AEMeasurable.mul _ hg.measurable
      unfold γ HFM.gamma HFM.bracket
      fun_prop
    simpa only [e,mom,nn,Function.uncurry] using hm.ennreal_ofReal.lintegral_prod_right'
  have hfinite : ∀ᵐ y, e (g y) < ⊤ := ae_lt_top' hem hH.ne
  filter_upwards [hbound g F X pstar hg hH hQ, hfinite,
    (finite_energy_representatives g F hg hH).1] with y hb he hi
  have hd : 0 ≤ density g y := integral_nonneg (hg.nonneg y)
  have hrho : nn (density g y) = ρ (g y) := density_extended_bridge g y (hg.nonneg y) hi.1
  by_cases hz : e (g y) = 0
  · simp [hz,nn]
  · have hep : 0 < (e (g y)).toReal := ENNReal.toReal_pos hz he.ne
    have hdn : 0 ≤ d ((γ pstar)⁻¹) (unit (v pstar)) (y-X) := by unfold d α; positivity
    have hq : nn ((density g y^2/(e (g y)).toReal)^2 *
        d ((γ pstar)⁻¹) (unit (v pstar)) (y-X)) =
        (ρ (g y)^4 * nn (d ((γ pstar)⁻¹) (unit (v pstar)) (y-X))) / (e (g y)^2) := by
      unfold nn at *
      rw [ENNReal.ofReal_mul (by positivity), div_pow,
        ENNReal.ofReal_div_of_pos (sq_pos_of_pos hep)]
      rw [← pow_mul, ENNReal.ofReal_pow hd, hrho,
        ENNReal.ofReal_pow hep.le, ENNReal.ofReal_toReal he.ne]
      simp only [show 2*2 = 4 by norm_num, div_eq_mul_inv]
      ac_rfl
    rw [hq]
    apply (ENNReal.div_le_iff (pow_ne_zero _ hz) (ENNReal.pow_ne_top he.ne)).2
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hb

private theorem sensitive_integral_high : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ) (X pstar : E), BoundedPhase g F → H g < ⊤ → 2 ≤ γ pstar →
      (∫⁻ y : E, nn ((density g y^2/(e (g y)).toReal)^2 *
        d ((γ pstar)⁻¹) (unit (v pstar)) (y-X) / ‖y-X‖)) ≤
          nn (C*F) * D g X (v pstar) := by
  obtain ⟨C,hC,hbound⟩ := sensitive_quotient_high
  refine ⟨C,hC,?_⟩
  intro g F X pstar hg hH hQ
  have hnn : ∀ y, 0 ≤ (density g y^2/(e (g y)).toReal)^2 *
      d ((γ pstar)⁻¹) (unit (v pstar)) (y-X) := by
    intro y
    unfold d α
    positivity
  calc
    _ = ∫⁻ y : E, nn (‖y-X‖⁻¹) * nn ((density g y^2/(e (g y)).toReal)^2 *
        d ((γ pstar)⁻¹) (unit (v pstar)) (y-X)) := by
      apply lintegral_congr
      intro y
      unfold nn
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (hnn y)]
      ac_rfl
    _ ≤ ∫⁻ y : E, nn (C*F) * (nn (‖y-X‖⁻¹) *
        V (g y) (unit (y-X)) (proj (unit (y-X)) (v pstar))) := by
      apply lintegral_mono_ae
      filter_upwards [hbound g F X pstar hg hH hQ] with y hy
      calc
        _ ≤ nn (‖y-X‖⁻¹) * (nn (C*F) *
            V (g y) (unit (y-X)) (proj (unit (y-X)) (v pstar))) := mul_le_mul_right hy _
        _ = _ := by ac_rfl
    _ = _ := by
      unfold D
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private theorem negative_stress_high_squared : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ (g : Density) (F : ℝ) (X pstar : E), BoundedPhase g F → H g < ⊤ → 2 ≤ γ pstar →
      (∫⁻ y, nn (negativeStress g X (v pstar) y))^2 ≤
        (H g)^2 * (nn (C₁ * Real.log (2 / (γ pstar)⁻¹)) *
          (nn (C₂*F) * D g X (v pstar))) := by
  obtain ⟨C₁,hC₁,h34⟩ := lemma_3_4
  obtain ⟨C₂,hC₂,hsensitive⟩ := sensitive_integral_high
  refine ⟨C₁,C₂,hC₁,hC₂,?_⟩
  intro g F X pstar hg hH hQ
  have hdir := P05_relativistic_direction_comparison pstar hQ
  have hst := negative_stress_high_integral_le_angular g F hg hH X pstar hQ
  have hc : nn (1/2:ℝ) ≤ 1 := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hst' := hst.trans (by
    simpa using (mul_le_mul_left hc
      (∫⁻ y₁ : E, ∫⁻ y₂ : E, nn (density g y₁) * nn (density g y₂) *
        (nn (‖y₁-y₂‖⁻¹) * (∫⁻ θ : ℝ in Set.Icc 0 1,
          nn (α (unit (v pstar)) (segment y₁ y₂ θ-X) / ‖segment y₁ y₂ θ-X‖))))))
  calc
    _ ≤ (∫⁻ y₁ : E, ∫⁻ y₂ : E, nn (density g y₁) * nn (density g y₂) *
        (nn (‖y₁-y₂‖⁻¹) * (∫⁻ θ : ℝ in Set.Icc 0 1,
          nn (α (unit (v pstar)) (segment y₁ y₂ θ-X) / ‖segment y₁ y₂ θ-X‖))))^2 :=
      pow_le_pow_left₀ zero_le hst' 2
    _ ≤ (H g)^2 * (∫⁻ y₁ : E, ∫⁻ y₂ : E,
        nn ((density g y₁^2/(e (g y₁)).toReal)*(density g y₂^2/(e (g y₂)).toReal))*
          A (unit (v pstar)) (y₁-X) (y₂-X)) :=
      shifted_angular_density_cauchy g F hg hH _ X
    _ ≤ _ := mul_le_mul_right
      ((shifted_angular_lemma34 g F hg _ X _ C₁ h34 hdir.1 hdir.2.1 hdir.2.2.1).trans
        (mul_le_mul_right (hsensitive g F X pstar hg hH hQ) _)) _

private theorem slice_sensitive_low : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ) (X pstar : E), BoundedPhase g F → H g < ⊤ → γ pstar < 2 →
    ∀ᵐ y, ρ (g y)^4 ≤ nn (C*F) * e (g y)^2 *
      V (g y) (unit (y-X)) (proj (unit (y-X)) (v pstar)) := by
  obtain ⟨C,hC,hpacking⟩ := lemma_3_1
  refine ⟨2*C, by positivity, ?_⟩
  intro g F X pstar hg hH hQ
  have hF : 0 ≤ F := (hg.nonneg 0 0).trans (hg.bound 0 0)
  filter_upwards [common_momentum_slices g F hg hH X] with y hy
  have hn : ‖unit (y-X)‖ = 1 := by
    simp [unit,norm_smul,ne_of_gt (norm_pos_iff.mpr (sub_ne_zero.mpr hy.1))]
  have hgeom := target_projection_geometry pstar (unit (y-X)) hn
  have hp := (hpacking (g y) F (unit (y-X)) (proj (unit (y-X)) (v pstar))
    hy.2.1 hy.2.2 hn hgeom.1 hgeom.2).2.1
  have hγ : 1 ≤ γ pstar := by
    unfold γ HFM.gamma HFM.bracket
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖pstar‖])
  have hlower := P05_relativistic_direction_low pstar (unit (y-X)) hγ hQ hn
  have hhalf : nn (1/2:ℝ) ≤ nn (Real.sqrt (1-‖proj (unit (y-X)) (v pstar)‖^2)) :=
    ENNReal.ofReal_le_ofReal hlower
  have htwo : nn 2 * nn (1/2:ℝ) = 1 := by
    unfold nn
    rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
    norm_num [nn]
  calc
    _ = nn 2 * (ρ (g y)^4 * nn (1/2:ℝ)) := by rw [← mul_assoc, mul_comm (nn 2), mul_assoc, htwo, mul_one]
    _ ≤ nn 2 * (ρ (g y)^4 * nn (Real.sqrt (1-‖proj (unit (y-X)) (v pstar)‖^2))) :=
      mul_le_mul_right (mul_le_mul_right hhalf _) _
    _ ≤ nn 2 * (nn C * nn F * e (g y)^2 * V (g y) (unit (y-X))
        (proj (unit (y-X)) (v pstar))) := mul_le_mul_right hp _
    _ = _ := by
      simp only [nn, ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0:ℝ)≤2) hC.le),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
      ring

private theorem sensitive_quotient_low : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ) (X pstar : E), BoundedPhase g F → H g < ⊤ → γ pstar < 2 →
    ∀ᵐ y, nn ((density g y^2/(e (g y)).toReal)^2) ≤
        nn (C*F) * V (g y) (unit (y-X)) (proj (unit (y-X)) (v pstar)) := by
  obtain ⟨C,hC,hbound⟩ := slice_sensitive_low
  refine ⟨C,hC,?_⟩
  intro g F X pstar hg hH hQ
  have hem : AEMeasurable (fun y => e (g y)) volume := by
    have hm : AEMeasurable (fun z : E × E => γ z.2*g z.1 z.2) volume := by
      apply AEMeasurable.mul _ hg.measurable
      unfold γ HFM.gamma HFM.bracket
      fun_prop
    simpa only [e,mom,nn,Function.uncurry] using hm.ennreal_ofReal.lintegral_prod_right'
  have hfinite : ∀ᵐ y, e (g y) < ⊤ := ae_lt_top' hem hH.ne
  filter_upwards [hbound g F X pstar hg hH hQ, hfinite,
    (finite_energy_representatives g F hg hH).1] with y hb he hi
  have hd : 0 ≤ density g y := integral_nonneg (hg.nonneg y)
  have hrho : nn (density g y) = ρ (g y) := density_extended_bridge g y (hg.nonneg y) hi.1
  by_cases hz : e (g y) = 0
  · simp [hz,nn]
  · have hep : 0 < (e (g y)).toReal := ENNReal.toReal_pos hz he.ne
    have hq : nn ((density g y^2/(e (g y)).toReal)^2) =
        ρ (g y)^4 / (e (g y)^2) := by
      unfold nn at *
      rw [div_pow, ENNReal.ofReal_div_of_pos (sq_pos_of_pos hep)]
      rw [← pow_mul, ENNReal.ofReal_pow hd, hrho,
        ENNReal.ofReal_pow hep.le, ENNReal.ofReal_toReal he.ne]
    rw [hq]
    apply (ENNReal.div_le_iff (pow_ne_zero _ hz) (ENNReal.pow_ne_top he.ne)).2
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hb

private theorem sensitive_integral_low : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ) (X pstar : E), BoundedPhase g F → H g < ⊤ → γ pstar < 2 →
      (∫⁻ y : E, nn ((density g y^2/(e (g y)).toReal)^2 / ‖y-X‖)) ≤
        nn (C*F) * D g X (v pstar) := by
  obtain ⟨C,hC,hbound⟩ := sensitive_quotient_low
  refine ⟨C,hC,?_⟩
  intro g F X pstar hg hH hQ
  calc
    _ = ∫⁻ y : E, nn (‖y-X‖⁻¹) * nn ((density g y^2/(e (g y)).toReal)^2) := by
      apply lintegral_congr
      intro y
      unfold nn
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _)]
      ac_rfl
    _ ≤ ∫⁻ y : E, nn (C*F) * (nn (‖y-X‖⁻¹) *
        V (g y) (unit (y-X)) (proj (unit (y-X)) (v pstar))) := by
      apply lintegral_mono_ae
      filter_upwards [hbound g F X pstar hg hH hQ] with y hy
      calc
        _ ≤ nn (‖y-X‖⁻¹) * (nn (C*F) *
            V (g y) (unit (y-X)) (proj (unit (y-X)) (v pstar))) := mul_le_mul_right hy _
        _ = _ := by ac_rfl
    _ = _ := by
      unfold D
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private theorem shifted_pair_density_cauchy (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) (X : E) :
    (∫⁻ y₁ : E, ∫⁻ y₂ : E, nn (density g y₁)*nn (density g y₂)*
      B₀ (y₁-X) (y₂-X))^2 ≤
    (H g)^2 * (∫⁻ y₁ : E, ∫⁻ y₂ : E,
      nn ((density g y₁^2/(e (g y₁)).toReal)*(density g y₂^2/(e (g y₂)).toReal))*
        A₀ (y₁-X) (y₂-X)) := by
  let μ : Measure (E × E) := (volume : Measure E).prod volume
  let En : E → ℝ≥0∞ := fun y => e (g y)
  let Q : E → ℝ≥0∞ := fun y => nn (density g y^2/(e (g y)).toReal)
  let R : E → ℝ≥0∞ := fun y => nn (density g y)
  let K : E × E → ℝ≥0∞ := fun z => B₀ (z.1-X) (z.2-X)
  have hd : AEMeasurable (density g) volume := by
    have h := hg.measurable.aestronglyMeasurable
    rw [Measure.volume_eq_prod] at h
    exact h.integral_prod_right'.aemeasurable
  have hem : AEMeasurable En volume := by
    have hm : AEMeasurable (fun z : E × E => γ z.2*g z.1 z.2) volume := by
      apply AEMeasurable.mul _ hg.measurable
      unfold γ HFM.gamma HFM.bracket
      fun_prop
    simpa only [En,e,mom,nn,Function.uncurry] using hm.ennreal_ofReal.lintegral_prod_right'
  have hQ : AEMeasurable Q volume := (hd.pow_const 2 |>.div hem.ennreal_toReal).ennreal_ofReal
  have hR : AEMeasurable R volume := hd.ennreal_ofReal
  have hK : AEMeasurable K μ := by unfold K B₀ nn segment; fun_prop
  have hcs := weighted_pair_cauchy_ae R En Q K hem hQ hK (kinetic_density_factorization g F hg hH)
  have hleft : (∫⁻ z : E × E, R z.1*R z.2*K z ∂μ) =
      ∫⁻ y₁ : E, ∫⁻ y₂ : E, R y₁*R y₂*K (y₁,y₂) :=
    lintegral_prod _ ((hR.comp_fst.mul hR.comp_snd).mul hK)
  rw [hleft] at hcs
  apply hcs.trans
  apply mul_le_mul_right
  calc
    (∫⁻ z : E × E, Q z.1*Q z.2*(K z)^2 ∂μ) ≤
        ∫⁻ z : E × E, Q z.1*Q z.2*A₀ (z.1-X) (z.2-X) ∂μ := by
      apply lintegral_mono
      intro z
      exact mul_le_mul_right (P05_segment_inverse_square (z.1-X) (z.2-X)) _
    _ = _ := by
      have he (z : E × E) : Q z.1*Q z.2 =
          nn ((density g z.1^2/(e (g z.1)).toReal)*(density g z.2^2/(e (g z.2)).toReal)) := by
        dsimp [Q,nn]
        rw [ENNReal.ofReal_mul (by positivity)]
      simp_rw [he]
      apply lintegral_prod
      have hA : AEMeasurable (fun z : E × E => A₀ (z.1-X) (z.2-X)) μ := by
        unfold A₀ nn segment
        fun_prop
      exact ((hQ.comp_fst.mul hQ.comp_snd).congr (Filter.Eventually.of_forall he)).mul hA

private theorem fixed_angular_weight_bound (ω y : E) (hω : ‖ω‖ = 1) :
    d (1/2) ω y ≤ 3/2 := by
  have ha : α ω y ≤ 1 := by
    by_cases hy : ‖y‖ = 0
    · simp [α, hy]
    · have hp : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy)
      apply (div_le_iff₀ hp).2
      simpa [dot, hω] using abs_real_inner_le_norm ω y
  have han : 0 ≤ α ω y := by unfold α; positivity
  unfold d
  apply (Real.sqrt_le_iff).2
  constructor
  · norm_num
  · nlinarith

private theorem shifted_angular_lemma34_second (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (ω X : E) (δ C : ℝ)
    (h34 : ∀ (ω : E) (δ : ℝ) (q : E → ℝ),
      ‖ω‖ = 1 → 0 < δ → δ ≤ 1 / 2 → AEMeasurable q volume → (∀ y, 0 ≤ q y) →
      (∫⁻ y₁, ∫⁻ y₂, nn (q y₁ * q y₂) * A ω y₁ y₂) ≤
        nn (C * Real.log (2 / δ)) * (∫⁻ y, nn (q y ^ 2 * d δ ω y / ‖y‖)) ∧
      (∫⁻ y₁, ∫⁻ y₂, nn (q y₁ * q y₂ * (α ω y₁ ^ 2 + α ω y₂ ^ 2 + δ ^ 2)) * A₀ y₁ y₂) ≤
        nn (C * Real.log (2 / δ)) * (∫⁻ y, nn (q y ^ 2 * d δ ω y / ‖y‖)))
    (hω : ‖ω‖ = 1) (hδ : 0 < δ) (hδ2 : δ ≤ 1/2) :
    (∫⁻ y₁ : E, ∫⁻ y₂ : E,
      nn ((density g y₁^2/(e (g y₁)).toReal)*(density g y₂^2/(e (g y₂)).toReal) *
        (α ω (y₁-X)^2 + α ω (y₂-X)^2 + δ^2)) * A₀ (y₁-X) (y₂-X)) ≤
      nn (C * Real.log (2 / δ)) *
        (∫⁻ y : E, nn ((density g y^2/(e (g y)).toReal)^2 * d δ ω (y-X) / ‖y-X‖)) := by
  let q : E → ℝ := fun y => density g (y+X)^2/(e (g (y+X))).toReal
  have hd : AEMeasurable (density g) volume := by
    have h := hg.measurable.aestronglyMeasurable
    rw [Measure.volume_eq_prod] at h
    exact h.integral_prod_right'.aemeasurable
  have hem : AEMeasurable (fun y => e (g y)) volume := by
    have hm : AEMeasurable (fun z : E × E => γ z.2*g z.1 z.2) volume := by
      apply AEMeasurable.mul _ hg.measurable
      unfold γ HFM.gamma HFM.bracket
      fun_prop
    simpa only [e,mom,nn,Function.uncurry] using hm.ennreal_ofReal.lintegral_prod_right'
  have hq0 : AEMeasurable (fun y => density g y^2/(e (g y)).toReal) volume :=
    (hd.pow_const 2).div hem.ennreal_toReal
  have hq : AEMeasurable q volume := by
    dsimp [q]
    exact hq0.comp_quasiMeasurePreserving (measurePreserving_add_right volume X).quasiMeasurePreserving
  have hqn (y : E) : 0 ≤ q y := by dsimp [q]; positivity
  have h := (h34 ω δ q hω hδ hδ2 hq hqn).2
  have hleft : (∫⁻ y₁ : E, ∫⁻ y₂ : E,
      nn ((density g y₁^2/(e (g y₁)).toReal)*(density g y₂^2/(e (g y₂)).toReal) *
        (α ω (y₁-X)^2 + α ω (y₂-X)^2 + δ^2))*A₀ (y₁-X) (y₂-X)) =
      ∫⁻ y₁ : E, ∫⁻ y₂ : E, nn (q y₁*q y₂*(α ω y₁^2+α ω y₂^2+δ^2))*A₀ y₁ y₂ := by
    calc
      _ = ∫⁻ y₁ : E, ∫⁻ y₂ : E,
          nn ((density g (y₁+X)^2/(e (g (y₁+X))).toReal)*
              (density g y₂^2/(e (g y₂)).toReal)*(α ω y₁^2+α ω (y₂-X)^2+δ^2))*A₀ y₁ (y₂-X) := by
        symm
        simpa only [add_sub_cancel_right] using
          (lintegral_add_right_eq_self (fun y₁ : E => ∫⁻ y₂ : E,
            nn ((density g y₁^2/(e (g y₁)).toReal)*(density g y₂^2/(e (g y₂)).toReal)*
              (α ω (y₁-X)^2+α ω (y₂-X)^2+δ^2))*A₀ (y₁-X) (y₂-X)) X)
      _ = _ := by
        apply lintegral_congr
        intro y₁
        symm
        simpa only [q, add_sub_cancel_right] using
          (lintegral_add_right_eq_self (fun y₂ : E =>
            nn ((density g (y₁+X)^2/(e (g (y₁+X))).toReal)*
              (density g y₂^2/(e (g y₂)).toReal)*(α ω y₁^2+α ω (y₂-X)^2+δ^2))*A₀ y₁ (y₂-X)) X)
  have hright : (∫⁻ y : E, nn ((density g y^2/(e (g y)).toReal)^2 * d δ ω (y-X) / ‖y-X‖)) =
      ∫⁻ y : E, nn (q y ^ 2 * d δ ω y / ‖y‖) := by
    symm
    simpa [q] using (lintegral_add_right_eq_self
      (fun y : E => nn ((density g y^2/(e (g y)).toReal)^2 * d δ ω (y-X) / ‖y-X‖)) X)
  rw [hleft, hright]
  exact h

private theorem low_angular_factor (ω y₁ y₂ : E) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    nn (a*b) ≤ nn 4 * nn (a*b*(α ω y₁^2 + α ω y₂^2 + (1/2:ℝ)^2)) := by
  have h : a*b ≤ 4*(a*b*(α ω y₁^2+α ω y₂^2+(1/2:ℝ)^2)) := by
    have hab : 0 ≤ a*b := mul_nonneg ha hb
    have hw : (1/4:ℝ) ≤ α ω y₁^2+α ω y₂^2+(1/2:ℝ)^2 := by nlinarith [sq_nonneg (α ω y₁), sq_nonneg (α ω y₂)]
    nlinarith [mul_nonneg hab (sub_nonneg.mpr hw)]
  calc
    nn (a*b) ≤ nn (4*(a*b*(α ω y₁^2+α ω y₂^2+(1/2:ℝ)^2))) := ENNReal.ofReal_le_ofReal h
    _ = _ := by rw [nn, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]; rfl

private theorem sensitive_integral_low_weighted : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ) (X pstar ω : E), ‖ω‖ = 1 →
      BoundedPhase g F → H g < ⊤ → γ pstar < 2 →
      (∫⁻ y : E, nn ((density g y^2/(e (g y)).toReal)^2 * d (1/2) ω (y-X) / ‖y-X‖)) ≤
        nn (C*F) * D g X (v pstar) := by
  obtain ⟨C,hC,hbound⟩ := sensitive_integral_low
  refine ⟨(3/2)*C, by positivity, ?_⟩
  intro g F X pstar ω hω hg hH hQ
  have hF : 0 ≤ F := (hg.nonneg 0 0).trans (hg.bound 0 0)
  calc
    _ ≤ ∫⁻ y : E, nn (3/2:ℝ) * nn ((density g y^2/(e (g y)).toReal)^2 / ‖y-X‖) := by
      apply lintegral_mono
      intro y
      have hq : 0 ≤ (density g y^2/(e (g y)).toReal)^2 / ‖y-X‖ := by positivity
      have hr : (density g y^2/(e (g y)).toReal)^2 * d (1/2) ω (y-X) / ‖y-X‖ ≤
          (3/2) * ((density g y^2/(e (g y)).toReal)^2 / ‖y-X‖) := by
        have hd := fixed_angular_weight_bound ω (y-X) hω
        have hden : 0 ≤ ‖y-X‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
        let A := (density g y^2/(e (g y)).toReal)^2
        have hA : 0 ≤ A := sq_nonneg _
        calc
          A * d (1/2) ω (y-X) / ‖y-X‖ = A * (d (1/2) ω (y-X) * ‖y-X‖⁻¹) := by ring
          _ ≤ A * ((3/2) * ‖y-X‖⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hden) hA
          _ = (3/2) * (A / ‖y-X‖) := by ring
      calc
        _ ≤ nn ((3/2:ℝ) * ((density g y^2/(e (g y)).toReal)^2 / ‖y-X‖)) := ENNReal.ofReal_le_ofReal hr
        _ = _ := by
          change ENNReal.ofReal ((3/2:ℝ) * ((density g y^2/(e (g y)).toReal)^2 / ‖y-X‖)) = _
          exact ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3/2)
    _ = nn (3/2:ℝ) * (∫⁻ y : E, nn ((density g y^2/(e (g y)).toReal)^2 / ‖y-X‖)) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ nn (3/2:ℝ) * (nn (C*F) * D g X (v pstar)) :=
      mul_le_mul' le_rfl (hbound g F X pstar hg hH hQ)
    _ = _ := by
      change ENNReal.ofReal (3/2:ℝ) * (ENNReal.ofReal (C*F) * D g X (v pstar)) = _
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3/2)]
      congr 2
      ring

private theorem low_pair_squared : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ (g : Density) (F : ℝ) (X pstar ω : E), ‖ω‖ = 1 →
      BoundedPhase g F → H g < ⊤ → γ pstar < 2 →
      (∫⁻ y₁ : E, ∫⁻ y₂ : E, nn (density g y₁)*nn (density g y₂)*
        B₀ (y₁-X) (y₂-X))^2 ≤
      (H g)^2 * (nn 4 * (nn (C₁ * Real.log (2/(1/2:ℝ))) *
        (nn (C₂*F) * D g X (v pstar)))) := by
  obtain ⟨C₁,hC₁,h34⟩ := lemma_3_4
  obtain ⟨C₂,hC₂,hsensitive⟩ := sensitive_integral_low_weighted
  refine ⟨C₁,C₂,hC₁,hC₂,?_⟩
  intro g F X pstar ω hω hg hH hQ
  have hfac : (∫⁻ y₁ : E, ∫⁻ y₂ : E,
      nn ((density g y₁^2/(e (g y₁)).toReal)*(density g y₂^2/(e (g y₂)).toReal))*
        A₀ (y₁-X) (y₂-X)) ≤
      nn 4 * (∫⁻ y₁ : E, ∫⁻ y₂ : E,
      nn ((density g y₁^2/(e (g y₁)).toReal)*(density g y₂^2/(e (g y₂)).toReal) *
        (α ω (y₁-X)^2 + α ω (y₂-X)^2 + (1/2:ℝ)^2))*A₀ (y₁-X) (y₂-X)) := by
    calc
      _ ≤ ∫⁻ y₁ : E, ∫⁻ y₂ : E, nn 4 *
          (nn ((density g y₁^2/(e (g y₁)).toReal)*(density g y₂^2/(e (g y₂)).toReal) *
          (α ω (y₁-X)^2 + α ω (y₂-X)^2 + (1/2:ℝ)^2))*A₀ (y₁-X) (y₂-X)) := by
        apply lintegral_mono
        intro y₁
        apply lintegral_mono
        intro y₂
        simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_right
          (low_angular_factor ω (y₁-X) (y₂-X)
            (density g y₁^2/(e (g y₁)).toReal)
            (density g y₂^2/(e (g y₂)).toReal) (by positivity) (by positivity))
          (A₀ (y₁-X) (y₂-X))
      _ = _ := by
        calc
          _ = ∫⁻ y₁ : E, nn 4 * (∫⁻ y₂ : E,
              nn ((density g y₁^2/(e (g y₁)).toReal)*(density g y₂^2/(e (g y₂)).toReal) *
                (α ω (y₁-X)^2+α ω (y₂-X)^2+(1/2:ℝ)^2))*A₀ (y₁-X) (y₂-X)) := by
            apply lintegral_congr
            intro y₁
            exact lintegral_const_mul' (nn 4) _ ENNReal.ofReal_ne_top
          _ = _ := lintegral_const_mul' (nn 4) _ ENNReal.ofReal_ne_top
  calc
    _ ≤ (H g)^2 * (∫⁻ y₁ : E, ∫⁻ y₂ : E,
      nn ((density g y₁^2/(e (g y₁)).toReal)*(density g y₂^2/(e (g y₂)).toReal))*
        A₀ (y₁-X) (y₂-X)) := shifted_pair_density_cauchy g F hg hH X
    _ ≤ (H g)^2 * (nn 4 * (nn (C₁ * Real.log (2/(1/2:ℝ))) *
      (∫⁻ y : E, nn ((density g y^2/(e (g y)).toReal)^2 * d (1/2) ω (y-X) / ‖y-X‖)))) := by
      apply mul_le_mul_right
      exact hfac.trans (mul_le_mul_right
        (shifted_angular_lemma34_second g F hg ω X (1/2) C₁ h34 hω
          (by norm_num) (by norm_num)) (nn 4))
    _ ≤ _ := mul_le_mul_right (mul_le_mul_right
      (mul_le_mul_right (hsensitive g F X pstar ω hω hg hH hQ) _) _) _

#print axioms sensitive_integral_low_weighted
#print axioms low_pair_squared
#print axioms low_angular_factor
#print axioms low_angular_factor
#print axioms shifted_angular_lemma34_second
#print axioms fixed_angular_weight_bound
#print axioms shifted_pair_density_cauchy
#print axioms sensitive_integral_low
#print axioms sensitive_quotient_low
#print axioms slice_sensitive_low
#print axioms negative_stress_high_squared
#print axioms sensitive_integral_high
#print axioms sensitive_quotient_high
#print axioms shifted_angular_lemma34
#print axioms shifted_angular_density_cauchy
#print axioms shifted_angular_segment_jensen
#print axioms negative_stress_high_pointwise
#print axioms bondEnergy_weighted_endpoint
#print axioms negative_stress_high_integral_le_angular
private theorem density_mixed_interpolation (r f x y a b : ℝ≥0∞)
    (hfour : r^4 ≤ a*f*x^(9/4:ℝ)*y^(3/4:ℝ))
    (hkin : r^4 ≤ b*f*x^3) :
    r ≤ a^(1/12:ℝ)*b^(1/6:ℝ)*f^(1/4:ℝ)*x^(11/16:ℝ)*y^(1/16:ℝ) := by
  have h₁ := ENNReal.rpow_le_rpow hfour (by norm_num : (0:ℝ) ≤ 1/12)
  have h₂ := ENNReal.rpow_le_rpow hkin (by norm_num : (0:ℝ) ≤ 1/6)
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/12),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at h₁
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/6),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at h₂
  norm_num at h₁ h₂
  have h := mul_le_mul' h₁ h₂
  calc
    r = r^(1/3:ℝ)*r^(2/3:ℝ) := by
      rw [← ENNReal.rpow_add_of_nonneg (1/3:ℝ) (2/3:ℝ) (by norm_num) (by norm_num)]
      norm_num
    _ ≤ (a^(1/12:ℝ)*f^(1/12:ℝ)*x^(3/16:ℝ)*y^(1/16:ℝ))*
        (b^(1/6:ℝ)*f^(1/6:ℝ)*x^(1/2:ℝ)) := h
    _ = a^(1/12:ℝ)*b^(1/6:ℝ)*(f^(1/12:ℝ)*f^(1/6:ℝ))*
        (x^(3/16:ℝ)*x^(1/2:ℝ))*y^(1/16:ℝ) := by ac_rfl
    _ = _ := by
      rw [← ENNReal.rpow_add_of_nonneg (1/12:ℝ) (1/6:ℝ) (by norm_num) (by norm_num),
        ← ENNReal.rpow_add_of_nonneg (3/16:ℝ) (1/2:ℝ) (by norm_num) (by norm_num)]
      norm_num

#print axioms density_mixed_interpolation

private theorem weighted_moment_holder (f g : E → ℝ≥0∞)
    (hf : AEMeasurable f volume) (hg : AEMeasurable g volume)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=3/4) :
    (∫⁻ y, (f y^a*g y^b)^(4/3:ℝ))^(3/4:ℝ) ≤
      (∫⁻ y, f y)^a*(∫⁻ y, g y)^b := by
  classical
  let F : Fin 2 → E → ℝ≥0∞ := ![f,g]
  let w : Fin 2 → ℝ := ![a*(4/3),b*(4/3)]
  have hF (i : Fin 2) (_ : i ∈ Finset.univ) : AEMeasurable (F i) volume := by
    fin_cases i
    · exact hf
    · exact hg
  have hw : ∑ i ∈ (Finset.univ : Finset (Fin 2)), w i = 1 := by
    rw [Fin.sum_univ_two]
    dsimp [w]
    linarith
  have hwpos (i : Fin 2) (_ : i ∈ Finset.univ) : 0 ≤ w i := by
    fin_cases i <;> simp [w] <;> positivity
  have h := ENNReal.lintegral_prod_norm_pow_le (μ := (volume : Measure E))
    Finset.univ hF hw hwpos
  have hpow := ENNReal.rpow_le_rpow h (by norm_num : (0:ℝ) ≤ 3/4)
  have hid (y : E) : (f y^a*g y^b)^(4/3:ℝ) =
      ∏ i ∈ (Finset.univ : Finset (Fin 2)), F i y ^ w i := by
    simp only [Fin.prod_univ_two]
    dsimp [F,w]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4/3),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  simp only [← hid, Fin.prod_univ_two] at hpow
  dsimp [F,w] at hpow
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3/4),
    ← ENNReal.rpow_mul, show a*(4/3)*(3/4)=a by ring,
    show b*(4/3)*(3/4)=b by ring] using hpow

#print axioms weighted_moment_holder

private theorem angular_endpoint_kernel_squared (ω y₁ y₂ : E) (δ : ℝ) (hδ : 0 ≤ δ) :
    (nn (α ω y₁+δ)*B₀ y₁ y₂)^2 ≤
      nn 2 * nn (α ω y₁^2+α ω y₂^2+δ^2)*A₀ y₁ y₂ := by
  have ha : 0 ≤ α ω y₁ := by unfold α; positivity
  have hgeom : (α ω y₁+δ)^2 ≤ 2*(α ω y₁^2+α ω y₂^2+δ^2) := by
    nlinarith [sq_nonneg (α ω y₁-δ),sq_nonneg (α ω y₂)]
  have hfactor : nn ((α ω y₁+δ)^2) ≤ nn 2 * nn (α ω y₁^2+α ω y₂^2+δ^2) := by
    calc
      _ ≤ nn (2*(α ω y₁^2+α ω y₂^2+δ^2)) := ENNReal.ofReal_le_ofReal hgeom
      _ = _ := by unfold nn; rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
  rw [mul_pow]
  have hpow : nn (α ω y₁+δ)^2 = nn ((α ω y₁+δ)^2) := by
    unfold nn
    rw [ENNReal.ofReal_pow (add_nonneg ha hδ)]
  rw [hpow]
  exact mul_le_mul' hfactor (P05_segment_inverse_square y₁ y₂)

#print axioms angular_endpoint_kernel_squared

private theorem high_flux_angular_pair_squared (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) (ω X : E) (δ : ℝ) (hδ : 0 ≤ δ) :
    (∫⁻ y₁ : E, ∫⁻ y₂ : E, nn (density g y₁)*nn (density g y₂)*
      (nn (α ω (y₁-X)+δ) * B₀ (y₁-X) (y₂-X)))^2 ≤
    (H g)^2 * (nn 2 * (∫⁻ y₁ : E, ∫⁻ y₂ : E,
      nn ((density g y₁^2/(e (g y₁)).toReal)*(density g y₂^2/(e (g y₂)).toReal) *
          (α ω (y₁-X)^2+α ω (y₂-X)^2+δ^2))*A₀ (y₁-X) (y₂-X))) := by
  let μ : Measure (E × E) := (volume : Measure E).prod volume
  let En : E → ℝ≥0∞ := fun y => e (g y)
  let Q : E → ℝ≥0∞ := fun y => nn (density g y^2/(e (g y)).toReal)
  let R : E → ℝ≥0∞ := fun y => nn (density g y)
  let K : E × E → ℝ≥0∞ := fun z => nn (α ω (z.1-X)+δ)*B₀ (z.1-X) (z.2-X)
  have hd : AEMeasurable (density g) volume := by
    have h := hg.measurable.aestronglyMeasurable
    rw [Measure.volume_eq_prod] at h
    exact h.integral_prod_right'.aemeasurable
  have hem : AEMeasurable En volume := by
    have hm : AEMeasurable (fun z : E × E => γ z.2*g z.1 z.2) volume := by
      apply AEMeasurable.mul _ hg.measurable
      unfold γ HFM.gamma HFM.bracket
      fun_prop
    simpa only [En,e,mom,nn,Function.uncurry] using hm.ennreal_ofReal.lintegral_prod_right'
  have hQ : AEMeasurable Q volume := (hd.pow_const 2 |>.div hem.ennreal_toReal).ennreal_ofReal
  have hR : AEMeasurable R volume := hd.ennreal_ofReal
  have hK : AEMeasurable K μ := by unfold K B₀ nn segment α dot; fun_prop
  have hcs := weighted_pair_cauchy_ae R En Q K hem hQ hK (kinetic_density_factorization g F hg hH)
  have hleft : (∫⁻ z : E × E, R z.1*R z.2*K z ∂μ) =
      ∫⁻ y₁ : E, ∫⁻ y₂ : E, R y₁*R y₂*K (y₁,y₂) :=
    lintegral_prod _ ((hR.comp_fst.mul hR.comp_snd).mul hK)
  rw [hleft] at hcs
  apply hcs.trans
  apply mul_le_mul_right
  let W : E × E → ℝ≥0∞ := fun z => nn (α ω (z.1-X)^2+α ω (z.2-X)^2+δ^2)
  let Aker : E × E → ℝ≥0∞ := fun z => A₀ (z.1-X) (z.2-X)
  have hW : AEMeasurable W μ := by unfold W nn α dot; fun_prop
  have hA : AEMeasurable Aker μ := by unfold Aker A₀ nn segment; fun_prop
  have he (z : E × E) : Q z.1*Q z.2*W z =
      nn ((density g z.1^2/(e (g z.1)).toReal)*
        (density g z.2^2/(e (g z.2)).toReal) *
          (α ω (z.1-X)^2+α ω (z.2-X)^2+δ^2)) := by
    dsimp [Q,W,nn]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  calc
    (∫⁻ z : E × E, Q z.1*Q z.2*(K z)^2 ∂μ) ≤
        ∫⁻ z : E × E, nn 2*(Q z.1*Q z.2*W z*Aker z) ∂μ := by
      apply lintegral_mono
      intro z
      have hk := angular_endpoint_kernel_squared ω (z.1-X) (z.2-X) δ hδ
      calc
        _ ≤ Q z.1*Q z.2*(nn 2*W z*Aker z) := by
          exact mul_le_mul' le_rfl hk
        _ = _ := by ac_rfl
    _ = nn 2*(∫⁻ z : E × E, Q z.1*Q z.2*W z*Aker z ∂μ) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := by
      congr 1
      have hp := lintegral_prod (fun z : E × E => Q z.1*Q z.2*W z*Aker z)
        (((hQ.comp_fst.mul hQ.comp_snd).mul hW).mul hA)
      rw [hp]
      apply lintegral_congr
      intro y₁
      apply lintegral_congr
      intro y₂
      rw [he]

#print axioms high_flux_angular_pair_squared

private theorem high_flux_angular_squared_bound : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ (g : Density) (F : ℝ) (X pstar : E),
      BoundedPhase g F → H g < ⊤ → 2 ≤ γ pstar →
      (∫⁻ y₁ : E, ∫⁻ y₂ : E,
        nn (density g y₁)*nn (density g y₂)*
          (nn (α (unit (v pstar)) (y₁-X)+(γ pstar)⁻¹)*B₀ (y₁-X) (y₂-X)))^2 ≤
      (H g)^2 * (nn 2 * (nn (C₁*L (γ pstar)) * (nn (C₂*F)*D g X (v pstar)))) := by
  obtain ⟨C₁,hC₁,h34⟩ := lemma_3_4
  obtain ⟨C₂,hC₂,hsensitive⟩ := sensitive_integral_high
  refine ⟨C₁,C₂,hC₁,hC₂,?_⟩
  intro g F X pstar hg hH hQ
  have hgeom := P05_relativistic_direction_comparison pstar hQ
  have hpair := high_flux_angular_pair_squared g F hg hH (unit (v pstar)) X
    ((γ pstar)⁻¹) hgeom.2.1.le
  have hang := shifted_angular_lemma34_second g F hg (unit (v pstar)) X ((γ pstar)⁻¹)
    C₁ h34 hgeom.1 hgeom.2.1 hgeom.2.2.1
  have hs := hsensitive g F X pstar hg hH hQ
  have hc : nn (C₁*Real.log (2/(γ pstar)⁻¹)) ≤ nn (C₁*L (γ pstar)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hgeom.2.2.2.1 hC₁.le)
  apply hpair.trans
  apply mul_le_mul' le_rfl
  apply mul_le_mul' le_rfl
  exact hang.trans (mul_le_mul' hc hs)

#print axioms high_flux_angular_squared_bound

private theorem real_weighted_moment_eLpNorm (f g : E → ℝ)
    (hf : AEMeasurable f volume) (hg : AEMeasurable g volume)
    (hfn : ∀ y, 0 ≤ f y) (hgn : ∀ y, 0 ≤ g y)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=3/4) :
    eLpNorm (fun y => f y^a*g y^b) (4/3) volume ≤
      (∫⁻ y, nn (f y))^a*(∫⁻ y, nn (g y))^b := by
  have h := weighted_moment_holder (fun y => nn (f y)) (fun y => nn (g y))
    hf.ennreal_ofReal hg.ennreal_ofReal a b ha hb hab
  have hid (y : E) : ‖f y^a*g y^b‖ₑ = nn (f y)^a*nn (g y)^b := by
    rw [Real.enorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg (hfn y) _)
      (Real.rpow_nonneg (hgn y) _))]
    unfold nn
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hfn y) _),
      ← ENNReal.ofReal_rpow_of_nonneg (hfn y) ha,
      ← ENNReal.ofReal_rpow_of_nonneg (hgn y) hb]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by finiteness)]
  norm_num only [ENNReal.toReal_div, ENNReal.toReal_ofNat, one_div_div, inv_div]
  simpa only [hid, show (4/3:ℝ)⁻¹=(3/4:ℝ) by norm_num] using h

#print axioms real_weighted_moment_eLpNorm

private theorem local_kinetic_density_four_thirds (h : E → ℝ) (F : ℝ)
    (hn : ∀ p, 0 ≤ h p) (hb : ∀ p, h p ≤ F) (he : e h < ⊤) :
    ρ h ^ (4/3:ℝ) ≤ nn ((128*(Real.pi*4/3))^(1/3:ℝ)*F^(1/3:ℝ))*e h := by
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
  exact hlocal h F hn hb he

#print axioms local_kinetic_density_four_thirds

private theorem slice_mixed_density : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ) (X pstar : E), BoundedPhase g F → H g < ⊤ →
    ∀ᵐ y, ρ (g y) ≤ nn C * nn F^(1/4:ℝ) * e (g y)^(11/16:ℝ) *
      V (g y) (unit (y-X)) (proj (unit (y-X)) (v pstar))^(1/16:ℝ) := by
  obtain ⟨A,hA,hpacking⟩ := lemma_3_1
  let B : ℝ := 128*(Real.pi*4/3)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨A^(1/12:ℝ)*B^(1/6:ℝ), by positivity, ?_⟩
  intro g F X pstar hg hH
  filter_upwards [common_momentum_slices g F hg hH X] with y hy
  have hn : ‖unit (y-X)‖ = 1 := by
    simp [unit,norm_smul,ne_of_gt (norm_pos_iff.mpr (sub_ne_zero.mpr hy.1))]
  have hgeom := target_projection_geometry pstar (unit (y-X)) hn
  have hfour := (hpacking (g y) F (unit (y-X)) (proj (unit (y-X)) (v pstar))
    hy.2.1 hy.2.2 hn hgeom.1 hgeom.2).1
  have hkin43 := local_kinetic_density_four_thirds (g y) F (hg.nonneg y) (hg.bound y) hy.2.2
  have hF : 0 ≤ F := (hg.nonneg 0 0).trans (hg.bound 0 0)
  have hkin : ρ (g y)^4 ≤ nn B*nn F*e (g y)^3 := by
    have h := pow_le_pow_left₀ (show (0:ℝ≥0∞) ≤ _ from bot_le) hkin43 3
    have hp : ((ρ (g y))^(4/3:ℝ))^3 = ρ (g y)^4 := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [hp,mul_pow] at h
    have hc : nn (B^(1/3:ℝ)*F^(1/3:ℝ))^3 = nn B*nn F := by
      unfold nn
      rw [ENNReal.ofReal_mul (by positivity),mul_pow,
        ← ENNReal.ofReal_rpow_of_nonneg hB.le (by norm_num),
        ← ENNReal.ofReal_rpow_of_nonneg hF (by norm_num)]
      simp only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    change ρ (g y)^4 ≤ nn (B^(1/3:ℝ)*F^(1/3:ℝ))^3*e (g y)^3 at h
    rwa [hc] at h
  have h := density_mixed_interpolation (ρ (g y)) (nn F) (e (g y))
    (V (g y) (unit (y-X)) (proj (unit (y-X)) (v pstar))) (nn A) (nn B) hfour hkin
  have hc : nn (A^(1/12:ℝ)*B^(1/6:ℝ)) = nn A^(1/12:ℝ)*nn B^(1/6:ℝ) := by
    unfold nn
    rw [ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_rpow_of_nonneg hA.le (by norm_num),
      ← ENNReal.ofReal_rpow_of_nonneg hB.le (by norm_num)]
  simpa only [hc] using h

#print axioms slice_mixed_density

private theorem shifted_segment_weighted_bound (σ τ : ℝ) (hσ : 0 < σ) (hτ : 0 < τ)
    (hsum : σ+τ=1/2) : ∃ C : ℝ, 0 < C ∧ ∀ (U W : E → ℝ) (X : E),
    AEMeasurable U volume → AEMeasurable W volume →
    (∀ y, 0 ≤ U y) → (∀ y, 0 ≤ W y) →
    (∫⁻ y₁ : E, ∫⁻ y₂ : E,
      nn (U (y₁+X)*W (y₂+X)*‖y₁‖^σ*‖y₂‖^τ)*B₀ y₁ y₂) ≤
      nn C * eLpNorm (fun y => U (y+X)) (4/3) volume *
        eLpNorm (fun y => W (y+X)) (4/3) volume := by
  obtain ⟨C,hC,hbound⟩ := lemma_3_3 σ τ hσ hτ hsum
  refine ⟨C,hC,?_⟩
  intro U W X hU hW hUn hWn
  have hU' : AEMeasurable (fun y => U (y+X)) volume :=
    hU.comp_quasiMeasurePreserving (measurePreserving_add_right volume X).quasiMeasurePreserving
  have hW' : AEMeasurable (fun y => W (y+X)) volume :=
    hW.comp_quasiMeasurePreserving (measurePreserving_add_right volume X).quasiMeasurePreserving
  exact hbound _ _ hU' hW' (fun y => hUn (y+X)) (fun y => hWn (y+X))

#print axioms shifted_segment_weighted_bound

private theorem segment_weighted_bound_about (σ τ : ℝ) (hσ : 0 < σ) (hτ : 0 < τ)
    (hsum : σ+τ=1/2) : ∃ C : ℝ, 0 < C ∧ ∀ (U W : E → ℝ) (X : E),
    AEMeasurable U volume → AEMeasurable W volume →
    (∀ y, 0 ≤ U y) → (∀ y, 0 ≤ W y) →
    (∫⁻ y₁ : E, ∫⁻ y₂ : E,
      nn (U y₁*W y₂*‖y₁-X‖^σ*‖y₂-X‖^τ)*B₀ (y₁-X) (y₂-X)) ≤
      nn C * eLpNorm U (4/3) volume * eLpNorm W (4/3) volume := by
  obtain ⟨C,hC,hbound⟩ := shifted_segment_weighted_bound σ τ hσ hτ hsum
  refine ⟨C,hC,?_⟩
  intro U W X hU hW hUn hWn
  have hpair : (∫⁻ y₁ : E, ∫⁻ y₂ : E,
      nn (U y₁*W y₂*‖y₁-X‖^σ*‖y₂-X‖^τ)*B₀ (y₁-X) (y₂-X)) =
      ∫⁻ y₁ : E, ∫⁻ y₂ : E,
        nn (U (y₁+X)*W (y₂+X)*‖y₁‖^σ*‖y₂‖^τ)*B₀ y₁ y₂ := by
    calc
      _ = ∫⁻ y₁ : E, ∫⁻ y₂ : E,
          nn (U (y₁+X)*W y₂*‖y₁‖^σ*‖y₂-X‖^τ)*B₀ y₁ (y₂-X) := by
        symm
        simpa only [add_sub_cancel_right] using lintegral_add_right_eq_self
          (fun y₁ : E => ∫⁻ y₂ : E,
            nn (U y₁*W y₂*‖y₁-X‖^σ*‖y₂-X‖^τ)*B₀ (y₁-X) (y₂-X)) X
      _ = _ := by
        apply lintegral_congr
        intro y₁
        symm
        simpa only [add_sub_cancel_right] using lintegral_add_right_eq_self
          (fun y₂ : E => nn (U (y₁+X)*W y₂*‖y₁‖^σ*‖y₂-X‖^τ)*B₀ y₁ (y₂-X)) X
  have hnormU : eLpNorm (fun y => U (y+X)) (4/3) volume = eLpNorm U (4/3) volume :=
    eLpNorm_comp_measurePreserving hU.aestronglyMeasurable (measurePreserving_add_right volume X)
  have hnormW : eLpNorm (fun y => W (y+X)) (4/3) volume = eLpNorm W (4/3) volume :=
    eLpNorm_comp_measurePreserving hW.aestronglyMeasurable (measurePreserving_add_right volume X)
  rw [hpair]
  simpa only [hnormU,hnormW] using hbound U W X hU hW hUn hWn

#print axioms segment_weighted_bound_about

private theorem half_moment_pair_weighted_kernel (σ τ : ℝ) (hσ : 0 < σ) (hτ : 0 < τ)
    (hsum : σ+τ=1/2) : ∃ C : ℝ, 0 < C ∧
    ∀ (U W : E → ℝ) (M R : E → ℝ≥0∞) (X : E) (c d : ℝ≥0∞), c ≠ ⊤ → d ≠ ⊤ →
    AEMeasurable U volume → AEMeasurable W volume →
    (∀ y, 0 ≤ U y) → (∀ y, 0 ≤ W y) →
    (∀ᵐ y, M y ≤ c*nn (U y*‖y-X‖^σ)) →
    (∀ᵐ y, R y ≤ d*nn (W y*‖y-X‖^τ)) →
    (∫⁻ y₁ : E, ∫⁻ y₂ : E, M y₁*R y₂*B₀ (y₁-X) (y₂-X)) ≤
      c*d*(nn C * eLpNorm U (4/3) volume * eLpNorm W (4/3) volume) := by
  obtain ⟨C,hC,hbound⟩ := segment_weighted_bound_about σ τ hσ hτ hsum
  refine ⟨C,hC,?_⟩
  intro U W M R X c d hc hd hU hW hUn hWn hM hR
  calc
    _ ≤ ∫⁻ y₁ : E, ∫⁻ y₂ : E, c*d*
      (nn (U y₁*W y₂*‖y₁-X‖^σ*‖y₂-X‖^τ)*B₀ (y₁-X) (y₂-X)) := by
      apply lintegral_mono_ae
      filter_upwards [hM] with y₁ hy₁
      apply lintegral_mono_ae
      filter_upwards [hR] with y₂ hy₂
      have hprod := mul_le_mul' (mul_le_mul' hy₁ hy₂) (le_refl (B₀ (y₁-X) (y₂-X)))
      apply hprod.trans_eq
      have hm : nn (U y₁*‖y₁-X‖^σ)*nn (W y₂*‖y₂-X‖^τ) =
          nn (U y₁*W y₂*‖y₁-X‖^σ*‖y₂-X‖^τ) := by
        unfold nn
        rw [← ENNReal.ofReal_mul (mul_nonneg (hUn _) (by positivity))]
        congr 1
        ring
      calc
        _ = c*d*((nn (U y₁*‖y₁-X‖^σ)*nn (W y₂*‖y₂-X‖^τ))*B₀ (y₁-X) (y₂-X)) := by ac_rfl
        _ = _ := by rw [hm]
    _ = c*d*(∫⁻ y₁ : E, ∫⁻ y₂ : E,
      nn (U y₁*W y₂*‖y₁-X‖^σ*‖y₂-X‖^τ)*B₀ (y₁-X) (y₂-X)) := by
      simp_rw [lintegral_const_mul' (c*d) _ (ENNReal.mul_ne_top hc hd)]
    _ ≤ _ := mul_le_mul' le_rfl (hbound U W X hU hW hUn hWn)

#print axioms half_moment_pair_weighted_kernel

private theorem weighted_toReal_eLpNorm (f g : E → ℝ≥0∞)
    (hf : AEMeasurable f volume) (hg : AEMeasurable g volume)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=3/4) :
    eLpNorm (fun y => (f y).toReal^a*(g y).toReal^b) (4/3) volume ≤
      (∫⁻ y, f y)^a*(∫⁻ y, g y)^b := by
  have h := real_weighted_moment_eLpNorm (fun y => (f y).toReal) (fun y => (g y).toReal)
    hf.ennreal_toReal hg.ennreal_toReal (fun _ => ENNReal.toReal_nonneg)
    (fun _ => ENNReal.toReal_nonneg) a b ha hb hab
  apply h.trans
  exact mul_le_mul' (ENNReal.rpow_le_rpow (lintegral_mono (fun y => ENNReal.ofReal_toReal_le)) ha)
    (ENNReal.rpow_le_rpow (lintegral_mono (fun y => ENNReal.ofReal_toReal_le)) hb)

#print axioms weighted_toReal_eLpNorm

private theorem half_moment_pair_global_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (En Kn : E → ℝ≥0∞) (M R : E → ℝ≥0∞) (X : E) (c d : ℝ≥0∞),
    c ≠ ⊤ → d ≠ ⊤ → AEMeasurable En volume → AEMeasurable Kn volume →
    (∀ᵐ y, M y ≤ c*nn ((En y).toReal^(5/16:ℝ)*(Kn y).toReal^(7/16:ℝ)*‖y-X‖^(7/16:ℝ))) →
    (∀ᵐ y, R y ≤ d*nn ((En y).toReal^(11/16:ℝ)*(Kn y).toReal^(1/16:ℝ)*‖y-X‖^(1/16:ℝ))) →
    (∫⁻ y₁ : E, ∫⁻ y₂ : E, M y₁*R y₂*B₀ (y₁-X) (y₂-X)) ≤
      c*d*(nn C * (∫⁻ y, En y)*(∫⁻ y, Kn y)^(1/2:ℝ)) := by
  obtain ⟨C,hC,hbound⟩ := half_moment_pair_weighted_kernel (7/16) (1/16)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro En Kn M R X c d hc hd hEn hKn hM hR
  let U : E → ℝ := fun y => (En y).toReal^(5/16:ℝ)*(Kn y).toReal^(7/16:ℝ)
  let W : E → ℝ := fun y => (En y).toReal^(11/16:ℝ)*(Kn y).toReal^(1/16:ℝ)
  have hU : AEMeasurable U volume := by dsimp [U]; fun_prop
  have hW : AEMeasurable W volume := by dsimp [W]; fun_prop
  have hUn (y : E) : 0 ≤ U y := by dsimp [U]; positivity
  have hWn (y : E) : 0 ≤ W y := by dsimp [W]; positivity
  have hu := weighted_toReal_eLpNorm En Kn hEn hKn (5/16) (7/16)
    (by norm_num) (by norm_num) (by norm_num)
  have hw := weighted_toReal_eLpNorm En Kn hEn hKn (11/16) (1/16)
    (by norm_num) (by norm_num) (by norm_num)
  have h := hbound U W M R X c d hc hd hU hW hUn hWn hM hR
  apply h.trans
  apply mul_le_mul' le_rfl
  have hprod := mul_le_mul' (mul_le_mul' (le_refl (nn C)) hu) hw
  apply hprod.trans_eq
  calc
    _ = nn C * (((∫⁻ y, En y)^(5/16:ℝ)*(∫⁻ y, En y)^(11/16:ℝ))*
        ((∫⁻ y, Kn y)^(7/16:ℝ)*(∫⁻ y, Kn y)^(1/16:ℝ))) := by ac_rfl
    _ = _ := by
      rw [← ENNReal.rpow_add_of_nonneg (5/16:ℝ) (11/16:ℝ) (by norm_num) (by norm_num),
        ← ENNReal.rpow_add_of_nonneg (7/16:ℝ) (1/16:ℝ) (by norm_num) (by norm_num)]
      norm_num
      ac_rfl

#print axioms half_moment_pair_global_bound

private theorem weighted_toReal_cancel (En Vn : ℝ≥0∞) (r a b : ℝ)
    (hEn : En ≠ ⊤) (hVn : Vn ≠ ⊤) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    nn (En.toReal^a*(nn r⁻¹*Vn).toReal^b*r^b) = En^a*Vn^b := by
  have hreal : En.toReal^a*(nn r⁻¹*Vn).toReal^b*r^b = En.toReal^a*Vn.toReal^b := by
    change En.toReal^a*(ENNReal.ofReal r⁻¹*Vn).toReal^b*r^b = _
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hr.le),
      Real.mul_rpow (inv_nonneg.mpr hr.le) ENNReal.toReal_nonneg]
    calc
      _ = En.toReal^a*Vn.toReal^b*((r⁻¹)^b*r^b) := by ring
      _ = _ := by rw [← Real.mul_rpow (inv_nonneg.mpr hr.le) hr.le,inv_mul_cancel₀ hr.ne',Real.one_rpow,mul_one]
  rw [hreal]
  unfold nn
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg ha,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hb,
    ENNReal.ofReal_toReal hEn, ENNReal.ofReal_toReal hVn]

#print axioms weighted_toReal_cancel

private theorem half_moment_actual_pair_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ) (X pstar : E),
    BoundedPhase g F → H g < ⊤ →
    (∫⁻ y₁ : E, ∫⁻ y₂ : E,
      halfMoment (g y₁) (unit (y₁-X)) (proj (unit (y₁-X)) (v pstar))*
        ρ (g y₂)*B₀ (y₁-X) (y₂-X)) ≤
      nn C*nn F^(1/2:ℝ)*H g*D g X (v pstar)^(1/2:ℝ) := by
  obtain ⟨C,hC,hpair⟩ := half_moment_pair_global_bound
  obtain ⟨A,hA,hhalf⟩ := slice_halfMoment_interpolation
  obtain ⟨B,hB,hrho⟩ := slice_mixed_density
  refine ⟨A*B*C, by positivity, ?_⟩
  intro g F X pstar hg hH
  let En : E → ℝ≥0∞ := fun y => e (g y)
  let Vn : E → ℝ≥0∞ := fun y => V (g y) (unit (y-X)) (proj (unit (y-X)) (v pstar))
  let Kn : E → ℝ≥0∞ := fun y => nn (‖y-X‖⁻¹)*Vn y
  let M : E → ℝ≥0∞ := fun y => halfMoment (g y) (unit (y-X)) (proj (unit (y-X)) (v pstar))
  have hEn : AEMeasurable En volume := by
    have hm : AEMeasurable (fun z : E × E => γ z.2*g z.1 z.2) volume := by
      apply AEMeasurable.mul _ hg.measurable
      unfold γ HFM.gamma HFM.bracket
      fun_prop
    simpa only [En,e,mom,nn,Function.uncurry] using hm.ennreal_ofReal.lintegral_prod_right'
  have hVn : AEMeasurable Vn volume := by
    have hw : Measurable (fun z : E × E => γ z.2 *
        ‖proj (unit (z.1-X)) (v z.2)-proj (unit (z.1-X)) (v pstar)‖^2) := by
      simp only [γ,v,HFM.velocity]
      unfold HFM.gamma HFM.bracket proj unit dot
      fun_prop
    simpa only [Vn,V,mom,nn,Function.uncurry,Pi.mul_apply] using
      (hw.aemeasurable.mul hg.measurable).ennreal_ofReal.lintegral_prod_right'
  have hKn : AEMeasurable Kn volume := by
    dsimp [Kn]
    exact (by unfold nn; fun_prop : Measurable (fun y : E => nn (‖y-X‖⁻¹))).aemeasurable.mul hVn
  have hvfin : ∀ᵐ y, Vn y ≠ ⊤ := by
    filter_upwards [common_momentum_slices g F hg hH X] with y hy
    have hn : ‖unit (y-X)‖ = 1 := by
      simp [unit,norm_smul,ne_of_gt (norm_pos_iff.mpr (sub_ne_zero.mpr hy.1))]
    have hgeom := target_projection_geometry pstar (unit (y-X)) hn
    have hp : Vn y ≤ nn 4*En y := by
      change (∫⁻ p, nn (γ p*‖proj (unit (y-X)) (v p)-proj (unit (y-X)) (v pstar)‖^2*g y p)) ≤
        nn 4*(∫⁻ p, nn (γ p*g y p))
      rw [← lintegral_const_mul' (nn 4) _ ENNReal.ofReal_ne_top]
      apply lintegral_mono
      intro p
      unfold nn
      dsimp only
      rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
      apply ENNReal.ofReal_le_ofReal
      have hv (q : E) : ‖v q‖ ≤ 1 := by
        have hγ : 0 < γ q := by unfold γ HFM.gamma HFM.bracket; positivity
        have hγsq : (γ q)^2 = 1+‖q‖^2 := Real.sq_sqrt (by positivity)
        have hq : ‖q‖ ≤ γ q := by nlinarith [norm_nonneg q]
        change ‖(γ q)⁻¹ • q‖ ≤ 1
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hγ)]
        exact (inv_mul_le_one₀ hγ).mpr hq
      have hproj (q : E) : ‖proj (unit (y-X)) (v q)‖ ≤ 1 := by
        have hprojgeom := target_projection_geometry q (unit (y-X)) hn
        exact hprojgeom.2.le
      have hvdiff : ‖proj (unit (y-X)) (v p)-proj (unit (y-X)) (v pstar)‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by linarith [hproj p,hproj pstar])
      have hγ : 0 ≤ γ p := by unfold γ HFM.gamma HFM.bracket; positivity
      have hgp := hg.nonneg y p
      have hsq : ‖proj (unit (y-X)) (v p)-proj (unit (y-X)) (v pstar)‖^2 ≤ 4 := by
        nlinarith [norm_nonneg (proj (unit (y-X)) (v p)-proj (unit (y-X)) (v pstar))]
      change γ p*‖proj (unit (y-X)) (v p)-proj (unit (y-X)) (v pstar)‖^2*g y p ≤ _
      nlinarith [mul_nonneg hγ hgp]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy.2.2.ne) hp
  have hmajor (a b K : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (hbound : ∀ᵐ y, M y ≤ nn K*nn F^(1/4:ℝ)*En y^a*Vn y^b) :
      ∀ᵐ y, M y ≤ (nn K*nn F^(1/4:ℝ))*
        nn ((En y).toReal^a*(Kn y).toReal^b*‖y-X‖^b) := by
    filter_upwards [hbound,common_momentum_slices g F hg hH X,hvfin] with y hy hy0 hv
    rw [weighted_toReal_cancel (En y) (Vn y) ‖y-X‖ a b hy0.2.2.ne hv
      (norm_pos_iff.mpr (sub_ne_zero.mpr hy0.1)) ha hb]
    simpa only [mul_assoc] using hy
  have hM := hmajor (5/16) (7/16) A (by norm_num) (by norm_num) (hhalf g F X pstar hg hH)
  have hR : ∀ᵐ y, ρ (g y) ≤ (nn B*nn F^(1/4:ℝ))*
      nn ((En y).toReal^(11/16:ℝ)*(Kn y).toReal^(1/16:ℝ)*‖y-X‖^(1/16:ℝ)) := by
    filter_upwards [hrho g F X pstar hg hH,common_momentum_slices g F hg hH X,hvfin] with y hy hy0 hv
    rw [weighted_toReal_cancel (En y) (Vn y) ‖y-X‖ (11/16) (1/16) hy0.2.2.ne hv
      (norm_pos_iff.mpr (sub_ne_zero.mpr hy0.1)) (by norm_num) (by norm_num)]
    simpa only [mul_assoc] using hy
  have hc : nn A*nn F^(1/4:ℝ) ≠ ⊤ := by unfold nn; finiteness
  have hd : nn B*nn F^(1/4:ℝ) ≠ ⊤ := by unfold nn; finiteness
  have h := hpair En Kn M (fun y => ρ (g y)) X (nn A*nn F^(1/4:ℝ))
    (nn B*nn F^(1/4:ℝ)) hc hd hEn hKn hM hR
  apply h.trans_eq
  change (nn A*nn F^(1/4:ℝ))*(nn B*nn F^(1/4:ℝ))*
    (nn C*H g*D g X (v pstar)^(1/2:ℝ)) = _
  have hcoef : nn (A*B*C) = nn A*nn B*nn C := by
    unfold nn
    rw [ENNReal.ofReal_mul (mul_nonneg hA.le hB.le),ENNReal.ofReal_mul hA.le]
  rw [hcoef]
  calc
    _ = (nn A*nn B*nn C)*(nn F^(1/4:ℝ)*nn F^(1/4:ℝ))*H g*D g X (v pstar)^(1/2:ℝ) := by ac_rfl
    _ = _ := by
      rw [← ENNReal.rpow_add_of_nonneg (1/4:ℝ) (1/4:ℝ) (by norm_num) (by norm_num)]
      norm_num

#print axioms half_moment_actual_pair_bound

private theorem segment_kernel_swap (a b : E) : B₀ a b = B₀ b a := by
  have hpre : (fun θ : ℝ => 1-θ) ⁻¹' Set.Icc 0 1 = Set.Icc 0 1 := by
    ext θ
    simp only [Set.mem_preimage,Set.mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  have hmp : MeasurePreserving (fun θ : ℝ => 1-θ)
      (volume.restrict (Set.Icc 0 1)) (volume.restrict (Set.Icc 0 1)) := by
    have h := (volume.measurePreserving_sub_left (1:ℝ)).restrict_preimage (s := Set.Icc (0:ℝ) 1) measurableSet_Icc
    simpa only [hpre] using h
  have hs (θ : ℝ) : segment a b (1-θ) = segment b a θ := by
    unfold segment
    module
  have hm : Measurable (fun θ : ℝ => nn (‖segment a b θ‖⁻¹)) := by
    unfold nn segment
    fun_prop
  have h := hmp.lintegral_comp hm
  simp only [hs] at h
  unfold B₀
  rw [h,norm_sub_rev]

#print axioms segment_kernel_swap

private theorem high_relative_speed_pair_split : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ) (X pstar : E),
    BoundedPhase g F → H g < ⊤ → 2 ≤ γ pstar →
    (∫⁻ y₁ : E, ∫⁻ y₂ : E,
      mom (g y₁) (fun p => ‖v p-v pstar‖)*ρ (g y₂)*B₀ (y₁-X) (y₂-X)) ≤
    nn C * ((∫⁻ y₁ : E, ∫⁻ y₂ : E,
      nn (α (unit (v pstar)) (y₁-X)+(γ pstar)⁻¹)*ρ (g y₁)*ρ (g y₂)*B₀ (y₁-X) (y₂-X)) +
      (∫⁻ y₁ : E, ∫⁻ y₂ : E,
        halfMoment (g y₁) (unit (y₁-X)) (proj (unit (y₁-X)) (v pstar))*
          ρ (g y₂)*B₀ (y₁-X) (y₂-X))) := by
  obtain ⟨C,hC,hmajor⟩ := slice_relative_speed_high
  refine ⟨C,hC,?_⟩
  intro g F X pstar hg hH hQ
  have hρ : AEMeasurable (fun y => ρ (g y)) volume := by
    simpa only [ρ,mom,nn,one_mul,Function.uncurry] using
      hg.measurable.ennreal_ofReal.lintegral_prod_right'
  have hB : Measurable (fun z : E × E => B₀ (z.1-X) (z.2-X)) := by
    unfold B₀ nn segment
    fun_prop
  have hA : AEMeasurable (fun z : E × E =>
      nn (α (unit (v pstar)) (z.1-X)+(γ pstar)⁻¹)*ρ (g z.1)*ρ (g z.2)*B₀ (z.1-X) (z.2-X))
      ((volume : Measure E).prod volume) := by
    have hα : Measurable (fun z : E × E => nn (α (unit (v pstar)) (z.1-X)+(γ pstar)⁻¹)) := by
      unfold nn α dot
      fun_prop
    exact ((hα.aemeasurable.mul hρ.comp_fst).mul hρ.comp_snd).mul hB.aemeasurable
  have hA₂ (y₁ : E) : AEMeasurable (fun y₂ : E =>
      nn (α (unit (v pstar)) (y₁-X)+(γ pstar)⁻¹)*ρ (g y₁)*ρ (g y₂)*B₀ (y₁-X) (y₂-X)) volume := by
    have hBm : Measurable (fun y₂ : E => B₀ (y₁-X) (y₂-X)) := by unfold B₀ nn segment; fun_prop
    exact (hρ.const_mul _).mul hBm.aemeasurable
  calc
    _ ≤ ∫⁻ y₁ : E, ∫⁻ y₂ : E, nn C *
        (nn (α (unit (v pstar)) (y₁-X)+(γ pstar)⁻¹)*ρ (g y₁)*ρ (g y₂)*B₀ (y₁-X) (y₂-X) +
          halfMoment (g y₁) (unit (y₁-X)) (proj (unit (y₁-X)) (v pstar))*ρ (g y₂)*B₀ (y₁-X) (y₂-X)) := by
      apply lintegral_mono_ae
      filter_upwards [hmajor g F X pstar hg hH hQ] with y₁ hy₁
      apply lintegral_mono
      intro y₂
      have h := mul_le_mul' (mul_le_mul' hy₁ (le_refl (ρ (g y₂)))) (le_refl (B₀ (y₁-X) (y₂-X)))
      apply h.trans_eq
      simp only [mul_add,add_mul]
      ac_rfl
    _ = _ := by
      simp_rw [lintegral_const_mul' (nn C) _ ENNReal.ofReal_ne_top]
      congr 1
      simp_rw [lintegral_add_left' (hA₂ _)]
      exact lintegral_add_left' hA.lintegral_prod_right' _

#print axioms high_relative_speed_pair_split

private theorem high_flux_angular_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ) (X pstar : E),
    BoundedPhase g F → H g < ⊤ → 2 ≤ γ pstar →
    (∫⁻ y₁ : E, ∫⁻ y₂ : E, nn (density g y₁)*nn (density g y₂)*
      (nn (α (unit (v pstar)) (y₁-X)+(γ pstar)⁻¹)*B₀ (y₁-X) (y₂-X))) ≤
      nn C*nn F^(1/2:ℝ)*H g*(nn (L (γ pstar))*D g X (v pstar))^(1/2:ℝ) := by
  obtain ⟨A,B,hA,hB,hbound⟩ := high_flux_angular_squared_bound
  refine ⟨(2*A*B)^(1/2:ℝ), by positivity, ?_⟩
  intro g F X pstar hg hH hQ
  have hF : 0 ≤ F := (hg.nonneg 0 0).trans (hg.bound 0 0)
  have hL : 0 ≤ L (γ pstar) := (by have h := P05_relativistic_direction_comparison pstar hQ; linarith [h.2.2.2.2.1])
  have h := ENNReal.rpow_le_rpow (hbound g F X pstar hg hH hQ) (by norm_num : (0:ℝ)≤1/2)
  have hroot (x : ℝ≥0∞) : (x^2)^(1/2:ℝ) = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [hroot] at h
  apply h.trans_eq
  have hA' : nn (A*L (γ pstar)) = nn A*nn (L (γ pstar)) := by
    unfold nn
    exact ENNReal.ofReal_mul hA.le
  have hB' : nn (B*F) = nn B*nn F := by
    unfold nn
    exact ENNReal.ofReal_mul hB.le
  rw [hA',hB']
  have halg : H g^2*(nn 2*(nn A*nn (L (γ pstar))*(nn B*nn F*D g X (v pstar)))) =
      nn (2*A*B)*nn F*(H g)^2*(nn (L (γ pstar))*D g X (v pstar)) := by
    have hc : nn (2*A*B) = nn 2*nn A*nn B := by
      unfold nn
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
    rw [hc]
    ac_rfl
  rw [halg]
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ)≤1/2),hroot]
  have hc : nn (2*A*B)^(1/2:ℝ) = nn ((2*A*B)^(1/2:ℝ)) := by
    unfold nn
    exact ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)
  rw [hc]

#print axioms high_flux_angular_bound

private theorem high_relative_speed_pair_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ) (X pstar : E),
    BoundedPhase g F → H g < ⊤ → 2 ≤ γ pstar →
    (∫⁻ y₁ : E, ∫⁻ y₂ : E,
      mom (g y₁) (fun p => ‖v p-v pstar‖)*ρ (g y₂)*B₀ (y₁-X) (y₂-X)) ≤
      nn C*nn F^(1/2:ℝ)*H g*(nn (L (γ pstar))*D g X (v pstar))^(1/2:ℝ) := by
  obtain ⟨A,hA,hsplit⟩ := high_relative_speed_pair_split
  obtain ⟨B,hB,hang⟩ := high_flux_angular_bound
  obtain ⟨C,hC,hhalf⟩ := half_moment_actual_pair_bound
  refine ⟨A*(B+C), by positivity, ?_⟩
  intro g F X pstar hg hH hQ
  have hρ : ∀ᵐ y, nn (density g y) = ρ (g y) := by
    filter_upwards [(finite_energy_representatives g F hg hH).1] with y hy
    exact density_extended_bridge g y (hg.nonneg y) hy.1
  have hang' : (∫⁻ y₁ : E, ∫⁻ y₂ : E,
      nn (α (unit (v pstar)) (y₁-X)+(γ pstar)⁻¹)*ρ (g y₁)*ρ (g y₂)*B₀ (y₁-X) (y₂-X)) ≤
      nn B*nn F^(1/2:ℝ)*H g*(nn (L (γ pstar))*D g X (v pstar))^(1/2:ℝ) := by
    have heq : (∫⁻ y₁ : E, ∫⁻ y₂ : E,
        nn (α (unit (v pstar)) (y₁-X)+(γ pstar)⁻¹)*ρ (g y₁)*ρ (g y₂)*B₀ (y₁-X) (y₂-X)) =
        ∫⁻ y₁ : E, ∫⁻ y₂ : E, nn (density g y₁)*nn (density g y₂)*
          (nn (α (unit (v pstar)) (y₁-X)+(γ pstar)⁻¹)*B₀ (y₁-X) (y₂-X)) := by
      apply lintegral_congr_ae
      filter_upwards [hρ] with y₁ hy₁
      apply lintegral_congr_ae
      filter_upwards [hρ] with y₂ hy₂
      rw [hy₁,hy₂]
      ac_rfl
    rw [heq]
    exact hang g F X pstar hg hH hQ
  have hL : 1 ≤ nn (L (γ pstar)) := by
    have hl := (P05_relativistic_direction_comparison pstar hQ).2.2.2.2.1
    simpa only [nn,ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hl
  have hd : D g X (v pstar)^(1/2:ℝ) ≤
      (nn (L (γ pstar))*D g X (v pstar))^(1/2:ℝ) := by
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    simpa only [one_mul] using mul_le_mul' hL (le_refl (D g X (v pstar)))
  have hhalf' := (hhalf g F X pstar hg hH).trans
    (mul_le_mul' (le_refl (nn C*nn F^(1/2:ℝ)*H g)) hd)
  have h := (hsplit g F X pstar hg hH hQ).trans (mul_le_mul' le_rfl (add_le_add hang' hhalf'))
  apply h.trans_eq
  have hc : nn (A*(B+C)) = nn A*(nn B+nn C) := by
    unfold nn
    rw [ENNReal.ofReal_mul hA.le,ENNReal.ofReal_add hB.le hC.le]
  rw [hc]
  ring

#print axioms high_relative_speed_pair_bound

private theorem symmetric_relative_speed_pair (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (X u : E) :
    (∫⁻ y₁ : E, ∫⁻ y₂ : E,
      (mom (g y₁) (fun p => ‖v p-u‖)*ρ (g y₂)+
        ρ (g y₁)*mom (g y₂) (fun p => ‖v p-u‖))*B₀ (y₁-X) (y₂-X)) =
      2*(∫⁻ y₁ : E, ∫⁻ y₂ : E,
        mom (g y₁) (fun p => ‖v p-u‖)*ρ (g y₂)*B₀ (y₁-X) (y₂-X)) := by
  let M : E → ℝ≥0∞ := fun y => mom (g y) (fun p => ‖v p-u‖)
  let R : E → ℝ≥0∞ := fun y => ρ (g y)
  have hM : AEMeasurable M volume := by
    have hm : Measurable (fun z : E × E => ‖v z.2-u‖) := by
      simp only [v,HFM.velocity]
      unfold HFM.gamma HFM.bracket
      fun_prop
    simpa only [M,mom,nn,Function.uncurry,Pi.mul_apply] using
      (hm.aemeasurable.mul hg.measurable).ennreal_ofReal.lintegral_prod_right'
  have hR : AEMeasurable R volume := by
    simpa only [R,ρ,mom,nn,one_mul,Function.uncurry] using hg.measurable.ennreal_ofReal.lintegral_prod_right'
  have hB : Measurable (fun z : E × E => B₀ (z.1-X) (z.2-X)) := by unfold B₀ nn segment; fun_prop
  have hMR : AEMeasurable (fun z : E × E => M z.1*R z.2*B₀ (z.1-X) (z.2-X))
      ((volume : Measure E).prod volume) := (hM.comp_fst.mul hR.comp_snd).mul hB.aemeasurable
  have hMR₂ (y₁ : E) : AEMeasurable (fun y₂ => M y₁*R y₂*B₀ (y₁-X) (y₂-X)) volume := by
    have hBm : Measurable (fun y₂ : E => B₀ (y₁-X) (y₂-X)) := by unfold B₀ nn segment; fun_prop
    exact (hR.const_mul _).mul hBm.aemeasurable
  have hswap : (∫⁻ y₁ : E, ∫⁻ y₂ : E, R y₁*M y₂*B₀ (y₁-X) (y₂-X)) =
      ∫⁻ y₁ : E, ∫⁻ y₂ : E, M y₁*R y₂*B₀ (y₁-X) (y₂-X) := by
    have hm : AEMeasurable (Function.uncurry (fun y₁ y₂ : E => R y₁*M y₂*B₀ (y₁-X) (y₂-X)))
        ((volume : Measure E).prod volume) := (hR.comp_fst.mul hM.comp_snd).mul hB.aemeasurable
    rw [lintegral_lintegral_swap hm]
    apply lintegral_congr
    intro y₁
    apply lintegral_congr
    intro y₂
    rw [segment_kernel_swap]
    ac_rfl
  change (∫⁻ y₁ : E, ∫⁻ y₂ : E, (M y₁*R y₂+R y₁*M y₂)*B₀ (y₁-X) (y₂-X)) = _
  simp_rw [add_mul,lintegral_add_left' (hMR₂ _)]
  rw [lintegral_add_left' hMR.lintegral_prod_right' _,hswap]
  exact (two_mul _).symm

#print axioms symmetric_relative_speed_pair

private theorem high_absolute_relative_flux_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ) (X pstar : E),
    BoundedPhase g F → H g < ⊤ → 2 ≤ γ pstar →
    (∫⁻ y, nn (absoluteRelativeFlux g X (v pstar) y)) ≤
      nn C*nn F^(1/2:ℝ)*H g*(nn (L (γ pstar))*D g X (v pstar))^(1/2:ℝ) := by
  obtain ⟨C,hC,hpair⟩ := high_relative_speed_pair_bound
  refine ⟨4*C, by positivity, ?_⟩
  intro g F X pstar hg hH hQ
  have h := absolute_flux_endpoint_majorant g F hg hH X pstar
  rw [symmetric_relative_speed_pair g F hg X (v pstar)] at h
  apply h.trans
  have hp := mul_le_mul' (le_refl (nn 2*2)) (hpair g F X pstar hg hH hQ)
  have hc : nn (4*C) = nn 2*2*nn C := by
    unfold nn
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
    norm_num
  rw [hc]
  simpa only [mul_assoc] using hp

#print axioms high_absolute_relative_flux_bound

private theorem low_relative_speed_density (g : Density) (F : ℝ) (hg : BoundedPhase g F)
    (y pstar : E) : mom (g y) (fun p => ‖v p-v pstar‖) ≤ 2*ρ (g y) := by
  have hv (q : E) : ‖v q‖ ≤ 1 := by
    have hγ : 0 < γ q := by unfold γ HFM.gamma HFM.bracket; positivity
    have hγsq : (γ q)^2 = 1+‖q‖^2 := Real.sq_sqrt (by positivity)
    have hq : ‖q‖ ≤ γ q := by nlinarith [norm_nonneg q]
    change ‖(γ q)⁻¹ • q‖ ≤ 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hγ)]
    exact (inv_mul_le_one₀ hγ).mpr hq
  calc
    _ ≤ ∫⁻ p, (2:ℝ≥0∞)*nn (g y p) := by
      apply lintegral_mono
      intro p
      change nn (‖v p-v pstar‖*g y p) ≤ _
      have hs : ‖v p-v pstar‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hv p,hv pstar])
      calc
        _ ≤ nn (2*g y p) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hs (hg.nonneg y p))
        _ = _ := by unfold nn; rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]; norm_num
    _ = _ := by rw [lintegral_const_mul' _ _ (by norm_num)]; simp only [ρ,mom,one_mul]

private theorem low_absolute_flux_pair_majorant (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) (X pstar : E) :
    (∫⁻ y, nn (absoluteRelativeFlux g X (v pstar) y)) ≤
      8*(∫⁻ y₁ : E, ∫⁻ y₂ : E, ρ (g y₁)*ρ (g y₂)*B₀ (y₁-X) (y₂-X)) := by
  have h := absolute_flux_endpoint_majorant g F hg hH X pstar
  rw [symmetric_relative_speed_pair g F hg X (v pstar)] at h
  calc
    _ ≤ nn 2*(2*(∫⁻ y₁ : E, ∫⁻ y₂ : E,
      mom (g y₁) (fun p => ‖v p-v pstar‖)*ρ (g y₂)*B₀ (y₁-X) (y₂-X))) := h
    _ ≤ nn 2*(2*(∫⁻ y₁ : E, ∫⁻ y₂ : E,
      2*(ρ (g y₁)*ρ (g y₂)*B₀ (y₁-X) (y₂-X)))) := by
      apply mul_le_mul' le_rfl
      apply mul_le_mul' le_rfl
      apply lintegral_mono
      intro y₁
      apply lintegral_mono
      intro y₂
      have hp := mul_le_mul' (mul_le_mul' (low_relative_speed_density g F hg y₁ pstar)
        (le_refl (ρ (g y₂)))) (le_refl (B₀ (y₁-X) (y₂-X)))
      simpa only [mul_assoc] using hp
    _ = _ := by
      simp_rw [lintegral_const_mul' (2:ℝ≥0∞) _ (by norm_num)]
      norm_num [nn]
      ring

#print axioms low_relative_speed_density
#print axioms low_absolute_flux_pair_majorant

private theorem low_density_pair_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ) (X pstar : E),
    BoundedPhase g F → H g < ⊤ → γ pstar < 2 →
    (∫⁻ y₁ : E, ∫⁻ y₂ : E, ρ (g y₁)*ρ (g y₂)*B₀ (y₁-X) (y₂-X)) ≤
      nn C*nn F^(1/2:ℝ)*H g*D g X (v pstar)^(1/2:ℝ) := by
  obtain ⟨A,B,hA,hB,hbound⟩ := low_pair_squared
  let ω : E := EuclideanSpace.single (0 : Fin 3) (1:ℝ)
  have hω : ‖ω‖ = 1 := by simp [ω]
  refine ⟨(4*A*Real.log 4*B)^(1/2:ℝ), by positivity, ?_⟩
  intro g F X pstar hg hH hQ
  have hρ : ∀ᵐ y, nn (density g y) = ρ (g y) := by
    filter_upwards [(finite_energy_representatives g F hg hH).1] with y hy
    exact density_extended_bridge g y (hg.nonneg y) hy.1
  have heq : (∫⁻ y₁ : E, ∫⁻ y₂ : E, ρ (g y₁)*ρ (g y₂)*B₀ (y₁-X) (y₂-X)) =
      ∫⁻ y₁ : E, ∫⁻ y₂ : E, nn (density g y₁)*nn (density g y₂)*B₀ (y₁-X) (y₂-X) := by
    apply lintegral_congr_ae
    filter_upwards [hρ] with y₁ hy₁
    apply lintegral_congr_ae
    filter_upwards [hρ] with y₂ hy₂
    rw [hy₁,hy₂]
  rw [heq]
  have h := ENNReal.rpow_le_rpow (hbound g F X pstar ω hω hg hH hQ) (by norm_num : (0:ℝ)≤1/2)
  have hroot (x : ℝ≥0∞) : (x^2)^(1/2:ℝ) = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [hroot] at h
  apply h.trans_eq
  have hA' : nn (A*Real.log (2/(1/2:ℝ))) = nn A*nn (Real.log 4) := by
    norm_num
    unfold nn
    exact ENNReal.ofReal_mul hA.le
  have hB' : nn (B*F) = nn B*nn F := by unfold nn; exact ENNReal.ofReal_mul hB.le
  rw [hA',hB']
  have halg : H g^2*(nn 4*(nn A*nn (Real.log 4)*(nn B*nn F*D g X (v pstar)))) =
      nn (4*A*Real.log 4*B)*nn F*(H g)^2*D g X (v pstar) := by
    have hc : nn (4*A*Real.log 4*B) = nn 4*nn A*nn (Real.log 4)*nn B := by
      unfold nn
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
    rw [hc]
    ac_rfl
  rw [halg]
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ)≤1/2),hroot]
  have hc : nn (4*A*Real.log 4*B)^(1/2:ℝ) = nn ((4*A*Real.log 4*B)^(1/2:ℝ)) := by
    unfold nn
    exact ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)
  rw [hc]

#print axioms low_density_pair_bound

private theorem bond_energy_inverse_radius_pair (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) (X : E) :
    (∫⁻ y, nn (bondEnergy g y/‖y-X‖)) =
      nn (1/2:ℝ)*(∫⁻ y₁ : E, ∫⁻ y₂ : E,
        ρ (g y₁)*ρ (g y₂)*B₀ (y₁-X) (y₂-X)) := by
  have hφ : Measurable (fun y : E => ‖y-X‖⁻¹) := by fun_prop
  have h := bondEnergy_weighted_endpoint g F hg hH (fun y => ‖y-X‖⁻¹) hφ
  have hn : ∀ᵐ y, 0 ≤ bondEnergy g y := by
    filter_upwards [stress_posSemidef g F hg hH] with y hy
    exact hy.trace_nonneg
  have hρ : ∀ᵐ y, nn (density g y) = ρ (g y) := by
    filter_upwards [(finite_energy_representatives g F hg hH).1] with y hy
    exact density_extended_bridge g y (hg.nonneg y) hy.1
  calc
    _ = ∫⁻ y, nn (bondEnergy g y)*nn (‖y-X‖⁻¹) := by
      apply lintegral_congr_ae
      filter_upwards [hn] with y hy
      unfold nn
      rw [div_eq_mul_inv,ENNReal.ofReal_mul hy]
    _ = _ := h
    _ = ∫⁻ y₁ : E, ∫⁻ y₂ : E, nn (1/2:ℝ)*
        (ρ (g y₁)*ρ (g y₂)*B₀ (y₁-X) (y₂-X)) := by
      apply lintegral_congr_ae
      filter_upwards [hρ] with y₁ hy₁
      apply lintegral_congr_ae
      filter_upwards [hρ] with y₂ hy₂
      have hd (y : E) : 0 ≤ density g y := integral_nonneg (hg.nonneg y)
      have hc : nn (density g y₁*density g y₂/2) = nn (1/2:ℝ)*ρ (g y₁)*ρ (g y₂) := by
        have he : density g y₁*density g y₂/2 = (1/2:ℝ)*density g y₁*density g y₂ := by ring
        rw [he]
        unfold nn at *
        rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0:ℝ)≤1/2) (hd y₁)),
          ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/2),hy₁,hy₂]
      have hs (θ : ℝ) : segment (y₁-X) (y₂-X) θ = segment y₁ y₂ θ-X := by unfold segment; module
      have hdif : (y₁-X)-(y₂-X) = y₁-y₂ := by module
      rw [hc]
      unfold B₀
      simp only [hs,hdif]
      ac_rfl
    _ = _ := by
      simp_rw [lintegral_const_mul' (nn (1/2:ℝ)) _ ENNReal.ofReal_ne_top]

private theorem low_negative_stress_pair_majorant : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ) (X pstar : E),
    BoundedPhase g F → H g < ⊤ → γ pstar < 2 →
    (∫⁻ y, nn (negativeStress g X (v pstar) y)) ≤
      nn C*(∫⁻ y₁ : E, ∫⁻ y₂ : E, ρ (g y₁)*ρ (g y₂)*B₀ (y₁-X) (y₂-X)) := by
  obtain ⟨C,hC,hmat⟩ := P05_stress_matrix_majorant_low
  refine ⟨C, hC, ?_⟩
  intro g F X pstar hg hH hQ
  have hγ : 1 ≤ γ pstar := by
    unfold γ HFM.gamma HFM.bracket
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖pstar‖])
  calc
    _ ≤ ∫⁻ y, nn C*nn (bondEnergy g y/‖y-X‖) := by
      apply lintegral_mono_ae
      filter_upwards [stress_posSemidef g F hg hH] with y hy
      have hp : negativeStress g X (v pstar) y ≤ C*(bondEnergy g y/‖y-X‖) := by
        by_cases he : y=X
        · simp [negativeStress,he,distanceHessian,unit,contract]
        · simpa only [negativeStress,bondEnergy,div_eq_mul_inv,mul_assoc] using
            hmat (stress g y) hy (y-X) pstar (sub_ne_zero.mpr he) hγ hQ
      calc
        _ ≤ nn (C*(bondEnergy g y/‖y-X‖)) := ENNReal.ofReal_le_ofReal hp
        _ = _ := by unfold nn; rw [ENNReal.ofReal_mul hC.le]
    _ = nn C*(nn (1/2:ℝ)*(∫⁻ y₁ : E, ∫⁻ y₂ : E,
        ρ (g y₁)*ρ (g y₂)*B₀ (y₁-X) (y₂-X))) := by
      rw [lintegral_const_mul' (nn C) _ ENNReal.ofReal_ne_top,bond_energy_inverse_radius_pair g F hg hH X]
    _ ≤ _ := by
      apply mul_le_mul' le_rfl
      have hc : nn (1/2:ℝ) ≤ 1 := by norm_num [nn]
      simpa only [one_mul] using mul_le_mul' hc (le_refl (∫⁻ y₁ : E, ∫⁻ y₂ : E,
        ρ (g y₁)*ρ (g y₂)*B₀ (y₁-X) (y₂-X)))

#print axioms bond_energy_inverse_radius_pair
#print axioms low_negative_stress_pair_majorant

private theorem high_negative_stress_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Density) (F : ℝ) (X pstar : E),
    BoundedPhase g F → H g < ⊤ → 2 ≤ γ pstar →
    (∫⁻ y, nn (negativeStress g X (v pstar) y)) ≤
      nn C*nn F^(1/2:ℝ)*H g*(nn (L (γ pstar))*D g X (v pstar))^(1/2:ℝ) := by
  obtain ⟨A,B,hA,hB,hbound⟩ := negative_stress_high_squared
  refine ⟨(A*B)^(1/2:ℝ), by positivity, ?_⟩
  intro g F X pstar hg hH hQ
  have hF : 0 ≤ F := (hg.nonneg 0 0).trans (hg.bound 0 0)
  have hL : 0 ≤ L (γ pstar) := (by have h := P05_relativistic_direction_comparison pstar hQ; linarith [h.2.2.2.2.1])
  have h := ENNReal.rpow_le_rpow (hbound g F X pstar hg hH hQ) (by norm_num : (0:ℝ)≤1/2)
  have hroot (x : ℝ≥0∞) : (x^2)^(1/2:ℝ) = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [hroot] at h
  apply h.trans
  have hA' : nn (A*L (γ pstar)) = nn A*nn (L (γ pstar)) := by
    unfold nn
    exact ENNReal.ofReal_mul hA.le
  have hB' : nn (B*F) = nn B*nn F := by
    unfold nn
    exact ENNReal.ofReal_mul hB.le
  have hdir := P05_relativistic_direction_comparison pstar hQ
  have hlog : nn (A*Real.log (2/(γ pstar)⁻¹)) ≤ nn (A*L (γ pstar)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hdir.2.2.2.1 hA.le)
  have hnormal := ENNReal.rpow_le_rpow (mul_le_mul' (le_refl ((H g)^2))
    (mul_le_mul' hlog (le_refl (nn (B*F)*D g X (v pstar))))) (by norm_num : (0:ℝ)≤1/2)
  apply hnormal.trans_eq
  rw [hA',hB']
  have halg : H g^2*(nn A*nn (L (γ pstar))*(nn B*nn F*D g X (v pstar))) =
      nn (A*B)*nn F*(H g)^2*(nn (L (γ pstar))*D g X (v pstar)) := by
    have hc : nn (A*B) = nn A*nn B := by
      unfold nn
      rw [ENNReal.ofReal_mul hA.le]
    rw [hc]
    ac_rfl
  rw [halg]
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ)≤1/2),hroot]
  have hc : nn (A*B)^(1/2:ℝ) = nn ((A*B)^(1/2:ℝ)) := by
    unfold nn
    exact ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)
  rw [hc]

#print axioms high_negative_stress_bound

/-- Proposition 3.5 (3.16), uniform in g, X and target momentum. -/
theorem proposition_3_5 : ∃ C : ℝ, 0 < C ∧ ∀ (g : Density) (F : ℝ) (X pstar : E),
    BoundedPhase g F → H g < ⊤ → D g X (v pstar) < ⊤ →
    (∫⁻ y, nn (negativeStress g X (v pstar) y)) +
      (∫⁻ y, nn (absoluteRelativeFlux g X (v pstar) y)) ≤
      nn C * nn F ^ (1 / 2 : ℝ) * H g *
        (nn (L (γ pstar)) * D g X (v pstar)) ^ (1 / 2 : ℝ) := by
  obtain ⟨A,hA,hstress⟩ := high_negative_stress_bound
  obtain ⟨B,hB,hflux⟩ := high_absolute_relative_flux_bound
  obtain ⟨C,hC,hlowstress⟩ := low_negative_stress_pair_majorant
  obtain ⟨D₀,hD,hlowpair⟩ := low_density_pair_bound
  refine ⟨A+B+(C+8)*D₀, by positivity, ?_⟩
  intro g F X pstar hg hH hDfin
  let R : ℝ≥0∞ := nn F^(1/2:ℝ)*H g*(nn (L (γ pstar))*D g X (v pstar))^(1/2:ℝ)
  have hform (K : ℝ≥0∞) : K*nn F^(1/2:ℝ)*H g*(nn (L (γ pstar))*D g X (v pstar))^(1/2:ℝ)=K*R := by
    dsimp [R]
    ac_rfl
  rw [hform]
  have hcoef : nn (A+B+(C+8)*D₀) = nn (A+B)+nn ((C+8)*D₀) := by
    unfold nn
    exact ENNReal.ofReal_add (by positivity) (by positivity)
  by_cases hQ : 2 ≤ γ pstar
  · have hs := hstress g F X pstar hg hH hQ
    have hf := hflux g F X pstar hg hH hQ
    rw [hform] at hs hf
    have hc : nn A*R+nn B*R=nn (A+B)*R := by
      rw [← add_mul]
      unfold nn
      rw [ENNReal.ofReal_add hA.le hB.le]
    apply (add_le_add hs hf).trans
    rw [hc,hcoef,add_mul]
    exact le_add_right le_rfl
  · have hQ' : γ pstar < 2 := lt_of_not_ge hQ
    let P : ℝ≥0∞ := ∫⁻ y₁ : E, ∫⁻ y₂ : E, ρ (g y₁)*ρ (g y₂)*B₀ (y₁-X) (y₂-X)
    have hs : (∫⁻ y, nn (negativeStress g X (v pstar) y)) ≤ nn C*P :=
      hlowstress g F X pstar hg hH hQ'
    have hf : (∫⁻ y, nn (absoluteRelativeFlux g X (v pstar) y)) ≤ 8*P :=
      low_absolute_flux_pair_majorant g F hg hH X pstar
    have hl : 1 ≤ nn (L (γ pstar)) := by
      have hγ : 1 ≤ γ pstar := by
        unfold γ HFM.gamma HFM.bracket
        exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖pstar‖])
      have hl : 1 ≤ L (γ pstar) := by
        have hlog := Real.log_nonneg hγ
        dsimp [L,HFM.logWeight]
        linarith
      simpa only [nn,ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hl
    have hDroot : D g X (v pstar)^(1/2:ℝ) ≤
        (nn (L (γ pstar))*D g X (v pstar))^(1/2:ℝ) := by
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      simpa only [one_mul] using mul_le_mul' hl (le_refl (D g X (v pstar)))
    have hp : P ≤ nn D₀*R := by
      apply (hlowpair g F X pstar hg hH hQ').trans
      rw [← hform]
      exact mul_le_mul' (le_refl (nn D₀*nn F^(1/2:ℝ)*H g)) hDroot
    have hc : nn C+8 = nn (C+8) := by
      unfold nn
      rw [ENNReal.ofReal_add hC.le (by norm_num)]
      norm_num
    apply (add_le_add hs hf).trans
    rw [← add_mul,hc]
    have h := mul_le_mul' (le_refl (nn (C+8))) hp
    apply h.trans
    have hc' : nn ((C+8)*D₀)*R = nn (C+8)*(nn D₀*R) := by
      unfold nn
      rw [ENNReal.ofReal_mul (by positivity)]
      ac_rfl
    rw [← hc',hcoef]
    exact mul_le_mul' (le_add_left (le_refl (nn ((C+8)*D₀)))) (le_refl R)

#print axioms proposition_3_5

section lower_integration
attribute [local instance] instContinuousENormTensor_framework
private theorem signedBond_decomposition (S : Tensor) (hS : S.IsHermitian)
    (b : ℝ) (u J z : E) :
    contract (S+b•outer u u-outer u J) (distanceHessian z) =
      contract S (((1:Tensor)-outer u u)*distanceHessian z) -
      contract (outer u (J-b•u-applyTensor S u)) (distanceHessian z) := by
  have hs (i j : Fin 3) : S i j = S j i := by
    simpa using (congrFun (congrFun hS i) j).symm
  simp [contract, outer, applyTensor, Matrix.mul_apply, distanceHessian,
    Fin.sum_univ_succ, hs]
  <;> ring
private theorem signedBond_negative_majorant (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) (X u : E) :
    ∀ᵐ y, nn (-signedBond g X u y) ≤
      nn (negativeStress g X u y)+nn (absoluteRelativeFlux g X u y) := by
  filter_upwards [stress_posSemidef g F hg hH] with y hy
  have he := signedBond_decomposition (stress g y) hy.isHermitian (bondEnergy g y) u (bondFlux g y) (y-X)
  have hreal : -signedBond g X u y ≤ negativeStress g X u y+absoluteRelativeFlux g X u y := by
    unfold signedBond
    rw [he]
    unfold negativeStress absoluteRelativeFlux relativeFlux
    have h₁ := le_max_left (-contract (stress g y) (((1:Tensor)-outer u u)*distanceHessian (y-X))) 0
    have h₂ := le_abs_self (contract (outer u (bondFlux g y-bondEnergy g y•u-applyTensor (stress g y) u)) (distanceHessian (y-X)))
    linarith
  apply (ENNReal.ofReal_le_ofReal hreal).trans_eq
  exact ENNReal.ofReal_add (le_max_right _ _) (abs_nonneg _)
private theorem lower_negativeStress_measurable (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) (X u : E) :
    AEMeasurable (fun y => nn (negativeStress g X u y)) volume := by
  have hj := (bond_integrability_representatives g F hg hH).1
  have hs : AEStronglyMeasurable (stress g) volume := by
    apply hj.integral_prod_left.aestronglyMeasurable.congr
    filter_upwards [hj.prod_right_ae] with x hx
    exact integral_prod _ hx
  let ev (i j : Fin 3) : Tensor →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj i : Tensor →L[ℝ] (Fin 3 → ℝ))
  have he (i j : Fin 3) : AEMeasurable (fun y => stress g y i j) volume :=
    ((ev i j).continuous.comp_aestronglyMeasurable hs).aemeasurable
  have hunit : Measurable (fun y : E => unit (y-X)) := by
    unfold unit
    fun_prop
  have hh (i j : Fin 3) : Measurable (fun y : E => distanceHessian (y-X) i j) := by
    change Measurable (fun y : E => ‖y-X‖⁻¹ * ((1:Tensor) i j-unit (y-X) i*unit (y-X) j))
    exact ((measurable_id.sub measurable_const).norm.inv).mul
      (measurable_const.sub ((by fun_prop : Measurable (fun y : E => unit (y-X) i)).mul (by fun_prop : Measurable (fun y : E => unit (y-X) j))))
  have hm : AEMeasurable (fun y => contract (stress g y)
      (((1:Tensor)-outer u u)*distanceHessian (y-X))) volume := by
    unfold contract
    apply Finset.aemeasurable_fun_sum
    intro i hi
    apply Finset.aemeasurable_fun_sum
    intro j hj
    apply (he i j).mul
    apply Measurable.aemeasurable
    simp only [Matrix.mul_apply]
    apply Finset.measurable_fun_sum
    intro k hk
    exact measurable_const.mul (hh k j)

  exact ((hm.neg.max aemeasurable_const).ennreal_ofReal)

/-- (3.17) without pretending an extended signed integral is a Bochner real integral:
negative part finite and its mass at most positive mass plus the allowed error. -/
theorem proposition_3_5_lower : ∃ C : ℝ, 0 < C ∧ ∀ (g : Density) (F : ℝ) (X pstar : E),
    BoundedPhase g F → H g < ⊤ → D g X (v pstar) < ⊤ →
    (∫⁻ y, nn (-signedBond g X (v pstar) y)) < ⊤ ∧
    (∫⁻ y, nn (-signedBond g X (v pstar) y)) ≤
      (∫⁻ y, nn (signedBond g X (v pstar) y)) +
      nn C * nn F ^ (1 / 2 : ℝ) * H g *
        (nn (L (γ pstar)) * D g X (v pstar)) ^ (1 / 2 : ℝ) := by
  obtain ⟨C,hC,hbound⟩ := proposition_3_5
  refine ⟨C,hC,?_⟩
  intro g F X pstar hg hH hD
  have hn : (∫⁻ y, nn (-signedBond g X (v pstar) y)) ≤
      nn C * nn F ^ (1 / 2 : ℝ) * H g *
        (nn (L (γ pstar)) * D g X (v pstar)) ^ (1 / 2 : ℝ) := by
    apply (lintegral_mono_ae (signedBond_negative_majorant g F hg hH X (v pstar))).trans
    rw [lintegral_add_left' (lower_negativeStress_measurable g F hg hH X (v pstar))]
    exact hbound g F X pstar hg hH hD
  have hfin : nn C * nn F ^ (1/2:ℝ) * H g *
      (nn (L (γ pstar))*D g X (v pstar))^(1/2:ℝ) < ⊤ := by
    apply ENNReal.mul_lt_top
    · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)) hH
    · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD).ne
  refine ⟨lt_of_le_of_lt hn hfin,hn.trans ?_⟩
  exact le_add_left le_rfl

#print axioms proposition_3_5_lower
end lower_integration

end HFM.Static
