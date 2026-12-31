import HFM.Framework.StaticProposition35

/-! Common measurable bond factor in (3.15). The complement controls the
trace, whereas the flux has to be centered before taking absolute values. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology Matrix.Norms.Elementwise
namespace HFM.Static.CutBond
local instance : ContinuousENorm Tensor := SeminormedAddGroup.toContinuousENorm

structure CutFactor where
  val : E → ℝ → E → ℝ
  measurable : Measurable (fun q : E × (ℝ × E) => val q.1 q.2.1 q.2.2)
  nonneg : ∀ x θ r, 0 ≤ val x θ r
  le_one : ∀ x θ r, val x θ r ≤ 1

def CutFactor.compl (χ : CutFactor) : CutFactor where
  val x θ r := 1 - χ.val x θ r
  measurable := measurable_const.sub χ.measurable
  nonneg x θ r := sub_nonneg.mpr (χ.le_one x θ r)
  le_one x θ r := sub_le_self _ (χ.nonneg x θ r)

variable (χ : CutFactor)
def ws (g : Density) (x : E) (θ : ℝ) (r : E) := χ.val x θ r • bondStressIntegrand g x θ r
def wf (g : Density) (x : E) (θ : ℝ) (r : E) := χ.val x θ r • bondFluxIntegrand g x θ r
def stress (g : Density) (x : E) : Tensor :=
  ∫ θ in Set.Icc (0 : ℝ) 1, ∫ r, ws χ g x θ r
def bondEnergy (g : Density) (x : E) : ℝ := Matrix.trace (stress χ g x)
def bondFlux (g : Density) (x : E) : E :=
  ∫ θ in Set.Icc (0 : ℝ) 1, ∫ r, wf χ g x θ r
def relativeFlux (g : Density) (u x : E) : E :=
  bondFlux χ g x - bondEnergy χ g x • u - applyTensor (stress χ g x) u

def negativeStress (g : Density) (X u y : E) : ℝ :=
  max (-contract (stress χ g y) (((1 : Tensor) - outer u u) * distanceHessian (y - X))) 0
def absoluteRelativeFlux (g : Density) (X u y : E) : ℝ :=
  |contract (outer u (relativeFlux χ g u y)) (distanceHessian (y - X))|
def signedBond (g : Density) (X u y : E) : ℝ :=
  contract (stress χ g y + bondEnergy χ g y • outer u u - outer u (bondFlux χ g y))
    (distanceHessian (y - X))

theorem integrability (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) :
    Integrable (fun q : E × (ℝ × E) => ws χ g q.1 q.2.1 q.2.2)
      ((volume : Measure E).prod ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume)) ∧
    Integrable (fun q : E × (ℝ × E) => wf χ g q.1 q.2.1 q.2.2)
      ((volume : Measure E).prod ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume)) ∧
    (∀ᵐ x : E,
      IntegrableOn (fun θ : ℝ => ∫ r : E, ws χ g x θ r) (Set.Icc 0 1) ∧
      IntegrableOn (fun θ : ℝ => ∫ r : E, wf χ g x θ r) (Set.Icc 0 1) ∧
      ∀ᵐ θ ∂volume.restrict (Set.Icc (0 : ℝ) 1),
        Integrable (ws χ g x θ) ∧ Integrable (wf χ g x θ)) := by
  obtain ⟨hs₀,hf₀,_⟩ := bond_integrability_representatives g F hg hH
  have hs : Integrable (fun q : E × (ℝ × E) => ws χ g q.1 q.2.1 q.2.2)
      ((volume : Measure E).prod ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume)) := by
    apply hs₀.norm.mono' (χ.measurable.aestronglyMeasurable.smul hs₀.aestronglyMeasurable)
    filter_upwards with q
    change ‖χ.val q.1 q.2.1 q.2.2 • bondStressIntegrand g q.1 q.2.1 q.2.2‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (χ.nonneg _ _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.le_one _ _ _)
  have hf : Integrable (fun q : E × (ℝ × E) => wf χ g q.1 q.2.1 q.2.2)
      ((volume : Measure E).prod ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume)) := by
    apply hf₀.norm.mono' (χ.measurable.aestronglyMeasurable.smul hf₀.aestronglyMeasurable)
    filter_upwards with q
    change ‖χ.val q.1 q.2.1 q.2.2 • bondFluxIntegrand g q.1 q.2.1 q.2.2‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (χ.nonneg _ _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.le_one _ _ _)
  refine ⟨hs, hf, ?_⟩
  filter_upwards [hs.prod_right_ae, hf.prod_right_ae] with x hsx hfx
  refine ⟨hsx.integral_prod_left, hfx.integral_prod_left, ?_⟩
  filter_upwards [hsx.prod_right_ae, hfx.prod_right_ae] with θ hsθ hfθ
  exact ⟨hsθ, hfθ⟩

theorem stress_psd (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) :
    ∀ᵐ y, (stress χ g y).PosSemidef := by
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
  filter_upwards [(integrability χ g F hg hH).2.2] with x hx
  apply preserve _ _ hx.1
  filter_upwards [hx.2.2] with θ hθ
  exact preserve volume _ hθ.1 (Filter.Eventually.of_forall (fun r => (pointwise x θ r).smul (χ.nonneg x θ r)))

theorem trace_le (g : Density) (F : ℝ) (hg : BoundedPhase g F) (hH : H g < ⊤) :
    ∀ᵐ y, Matrix.trace (stress χ g y) ≤ HFM.Static.bondEnergy g y := by
  filter_upwards [(integrability χ g F hg hH).2.2, (integrability χ.compl g F hg hH).2.2,
    stress_psd χ.compl g F hg hH] with y hy hc hp
  have he : stress χ g y + stress χ.compl g y = HFM.Static.stress g y := by
    unfold stress HFM.Static.stress
    rw [← integral_add hy.1 hc.1]
    apply integral_congr_ae
    filter_upwards [hy.2.2,hc.2.2] with θ ht hu
    rw [← integral_add ht.1 hu.1]
    apply integral_congr_ae
    filter_upwards with r
    simp only [ws,CutFactor.compl,← add_smul,add_sub_cancel,one_smul]
  unfold HFM.Static.bondEnergy
  rw [← he, Matrix.trace_add]
  exact le_add_of_nonneg_right hp.trace_nonneg

def centeredBondKernel (g : Density) (u y : E) (θ : ℝ) (r : E) : E :=
  (2 * ‖r‖)⁻¹ • applyTensor ((1 : Tensor) + outer (unit r) (unit r))
    (((1-θ) * density g (y+(1-θ)•r)) •
      (current g (y-θ•r) - density g (y-θ•r) • u) +
     (θ * density g (y-θ•r)) •
      (current g (y+(1-θ)•r) - density g (y+(1-θ)•r) • u))

def centered (g : Density) (u y : E) (θ : ℝ) (r : E) :=
  χ.val y θ r • centeredBondKernel g u y θ r

theorem representation (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) (u : E) :
    ∀ᵐ y : E ∂volume,
      relativeFlux χ g u y =
        ∫ θ : ℝ in Set.Icc 0 1, ∫ r : E, centered χ g u y θ r := by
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
  have hkernel₀ (y : E) (θ : ℝ) (r : E) :
      centeredBondKernel g u y θ r =
        bondFluxIntegrand g y θ r - C (bondStressIntegrand g y θ r) := by
    have hs : ‖r‖^2 = ∑ i : Fin 3, r i * r i := by
      simpa [pow_two] using EuclideanSpace.real_norm_sq_eq r
    by_cases hr : r=0
    · subst r
      ext i
      simp [centeredBondKernel, bondFluxIntegrand, bondStressIntegrand, hC, applyTensor, outer, unit]
    · have hn : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
      ext i
      fin_cases i <;>
        simp [centeredBondKernel, bondFluxIntegrand, bondStressIntegrand,
          hC, applyTensor, Matrix.trace, outer, unit, Fin.sum_univ_succ, Matrix.one_apply]
      all_goals
        field_simp [hn]
        simp [Fin.sum_univ_succ] at hs
        rw [hs]
        ring

  have hkernel (y : E) (θ : ℝ) (r : E) :
      centered χ g u y θ r = wf χ g y θ r - C (ws χ g y θ r) := by
    rw [centered,hkernel₀,wf,ws,smul_sub,map_smul]
  filter_upwards [(integrability χ g F hg hH).2.2] with y hy
  have hCi : IntegrableOn (fun θ : ℝ => C (∫ r, ws χ g y θ r)) (Set.Icc 0 1) :=
    C.integrable_comp hy.1
  have hinner : ∀ᵐ θ ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      (∫ r, centered χ g u y θ r) =
        (∫ r, wf χ g y θ r) - C (∫ r, ws χ g y θ r) := by
    filter_upwards [hy.2.2] with θ hθ
    simp_rw [hkernel]
    calc
      _ = (∫ r, wf χ g y θ r) - (∫ r, C (ws χ g y θ r)) := integral_sub hθ.2 (C.integrable_comp hθ.1)
      _ = _ := congrArg (fun z => (∫ r, wf χ g y θ r) - z) (C.integral_comp_comm hθ.1)
  calc
    relativeFlux χ g u y = bondFlux χ g y - C (stress χ g y) := by
      rw [hC]
      dsimp [relativeFlux, bondEnergy]
      module
    _ = (∫ θ : ℝ in Set.Icc 0 1, ∫ r, wf χ g y θ r) -
        (∫ θ : ℝ in Set.Icc 0 1, C (∫ r, ws χ g y θ r)) := by
      exact congrArg (fun z => bondFlux χ g y - z) (C.integral_comp_comm hy.1).symm
    _ = ∫ θ : ℝ in Set.Icc 0 1,
        ((∫ r, wf χ g y θ r) - C (∫ r, ws χ g y θ r)) :=
      (integral_sub hy.2.1 hCi).symm
    _ = _ := integral_congr_ae (by filter_upwards [hinner] with θ hθ; exact hθ.symm)

theorem centered_flux_nested_majorant (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) (X u : E) :
    (∫⁻ y, nn (‖relativeFlux χ g u y‖ / ‖y-X‖)) ≤
      ∫⁻ y, ∫⁻ θ : ℝ in Set.Icc 0 1, ∫⁻ r,
        nn (‖centeredBondKernel g u y θ r‖ / ‖y-X‖) := by
  apply lintegral_mono_ae
  filter_upwards [representation χ g F hg hH u] with y hy
  rw [hy]
  have ho : nn (‖∫ θ : ℝ in Set.Icc 0 1, ∫ r, centered χ g u y θ r‖) ≤
      ∫⁻ θ : ℝ in Set.Icc 0 1, nn (‖∫ r, centered χ g u y θ r‖) := by
    simpa only [nn, ofReal_norm] using
      (enorm_integral_le_lintegral_enorm (fun θ : ℝ => ∫ r, centered χ g u y θ r)
        (μ := volume.restrict (Set.Icc (0:ℝ) 1)))
  have hi (θ : ℝ) : nn (‖∫ r, centered χ g u y θ r‖) ≤
      ∫⁻ r, nn (‖centeredBondKernel g u y θ r‖) := by
    refine le_trans (b := ∫⁻ r, nn (‖centered χ g u y θ r‖)) ?_ ?_
    · simpa only [nn, ofReal_norm] using
        (enorm_integral_le_lintegral_enorm (fun r => centered χ g u y θ r))
    apply lintegral_mono
    intro r
    apply ENNReal.ofReal_le_ofReal
    rw [centered,norm_smul,Real.norm_eq_abs,abs_of_nonneg (χ.nonneg _ _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.le_one _ _ _)
  have hb := ho.trans (lintegral_mono hi)
  have hw := mul_le_mul_left hb (nn (‖y-X‖⁻¹))
  simpa only [div_eq_mul_inv, nn, ENNReal.ofReal_mul (norm_nonneg _),
    lintegral_mul_const' _ _ ENNReal.ofReal_ne_top] using hw

end HFM.Static.CutBond
