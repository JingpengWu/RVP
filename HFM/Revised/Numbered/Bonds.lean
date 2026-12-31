import HFM.Revised.Numbered.BondKernel

/-! Proposition 3.6. The pair estimates of StaticProposition35 are applied
only after removing the cutoff by trace domination or a centered norm bound. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology Matrix.Norms.Elementwise
namespace HFM.Static.CutBond
local instance : ContinuousENorm Tensor := SeminormedAddGroup.toContinuousENorm

open Lean Elab Term in
elab "originalBond " n:ident : term => do
  return mkConst (mkPrivateNameCore `HFM.Framework.StaticProposition35 (`HFM.Static ++ n.getId))

private def bondEndpoints (θ : ℝ) (q : E × E) : E × E :=
  (q.1 - θ • q.2, q.1 + (1 - θ) • q.2)

private theorem centered_flux_endpoint_majorant (χ : CutFactor) (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) (X u : E) :
    (∫⁻ y, nn (‖relativeFlux χ g u y‖ / ‖y-X‖)) ≤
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
      nn (‖centeredBondKernel g u x θ r‖ / ‖x-X‖) ≤
        a (bondEndpoints θ (x,r)) * nn (‖r‖⁻¹) * nn (‖x-X‖⁻¹) := by
    have hb := (originalBond centered_kernel_norm_bound) g u x r θ hθ hn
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
    simp only [mul_comm, mul_left_comm]
  calc
    _ ≤ _ := centered_flux_nested_majorant χ g F hg hH X u
    _ ≤ ∫⁻ x : E, ∫⁻ θ : ℝ in Set.Icc 0 1, ∫⁻ r : E,
        a (bondEndpoints θ (x,r))*nn (‖r‖⁻¹)*nn (‖x-X‖⁻¹) := by
      apply lintegral_mono
      intro x
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
      exact lintegral_mono (fun r => hp x r θ hθ)
    _ = ∫⁻ y₁ : E, ∫⁻ y₂ : E, a (y₁,y₂)*B₀ (y₁-X) (y₂-X) :=
      (originalBond endpoint_pair_transport) a ha X
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [(finite_energy_representatives g F hg hH).1,
        (originalBond centered_current_speed) g F hg hH u] with y₁ hy₁ hc₁
      apply lintegral_mono_ae
      filter_upwards [(finite_energy_representatives g F hg hH).1,
        (originalBond centered_current_speed) g F hg hH u] with y₂ hy₂ hc₂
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
private theorem absolute_flux_endpoint_majorant (χ : CutFactor) (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) (X pstar : E) :
    (∫⁻ y, nn (absoluteRelativeFlux χ g X (v pstar) y)) ≤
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
  have hp (y : E) : absoluteRelativeFlux χ g X (v pstar) y ≤
      2 * (‖relativeFlux χ g (v pstar) y‖ / ‖y-X‖) := by
    have h := hcontract_bound (v pstar) (relativeFlux χ g (v pstar) y) (y-X)
    change |contract (outer (v pstar) (relativeFlux χ g (v pstar) y)) (distanceHessian (y-X))| ≤ _
    apply h.trans
    have hm : 2 * ‖v pstar‖ * ‖relativeFlux χ g (v pstar) y‖ ≤ 2 * ‖relativeFlux χ g (v pstar) y‖ := by
      nlinarith [mul_nonneg (norm_nonneg (relativeFlux χ g (v pstar) y)) (sub_nonneg.mpr (hv pstar))]
    simpa [div_eq_mul_inv, mul_assoc] using mul_le_mul_of_nonneg_right hm (inv_nonneg.mpr (norm_nonneg (y-X)))
  calc
    _ ≤ ∫⁻ y : E, nn (2 * (‖relativeFlux χ g (v pstar) y‖ / ‖y-X‖)) :=
      lintegral_mono (fun y => ENNReal.ofReal_le_ofReal (hp y))
    _ = nn 2 * (∫⁻ y : E, nn (‖relativeFlux χ g (v pstar) y‖ / ‖y-X‖)) := by
      simp_rw [nn, ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right (centered_flux_endpoint_majorant χ g F hg hH X (v pstar)) (nn 2)
private theorem negative_stress_high_pointwise (χ : CutFactor) (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) (X pstar : E)
    (hQ : 2 ≤ γ pstar) :
    ∀ᵐ y, nn (negativeStress χ g X (v pstar) y) ≤
      nn (HFM.Static.bondEnergy g y * α (unit (v pstar)) (y-X) / (2 * ‖y-X‖)) := by
  filter_upwards [stress_psd χ g F hg hH, trace_le χ g F hg hH] with y hS htr
  by_cases hy : y = X
  · have hz : contract (stress χ g X) (0 : Tensor) = 0 := by simp [contract]
    simp [negativeStress, hy, distanceHessian, nn, α, unit, hz]
  · have hmat := (originalBond P05_stress_matrix_majorant_high) (stress χ g y) hS (y-X) pstar
      (sub_ne_zero.mpr hy) hQ
    have htrace : 0 ≤ Matrix.trace (stress χ g y) := hS.trace_nonneg
    have hα : 0 ≤ α (unit (v pstar)) (y-X) := by unfold α; positivity
    apply ENNReal.ofReal_le_ofReal
    exact hmat.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right htr hα) (by positivity))

private theorem negative_stress_high_integral_le_angular (χ : CutFactor) (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) (X pstar : E) (hQ : 2 ≤ γ pstar) :
    (∫⁻ y, nn (negativeStress χ g X (v pstar) y)) ≤
      nn (1/2:ℝ) *
        (∫⁻ y₁ : E, ∫⁻ y₂ : E, nn (density g y₁) * nn (density g y₂) *
          (nn (‖y₁-y₂‖⁻¹) * (∫⁻ θ : ℝ in Set.Icc 0 1,
            nn (α (unit (v pstar)) (segment y₁ y₂ θ-X) / ‖segment y₁ y₂ θ-X‖)))) := by
  let φ : E → ℝ := fun y => α (unit (v pstar)) (y-X) / ‖y-X‖
  have hφ : Measurable φ := by
    dsimp [φ, α, unit, dot]
    fun_prop
  have hpoint := negative_stress_high_pointwise χ g F hg hH X pstar hQ
  have henergy : ∀ᵐ y, 0 ≤ HFM.Static.bondEnergy g y := by
    filter_upwards [(originalBond stress_posSemidef) g F hg hH] with y hy
    exact hy.trace_nonneg
  have hsplit : ∀ᵐ y,
      nn (HFM.Static.bondEnergy g y * φ y / 2) =
        nn (HFM.Static.bondEnergy g y) * nn (φ y) * nn (1/2:ℝ) := by
    filter_upwards [henergy] with y he
    have hα : 0 ≤ α (unit (v pstar)) (y-X) := by unfold α; positivity
    have hreal : HFM.Static.bondEnergy g y * α (unit (v pstar)) (y-X) / (2 * ‖y-X‖) =
        HFM.Static.bondEnergy g y * φ y / 2 := by
      by_cases hy : y = X
      · simp [φ, hy, α]
      · dsimp [φ]
        field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)]
    have hφnonneg : 0 ≤ φ y := by
      dsimp [φ]
      exact div_nonneg hα (norm_nonneg _)
    change nn (HFM.Static.bondEnergy g y * φ y / 2) = _
    unfold nn
    rw [show HFM.Static.bondEnergy g y * φ y / 2 = (HFM.Static.bondEnergy g y * φ y) * (1/2) by ring,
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
            ENNReal.ofReal ((1/2:ℝ) * density g y₁ * density g y₂) := by congr 1; ring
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
    _ ≤ ∫⁻ y, nn (HFM.Static.bondEnergy g y * φ y / 2) := by
      apply lintegral_mono_ae
      filter_upwards [hpoint,henergy,hsplit] with y hp he hs
      have hreal : HFM.Static.bondEnergy g y * α (unit (v pstar)) (y-X) / (2 * ‖y-X‖) =
          HFM.Static.bondEnergy g y * φ y / 2 := by
        by_cases hy : y = X
        · simp [φ, hy, α]
        · dsimp [φ]
          field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)]
      have hnn : nn (HFM.Static.bondEnergy g y * α (unit (v pstar)) (y-X) / (2 * ‖y-X‖)) =
          nn (HFM.Static.bondEnergy g y * φ y / 2) := congrArg nn hreal
      rw [hs]
      exact hp.trans_eq (hnn.trans hs)
    _ = nn (1/2:ℝ) * (∫⁻ y, nn (HFM.Static.bondEnergy g y) * nn (φ y)) := by
      rw [← lintegral_const_mul' (nn (1/2:ℝ)) _ ENNReal.ofReal_ne_top]
      apply lintegral_congr_ae
      filter_upwards [hsplit] with y hy
      rw [hy]
      ac_rfl
    _ ≤ _ := by
      rw [(originalBond bondEnergy_weighted_endpoint) g F hg hH φ hφ]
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

private theorem negative_stress_high_squared : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ (χ : CutFactor) (g : Density) (F : ℝ) (X pstar : E), BoundedPhase g F → H g < ⊤ → 2 ≤ γ pstar →
      (∫⁻ y, nn (negativeStress χ g X (v pstar) y))^2 ≤
        (H g)^2 * (nn (C₁ * Real.log (2 / (γ pstar)⁻¹)) *
          (nn (C₂*F) * D g X (v pstar))) := by
  obtain ⟨C₁,hC₁,h34⟩ := lemma_3_4
  obtain ⟨C₂,hC₂,hsensitive⟩ := (originalBond sensitive_integral_high)
  refine ⟨C₁,C₂,hC₁,hC₂,?_⟩
  intro χ g F X pstar hg hH hQ
  have hdir := (originalBond P05_relativistic_direction_comparison) pstar hQ
  have hst := negative_stress_high_integral_le_angular χ g F hg hH X pstar hQ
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
      (originalBond shifted_angular_density_cauchy) g F hg hH _ X
    _ ≤ _ := mul_le_mul_right
      (((originalBond shifted_angular_lemma34) g F hg _ X _ C₁ h34 hdir.1 hdir.2.1 hdir.2.2.1).trans
        (mul_le_mul_right (hsensitive g F X pstar hg hH hQ) _)) _

private theorem high_absolute_relative_flux_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : CutFactor) (g : Density) (F : ℝ) (X pstar : E),
    BoundedPhase g F → H g < ⊤ → 2 ≤ γ pstar →
    (∫⁻ y, nn (absoluteRelativeFlux χ g X (v pstar) y)) ≤
      nn C*nn F^(1/2:ℝ)*H g*(nn (L (γ pstar))*D g X (v pstar))^(1/2:ℝ) := by
  obtain ⟨C,hC,hpair⟩ := (originalBond high_relative_speed_pair_bound)
  refine ⟨4*C, by positivity, ?_⟩
  intro χ g F X pstar hg hH hQ
  have h := absolute_flux_endpoint_majorant χ g F hg hH X pstar
  rw [(originalBond symmetric_relative_speed_pair) g F hg X (v pstar)] at h
  apply h.trans
  have hp := mul_le_mul' (le_refl (nn 2*2)) (hpair g F X pstar hg hH hQ)
  have hc : nn (4*C) = nn 2*2*nn C := by
    unfold nn
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
    norm_num
  rw [hc]
  simpa only [mul_assoc] using hp

private theorem low_absolute_flux_pair_majorant (χ : CutFactor) (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) (X pstar : E) :
    (∫⁻ y, nn (absoluteRelativeFlux χ g X (v pstar) y)) ≤
      8*(∫⁻ y₁ : E, ∫⁻ y₂ : E, ρ (g y₁)*ρ (g y₂)*B₀ (y₁-X) (y₂-X)) := by
  have h := absolute_flux_endpoint_majorant χ g F hg hH X pstar
  rw [(originalBond symmetric_relative_speed_pair) g F hg X (v pstar)] at h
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
      have hp := mul_le_mul' (mul_le_mul' ((originalBond low_relative_speed_density) g F hg y₁ pstar)
        (le_refl (ρ (g y₂)))) (le_refl (B₀ (y₁-X) (y₂-X)))
      simpa only [mul_assoc] using hp
    _ = _ := by
      simp_rw [lintegral_const_mul' (2:ℝ≥0∞) _ (by norm_num)]
      norm_num [nn]
      ring

private theorem low_negative_stress_pair_majorant : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : CutFactor) (g : Density) (F : ℝ) (X pstar : E),
    BoundedPhase g F → H g < ⊤ → γ pstar < 2 →
    (∫⁻ y, nn (negativeStress χ g X (v pstar) y)) ≤
      nn C*(∫⁻ y₁ : E, ∫⁻ y₂ : E, ρ (g y₁)*ρ (g y₂)*B₀ (y₁-X) (y₂-X)) := by
  obtain ⟨C,hC,hmat⟩ := (originalBond P05_stress_matrix_majorant_low)
  refine ⟨C, hC, ?_⟩
  intro χ g F X pstar hg hH hQ
  have hγ : 1 ≤ γ pstar := by
    unfold γ HFM.gamma HFM.bracket
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖pstar‖])
  calc
    _ ≤ ∫⁻ y, nn C*nn (HFM.Static.bondEnergy g y/‖y-X‖) := by
      apply lintegral_mono_ae
      filter_upwards [stress_psd χ g F hg hH, trace_le χ g F hg hH] with y hy htr
      have hp : negativeStress χ g X (v pstar) y ≤ C*(HFM.Static.bondEnergy g y/‖y-X‖) := by
        by_cases he : y=X
        · simp [negativeStress,he,distanceHessian,unit,contract]
        · refine le_trans (b := C*(Matrix.trace (stress χ g y)/‖y-X‖)) ?_
            (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htr (norm_nonneg _)) hC.le)
          simpa only [negativeStress,div_eq_mul_inv,mul_assoc] using
            hmat (stress χ g y) hy (y-X) pstar (sub_ne_zero.mpr he) hγ hQ
      calc
        _ ≤ nn (C*(HFM.Static.bondEnergy g y/‖y-X‖)) := ENNReal.ofReal_le_ofReal hp
        _ = _ := by unfold nn; rw [ENNReal.ofReal_mul hC.le]
    _ = nn C*(nn (1/2:ℝ)*(∫⁻ y₁ : E, ∫⁻ y₂ : E,
        ρ (g y₁)*ρ (g y₂)*B₀ (y₁-X) (y₂-X))) := by
      rw [lintegral_const_mul' (nn C) _ ENNReal.ofReal_ne_top,(originalBond bond_energy_inverse_radius_pair) g F hg hH X]
    _ ≤ _ := by
      apply mul_le_mul' le_rfl
      have hc : nn (1/2:ℝ) ≤ 1 := by norm_num [nn]
      simpa only [one_mul] using mul_le_mul' hc (le_refl (∫⁻ y₁ : E, ∫⁻ y₂ : E,
        ρ (g y₁)*ρ (g y₂)*B₀ (y₁-X) (y₂-X)))

private theorem high_negative_stress_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : CutFactor) (g : Density) (F : ℝ) (X pstar : E),
    BoundedPhase g F → H g < ⊤ → 2 ≤ γ pstar →
    (∫⁻ y, nn (negativeStress χ g X (v pstar) y)) ≤
      nn C*nn F^(1/2:ℝ)*H g*(nn (L (γ pstar))*D g X (v pstar))^(1/2:ℝ) := by
  obtain ⟨A,B,hA,hB,hbound⟩ := negative_stress_high_squared
  refine ⟨(A*B)^(1/2:ℝ), by positivity, ?_⟩
  intro χ g F X pstar hg hH hQ
  have hF : 0 ≤ F := (hg.nonneg 0 0).trans (hg.bound 0 0)
  have hL : 0 ≤ L (γ pstar) := (by have h := (originalBond P05_relativistic_direction_comparison) pstar hQ; linarith [h.2.2.2.2.1])
  have h := ENNReal.rpow_le_rpow (hbound χ g F X pstar hg hH hQ) (by norm_num : (0:ℝ)≤1/2)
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
  have hdir := (originalBond P05_relativistic_direction_comparison) pstar hQ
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

private theorem whole_space : ∃ C : ℝ, 0 < C ∧ ∀ (χ : CutFactor) (g : Density) (F : ℝ) (X pstar : E),
    BoundedPhase g F → H g < ⊤ → D g X (v pstar) < ⊤ →
    (∫⁻ y, nn (negativeStress χ g X (v pstar) y)) +
      (∫⁻ y, nn (absoluteRelativeFlux χ g X (v pstar) y)) ≤
      nn C * nn F ^ (1 / 2 : ℝ) * H g *
        (nn (L (γ pstar)) * D g X (v pstar)) ^ (1 / 2 : ℝ) := by
  obtain ⟨A,hA,hstress⟩ := high_negative_stress_bound
  obtain ⟨B,hB,hflux⟩ := high_absolute_relative_flux_bound
  obtain ⟨C,hC,hlowstress⟩ := low_negative_stress_pair_majorant
  obtain ⟨D₀,hD,hlowpair⟩ := (originalBond low_density_pair_bound)
  refine ⟨A+B+(C+8)*D₀, by positivity, ?_⟩
  intro χ g F X pstar hg hH hDfin
  let R : ℝ≥0∞ := nn F^(1/2:ℝ)*H g*(nn (L (γ pstar))*D g X (v pstar))^(1/2:ℝ)
  have hform (K : ℝ≥0∞) : K*nn F^(1/2:ℝ)*H g*(nn (L (γ pstar))*D g X (v pstar))^(1/2:ℝ)=K*R := by
    dsimp [R]
    ac_rfl
  rw [hform]
  have hcoef : nn (A+B+(C+8)*D₀) = nn (A+B)+nn ((C+8)*D₀) := by
    unfold nn
    exact ENNReal.ofReal_add (by positivity) (by positivity)
  by_cases hQ : 2 ≤ γ pstar
  · have hs := hstress χ g F X pstar hg hH hQ
    have hf := hflux χ g F X pstar hg hH hQ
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
    have hs : (∫⁻ y, nn (negativeStress χ g X (v pstar) y)) ≤ nn C*P :=
      hlowstress χ g F X pstar hg hH hQ'
    have hf : (∫⁻ y, nn (absoluteRelativeFlux χ g X (v pstar) y)) ≤ 8*P :=
      low_absolute_flux_pair_majorant χ g F hg hH X pstar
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

private theorem signedBond_negative_majorant (χ : CutFactor) (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) (X u : E) :
    ∀ᵐ y, nn (-signedBond χ g X u y) ≤
      nn (negativeStress χ g X u y)+nn (absoluteRelativeFlux χ g X u y) := by
  filter_upwards [stress_psd χ g F hg hH] with y hy
  have he := (originalBond signedBond_decomposition) (stress χ g y) hy.isHermitian (bondEnergy χ g y) u (bondFlux χ g y) (y-X)
  have hreal : -signedBond χ g X u y ≤ negativeStress χ g X u y+absoluteRelativeFlux χ g X u y := by
    unfold signedBond
    rw [he]
    unfold negativeStress absoluteRelativeFlux relativeFlux
    have h₁ := le_max_left (-contract (stress χ g y) (((1:Tensor)-outer u u)*distanceHessian (y-X))) 0
    have h₂ := le_abs_self (contract (outer u (bondFlux χ g y-bondEnergy χ g y•u-applyTensor (stress χ g y) u)) (distanceHessian (y-X)))
    linarith
  apply (ENNReal.ofReal_le_ofReal hreal).trans_eq
  exact ENNReal.ofReal_add (le_max_right _ _) (abs_nonneg _)
private theorem lower_negativeStress_measurable (χ : CutFactor) (g : Density) (F : ℝ)
    (hg : BoundedPhase g F) (hH : H g < ⊤) (X u : E) :
    AEMeasurable (fun y => nn (negativeStress χ g X u y)) volume := by
  have hj := (integrability χ g F hg hH).1
  have hs : AEStronglyMeasurable (stress χ g) volume := by
    apply hj.integral_prod_left.aestronglyMeasurable.congr
    filter_upwards [hj.prod_right_ae] with x hx
    exact integral_prod _ hx
  let ev (i j : Fin 3) : Tensor →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj i : Tensor →L[ℝ] (Fin 3 → ℝ))
  have he (i j : Fin 3) : AEMeasurable (fun y => stress χ g y i j) volume :=
    ((ev i j).continuous.comp_aestronglyMeasurable hs).aemeasurable
  have hunit : Measurable (fun y : E => unit (y-X)) := by
    unfold unit
    fun_prop
  have hh (i j : Fin 3) : Measurable (fun y : E => distanceHessian (y-X) i j) := by
    change Measurable (fun y : E => ‖y-X‖⁻¹ * ((1:Tensor) i j-unit (y-X) i*unit (y-X) j))
    exact ((measurable_id.sub measurable_const).norm.inv).mul
      (measurable_const.sub ((by fun_prop : Measurable (fun y : E => unit (y-X) i)).mul (by fun_prop : Measurable (fun y : E => unit (y-X) j))))
  have hm : AEMeasurable (fun y => contract (stress χ g y)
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
/-- (3.16) and (3.17), with the latter in extended integral form. The
negative part is finite even when the positive part is infinite. -/
theorem proposition_3_6 : ∃ C : ℝ, 0 < C ∧ ∀ (χ : CutFactor) (Ω : Set E) (g : Density) (F : ℝ) (X pstar : E),
    BoundedPhase g F → H g < ⊤ → D g X (v pstar) < ⊤ →
    (∫⁻ y in Ω, nn (negativeStress χ g X (v pstar) y)) +
      (∫⁻ y in Ω, nn (absoluteRelativeFlux χ g X (v pstar) y)) ≤
      nn C * nn F ^ (1 / 2 : ℝ) * H g *
        (nn (L (γ pstar)) * D g X (v pstar)) ^ (1 / 2 : ℝ) ∧
    (∫⁻ y in Ω, nn (-signedBond χ g X (v pstar) y)) < ⊤ ∧
    (∫⁻ y in Ω, nn (-signedBond χ g X (v pstar) y)) ≤
      (∫⁻ y in Ω, nn (signedBond χ g X (v pstar) y)) +
      nn C * nn F ^ (1 / 2 : ℝ) * H g *
        (nn (L (γ pstar)) * D g X (v pstar)) ^ (1 / 2 : ℝ) := by
  obtain ⟨C,hC,hbound⟩ := whole_space
  refine ⟨C,hC,?_⟩
  intro χ Ω g F X pstar hg hH hD
  have hn : (∫⁻ y, nn (-signedBond χ g X (v pstar) y)) ≤
      nn C * nn F ^ (1 / 2 : ℝ) * H g *
        (nn (L (γ pstar)) * D g X (v pstar)) ^ (1 / 2 : ℝ) := by
    apply (lintegral_mono_ae (signedBond_negative_majorant χ g F hg hH X (v pstar))).trans
    rw [lintegral_add_left' (lower_negativeStress_measurable χ g F hg hH X (v pstar))]
    exact hbound χ g F X pstar hg hH hD
  have hfin : nn C * nn F ^ (1/2:ℝ) * H g *
      (nn (L (γ pstar))*D g X (v pstar))^(1/2:ℝ) < ⊤ := by
    apply ENNReal.mul_lt_top
    · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)) hH
    · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD).ne
  have hr : (∫⁻ y in Ω, nn (-signedBond χ g X (v pstar) y)) ≤
      ∫⁻ y, nn (-signedBond χ g X (v pstar) y) :=
    lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
  refine ⟨?_,lt_of_le_of_lt (hr.trans hn) hfin,(hr.trans hn).trans ?_⟩
  · exact (add_le_add (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl))
      (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl))).trans
      (hbound χ g F X pstar hg hH hD)
  exact le_add_left le_rfl

end HFM.Static.CutBond
