import HFM.Framework.Estimates
noncomputable section
open MeasureTheory Filter
open scoped ENNReal BigOperators Topology
namespace HFM.Evolution.RevisedUniform
private theorem spatial_test_transport (W : Weights) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀) (Z : Characteristics .relativistic T f₀ f)
    (t : ℝ) (ht : t ∈ times T) (φ : Space → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ x : Space, ∫⁻ p : Space, φ x * ENNReal.ofReal (f t (x,p))) =
      ∫⁻ z : Phase, φ (Z.flow t z).1 * ENNReal.ofReal (f₀ z) := by
  have hval (z : Phase) : f t z = f₀ ((Z.flow t).symm z) := by
    have hh := Z.transport t ht ((Z.flow t).symm z)
    simpa only [MeasurableEquiv.apply_symm_apply] using hh
  have hm : Measurable (f t) := by
    have hh := h₀.1.continuous.measurable.comp (Z.flow t).symm.measurable
    have heq : f t = f₀ ∘ (Z.flow t).symm := funext hval
    rw [heq]
    exact hh
  have hh : Measurable (fun z : Phase => φ z.1 * ENNReal.ofReal (f t z)) :=
    (hφ.comp measurable_fst).mul hm.ennreal_ofReal
  rw [← lintegral_prod _ hh.aemeasurable]
  have he := (Z.preserve t ht).lintegral_comp_emb (Z.flow t).measurableEmbedding
    (fun z : Phase => φ z.1 * ENNReal.ofReal (f t z))
  simpa only [Z.transport t ht, Measure.volume_eq_prod] using he.symm
theorem local_mass_value_uniform
    (W : Weights) (B H R a₀ : ℝ)
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hR : 0 < R)
    (ha₀ : 1 < a₀) (ha : a₀ ≤ min W.a 2) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution),
        T ≤ H → InitialData W f₀ → LocalClassical W .relativistic f₀ T f →
        (∀ z, |f₀ z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
        ∀ t ∈ times T, ∀ c : Space,
          ∫⁻ x in Metric.ball c R, densityEN f t x ≤
            ENNReal.ofReal (C * wZero a₀ c) := by
  classical
  have hbr (x : Space) : 1 ≤ bracket x ∧ ‖x‖ ≤ bracket x ∧ bracket x ≤ 1+‖x‖ := by
    have hs := Real.sq_sqrt (show 0 ≤ 1+‖x‖^2 by positivity)
    have hp := Real.sqrt_nonneg (1+‖x‖^2)
    dsimp [bracket]
    constructor
    · nlinarith [sq_nonneg ‖x‖]
    · constructor <;> nlinarith [norm_nonneg x]
  have hcomp (D : ℝ) (hD : 0 ≤ D) (x y : Space) (hxy : ‖y-x‖ ≤ D) :
      wZero a₀ y ≤ (D+2)^a₀ * wZero a₀ x := by
    have hc : 0 < D+2 := by linarith
    have hn : ‖x‖ ≤ ‖y‖+D := by
      have hh := norm_le_insert' x y
      rw [norm_sub_rev] at hh
      linarith
    have hbxy : bracket x ≤ (D+2)*bracket y := by
      nlinarith [(hbr x).2.2,(hbr y).1,(hbr y).2.1]
    have hb : bracket x / (D+2) ≤ bracket y := (div_le_iff₀ hc).mpr (by simpa only [mul_comm] using hbxy)
    have hh := Real.rpow_le_rpow_of_nonpos (div_pos (by linarith [(hbr x).1]) hc) hb
      (show -a₀ ≤ 0 by linarith)
    rw [Real.div_rpow (by linarith [(hbr x).1]) hc.le, Real.rpow_neg hc.le, div_inv_eq_mul] at hh
    simpa only [wZero,mul_comm] using hh
  have hweight (x : Space) : spatialWeight W x ≤ wZero a₀ x := by
    have hb : 1 ≤ bracket x := (hbr x).1
    have hp : bracket x ^ (-W.a) ≤ bracket x ^ (-a₀) :=
      Real.rpow_le_rpow_of_exponent_le hb (by linarith [le_trans ha (min_le_left _ _)])
    have hl : 1 ≤ logWeight (bracket x) := by
      dsimp [logWeight]; linarith [Real.log_nonneg hb]
    have hlog : logWeight (bracket x) ^ (-W.sigma) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr W.sigma_nonneg)
    unfold spatialWeight wZero
    calc
      _ ≤ bracket x ^ (-W.a) * 1 := mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg (by linarith) _)
      _ ≤ _ := by simpa using hp
  have hm : Integrable (momentumWeight W) := by
    change Integrable (fun p : Space => gamma p ^ (-W.b))
    simpa [momentumWeight,HFM.Static.γ,HFM.Static.L] using
      HFM.Static.polynomial_log_tail_integrable W.b 0 W.b_gt (le_refl 0)
  let J : ℝ≥0∞ := ∫⁻ p : Space, ENNReal.ofReal (momentumWeight W p)
  have hmm : Measurable (momentumWeight W) := by unfold momentumWeight gamma bracket; fun_prop
  have hJ : J ≠ ⊤ := by
    have hh := hm.hasFiniteIntegral
    have he : (fun p : Space => ENNReal.ofReal (momentumWeight W p)) =
        fun p => ‖momentumWeight W p‖ₑ := by
      funext p
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ momentumWeight W p by unfold momentumWeight gamma bracket; positivity)]
    dsimp [J]
    rw [he]
    exact ne_of_lt hh
  let r := R+H
  have hr : 0 < r := by dsimp [r]; linarith
  let V : ℝ≥0∞ := volume (Metric.ball (0 : Space) r)
  have hV : V ≠ ⊤ := measure_ball_ne_top
  let E : ℝ := (r+2)^a₀
  have hE : 0 ≤ E := Real.rpow_nonneg (by linarith) _
  let C : ℝ := B*E*V.toReal*J.toReal
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro f₀ T f hTH h₀ hf hinit
  have hdatum (z : Phase) : f₀ z ≤ B * wZero a₀ z.1 * momentumWeight W z.2 := by
    exact ((le_abs_self _).trans (hinit z)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hweight z.1) hB) (by unfold momentumWeight gamma bracket; positivity))
  obtain ⟨Z,_⟩ := classical_characteristics W .relativistic f₀ T f h₀ hf
  intro t ht c
  have hbc : 0 ≤ B*E*wZero a₀ c := mul_nonneg (mul_nonneg hB hE) (Real.rpow_nonneg (by linarith [(hbr c).1]) _)
  let φ : Space → ℝ≥0∞ := (Metric.ball c R).indicator (fun _ => 1)
  have he := spatial_test_transport W f₀ T f h₀ Z t ht φ (measurable_const.indicator measurableSet_ball)
  have hlhs : (∫⁻ x in Metric.ball c R, densityEN f t x) =
      ∫⁻ z : Phase, φ (Z.flow t z).1 * ENNReal.ofReal (f₀ z) := by
    rw [← he]
    rw [← lintegral_indicator measurableSet_ball]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ Metric.ball c R
    · simp [φ,hx,densityEN,HFM.Static.ρ,HFM.Static.mom,HFM.Static.nn]
    · simp [φ,hx]
  rw [hlhs]
  have hdom (z : Phase) : φ (Z.flow t z).1 * ENNReal.ofReal (f₀ z) ≤
      ENNReal.ofReal (B*E*wZero a₀ c) *
      (Metric.ball c r).indicator (fun _ : Space => (1 : ℝ≥0∞)) z.1 *
      ENNReal.ofReal (momentumWeight W z.2) := by
    by_cases hx : (Z.flow t z).1 ∈ Metric.ball c R
    · have hODE (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) t) :
          HasDerivWithinAt (fun r => (Z.flow r z).1) (velocity .relativistic (Z.flow u z).2) (Set.Icc 0 t) u :=
        (Z.position u ⟨hu.1,hu.2.trans_lt ht.2⟩ z).mono (fun _ hv => hv.1)
      have hd := norm_image_sub_le_of_norm_deriv_le_segment' hODE
        (fun u _ => HFM.F04Velocity.norm_velocity_relativistic_le_one (Z.flow u z).2) t ⟨ht.1,le_rfl⟩
      rw [Z.initial z] at hd
      have hdist : dist z.1 c < r := by
        have hn := dist_triangle z.1 (Z.flow t z).1 c
        have hdc : dist (Z.flow t z).1 c < R := hx
        have hdz : dist z.1 (Z.flow t z).1 ≤ t := by
          simpa only [dist_eq_norm,norm_sub_rev,one_mul,sub_zero] using hd
        dsimp [r]
        linarith [ht.2]
      have hw := hcomp r hr.le c z.1 (by simpa only [dist_eq_norm] using hdist.le)
      have hfd : f₀ z ≤ (B*E*wZero a₀ c) * momentumWeight W z.2 := by
        apply (hdatum z).trans
        have hmnon : 0 ≤ momentumWeight W z.2 := by unfold momentumWeight gamma bracket; positivity
        calc
          _ ≤ (B*(E*wZero a₀ c))*momentumWeight W z.2 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hw hB) hmnon
          _ = _ := by ring
      have hmem : z.1 ∈ Metric.ball c r := hdist
      simp only [φ,Set.indicator_of_mem hx,one_mul,Set.indicator_of_mem hmem,mul_one]
      rw [← ENNReal.ofReal_mul hbc]
      exact ENNReal.ofReal_le_ofReal hfd
    · simp [φ,hx]
  calc
    _ ≤ ∫⁻ z : Phase, ENNReal.ofReal (B*E*wZero a₀ c) *
        (Metric.ball c r).indicator (fun _ : Space => (1 : ℝ≥0∞)) z.1 * ENNReal.ofReal (momentumWeight W z.2) :=
      lintegral_mono hdom
    _ = ENNReal.ofReal (B*E*wZero a₀ c) * volume (Metric.ball c r) * J := by
      rw [Measure.volume_eq_prod]
      have hh := lintegral_prod_mul
        (μ := (volume : Measure Space)) (ν := (volume : Measure Space))
        (f := fun x : Space => ENNReal.ofReal (B*E*wZero a₀ c) * (Metric.ball c r).indicator (fun _ => 1) x)
        (g := fun p : Space => ENNReal.ofReal (momentumWeight W p))
        (measurable_const.mul (measurable_const.indicator measurableSet_ball)).aemeasurable
        hmm.ennreal_ofReal.aemeasurable
      rw [lintegral_const_mul _ (measurable_const.indicator measurableSet_ball),
        lintegral_indicator measurableSet_ball] at hh
      simpa only [lintegral_one,Measure.restrict_apply_univ,J] using hh
    _ = ENNReal.ofReal (C*wZero a₀ c) := by
      have hv : volume (Metric.ball c r) = V := by dsimp [V]; simp only [EuclideanSpace.volume_ball_fin_three]
      rw [hv,← ENNReal.ofReal_toReal hV,← ENNReal.ofReal_toReal hJ]
      rw [← ENNReal.ofReal_mul hbc,← ENNReal.ofReal_mul (mul_nonneg hbc ENNReal.toReal_nonneg)]
      congr 1
      dsimp [C]
      ring

theorem far_density_value_uniform
    (W : Weights) (B H : ℝ) (hB : 0 ≤ B) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution),
        T ≤ H → InitialData W f₀ → LocalClassical W .relativistic f₀ T f →
        (∀ z, |f₀ z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
        ∀ t ∈ times T, ∀ x : Space,
          ∫⁻ y in {y : Space | 1 ≤ ‖x-y‖},
            densityEN f t y / ENNReal.ofReal (‖x-y‖^2) ≤
              ENNReal.ofReal C := by
  let a₀ := (1 + min W.a 2)/2
  have ham : 1 < min W.a 2 := lt_min W.a_gt (by norm_num)
  have ha₀ : 1 < a₀ := by dsimp [a₀]; linarith
  have ha : a₀ ≤ min W.a 2 := by dsimp [a₀]; linarith

  classical
  have hbr (x : Space) : 1 ≤ bracket x ∧ ‖x‖ ≤ bracket x ∧ bracket x ≤ 1+‖x‖ := by
    have hs := Real.sq_sqrt (show 0 ≤ 1+‖x‖^2 by positivity)
    have hp := Real.sqrt_nonneg (1+‖x‖^2)
    dsimp [bracket]
    constructor
    · nlinarith [sq_nonneg ‖x‖]
    · constructor <;> nlinarith [norm_nonneg x]
  have hcomp (D : ℝ) (hD : 0 ≤ D) (x y : Space) (hxy : ‖y-x‖ ≤ D) :
      wZero a₀ y ≤ (D+2)^a₀ * wZero a₀ x := by
    have hc : 0 < D+2 := by linarith
    have hn : ‖x‖ ≤ ‖y‖+D := by
      have hh := norm_le_insert' x y
      rw [norm_sub_rev] at hh
      linarith
    have hbxy : bracket x ≤ (D+2)*bracket y := by
      nlinarith [(hbr x).2.2,(hbr y).1,(hbr y).2.1]
    have hb : bracket x / (D+2) ≤ bracket y := (div_le_iff₀ hc).mpr (by simpa only [mul_comm] using hbxy)
    have hh := Real.rpow_le_rpow_of_nonpos (div_pos (by linarith [(hbr x).1]) hc) hb
      (show -a₀ ≤ 0 by linarith)
    rw [Real.div_rpow (by linarith [(hbr x).1]) hc.le, Real.rpow_neg hc.le, div_inv_eq_mul] at hh
    simpa only [wZero,mul_comm] using hh
  have hweight (x : Space) : spatialWeight W x ≤ wZero a₀ x := by
    have hb : 1 ≤ bracket x := (hbr x).1
    have hp : bracket x ^ (-W.a) ≤ bracket x ^ (-a₀) :=
      Real.rpow_le_rpow_of_exponent_le hb (by linarith [le_trans ha (min_le_left _ _)])
    have hl : 1 ≤ logWeight (bracket x) := by
      dsimp [logWeight]; linarith [Real.log_nonneg hb]
    have hlog : logWeight (bracket x) ^ (-W.sigma) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr W.sigma_nonneg)
    unfold spatialWeight wZero
    calc
      _ ≤ bracket x ^ (-W.a) * 1 := mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg (by linarith) _)
      _ ≤ _ := by simpa using hp
  have hm : Integrable (momentumWeight W) := by
    change Integrable (fun p : Space => gamma p ^ (-W.b))
    simpa [momentumWeight,HFM.Static.γ,HFM.Static.L] using
      HFM.Static.polynomial_log_tail_integrable W.b 0 W.b_gt (le_refl 0)
  let J : ℝ≥0∞ := ∫⁻ p : Space, ENNReal.ofReal (momentumWeight W p)
  have hmm : Measurable (momentumWeight W) := by unfold momentumWeight gamma bracket; fun_prop
  have hJ : J ≠ ⊤ := by
    have hh := hm.hasFiniteIntegral
    have he : (fun p : Space => ENNReal.ofReal (momentumWeight W p)) =
        fun p => ‖momentumWeight W p‖ₑ := by
      funext p
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ momentumWeight W p by unfold momentumWeight gamma bracket; positivity)]
    dsimp [J]
    rw [he]
    exact ne_of_lt hh

  let A : Weights := { a := a₀, b := W.b, sigma := 0, a_gt := ha₀, b_gt := W.b_gt, sigma_nonneg := le_rfl }
  let K : ℝ := |8 * Real.pi * ∫ r in Set.Ici (0 : ℝ), spatialProfile A r|
  let D : ℝ := (1+H)^2
  have hD : 0 ≤ D := sq_nonneg _
  have hK : 0 ≤ K := abs_nonneg _
  refine ⟨D*B*K*J.toReal,by positivity,?_⟩
  intro f₀ T f hTH h₀ hf hinit
  have hdatum (z : Phase) : f₀ z ≤ B * wZero a₀ z.1 * momentumWeight W z.2 := by
    exact ((le_abs_self _).trans (hinit z)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hweight z.1) hB) (by unfold momentumWeight gamma bracket; positivity))
  obtain ⟨Z,_⟩ := classical_characteristics W .relativistic f₀ T f h₀ hf
  intro t ht x
  let k : Space → ℝ := fun y => wZero a₀ y / ‖x-y‖^2
  have hk : Integrable k := by
    simpa [k,spatialWeight,A,wZero] using (HFM.spatialWeight_coulomb_majorant A x).1
  have hkbound : (∫ y, k y) ≤ K := by
    have hh := (HFM.spatialWeight_coulomb_majorant A x).2
    have hh' : (∫ y, k y) ≤ 8 * Real.pi * ∫ r in Set.Ici (0 : ℝ), spatialProfile A r := by
      simpa [k,spatialWeight,A,wZero] using hh
    exact hh'.trans (le_abs_self _)
  have hkn (y : Space) : 0 ≤ k y := div_nonneg (Real.rpow_nonneg (by linarith [(hbr y).1]) _) (sq_nonneg _)
  have hkl : (∫⁻ y, ENNReal.ofReal (k y)) ≤ ENNReal.ofReal K := by
    rw [← ofReal_integral_eq_lintegral_ofReal hk (ae_of_all _ hkn)]
    exact ENNReal.ofReal_le_ofReal hkbound
  let S : Set Space := {y | 1 ≤ ‖x-y‖}
  have hS : MeasurableSet S := measurableSet_le measurable_const (measurable_const.sub measurable_id).norm
  let φ : Space → ℝ≥0∞ := S.indicator (fun y => (ENNReal.ofReal (‖x-y‖^2))⁻¹)
  have hφ : Measurable φ := by dsimp [φ]; fun_prop
  have he := spatial_test_transport W f₀ T f h₀ Z t ht φ hφ
  have hlhs : (∫⁻ y in S, densityEN f t y / ENNReal.ofReal (‖x-y‖^2)) =
      ∫⁻ z : Phase, φ (Z.flow t z).1 * ENNReal.ofReal (f₀ z) := by
    rw [← he,← lintegral_indicator hS]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ S
    · have hpos : 0 < ‖x-y‖^2 := by have hh : 1 ≤ ‖x-y‖ := hy; positivity
      simp only [φ,Set.indicator_of_mem hy]
      rw [lintegral_const_mul' _ _ (by simpa using (ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hpos))))]
      simp [densityEN,HFM.Static.ρ,HFM.Static.mom,HFM.Static.nn,div_eq_mul_inv,mul_comm]
    · simp [φ,hy]
  rw [hlhs]
  have hne : ∀ᵐ z : Phase, z.1 ≠ x := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ y : Space ∂volume, y ≠ x from by
      rw [ae_iff]; simp)
  have hdom : ∀ᵐ z : Phase, φ (Z.flow t z).1 * ENNReal.ofReal (f₀ z) ≤
      ENNReal.ofReal (D*B) * ENNReal.ofReal (k z.1) * ENNReal.ofReal (momentumWeight W z.2) := by
    filter_upwards [hne] with z hz
    by_cases hy : (Z.flow t z).1 ∈ S
    · have hODE (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) t) :
          HasDerivWithinAt (fun r => (Z.flow r z).1) (velocity .relativistic (Z.flow u z).2) (Set.Icc 0 t) u :=
        (Z.position u ⟨hu.1,hu.2.trans_lt ht.2⟩ z).mono (fun _ hv => hv.1)
      have hd := norm_image_sub_le_of_norm_deriv_le_segment' hODE
        (fun u _ => HFM.F04Velocity.norm_velocity_relativistic_le_one (Z.flow u z).2) t ⟨ht.1,le_rfl⟩
      rw [Z.initial z] at hd
      have hy1 : 1 ≤ ‖x-(Z.flow t z).1‖ := hy
      have hp : 0 < ‖x-(Z.flow t z).1‖^2 := by positivity
      have hq : 0 < ‖x-z.1‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz)))
      have hnorm : ‖x-z.1‖ ≤ (1+H)*‖x-(Z.flow t z).1‖ := by
        have hh := norm_sub_le_norm_sub_add_norm_sub x (Z.flow t z).1 z.1
        have hT : 0 ≤ H := hH
        have hmult := mul_le_mul_of_nonneg_left hy1 hT
        simp only [one_mul,sub_zero] at hd
        nlinarith [ht.2]
      have hkernel : (‖x-(Z.flow t z).1‖^2)⁻¹ ≤ D / ‖x-z.1‖^2 := by
        apply (le_div_iff₀ hq).mpr
        apply (inv_mul_le_iff₀ hp).mpr
        dsimp [D]
        have hh := sq_le_sq₀ (norm_nonneg (x-z.1)) (mul_nonneg (by linarith [hf.positive_time]) (norm_nonneg _)) |>.mpr hnorm
        nlinarith [hh]
      have hreal : (‖x-(Z.flow t z).1‖^2)⁻¹ * f₀ z ≤ (D*B)*k z.1*momentumWeight W z.2 := by
        have hn : 0 ≤ momentumWeight W z.2 := by unfold momentumWeight gamma bracket; positivity
        calc
          _ ≤ (‖x-(Z.flow t z).1‖^2)⁻¹ * (B*wZero a₀ z.1*momentumWeight W z.2) :=
            mul_le_mul_of_nonneg_left (hdatum z) (inv_nonneg.mpr hp.le)
          _ ≤ (D / ‖x-z.1‖^2) * (B*wZero a₀ z.1*momentumWeight W z.2) :=
            mul_le_mul_of_nonneg_right hkernel (mul_nonneg (mul_nonneg hB (Real.rpow_nonneg (by linarith [(hbr z.1).1]) _)) hn)
          _ = _ := by dsimp [k]; ring
      simp only [φ,Set.indicator_of_mem hy,← ENNReal.ofReal_inv_of_pos hp]
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le),← ENNReal.ofReal_mul (mul_nonneg hD hB),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hD hB) (hkn z.1))]
      exact ENNReal.ofReal_le_ofReal hreal
    · simp [φ,hy]
  calc
    _ ≤ ∫⁻ z : Phase, ENNReal.ofReal (D*B) * ENNReal.ofReal (k z.1) * ENNReal.ofReal (momentumWeight W z.2) := lintegral_mono_ae hdom
    _ = ENNReal.ofReal (D*B) * (∫⁻ y, ENNReal.ofReal (k y)) * J := by
      rw [Measure.volume_eq_prod]
      have hkm : Measurable (fun y : Space => ENNReal.ofReal (k y)) := by unfold k wZero bracket; fun_prop
      have hh := lintegral_prod_mul
        (μ := (volume : Measure Space)) (ν := (volume : Measure Space))
        (f := fun y => ENNReal.ofReal (D*B) * ENNReal.ofReal (k y))
        (g := fun p => ENNReal.ofReal (momentumWeight W p))
        (measurable_const.mul hkm).aemeasurable
        hmm.ennreal_ofReal.aemeasurable
      rw [lintegral_const_mul _ hkm] at hh
      exact hh
    _ ≤ ENNReal.ofReal (D*B) * ENNReal.ofReal K * J := mul_le_mul (mul_le_mul le_rfl hkl (by positivity) (by positivity)) le_rfl (by positivity) (by positivity)
    _ = ENNReal.ofReal (D*B*K*J.toReal) := by
      rw [← ENNReal.ofReal_toReal hJ,← ENNReal.ofReal_mul (mul_nonneg hD hB),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hD hB) hK)]
      simp


private theorem field_potential_bound (W : Weights) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (hf : LocalClassical W .relativistic f₀ T f) (t : ℝ) (ht : t ∈ times T) (x : Space) :
    ENNReal.ofReal ‖electricField f t x‖ ≤
      ∫⁻ y : Space, densityEN f t y * ENNReal.ofReal (‖x-y‖ ^ (-2 : ℝ)) := by
  have hden (y : Space) : ENNReal.ofReal (density f t y) = densityEN f t y := by
    simpa [Static.nn,Static.density,density,densityEN] using
      Static.density_extended_bridge (fun y p => f t (y,p)) y
        (fun p => hf.nonneg t ht (y,p)) (hf.density_integrable t ht y)
  have hn (y : Space) : 0 ≤ density f t y := integral_nonneg (fun p => hf.nonneg t ht (y,p))
  calc
    _ ≤ ENNReal.ofReal (∫ y : Space, ‖density f t y • coulomb (x-y)‖) :=
      ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
    _ = ∫⁻ y : Space, ENNReal.ofReal ‖density f t y • coulomb (x-y)‖ :=
      ofReal_integral_eq_lintegral_ofReal (hf.field_integrable t ht x).norm (ae_of_all _ (fun _ => norm_nonneg _))
    _ = _ := by
      apply lintegral_congr
      intro y
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hn y),ENNReal.ofReal_mul (hn y),hden]
      congr 1
      rw [F03Kernel.norm_coulomb,Real.rpow_neg (norm_nonneg _),Real.rpow_two]

theorem local_field_value_uniform
    (W : Weights) (B H R : ℝ)
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution),
        T ≤ H → InitialData W f₀ → LocalClassical W .relativistic f₀ T f →
        (∀ z, |f₀ z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
        ∀ t ∈ times T, ∀ c : Space,
          ∫⁻ x in Metric.ball c R, ENNReal.ofReal ‖electricField f t x‖ ≤
            ENNReal.ofReal C := by
  let a₀ := (1 + min W.a 2)/2
  have hm : 1 < min W.a 2 := lt_min W.a_gt (by norm_num)
  have ha₀ : 1 < a₀ := by dsimp [a₀]; linarith
  have ha : a₀ ≤ min W.a 2 := by dsimp [a₀]; linarith

  classical
  obtain ⟨F,hF,hfar⟩ := far_density_value_uniform W B H hB hH
  let g : Space → ℝ := (Metric.ball 0 1).indicator (fun u => ‖u‖ ^ (-2 : ℝ))
  have hg : Integrable g := (Static.local_inverse_power_integrable 2 (by norm_num) (by norm_num) 1).integrable_indicator measurableSet_ball
  have hgn (u : Space) : 0 ≤ g u := by
    exact Set.indicator_nonneg (fun u _ => Real.rpow_nonneg (norm_nonneg u) _) u
  let ψ : Space → ℝ≥0∞ := fun u => ENNReal.ofReal (g u)
  have hψ : Measurable ψ := ((continuous_norm.measurable.pow_const _).indicator measurableSet_ball).ennreal_ofReal
  let L : ℝ≥0∞ := ∫⁻ u, ψ u
  have hL : L ≠ ⊤ := ne_of_lt ((hasFiniteIntegral_iff_ofReal (ae_of_all _ hgn)).mp hg.hasFiniteIntegral)
  have hshift (y : Space) : (∫⁻ x, ψ (x-y)) = L := by
    exact (measurePreserving_sub_right volume y).lintegral_comp_emb
      (MeasurableEquiv.subRight y).measurableEmbedding ψ
  obtain ⟨M,hM,hmass⟩ := local_mass_value_uniform W B H (R+1) a₀ hB hH (by linarith) ha₀ ha
  let V : ℝ≥0∞ := volume (Metric.ball (0 : Space) R)
  have hV : V ≠ ⊤ := measure_ball_ne_top
  refine ⟨L.toReal*M+F*V.toReal,by positivity,?_⟩
  intro f₀ T f hTH h₀ hf hinit
  obtain ⟨Z,_⟩ := classical_characteristics W .relativistic f₀ T f h₀ hf
  have hfar := hfar f₀ T f hTH h₀ hf hinit
  have hmass := hmass f₀ T f hTH h₀ hf hinit
  intro t ht c
  have hval (z : Phase) : f t z = f₀ ((Z.flow t).symm z) := by
    have hh := Z.transport t ht ((Z.flow t).symm z)
    simpa only [MeasurableEquiv.apply_symm_apply] using hh
  have hfm : Measurable (f t) := by
    have he : f t = f₀ ∘ (Z.flow t).symm := funext hval
    rw [he]
    exact h₀.1.continuous.measurable.comp (Z.flow t).symm.measurable
  have hρ : Measurable (densityEN f t) := by
    unfold densityEN Static.ρ Static.mom Static.nn
    simpa using (hfm.ennreal_ofReal.lintegral_prod_right)
  let N : Space → ℝ≥0∞ := fun x => ∫⁻ y, densityEN f t y * ψ (x-y)
  have hN : Measurable N := by
    exact (hρ.comp measurable_snd |>.mul (hψ.comp (measurable_fst.sub measurable_snd))).lintegral_prod_right
  have hsplit (x : Space) : ENNReal.ofReal ‖electricField f t x‖ ≤ N x + ENNReal.ofReal F := by
    let S : Set Space := {y | 1 ≤ ‖x-y‖}
    have hS : MeasurableSet S := measurableSet_le measurable_const (measurable_const.sub measurable_id).norm
    have hk (y : Space) : ENNReal.ofReal (‖x-y‖ ^ (-2 : ℝ)) =
        ψ (x-y) + S.indicator (fun y => (ENNReal.ofReal (‖x-y‖^2))⁻¹) y := by
      by_cases hy : y ∈ S
      · have hpos : 0 < ‖x-y‖^2 := by have hh : 1 ≤ ‖x-y‖ := hy; positivity
        have hn : x-y ∉ Metric.ball (0 : Space) 1 := by simpa [Metric.mem_ball,dist_eq_norm] using not_lt.mpr (show 1 ≤ ‖x-y‖ from hy)
        simp only [ψ,g,Set.indicator_of_notMem hn,ENNReal.ofReal_zero,zero_add,Set.indicator_of_mem hy]
        rw [Real.rpow_neg (norm_nonneg _),Real.rpow_two,ENNReal.ofReal_inv_of_pos hpos]
      · have hn : x-y ∈ Metric.ball (0 : Space) 1 := by
          have hh : ‖x-y‖ < 1 := lt_of_not_ge hy
          simpa [Metric.mem_ball,dist_eq_norm] using hh
        simp [ψ,g,Set.indicator_of_mem hn,Set.indicator_of_notMem hy]
    calc
      _ ≤ ∫⁻ y, densityEN f t y * ENNReal.ofReal (‖x-y‖ ^ (-2 : ℝ)) := field_potential_bound W f₀ T f hf t ht x
      _ = N x + ∫⁻ y in S, densityEN f t y / ENNReal.ofReal (‖x-y‖^2) := by
        simp_rw [hk,mul_add]
        have hnm : Measurable (fun y : Space => densityEN f t y * ψ (x-y)) := hρ.mul (hψ.comp (measurable_const.sub measurable_id))
        rw [lintegral_add_left hnm]
        congr 1
        rw [← lintegral_indicator hS]
        apply lintegral_congr
        intro y
        by_cases hy : y ∈ S <;> simp [hy,div_eq_mul_inv]
      _ ≤ _ := add_le_add le_rfl (hfar t ht x)
  have hinner (y : Space) : (∫⁻ x in Metric.ball c R, ψ (x-y)) ≤
      (Metric.ball c (R+1)).indicator (fun _ => L) y := by
    by_cases hy : y ∈ Metric.ball c (R+1)
    · rw [Set.indicator_of_mem hy]
      exact (lintegral_mono' Measure.restrict_le_self (le_refl _)).trans_eq (hshift y)
    · rw [Set.indicator_of_notMem hy]
      apply le_of_eq
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hn : x-y ∉ Metric.ball (0 : Space) 1 := by
        intro hxy
        have hh := dist_triangle y x c
        have hxy' : dist y x < 1 := by simpa [Metric.mem_ball,dist_eq_norm,norm_sub_rev] using hxy
        have hxc : dist x c < R := hx
        have hy' : R+1 ≤ dist y c := not_lt.mp hy
        linarith
      simp [ψ,g,Set.indicator_of_notMem hn]
  have hnear : (∫⁻ x in Metric.ball c R, N x) ≤ L * ENNReal.ofReal M := by
    change (∫⁻ x in Metric.ball c R, ∫⁻ y, densityEN f t y * ψ (x-y)) ≤ _
    rw [lintegral_lintegral_swap (by
      exact (hρ.comp measurable_snd |>.mul (hψ.comp (measurable_fst.sub measurable_snd))).aemeasurable)]
    calc
      _ = ∫⁻ y, densityEN f t y * (∫⁻ x in Metric.ball c R, ψ (x-y)) := by
        apply lintegral_congr; intro y
        exact lintegral_const_mul _ (hψ.comp (measurable_id.sub measurable_const))
      _ ≤ ∫⁻ y, densityEN f t y * (Metric.ball c (R+1)).indicator (fun _ => L) y :=
        lintegral_mono (fun y => mul_le_mul le_rfl (hinner y) (by positivity) (by positivity))
      _ = L * ∫⁻ y in Metric.ball c (R+1), densityEN f t y := by
        rw [← lintegral_indicator measurableSet_ball,← lintegral_const_mul _ (hρ.indicator measurableSet_ball)]
        apply lintegral_congr; intro y
        by_cases hy : y ∈ Metric.ball c (R+1) <;> simp [hy,mul_comm]
      _ ≤ L * ENNReal.ofReal M := by
        apply mul_le_mul le_rfl _ (by positivity) (by positivity)
        apply (hmass t ht c).trans
        apply ENNReal.ofReal_le_ofReal
        have hb : 1 ≤ bracket c := by
          have hh := Real.sq_sqrt (show 0 ≤ 1+‖c‖^2 by positivity)
          have hp := Real.sqrt_nonneg (1+‖c‖^2)
          unfold bracket
          nlinarith [sq_nonneg ‖c‖]
        have hw : wZero a₀ c ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left hw hM]
  calc
    _ ≤ ∫⁻ x in Metric.ball c R, (N x+ENNReal.ofReal F) := lintegral_mono hsplit
    _ = (∫⁻ x in Metric.ball c R, N x) + ENNReal.ofReal F * V := by
      rw [lintegral_add_left hN,lintegral_const]
      have hv : volume (Metric.ball c R) = V := by dsimp [V]; simp only [EuclideanSpace.volume_ball_fin_three]
      simp [hv,mul_comm]
    _ ≤ L * ENNReal.ofReal M + ENNReal.ofReal F * V := add_le_add hnear le_rfl
    _ = ENNReal.ofReal (L.toReal*M+F*V.toReal) := by
      rw [← ENNReal.ofReal_toReal hL,← ENNReal.ofReal_toReal hV,
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,← ENNReal.ofReal_mul hF,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      simp


end HFM.Evolution.RevisedUniform
