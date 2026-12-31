import HFM.Revised.Continuation.ValueClass
import HFM.Revised.Continuation.WeightBridge
import HFM.Revised.Continuation.InitialDensity
noncomputable section
set_option maxHeartbeats 2400000
open HFM HFM.Evolution MeasureTheory Filter
open scoped ENNReal BigOperators Topology
namespace HFM.RevisedReplay
theorem pointwise_component (W : Weights) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : ValueInitial W f₀) (hf : ValueLocal W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f)
    (a₀ : ℝ) (ha₀ : 1 < a₀) (ha : a₀ ≤ min W.a 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ times T, ∀ x p, f t (x,p) ≤ C * wZero a₀ x := by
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
  have hmom (p : Space) : momentumWeight W p ≤ 1 := by
    exact Real.rpow_le_one_of_one_le_of_nonpos (hbr p).1 (by linarith [W.b_gt])
  obtain ⟨B,hB,hinit⟩ := h₀.2.2
  have hdatum (z : Phase) : f₀ z ≤ B * wZero a₀ z.1 := by
    have hsize : f₀ z ≤ valueSize f₀ z := by
      unfold valueSize
      have h1 : 0 ≤ ∑ i : Fin 3, |fderiv ℝ f₀ z (basis i,0)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have h2 : 0 ≤ ∑ i : Fin 3, |fderiv ℝ f₀ z (0,basis i)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      linarith [le_abs_self (f₀ z)]
    have hs : 0 ≤ spatialWeight W z.1 := by
      have hb := (hbr z.1).1
      have hl : 0 ≤ logWeight (bracket z.1) := by unfold logWeight; linarith [Real.log_nonneg hb]
      exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hl _)
    calc
      _ ≤ B * spatialWeight W z.1 * momentumWeight W z.2 := hsize.trans (hinit z)
      _ ≤ B * spatialWeight W z.1 := by nlinarith [mul_le_mul_of_nonneg_left (hmom z.2) (mul_nonneg hB hs)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hweight z.1) hB
  refine ⟨B*(T+2)^a₀,mul_nonneg hB (Real.rpow_nonneg (by linarith [hf.positive_time]) _),?_⟩
  intro t ht x p
  let q : Phase := (Z.flow t).symm (x,p)
  have hq : Z.flow t q = (x,p) := (Z.flow t).apply_symm_apply _
  have hODE (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) t) :
      HasDerivWithinAt (fun r => (Z.flow r q).1) (velocity .relativistic (Z.flow u q).2) (Set.Icc 0 t) u :=
    (Z.position u ⟨hu.1,hu.2.trans_lt ht.2⟩ q).mono (fun v hv => hv.1)
  have hdisp := norm_image_sub_le_of_norm_deriv_le_segment' hODE
    (fun u _ => HFM.F04Velocity.norm_velocity_relativistic_le_one (Z.flow u q).2) t ⟨ht.1,le_rfl⟩
  have hdist : ‖q.1-x‖ ≤ T := by
    rw [hq,Z.initial q] at hdisp
    have hh : ‖x-q.1‖ ≤ t := by simpa using hdisp
    rw [norm_sub_rev]
    exact hh.trans ht.2.le
  have hval : f t (x,p) = f₀ q := by simpa only [hq] using Z.transport t ht q
  rw [hval]
  calc
    _ ≤ B * wZero a₀ q.1 := hdatum q
    _ ≤ B * ((T+2)^a₀ * wZero a₀ x) := mul_le_mul_of_nonneg_left (hcomp T hf.positive_time.le x q.1 hdist) hB
    _ = _ := by ring
theorem spatial_test_transport (W : Weights) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : ValueInitial W f₀) (Z : Characteristics .relativistic T f₀ f)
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
theorem local_mass_component (W : Weights) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : ValueInitial W f₀) (hf : ValueLocal W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f)
    (a₀ : ℝ) (ha₀ : 1 < a₀) (ha : a₀ ≤ min W.a 2) :
    ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ times T, ∀ c,
      ∫⁻ x in Metric.ball c R, densityEN f t x ≤ ENNReal.ofReal (C * wZero a₀ c) := by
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
  obtain ⟨B,hB,hinit⟩ := h₀.2.2
  have hdatum (z : Phase) : f₀ z ≤ B * wZero a₀ z.1 * momentumWeight W z.2 := by
    have hsize : f₀ z ≤ valueSize f₀ z := by
      unfold valueSize
      have h1 : 0 ≤ ∑ i : Fin 3, |fderiv ℝ f₀ z (basis i,0)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have h2 : 0 ≤ ∑ i : Fin 3, |fderiv ℝ f₀ z (0,basis i)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      linarith [le_abs_self (f₀ z)]
    exact (hsize.trans (hinit z)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hweight z.1) hB) (by unfold momentumWeight gamma bracket; positivity))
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
  intro R hR
  let r := R+T
  have hr : 0 < r := by dsimp [r]; linarith [hf.positive_time]
  let V : ℝ≥0∞ := volume (Metric.ball (0 : Space) r)
  have hV : V ≠ ⊤ := measure_ball_ne_top
  let E : ℝ := (r+2)^a₀
  have hE : 0 ≤ E := Real.rpow_nonneg (by linarith) _
  let C : ℝ := B*E*V.toReal*J.toReal
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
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
theorem far_component (W : Weights) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : ValueInitial W f₀) (hf : ValueLocal W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f)
    (a₀ : ℝ) (ha₀ : 1 < a₀) (ha : a₀ ≤ min W.a 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ times T, ∀ x,
      ∫⁻ y in {y : Space | 1 ≤ ‖x-y‖}, densityEN f t y / ENNReal.ofReal (‖x-y‖^2)
        ≤ ENNReal.ofReal C := by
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
  obtain ⟨B,hB,hinit⟩ := h₀.2.2
  have hdatum (z : Phase) : f₀ z ≤ B * wZero a₀ z.1 * momentumWeight W z.2 := by
    have hsize : f₀ z ≤ valueSize f₀ z := by
      unfold valueSize
      have h1 : 0 ≤ ∑ i : Fin 3, |fderiv ℝ f₀ z (basis i,0)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have h2 : 0 ≤ ∑ i : Fin 3, |fderiv ℝ f₀ z (0,basis i)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      linarith [le_abs_self (f₀ z)]
    exact (hsize.trans (hinit z)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hweight z.1) hB) (by unfold momentumWeight gamma bracket; positivity))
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
  let D : ℝ := (1+T)^2
  have hD : 0 ≤ D := sq_nonneg _
  have hK : 0 ≤ K := abs_nonneg _
  refine ⟨D*B*K*J.toReal,by positivity,?_⟩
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
      have hnorm : ‖x-z.1‖ ≤ (1+T)*‖x-(Z.flow t z).1‖ := by
        have hh := norm_sub_le_norm_sub_add_norm_sub x (Z.flow t z).1 z.1
        have hT : 0 ≤ T := hf.positive_time.le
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


end HFM.RevisedReplay
