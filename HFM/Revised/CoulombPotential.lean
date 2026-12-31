import HFM.Revised
import HFM.Framework.LocalConstructionSupport

/-! The Coulomb functional in Sections 2 and 6 of rVP-final.pdf. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace HFM.Revised

/-- Use an extended integral so that C(h) also makes sense for arbitrary
measurable h in (6.2), even if the potential is infinite. -/
def coulombPotential (h : Space → ℝ) : ℝ≥0∞ :=
  ⨆ x : Space, ∫⁻ y : Space, ENNReal.ofReal (|h y| / ‖x - y‖ ^ 2)

/-- The sharp constant in (2.2). Pairing y and x − y removes the factor
of two in the integrable majorant used by the original development. -/
theorem radial_potential_eq (R : ℝ → ℝ)
    (hm : Measurable (fun r : Set.Ici (0 : ℝ) => R r))
    (hn : ∀ r ∈ Set.Ici 0, 0 ≤ R r)
    (hd : AntitoneOn R (Set.Ici 0))
    (hi : IntegrableOn R (Set.Ici 0)) :
    coulombPotential (fun y => R ‖y‖) =
      ENNReal.ofReal (4 * Real.pi * ∫ r in Set.Ici (0 : ℝ), R r) := by
  let F (x y : Space) := R ‖y‖ / ‖x - y‖ ^ 2
  let k (y : Space) := R ‖y‖ / ‖y‖ ^ 2
  have hF (x : Space) : Integrable (F x) := (radial_coulomb_majorant R hm hn hd hi x).1
  have hk : Integrable k := radial_kernel_integrable R hi
  have he (x : Space) :
      (∫⁻ y : Space, ENNReal.ofReal (|R ‖y‖| / ‖x - y‖ ^ 2)) =
        ENNReal.ofReal (∫ y, F x y) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hF x)
      (.of_forall fun y => div_nonneg (hn _ (norm_nonneg y)) (sq_nonneg _))]
    exact lintegral_congr (fun y => by rw [abs_of_nonneg (hn _ (norm_nonneg y))])
  rw [coulombPotential, ← radial_kernel_integral R]
  apply le_antisymm
  · refine iSup_le fun x => ?_
    rw [he]
    apply ENNReal.ofReal_le_ofReal
    have hp : ∀ᵐ y : Space, F x y + F x (x-y) ≤ k y + k (x-y) := by
      filter_upwards [volume.ae_ne (0 : Space), volume.ae_ne x] with y hy hyx
      have h1 := norm_pos_iff.mpr hy
      have h2 := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hyx))
      dsimp [F, k]
      rw [sub_sub_cancel]
      simp only [div_eq_mul_inv]
      rcases le_total ‖y‖ ‖x-y‖ with h | h
      · have hr := hd h1.le h2.le h
        have hs := one_div_le_one_div_of_le (sq_pos_of_pos h1) ((sq_le_sq₀ h1.le h2.le).2 h)
        simp only [one_div] at hs
        nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hs)]
      · have hr := hd h2.le h1.le h
        have hs := one_div_le_one_div_of_le (sq_pos_of_pos h2) ((sq_le_sq₀ h2.le h1.le).2 h)
        simp only [one_div] at hs
        nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hs)]
    have h := integral_mono_ae ((hF x).add ((hF x).comp_sub_left x))
      (hk.add (hk.comp_sub_left x)) hp
    simp only [Pi.add_apply] at h
    rw [integral_add (hF x) ((hF x).comp_sub_left x), integral_add hk (hk.comp_sub_left x),
      integral_sub_left_eq_self (F x) volume x, integral_sub_left_eq_self k volume x] at h
    change (∫ y, F x y) ≤ ∫ y, k y
    linarith
  · apply le_iSup_of_le (0 : Space)
    rw [he]
    simp [F]

/-- Absolute convergence and the field bound in Lemma 2.1, equation (2.2). -/
theorem field_le_radial (R : ℝ → ℝ)
    (hm : Measurable (fun r : Set.Ici (0 : ℝ) => R r))
    (hn : ∀ r ∈ Set.Ici 0, 0 ≤ R r)
    (hd : AntitoneOn R (Set.Ici 0))
    (hi : IntegrableOn R (Set.Ici 0))
    (ρ : Space → ℝ) (hρ : Measurable ρ) (hdom : ∀ y, |ρ y| ≤ R ‖y‖) (x : Space) :
    Integrable (fun y => ρ y • coulomb (x-y)) ∧
    ‖∫ y, ρ y • coulomb (x-y)‖ ≤ 4 * Real.pi * ∫ r in Ici (0 : ℝ), R r := by
  have hnorm (y : Space) : ‖ρ y • coulomb (x-y)‖ ≤ R ‖y‖ / ‖x-y‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, F03Kernel.norm_coulomb, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hdom y) (by positivity)
  have hmeas : Measurable (fun y => ρ y • coulomb (x-y)) := by unfold coulomb; fun_prop
  have hint := ((radial_coulomb_majorant R hm hn hd hi x).1).mono'
    hmeas.aestronglyMeasurable (.of_forall hnorm)
  refine ⟨hint, (norm_integral_le_integral_norm _).trans ?_⟩
  have hpos := mul_nonneg (show 0 ≤ 4 * Real.pi by positivity)
    (setIntegral_nonneg measurableSet_Ici hn (μ := volume))
  apply (ENNReal.ofReal_le_ofReal_iff hpos).mp
  rw [← radial_potential_eq R hm hn hd hi,
    ofReal_integral_eq_lintegral_ofReal hint.norm (.of_forall fun _ => norm_nonneg _)]
  apply le_iSup_of_le x
  apply lintegral_mono
  intro y
  simpa only [abs_of_nonneg (hn _ (norm_nonneg y))] using ENNReal.ofReal_le_ofReal (hnorm y)

/-- Real-valued version of (2.2) for the spatial envelopes in the proof. -/
theorem spatial_majorant (W : Weights) (x : Space) :
    Integrable (fun y : Space => HFM.spatialWeight W y / ‖x-y‖ ^ 2) ∧
    (∫ y : Space, HFM.spatialWeight W y / ‖x-y‖ ^ 2) ≤
      4 * Real.pi * ∫ r in Ici (0 : ℝ), spatialProfile W r := by
  obtain ⟨hm, hn, hd, hi, he⟩ := spatialProfile_properties W
  have hint := (HFM.spatialWeight_coulomb_majorant W x).1
  refine ⟨hint, ?_⟩
  have hpos := mul_nonneg (show 0 ≤ 4 * Real.pi by positivity)
    (setIntegral_nonneg measurableSet_Ici hn (μ := volume))
  apply (ENNReal.ofReal_le_ofReal_iff hpos).mp
  have hnw (y : Space) : 0 ≤ HFM.spatialWeight W y := he y ▸ hn _ (norm_nonneg y)
  rw [← radial_potential_eq _ hm hn hd hi,
    ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun y => div_nonneg (hnw y) (sq_nonneg _))]
  apply le_iSup_of_le x
  exact lintegral_mono (fun y => by simp only [he, abs_of_nonneg (hnw y), le_refl])

/-- Equation (6.2), with a single bound uniform in time and observation point.
The translation argument also works at negative times. -/
theorem transported_potential_le (W : Exponents) (h : Space → ℝ)
    (hm : Measurable h) (hn : ∀ y, 0 ≤ h y) (t : ℝ) (x : Space) :
    (∫⁻ y : Space, ∫⁻ p : Space,
      ENNReal.ofReal (h (y - t • p) * momentumWeight W p / ‖x - y‖ ^ 2)) ≤
    (∫⁻ p : Space, ENNReal.ofReal (momentumWeight W p)) * coulombPotential h := by
  have hν : Measurable (momentumWeight W) := by unfold momentumWeight gamma bracket; fun_prop
  have hν₀ (p : Space) : 0 ≤ momentumWeight W p := by
    unfold momentumWeight gamma bracket
    positivity
  rw [lintegral_lintegral_swap (by
    unfold Function.uncurry
    fun_prop), ← lintegral_mul_const _ hν.ennreal_ofReal]
  apply lintegral_mono
  intro p
  let G (y : Space) := ENNReal.ofReal (|h y| / ‖x - t • p - y‖ ^ 2)
  have hG : Measurable G := by unfold G; fun_prop
  apply le_trans _ (mul_le_mul_right (le_iSup
    (fun u : Space => ∫⁻ y : Space, ENNReal.ofReal (|h y| / ‖u - y‖ ^ 2)) (x - t • p))
    (ENNReal.ofReal (momentumWeight W p)))
  change _ ≤ _ * ∫⁻ y : Space, G y
  rw [← lintegral_const_mul _ hG, ← lintegral_sub_right_eq_self
    (fun y => ENNReal.ofReal (momentumWeight W p) * G y) (t • p)]
  apply le_of_eq
  apply lintegral_congr
  intro y
  unfold G
  rw [abs_of_nonneg (hn _), show x - t • p - (y - t • p) = x - y by abel,
    ← ENNReal.ofReal_mul (hν₀ p), ← mul_div_assoc, mul_comm (momentumWeight W p)]

/-- Integral of the decreasing envelope used to control the truncated weight.
The split point is positive even when the cutoff radius is zero. -/
private theorem envelope_integral (a B : ℝ) (ha : 1 < a) (hB : 0 < B) :
    IntegrableOn (fun r : ℝ => (max B r) ^ (-a)) (Ici 0) ∧
    (∫ r in Ici (0 : ℝ), (max B r) ^ (-a)) = (1 + 1 / (a - 1)) * B ^ (1-a) := by
  let F (r : ℝ) := (max B r) ^ (-a)
  have h₁ : EqOn F (fun _ => B ^ (-a)) (Icc 0 B) :=
    fun r hr => by simp [F, max_eq_left hr.2]
  have h₂ : EqOn F (fun r => r ^ (-a)) (Ioi B) :=
    fun r hr => by simp [F, max_eq_right ((show B < r from hr).le)]
  have hi₁ : IntegrableOn F (Icc 0 B) :=
    (integrableOn_const (measure_Icc_lt_top (μ := volume) (a := 0) (b := B)).ne).congr_fun
      h₁.symm measurableSet_Icc
  have hi₂ : IntegrableOn F (Ioi B) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -a < -1) hB).congr_fun h₂.symm measurableSet_Ioi
  have hu : Ici (0 : ℝ) = Icc 0 B ∪ Ioi B := by
    ext r
    simp only [mem_Ici, mem_union, mem_Icc, mem_Ioi]
    constructor
    · exact fun hr => (le_or_gt r B).imp_left (fun h => ⟨hr, h⟩)
    · exact fun hr => hr.elim And.left (fun h => (hB.trans h).le)
  rw [hu]
  refine ⟨hi₁.union hi₂, ?_⟩
  change (∫ r in Icc 0 B ∪ Ioi B, F r) = _
  have hd : Disjoint (Icc 0 B) (Ioi B) := disjoint_left.mpr fun _ h k => not_lt.mpr h.2 k
  rw [setIntegral_union hd
      measurableSet_Ioi hi₁ hi₂, setIntegral_congr_fun measurableSet_Icc h₁,
    setIntegral_congr_fun measurableSet_Ioi h₂, setIntegral_const, Real.volume_real_Icc,
    sub_zero, max_eq_left hB.le, smul_eq_mul, integral_Ioi_rpow_of_lt (by linarith) hB,
    show 1-a = -a+1 by ring, Real.rpow_add_one hB.ne']
  rw [show -a + 1 = -(a - 1) by ring, neg_div_neg_eq]
  ring

/-- Equation (6.3) for the full range R ≥ 0 in the December 20 version. -/
theorem spatial_tail_potential_le (W : Exponents) (R : ℝ) (hR : 0 ≤ R) :
    coulombPotential ({y : Space | R < ‖y‖}.indicator (spatialWeight W)) ≤
      ENNReal.ofReal (4 * Real.pi * (1 + 1 / (W.a - 1)) *
        (Real.sqrt (1 + R ^ 2)) ^ (1 - W.a)) := by
  let B := Real.sqrt (1 + R ^ 2)
  have hB : 0 < B := by unfold B; positivity
  let F (r : ℝ) := (max B r) ^ (-W.a)
  have hp (r : ℝ) : 0 < max B r := hB.trans_le (le_max_left _ _)
  have hn (r : ℝ) : 0 ≤ F r := Real.rpow_nonneg (hp r).le _
  have hd : AntitoneOn F (Ici 0) := by
    intro r _ s _ hrs
    exact Real.rpow_le_rpow_of_nonpos (hp r) (max_le_max le_rfl hrs)
      (by linarith [W.a_gt])
  obtain ⟨hi, he⟩ := envelope_integral W.a B W.a_gt hB
  have heq := radial_potential_eq F (by unfold F; fun_prop) (fun r _ => hn r) hd hi
  rw [he, ← mul_assoc] at heq
  apply le_trans _ heq.le
  apply iSup_mono
  intro x
  apply lintegral_mono
  intro y
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [abs_of_nonneg (hn _)]
  by_cases hy : R < ‖y‖
  · rw [indicator_of_mem (show y ∈ {z : Space | R < ‖z‖} from hy), abs_of_nonneg
      (show 0 ≤ spatialWeight W y by unfold spatialWeight bracket; positivity)]
    have hby : B ≤ bracket y := Real.sqrt_le_sqrt (by nlinarith)
    have hny : ‖y‖ ≤ bracket y := by
      unfold bracket
      rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
      linarith
    exact Real.rpow_le_rpow_of_nonpos (hp _) (max_le hby hny) (by linarith [W.a_gt])
  · rw [indicator_of_notMem (show y ∉ {z : Space | R < ‖z‖} from hy), abs_zero]
    exact hn _

end HFM.Revised
