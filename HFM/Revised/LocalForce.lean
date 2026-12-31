import HFM.Revised.Coupling
import HFM.Revised.LocalDistance
import HFM.Revised.Open
import HFM.Framework.Evolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
open MeasureTheory
namespace HFM.Revised


theorem local_small_distance_scalar (d : ℝ) (hd : 0 < d) (hsmall : d < 1/8) :
    d*(1+|Real.log (4*d)|) ≤ logOsgoodModulus d := by
  have hd1 : d ≤ 1 := by linarith
  have h4 : 4*d ≤ 1 := by linarith
  have hlog : Real.log d ≤ Real.log (4*d) :=
    Real.log_le_log hd (by linarith)
  have hn : Real.log (4*d) ≤ 0 := Real.log_nonpos (by positivity) h4
  unfold logOsgoodModulus
  rw [if_neg (ne_of_gt hd), Real.log_inv,
    max_eq_right (neg_nonneg.mpr (Real.log_nonpos hd.le hd1)),
    abs_of_nonpos hn]
  exact mul_le_mul_of_nonneg_left (by linarith) hd.le

theorem local_large_distance_scalar (d B : ℝ) (hd : 1/8 ≤ d) (hB : 0 ≤ B) :
    2*B ≤ 16*B*logOsgoodModulus d := by
  have hd0 : 0 < d := by linarith
  have hm : d ≤ logOsgoodModulus d := by
    unfold logOsgoodModulus
    rw [if_neg (ne_of_gt hd0)]
    nlinarith [le_max_left (0:ℝ) (Real.log d⁻¹)]
  nlinarith [mul_le_mul_of_nonneg_left hm hB,
    mul_le_mul_of_nonneg_left hd hB]

/-- The kernel comparison constant is fixed before the two solutions and flows. -/
theorem force_difference_log_bound_local (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : Exponents) (d : Dynamics)
      (f₀ : Phase → ℝ) (f g : Distribution) (U T : ℝ), 0 ≤ T → T < U →
      LocalClassicalOpen W d f₀ U f → LocalClassicalOpen W d f₀ U g →
      ∀ (Z : Evolution.Characteristics d ((T+U)/2) f₀ f)
        (Y : Evolution.Characteristics d ((T+U)/2) f₀ g),
      (∀ t ∈ Set.Icc 0 T, ∀ x : Space,
        |density f t x| ≤ B ∧ |density g t x| ≤ B ∧
        (∫ y : Space, ‖density f t y • coulomb (x-y)‖) ≤ B ∧
        (∫ y : Space, ‖density g t y • coulomb (x-y)‖) ≤ B) →
      ∀ t ∈ Set.Icc 0 T, ∀ z : Phase,
        ‖electricField f t (Z.flow t z).1 -
          electricField g t (Y.flow t z).1‖ ≤
          C * logOsgoodModulus (runningFlowDistance Z Y t) := by
  refine ⟨(1+B)*(1000*(1+Real.pi)), by positivity, ?_⟩
  intro W d f₀ f g U T hT hTU hf hg Z Y hbounds t ht z
  let δ := runningFlowDistance Z Y t
  have hδn : 0 ≤ δ := running_distance_nonneg_local W d f₀ f g U T hT hTU hf hg Z Y t ht
  have hlabels := (running_distance_controls_labels_local W d f₀ f g U T hT hTU hf hg Z Y t ht).2
  have hp (q : Phase) : ‖(Z.flow t q).1-(Y.flow t q).1‖ ≤ δ := by
    have hh := hlabels t ⟨ht.1,le_rfl⟩ q
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans hh
  have hdisp (q : Phase) :
      ‖((Y.flow t z).1-(Y.flow t q).1)-((Z.flow t z).1-(Z.flow t q).1)‖ ≤ 2*δ := by
    have he : ((Y.flow t z).1-(Y.flow t q).1)-((Z.flow t z).1-(Z.flow t q).1) =
      ((Y.flow t z).1-(Z.flow t z).1)-((Y.flow t q).1-(Z.flow t q).1) := by abel
    rw [he]
    have hpz := hp z
    have hpq := hp q
    rw [norm_sub_rev] at hpz hpq
    exact (norm_sub_le _ _).trans (by linarith)
  have htime : t ∈ Evolution.times ((T+U)/2) := ⟨ht.1,by linarith [ht.2]⟩
  have hc (u : Distribution) (h : LocalClassicalOpen W d f₀ U u) : Continuous (u t) := by
    have hh := h.c1.continuousOn
    have hmap : Continuous (fun q : Phase => (t,q)) := continuous_const.prodMk continuous_id
    exact hh.comp_continuous hmap (fun q => ⟨ht.1,ht.2.trans_lt hTU⟩)
  have hn₀ (q : Phase) : 0 ≤ f₀ q := by rw [← hf.initial q]; exact hf.nonneg 0 ⟨le_rfl,lt_of_le_of_lt hT hTU⟩ q
  have habsf (x : Space) := (hf.field_integrable t ⟨ht.1,ht.2.trans_lt hTU⟩ x).norm
  have habsg (x : Space) := (hg.field_integrable t ⟨ht.1,ht.2.trans_lt hTU⟩ x).norm
  have hreprf (x : Space) : electricField f t x =
      ∫ q : Phase, f₀ q • coulomb (x-(Z.flow t q).1) := by
    change (∫ y : Space, (∫ p : Space, f t (y,p)) • coulomb (x-y)) = _
    rw [← phase_coulomb_representation (f t) x (hc f hf) (hf.nonneg t ⟨ht.1,ht.2.trans_lt hTU⟩)
      (hf.density_integrable t ⟨ht.1,ht.2.trans_lt hTU⟩) (habsf x)]
    exact coulomb_pushforward (f t) f₀ (Z.flow t) (Z.preserve t htime) (Z.transport t htime) x
  have hreprg (x : Space) : electricField g t x =
      ∫ q : Phase, f₀ q • coulomb (x-(Y.flow t q).1) := by
    change (∫ y : Space, (∫ p : Space, g t (y,p)) • coulomb (x-y)) = _
    rw [← phase_coulomb_representation (g t) x (hc g hg) (hg.nonneg t ⟨ht.1,ht.2.trans_lt hTU⟩)
      (hg.density_integrable t ⟨ht.1,ht.2.trans_lt hTU⟩) (habsg x)]
    exact coulomb_pushforward (g t) f₀ (Y.flow t) (Y.preserve t htime) (Y.transport t htime) x
  have hbf (x : Space) : density f t x ≤ B := (le_abs_self _).trans (hbounds t ht x).1
  have hbg (x : Space) : density g t x ≤ B := (le_abs_self _).trans (hbounds t ht x).2.1
  by_cases hz : δ = 0
  · have he (q : Phase) : (Z.flow t q).1 = (Y.flow t q).1 := by
      apply sub_eq_zero.mp
      exact norm_eq_zero.mp (le_antisymm (by simpa [hz] using hp q) (norm_nonneg _))
    rw [hreprf, hreprg, he z]
    simp_rw [he]
    simp [δ,hz,logOsgoodModulus]
  · have hδ : 0 < δ := lt_of_le_of_ne hδn (Ne.symm hz)
    by_cases hs : δ < 1/8
    · have hnf := transported_near_bound (f t) f₀ (Z.flow t) (Z.preserve t htime)
        (Z.transport t htime) (hc f hf) (hf.nonneg t ⟨ht.1,ht.2.trans_lt hTU⟩) (hf.density_integrable t ⟨ht.1,ht.2.trans_lt hTU⟩)
        B hbf (6*δ) (by positivity) (Z.flow t z).1
      have hng := transported_near_bound (g t) f₀ (Y.flow t) (Y.preserve t htime)
        (Y.transport t htime) (hc g hg) (hg.nonneg t ⟨ht.1,ht.2.trans_lt hTU⟩) (hg.density_integrable t ⟨ht.1,ht.2.trans_lt hTU⟩)
        B hbg (6*δ) (by positivity) (Y.flow t z).1
      have hmf := transported_middle_bound (f t) f₀ (Z.flow t) (Z.preserve t htime)
        (Z.transport t htime) (hc f hf) (hf.nonneg t ⟨ht.1,ht.2.trans_lt hTU⟩) (hf.density_integrable t ⟨ht.1,ht.2.trans_lt hTU⟩)
        B hbf (4*δ) (by positivity) (by linarith) (Z.flow t z).1
      have hff := transported_coulomb_norm_bound (f t) f₀ (Z.flow t) (Z.preserve t htime)
        (Z.transport t htime) (hc f hf) (hf.nonneg t ⟨ht.1,ht.2.trans_lt hTU⟩) (hf.density_integrable t ⟨ht.1,ht.2.trans_lt hTU⟩)
        (Z.flow t z).1 B (habsf _) (hbounds t ht _).2.2.1
      have hig (x : Space) : Integrable (fun q => f₀ q • coulomb (x-(Y.flow t q).1)) := by
        have hh := (Y.preserve t htime).integrable_comp_emb (Y.flow t).measurableEmbedding |>.mpr
          (phase_coulomb_integrable (g t) x (hc g hg) (hg.nonneg t ⟨ht.1,ht.2.trans_lt hTU⟩) (hg.density_integrable t ⟨ht.1,ht.2.trans_lt hTU⟩) (habsg x))
        change Integrable (fun q => g t (Y.flow t q) • coulomb (x-(Y.flow t q).1)) at hh
        simpa only [Y.transport t htime] using hh
      have hif (x : Space) : Integrable (fun q => f₀ q • coulomb (x-(Z.flow t q).1)) := by
        have hh := (Z.preserve t htime).integrable_comp_emb (Z.flow t).measurableEmbedding |>.mpr
          (phase_coulomb_integrable (f t) x (hc f hf) (hf.nonneg t ⟨ht.1,ht.2.trans_lt hTU⟩) (hf.density_integrable t ⟨ht.1,ht.2.trans_lt hTU⟩) (habsf x))
        change Integrable (fun q => f t (Z.flow t q) • coulomb (x-(Z.flow t q).1)) at hh
        simpa only [Z.transport t htime] using hh
      rw [hreprf, hreprg]
      have hh := integral_coupling_majorant f₀ (fun q => (Z.flow t q).1) (fun q => (Y.flow t q).1)
        (Z.flow t z).1 (Y.flow t z).1 δ hδ hs hn₀ hdisp (hif _) (hig _)
        hnf.1 hng.1 hmf.1 hff.1
      have hscalar := local_small_distance_scalar δ hδ hs
      have hlog : 0 ≤ |Real.log (4*δ)| := abs_nonneg _
      have hm : 0 ≤ logOsgoodModulus δ := by unfold logOsgoodModulus; rw [if_neg hz]; positivity
      have hn := Real.pi_pos
      change _ ≤ (1+B)*(1000*(1+Real.pi))*logOsgoodModulus δ
      have hcoef : 0 ≤ (1+B)*(1000*(1+Real.pi))-1000*B*(1+Real.pi) := by nlinarith [Real.pi_pos]
      have hraw : ‖(∫ q : Phase, f₀ q • coulomb ((Z.flow t z).1-(Z.flow t q).1)) - (∫ q : Phase, f₀ q • coulomb ((Y.flow t z).1-(Y.flow t q).1))‖ ≤ B*δ*(48*Real.pi+64+256*Real.pi*|Real.log (4*δ)|) := by
        nlinarith [hnf.2,hng.2,mul_le_mul_of_nonneg_left hmf.2 (by positivity : 0 ≤ 64*δ),mul_le_mul_of_nonneg_left hff.2 (by positivity : 0 ≤ 64*δ)]
      have hextra : 0 ≤ (1000*(1+Real.pi)-(48*Real.pi+64+256*Real.pi))* (B*δ) * (1+|Real.log (4*δ)|)  := by
        apply mul_nonneg
        · apply mul_nonneg
          · nlinarith [Real.pi_pos]
          · positivity
        · positivity
      have hmid : B*δ*(48*Real.pi+64+256*Real.pi*|Real.log (4*δ)|) ≤
          (1000*B*(1+Real.pi)) * (δ*(1+|Real.log (4*δ)|)) := by
        have hdiff : 0 ≤ (1000*(1+Real.pi)-(48*Real.pi+64))* (B*δ) := by
          apply mul_nonneg <;> nlinarith [Real.pi_pos]
        have hdiff2 : 0 ≤ (1000*(1+Real.pi)-256*Real.pi)* (B*δ) * |Real.log (4*δ)| := by
          apply mul_nonneg
          · apply mul_nonneg <;> nlinarith [Real.pi_pos]
          · exact abs_nonneg _
        nlinarith
      exact hraw.trans (hmid.trans ((mul_le_mul_of_nonneg_left hscalar (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_pos]) hm)))
    · have hfbound := (norm_integral_le_integral_norm (fun y : Space => density f t y • coulomb ((Z.flow t z).1-y))).trans (hbounds t ht _).2.2.1
      have hgbound := (norm_integral_le_integral_norm (fun y : Space => density g t y • coulomb ((Y.flow t z).1-y))).trans (hbounds t ht _).2.2.2
      have hh := norm_sub_le (electricField f t (Z.flow t z).1) (electricField g t (Y.flow t z).1)
      have hscalar := local_large_distance_scalar δ B (le_of_not_gt hs) hB
      have hm : 0 ≤ logOsgoodModulus δ := by unfold logOsgoodModulus; rw [if_neg hz]; positivity
      change _ ≤ (1+B)*(1000*(1+Real.pi))*logOsgoodModulus δ
      change ‖electricField f t (Z.flow t z).1‖ ≤ B at hfbound
      change ‖electricField g t (Y.flow t z).1‖ ≤ B at hgbound
      have hcoef : 0 ≤ (1+B)*(1000*(1+Real.pi))-16*B := by nlinarith [Real.pi_pos]
      nlinarith [mul_nonneg hcoef hm]


end HFM.Revised
