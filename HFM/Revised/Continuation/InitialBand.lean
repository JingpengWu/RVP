import HFM.Revised.Continuation.ValueClass
import HFM.Revised.Continuation.WeightBridge
noncomputable section
open HFM HFM.Evolution MeasureTheory Filter
open scoped Topology ENNReal
namespace HFM.RevisedReplay
theorem initial_band_weight {W f₀ T f} (h₀ : ValueInitial W f₀)
    (hf : ValueLocal W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (a₀ k : ℝ)
    (ha₀ : 1 < a₀) (ha : a₀ ≤ min W.a 2) (hk : 0 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase, ∀ t ∈ times T,
      gamma z.2 ≤ gamma (Z.flow t z).2 → gamma (Z.flow t z).2 ≤ 2 * gamma z.2 →
      f₀ z * logWeight (gamma z.2)^k ≤
        C * wZero a₀ (Z.flow t z).1 * gamma (Z.flow t z).2 ^ (-W.b) *
          logWeight (gamma (Z.flow t z).2)^k := by
  have hbr (x : Space) : 1 ≤ bracket x ∧ ‖x‖ ≤ bracket x ∧ bracket x ≤ 1+‖x‖ := by
    have hs := Real.sq_sqrt (show 0 ≤ 1+‖x‖^2 by positivity)
    have hp := Real.sqrt_nonneg (1+‖x‖^2)
    dsimp [bracket]
    constructor
    · nlinarith [sq_nonneg ‖x‖]
    · constructor <;> nlinarith [norm_nonneg x]
  have hgp (p : Space) : 0 < gamma p := lt_of_lt_of_le zero_lt_one (hbr p).1
  have hl (p : Space) : 0 ≤ logWeight (gamma p) := by
    unfold logWeight
    linarith [Real.log_nonneg (show 1 ≤ gamma p from (hbr p).1)]
  have hweight (x : Space) : spatialWeight W x ≤ wZero a₀ x := by
    have hp : bracket x ^ (-W.a) ≤ bracket x ^ (-a₀) :=
      Real.rpow_le_rpow_of_exponent_le (hbr x).1 (by linarith [le_trans ha (min_le_left _ _)])
    have hlog : logWeight (bracket x) ^ (-W.sigma) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos
      · unfold logWeight; linarith [Real.log_nonneg (hbr x).1]
      · exact neg_nonpos.mpr W.sigma_nonneg
    unfold spatialWeight wZero
    calc
      _ ≤ bracket x ^ (-W.a) * 1 := mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg (hgp x).le _)
      _ ≤ _ := by simpa using hp
  obtain ⟨B,hB,hinit⟩ := h₀.2.2
  have hdatum (z : Phase) : f₀ z ≤ B * wZero a₀ z.1 * gamma z.2 ^ (-W.b) := by
    calc
      _ ≤ B * spatialWeight W z.1 * momentumWeight W z.2 := (le_abs_self _).trans (hinit z)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hweight z.1) hB)
        (Real.rpow_nonneg (hgp z.2).le _)
  have hT : 0 < T+2 := by linarith [hf.positive_time]
  refine ⟨B*(T+2)^a₀*2^W.b,mul_nonneg (mul_nonneg hB (Real.rpow_nonneg hT.le _)) (Real.rpow_nonneg (by norm_num) _),?_⟩
  intro z t ht hlo hhi
  have hODE (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) t) :
      HasDerivWithinAt (fun r => (Z.flow r z).1) (velocity .relativistic (Z.flow u z).2) (Set.Icc 0 t) u :=
    (Z.position u ⟨hu.1,hu.2.trans_lt ht.2⟩ z).mono (fun v hv => hv.1)
  have hdisp := norm_image_sub_le_of_norm_deriv_le_segment' hODE
    (fun u _ => HFM.F04Velocity.norm_velocity_relativistic_le_one (Z.flow u z).2) t ⟨ht.1,le_rfl⟩
  rw [Z.initial] at hdisp
  have hdist : ‖(Z.flow t z).1-z.1‖ ≤ T := by
    have hh : ‖(Z.flow t z).1-z.1‖ ≤ t := by simpa using hdisp
    exact hh.trans ht.2.le
  have hbxy : bracket (Z.flow t z).1 ≤ (T+2)*bracket z.1 := by
    have hn := norm_le_insert' (Z.flow t z).1 z.1
    nlinarith [(hbr (Z.flow t z).1).2.2,(hbr z.1).1,(hbr z.1).2.1, mul_nonneg hf.positive_time.le (sub_nonneg.mpr (hbr z.1).1)]
  have hc : 0 < T+2 := by linarith [hf.positive_time]
  have hwb : wZero a₀ z.1 ≤ (T+2)^a₀ * wZero a₀ (Z.flow t z).1 := by
    have hh := Real.rpow_le_rpow_of_nonpos
      (div_pos (show 0 < bracket (Z.flow t z).1 from hgp _) hc)
      ((div_le_iff₀ hc).mpr (by simpa only [mul_comm] using hbxy))
      (show -a₀ ≤ 0 by linarith)
    rw [Real.div_rpow (show 0 ≤ bracket (Z.flow t z).1 from (hgp _).le) hc.le,Real.rpow_neg hc.le,div_inv_eq_mul] at hh
    simpa only [wZero,mul_comm] using hh
  have hm : gamma z.2 ^ (-W.b) ≤ 2^W.b * gamma (Z.flow t z).2 ^ (-W.b) := by
    have hh := Real.rpow_le_rpow_of_nonpos
      (div_pos (hgp (Z.flow t z).2) (by norm_num : (0:ℝ)<2))
      (show gamma (Z.flow t z).2 / 2 ≤ gamma z.2 by linarith)
      (show -W.b ≤ 0 by linarith [W.b_gt])
    rw [Real.div_rpow (hgp _).le (by norm_num : (0:ℝ)≤2),Real.rpow_neg (by norm_num : (0:ℝ)≤2),div_inv_eq_mul] at hh
    simpa only [mul_comm] using hh
  have hlog : logWeight (gamma z.2)^k ≤ logWeight (gamma (Z.flow t z).2)^k := by
    apply Real.rpow_le_rpow (hl z.2) _ hk
    unfold logWeight
    exact add_le_add_right (Real.log_le_log (hgp z.2) hlo) 1
  calc
    _ ≤ (B * wZero a₀ z.1 * gamma z.2 ^ (-W.b)) * logWeight (gamma z.2)^k :=
      mul_le_mul_of_nonneg_right (hdatum z) (Real.rpow_nonneg (hl z.2) _)
    _ ≤ (B * ((T+2)^a₀ * wZero a₀ (Z.flow t z).1) *
        (2^W.b * gamma (Z.flow t z).2 ^ (-W.b))) * logWeight (gamma (Z.flow t z).2)^k := by
      have hw : 0 ≤ wZero a₀ (Z.flow t z).1 := Real.rpow_nonneg (hgp _).le _
      have hm0 := Real.rpow_nonneg (hgp z.2).le (-W.b)
      have hlg0 := Real.rpow_nonneg (hl z.2) k
      have hm1 := Real.rpow_nonneg (hgp (Z.flow t z).2).le (-W.b)
      have ht2 := Real.rpow_nonneg hT.le a₀
      have ht3 := Real.rpow_nonneg (show (0:ℝ) ≤ 2 by norm_num) W.b
      gcongr
    _ = _ := by ring
theorem initial_phase_envelope (W : Weights) (f₀ : Phase → ℝ)
    (h₀ : ValueInitial W f₀) (a : ℝ) (ha : a ≤ W.a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x p : Space,
      f₀ (x,p) ≤ B*wZero a x*gamma p^(-W.b) := by
  obtain ⟨B,hB,hb⟩ := h₀.2.2
  refine ⟨B,hB,?_⟩
  intro x p
  have hx : 1 ≤ bracket x := by
    unfold bracket
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])
  have hw : spatialWeight W x ≤ wZero a x := by
    have hpow := Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg ha)
    have hlog : logWeight (bracket x)^(-W.sigma) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos
      · unfold logWeight; linarith [Real.log_nonneg hx]
      · exact neg_nonpos.mpr W.sigma_nonneg
    exact (mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg (le_trans zero_le_one hx) _)).trans
      (by simpa [spatialWeight,wZero] using hpow)
  exact ((le_abs_self _).trans (hb (x,p))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hB)
      (Real.rpow_nonneg (by unfold gamma bracket; positivity) _))

end HFM.RevisedReplay
