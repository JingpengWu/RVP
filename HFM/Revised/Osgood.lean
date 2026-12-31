import Mathlib
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HFM.Revised
theorem log_modulus_eq (x : ℝ) (hx : 0 ≤ x) :
    (if x = 0 then 0 else x * (1 + max 0 (Real.log x⁻¹))) =
      x + max 0 (-(x * Real.log x)) := by
  by_cases hz : x = 0
  · simp [hz]
  · rw [if_neg hz, Real.log_inv]
    rw [mul_add, mul_one, mul_max_of_nonneg _ _ hx, mul_zero]
    ring_nf
theorem continuous_log_modulus :
    Continuous (fun x : ℝ => x + max 0 (-(x * Real.log x))) := by
  exact continuous_id.add (continuous_const.max Real.continuous_mul_log.neg)
theorem log_modulus_linearization (x ε : ℝ) (hx : 0 ≤ x) (he : 0 < ε) :
    x + max 0 (-(x * Real.log x)) ≤
      (1 + |Real.log ε|) * x + ε := by
  by_cases hz : x = 0
  · simp [hz, he.le]
  have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm hz)
  have hl := Real.log_le_sub_one_of_pos (div_pos he hp)
  rw [Real.log_div he.ne' hp.ne'] at hl
  have hm := mul_le_mul_of_nonneg_left hl hx
  have hd : x * (ε / x - 1) = ε - x := by field_simp
  rw [hd] at hm
  have hla := neg_le_abs (Real.log ε)
  have hb : -(x * Real.log x) ≤ x * |Real.log ε| + ε := by
    nlinarith [mul_le_mul_of_nonneg_left hla hx]
  have h0 : 0 ≤ x * |Real.log ε| + ε := by positivity
  have hh : max 0 (-(x * Real.log x)) ≤ x * |Real.log ε| + ε :=
    max_le h0 hb
  nlinarith
def ω (x : ℝ) := x + max 0 (-(x * Real.log x))
theorem local_zero (a b C : ℝ) (_hab : a ≤ b) (hC : 0 ≤ C) (hshort : C*(b-a)<1)
    (d : ℝ → ℝ) (hd : Continuous d)
    (hn : ∀ t ∈ Icc a b, 0 ≤ d t)
    (hi : ∀ t ∈ Icc a b, d t ≤ C * ∫ s in a..t, ω (d s)) :
    ∀ t ∈ Icc a b, d t = 0 := by
  have hc : Continuous (fun s => ω (d s)) := continuous_log_modulus.comp hd
  let u : ℝ → ℝ := fun t => C * ∫ s in a..t, ω (d s)
  have hu (t : ℝ) : HasDerivAt u (C*ω (d t)) t :=
    ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_mul C)
  have hun (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ u t := by
    apply mul_nonneg hC
    apply intervalIntegral.integral_nonneg ht.1
    intro s hs
    exact add_nonneg (hn s ⟨hs.1, hs.2.trans ht.2⟩) (le_max_left _ _)
  intro t ht
  have hle : d t ≤ 0 := by
    have H (n : ℝ) (hnn : 0 ≤ n) :
        d t ≤ Real.exp (C*(t-a)+(C*(t-a)-1)*n) := by
      let ε := Real.exp (-n)
      let K := C*(1+n)
      have he : 0 < ε := Real.exp_pos _
      have hk : 0 ≤ K := mul_nonneg hC (by linarith)
      have hl (s : ℝ) (hs : s ∈ Icc a b) : C*ω (d s) ≤ K*(u s+ε) := by
        have hh := log_modulus_linearization (d s) ε (hn s hs) he
        have heq : |Real.log ε| = n := by dsimp [ε]; rw [Real.log_exp, abs_neg, abs_of_nonneg hnn]
        rw [heq] at hh
        have hh' := mul_le_mul_of_nonneg_left hh hC
        have hu' := hi s hs
        change d s ≤ u s at hu'
        dsimp [K]
        dsimp [ω] at *
        nlinarith [mul_le_mul_of_nonneg_left hu' (show 0 ≤ C*(1+n) by positivity),
          mul_nonneg hC (mul_nonneg hnn he.le)]
      have hv : ContinuousOn (fun s => u s+ε) (Icc a b) :=
        (continuous_iff_continuousAt.mpr (fun s => (hu s).continuousAt)).continuousOn.add continuousOn_const
      have hbound := norm_le_gronwallBound_of_norm_deriv_right_le hv
        (fun s hs => ((hu s).add_const ε).hasDerivWithinAt)
        (show ‖u a+ε‖ ≤ ε by simp [u, abs_of_pos he])
        (fun s hs => by
          change |C * (d s + max 0 (-(d s * Real.log (d s))))| ≤ K * ‖u s + ε‖ + 0
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC
            (add_nonneg (hn s ⟨hs.1,hs.2.le⟩) (le_max_left _ _))),
            abs_of_nonneg (add_nonneg (hun s ⟨hs.1,hs.2.le⟩) he.le)]
          simpa [ω] using hl s ⟨hs.1,hs.2.le⟩)
        t ht
      rw [gronwallBound_ε0] at hbound
      have hex : ε * Real.exp (K*(t-a)) =
          Real.exp (C*(t-a)+(C*(t-a)-1)*n) := by
        dsimp [ε,K]
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hex, Real.norm_eq_abs, abs_of_nonneg (add_nonneg (hun t ht) he.le)] at hbound
      have hdt := hi t ht
      change d t ≤ u t at hdt
      linarith
    have hneg : C*(t-a)-1 < 0 := by
      have := mul_le_mul_of_nonneg_left ht.2 hC
      nlinarith
    have htend : Tendsto (fun n : ℝ => Real.exp (C*(t-a)+(C*(t-a)-1)*n)) atTop (𝓝 0) := by
      apply Real.tendsto_exp_atBot.comp
      have hm := tendsto_id.const_mul_atTop_of_neg hneg
      apply tendsto_atBot.2
      intro r
      filter_upwards [(tendsto_atBot.1 hm (r-C*(t-a)))] with n hn
      dsimp at hn ⊢
      linarith
    exact ge_of_tendsto htend (eventually_atTop.2 ⟨0, fun n hn => H n hn⟩)
  exact le_antisymm hle (hn t ht)


theorem zero_initial_log_osgood (T C : ℝ) (hT : 0 ≤ T) (hC : 0 ≤ C)
    (d : ℝ → ℝ) (hd : ContinuousOn d (Set.Icc 0 T))
    (hn : ∀ t ∈ Set.Icc 0 T, 0 ≤ d t) (hzero : d 0 = 0)
    (hineq : ∀ t ∈ Set.Icc 0 T,
      d t ≤ C * ∫ s in (0 : ℝ)..t,
        if d s = 0 then 0 else
          d s * (1 + max 0 (Real.log ((d s)⁻¹)))) :
    ∀ t ∈ Set.Icc 0 T, d t = 0 := by
  let D : ℝ → ℝ := fun s => d (max 0 (min T s))
  have hDc : Continuous D := hd.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id))
    (fun s => ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩)
  have hD (s : ℝ) (hs : s ∈ Icc 0 T) : D s = d s := by
    simp [D, min_eq_right hs.2, max_eq_right hs.1]
  have hc : Continuous (fun s => ω (D s)) := continuous_log_modulus.comp hDc
  have hii (t : ℝ) (ht : t ∈ Icc 0 T) : D t ≤ C * ∫ s in (0:ℝ)..t, ω (D s) := by
    rw [hD t ht]
    convert hineq t ht using 2
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    dsimp only
    change D s + max 0 (-(D s * Real.log (D s))) = _
    rw [hD s ⟨hs.1,hs.2.trans ht.2⟩, ← log_modulus_eq (d s) (hn s ⟨hs.1,hs.2.trans ht.2⟩)]
  let δ : ℝ := 1 / (2*(C+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsmall : C*δ < 1 := by
    dsimp [δ]
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  have hz : ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) T, t ≤ (n:ℝ)*δ → D t = 0 := by
    intro n
    induction n with
    | zero =>
      intro t ht h
      have he : t = 0 := by simpa using le_antisymm (by simpa using h) ht.1
      simpa [he, D, min_eq_right hT] using hzero
    | succ n ih =>
      intro t ht htn
      by_cases htold : t ≤ (n:ℝ)*δ
      · exact ih t ht htold
      let a : ℝ := (n:ℝ)*δ
      have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hδ.le
      have hat : a ≤ t := (lt_of_not_ge htold).le
      have haT : a ≤ T := hat.trans ht.2
      have iz : (∫ s in (0:ℝ)..a, ω (D s)) = 0 := by
        calc
          _ = ∫ s in (0:ℝ)..a, (0:ℝ) := by
            apply intervalIntegral.integral_congr
            intro s hs
            rw [uIcc_of_le ha] at hs
            dsimp only
            rw [ih s ⟨hs.1,hs.2.trans haT⟩ hs.2]
            simp [ω]
          _ = 0 := by simp
      have hlocal : ∀ r ∈ Icc a t, D r ≤ C * ∫ s in a..r, ω (D s) := by
        intro r hr
        have hh := hii r ⟨ha.trans hr.1,hr.2.trans ht.2⟩
        have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a r)
        rw [iz,zero_add] at he
        rwa [← he] at hh
      apply local_zero a t C hat hC _ D hDc
        (fun r hr => by rw [hD r ⟨ha.trans hr.1,hr.2.trans ht.2⟩]; exact hn r ⟨ha.trans hr.1,hr.2.trans ht.2⟩)
        hlocal t ⟨hat,le_rfl⟩
      have htstep : t-a ≤ δ := by
        dsimp [a]
        rw [Nat.cast_add, Nat.cast_one] at htn
        nlinarith
      exact (mul_le_mul_of_nonneg_left htstep hC).trans_lt hsmall
  intro t ht
  obtain ⟨n,hnn⟩ := exists_nat_ge (t/δ)
  rw [← hD t ht]
  apply hz n t ht
  exact (div_le_iff₀ hδ).mp hnn

end HFM.Revised
