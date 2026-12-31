import HFM.Framework.AngularCapInterfaces
import HFM.Framework.LatitudeInterfaces
import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
namespace HFM.Static.FarAngularCandidate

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
private theorem inverse_sqrt_moment (δ L a : ℝ) (hδ : 0 < δ) (hL : 0 < L) :
    (∫⁻ t : ℝ in Set.Icc (-L) L, nn ((a^2+t^2)/Real.sqrt (δ^2+t^2))) ≤
      nn (2*L^2+4*a^2*Real.log (1+L/δ)) := by
  let g : ℝ → ℝ := fun t => (Real.sqrt (δ^2+t^2))⁻¹
  let q : ℝ → ℝ := fun t => (a^2+t^2)/Real.sqrt (δ^2+t^2)
  have hpos (t : ℝ) : 0 < Real.sqrt (δ^2+t^2) := Real.sqrt_pos.mpr (by positivity)
  have hgc : Continuous g :=
    (continuous_const.add (continuous_id.pow 2)).sqrt.inv₀ (fun t => (hpos t).ne')
  have hqc : Continuous q :=
    (continuous_const.add (continuous_id.pow 2)).div
      (continuous_const.add (continuous_id.pow 2)).sqrt (fun t => (hpos t).ne')
  have hgi : IntegrableOn g (Set.Icc (-L) L) := hgc.continuousOn.integrableOn_Icc
  have hqi : IntegrableOn q (Set.Icc (-L) L) := hqc.continuousOn.integrableOn_Icc
  have hgn (t : ℝ) : 0 ≤ g t := by dsimp [g]; positivity
  have hqn (t : ℝ) : 0 ≤ q t := by dsimp [q]; positivity
  have hlog : 0 ≤ Real.log (1+L/δ) := Real.log_nonneg (by have := div_pos hL hδ; linarith)
  have hgint : (∫ t in Set.Icc (-L) L, g t) ≤ 4*Real.log (1+L/δ) := by
    have hh := inverse_sqrt_log δ L hδ hL
    rw [show (∫⁻ t : ℝ in Set.Icc (-L) L, nn ((Real.sqrt (δ^2+t^2))⁻¹)) =
      ENNReal.ofReal (∫ t in Set.Icc (-L) L, g t) by
      exact (ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hgn)).symm] at hh
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
  have hpt (t : ℝ) (ht : t ∈ Set.Icc (-L) L) : q t ≤ a^2*g t+L := by
    have hab : |t| ≤ L := abs_le.mpr ht
    have hs : |t| ≤ Real.sqrt (δ^2+t^2) := by
      have he := Real.sq_sqrt (show 0 ≤ δ^2+t^2 by positivity)
      nlinarith [abs_nonneg t,sq_abs t,Real.sqrt_nonneg (δ^2+t^2)]
    have hmul : t^2 ≤ L*Real.sqrt (δ^2+t^2) := by
      have h1 := mul_le_mul_of_nonneg_left hs (abs_nonneg t)
      have h2 := mul_le_mul_of_nonneg_right hab (hpos t).le
      nlinarith [sq_abs t]
    have hh : t^2/Real.sqrt (δ^2+t^2) ≤ L := (div_le_iff₀ (hpos t)).mpr hmul
    dsimp [q,g]
    rw [add_div,div_eq_mul_inv (a^2)]
    linarith
  have hri : IntegrableOn (fun t => a^2*g t+L) (Set.Icc (-L) L) :=
    (hgi.const_mul _).add (integrableOn_const (by simp))
  have hint : (∫ t in Set.Icc (-L) L, q t) ≤ 2*L^2+4*a^2*Real.log (1+L/δ) := by
    calc
      _ ≤ ∫ t in Set.Icc (-L) L, (a^2*g t+L) := by
        apply integral_mono_ae hqi hri
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact hpt t ht
      _ = a^2*(∫ t in Set.Icc (-L) L, g t)+2*L^2 := by
        rw [integral_add (hgi.const_mul _) (integrableOn_const (by simp)),integral_const_mul,integral_const]
        simp only [Measure.real,Measure.restrict_apply_univ,Real.volume_Icc,smul_eq_mul]
        rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ L-(-L))]
        ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hgint (sq_nonneg a)]
  rw [show (∫⁻ t : ℝ in Set.Icc (-L) L, nn ((a^2+t^2)/Real.sqrt (δ^2+t^2))) =
      ENNReal.ofReal (∫ t in Set.Icc (-L) L, q t) by
    exact (ofReal_integral_eq_lintegral_ofReal hqi (ae_of_all _ hqn)).symm]
  exact ENNReal.ofReal_le_ofReal hint

private theorem annular_area : ∃ C : ℝ, 0 < C ∧ ∀ (x : E) (σ : ℝ),
    ‖x‖ = 1 → 0 < σ → σ ≤ 1/64 →
    (volume : Measure E).toSphere
      {u : Metric.sphere (0:E) 1 | σ ≤ ‖x-dot x (u:E) • (u:E)‖ ∧
        ‖x-dot x (u:E) • (u:E)‖ < 2*σ} ≤ nn (C*σ^2) := by
  classical
  obtain ⟨K,hK,hcap⟩ := P04_sphere_cap_latitude_pushforward
  refine ⟨32*K,by positivity,?_⟩
  intro x σ hx hσ hσ1
  have hv : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (fun _ : Fin 3 => x)) := by
    rw [orthonormal_subsingleton_iff]
    intro i
    exact hx
  obtain ⟨B,hB⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℝ E = Fintype.card (Fin 3))
  have hB0 : B 0 = x := hB 0 (by simp)
  have hω : ‖B 1‖ = 1 := B.orthonormal.norm_eq_one 1
  have hdot : dot (B 1) x = 0 := by
    rw [←hB0]
    exact B.orthonormal.inner_eq_zero (by decide : (1:Fin 3) ≠ 0)
  have ha : α (B 1) x ≤ 8*σ := by simp [α,hdot]; positivity
  have h := hcap (B 1) x σ hω hx hσ hσ1 ha (fun _ => 1) measurable_const (fun _ => zero_le_one)
  simp only [nn,ENNReal.ofReal_one,lintegral_const,one_mul,Measure.restrict_apply_univ,Real.volume_Icc] at h
  rw [←ENNReal.ofReal_mul (by positivity : 0 ≤ K*σ)] at h
  have he : K*σ*(16*σ-(-16*σ)) = (32*K)*σ^2 := by ring
  simpa only [he,nn] using h

private theorem annular_critical (ω x : E) (δ σ a K : ℝ)
    (hω : ‖ω‖=1) (hx : ‖x‖=1) (hδ : 0<δ) (hσ : 0<σ) (hσ1 : σ≤1/64)
    (ha : α ω x = a) (ha0 : 0≤a) (ha8 : a≤8*σ)
    (hK : 0<K)
    (hcap : ∀ f : ℝ → ℝ, Measurable f → (∀ t, 0≤f t) →
      (∫⁻ u : Metric.sphere (0:E) 1 in
        {u | σ ≤ ‖x-dot x (u:E) • (u:E)‖ ∧ ‖x-dot x (u:E) • (u:E)‖ < 2*σ},
        nn (f (dot ω (u:E))) ∂(volume : Measure E).toSphere) ≤
        nn (K*σ) * ∫⁻ t : ℝ in Set.Icc (-16*σ) (16*σ), nn (f t)) :
    (∫⁻ u : Metric.sphere (0:E) 1, nn (min 1 ((a^2+dot ω (u:E)^2)/
        ‖x-dot x (u:E) • (u:E)‖^2) /
        (‖x-dot x (u:E) • (u:E)‖*Real.sqrt (δ^2+dot ω (u:E)^2)))
        ∂(volume : Measure E).toSphere.restrict
          {u | σ ≤ ‖x-dot x (u:E) • (u:E)‖ ∧ ‖x-dot x (u:E) • (u:E)‖ < 2*σ}) ≤
      nn (K*σ) * ∫⁻ t : ℝ in Set.Icc (-16*σ) (16*σ), nn ((a^2+t^2)/(σ^3*Real.sqrt (δ^2+t^2))) := by
  let S : Set (Metric.sphere (0:E) 1) :=
    {u | σ ≤ ‖x-dot x (u:E) • (u:E)‖ ∧ ‖x-dot x (u:E) • (u:E)‖ < 2*σ}
  let f : ℝ → ℝ := fun t => (a^2+t^2)/(σ^3*Real.sqrt (δ^2+t^2))
  have hfm : Measurable f := by
    have hc : Continuous f := by
      dsimp [f]
      apply Continuous.div
        (continuous_const.add (continuous_id.pow 2))
        (continuous_const.mul ((continuous_const.add (continuous_id.pow 2)).sqrt))
      intro t
      have hpos : 0 < δ^2+t^2 := by nlinarith [sq_nonneg t]
      exact ne_of_gt (mul_pos (by positivity : 0 < σ^3)
        (Real.sqrt_pos.mpr hpos))
    exact hc.measurable
  have hfn (t : ℝ) : 0≤f t := by dsimp [f]; positivity
  calc
    _ ≤ ∫⁻ u : Metric.sphere (0:E) 1 in S, nn (f (dot ω (u:E))) ∂(volume : Measure E).toSphere := by
      apply lintegral_mono_ae
      have hmeas : MeasurableSet S := by
        have hdotx : Continuous (fun u : Metric.sphere (0:E) 1 => dot x (u:E)) := by
          unfold dot
          fun_prop
        have hfun : Continuous (fun u : Metric.sphere (0:E) 1 => ‖x-dot x (u:E) • (u:E)‖) := by
          unfold dot
          fun_prop
        exact (measurableSet_Ici.preimage hfun.measurable).inter
          (measurableSet_Iio.preimage hfun.measurable)
      filter_upwards [ae_restrict_mem hmeas] with u hu
      change nn _ ≤ nn (f (dot ω (u:E)))
      apply ENNReal.ofReal_le_ofReal
      have hs : σ ≤ ‖x-dot x (u:E) • (u:E)‖ := hu.1
      have hroot : 0<Real.sqrt (δ^2+dot ω (u:E)^2) := Real.sqrt_pos.mpr (by positivity)
      have hspos : 0<‖x-dot x (u:E) • (u:E)‖ := lt_of_lt_of_le hσ hs
      have hden : σ^2 ≤ ‖x-dot x (u:E) • (u:E)‖^2 := by nlinarith
      have hnum : 0≤a^2+dot ω (u:E)^2 := by positivity
      have hmin : min 1 ((α ω x^2+dot ω (u:E)^2)/‖x-dot x (u:E) • (u:E)‖^2) ≤
          (a^2+dot ω (u:E)^2)/σ^2 := by
        rw [ha]
        apply (min_le_right _ _).trans
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      dsimp [f]
      apply (div_le_div_iff₀ (mul_pos hspos hroot) (mul_pos (by positivity) hroot)).2
      have hden2 : σ^3 ≤ ‖x-dot x (u:E) • (u:E)‖ * σ^2 := by nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg σ)]
      have hs3 : σ^3 ≤ ‖x-dot x (u:E) • (u:E)‖^3 := by nlinarith [hs]
      have hmin' : min 1 ((a^2+dot ω (u:E)^2)/‖x-dot x (u:E) • (u:E)‖^2) ≤
          (a^2+dot ω (u:E)^2)/‖x-dot x (u:E) • (u:E)‖^2 := min_le_right _ _
      have hscale : σ^3/‖x-dot x (u:E) • (u:E)‖^2 ≤ ‖x-dot x (u:E) • (u:E)‖ :=
        (div_le_iff₀ (by positivity : 0 < ‖x-dot x (u:E) • (u:E)‖^2)).2 (by nlinarith [hs3])
      have hnumdiv : (a^2+dot ω (u:E)^2)/‖x-dot x (u:E) • (u:E)‖^2 *
          (σ^3*Real.sqrt (δ^2+dot ω (u:E)^2)) ≤
          (a^2+dot ω (u:E)^2)* (‖x-dot x (u:E) • (u:E)‖*Real.sqrt (δ^2+dot ω (u:E)^2)) := by
        calc
          _ = (σ^3/‖x-dot x (u:E) • (u:E)‖^2) *
            ((a^2+dot ω (u:E)^2)*Real.sqrt (δ^2+dot ω (u:E)^2)) := by ring
          _ ≤ ‖x-dot x (u:E) • (u:E)‖ *
            ((a^2+dot ω (u:E)^2)*Real.sqrt (δ^2+dot ω (u:E)^2)) :=
            mul_le_mul_of_nonneg_right hscale (by positivity)
          _ = _ := by ring
      exact (mul_le_mul_of_nonneg_right hmin' (by positivity)).trans hnumdiv
    _ ≤ _ := hcap f hfm hfn

private theorem annular_small_delta (ω x : E) (δ σ a : ℝ)
    (hω : ‖ω‖=1) (hx : ‖x‖=1) (hδ : 0<δ) (hσ : 0<σ)
    (ha : α ω x = a) :
    (∫⁻ u : Metric.sphere (0:E) 1,
      nn (min 1 ((a^2+dot ω (u:E)^2)/‖x-dot x (u:E) • (u:E)‖^2) /
        (‖x-dot x (u:E) • (u:E)‖*Real.sqrt (δ^2+dot ω (u:E)^2)))
        ∂(volume : Measure E).toSphere.restrict
          {u | σ ≤ ‖x-dot x (u:E) • (u:E)‖ ∧ ‖x-dot x (u:E) • (u:E)‖ < 2*σ}) ≤
      nn (1/(σ*δ)) * (volume : Measure E).toSphere
          {u : Metric.sphere (0:E) 1 | σ ≤ ‖x-dot x (u:E) • (u:E)‖ ∧
            ‖x-dot x (u:E) • (u:E)‖ < 2*σ} := by
  let S : Set (Metric.sphere (0:E) 1) :=
    {u | σ ≤ ‖x-dot x (u:E) • (u:E)‖ ∧ ‖x-dot x (u:E) • (u:E)‖ < 2*σ}
  calc
    _ ≤ ∫⁻ u : Metric.sphere (0:E) 1, nn (1/(σ*δ)) ∂(volume : Measure E).toSphere.restrict S := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (by
        have hc : Continuous (fun u : Metric.sphere (0:E) 1 => ‖x-dot x (u:E) • (u:E)‖) := by unfold dot; fun_prop
        exact (measurableSet_Ici.preimage hc.measurable).inter (measurableSet_Iio.preimage hc.measurable))] with u hu
      change nn _ ≤ nn _
      apply ENNReal.ofReal_le_ofReal
      have hs : σ ≤ ‖x-dot x (u:E) • (u:E)‖ := hu.1
      have hr : δ ≤ Real.sqrt (δ^2+dot ω (u:E)^2) := by
        have hn := Real.sq_sqrt (show 0≤δ^2+dot ω (u:E)^2 by positivity)
        have hp := Real.sqrt_nonneg (δ^2+dot ω (u:E)^2)
        nlinarith
      have hmin : min 1 ((a^2+dot ω (u:E)^2)/‖x-dot x (u:E) • (u:E)‖^2) ≤ 1 := min_le_left _ _
      rw [div_le_div_iff₀
        (mul_pos (lt_of_lt_of_le hσ hs) (Real.sqrt_pos.mpr (by positivity)))
        (mul_pos hσ hδ)]
      have hm := mul_le_mul hs hr hδ.le (norm_nonneg _)
      have hmin0 : 0 ≤ min 1 ((a^2+dot ω (u:E)^2)/‖x-dot x (u:E) • (u:E)‖^2) := by positivity
      calc
        _ = min 1 ((a^2+dot ω (u:E)^2)/‖x-dot x (u:E) • (u:E)‖^2) * (σ*δ) := by ring
        _ ≤ 1*(σ*δ) := mul_le_mul_of_nonneg_right hmin (mul_nonneg hσ.le hδ.le)
        _ ≤ 1*(‖x-dot x (u:E) • (u:E)‖*Real.sqrt (δ^2+dot ω (u:E)^2)) := by gcongr
    _ = _ := by simp [S, lintegral_const]

private theorem annular_small_delta_area : ∃ C>0, ∀ (ω x : E) (δ σ a : ℝ),
    ‖ω‖=1 → ‖x‖=1 → 0<δ → 0<σ → σ≤1/64 → α ω x = a →
    (∫⁻ u : Metric.sphere (0:E) 1,
      nn (min 1 ((a^2+dot ω (u:E)^2)/‖x-dot x (u:E) • (u:E)‖^2) /
        (‖x-dot x (u:E) • (u:E)‖*Real.sqrt (δ^2+dot ω (u:E)^2)))
        ∂(volume : Measure E).toSphere.restrict
          {u | σ ≤ ‖x-dot x (u:E) • (u:E)‖ ∧ ‖x-dot x (u:E) • (u:E)‖ < 2*σ}) ≤
      nn (C*σ/δ) := by
  obtain ⟨C,hC,harea⟩ := annular_area
  refine ⟨C,hC,?_⟩
  intro ω x δ σ a hω hx hδ hσ hσ1 ha
  have hA := annular_small_delta ω x δ σ a hω hx hδ hσ ha
  have hB := harea x σ hx hσ hσ1
  calc
    _ ≤ nn (1/(σ*δ)) * nn (C*σ^2) := le_trans hA
      (mul_le_mul_of_nonneg_left hB (by positivity))
    _ = nn (C*σ/δ) := by
      change ENNReal.ofReal (1/(σ*δ)) * ENNReal.ofReal (C*σ^2) = ENNReal.ofReal (C*σ/δ)
      rw [← ENNReal.ofReal_mul (by positivity : 0≤1/(σ*δ))]
      congr 1
      field_simp

private theorem annular_large_alpha : ∃ C>0, ∀ (ω x : E) (δ σ : ℝ),
    ‖ω‖=1 → ‖x‖=1 → 0<δ → 0<σ → σ≤1/64 → 8*σ ≤ α ω x →
    (∫⁻ u : Metric.sphere (0:E) 1,
      nn (min 1 ((α ω x^2+dot ω (u:E)^2)/‖x-dot x (u:E) • (u:E)‖^2) /
        (‖x-dot x (u:E) • (u:E)‖*Real.sqrt (δ^2+dot ω (u:E)^2)))
        ∂(volume : Measure E).toSphere.restrict
          {u | σ ≤ ‖x-dot x (u:E) • (u:E)‖ ∧ ‖x-dot x (u:E) • (u:E)‖ < 2*σ}) ≤
      nn (C*σ/(α ω x)) := by
  obtain ⟨C,hC,harea⟩ := annular_area
  refine ⟨2*C,by positivity,?_⟩
  intro ω x δ σ hω hx hδ hσ hσ1 hlarge
  have ha0 : 0 < α ω x := by linarith
  let S : Set (Metric.sphere (0:E) 1) :=
    {u | σ ≤ ‖x-dot x (u:E) • (u:E)‖ ∧ ‖x-dot x (u:E) • (u:E)‖ < 2*σ}
  have hmeas : MeasurableSet S := by
    have hc : Continuous (fun u : Metric.sphere (0:E) 1 => ‖x-dot x (u:E) • (u:E)‖) := by unfold dot; fun_prop
    exact (measurableSet_Ici.preimage hc.measurable).inter (measurableSet_Iio.preimage hc.measurable)
  have hpoint (u : Metric.sphere (0:E) 1) (hu : u∈S) :
      min 1 ((α ω x^2+dot ω (u:E)^2)/‖x-dot x (u:E) • (u:E)‖^2) /
        (‖x-dot x (u:E) • (u:E)‖*Real.sqrt (δ^2+dot ω (u:E)^2)) ≤ 2/(α ω x*σ) := by
    have hs : σ ≤ ‖x-dot x (u:E) • (u:E)‖ := hu.1
    have hspos : 0<‖x-dot x (u:E) • (u:E)‖ := lt_of_lt_of_le hσ hs
    have hu1 : ‖(u:E)‖=1 := by simpa using u.2
    have hgram : ‖x-dot x (u:E) • (u:E)‖^2 = 1-(dot x (u:E))^2 := by
      rw [norm_sub_sq_real]
      simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hu1,hx,dot,real_inner_smul_right]
      ring
    have hsign : ∃ e : ℝ, |e|=1 ∧ ‖(u:E)-e • x‖≤2*‖x-dot x (u:E) • (u:E)‖ := by
      by_cases hd : 0≤dot x (u:E)
      · refine ⟨1,by norm_num,?_⟩
        have hg : ‖(u:E)-x‖^2=2-2*dot x (u:E) := by rw [norm_sub_sq_real,hu1,hx]; simp [dot,real_inner_comm]; ring
        have hb : dot x (u:E)≤1 := by simpa [dot,hx,hu1] using real_inner_le_norm x (u:E)
        simpa using (show ‖(u:E)-x‖≤2*‖x-dot x (u:E) • (u:E)‖ by nlinarith [hgram, hg])
      · refine ⟨-1,by norm_num,?_⟩
        have hg : ‖(u:E)+x‖^2=2+2*dot x (u:E) := by rw [norm_add_sq_real,hu1,hx]; simp [dot,real_inner_comm]; ring
        have hb : -1≤dot x (u:E) := by
          have ht : |dot x (u:E)|≤1 := by simpa [dot,hx,hu1] using abs_real_inner_le_norm x (u:E)
          exact (abs_le.mp ht).1
        simpa [sub_neg_eq_add] using (show ‖(u:E)+x‖≤2*‖x-dot x (u:E) • (u:E)‖ by nlinarith [hgram, hg])
    obtain ⟨e,he,hn⟩ := hsign
    have hbeta : |α ω x - (|dot ω (u:E)|)|≤2*‖x-dot x (u:E) • (u:E)‖ := by
      have hcs : |dot ω ((u:E)-e • x)|≤‖(u:E)-e • x‖ := by simpa [dot,hω] using abs_real_inner_le_norm ω ((u:E)-e • x)
      have hcs' : |dot ω (u:E)-e*dot ω x|≤‖(u:E)-e • x‖ := by simpa [dot,inner_sub_right,real_inner_smul_right] using hcs
      have hab := abs_abs_sub_abs_le_abs_sub (dot ω (u:E)) (e*dot ω x)
      have hab' : |(|dot ω (u:E)|)-(|dot ω x|)|≤‖(u:E)-e • x‖ := by simpa only [abs_mul,he,one_mul] using hab.trans hcs'
      simpa only [α,hx,div_one,abs_sub_comm] using hab'.trans hn
    have hb := (abs_le.mp hbeta).2
    have hsup : ‖x-dot x (u:E) • (u:E)‖ < 2*σ := hu.2
    have hbeta0 : α ω x/2≤|dot ω (u:E)| := by linarith
    have hroot : α ω x/2≤Real.sqrt (δ^2+dot ω (u:E)^2) := by
      have hn := Real.sq_sqrt (show 0≤δ^2+dot ω (u:E)^2 by positivity)
      have hp := Real.sqrt_nonneg (δ^2+dot ω (u:E)^2)
      nlinarith [sq_abs (dot ω (u:E))]
    have ha0 : 0 < α ω x := by linarith
    have hmin : min 1 ((α ω x^2+dot ω (u:E)^2)/‖x-dot x (u:E) • (u:E)‖^2)≤1 := min_le_left _ _
    rw [div_le_div_iff₀ (mul_pos hspos (Real.sqrt_pos.mpr (by positivity))) (mul_pos (by positivity) hσ)]
    have hden : α ω x*σ≤2*(‖x-dot x (u:E) • (u:E)‖*Real.sqrt (δ^2+dot ω (u:E)^2)) := by
      have hprod := mul_le_mul hs hroot (by positivity : 0≤α ω x/2) (norm_nonneg _)
      nlinarith
    calc
      _ ≤ 1*(α ω x*σ) := mul_le_mul_of_nonneg_right hmin (by positivity)
      _ = α ω x*σ := by ring
      _ ≤ 2*(‖x-dot x (u:E) • (u:E)‖*Real.sqrt (δ^2+dot ω (u:E)^2)) := hden
  calc
    _ ≤ ∫⁻ u : Metric.sphere (0:E) 1 in S, nn (2/(α ω x*σ)) ∂(volume : Measure E).toSphere := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hmeas] with u hu
      apply ENNReal.ofReal_le_ofReal
      exact hpoint u hu
    _ = nn (2/(α ω x*σ)) * (volume : Measure E).toSphere S := by simp [S, lintegral_const]
    _ ≤ nn (2/(α ω x*σ)) * nn (C*σ^2) :=
      mul_le_mul_of_nonneg_left (harea x σ hx hσ hσ1) (by positivity)
    _ = nn (2*C*σ/(α ω x)) := by
      simp only [nn]
      rw [←ENNReal.ofReal_mul (by positivity : 0≤2/(α ω x*σ))]
      congr 1
      field_simp

private theorem annular_critical_closed : ∃ K : ℝ, 0 < K ∧
    ∀ (ω x : E) (δ σ : ℝ), ‖ω‖=1 → ‖x‖=1 → 0<δ → 0<σ → σ≤1/64 → α ω x≤8*σ →
    (∫⁻ u : Metric.sphere (0:E) 1,
      nn (min 1 ((α ω x^2+dot ω (u:E)^2)/‖x-dot x (u:E) • (u:E)‖^2) /
        (‖x-dot x (u:E) • (u:E)‖*Real.sqrt (δ^2+dot ω (u:E)^2)))
        ∂(volume : Measure E).toSphere.restrict
          {u | σ ≤ ‖x-dot x (u:E) • (u:E)‖ ∧ ‖x-dot x (u:E) • (u:E)‖ < 2*σ}) ≤
      nn (K*σ) * ∫⁻ t : ℝ in Set.Icc (-16*σ) (16*σ),
        nn (((α ω x)^2+t^2)/(σ^3*Real.sqrt (δ^2+t^2))) := by
  obtain ⟨K,hK,hcap⟩ := P04_sphere_cap_latitude_pushforward
  refine ⟨K,hK,?_⟩
  intro ω x δ σ hω hx hδ hσ hσ1 ha
  apply annular_critical ω x δ σ (α ω x) K hω hx hδ hσ hσ1 rfl
    (by unfold α; positivity) ha hK
  exact hcap ω x σ hω hx hσ hσ1 ha

private theorem critical_moment_scaled (δ σ a : ℝ) (hδ : 0<δ) (hσ : 0<σ) :
    (∫⁻ t : ℝ in Set.Icc (-16*σ) (16*σ),
      nn ((a^2+t^2)/(σ^3*Real.sqrt (δ^2+t^2)))) ≤
      nn ((2*(16*σ)^2+4*a^2*Real.log (1+16*σ/δ))/σ^3) := by
  have hm := inverse_sqrt_moment δ (16*σ) a hδ (by positivity)
  have hm' : (∫⁻ t : ℝ in Set.Icc (-16*σ) (16*σ), nn ((a^2+t^2)/Real.sqrt (δ^2+t^2))) ≤
      nn (2*(16*σ)^2+4*a^2*Real.log (1+16*σ/δ)) := by convert hm using 1 <;> ring_nf
  have he : (∫⁻ t : ℝ in Set.Icc (-16*σ) (16*σ),
      nn ((a^2+t^2)/(σ^3*Real.sqrt (δ^2+t^2)))) =
      nn (1/σ^3) * (∫⁻ t : ℝ in Set.Icc (-16*σ) (16*σ),
        nn ((a^2+t^2)/Real.sqrt (δ^2+t^2))) := by
    change _ = ENNReal.ofReal (1/σ^3) * _
    rw [← lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top)]
    apply lintegral_congr
    intro t
    simp only [nn, ← ENNReal.ofReal_mul (by positivity : 0≤1/σ^3)]
    congr 1
    ring
  rw [he]
  calc
    _ ≤ nn (1/σ^3) * nn (2*(16*σ)^2+4*a^2*Real.log (1+16*σ/δ)) :=
      mul_le_mul_of_nonneg_left hm' (by positivity)
    _ = _ := by
      change ENNReal.ofReal (1/σ^3) * ENNReal.ofReal _ = ENNReal.ofReal _
      rw [← ENNReal.ofReal_mul (by positivity : 0≤1/σ^3)]
      congr 1
      ring

private theorem annular_critical_bound : ∃ K : ℝ, 0 < K ∧
    ∀ (ω x : E) (δ σ : ℝ), ‖ω‖=1 → ‖x‖=1 → 0<δ → 0<σ → σ≤1/64 → α ω x≤8*σ →
    (∫⁻ u : Metric.sphere (0:E) 1,
      nn (min 1 ((α ω x^2+dot ω (u:E)^2)/‖x-dot x (u:E) • (u:E)‖^2) /
        (‖x-dot x (u:E) • (u:E)‖*Real.sqrt (δ^2+dot ω (u:E)^2)))
        ∂(volume : Measure E).toSphere.restrict
          {u | σ ≤ ‖x-dot x (u:E) • (u:E)‖ ∧ ‖x-dot x (u:E) • (u:E)‖ < 2*σ}) ≤
      nn (K*(512+4*(α ω x/σ)^2*Real.log (1+16*σ/δ))) := by
  obtain ⟨K,hK,hcrit⟩ := annular_critical_closed
  refine ⟨K,hK,?_⟩
  intro ω x δ σ hω hx hδ hσ hσ1 ha
  have hm := critical_moment_scaled δ σ (α ω x) hδ hσ
  calc
    _ ≤ nn (K*σ) * ∫⁻ t : ℝ in Set.Icc (-16*σ) (16*σ),
        nn (((α ω x)^2+t^2)/(σ^3*Real.sqrt (δ^2+t^2))) := hcrit ω x δ σ hω hx hδ hσ hσ1 ha
    _ ≤ nn (K*σ) * nn ((2*(16*σ)^2+4*(α ω x)^2*Real.log (1+16*σ/δ))/σ^3) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by
      simp only [nn]
      rw [← ENNReal.ofReal_mul (by positivity : 0≤K*σ)]
      congr 1
      field_simp
      <;> ring

private theorem dyadic_cover (τ s : ℝ) (hτ : 0<τ) (hs : 0<s) (hst : s<τ) :
    ∃ n : ℕ, τ*(1/2:ℝ)^(n+1) ≤ s ∧ s < 2*(τ*(1/2:ℝ)^(n+1)) := by
  have hex : ∃ m : ℕ, τ*(1/2:ℝ)^m ≤ s := by
    obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (div_pos hs hτ) (by norm_num : (1/2:ℝ)<1)
    exact ⟨m, by simpa only [mul_comm] using le_of_lt ((lt_div_iff₀ hτ).mp hm)⟩
  let m := Nat.find hex
  have hm : τ*(1/2:ℝ)^m ≤ s := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h
    simp [h] at hm
    linarith
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  refine ⟨n, ?_, ?_⟩
  · simpa [hn] using hm
  · have hp := Nat.find_min hex (show n < Nat.find hex by change n < m; rw [hn]; omega)
    have hprev : s < τ*(1/2:ℝ)^n := lt_of_not_ge hp
    rw [pow_succ]
    nlinarith

private theorem zero_radius_integrands (ω x u : E) (δ : ℝ)
    (hs : ‖x-dot x u • u‖ = 0) :
    nn (min 1 ((α ω x^2+dot ω u^2)/‖x-dot x u • u‖^2) /
      (‖x-dot x u • u‖*Real.sqrt (δ^2+dot ω u^2))) = 0 ∧
    nn (‖x-dot x u • u‖⁻¹) = 0 := by
  simp [hs,nn]

private theorem dyadic_integral_cover (x : E) (τ : ℝ) (hτ : 0<τ)
    (f : Metric.sphere (0:E) 1 → ℝ≥0∞) :
    (∫⁻ u : Metric.sphere (0:E) 1 in
      {u | 0 < ‖x-dot x (u:E) • (u:E)‖ ∧ ‖x-dot x (u:E) • (u:E)‖ < τ}, f u
      ∂(volume : Measure E).toSphere) ≤
    ∑' n : ℕ, ∫⁻ u : Metric.sphere (0:E) 1 in
      {u | τ*(1/2:ℝ)^(n+1) ≤ ‖x-dot x (u:E) • (u:E)‖ ∧
        ‖x-dot x (u:E) • (u:E)‖ < 2*(τ*(1/2:ℝ)^(n+1))}, f u
      ∂(volume : Measure E).toSphere := by
  let A : ℕ → Set (Metric.sphere (0:E) 1) := fun n =>
    {u | τ*(1/2:ℝ)^(n+1) ≤ ‖x-dot x (u:E) • (u:E)‖ ∧
      ‖x-dot x (u:E) • (u:E)‖ < 2*(τ*(1/2:ℝ)^(n+1))}
  have hsub : {u : Metric.sphere (0:E) 1 | 0 < ‖x-dot x (u:E) • (u:E)‖ ∧
      ‖x-dot x (u:E) • (u:E)‖ < τ} ⊆ ⋃ n, A n := by
    intro u hu
    obtain ⟨n,hn⟩ := dyadic_cover τ _ hτ hu.1 hu.2
    exact Set.mem_iUnion.mpr ⟨n,hn⟩
  exact (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl).trans (lintegral_iUnion_le A f)

private theorem annular_inverse_radius (x : E) (σ : ℝ)
    (hx : ‖x‖=1) (hσ : 0<σ) (hσ1 : σ≤1/64) : ∃ C>0,
    (∫⁻ u : Metric.sphere (0:E) 1,
      nn (‖x-dot x (u:E) • (u:E)‖⁻¹)
      ∂(volume : Measure E).toSphere.restrict
        {u | σ ≤ ‖x-dot x (u:E) • (u:E)‖ ∧ ‖x-dot x (u:E) • (u:E)‖ < 2*σ}) ≤ nn (C*σ) := by
  obtain ⟨C,hC,harea⟩ := annular_area
  refine ⟨C,hC,?_⟩
  let S : Set (Metric.sphere (0:E) 1) :=
    {u | σ ≤ ‖x-dot x (u:E) • (u:E)‖ ∧ ‖x-dot x (u:E) • (u:E)‖ < 2*σ}
  have hmeas : MeasurableSet S := by
    have hc : Continuous (fun u : Metric.sphere (0:E) 1 => ‖x-dot x (u:E) • (u:E)‖) := by unfold dot; fun_prop
    exact (measurableSet_Ici.preimage hc.measurable).inter (measurableSet_Iio.preimage hc.measurable)
  calc
    _ ≤ ∫⁻ u : Metric.sphere (0:E) 1 in S, nn (σ⁻¹) ∂(volume : Measure E).toSphere := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hmeas] with u hu
      apply ENNReal.ofReal_le_ofReal
      exact (inv_le_inv₀ (lt_of_lt_of_le hσ hu.1) hσ).2 hu.1
    _ = nn (σ⁻¹)*(volume : Measure E).toSphere S := by simp [S,lintegral_const]
    _ ≤ nn (σ⁻¹)*nn (C*σ^2) := mul_le_mul_of_nonneg_left (harea x σ hx hσ hσ1) (by positivity)
    _ = nn (C*σ) := by
      simp only [nn]
      rw [← ENNReal.ofReal_mul (by positivity : 0≤σ⁻¹)]
      congr 1
      field_simp

private theorem inverse_radius_small_sum : ∃ C>0, ∀ (x : E), ‖x‖=1 →
    (∫⁻ u : Metric.sphere (0:E) 1 in
      {u | 0 < ‖x-dot x (u:E) • (u:E)‖ ∧ ‖x-dot x (u:E) • (u:E)‖ < 1/64},
      nn (‖x-dot x (u:E) • (u:E)‖⁻¹) ∂(volume : Measure E).toSphere) ≤ nn C := by
  obtain ⟨K,hK,harea⟩ := annular_area
  refine ⟨K/64,by positivity,?_⟩
  intro x hx
  have hc := dyadic_integral_cover x (1/64) (by norm_num)
    (fun u => nn (‖x-dot x (u:E) • (u:E)‖⁻¹))
  apply hc.trans
  calc
    _ ≤ ∑' n : ℕ, nn (K*((1/64:ℝ)*(1/2:ℝ)^(n+1))) := by
      apply ENNReal.tsum_le_tsum
      intro n
      let σ : ℝ := (1/64:ℝ)*(1/2:ℝ)^(n+1)
      have hs : 0<σ := by dsimp [σ]; positivity
      have hs1 : σ≤1/64 := by
        dsimp [σ]
        have hp : (1/2:ℝ)^(n+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      let S : Set (Metric.sphere (0:E) 1) :=
        {u | σ ≤ ‖x-dot x (u:E) • (u:E)‖ ∧ ‖x-dot x (u:E) • (u:E)‖ < 2*σ}
      have hm : MeasurableSet S := by
        have hc : Continuous (fun u : Metric.sphere (0:E) 1 => ‖x-dot x (u:E) • (u:E)‖) := by unfold dot; fun_prop
        exact (measurableSet_Ici.preimage hc.measurable).inter (measurableSet_Iio.preimage hc.measurable)
      calc
        _ ≤ nn (σ⁻¹)*(volume : Measure E).toSphere S := by
          calc
            _ ≤ ∫⁻ u : Metric.sphere (0:E) 1 in S, nn (σ⁻¹) ∂(volume : Measure E).toSphere := by
              apply lintegral_mono_ae
              filter_upwards [ae_restrict_mem hm] with u hu
              exact ENNReal.ofReal_le_ofReal ((inv_le_inv₀ (lt_of_lt_of_le hs hu.1) hs).2 hu.1)
            _ = _ := by simp [S,lintegral_const]
        _ ≤ nn (σ⁻¹)*nn (K*σ^2) := mul_le_mul_of_nonneg_left (harea x σ hx hs hs1) (by positivity)
        _ = _ := by
          simp only [nn]
          rw [← ENNReal.ofReal_mul (by positivity : 0≤σ⁻¹)]
          congr 1
          field_simp
          dsimp [σ]
          ring
    _ = nn (K/64) := by
      have he (n : ℕ) : nn (K*((1/64:ℝ)*(1/2:ℝ)^(n+1))) =
          nn (K/64) * ((2:ℝ≥0∞)⁻¹)^(n+1) := by
        have hh : ENNReal.ofReal (1/2:ℝ) = (2:ℝ≥0∞)⁻¹ := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
        rw [← hh, ← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2)]
        change ENNReal.ofReal _ = ENNReal.ofReal _ * ENNReal.ofReal _
        rw [← ENNReal.ofReal_mul (by positivity : 0≤K/64)]
        congr 1
        ring
      simp_rw [he]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one]
      rw [ENNReal.one_sub_inv_two, inv_inv, ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0) (by simp : (2:ℝ≥0∞) ≠ ∞), mul_one]

private theorem inverse_radius_outer (x : E) :
    (∫⁻ u : Metric.sphere (0:E) 1 in
      {u | (1/64:ℝ) ≤ ‖x-dot x (u:E) • (u:E)‖},
      nn (‖x-dot x (u:E) • (u:E)‖⁻¹) ∂(volume : Measure E).toSphere) ≤
    nn 64 * (volume : Measure E).toSphere Set.univ := by
  let S : Set (Metric.sphere (0:E) 1) :=
    {u | (1/64:ℝ) ≤ ‖x-dot x (u:E) • (u:E)‖}
  have hm : MeasurableSet S := by
    have hc : Continuous (fun u : Metric.sphere (0:E) 1 => ‖x-dot x (u:E) • (u:E)‖) := by unfold dot; fun_prop
    exact measurableSet_Ici.preimage hc.measurable
  calc
    _ ≤ ∫⁻ u : Metric.sphere (0:E) 1 in S, nn 64 ∂(volume : Measure E).toSphere := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hm] with u hu
      apply ENNReal.ofReal_le_ofReal
      have hh := (inv_le_inv₀ (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/64) hu) (by norm_num)).2 hu
      norm_num at hh ⊢
      exact hh
    _ = nn 64 * (volume : Measure E).toSphere S := by simp [S,lintegral_const]
    _ ≤ _ := mul_le_mul_of_nonneg_left (measure_mono (Set.subset_univ S)) (by positivity)

private theorem first_outer : ∃ K : ℝ, 0<K ∧ ∀ (ω x : E) (δ : ℝ),
    ‖ω‖=1 → 0<δ →
    (∫⁻ u : Metric.sphere (0:E) 1 in
      {u | (1/64:ℝ) ≤ ‖x-dot x (u:E) • (u:E)‖},
      nn (min 1 ((α ω x^2+dot ω (u:E)^2)/‖x-dot x (u:E) • (u:E)‖^2) /
        (‖x-dot x (u:E) • (u:E)‖*Real.sqrt (δ^2+dot ω (u:E)^2)))
      ∂(volume : Measure E).toSphere) ≤ nn (K*Real.log (1+1/δ)) := by
  obtain ⟨K,hK,hlat⟩ := P04_sphere_latitude_pushforward
  refine ⟨256*K,by positivity,?_⟩
  intro ω x δ hω hδ
  let f : ℝ → ℝ := fun t => (Real.sqrt (δ^2+t^2))⁻¹
  have hfm : Measurable f := by
    have hf : Continuous f := (continuous_const.add (continuous_id.pow 2)).sqrt.inv₀
      (fun t => (Real.sqrt_pos.mpr (by positivity : 0<δ^2+t^2)).ne')
    exact hf.measurable
  have hfn (t : ℝ) : 0≤f t := by dsimp [f]; positivity
  let S : Set (Metric.sphere (0:E) 1) := {u | (1/64:ℝ) ≤ ‖x-dot x (u:E) • (u:E)‖}
  have hS : MeasurableSet S := by
    have hc : Continuous (fun u : Metric.sphere (0:E) 1 => ‖x-dot x (u:E) • (u:E)‖) := by unfold dot; fun_prop
    exact measurableSet_Ici.preimage hc.measurable
  have hpoint (u : Metric.sphere (0:E) 1) (hu : u∈S) :
      nn (min 1 ((α ω x^2+dot ω (u:E)^2)/‖x-dot x (u:E) • (u:E)‖^2) /
        (‖x-dot x (u:E) • (u:E)‖*Real.sqrt (δ^2+dot ω (u:E)^2))) ≤
      nn (64*f (dot ω (u:E))) := by
    apply ENNReal.ofReal_le_ofReal
    have hs : (1/64:ℝ) ≤ ‖x-dot x (u:E) • (u:E)‖ := hu
    have hspos : 0<‖x-dot x (u:E) • (u:E)‖ := by linarith
    have hr : 0<Real.sqrt (δ^2+dot ω (u:E)^2) := Real.sqrt_pos.mpr (by positivity)
    have hmin := min_le_left (1:ℝ) ((α ω x^2+dot ω (u:E)^2)/‖x-dot x (u:E) • (u:E)‖^2)
    dsimp [f]
    rw [div_eq_mul_inv, mul_inv_rev]
    have hi : ‖x-dot x (u:E) • (u:E)‖⁻¹ ≤ 64 := by
      have hh := (inv_le_inv₀ hspos (by norm_num : (0:ℝ)<1/64)).2 hs
      norm_num at hh ⊢
      exact hh
    nlinarith [mul_nonneg (le_of_lt hr) (norm_nonneg (x-dot x (u:E) • (u:E))),
      mul_nonneg (inv_nonneg.mpr (le_of_lt hr)) (inv_nonneg.mpr (le_of_lt hspos)),
      mul_le_mul_of_nonneg_right hmin (mul_nonneg (inv_nonneg.mpr (le_of_lt hr)) (inv_nonneg.mpr (le_of_lt hspos))),
      mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr (le_of_lt hr))]
  have hint := hlat ω hω f hfm hfn
  have hscalar := inverse_sqrt_log δ 1 hδ (by norm_num)
  calc
    _ ≤ ∫⁻ u : Metric.sphere (0:E) 1 in S, nn (64*f (dot ω (u:E))) ∂(volume : Measure E).toSphere := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hS] with u hu
      exact hpoint u hu
    _ ≤ ∫⁻ u : Metric.sphere (0:E) 1, nn (64*f (dot ω (u:E))) ∂(volume : Measure E).toSphere :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = nn 64 * ∫⁻ u : Metric.sphere (0:E) 1, nn (f (dot ω (u:E))) ∂(volume : Measure E).toSphere := by
      simp only [nn, ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤64)]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ nn 64 * (nn K * ∫⁻ t : ℝ in Set.Icc (-1) 1, nn (f t)) := mul_le_mul_of_nonneg_left hint (by positivity)
    _ ≤ nn 64 * (nn K * nn (4*Real.log (1+1/δ))) := by gcongr
    _ = nn ((256*K)*Real.log (1+1/δ)) := by
      simp only [nn, ← ENNReal.ofReal_mul (by positivity : (0:ℝ)≤K), ← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤64)]
      congr 1
      ring

private theorem inverse_radius_total : ∃ C : ℝ, 0<C ∧ ∀ x : E, ‖x‖=1 →
    (∫⁻ u : Metric.sphere (0:E) 1, nn (‖x-dot x (u:E) • (u:E)‖⁻¹)
      ∂(volume : Measure E).toSphere) ≤ nn C := by
  obtain ⟨K,hK,hsmall⟩ := inverse_radius_small_sum
  let V : ℝ≥0∞ := (volume : Measure E).toSphere Set.univ
  have hV : V ≠ ∞ := measure_ne_top _ _
  refine ⟨K+64*V.toReal, by positivity, ?_⟩
  intro x hx
  let f : Metric.sphere (0:E) 1 → ℝ≥0∞ := fun u => nn (‖x-dot x (u:E) • (u:E)‖⁻¹)
  let A : Set (Metric.sphere (0:E) 1) := {u | 0 < ‖x-dot x (u:E) • (u:E)‖ ∧ ‖x-dot x (u:E) • (u:E)‖ < 1/64}
  let B : Set (Metric.sphere (0:E) 1) := {u | (1/64:ℝ) ≤ ‖x-dot x (u:E) • (u:E)‖}
  have hsub : ∀ u, f u ≤ (A ∪ B).indicator f u := by
    intro u
    by_cases hz : ‖x-dot x (u:E) • (u:E)‖ = 0
    · simp [f,hz,nn]
    · have hp : 0 < ‖x-dot x (u:E) • (u:E)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      have hu : u ∈ A ∪ B := by
        by_cases hs : ‖x-dot x (u:E) • (u:E)‖ < 1/64
        · exact Or.inl ⟨hp,hs⟩
        · exact Or.inr (le_of_not_gt hs)
      simp [hu]
  have hm : MeasurableSet (A ∪ B) := by
    have hc : Continuous (fun u : Metric.sphere (0:E) 1 => ‖x-dot x (u:E) • (u:E)‖) := by unfold dot; fun_prop
    exact ((measurableSet_Ioi.preimage hc.measurable).inter (measurableSet_Iio.preimage hc.measurable)).union (measurableSet_Ici.preimage hc.measurable)
  have hB : MeasurableSet B := by
    have hc : Continuous (fun u : Metric.sphere (0:E) 1 => ‖x-dot x (u:E) • (u:E)‖) := by unfold dot; fun_prop
    exact measurableSet_Ici.preimage hc.measurable
  have hd : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro u hu hv
    exact (not_lt_of_ge hv) hu.2
  calc
    _ ≤ ∫⁻ u, (A ∪ B).indicator f u ∂(volume : Measure E).toSphere := lintegral_mono hsub
    _ = ∫⁻ u in A ∪ B, f u ∂(volume : Measure E).toSphere := lintegral_indicator hm f
    _ = (∫⁻ u in A, f u ∂(volume : Measure E).toSphere) + (∫⁻ u in B, f u ∂(volume : Measure E).toSphere) := lintegral_union hB hd
    _ ≤ nn K + nn 64 * V := add_le_add (hsmall x hx) (inverse_radius_outer x)
    _ = nn (K+64*V.toReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hV]
      change ENNReal.ofReal K + ENNReal.ofReal 64 * ENNReal.ofReal V.toReal = ENNReal.ofReal (K+64*V.toReal)
      rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤64), ← ENNReal.ofReal_add hK.le]
      positivity


open scoped BigOperators
/-- A uniform real bound on the finite annular partial sums gives the
corresponding extended nonnegative-real bound. No summability hypothesis
is needed, because all terms are nonnegative. -/
private theorem ennreal_tsum_ofReal_le_of_sum_range_le
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (C : ℝ)
    (hbound : ∀ N, ∑ n ∈ Finset.range N, f n ≤ C) :
    (∑' n, ENNReal.ofReal (f n)) ≤ ENNReal.ofReal C := by
  apply ENNReal.tsum_le_of_sum_range_le
  intro N
  rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => hf n)]
  exact ENNReal.ofReal_le_ofReal (hbound N)

private theorem ennreal_tsum_le_of_real_partial_sums
    (f : ℕ → ℝ≥0∞) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n)
    (C : ℝ) (hbound : ∀ N, ∑ n ∈ Finset.range N, g n ≤ C)
    (hfg : ∀ n, f n ≤ ENNReal.ofReal (g n)) :
    (∑' n, f n) ≤ ENNReal.ofReal C := by
  exact (ENNReal.tsum_le_tsum hfg).trans
    (ennreal_tsum_ofReal_le_of_sum_range_le g hg C hbound)

open Finset
private theorem dyadic_tail (τ D : ℝ) (hτ : 0 < τ) (hD : 0 < D) (N : ℕ) :
    (∑ k ∈ range N, if τ*(1/2:ℝ)^k ≤ D then τ*(1/2:ℝ)^k/D else 0) ≤ 2 := by
  classical
  have hex : ∃ m : ℕ, τ*(1/2:ℝ)^m ≤ D := by
    obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (div_pos hD hτ) (by norm_num : (1/2:ℝ) < 1)
    exact ⟨m,by simpa only [mul_comm] using le_of_lt ((lt_div_iff₀ hτ).mp hm)⟩
  let m := Nat.find hex
  have hm : τ*(1/2:ℝ)^m ≤ D := Nat.find_spec hex
  have hbefore (k : ℕ) (hk : k < m) : ¬τ*(1/2:ℝ)^k ≤ D := Nat.find_min hex hk
  have hafter (k : ℕ) : τ*(1/2:ℝ)^(m+k) ≤ D := by
    rw [pow_add,←mul_assoc]
    exact (mul_le_of_le_one_right (by positivity : 0 ≤ τ*(1/2:ℝ)^m)
      (pow_le_one₀ (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) )).trans hm
  by_cases hN : N ≤ m
  · have hz : (∑ k ∈ range N, if τ*(1/2:ℝ)^k ≤ D then τ*(1/2:ℝ)^k/D else 0) = 0 := by
      apply sum_eq_zero
      intro k hk
      rw [if_neg (hbefore k ((mem_range.mp hk).trans_le hN))]
    rw [hz]
    norm_num
  · have hmN : m ≤ N := (le_of_not_ge hN)
    have hp : (∑ k ∈ range m, if τ*(1/2:ℝ)^k ≤ D then τ*(1/2:ℝ)^k/D else 0) = 0 := by
      apply sum_eq_zero
      intro k hk
      rw [if_neg (hbefore k (mem_range.mp hk))]
    have he : (∑ k ∈ range N, if τ*(1/2:ℝ)^k ≤ D then τ*(1/2:ℝ)^k/D else 0) =
        (τ*(1/2:ℝ)^m/D)*(∑ k ∈ range (N-m), (1/2:ℝ)^k) := by
      conv_lhs => rw [←Nat.add_sub_of_le hmN,sum_range_add]
      rw [hp,zero_add]
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [if_pos (hafter k),pow_add]
      ring
    rw [he]
    have hr : 0 ≤ τ*(1/2:ℝ)^m/D := by positivity
    have hr1 : τ*(1/2:ℝ)^m/D ≤ 1 := (div_le_one hD).mpr hm
    exact (mul_le_mul_of_nonneg_left (sum_geometric_two_le (N-m)) hr).trans (by linarith)

private theorem dyadic_ratio_prefix (τ a : ℝ) (hτ : 0 < τ) (n : ℕ) :
    (∑ k ∈ range (n+1), (a/(τ*(1/2:ℝ)^k))^2) ≤ (4/3:ℝ)*(a/(τ*(1/2:ℝ)^n))^2 := by
  induction n with
  | zero => simp; nlinarith [sq_nonneg (a/τ)]
  | succ n hn =>
    rw [sum_range_succ]
    have he : (a/(τ*(1/2:ℝ)^(n+1)))^2 = 4*(a/(τ*(1/2:ℝ)^n))^2 := by
      rw [pow_succ]
      field_simp
      <;> ring
    rw [he]
    linarith
private theorem dyadic_critical_ratio (τ a : ℝ) (hτ : 0 < τ) (ha : 0 ≤ a) (N : ℕ) :
    (∑ k ∈ range N, if a ≤ 8*(τ*(1/2:ℝ)^k) then (a/(τ*(1/2:ℝ)^k))^2 else 0) ≤ 256/3 := by
  classical
  by_cases ha0 : a = 0
  · simp [ha0]; norm_num
  have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hex : ∃ m : ℕ, 8*(τ*(1/2:ℝ)^m) < a := by
    obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (div_pos hap (by positivity : 0 < 8*τ))
      (by norm_num : (1/2:ℝ) < 1)
    refine ⟨m,?_⟩
    have hh := (lt_div_iff₀ (by positivity : 0 < 8*τ)).mp hm
    nlinarith
  let m := Nat.find hex
  have hm : 8*(τ*(1/2:ℝ)^m) < a := Nat.find_spec hex
  have hbefore (k : ℕ) (hk : k < m) : a ≤ 8*(τ*(1/2:ℝ)^k) := le_of_not_gt (Nat.find_min hex hk)
  have hafter (k : ℕ) (hk : m ≤ k) : 8*(τ*(1/2:ℝ)^k) < a := by
    have hp := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ) ≤ 1) hk
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hτ.le) (by norm_num)).trans_lt hm
  have hsub : (range N).filter (fun k => a ≤ 8*(τ*(1/2:ℝ)^k)) ⊆ range m := by
    intro k hk
    obtain ⟨hkN,hka⟩ := mem_filter.mp hk
    apply mem_range.mpr
    by_contra hkm
    exact (not_lt_of_ge hka) (hafter k (le_of_not_gt hkm))
  have hsum : (∑ k ∈ range N, if a ≤ 8*(τ*(1/2:ℝ)^k) then (a/(τ*(1/2:ℝ)^k))^2 else 0) ≤
      ∑ k ∈ range m, (a/(τ*(1/2:ℝ)^k))^2 := by
    rw [←sum_filter]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => sq_nonneg _)
  cases hm0 : m with
  | zero =>
    have hz : (∑ k ∈ range m, (a/(τ*(1/2:ℝ)^k))^2) ≤ 256/3 := by
      simp [hm0]
      norm_num
    exact hsum.trans hz
  | succ n =>
    have hn : a ≤ 8*(τ*(1/2:ℝ)^n) := hbefore n (by omega)
    have hp : 0 < τ*(1/2:ℝ)^n := by positivity
    have hr : a/(τ*(1/2:ℝ)^n) ≤ 8 := (div_le_iff₀ hp).mpr hn
    have hr0 : 0 ≤ a/(τ*(1/2:ℝ)^n) := by positivity
    have hb := dyadic_ratio_prefix τ a hτ n
    have hs : (a/(τ*(1/2:ℝ)^n))^2 ≤ 64 := by
      have hprod := mul_nonneg
        (show 0 ≤ 8-a/(τ*(1/2:ℝ)^n) by linarith)
        (show 0 ≤ 8+a/(τ*(1/2:ℝ)^n) by positivity)
      nlinarith
    have hbound : (∑ k ∈ range (n+1), (a/(τ*(1/2:ℝ)^k))^2) ≤ 256/3 := by
      calc
        _ ≤ (4/3:ℝ)*(a/(τ*(1/2:ℝ)^n))^2 := hb
        _ ≤ (4/3:ℝ)*64 := mul_le_mul_of_nonneg_left hs (by norm_num)
        _ = 256/3 := by norm_num
    exact hsum.trans (by simpa [hm0] using hbound)

private theorem dyadic_count (τ δ : ℝ) (hτ : 0<τ) (hδ : 0<δ) (N : ℕ) :
    (((range N).filter (fun n => δ < τ*(1/2:ℝ)^n)).card : ℝ) ≤
      1 + max 0 (Real.log (τ/δ)/Real.log 2) := by
  classical
  let r : ℝ := max 0 (Real.log (τ/δ)/Real.log 2)
  have hr : 0≤r := le_max_left _ _
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hindex (n : ℕ) (hn : δ < τ*(1/2:ℝ)^n) : (n:ℝ) < r := by
    have hprod : (2:ℝ)^n < τ/δ := by
      have hp : 0 < (2:ℝ)^n := by positivity
      have he : (1/2:ℝ)^n = ((2:ℝ)^n)⁻¹ := by rw [div_eq_mul_inv, one_mul, inv_pow]
      rw [he] at hn
      rw [lt_div_iff₀ hδ]
      have := (lt_div_iff₀ hp).mp (by simpa [div_eq_mul_inv] using hn)
      nlinarith
    have hlog := Real.log_lt_log (by positivity : 0 < (2:ℝ)^n) hprod
    rw [Real.log_pow] at hlog
    have hratio : (n:ℝ) < Real.log (τ/δ)/Real.log 2 := (lt_div_iff₀ hl2).2 hlog
    exact hratio.trans_le (le_max_right _ _)
  have hsub : (range N).filter (fun n => δ < τ*(1/2:ℝ)^n) ⊆ range ⌈r⌉₊ := by
    intro n hn
    have hnr := hindex n (mem_filter.mp hn).2
    exact mem_range.mpr (Nat.lt_of_succ_le ((Nat.add_one_le_ceil_iff).2 hnr))
  have hcard := card_le_card hsub
  simp only [card_range] at hcard
  have hc : (((range N).filter (fun n => δ < τ*(1/2:ℝ)^n)).card : ℝ) ≤ (⌈r⌉₊ : ℝ) := by exact_mod_cast hcard
  have hceil := Nat.ceil_lt_add_one hr
  dsimp [r] at *
  linarith
private theorem dyadic_combined (τ δ a L : ℝ) (hτ : 0 < τ) (hδ : 0 < δ)
    (ha : 0 < a) (hL : 0 ≤ L) (N : ℕ) :
    (∑ k ∈ range N, ((if τ*(1/2:ℝ)^k ≤ δ then τ*(1/2:ℝ)^k/δ else 0) +
      (if τ*(1/2:ℝ)^k ≤ a/8 then τ*(1/2:ℝ)^k/(a/8) else 0) +
      (if δ < τ*(1/2:ℝ)^k then 512 else 0) +
      (if a ≤ 8*(τ*(1/2:ℝ)^k) then 4*L*(a/(τ*(1/2:ℝ)^k))^2 else 0))) ≤
      4 + 512*(1 + max 0 (Real.log (τ/δ)/Real.log 2)) + 4*L*(256/3) := by
  classical
  have h1 := dyadic_tail τ δ hτ hδ N
  have h2 := dyadic_tail τ (a/8) hτ (by positivity) N
  have h3 := dyadic_count τ δ hτ hδ N
  have h4 := dyadic_critical_ratio τ a hτ ha.le N
  have hs3 : (∑ k ∈ range N, if δ < τ*(1/2:ℝ)^k then (512:ℝ) else 0) =
      512 * (((range N).filter (fun k => δ < τ*(1/2:ℝ)^k)).card : ℝ) := by
    rw [←sum_filter]
    simp only [sum_const_zero, sum_const, card_filter]
    ring
  have hs4 : (∑ k ∈ range N, if a ≤ 8*(τ*(1/2:ℝ)^k)
      then 4*L*(a/(τ*(1/2:ℝ)^k))^2 else 0) =
      4*L * (∑ k ∈ range N, if a ≤ 8*(τ*(1/2:ℝ)^k)
        then (a/(τ*(1/2:ℝ)^k))^2 else 0) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    split_ifs <;> ring
  simp_rw [sum_add_distrib]
  rw [hs3, hs4]
  nlinarith


/-- The finite annular majorant is valid also when the angular parameter vanishes. -/
private theorem dyadic_combined_nonneg (τ δ a L : ℝ) (hτ : 0 < τ)
    (hδ : 0 < δ) (ha : 0 ≤ a) (hL : 0 ≤ L) (N : ℕ) :
    (∑ k ∈ Finset.range N, ((if τ*(1/2:ℝ)^k ≤ δ then τ*(1/2:ℝ)^k/δ else 0) +
      (if τ*(1/2:ℝ)^k ≤ a/8 then τ*(1/2:ℝ)^k/(a/8) else 0) +
      (if δ < τ*(1/2:ℝ)^k then 512 else 0) +
      (if a ≤ 8*(τ*(1/2:ℝ)^k) then 4*L*(a/(τ*(1/2:ℝ)^k))^2 else 0))) ≤
      4 + 512*(1 + max 0 (Real.log (τ/δ)/Real.log 2)) + 4*L*(256/3) := by
  by_cases ha0 : a = 0
  · subst a
    have h1 := dyadic_tail τ δ hτ hδ N
    have h3 := dyadic_count τ δ hτ hδ N
    have hs3 : (∑ k ∈ Finset.range N, if δ < τ*(1/2:ℝ)^k then (512:ℝ) else 0) =
        512 * (((Finset.range N).filter (fun k => δ < τ*(1/2:ℝ)^k)).card : ℝ) := by
      classical
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const_zero, Finset.sum_const, Finset.card_filter]
      ring
    simp only [zero_div, div_zero, mul_zero, zero_pow (by decide : 2 ≠ 0),
      ite_self, add_zero]
    rw [Finset.sum_add_distrib, hs3]
    nlinarith
  · exact dyadic_combined τ δ a L hτ hδ (lt_of_le_of_ne ha (Ne.symm ha0)) hL N

/-- Converts the real dyadic majorant to the infinite extended-real sum used
by the annular integral cover. -/
private theorem ennreal_dyadic_combined (τ δ a L : ℝ) (hτ : 0 < τ)
    (hδ : 0 < δ) (ha : 0 ≤ a) (hL : 0 ≤ L) :
    (∑' k : ℕ, ENNReal.ofReal
      ((if τ*(1/2:ℝ)^k ≤ δ then τ*(1/2:ℝ)^k/δ else 0) +
       (if τ*(1/2:ℝ)^k ≤ a/8 then τ*(1/2:ℝ)^k/(a/8) else 0) +
       (if δ < τ*(1/2:ℝ)^k then 512 else 0) +
       (if a ≤ 8*(τ*(1/2:ℝ)^k) then 4*L*(a/(τ*(1/2:ℝ)^k))^2 else 0))) ≤
      ENNReal.ofReal (4 + 512*(1 + max 0 (Real.log (τ/δ)/Real.log 2)) +
        4*L*(256/3)) := by
  apply ennreal_tsum_ofReal_le_of_sum_range_le
  · intro n
    split_ifs <;> positivity
  · intro N
    exact dyadic_combined_nonneg τ δ a L hτ hδ ha hL N


/-- Every annulus is controlled by the same four-term majorant; the choices
of the cutoffs overlap, so no endpoint annulus is omitted. -/
private theorem annular_uniform_majorant : ∃ M : ℝ, 0 < M ∧
    ∀ (ω x : E) (δ σ L : ℝ), ‖ω‖=1 → ‖x‖=1 → 0<δ → 0<σ → σ≤1/64 →
    0≤L → Real.log (1+16*σ/δ)≤L →
    (∫⁻ u : Metric.sphere (0:E) 1,
      nn (min 1 ((α ω x^2+dot ω (u:E)^2)/‖x-dot x (u:E) • (u:E)‖^2) /
        (‖x-dot x (u:E) • (u:E)‖*Real.sqrt (δ^2+dot ω (u:E)^2)))
        ∂(volume : Measure E).toSphere.restrict
          {u | σ ≤ ‖x-dot x (u:E) • (u:E)‖ ∧ ‖x-dot x (u:E) • (u:E)‖ < 2*σ}) ≤
    nn (M*((if σ ≤ δ then σ/δ else 0) +
      (if σ ≤ α ω x/8 then σ/(α ω x/8) else 0) +
      (if δ < σ then 512 else 0) +
      (if α ω x ≤ 8*σ then 4*L*(α ω x/σ)^2 else 0))) := by
  obtain ⟨A,hA,hsmall⟩ := annular_small_delta_area
  obtain ⟨B,hB,hlarge⟩ := annular_large_alpha
  obtain ⟨K,hK,hcritical⟩ := annular_critical_bound
  refine ⟨A+B+K,by positivity,?_⟩
  intro ω x δ σ L hω hx hδ hσ hσ1 hL hlog
  have hα : 0 ≤ α ω x := by unfold α; positivity
  by_cases hsδ : σ ≤ δ
  · apply (hsmall ω x δ σ (α ω x) hω hx hδ hσ hσ1 rfl).trans
    apply ENNReal.ofReal_le_ofReal
    rw [if_pos hsδ]
    have h2 : 0 ≤ (if σ ≤ α ω x/8 then σ/(α ω x/8) else 0) := by split_ifs <;> positivity
    have h3 : 0 ≤ (if δ < σ then (512:ℝ) else 0) := by split_ifs <;> positivity
    have h4 : 0 ≤ (if α ω x ≤ 8*σ then 4*L*(α ω x/σ)^2 else 0) := by split_ifs <;> positivity
    have hp : A*σ/δ = A*(σ/δ) := by ring
    rw [hp]
    have hBA : 0 ≤ B*(σ/δ) := mul_nonneg hB.le (div_nonneg hσ.le hδ.le)
    have hKA : 0 ≤ K*(σ/δ) := mul_nonneg hK.le (div_nonneg hσ.le hδ.le)
    have hextra : 0 ≤ (A+B+K)*(
      (if σ ≤ α ω x/8 then σ/(α ω x/8) else 0) +
      (if δ < σ then 512 else 0) +
      (if α ω x ≤ 8*σ then 4*L*(α ω x/σ)^2 else 0)) :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith
  · have hδσ : δ < σ := lt_of_not_ge hsδ
    by_cases hsa : σ ≤ α ω x/8
    · apply (hlarge ω x δ σ hω hx hδ hσ hσ1 (by linarith)).trans
      apply ENNReal.ofReal_le_ofReal
      rw [if_neg hsδ, if_pos hsa, if_pos hδσ]
      have hap : 0 < α ω x := by linarith
      have he : B*σ/(α ω x) = (B/8)*(σ/(α ω x/8)) := by
        field_simp
        <;> ring
      rw [he]
      have h4 : 0 ≤ (if α ω x ≤ 8*σ then 4*L*(α ω x/σ)^2 else 0) := by split_ifs <;> positivity
      have hn : 0 ≤ σ/(α ω x/8) := by positivity
      nlinarith
    · have has : α ω x ≤ 8*σ := by linarith
      apply (hcritical ω x δ σ hω hx hδ hσ hσ1 has).trans
      apply ENNReal.ofReal_le_ofReal
      rw [if_neg hsδ, if_neg hsa, if_pos hδσ, if_pos has]
      have hh := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 4*(α ω x/σ)^2)
      have hh0 : 0 ≤ 512+4*L*(α ω x/σ)^2 := by positivity
      nlinarith


private theorem logarithmic_majorant (δ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1/2) :
    let L := Real.log (2/δ)
    0<L ∧ 4+512*(1+max 0 (Real.log ((1/128:ℝ)/δ)/Real.log 2))+
      4*L*(256/3) ≤ (1028/Real.log 2+1024/3)*L := by
  dsimp
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hratio : (2:ℝ) ≤ 2/δ := (le_div_iff₀ hδ).mpr (by linarith)
  have hL : Real.log 2 ≤ Real.log (2/δ) := Real.log_le_log (by norm_num) hratio
  have hlog : Real.log ((1/128:ℝ)/δ) ≤ Real.log (2/δ) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hδ.le)
  have hm : max 0 (Real.log ((1/128:ℝ)/δ)/Real.log 2) ≤ Real.log (2/δ)/Real.log 2 := by
    apply max_le
    · exact div_nonneg (hl2.le.trans hL) hl2.le
    · exact (div_le_div_iff_of_pos_right hl2).mpr hlog
  have h516 : 516 ≤ (516/Real.log 2)*Real.log (2/δ) := by
    calc
      _ = (516/Real.log 2)*Real.log 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hL (by positivity)
  constructor
  · exact hl2.trans_le hL
  · have hh := mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ)≤512)
    have he : (1028/Real.log 2+1024/3)*Real.log (2/δ) =
        (516/Real.log 2)*Real.log (2/δ)+512*(Real.log (2/δ)/Real.log 2)+4*Real.log (2/δ)*(256/3) := by ring
    rw [he]
    linarith

private theorem first_small : ∃ D : ℝ, 0<D ∧ ∀ (ω x : E) (δ : ℝ),
    ‖ω‖=1 → ‖x‖=1 → 0<δ → δ≤1/2 →
    (∫⁻ u : Metric.sphere (0:E) 1 in
      {u | 0 < ‖x-dot x (u:E) • (u:E)‖ ∧ ‖x-dot x (u:E) • (u:E)‖ < 1/64},
      nn (min 1 ((α ω x^2+dot ω (u:E)^2)/‖x-dot x (u:E) • (u:E)‖^2) /
        (‖x-dot x (u:E) • (u:E)‖*Real.sqrt (δ^2+dot ω (u:E)^2)))
        ∂(volume : Measure E).toSphere) ≤ nn (D*Real.log (2/δ)) := by
  obtain ⟨M,hM,hmajor⟩ := annular_uniform_majorant
  let D := M*(1028/Real.log 2+1024/3)
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro ω x δ hω hx hδ hδ1
  let L := Real.log (2/δ)
  obtain ⟨hL,hbound⟩ := logarithmic_majorant δ hδ hδ1
  have hα : 0≤α ω x := by unfold α; positivity
  let q : ℕ → ℝ := fun n => (1/128:ℝ)*(1/2:ℝ)^n
  let g : ℕ → ℝ := fun n =>
    (if q n ≤ δ then q n/δ else 0) +
    (if q n ≤ α ω x/8 then q n/(α ω x/8) else 0) +
    (if δ < q n then 512 else 0) +
    (if α ω x ≤ 8*q n then 4*L*(α ω x/q n)^2 else 0)
  apply (dyadic_integral_cover x (1/64) (by norm_num)
    (fun u => nn (min 1 ((α ω x^2+dot ω (u:E)^2)/‖x-dot x (u:E) • (u:E)‖^2) /
      (‖x-dot x (u:E) • (u:E)‖*Real.sqrt (δ^2+dot ω (u:E)^2))))).trans
  calc
    _ ≤ ∑' n : ℕ, nn (M*g n) := by
      apply ENNReal.tsum_le_tsum
      intro n
      have hq : (1/64:ℝ)*(1/2:ℝ)^(n+1) = q n := by dsimp [q]; rw [pow_succ]; ring
      simp only [hq]
      have hqp : 0<q n := by dsimp [q]; positivity
      have hq1 : q n ≤ 1/64 := by
        dsimp [q]
        have := pow_le_one₀ (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1) (n:=n)
        nlinarith
      apply hmajor ω x δ (q n) L hω hx hδ hqp hq1 hL.le
      dsimp [L]
      apply Real.log_le_log (by positivity)
      apply (le_div_iff₀ hδ).mpr
      have he : (1+16*q n/δ)*δ = δ+16*q n := by field_simp <;> ring
      rw [he]
      linarith
    _ = nn M * ∑' n : ℕ, nn (g n) := by
      simp only [nn, ENNReal.ofReal_mul hM.le]
      exact ENNReal.tsum_mul_left
    _ ≤ nn M * nn (4+512*(1+max 0 (Real.log ((1/128:ℝ)/δ)/Real.log 2))+4*L*(256/3)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact ennreal_dyadic_combined (1/128) δ (α ω x) L (by norm_num) hδ hα hL.le
    _ ≤ nn M * nn ((1028/Real.log 2+1024/3)*L) :=
      mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hbound) (by positivity)
    _ = nn (D*Real.log (2/δ)) := by
      change ENNReal.ofReal M * ENNReal.ofReal ((1028/Real.log 2+1024/3)*L) = _
      rw [← ENNReal.ofReal_mul hM.le]
      congr 1
      dsimp [D,L]
      ring

private theorem first_total : ∃ D : ℝ, 0<D ∧ ∀ (ω x : E) (δ : ℝ),
    ‖ω‖=1 → ‖x‖=1 → 0<δ → δ≤1/2 →
    (∫⁻ u : Metric.sphere (0:E) 1,
      nn (min 1 ((α ω x^2+dot ω (u:E)^2)/‖x-dot x (u:E) • (u:E)‖^2) /
        (‖x-dot x (u:E) • (u:E)‖*Real.sqrt (δ^2+dot ω (u:E)^2)))
        ∂(volume : Measure E).toSphere) ≤ nn (D*Real.log (2/δ)) := by
  obtain ⟨A,hA,hsmall⟩ := first_small
  obtain ⟨B,hB,houter⟩ := first_outer
  refine ⟨A+B,by positivity,?_⟩
  intro ω x δ hω hx hδ hδ1
  let f : Metric.sphere (0:E) 1 → ℝ≥0∞ := fun u =>
    nn (min 1 ((α ω x^2+dot ω (u:E)^2)/‖x-dot x (u:E) • (u:E)‖^2) /
      (‖x-dot x (u:E) • (u:E)‖*Real.sqrt (δ^2+dot ω (u:E)^2)))
  let S : Set (Metric.sphere (0:E) 1) := {u | 0 < ‖x-dot x (u:E) • (u:E)‖ ∧ ‖x-dot x (u:E) • (u:E)‖ < 1/64}
  let T : Set (Metric.sphere (0:E) 1) := {u | (1/64:ℝ) ≤ ‖x-dot x (u:E) • (u:E)‖}
  have hc : Continuous (fun u : Metric.sphere (0:E) 1 => ‖x-dot x (u:E) • (u:E)‖) := by unfold dot; fun_prop
  have hT : MeasurableSet T := measurableSet_Ici.preimage hc.measurable
  have hST : MeasurableSet (S ∪ T) :=
    ((measurableSet_Ioi.preimage hc.measurable).inter (measurableSet_Iio.preimage hc.measurable)).union hT
  have hd : Disjoint S T := by
    apply Set.disjoint_left.mpr
    intro u hu hv
    exact (not_lt_of_ge hv) hu.2
  have hpoint : ∀ u, f u ≤ (S ∪ T).indicator f u := by
    intro u
    by_cases hz : ‖x-dot x (u:E) • (u:E)‖ = 0
    · simp [f,hz,nn]
    · have hp : 0 < ‖x-dot x (u:E) • (u:E)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      have hu : u ∈ S ∪ T := by
        by_cases hs : ‖x-dot x (u:E) • (u:E)‖ < 1/64
        · exact Or.inl ⟨hp,hs⟩
        · exact Or.inr (le_of_not_gt hs)
      simp [hu]
  have hlog : Real.log (1+1/δ) ≤ Real.log (2/δ) := by
    apply Real.log_le_log (by positivity)
    apply (le_div_iff₀ hδ).mpr
    have he : (1+1/δ)*δ = δ+1 := by field_simp <;> ring
    rw [he]
    linarith
  have hL : 0 ≤ Real.log (2/δ) := (logarithmic_majorant δ hδ hδ1).1.le
  calc
    _ ≤ ∫⁻ u, (S ∪ T).indicator f u ∂(volume : Measure E).toSphere := lintegral_mono hpoint
    _ = ∫⁻ u in S ∪ T, f u ∂(volume : Measure E).toSphere := lintegral_indicator hST f
    _ = (∫⁻ u in S, f u ∂(volume : Measure E).toSphere) + (∫⁻ u in T, f u ∂(volume : Measure E).toSphere) := lintegral_union hT hd
    _ ≤ nn (A*Real.log (2/δ)) + nn (B*Real.log (1+1/δ)) :=
      add_le_add (hsmall ω x δ hω hx hδ hδ1) (houter ω x δ hω hδ)
    _ ≤ nn (A*Real.log (2/δ)) + nn (B*Real.log (2/δ)) := by
      exact add_le_add le_rfl
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hlog hB.le))
    _ = nn ((A+B)*Real.log (2/δ)) := by
      change ENNReal.ofReal (A*Real.log (2/δ)) + ENNReal.ofReal (B*Real.log (2/δ)) = _
      rw [← ENNReal.ofReal_add (by positivity : 0≤A*Real.log (2/δ)) (by positivity : 0≤B*Real.log (2/δ))]
      congr 1
      ring

end HFM.Static.FarAngularCandidate
namespace HFM.Static

theorem P04_far_angular_minimum_log : ∃ C : ℝ, 0 < C ∧ ∀ (ω x : E) (δ : ℝ),
  ‖ω‖ = 1 → ‖x‖ = 1 → 0 < δ → δ ≤ 1/2 →
  (∫⁻ u : Metric.sphere (0 : E) 1,
    let s := ‖x - dot x (u : E) • (u : E)‖
    nn (min 1 ((α ω x ^ 2 + dot ω (u : E) ^ 2) / s ^ 2) /
      (s * Real.sqrt (δ ^ 2 + dot ω (u : E) ^ 2)))
      ∂(volume : Measure E).toSphere) ≤ nn (C * Real.log (2/δ)) ∧
  (∫⁻ u : Metric.sphere (0 : E) 1,
    nn (‖x - dot x (u : E) • (u : E)‖⁻¹)
      ∂(volume : Measure E).toSphere) ≤ nn C  := by
  obtain ⟨A,hA,hfirst⟩ := FarAngularCandidate.first_total
  obtain ⟨B,hB,hsecond⟩ := FarAngularCandidate.inverse_radius_total
  refine ⟨A+B,by positivity,?_⟩
  intro ω x δ hω hx hδ hδ1
  constructor
  · apply (hfirst ω x δ hω hx hδ hδ1).trans
    apply ENNReal.ofReal_le_ofReal
    have hL := (FarAngularCandidate.logarithmic_majorant δ hδ hδ1).1.le
    nlinarith
  · apply (hsecond x hx).trans
    exact ENNReal.ofReal_le_ofReal (by linarith)


end HFM.Static

#print axioms HFM.Static.P04_far_angular_minimum_log
