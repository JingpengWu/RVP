import V3.ScopeEngine
import V3.Coulomb24
import V3.ActionDerivative
import HFM.Revised.Manuscript

/-!
# The L∞ bounds in (6.7)

The full solution may have no spatial decay. The bound on the full field
on a compact slab gives a finite (not necessarily uniform across solutions)
momentum shift. Only the active labels need an initial momentum envelope.
The resulting density bound ensures spatial continuity of their field.
-/
noncomputable section
open MeasureTheory Set Filter HFM HFM.Revised HFM.Evolution
open scoped ENNReal Topology
namespace ArXivV3.Scope
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000

theorem ae_norm {X E : Type*} [MeasureSpace X] [NormedAddCommGroup E]
    {u : X → E} {M : ℝ} (hM : 0 ≤ M)
    (h : eLpNorm u ∞ volume ≤ ENNReal.ofReal M) : ∀ᵐ y, ‖u y‖ ≤ M := by
  rw [eLpNorm_exponent_top, eLpNormEssSup_eq_essSup_enorm] at h
  filter_upwards [ENNReal.ae_le_essSup (fun y => ‖u y‖ₑ)] with y hy
  rw [← ENNReal.ofReal_le_ofReal_iff hM,ofReal_norm]
  exact hy.trans h

theorem pointwise_norm {X E : Type*} [MeasureSpace X] [TopologicalSpace X]
    [Measure.IsOpenPosMeasure (volume : Measure X)] [NormedAddCommGroup E]
    {u : X → E} {M : ℝ} (hM : 0 ≤ M) (hc : Continuous u)
    (h : eLpNorm u ∞ volume ≤ ENNReal.ofReal M) (x : X) : ‖u x‖ ≤ M :=
  (isClosed_le hc.norm (continuous_const (y:=M))).closure_subset
    (volume.dense_of_ae (ae_norm hM h) x)

variable {T : ℝ} {f₀ : Phase → ℝ} {f : Distribution}

theorem shift_bounded (hT : 0 < T) (hf : Bounds T f)
    (Z : Characteristics .nonrelativistic T f₀ f)
    (hm : ∀ q, ContinuousOn (fun t => (Z.flow t q).2) (Icc 0 T)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc 0 T, ∀ q, ‖(Z.flow t q).2-q.2‖ ≤ K := by
  obtain ⟨C,hC⟩ := hf.field_bounded
  have hc := (norm_nonneg _).trans (hC 0 ⟨le_rfl,hT.le⟩ 0).1
  refine ⟨C*T,by positivity,?_⟩
  intro t ht q
  have h (r : ℝ) (hr : r ∈ Ico 0 T) : ‖(Z.flow r q).2-q.2‖ ≤ C*T := by
    have hd (s : ℝ) (hs : s ∈ Icc 0 r) :=
      (Z.momentum s ⟨hs.1,hs.2.trans_lt hr.2⟩ q).mono (fun _ (h : _ ∈ Icc (0:ℝ) r) => h.1)
    have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (fun s hs => (hC s ⟨hs.1,hs.2.trans hr.2.le⟩ _).1) (convex_Icc 0 r)
      (left_mem_Icc.mpr hr.1) (right_mem_Icc.mpr hr.1)
    rw [Z.initial,sub_zero,Real.norm_eq_abs,abs_of_nonneg hr.1] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hr.2.le hc)
  have hcont := ((hm q).sub (continuousOn_const (c := q.2))).norm
  rw [← closure_Ico hT.ne] at hcont
  exact le_on_closure h hcont continuousOn_const (by rw [closure_Ico hT.ne]; exact ht)

private theorem shifted_tail (b : ℝ) (hb : 3 < b) (K : ℝ) (hK : 0 ≤ K)
    (p q : Space) (h : ‖p-q‖ ≤ K) :
    gamma q ^ (-b) ≤ (1+K)^b * gamma p ^ (-b) := by
  have hgt (z : Space) : 1 ≤ gamma z := by
    unfold gamma bracket
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg ‖z‖]
  have hp : 0 < gamma p := zero_lt_one.trans_le (hgt p)
  have hq : 0 < gamma q := zero_lt_one.trans_le (hgt q)
  have hv : gamma p ≤ (1+K)*gamma q := by
    have h1 := (abs_le.mp ((Action.gamma_lip p q).trans h)).2
    nlinarith [mul_le_mul_of_nonneg_left (hgt q) hK]
  have hpow := Real.rpow_le_rpow hp.le hv (by linarith : 0 ≤ b)
  rw [Real.mul_rpow (by positivity) hq.le] at hpow
  rw [Real.rpow_neg hq.le,Real.rpow_neg hp.le,← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos hp _),inv_mul_eq_div,
    div_le_iff₀ (Real.rpow_pos_of_pos hq _)]
  exact hpow

theorem active_density_bound (W : Exponents) (ht : 0 < T) (hf : Bounds T f)
    (h₀ : Datum f₀) (Z : Characteristics .nonrelativistic T f₀ f)
    (hm : ∀ q, ContinuousOn (fun t => (Z.flow t q).2) (Icc 0 T))
    (L : Set Phase) (hL : MeasurableSet L) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ q, L.indicator f₀ q ≤ C * Revised.momentumWeight W q.2) :
    ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x, |density (population Z L) t x| ≤ M := by
  obtain ⟨K,hK,hk⟩ := shift_bounded ht hf Z hm
  let D := C*(1+K)^W.b
  have hi : Integrable (fun p => D * Revised.momentumWeight W p) :=
    (HFM.momentumWeight_integrable W.legacy).const_mul D
  refine ⟨∫ p, D * Revised.momentumWeight W p,?_⟩
  intro t h x
  have hm' : Measurable (population Z L t) :=
    (h₀.1.continuous.measurable.indicator hL).comp (Z.flow t).symm.measurable
  have hp (p : Space) : ‖population Z L t (x,p)‖ ≤ D * Revised.momentumWeight W p := by
    let q := (Z.flow t).symm (x,p)
    have hd : ‖p-q.2‖ ≤ K := by
      have ha := hk t h q
      rw [show Z.flow t q = (x,p) from (Z.flow t).apply_symm_apply _] at ha
      exact ha
    have hn : 0 ≤ L.indicator f₀ q := indicator_nonneg (fun w _ => h₀.2 w) _
    change ‖L.indicator f₀ q‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    unfold D
    rw [mul_assoc]
    exact (hc q).trans (mul_le_mul_of_nonneg_left (shifted_tail W.b W.b_gt K hK p q.2 hd) hC)
  have hip : Integrable (fun p => population Z L t (x,p)) :=
    hi.mono' (hm'.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall hp)
  rw [density,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (integral_mono hip.norm hi hp)

theorem field_at_time (hf : Bounds T f) (t : ℝ) (ht : t ∈ Icc 0 T) :
    Continuous (electricField f t) :=
  hf.field_continuous.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ht)

end ArXivV3.Scope
