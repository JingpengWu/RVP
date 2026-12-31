import HFM.Revised.Numbered.Terminal
import HFM.Revised.Numbered.Continuation

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace HFM.Revised.Numbered
open Evolution Remaining NRAssembly.Active64 RevisedReplay _root_.HFM.MinimalKernelPort

/-- Exhaust the interval from below. No continuity of the transverse interaction is needed. -/
private theorem extend_integral {s t : ℝ} (hst : s ≤ t) (u : ℝ → ℝ≥0∞) (B : ℝ≥0∞)
    (h : ∀ r ∈ Set.Ico s t, (∫⁻ x in Set.Icc s r, u x) ≤ B) :
    (∫⁻ x in Set.Icc s t, u x) ≤ B := by
  rcases hst.eq_or_lt with rfl|hlt
  · simp
  obtain ⟨v,hv,hi,ht⟩ := exists_seq_strictMono_tendsto' hlt
  have he : Set.Ico s t = ⋃ n, Set.Icc s (v n) := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds hx.2)).exists
      exact Set.mem_iUnion.mpr ⟨n,hx.1,le_of_lt hn⟩
    · intro hx
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
      exact ⟨hn.1,hn.2.trans_lt (hi n).2⟩
  have hm : Monotone (fun n => Set.Icc s (v n)) :=
    fun _ _ h => Set.Icc_subset_Icc_right (hv.monotone h)
  rw [← Measure.restrict_congr_set (Ico_ae_eq_Icc (a := s) (b := t)), he,
    setLIntegral_iUnion_of_directed _ hm.directed_le]
  exact iSup_le fun n => h _ ⟨(hi n).1.le,(hi n).2⟩

/-- All intervals between s and t, with either endpoint included or omitted.
The integral is exhausted from within, while the pointwise estimate is
applied to a singleton so it also covers an included right endpoint. -/
theorem lemma_6_3_coefficients (b : ℝ) (hb : 3 < b) (C₀ F M B₀ : ℝ)
    (hC₀ : 0 ≤ C₀) (hF : 0 ≤ F) (hM : 0 ≤ M) (hB : 0 ≤ B₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : Exponents, W.b = b → ∀ f₀ T f,
      InitialData W f₀ → LocalClassicalOn W .nonrelativistic f₀ T f →
      ∀ Z : ClosedFlow T f₀ f, ∀ A : Active W f₀ T f Z C₀ F M B₀,
      ∀ P : ℝ, 2 ≤ P → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ∀ I : Set ℝ, Set.Ioo s t ⊆ I → I ⊆ Set.Icc s t →
      (∀ τ ∈ I, momentumIncrement Z.toOpen τ ≤ ENNReal.ofReal P) → ∀ z : Phase,
        let R := P+‖z.2‖
        let D := fun τ => massTransverse (activeLow A.toOpen P) τ
          (Z.toOpen.flow τ z).1 (Z.toOpen.flow τ z).2
        (∫⁻ τ in I, D τ / ENNReal.ofReal R) ≤
          ENNReal.ofReal (6*M) + ENNReal.ofReal (M/R) *
            (∫⁻ τ in I, ENNReal.ofReal ‖electricField f τ (Z.toOpen.flow τ z).1‖) +
            ENNReal.ofReal (C*M/R*(t-s)) ∧
        (∀ τ ∈ I,
          ENNReal.ofReal (‖electricField f τ (Z.toOpen.flow τ z).1‖/P) ≤
            ENNReal.ofReal (C*F+C/P) + ENNReal.ofReal C *
              (ENNReal.ofReal (F*logWeight P) * D τ / ENNReal.ofReal R)^(1/2 : ℝ)) := by
  obtain ⟨C,hC,hfirst⟩ := «HFM.Evolution.Remaining.First62ForAssembly.lemma_6_2_first_clause»
    b hb C₀ F M B₀ hC₀ hF hM hB
  obtain ⟨K,hK,hsecond⟩ := Terminal.pointwise b hb C₀ F M B₀ hC₀ hF hM hB
  refine ⟨C+K,add_nonneg hC hK,?_⟩
  intro W hW f₀ T f h₀ hf Z A P hP s t hs hst ht I hI hi hQ z R D
  have hp : 0 < P := by linarith
  have hr : 0 ≤ R := by unfold R; positivity
  constructor
  · have he : I =ᵐ[volume] Set.Icc s t := by
      filter_upwards [Ioo_ae_eq_Icc (μ := volume) (a := s) (b := t)] with x hx
      exact propext ⟨fun h => hi h,fun h => hI (show x ∈ Set.Ioo s t from Eq.mpr hx h)⟩
    rw [Measure.restrict_congr_set he]
    apply extend_integral hst
    intro r h
    have ht' := h.2.trans_le ht
    have ho := closed_to_open W _ f₀ T ((hs.trans h.1).trans_lt ht') f hf
    have hsub : Set.Icc s r ⊆ Set.Icc s t := Set.Icc_subset_Icc_right h.2.le
    obtain ⟨q,hq,hqt⟩ := exists_between h.2
    have hqI := hI (show q ∈ Set.Ioo s t from ⟨h.1.trans_lt hq,hqt⟩)
    have hQr (u : ℝ) (hu : u ∈ Set.Icc s r) :
        momentumIncrement Z.toOpen u ≤ ENNReal.ofReal P := by
      refine le_trans ?_ (hQ q hqI)
      apply iSup_le
      intro w
      apply iSup_le
      intro v
      exact le_iSup_of_le w (le_iSup_of_le
        (⟨v.1,v.2.1,v.2.2.trans (hu.2.trans hq.le)⟩ : Set.Icc (0:ℝ) q) le_rfl)
    apply (hfirst W.legacy hW f₀ T f (revised_to_value_initial W _ h₀)
      (open_to_value_local W _ _ T f ho) Z.toOpen A.toOpen P hP s r hs h.1 ht'
      hQr z).trans
    refine add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl (lintegral_mono_set hsub))) ?_
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK) hM) hr)
      (by linarith [h.2])  (sub_nonneg.mpr h.1) (by unfold R; positivity)
  · intro τ hτ
    have hu := hi hτ
    apply (hsecond W hW f₀ T f h₀ hf Z A P hP τ τ (hs.trans hu.1) le_rfl (hu.2.trans ht)
      (fun u h => by rw [le_antisymm h.2 h.1]; exact hQ τ hτ) z τ ⟨le_rfl,le_rfl⟩).trans
    have hk : K ≤ C+K := by linarith
    exact add_le_add (ENNReal.ofReal_le_ofReal (add_le_add (mul_le_mul_of_nonneg_right hk hF)
      (div_le_div_of_nonneg_right hk hp.le))) (mul_le_mul' (ENNReal.ofReal_le_ofReal hk) le_rfl)

set_option maxHeartbeats 1200000 in
/-- Equations (6.9) and (6.10) with a single positive constant chosen
before the time horizon, solution, interval, P and target label. -/
theorem lemma_6_3 (b : ℝ) (hb : 3 < b) (C₀ F M B₀ : ℝ)
    (hC₀ : 0 ≤ C₀) (hF : 0 ≤ F) (hM : 0 ≤ M) (hB : 0 ≤ B₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : Exponents, W.b = b → ∀ f₀ T f,
      InitialData W f₀ → LocalClassicalOn W .nonrelativistic f₀ T f →
      ∀ Z : ClosedFlow T f₀ f, ∀ A : Active W f₀ T f Z C₀ F M B₀,
      ∀ P : ℝ, 2 ≤ P → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ∀ I : Set ℝ, Set.Ioo s t ⊆ I → I ⊆ Set.Icc s t →
      (∀ τ ∈ I, momentumIncrement Z.toOpen τ ≤ ENNReal.ofReal P) → ∀ z : Phase,
        let R := P+‖z.2‖
        let D := fun τ => massTransverse (activeLow A.toOpen P) τ
          (Z.toOpen.flow τ z).1 (Z.toOpen.flow τ z).2
        (∫⁻ τ in I, D τ / ENNReal.ofReal R) ≤
          ENNReal.ofReal C * (1 + ENNReal.ofReal (1/R) *
            (∫⁻ τ in I, ENNReal.ofReal ‖electricField f τ (Z.toOpen.flow τ z).1‖) +
            ENNReal.ofReal ((t-s)/R)) ∧
        (∀ τ ∈ I,
          ENNReal.ofReal (‖electricField f τ (Z.toOpen.flow τ z).1‖/P) ≤
            ENNReal.ofReal C * (1 +
              (ENNReal.ofReal (logWeight P) * D τ / ENNReal.ofReal R)^(1/2 : ℝ))) := by
  obtain ⟨K,hK,h⟩ := lemma_6_3_coefficients b hb C₀ F M B₀ hC₀ hF hM hB
  let C := 1 + 6*M + K*M + K*F + K + K*F^(1/2:ℝ)
  have hKM := mul_nonneg hK hM
  have hKF := mul_nonneg hK hF
  have hroot := mul_nonneg hK (Real.rpow_nonneg hF (1/2:ℝ))
  have h₁ : 6*M ≤ C := by unfold C; linarith
  have h₂ : K*M ≤ C := by unfold C; linarith
  have h₃ : K*F + K ≤ C := by unfold C; linarith
  have h₄ : K*F^(1/2:ℝ) ≤ C := by unfold C; linarith
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,?_⟩
  intro W hW f₀ T f h₀ hf Z A P hP s t hs hst ht I hI hi hQ z R D
  obtain ⟨ha,he⟩ := h W hW f₀ T f h₀ hf Z A P hP s t hs hst ht I hI hi hQ z
  have hp : 0 < P := by linarith
  have hR : 0 ≤ R := by unfold R; positivity
  constructor
  · apply ha.trans
    rw [mul_add, mul_add, mul_one, ← mul_assoc, ← ENNReal.ofReal_mul hc.le,
      ← ENNReal.ofReal_mul hc.le]
    refine add_le_add (add_le_add (ENNReal.ofReal_le_ofReal h₁) ?_) ?_
    · apply mul_le_mul' _ le_rfl
      apply ENNReal.ofReal_le_ofReal
      rw [← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (by linarith) hR
    · apply ENNReal.ofReal_le_ofReal
      rw [div_mul_eq_mul_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hst)) hR
  · intro τ hτ
    apply (he τ hτ).trans
    rw [mul_add, mul_one]
    apply add_le_add
    · apply ENNReal.ofReal_le_ofReal
      exact le_trans (add_le_add le_rfl (div_le_self hK (by linarith : 1 ≤ P))) h₃
    · rw [ENNReal.ofReal_mul hF, mul_assoc (ENNReal.ofReal F), mul_div_assoc,
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2),
          ENNReal.ofReal_rpow_of_nonneg hF (by norm_num : (0:ℝ) ≤ 1/2),
          ← mul_assoc, ← ENNReal.ofReal_mul hK]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal h₄) le_rfl

/-- The momentum bound includes the terminal time by continuity on each trajectory. -/
theorem proposition_6_4 (b : ℝ) (hb : 3 < b) (C₀ F M B₀ T : ℝ)
    (hC₀ : 0 ≤ C₀) (hF : 0 ≤ F) (hM : 0 ≤ M) (hB : 0 ≤ B₀) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : Exponents, W.b = b → ∀ f₀ f,
      InitialData W f₀ → LocalClassicalOn W .nonrelativistic f₀ T f →
      ∀ Z : ClosedFlow T f₀ f, Active W f₀ T f Z C₀ F M B₀ →
      momentumIncrement Z.toOpen T ≤ ENNReal.ofReal C := by
  obtain ⟨ε,hε,himp⟩ := «HFM.Evolution.Remaining.NRAssembly.Impulse.lemma_6_3_impulse_candidate»
    b hb C₀ F M B₀ hC₀ hF hM hB
  obtain ⟨N,hN⟩ := reciprocal_log_dyadic_diverges_revised 4 ε (by norm_num) hε T
  let C := dyadic_revised 4 N
  have hC : 0 < C := by dsimp [C,dyadic_revised]; positivity
  refine ⟨C,hC,?_⟩
  intro W hW f₀ f h₀ hf Z A
  have hl := open_to_value_local W _ f₀ T f (closed_to_open W _ f₀ T hT f hf)
  have hbound (r : ℝ) (hr : r ∈ times T) : momentumIncrement Z.toOpen r ≤ ENNReal.ofReal C :=
    «HFM.Evolution.Remaining.NRAssembly.Active64.finite_bound_revised» hl Z.toOpen r ε hr.1 hr.2 hε
      (himp W.legacy hW f₀ T f (revised_to_value_initial W _ h₀) hl Z.toOpen A.toOpen) N (hr.2.trans hN)
  refine iSup_le fun z => iSup_le fun t => ENNReal.ofReal_le_ofReal ?_
  have hall : ∀ r ∈ Set.Ico (0:ℝ) T, ‖(Z.toOpen.flow r z).2-z.2‖ ≤ C := by
    intro r hr
    apply (ENNReal.ofReal_le_ofReal_iff hC.le).mp
    apply le_trans _ (hbound r hr)
    apply le_iSup_of_le z
    exact le_iSup (fun u : Set.Icc (0:ℝ) r => ENNReal.ofReal ‖(Z.toOpen.flow u z).2-z.2‖) ⟨r,hr.1,le_rfl⟩
  have hc := ((Z.momentum_continuous z).sub (continuousOn_const (c := z.2))).norm
  rw [← closure_Ico hT.ne] at hc
  exact le_on_closure hall hc continuousOn_const (by rw [closure_Ico hT.ne]; exact t.property)

/-- A single spatial cutoff, with no momentum cutoff or weighted derivative hypothesis. -/
theorem lemma_6_5 (W : Exponents) (χ : Cutoff) (B T : ℝ) (hB : 0 ≤ B) (hT : 0 < T) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 < C ∧ ∀ f₀ : Phase → ℝ,
      InitialData W f₀ →
      (∀ z, |f₀ z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
      (2 * ∫⁻ z in {z : Phase | ‖z.1‖ ≤ R}, ENNReal.ofReal (f₀ z)) < ⊤ ∧
      ∀ N : ℝ, 1 ≤ N → ∀ f : Distribution,
      GlobalClassical W .nonrelativistic (truncatedData χ f₀ N) f →
      ∀ Z : Characteristics .nonrelativistic (T+1) (truncatedData χ f₀ N) f,
        (∫⁻ z in activeLabels Z T R, ENNReal.ofReal (truncatedData χ f₀ N z)) ≤
          2 * ∫⁻ z in {z : Phase | ‖z.1‖ ≤ R}, ENNReal.ofReal (f₀ z) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
          ‖electricField (population Z (activeLabels Z T R)ᶜ) t x‖ ≤ C) ∧
        momentumIncrement Z T ≤ ENNReal.ofReal C := by
  obtain ⟨R,C,hR,hC,h⟩ := «HFM.Evolution.Remaining.NRAssembly.Active64.lemma_6_4_candidate_value»
    W.legacy χ B hB T hT.le
  have hc : C ≤ C+1 := le_add_of_nonneg_right zero_le_one
  refine ⟨R,C+1,hR,by positivity,?_⟩
  intro f₀ h₀ hv
  have he := h f₀ (revised_to_value_initial W _ h₀) (fun z => by
    simpa [HFM.spatialWeight,HFM.momentumWeight,Exponents.legacy,spatialWeight,momentumWeight] using hv z)
  refine ⟨he.1, ?_⟩
  intro N hN f hf Z
  obtain ⟨hm,he',hq⟩ := he.2 N hN (T+1) (by linarith) f
    (open_to_value_local W _ _ _ _ (global_open_restrict hf _ (by linarith))) Z
  exact ⟨hm, fun t ht x => (he' t ht x).trans hc, hq.trans (ENNReal.ofReal_le_ofReal hc)⟩
end HFM.Revised.Numbered
