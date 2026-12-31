import HFM.Revised.Numbered.Replay

/-! Lemma 6.3, pointwise part. At the terminal time one needs only the
measure-preserving transport identity. We record it explicitly in addition
to the open-interval equations, without assuming any larger lifespan.
The packing argument below follows Framework/Estimates (Packing62). -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace HFM.Revised.Numbered
open Evolution Remaining

structure ClosedFlow (T : ℝ) (f₀ : Phase → ℝ) (f : Distribution) where
  toOpen : Characteristics .nonrelativistic T f₀ f
  preserve : ∀ t ∈ Set.Icc 0 T, MeasurePreserving (toOpen.flow t) volume volume
  transport : ∀ t ∈ Set.Icc 0 T, ∀ z, f t (toOpen.flow t z) = f₀ z
  momentum_continuous : ∀ z, ContinuousOn (fun t => (toOpen.flow t z).2) (Set.Icc 0 T)

/-- Exactly the bounds (6.7), including the endpoint. -/
structure Active (W : Exponents) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (Z : ClosedFlow T f₀ f) (C₀ F M B₀ : ℝ) where
  labels : Set Phase
  measurable : MeasurableSet labels
  initial_envelope : ∀ z, labels.indicator f₀ z ≤ C₀ * momentumWeight W z.2
  initial_bound : ∀ z, f₀ z ≤ F
  mass_bound : (∫⁻ z : Phase, ENNReal.ofReal (labels.indicator f₀ z)) ≤ ENNReal.ofReal M
  remainder_bound : ∀ t ∈ Set.Icc 0 T, ∀ x,
    ‖electricField f t x - electricField (population Z.toOpen labels) t x‖ ≤ B₀

def Active.toOpen {W f₀ T f Z C₀ F M B₀} (A : Active W f₀ T f Z C₀ F M B₀) :
    ActivePopulation W.legacy f₀ T f Z.toOpen C₀ F M B₀ :=
  ⟨A.labels,A.measurable,A.initial_envelope,A.initial_bound,A.mass_bound,
    fun t ht => A.remainder_bound t ⟨ht.1,ht.2.le⟩⟩

namespace Terminal
open Packing62
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

theorem active_high_phase_envelope
    (W : Exponents) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀) (Z : ClosedFlow T f₀ f)
    (C₀ F M B₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (A : Active W f₀ T f Z C₀ F M B₀)
    (P t : ℝ) (hP : 2 ≤ P) (ht : t ∈ Set.Icc 0 T)
    (hQ : momentumIncrement Z.toOpen t ≤ ENNReal.ofReal P) (z : Phase) :
    population Z.toOpen (A.labels ∩ {q : Phase | P < ‖q.2‖}) t z ≤
      (C₀ * (3:ℝ)^W.b) * momentumWeight W z.2 := by
  let q := (Z.toOpen.flow t).symm z
  let L := A.labels ∩ {q : Phase | P < ‖q.2‖}
  change L.indicator f₀ q ≤ _
  by_cases hq : q ∈ L
  · rw [Set.indicator_of_mem hq]
    have he : f₀ q ≤ C₀ * momentumWeight W q.2 := by
      simpa only [Set.indicator_of_mem hq.1] using A.initial_envelope q
    have hinc : ‖(Z.toOpen.flow t q).2-q.2‖ ≤ P := by
      apply (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp
      apply le_trans ?_ hQ
      unfold momentumIncrement
      apply le_iSup_of_le q
      exact le_iSup (fun u : Set.Icc (0:ℝ) t => ENNReal.ofReal ‖(Z.toOpen.flow u q).2-q.2‖) ⟨t,ht.1,le_rfl⟩
    have hqz : Z.toOpen.flow t q = z := (Z.toOpen.flow t).apply_symm_apply z
    rw [hqz] at hinc
    have hp := norm_add_le (z.2-q.2) q.2
    simp only [sub_add_cancel] at hp
    have hqP : P < ‖q.2‖ := hq.2
    have hnorm : ‖z.2‖ ≤ 2*‖q.2‖ := by linarith
    have hgamma (v : Space) : 1 ≤ gamma v ∧ ‖v‖ ≤ gamma v ∧ gamma v ≤ 1+‖v‖ := by
      have hs : (gamma v)^2 = 1+‖v‖^2 := by unfold gamma bracket; exact Real.sq_sqrt (by positivity)
      have hn : 0 ≤ gamma v := by unfold gamma bracket; positivity
      constructor
      · nlinarith
      constructor <;> nlinarith [norm_nonneg v]
    have hgam : gamma z.2 / 3 ≤ gamma q.2 := by
      have hz := hgamma z.2
      have hh := hgamma q.2
      linarith
    have hgz : 0 < gamma z.2 := lt_of_lt_of_le zero_lt_one (hgamma z.2).1
    have hpw := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < gamma z.2 / 3) hgam
      (by linarith [W.b_gt] : -W.b ≤ 0)
    have heq : (gamma z.2 / 3)^(-W.b) = (3:ℝ)^W.b * gamma z.2^(-W.b) := by
      rw [Real.div_rpow hgz.le (by positivity),Real.rpow_neg (by positivity)]
      rw [Real.rpow_neg (by positivity)]
      field_simp
    rw [heq] at hpw
    exact he.trans (by unfold momentumWeight at *; nlinarith [mul_le_mul_of_nonneg_left hpw hC₀])
  · rw [Set.indicator_of_notMem hq]
    unfold momentumWeight gamma bracket
    positivity

theorem active_high_density_bound
    (W : Exponents) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀) (Z : ClosedFlow T f₀ f)
    (C₀ F M B₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (A : Active W f₀ T f Z C₀ F M B₀)
    (P t : ℝ) (hP : 2 ≤ P) (ht : t ∈ Set.Icc 0 T)
    (hQ : momentumIncrement Z.toOpen t ≤ ENNReal.ofReal P) :
    ∀ x, 0 ≤ density (population Z.toOpen (A.labels ∩ {q : Phase | P < ‖q.2‖})) t x ∧
      density (population Z.toOpen (A.labels ∩ {q : Phase | P < ‖q.2‖})) t x ≤
        (C₀*(3:ℝ)^W.b)*(∫ p : Space,momentumWeight W p) := by
  let g := population Z.toOpen (A.labels ∩ {q : Phase | P < ‖q.2‖})
  have hg : Measurable (g t) := by
    apply Measurable.comp _ (Z.toOpen.flow t).symm.measurable
    apply h₀.1.continuous.measurable.indicator
    exact A.measurable.inter (isOpen_lt continuous_const continuous_snd.norm).measurableSet
  have hn : ∀ z, 0 ≤ g t z := fun z => Set.indicator_nonneg (fun q _ => h₀.2.1 q) _
  have hi : Integrable (momentumWeight W) := by
    change Integrable (fun p : Space => gamma p ^ (-W.b))
    simpa [momentumWeight,HFM.Static.γ,HFM.Static.L] using
      HFM.Static.polynomial_log_tail_integrable W.b 0 W.b_gt (le_refl 0)
  have hmj := hi.const_mul (C₀*(3:ℝ)^W.b)
  intro x
  have hdom : ∀ p : Space, g t (x,p) ≤ (C₀*(3:ℝ)^W.b)*momentumWeight W p :=
    fun p => active_high_phase_envelope W f₀ T f h₀ Z C₀ F M B₀ hC₀ A P t hP ht hQ (x,p)
  have hix : Integrable (fun p : Space => g t (x,p)) := by
    apply hmj.mono' (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    filter_upwards [] with p
    change ‖g t (x,p)‖ ≤ _
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hn (x,p))] using hdom p
  refine ⟨integral_nonneg (fun p => hn (x,p)),?_⟩
  change (∫ p : Space,g t (x,p)) ≤ _
  exact (integral_mono hix hmj hdom).trans_eq (integral_const_mul _ _)

theorem subpopulation_density_finite
    (W : Exponents) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀) (Z : ClosedFlow T f₀ f)
    (C₀ F M B₀ : ℝ) (hM : 0 ≤ M)
    (A : Active W f₀ T f Z C₀ F M B₀)
    (L : Set Phase) (hL : MeasurableSet L) (hLA : L ⊆ A.labels)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    Measurable (density (population Z.toOpen L) t) ∧ Integrable (density (population Z.toOpen L) t) ∧
      (∫ x : Space, density (population Z.toOpen L) t x) ≤ M := by
  let g := population Z.toOpen L
  have hn : ∀ z,0 ≤ g t z := fun z => Set.indicator_nonneg (fun q _ => h₀.2.1 q) _
  have hm : Measurable (g t) :=
    (h₀.1.continuous.measurable.indicator hL).comp (Z.toOpen.flow t).symm.measurable
  have hmass : (∫⁻ z,ENNReal.ofReal (g t z)) ≤ ENNReal.ofReal M := by
    rw [← (Z.preserve t ht).lintegral_comp_emb (Z.toOpen.flow t).measurableEmbedding
      (fun z => ENNReal.ofReal (g t z))]
    apply le_trans (lintegral_mono ?_) A.mass_bound
    intro q
    apply ENNReal.ofReal_le_ofReal
    simp only [g,population,MeasurableEquiv.symm_apply_apply]
    by_cases hq : q ∈ L
    · rw [Set.indicator_of_mem hq,Set.indicator_of_mem (hLA hq)]
    · rw [Set.indicator_of_notMem hq]
      exact Set.indicator_nonneg (fun q _ => h₀.2.1 q) _
  have hi : Integrable (g t) := ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hn)).2
      (lt_of_le_of_lt hmass ENNReal.ofReal_lt_top)⟩
  have hip : Integrable (g t) (volume.prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hi
  refine ⟨(show StronglyMeasurable (Function.uncurry (fun x p : Space => g t (x,p)))
    from hm.stronglyMeasurable).integral_prod_right.measurable,hip.integral_prod_left,?_⟩
  change (∫ x : Space, ∫ p : Space,g t (x,p)) ≤ M
  rw [← integral_prod _ hip]
  change (∫ z : Phase,g t z) ≤ M
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hi.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass).trans_eq (ENNReal.toReal_ofReal hM)
theorem active_high_field_uniform (b C₀ M : ℝ) (hb : 3 < b)
    (hC₀ : 0 ≤ C₀) (hM : 0 ≤ M) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ W : Exponents,W.b = b → ∀ f₀ T f,
      InitialData W f₀ → ∀ Z : ClosedFlow T f₀ f,
      ∀ F B₀, ∀ A : Active W f₀ T f Z C₀ F M B₀,
      ∀ P t : ℝ,2 ≤ P → t ∈ Set.Icc 0 T →
      momentumIncrement Z.toOpen t ≤ ENNReal.ofReal P → ∀ x,
      ‖electricField (population Z.toOpen (A.labels ∩ {q : Phase | P < ‖q.2‖})) t x‖ ≤ C := by
  obtain ⟨K,hK,hfield⟩ := Remainder62ForPacking.bounded_density_coulomb_field_bound_uniform
  let J : ℝ := ∫ p : Space,gamma p ^ (-b)
  let D : ℝ := (C₀*(3:ℝ)^b)*J
  have hJ : 0 ≤ J := integral_nonneg (fun p => by unfold gamma bracket; positivity)
  have hD : 0 ≤ D := mul_nonneg (by positivity) hJ
  refine ⟨D*K+M,by positivity,?_⟩
  intro W hW f₀ T f h₀ Z F B₀ A P t hP ht hQ x
  let L := A.labels ∩ {q : Phase | P < ‖q.2‖}
  have hL : MeasurableSet L := A.measurable.inter
    (isOpen_lt continuous_const continuous_snd.norm).measurableSet
  obtain ⟨hm,hi,hmass⟩ := subpopulation_density_finite W f₀ T f h₀ Z C₀ F M B₀ hM A L hL Set.inter_subset_left t ht
  have hbd := active_high_density_bound W f₀ T f h₀ Z C₀ F M B₀ hC₀ A P t hP ht hQ
  have hbound : ∀ y, density (population Z.toOpen L) t y ≤ D := by
    intro y
    simpa only [D,J,momentumWeight,hW] using (hbd y).2
  exact (hfield _ hm hi (fun y => (hbd y).1) D M hD hbound hmass x).2
theorem subpopulation_local_integrals
    (W : Exponents) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀) (hf : LocalClassicalOn W .nonrelativistic f₀ T f)
    (Z : ClosedFlow T f₀ f)
    (L : Set Phase) (hL : MeasurableSet L) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    (∀ x,Integrable (fun p : Space => population Z.toOpen L t (x,p))) ∧
    (∀ x,Integrable (fun y : Space => density (population Z.toOpen L) t y • coulomb (x-y))) := by
  let g := population Z.toOpen L
  have hm : Measurable (g t) :=
    (h₀.1.continuous.measurable.indicator hL).comp (Z.toOpen.flow t).symm.measurable
  have hn : ∀ z,0 ≤ g t z := fun z => Set.indicator_nonneg (fun q _ => h₀.2.1 q) _
  have hb : ∀ z,g t z ≤ f t z := by
    intro z
    have hh := Z.transport t ht ((Z.toOpen.flow t).symm z)
    rw [(Z.toOpen.flow t).apply_symm_apply] at hh
    rw [hh]
    by_cases hq : (Z.toOpen.flow t).symm z ∈ L
    · simp [g,population,hq]
    · simp [g,population,hq,h₀.2.1]
  have hi (x : Space) : Integrable (fun p : Space => g t (x,p)) := by
    apply (hf.density_integrable t ht x).mono'
      (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    filter_upwards [] with p
    change ‖g t (x,p)‖ ≤ _
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hn (x,p))] using hb (x,p)
  refine ⟨hi,?_⟩
  have hdm : Measurable (density g t) :=
    (show StronglyMeasurable (Function.uncurry (fun x p : Space => g t (x,p)))
    from hm.stronglyMeasurable).integral_prod_right.measurable
  intro x
  apply (hf.field_integrable t ht x).norm.mono'
    (by apply Measurable.aestronglyMeasurable; unfold coulomb; fun_prop)
  filter_upwards [] with y
  have hgn : 0 ≤ density g t y := integral_nonneg (fun p => hn (y,p))
  have hfn : 0 ≤ density f t y := integral_nonneg (fun p => hf.nonneg t ht (y,p))
  change ‖density g t y • coulomb (x-y)‖ ≤ ‖density f t y • coulomb (x-y)‖
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hgn,abs_of_nonneg hfn]
  exact mul_le_mul_of_nonneg_right (integral_mono (hi y) (hf.density_integrable t ht y) (fun p => hb (y,p))) (norm_nonneg _)

theorem population_field_partition
    (W : Exponents) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀) (hf : LocalClassicalOn W .nonrelativistic f₀ T f)
    (Z : ClosedFlow T f₀ f)
    (L S : Set Phase) (hL : MeasurableSet L) (hS : MeasurableSet S)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) (x : Space) :
    electricField (population Z.toOpen L) t x =
      electricField (population Z.toOpen (L∩S)) t x + electricField (population Z.toOpen (L∩Sᶜ)) t x := by
  have ha := subpopulation_local_integrals W f₀ T f h₀ hf Z (L∩S) (hL.inter hS) t ht
  have hb := subpopulation_local_integrals W f₀ T f h₀ hf Z (L∩Sᶜ) (hL.inter hS.compl) t ht
  have hp (q : Phase) : population Z.toOpen L t q = population Z.toOpen (L∩S) t q + population Z.toOpen (L∩Sᶜ) t q := by
    by_cases hl : (Z.toOpen.flow t).symm q ∈ L <;> by_cases hs : (Z.toOpen.flow t).symm q ∈ S <;>
      simp [population,hl,hs]
  have hd (y : Space) : density (population Z.toOpen L) t y =
      density (population Z.toOpen (L∩S)) t y + density (population Z.toOpen (L∩Sᶜ)) t y := by
    unfold density
    simp_rw [hp]
    exact integral_add (ha.1 y) (hb.1 y)
  unfold electricField
  simp_rw [hd,add_smul]
  exact integral_add (ha.2 x) (hb.2 x)

theorem active_low_force_remainder_uniform (b C₀ M B₀ : ℝ) (hb : 3 < b)
    (hC₀ : 0 ≤ C₀) (hM : 0 ≤ M) (hB₀ : 0 ≤ B₀) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ W : Exponents,W.b = b → ∀ f₀ T f,
      InitialData W f₀ → LocalClassicalOn W .nonrelativistic f₀ T f →
      ∀ Z : ClosedFlow T f₀ f,
      ∀ F, ∀ A : Active W f₀ T f Z C₀ F M B₀,
      ∀ P t : ℝ,2 ≤ P → t ∈ Set.Icc 0 T →
      momentumIncrement Z.toOpen t ≤ ENNReal.ofReal P → ∀ x,
      ‖electricField f t x-electricField (activeLow A.toOpen P) t x‖ ≤ C := by
  obtain ⟨D,hD,hfield⟩ := active_high_field_uniform b C₀ M hb hC₀ hM
  refine ⟨B₀+D,by positivity,?_⟩
  intro W hW f₀ T f h₀ hf Z F A P t hP ht hQ x
  have hs : MeasurableSet {q : Phase | ‖q.2‖ ≤ P} :=
    (isClosed_le continuous_snd.norm continuous_const).measurableSet
  have hsplit := population_field_partition W f₀ T f h₀ hf Z A.labels
    {q : Phase | ‖q.2‖ ≤ P} A.measurable hs t ht x
  have hcomp : ({q : Phase | ‖q.2‖ ≤ P} : Set Phase)ᶜ = {q | P < ‖q.2‖} := by
    ext q
    simp
  rw [hcomp] at hsplit
  change electricField (population Z.toOpen A.labels) t x = electricField (activeLow A.toOpen P) t x + _ at hsplit
  have hb := A.remainder_bound t ht x
  have hh := hfield W hW f₀ T f h₀ Z F B₀ A P t hP ht hQ x
  calc
    _ = ‖(electricField f t x-electricField (population Z.toOpen A.labels) t x)+
      electricField (population Z.toOpen (A.labels ∩ {q : Phase | P < ‖q.2‖})) t x‖ := by
        congr 1
        rw [hsplit]
        abel
    _ ≤ ‖electricField f t x-electricField (population Z.toOpen A.labels) t x‖+
      ‖electricField (population Z.toOpen (A.labels ∩ {q : Phase | P < ‖q.2‖})) t x‖ := norm_add_le _ _
    _ ≤ B₀+D := add_le_add hb hh
theorem active_low_raw_slice (W : Exponents) (f₀ : Phase → ℝ) (T : ℝ)
    (f : Distribution) (h₀ : InitialData W f₀)
    (Z : ClosedFlow T f₀ f) (C₀ F M B₀ : ℝ)
    (hF : 0 ≤ F) (A : Active W f₀ T f Z C₀ F M B₀)
    (P : ℝ) (hP : 2 ≤ P) (t : ℝ) (ht : t ∈ Set.Icc 0 T)
    (hQ : momentumIncrement Z.toOpen t ≤ ENNReal.ofReal P) :
    Measurable (activeLow A.toOpen P t) ∧
      (∀ q,0 ≤ activeLow A.toOpen P t q) ∧ (∀ q,activeLow A.toOpen P t q ≤ F) ∧
      (∀ q,activeLow A.toOpen P t q ≠ 0 → ‖q.2‖ ≤ 2*P) ∧
      (∫⁻ q,ENNReal.ofReal (activeLow A.toOpen P t q)) ≤ ENNReal.ofReal M := by
  let L : Set Phase := A.labels ∩ {z | ‖z.2‖ ≤ P}
  have hL : MeasurableSet L := A.measurable.inter
    (isClosed_le continuous_snd.norm continuous_const).measurableSet
  have hnon : ∀ z, 0 ≤ activeLow A.toOpen P t z := by
    intro z
    exact Set.indicator_nonneg (fun q _ => h₀.2.1 q) _
  have hm : Measurable (activeLow A.toOpen P t) :=
    ((h₀.1.continuous.measurable.indicator hL).comp (Z.toOpen.flow t).symm.measurable)
  have hmass : (∫⁻ z, ENNReal.ofReal (activeLow A.toOpen P t z)) ≤ ENNReal.ofReal M := by
    have htransport := (Z.preserve t ht).lintegral_comp_emb (Z.toOpen.flow t).measurableEmbedding
      (fun z => ENNReal.ofReal (activeLow A.toOpen P t z))
    rw [← htransport]
    apply le_trans (lintegral_mono ?_) A.mass_bound
    intro z
    apply ENNReal.ofReal_le_ofReal
    simp only [activeLow, Active.toOpen, population, MeasurableEquiv.symm_apply_apply]
    by_cases hz : z ∈ L
    · have hzA : z ∈ A.labels := hz.1
      simp [L, hz.1, hz.2]
    · simp only [L] at hz
      rw [Set.indicator_of_notMem hz]
      exact Set.indicator_nonneg (fun q _ => h₀.2.1 q) _
  have hi : Integrable (activeLow A.toOpen P t) :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall hnon)).2 (lt_of_le_of_lt hmass ENNReal.ofReal_lt_top)⟩
  have hsupp : ∀ z, activeLow A.toOpen P t z ≠ 0 → ‖z.2‖ ≤ 2*P := by
    intro z hz
    let q := (Z.toOpen.flow t).symm z
    have hq : q ∈ L := by
      by_contra h
      apply hz
      change L.indicator f₀ q = 0
      exact Set.indicator_of_notMem h f₀
    have hinc : ENNReal.ofReal ‖(Z.toOpen.flow t q).2-q.2‖ ≤ ENNReal.ofReal P := by
      apply le_trans ?_ hQ
      unfold momentumIncrement
      apply le_iSup_of_le q
      exact le_iSup (fun u : Set.Icc (0:ℝ) t =>
        ENNReal.ofReal ‖(Z.toOpen.flow u q).2-q.2‖) ⟨t,ht.1,le_rfl⟩
    have hincR : ‖(Z.toOpen.flow t q).2-q.2‖ ≤ P :=
      (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hinc
    have hn := norm_add_le ((Z.toOpen.flow t q).2-q.2) q.2
    simp only [sub_add_cancel] at hn
    have hqz : Z.toOpen.flow t q = z := (Z.toOpen.flow t).apply_symm_apply z
    rw [hqz] at hn hincR
    have hqp : ‖q.2‖ ≤ P := hq.2
    exact hn.trans (by linarith)
  have hbd : ∀ q, activeLow A.toOpen P t q ≤ F := by
    intro q
    change L.indicator f₀ ((Z.toOpen.flow t).symm q) ≤ F
    by_cases hq : (Z.toOpen.flow t).symm q ∈ L
    · rw [Set.indicator_of_mem hq]
      exact A.initial_bound _
    · rw [Set.indicator_of_notMem hq]
      exact hF
  exact ⟨hm,hnon,hbd,hsupp,hmass⟩

theorem target_momentum_increment_bound
    {T : ℝ} {f₀ : Phase → ℝ} {f : Distribution}
    (Z : ClosedFlow T f₀ f) (P t : ℝ) (hP : 0 ≤ P)
    (ht : t ∈ Set.Icc 0 T) (hQ : momentumIncrement Z.toOpen t ≤ ENNReal.ofReal P) (z : Phase) :
    ‖(Z.toOpen.flow t z).2-z.2‖ ≤ P := by
  apply (ENNReal.ofReal_le_ofReal_iff hP).mp
  apply le_trans ?_ hQ
  unfold momentumIncrement
  apply le_iSup_of_le z
  exact le_iSup (fun u : Set.Icc (0:ℝ) t =>
    ENNReal.ofReal ‖(Z.toOpen.flow u z).2-z.2‖) ⟨t,ht.1,le_rfl⟩
theorem active_low_raw_packing_slice (W : Exponents) (f₀ : Phase → ℝ) (T : ℝ)
    (f : Distribution) (h₀ : InitialData W f₀)
    (Z : ClosedFlow T f₀ f) (C₀ F M B₀ : ℝ)
    (hF : 0 ≤ F) (A : Active W f₀ T f Z C₀ F M B₀)
    (P : ℝ) (hP : 2 ≤ P) (t : ℝ) (ht : t ∈ Set.Icc 0 T)
    (hQ : momentumIncrement Z.toOpen t ≤ ENNReal.ofReal P) (x n V : Space) (hn : ‖n‖ = 1) :
    (density (activeLow A.toOpen P) t x)^2 ≤ 256*F*rawBeta P V n*
      (∫ p : Space,activeLow A.toOpen P t (x,p)*‖transverse n (p-V)‖^2) := by
  obtain ⟨hm,hnon,hbd,hsupp,hmass⟩ := active_low_raw_slice W f₀ T f h₀ Z C₀ F M B₀ hF A P hP t ht hQ
  have hmi : Measurable (fun p : Space => activeLow A.toOpen P t (x,p)) :=
    hm.comp (measurable_const.prodMk measurable_id)
  have hi := bounded_compact_raw_integrable _ hmi (fun p => hnon (x,p)) F P hF
    (fun p => hbd (x,p)) (fun p => hsupp (x,p))
  have him := raw_transverse_moment_integrable _ hi (fun p => hnon (x,p)) P
    (by linarith) (fun p => hsupp (x,p)) n V hn
  exact raw_projected_packing _ hi (fun p => hnon (x,p)) F P hF (by linarith)
    (fun p => hbd (x,p)) (fun p => hsupp (x,p)) n V hn him

theorem active_low_middle_force (W : Exponents) (f₀ : Phase → ℝ) (T : ℝ)
    (f : Distribution) (h₀ : InitialData W f₀)
    (Z : ClosedFlow T f₀ f) (C₀ F M B₀ : ℝ)
    (hF : 0 ≤ F) (A : Active W f₀ T f Z C₀ F M B₀)
    (P : ℝ) (hP : 2 ≤ P) (t : ℝ) (ht : t ∈ Set.Icc 0 T)
    (hQ : momentumIncrement Z.toOpen t ≤ ENNReal.ofReal P) (X V : Space)
    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    (∫⁻ y : Space in {y | η ≤ ‖y-X‖ ∧ ‖y-X‖ ≤ 1},
      ENNReal.ofReal (density (activeLow A.toOpen P) t y/‖y-X‖^2)) ≤
      (ENNReal.ofReal (256*F))^(1/2:ℝ)*
        (massTransverse (activeLow A.toOpen P) t X V *
          (ENNReal.ofReal (Real.log (η⁻¹))*
            ∫⁻ n : Metric.sphere (0:Space) 1,ENNReal.ofReal (rawBeta P V n)
              ∂(volume : Measure Space).toSphere))^(1/2:ℝ) := by
  obtain ⟨hm,hnon,hbd,hsupp,hmass⟩ := active_low_raw_slice W f₀ T f h₀ Z C₀ F M B₀ hF A P hP t ht hQ
  have hρm : Measurable (density (activeLow A.toOpen P) t) :=
    (show StronglyMeasurable (Function.uncurry (fun y p : Space => activeLow A.toOpen P t (y,p))) from
      hm.stronglyMeasurable).integral_prod_right.measurable
  have hunitm : Measurable (fun y : Space => unit (y-X)) := by dsimp [unit,HFM.Static.unit]; fun_prop
  have hβm := (rawBeta_measurable P V).comp hunitm
  have hdm := rawMomentSlice_measurable (activeLow A.toOpen P) t hm X V
  have hdn : ∀ y,0 ≤ rawMomentSlice (activeLow A.toOpen P) t X V y := fun y =>
    integral_nonneg (fun p => mul_nonneg (hnon (y,p)) (sq_nonneg _))
  have hpack : ∀ y,η ≤ ‖y-X‖ → ‖y-X‖ ≤ 1 →
      (density (activeLow A.toOpen P) t y)^2 ≤ 256*F*rawBeta P V (unit (y-X))*rawMomentSlice (activeLow A.toOpen P) t X V y := by
    intro y hy _
    have hr : X-y ≠ 0 := by
      intro he
      have hh : y-X = 0 := by rw [← neg_sub X y,he,neg_zero]
      simp [hh] at hy
      linarith
    have hn : ‖unit (X-y)‖ = 1 := by simp [unit,HFM.Static.unit,norm_smul,norm_ne_zero_iff.mpr hr]
    have hh := active_low_raw_packing_slice W f₀ T f h₀ Z C₀ F M B₀ hF A P hP t ht hQ y (unit (X-y)) V hn
    have he : X-y = -(y-X) := by abel
    change (density (activeLow A.toOpen P) t y)^2 ≤ 256*F*rawBeta P V (unit (X-y))*rawMomentSlice (activeLow A.toOpen P) t X V y at hh
    rw [he,rawBeta_reverse_unit] at hh
    exact hh
  have hh := generic_middle_force_bound _ _ _ hρm hdm hβm
    (fun y => integral_nonneg (fun p => hnon (y,p))) hdn
    (fun y => rawBeta_nonneg P V _ (by linarith)) (256*F) (by positivity) X η hη hpack
  have hD := massTransverse_raw_moment_slice (activeLow A.toOpen P) t hm hnon F P hF (by linarith) hbd hsupp X V
  have hDeq : (∫⁻ y : Space,ENNReal.ofReal (rawMomentSlice (activeLow A.toOpen P) t X V y/‖y-X‖)) =
      massTransverse (activeLow A.toOpen P) t X V := by simpa only [norm_sub_rev] using hD.symm
  dsimp only [Function.comp_def] at hh
  rw [hDeq,rawBeta_annulus_factor P V X η hη hη1] at hh
  exact hh


theorem active_low_force_raw_constants : ∃ N K : ℝ,0 ≤ N ∧ 0 < K ∧
    ∀ (W : Exponents) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution),
    InitialData W f₀ → ∀ (Z : ClosedFlow T f₀ f)
    (C₀ F M B₀ : ℝ),0 ≤ F → ∀ (A : Active W f₀ T f Z C₀ F M B₀)
    (P : ℝ),2 ≤ P → ∀ (t : ℝ),t ∈ Set.Icc 0 T →
    momentumIncrement Z.toOpen t ≤ ENNReal.ofReal P → ∀ X V v0 : Space,‖V-v0‖ ≤ P →
      ENNReal.ofReal ‖electricField (activeLow A.toOpen P) t X‖ ≤
        ENNReal.ofReal (N*F*P) +
          (ENNReal.ofReal (256*F))^(1/2:ℝ)*
            (massTransverse (activeLow A.toOpen P) t X V *
              (ENNReal.ofReal (Real.log ((P^(-2:ℤ))⁻¹))*
                ENNReal.ofReal (K*P^2/(P+‖v0‖))))^(1/2:ℝ) + ENNReal.ofReal M := by
  obtain ⟨K,hK,hangular⟩ := rawBeta_sphere_initial_radius
  let B := ∫ z : Space in Metric.ball 0 1,(‖z‖^2)⁻¹
  have hB : 0 ≤ B := integral_nonneg (fun z => by positivity)
  refine ⟨64*B,K,by positivity,hK,?_⟩
  intro W f₀ T f h₀ Z C₀ F M B₀ hF A P hP t ht hQ X V v0 hV
  let η : ℝ := P^(-2:ℤ)
  have hP0 : 0 < P := by linarith
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := by
    dsimp [η]
    rw [show P^(-2:ℤ) = (P^2)⁻¹ by simp]
    exact (inv_le_one₀ (sq_pos_of_pos hP0)).2 (by nlinarith)
  obtain ⟨hm,hnon,hbd,hsupp,hmass⟩ := active_low_raw_slice W f₀ T f h₀ Z C₀ F M B₀ hF A P hP t ht hQ
  have hρ := compact_raw_density_bound (activeLow A.toOpen P) t hm hnon F P hF hP0.le hbd hsupp
  have hnear := generic_near_force_bound (density (activeLow A.toOpen P) t) (64*F*P^3) (by positivity)
    (fun y => (hρ y).2) X η hη
  have he : (64*F*P^3)*η*B = (64*B)*F*P := by
    dsimp [η]
    simp only [zpow_neg]
    field_simp
  change _ ≤ ENNReal.ofReal ((64*F*P^3)*η*B) at hnear
  rw [he] at hnear
  have hnear' : (∫⁻ y : Space in {y | ‖y-X‖ < η},
      ENNReal.ofReal (density (activeLow A.toOpen P) t y/‖y-X‖^2)) ≤ ENNReal.ofReal ((64*B)*F*P) := by
    simpa only [norm_sub_rev] using hnear
  have hfar := generic_far_force_bound (density (activeLow A.toOpen P) t) (fun y => (hρ y).1) X
  have hρmass := compact_raw_density_mass (activeLow A.toOpen P) t hm hnon F P hF hbd hsupp
  have hfar' : (∫⁻ y : Space in {y | 1 ≤ ‖y-X‖},
      ENNReal.ofReal (density (activeLow A.toOpen P) t y/‖y-X‖^2)) ≤ ENNReal.ofReal M := by
    have hh := hfar.trans (hρmass.le.trans hmass)
    simpa only [norm_sub_rev] using hh
  have hmiddle := active_low_middle_force W f₀ T f h₀ Z C₀ F M B₀ hF A P hP t ht hQ X V η hη hη1
  have hangular' := hangular P hP V v0 hV
  have hmiddle' := hmiddle.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
    (mul_le_mul' le_rfl (mul_le_mul' le_rfl hangular')) (by norm_num : (0:ℝ) ≤ 1/2)))
  have hsubset : {y : Space | η ≤ ‖y-X‖ ∧ ‖y-X‖ < 1} ⊆
      {y : Space | η ≤ ‖y-X‖ ∧ ‖y-X‖ ≤ 1} := fun y hy => ⟨hy.1,hy.2.le⟩
  have hmiddle'' := (lintegral_mono' (Measure.restrict_mono_set volume hsubset)
    (fun y => le_rfl : ∀ y : Space,ENNReal.ofReal (density (activeLow A.toOpen P) t y/‖y-X‖^2) ≤ _)).trans hmiddle'
  have hfield := actual_field_positive_kernel_bound (activeLow A.toOpen P) t hnon X
  have hfield' : ENNReal.ofReal ‖electricField (activeLow A.toOpen P) t X‖ ≤
      ∫⁻ y : Space,ENNReal.ofReal (density (activeLow A.toOpen P) t y/‖y-X‖^2) := by
    simpa only [norm_sub_rev] using hfield
  rw [near_middle_far _ X η hη1] at hfield'
  exact hfield'.trans (add_le_add (add_le_add hnear' hmiddle'') hfar')


theorem pointwise (b : ℝ) (hb : 3 < b) (C₀ F M B₀ : ℝ)
    (hC₀ : 0 ≤ C₀) (hF : 0 ≤ F) (hM : 0 ≤ M) (hB : 0 ≤ B₀) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ W : Exponents,W.b = b → ∀ f₀ T f,
      InitialData W f₀ → LocalClassicalOn W .nonrelativistic f₀ T f →
      ∀ Z : ClosedFlow T f₀ f,
      ∀ A : Active W f₀ T f Z C₀ F M B₀,
      ∀ P : ℝ,2 ≤ P → ∀ s t : ℝ,0 ≤ s → s ≤ t → t ≤ T →
      (∀ τ ∈ Set.Icc s t,momentumIncrement Z.toOpen τ ≤ ENNReal.ofReal P) → ∀ z : Phase,
        let R := P+‖z.2‖
        ∀ τ ∈ Set.Icc s t,
          ENNReal.ofReal (‖electricField f τ (Z.toOpen.flow τ z).1‖/P) ≤
            ENNReal.ofReal (C*F+C/P) + ENNReal.ofReal C *
              (ENNReal.ofReal (F*logWeight P)*massTransverse (activeLow A.toOpen P) τ
                (Z.toOpen.flow τ z).1 (Z.toOpen.flow τ z).2/ENNReal.ofReal R)^(1/2:ℝ) := by
  obtain ⟨N,K,hN,hK,hraw⟩ := active_low_force_raw_constants
  obtain ⟨B,hB0,hrem⟩ := active_low_force_remainder_uniform b C₀ M B₀ hb hC₀ hM hB
  let Q : ℝ := (512*K)^(1/2:ℝ)
  have hQ0 : 0 ≤ Q := Real.rpow_nonneg (by positivity) _
  let C := N+(M+B)+Q+1
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hCN : N ≤ C := by dsimp [C]; linarith
  have hCB : M+B ≤ C := by dsimp [C]; linarith
  have hCQ : Q ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC0,?_⟩
  intro W hW f₀ T f h₀ hf Z A P hP s t hs hst ht hinc z
  dsimp only
  intro τ hτ
  have hP0 : 0 < P := by linarith
  have hτtime : τ ∈ Set.Icc 0 T := ⟨le_trans hs hτ.1,hτ.2.trans ht⟩
  have hincτ := hinc τ hτ
  let X := (Z.toOpen.flow τ z).1
  let V := (Z.toOpen.flow τ z).2
  let R := P+‖z.2‖
  have hR : 0 < R := by dsimp [R]; positivity
  have hL : 0 ≤ logWeight P := add_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hV := target_momentum_increment_bound Z P τ hP0.le hτtime hincτ z
  have hh := hraw W f₀ T f h₀ Z C₀ F M B₀ hF A P hP τ hτtime hincτ X V z.2 hV
  let D := massTransverse (activeLow A.toOpen P) τ X V
  let middle : ℝ≥0∞ := (ENNReal.ofReal (256*F))^(1/2:ℝ)*
    (D*(ENNReal.ofReal (Real.log ((P^(-2:ℤ))⁻¹))*ENNReal.ofReal (K*P^2/R)))^(1/2:ℝ)
  have hmid : middle/ENNReal.ofReal P ≤ ENNReal.ofReal Q*
      (ENNReal.ofReal (F*logWeight P)*D/ENNReal.ofReal R)^(1/2:ℝ) := by
    have hm : middle ≤ (ENNReal.ofReal (256*F))^(1/2:ℝ)*
        (D*(ENNReal.ofReal (2*logWeight P)*ENNReal.ofReal (K*P^2/R)))^(1/2:ℝ) := by
      apply mul_le_mul' le_rfl
      apply ENNReal.rpow_le_rpow _ (by norm_num : (0:ℝ) ≤ 1/2)
      exact mul_le_mul' le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal (inverse_square_radius_log P hP)) le_rfl)
    have hm' := mul_le_mul' hm (le_refl ((ENNReal.ofReal P)⁻¹))
    change middle/ENNReal.ofReal P ≤ _ at hm'
    exact hm'.trans_eq (raw_middle_scale_identity F K P R (logWeight P) hF hK.le hP0 hR hL D)
  have hremτ := hrem W hW f₀ T f h₀ hf Z F A P τ hP hτtime hincτ X
  have htriangle : ‖electricField f τ X‖ ≤ ‖electricField (activeLow A.toOpen P) τ X‖+B := by
    calc
      _ = ‖(electricField f τ X-electricField (activeLow A.toOpen P) τ X)+electricField (activeLow A.toOpen P) τ X‖ := by rw [sub_add_cancel]
      _ ≤ ‖electricField f τ X-electricField (activeLow A.toOpen P) τ X‖+‖electricField (activeLow A.toOpen P) τ X‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hfbound : ENNReal.ofReal ‖electricField f τ X‖ ≤
      ENNReal.ofReal (N*F*P)+middle+ENNReal.ofReal M+ENNReal.ofReal B := by
    calc
      _ ≤ ENNReal.ofReal (‖electricField (activeLow A.toOpen P) τ X‖+B) := ENNReal.ofReal_le_ofReal htriangle
      _ = ENNReal.ofReal ‖electricField (activeLow A.toOpen P) τ X‖+ENNReal.ofReal B := ENNReal.ofReal_add (norm_nonneg _) hB0
      _ ≤ _ := add_le_add hh le_rfl
  have hnearDiv : ENNReal.ofReal (N*F*P)/ENNReal.ofReal P = ENNReal.ofReal (N*F) := by
    rw [← ENNReal.ofReal_div_of_pos hP0]
    congr 1
    field_simp
  have hfarDiv : ENNReal.ofReal M/ENNReal.ofReal P+ENNReal.ofReal B/ENNReal.ofReal P =
      ENNReal.ofReal ((M+B)/P) := by
    rw [← ENNReal.add_div,← ENNReal.ofReal_add hM hB0,← ENNReal.ofReal_div_of_pos hP0]
  have hlin : N*F+(M+B)/P ≤ C*F+C/P := by
    exact add_le_add (mul_le_mul_of_nonneg_right hCN hF)
      (div_le_div_of_nonneg_right hCB hP0.le)
  have hboundDiv := mul_le_mul' hfbound (le_refl ((ENNReal.ofReal P)⁻¹))
  change ENNReal.ofReal ‖electricField f τ X‖/ENNReal.ofReal P ≤
    (ENNReal.ofReal (N*F*P)+middle+ENNReal.ofReal M+ENNReal.ofReal B)/ENNReal.ofReal P at hboundDiv
  rw [ENNReal.add_div,ENNReal.add_div,ENNReal.add_div,hnearDiv] at hboundDiv
  change ENNReal.ofReal (‖electricField f τ X‖/P) ≤ _
  rw [ENNReal.ofReal_div_of_pos hP0]
  calc
    _ ≤ ENNReal.ofReal (N*F)+middle/ENNReal.ofReal P+
        ENNReal.ofReal M/ENNReal.ofReal P+ENNReal.ofReal B/ENNReal.ofReal P := hboundDiv
    _ = ENNReal.ofReal (N*F)+ENNReal.ofReal ((M+B)/P)+middle/ENNReal.ofReal P := by
      rw [← hfarDiv]; ac_rfl
    _ ≤ ENNReal.ofReal (N*F)+ENNReal.ofReal ((M+B)/P)+
        ENNReal.ofReal Q*(ENNReal.ofReal (F*logWeight P)*D/ENNReal.ofReal R)^(1/2:ℝ) := add_le_add le_rfl hmid
    _ = ENNReal.ofReal (N*F+(M+B)/P)+
        ENNReal.ofReal Q*(ENNReal.ofReal (F*logWeight P)*D/ENNReal.ofReal R)^(1/2:ℝ) := by
      rw [ENNReal.ofReal_add (by positivity : 0 ≤ N*F) (by positivity : 0 ≤ (M+B)/P)]
    _ ≤ _ := add_le_add (ENNReal.ofReal_le_ofReal hlin)
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hCQ) le_rfl)


end Terminal
end HFM.Revised.Numbered
