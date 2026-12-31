import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import HFM.Framework.LocalTheory
import HFM.Framework.Remaining

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HFM.Evolution.WeakTransport

/-- Smooth compactly supported tests on the open phase-spacetime lifespan.
The time boundary is excluded, so the kinetic PDE has no initial trace term. -/
def KineticTest (T : ℝ) (φ : ℝ × Phase → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧
    tsupport φ ⊆ {q | q.1 ∈ Set.Ioo (0 : ℝ) T}

/-- Time plus actual spatial and momentum transport derivatives of a scalar test.
The single Fréchet derivative on phase space evaluates both spatial and momentum
components: its direction is exactly (v(p), E(t,x)). -/
def kineticTestDerivative (d : Dynamics) (f : Distribution)
    (φ : ℝ × Phase → ℝ) (q : ℝ × Phase) : ℝ :=
  deriv (fun t : ℝ => φ (t,q.2)) q.1 +
    fderiv ℝ (fun z : Phase => φ (q.1,z)) q.2
      (velocity d q.2.2, electricField f q.1 q.2.1)

/-- Literal distributional kinetic transport of g under the FULL field E_f.
Integrability prevents Lean's default zero for a nonintegrable real integral
from vacuously satisfying the balance. -/
def WeakKineticTransport (d : Dynamics) (T : ℝ) (f g : Distribution) : Prop :=
  ∀ φ : ℝ × Phase → ℝ, KineticTest T φ →
    Integrable (fun q : ℝ × Phase => g q.1 q.2 * kineticTestDerivative d f φ q) ∧
      (∫ q : ℝ × Phase, g q.1 q.2 * kineticTestDerivative d f φ q) = 0

/-- Lemma 5.2 (5.10): all four actual label-selected populations solve the
kinetic equation distributionally. Indicator boundaries are not assumed smooth. -/
private theorem flow_slice_continuous (W : Weights) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀) (hf : LocalClassical W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (t : ℝ) (ht : t ∈ times T) :
    Continuous (Z.flow t) := by
  obtain ⟨Y,hY⟩ := classical_characteristics W .relativistic f₀ T f h₀ hf
  have he := characteristics_flow_overlap W .relativistic f₀ T T f f hf hf Z Y
    (fun _ _ _ => rfl) t (by simpa using ht)
  have heq : (Z.flow t : Phase → Phase) = Y.flow t := funext he
  rw [heq]
  exact (hY t ht).1.continuous

private theorem label_sets_measurable (W : Weights) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀) (hf : LocalClassical W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) :
    MeasurableSet (selectedLabels Z) ∧ Measurable (maximalEnergy Z) := by
  have hgamma : Continuous gamma := by unfold gamma bracket; fun_prop
  have hc (t : times T) : Continuous (fun z : Phase => gamma (Z.flow t z).2) :=
    hgamma.comp ((flow_slice_continuous W f₀ T f h₀ hf Z t t.property).snd)
  constructor
  · have he : selectedLabels Z = ⋃ t : times T, {z | 2*gamma z.2 < gamma (Z.flow t z).2} := by
      ext z
      simp [selectedLabels]
    rw [he]
    exact (isOpen_iUnion (fun t => isOpen_lt (continuous_const.mul (hgamma.comp continuous_snd)) (hc t))).measurableSet
  · exact (lowerSemicontinuous_iSup (fun t : times T => ((ENNReal.continuous_ofReal.comp (hc t))).lowerSemicontinuous)).measurable

private theorem characteristic_test_chain (W : Weights) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (Z : Characteristics .relativistic T f₀ f) (φ : ℝ × Phase → ℝ)
    (hφ : KineticTest T φ) (z : Phase) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
    HasDerivAt (fun r => φ (r,Z.flow r z))
      (kineticTestDerivative .relativistic f φ (t,Z.flow t z)) t := by
  have hzt := (Z.position t ⟨ht.1.le,ht.2⟩ z).prodMk (Z.momentum t ⟨ht.1.le,ht.2⟩ z)
  have hz : HasDerivAt (fun r => Z.flow r z)
      (velocity .relativistic (Z.flow t z).2,electricField f t (Z.flow t z).1) t :=
    hzt.hasDerivAt (Ici_mem_nhds ht.1)
  let A := fderiv ℝ φ (t,Z.flow t z)
  have hA : HasFDerivAt φ A (t,Z.flow t z) := (hφ.1.differentiable (by norm_num) _).hasFDerivAt
  have htime := hA.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (Z.flow t z)))
  have hspace : HasFDerivAt (fun q : Phase => φ (t,q)) (A.comp (ContinuousLinearMap.inr ℝ ℝ Phase)) (Z.flow t z) :=
    hA.comp _ ((hasFDerivAt_const t _).prodMk (hasFDerivAt_id _))
  have hchain := hA.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hz)
  have he : kineticTestDerivative .relativistic f φ (t,Z.flow t z) =
      A (1,(velocity .relativistic (Z.flow t z).2,electricField f t (Z.flow t z).1)) := by
    change deriv (fun r => φ (r,Z.flow t z)) t +
      fderiv ℝ (fun q : Phase => φ (t,q)) (Z.flow t z)
        (velocity .relativistic (Z.flow t z).2,electricField f t (Z.flow t z).1) = _
    have htime' : HasDerivAt (fun r => φ (r,Z.flow t z)) (A (1,0)) t := htime
    rw [htime'.deriv,hspace.fderiv]
    change A (1,0) + A (0,_) = A (1,_)
    rw [← map_add]
    congr 1
    simp
  rw [he]
  exact hchain
private theorem clamped_flow_joint_measurable (T : ℝ) (f₀ : Phase → ℝ) (f : Distribution)
    (Z : Characteristics .relativistic T f₀ f) (H : ℝ) (hH : 0 ≤ H) (hHT : H < T) :
    Measurable (fun q : ℝ × Phase => Z.flow (max 0 (min q.1 H)) q.2) := by
  apply measurable_uncurry_of_continuous_of_measurable (u := fun t : ℝ => fun z : Phase => Z.flow (max 0 (min t H)) z)
  · intro z
    have hc : ContinuousOn (fun t => Z.flow t z) (Icc 0 H) := by
      intro t ht
      exact ((Z.position t ⟨ht.1,ht.2.trans_lt hHT⟩ z).prodMk
        (Z.momentum t ⟨ht.1,ht.2.trans_lt hHT⟩ z)).continuousWithinAt.mono (fun _ ht => ht.1)
    exact hc.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
      (fun t => ⟨le_max_left _ _,max_le hH (min_le_right _ _)⟩)
  · intro t
    exact (Z.flow _).measurable

private theorem clamped_phase_change (T : ℝ) (f₀ : Phase → ℝ) (f : Distribution)
    (Z : Characteristics .relativistic T f₀ f) (H : ℝ) (hH : 0 ≤ H) (hHT : H < T) :
    ∃ e : (ℝ × Phase) ≃ᵐ (ℝ × Phase),
      (∀ q, e q = (q.1,Z.flow (max 0 (min q.1 H)) q.2)) ∧
      MeasurePreserving e volume volume := by
  classical
  let e₀ : (ℝ × Phase) ≃ (ℝ × Phase) := {
    toFun := fun q => (q.1,Z.flow (max 0 (min q.1 H)) q.2)
    invFun := fun q => (q.1,(Z.flow (max 0 (min q.1 H))).symm q.2)
    left_inv := by intro q; simp
    right_inv := by intro q; simp }
  have hm : Measurable e₀ := measurable_fst.prodMk (clamped_flow_joint_measurable T f₀ f Z H hH hHT)
  have hemb := hm.measurableEmbedding e₀.injective
  have hi : Measurable e₀.symm := hemb.measurable_comp_iff.mp (by simpa only [Equiv.self_comp_symm] using measurable_id)
  let e : (ℝ × Phase) ≃ᵐ (ℝ × Phase) := ⟨e₀,hm,hi⟩
  refine ⟨e,fun _ => rfl,?_⟩
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun t : ℝ => fun z : Phase => Z.flow (max 0 (min t H)) z)
    (clamped_flow_joint_measurable T f₀ f Z H hH hHT) (ae_of_all _ (fun t =>
      (Z.preserve _ ⟨le_max_left _ _,lt_of_le_of_lt (max_le hH (min_le_right _ _)) hHT⟩).map_eq))

private theorem integral_zero_from_fiber_derivative (a b : ℝ) (hab : a ≤ b)
    (u : ℝ → Phase → ℝ) (v : ℝ × Phase → ℝ)
    (hv : Integrable v) (hs : ∀ z, Function.support (fun t => v (t,z)) ⊆ Ioc a b)
    (hd : ∀ z, ∀ t ∈ Icc a b, HasDerivAt (fun r => u r z) (v (t,z)) t)
    (ha : ∀ z, u a z = 0) (hb : ∀ z, u b z = 0) :
    (∫ q : ℝ × Phase, v q) = 0 := by
  have hvp : Integrable v ((volume : Measure ℝ).prod (volume : Measure Phase)) := by
    simpa only [← Measure.volume_eq_prod] using hv
  rw [Measure.volume_eq_prod,integral_prod_symm _ hvp]
  apply integral_eq_zero_of_ae
  filter_upwards [hvp.prod_left_ae] with z hz
  rw [← intervalIntegral.integral_eq_integral_of_support_subset (hs z)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd z t (by simpa only [uIcc_of_le hab] using ht)) hz.intervalIntegrable]
  simp [ha,hb]

private theorem test_derivative_eq_total (T : ℝ) (f : Distribution) (φ : ℝ × Phase → ℝ)
    (hφ : KineticTest T φ) (q : ℝ × Phase) :
    kineticTestDerivative .relativistic f φ q =
      fderiv ℝ φ q (1,(velocity .relativistic q.2.2,electricField f q.1 q.2.1)) := by
  let A := fderiv ℝ φ q
  have hA : HasFDerivAt φ A q := (hφ.1.differentiable (by norm_num) _).hasFDerivAt
  have ht : HasDerivAt (fun r => φ (r,q.2)) (A (1,0)) q.1 :=
    hA.comp_hasDerivAt q.1 ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
  have hz : HasFDerivAt (fun z : Phase => φ (q.1,z))
      (A.comp (ContinuousLinearMap.inr ℝ ℝ Phase)) q.2 := hA.comp _ (hasFDerivAt_prodMk_right _ _)
  unfold kineticTestDerivative
  rw [ht.deriv,hz.fderiv]
  change A (1,0)+A (0,_) = A (1,_)
  rw [← map_add]
  congr 1
  simp

private theorem compact_test_time (T : ℝ) (hT : 0 < T) (φ : ℝ × Phase → ℝ)
    (hφ : KineticTest T φ) :
    ∃ H : ℝ, 0 < H ∧ H < T ∧ tsupport φ ⊆ {q | q.1 ∈ Ioo (0 : ℝ) H} := by
  let A : Set ℝ := (Prod.fst '' tsupport φ) ∪ {0}
  have hA : IsCompact A := (hφ.2.1.image continuous_fst).union isCompact_singleton
  obtain ⟨b,hb⟩ := hA.exists_isGreatest (by exact ⟨0,Or.inr (mem_singleton 0)⟩)
  have hb0 : 0 ≤ b := hb.2 (Or.inr (mem_singleton 0))
  have hbT : b < T := by
    rcases hb.1 with h | h
    · obtain ⟨q,hq,rfl⟩ := h
      exact (hφ.2.2 hq).2
    · have he : b = 0 := mem_singleton_iff.mp h
      simpa only [he] using hT
  refine ⟨(b+T)/2,by linarith,by linarith,?_⟩
  intro q hq
  exact ⟨(hφ.2.2 hq).1,lt_of_le_of_lt (hb.2 (Or.inl ⟨q,hq,rfl⟩)) (by linarith)⟩

private theorem compact_test_kernel (W : Weights) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (hf : LocalClassical W .relativistic f₀ T f) (φ : ℝ × Phase → ℝ) (hφ : KineticTest T φ)
    (H : ℝ) (hH : 0 ≤ H) (hHT : H < T)
    (hs : tsupport φ ⊆ {q | q.1 ∈ Ioo (0 : ℝ) H}) :
    ∃ D : ℝ × Phase → ℝ, Continuous D ∧ HasCompactSupport D ∧
      (∀ q, D q = kineticTestDerivative .relativistic f φ q) ∧
      Function.support D ⊆ tsupport φ := by
  let E : ℝ × Space → Space := fun q => electricField f (max 0 (min q.1 H)) q.2
  have hE : Continuous E := (hf.field_continuous H ⟨hH,hHT⟩).comp_continuous
    ((continuous_const.max (continuous_fst.min continuous_const)).prodMk continuous_snd)
    (fun q => ⟨le_max_left _ _,max_le hH (min_le_right _ _)⟩)
  let V : ℝ × Phase → Phase := fun q => (velocity .relativistic q.2.2,E (q.1,q.2.1))
  have hV : Continuous V := ((F04Velocity.contDiff_velocity .relativistic).continuous.comp continuous_snd.snd).prodMk
    (hE.comp (continuous_fst.prodMk continuous_snd.fst))
  let D : ℝ × Phase → ℝ := fun q => fderiv ℝ φ q (1,V q)
  have hD : Continuous D := (hφ.1.continuous_fderiv (by norm_num)).clm_apply (continuous_const.prodMk hV)
  have hsupport : Function.support D ⊆ tsupport φ := by
    intro q hq
    by_contra hn
    have hh := fderiv_of_notMem_tsupport (𝕜 := ℝ) hn
    simp [D,hh] at hq
  refine ⟨D,hD,hφ.2.1.mono' hsupport,?_,hsupport⟩
  intro q
  rw [test_derivative_eq_total T f φ hφ q]
  by_cases hq : q ∈ tsupport φ
  · have ht := hs hq
    simp [D,V,E,max_eq_right ht.1.le,min_eq_left ht.2.le]
  · have hh := fderiv_of_notMem_tsupport (𝕜 := ℝ) hq
    simp [D,hh]

private theorem initial_datum_bounded (W : Weights) (f₀ : Phase → ℝ) (h₀ : InitialData W f₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z, |f₀ z| ≤ B := by
  obtain ⟨B,hB,hinit⟩ := h₀.2.2
  have hbr (x : Space) : 1 ≤ bracket x := by
    have hh := Real.sq_sqrt (show 0 ≤ 1+‖x‖^2 by positivity)
    have hp := Real.sqrt_nonneg (1+‖x‖^2)
    unfold bracket
    nlinarith [sq_nonneg ‖x‖]
  have hw (x : Space) : 0 ≤ spatialWeight W x ∧ spatialWeight W x ≤ 1 := by
    have hl : 1 ≤ logWeight (bracket x) := by unfold logWeight; linarith [Real.log_nonneg (hbr x)]
    have hx := Real.rpow_le_one_of_one_le_of_nonpos (hbr x) (show -W.a ≤ 0 by linarith [W.a_gt])
    have hl' := Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr W.sigma_nonneg)
    have hn : 0 ≤ bracket x ^ (-W.a) := Real.rpow_nonneg (by linarith [hbr x]) _
    have hn' : 0 ≤ logWeight (bracket x) ^ (-W.sigma) := Real.rpow_nonneg (by linarith) _
    exact ⟨mul_nonneg hn hn',by unfold spatialWeight; nlinarith [mul_le_mul hx hl' hn' (by norm_num : (0 : ℝ) ≤ 1)]⟩
  have hp (p : Space) : 0 ≤ momentumWeight W p ∧ momentumWeight W p ≤ 1 := by
    exact ⟨Real.rpow_nonneg (by unfold gamma; linarith [hbr p]) _,
      Real.rpow_le_one_of_one_le_of_nonpos (hbr p) (by linarith [W.b_gt])⟩
  refine ⟨B,hB,?_⟩
  intro z
  have hs : |f₀ z| ≤ firstOrderSize f₀ z := by
    unfold firstOrderSize
    have h1 : 0 ≤ ∑ i : Fin 3, |fderiv ℝ f₀ z (basis i,0)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have h2 : 0 ≤ ∑ i : Fin 3, |fderiv ℝ f₀ z (0,basis i)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  apply (hs.trans (hinit z)).trans
  calc
    B*spatialWeight W z.1*momentumWeight W z.2 ≤ B*spatialWeight W z.1 := by
      nlinarith [mul_le_mul_of_nonneg_left (hp z.2).2 (mul_nonneg hB (hw z.1).1)]
    _ ≤ B := by nlinarith [mul_le_mul_of_nonneg_left (hw z.1).2 hB]

private theorem population_weak (W : Weights) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀) (hf : LocalClassical W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (L : Set Phase) (hL : MeasurableSet L) :
    WeakKineticTransport .relativistic T f (population Z L) := by
  classical
  intro φ hφ
  obtain ⟨H,hH,hHT,hs⟩ := compact_test_time T hf.positive_time φ hφ
  obtain ⟨D,hDc,hDk,hDe,hDs⟩ := compact_test_kernel W f₀ T f hf φ hφ H hH.le hHT hs
  obtain ⟨e,he,hpres⟩ := clamped_phase_change T f₀ f Z H hH.le hHT
  have hei (q : ℝ × Phase) : e.symm q = (q.1,(Z.flow (max 0 (min q.1 H))).symm q.2) := by
    apply e.injective
    rw [e.apply_symm_apply,he]
    simp
  let G : ℝ × Phase → ℝ := fun q => L.indicator f₀ (e.symm q).2
  have hG : Measurable G := (h₀.1.continuous.measurable.indicator hL).comp (measurable_snd.comp e.symm.measurable)
  obtain ⟨B,hB,hbound⟩ := initial_datum_bounded W f₀ h₀
  have hGb (q : ℝ × Phase) : ‖G q‖ ≤ B := by
    by_cases hq : (e.symm q).2 ∈ L
    · simpa [G,hq,Real.norm_eq_abs] using hbound (e.symm q).2
    · simp [G,hq,hB]
  have hGi : Integrable (fun q => G q * D q) :=
    (hDc.integrable_of_hasCompactSupport hDk).bdd_mul hG.aestronglyMeasurable (ae_of_all _ hGb)
  have hprod (q : ℝ × Phase) : population Z L q.1 q.2 * kineticTestDerivative .relativistic f φ q = G q * D q := by
    rw [← hDe]
    by_cases hq : q ∈ tsupport φ
    · have ht := hs hq
      simp [G,hei,population,max_eq_right ht.1.le,min_eq_left ht.2.le]
    · have hd : D q = 0 := by
        by_contra hh
        exact hq (hDs hh)
      simp [hd]
  have hmaini : Integrable (fun q : ℝ × Phase => population Z L q.1 q.2 * kineticTestDerivative .relativistic f φ q) := by
    simpa only [hprod] using hGi
  refine ⟨hmaini,?_⟩
  let v : ℝ × Phase → ℝ := fun q => L.indicator f₀ q.2 * D (e q)
  have hv : Integrable v := by
    have hh := (hpres.integrable_comp_emb e.measurableEmbedding).mpr hGi
    change Integrable (fun q : ℝ × Phase => G (e q) * D (e q)) at hh
    simpa only [G,v,e.symm_apply_apply] using hh
  have hint : (∫ q : ℝ × Phase, population Z L q.1 q.2 * kineticTestDerivative .relativistic f φ q) = ∫ q, v q := by
    simp_rw [hprod]
    rw [← hpres.integral_comp' (fun q => G q * D q)]
    simp only [G,v,e.symm_apply_apply]
  rw [hint]
  let u : ℝ → Phase → ℝ := fun t z => L.indicator f₀ z * φ (t,Z.flow (max 0 (min t H)) z)
  have hvc (z : Phase) : Continuous (fun t => (t,Z.flow (max 0 (min t H)) z)) := by
    have hc : ContinuousOn (fun t => Z.flow t z) (Icc 0 H) := by
      intro t ht
      exact ((Z.position t ⟨ht.1,ht.2.trans_lt hHT⟩ z).prodMk
        (Z.momentum t ⟨ht.1,ht.2.trans_lt hHT⟩ z)).continuousWithinAt.mono (fun _ ht => ht.1)
    exact continuous_id.prodMk (hc.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
      (fun t => ⟨le_max_left _ _,max_le hH.le (min_le_right _ _)⟩))
  have hvtime (z : Phase) (t : ℝ) (ht : v (t,z) ≠ 0) : t ∈ Ioo (0 : ℝ) H := by
    have hd : D (e (t,z)) ≠ 0 := by intro hd; simp [v,hd] at ht
    have hh := hs (hDs hd)
    simpa only [he,mem_setOf_eq] using hh
  have huder (z : Phase) (t : ℝ) : HasDerivAt (fun r => u r z) (v (t,z)) t := by
    by_cases ht : t ∈ Ioo (0 : ℝ) H
    · have hc := characteristic_test_chain W f₀ T f Z φ hφ z t ⟨ht.1,ht.2.trans hHT⟩
      have heq : (fun r => φ (r,Z.flow (max 0 (min r H)) z)) =ᶠ[𝓝 t] (fun r => φ (r,Z.flow r z)) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
        simp [max_eq_right hr.1.le,min_eq_left hr.2.le]
      have hc' := hc.congr_of_eventuallyEq heq
      have hd := hc'.const_mul (L.indicator f₀ z)
      simpa only [u,v,hDe,he,max_eq_right ht.1.le,min_eq_left ht.2.le] using hd
    · have hn : (t,Z.flow (max 0 (min t H)) z) ∉ tsupport φ := fun hh => ht (hs hh)
      have heq := (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto (hvc z).continuousAt.tendsto
      have hd : HasDerivAt (fun r => φ (r,Z.flow (max 0 (min r H)) z)) (0 : ℝ) t :=
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
      have hh := hd.const_mul (L.indicator f₀ z)
      have hv0 : v (t,z) = 0 := by by_contra hh; exact ht (hvtime z t hh)
      simpa only [u,hv0,mul_zero] using hh
  apply integral_zero_from_fiber_derivative (-1) (H+1) (by linarith) u v hv
  · intro z t ht
    have hh := hvtime z t ht
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  · intro z t _
    exact huder z t
  · intro z
    have hn : (-1,Z.flow (max 0 (min (-1) H)) z) ∉ tsupport φ := by
      intro hh
      have := (hs hh).1
      norm_num at this
    have hh := image_eq_zero_of_notMem_tsupport hn
    simp only [u,hh,mul_zero]
  · intro z
    have hn : (H+1,Z.flow (max 0 (min (H+1) H)) z) ∉ tsupport φ := by
      intro hh
      have := (hs hh).2
      linarith
    have hh := image_eq_zero_of_notMem_tsupport hn
    simp only [u,hh,mul_zero]


theorem lemma_5_2_weak_kinetic_transport
    (W : Weights) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀) (hf : LocalClassical W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (P : ℝ) (hP : 4 ≤ P) :
    WeakKineticTransport .relativistic T f (background Z) ∧
    WeakKineticTransport .relativistic T f (lowPopulation Z P) ∧
    WeakKineticTransport .relativistic T f (middlePopulation Z P) ∧
    WeakKineticTransport .relativistic T f (tailPopulation Z P) := by
  have hm := label_sets_measurable W f₀ T f h₀ hf Z
  have hg : Measurable (fun z : Phase => gamma z.2) := by unfold gamma bracket; fun_prop
  refine ⟨?_,?_,?_,?_⟩
  · exact population_weak W f₀ T f h₀ hf Z _ hm.1.compl
  · exact population_weak W f₀ T f h₀ hf Z _ (hm.1.inter (measurableSet_le hm.2 measurable_const))
  · exact population_weak W f₀ T f h₀ hf Z _
      ((hm.1.inter (measurableSet_lt measurable_const hm.2)).inter (measurableSet_le hg measurable_const))
  · exact population_weak W f₀ T f h₀ hf Z _ (hm.1.inter (measurableSet_lt measurable_const hg))


end HFM.Evolution.WeakTransport
