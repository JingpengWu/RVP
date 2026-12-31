import HFM.Framework.MainAuxInterfaces
import HFM.Framework.LocalTheory
import HFM.Framework.Static
import HFM.Framework.Evolution
import HFM.Framework.Core
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Evolution

private theorem truncated_label_measurable
    (W : Weights) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀) (hf : LocalClassical W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (N : ℝ) :
    MeasurableSet (selectedLabels Z ∩ {z : Phase | gamma z.2 ≤ N}) := by
  have hg : Continuous gamma := by unfold gamma bracket; fun_prop
  have hflow (u : times T) : Continuous (Z.flow u) := by
    obtain ⟨Y,hY⟩ := classical_characteristics W .relativistic f₀ T f h₀ hf
    have hh := characteristics_flow_overlap W .relativistic f₀ T T f f hf hf Z Y
      (fun _ _ _ => rfl) u (by simpa [times] using u.property)
    have heq : (Z.flow u : Phase → Phase) = Y.flow u := funext hh
    rw [heq]
    exact (hY u (by simpa [times] using u.property)).1.continuous
  have hs : IsOpen (selectedLabels Z) := by
    have he : selectedLabels Z = ⋃ u : times T,
        {z : Phase | 2 * gamma z.2 < gamma (Z.flow u z).2} := by
      ext z
      simp [selectedLabels]
    rw [he]
    exact isOpen_iUnion fun u =>
      isOpen_lt (continuous_const.mul (hg.comp continuous_snd))
        (hg.comp ((hflow u).snd))
  exact hs.measurableSet.inter
    (isClosed_le (hg.comp continuous_snd) continuous_const).measurableSet

/-- Product pushforward for the actual truncated label population. -/
theorem truncated_label_pair_pushforward
    (W : Weights) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀)
    (hf : LocalClassical W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f)
    (N : ℝ) (t : ℝ) (ht : t ∈ times T)
    (K : Space × Space → ℝ≥0∞) (hK : Measurable K) :
    ∫⁻ x : Space, ∫⁻ y : Space,
      K (x,y) * ENNReal.ofReal (density (truncated Z N) t x) *
        ENNReal.ofReal (density (truncated Z N) t y) =
    ∫⁻ z : Phase, ∫⁻ w : Phase,
      K ((Z.flow t z).1, (Z.flow t w).1) *
        ENNReal.ofReal ((truncated Z N) 0 z) *
        ENNReal.ofReal ((truncated Z N) 0 w) := by
  classical
  let L : Set Phase := selectedLabels Z ∩ {z | gamma z.2 ≤ N}
  have hL : MeasurableSet L := truncated_label_measurable W f₀ T f h₀ hf Z N
  have hflow : MeasurePreserving (Z.flow t) (volume : Measure Phase) volume :=
    Z.preserve t ht
  have htr : Measurable (truncated Z N t) := by
    change Measurable (fun z => L.indicator f₀ ((Z.flow t).symm z))
    exact (h₀.1.continuous.measurable.indicator hL).comp (Z.flow t).symm.measurable
  have hden (x : Space) :
      ENNReal.ofReal (density (truncated Z N) t x) =
        ∫⁻ p : Space, ENNReal.ofReal (truncated Z N t (x,p)) := by
    have hnonneg (p : Space) : 0 ≤ truncated Z N t (x,p) := by
      by_cases hp : (Z.flow t).symm (x,p) ∈ L
      · simp [truncated, population, L, hp, h₀.2.1]
      · simp [truncated, population, L, hp]
    have hmeas : Measurable (fun p : Space => truncated Z N t (x,p)) := by
      change Measurable (fun p => L.indicator f₀ ((Z.flow t).symm (x,p)))
      exact (h₀.1.continuous.measurable.indicator hL).comp
        ((Z.flow t).symm.measurable.comp (measurable_const.prodMk measurable_id))
    have hle (p : Space) : truncated Z N t (x,p) ≤ f t (x,p) := by
      let q : Phase := (Z.flow t).symm (x,p)
      have hq : Z.flow t q = (x,p) := (Z.flow t).apply_symm_apply _
      by_cases hqL : q ∈ L
      · have hval : f t (x,p) = f₀ q := by
          simpa only [hq] using Z.transport t ht q
        simpa [truncated, population, L, q, hqL] using le_of_eq hval.symm
      · simp [truncated, population, L, q, hqL]
        exact hf.nonneg t ht (x,p)
    have hi : Integrable (fun p : Space => truncated Z N t (x,p)) := by
      apply (hf.density_integrable t ht x).mono' hmeas.aestronglyMeasurable
      filter_upwards [] with p
      simpa [Real.norm_eq_abs, abs_of_nonneg (hnonneg p),
        abs_of_nonneg (hf.nonneg t ht (x,p))] using hle p
    simpa [HFM.Static.nn, HFM.Static.density, HFM.Static.ρ,
      HFM.Static.mom, density] using
      HFM.Static.density_extended_bridge (fun y p => truncated Z N t (y,p)) x
        hnonneg hi
  have hleftPhase :
      (∫⁻ x : Space, ∫⁻ y : Space,
        K (x,y) * ENNReal.ofReal (density (truncated Z N) t x) *
          ENNReal.ofReal (density (truncated Z N) t y)) =
      ∫⁻ a : Phase, ∫⁻ b : Phase,
        K (a.1,b.1) * ENNReal.ofReal (truncated Z N t a) *
          ENNReal.ofReal (truncated Z N t b) := by
    let g : Phase × Phase → ℝ≥0∞ := fun ab =>
      K (ab.1.1,ab.2.1) * ENNReal.ofReal (truncated Z N t ab.1) *
        ENNReal.ofReal (truncated Z N t ab.2)
    have hg : Measurable g := by
      dsimp [g]
      exact ((hK.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd))).mul
          (htr.ennreal_ofReal.comp measurable_fst)).mul
          (htr.ennreal_ofReal.comp measurable_snd)
    simp only [Measure.volume_eq_prod]
    conv_rhs =>
      arg 2
      ext a
      change ∫⁻ b : Phase, g (a,b) ∂volume.prod volume
      rw [lintegral_prod (fun b : Phase => g (a,b))
        ((hg.comp (measurable_const.prodMk measurable_id)).aemeasurable)]
    have hh : Measurable (fun a : Phase => ∫⁻ y : Space, ∫⁻ q : Space, g (a,(y,q))) := by
      have hm : Measurable (fun a : Phase => ∫⁻ b : Phase, g (a,b)) :=
        (show Measurable (Function.uncurry (fun a b => g (a,b))) from hg).lintegral_prod_right
      convert hm using 1
      funext a
      simpa only [Measure.volume_eq_prod] using
        (lintegral_prod (fun b : Phase => g (a,b))
          ((hg.comp (measurable_const.prodMk measurable_id)).aemeasurable)).symm
    rw [lintegral_prod _ hh.aemeasurable]
    apply lintegral_congr
    intro x
    rw [lintegral_lintegral_swap (f := fun p y : Space => ∫⁻ q : Space, g ((x,p),(y,q)))
      (by
        have hm : Measurable (fun v : Space × Space => ∫⁻ q : Space, g ((x,v.1),(v.2,q))) := by
          apply Measurable.lintegral_prod_right
          exact hg.comp (by fun_prop)
        exact hm.aemeasurable)]
    apply lintegral_congr
    intro y
    change K (x,y) * ENNReal.ofReal (density (truncated Z N) t x) *
      ENNReal.ofReal (density (truncated Z N) t y) = _
    rw [hden x, hden y]
    simp only [g]
    have ha : Measurable (fun p : Space => ENNReal.ofReal (truncated Z N t (x,p))) :=
      htr.ennreal_ofReal.comp (measurable_const.prodMk measurable_id)
    have hb : Measurable (fun q : Space => ENNReal.ofReal (truncated Z N t (y,q))) :=
      htr.ennreal_ofReal.comp (measurable_const.prodMk measurable_id)
    simp_rw [lintegral_const_mul _ hb]
    rw [lintegral_mul_const _ (ha.const_mul _), lintegral_const_mul _ ha]
  have hpair : MeasurePreserving
      (fun a : Phase × Phase => (Z.flow t a.1, Z.flow t a.2))
      ((volume : Measure (Phase × Phase))) volume := by
    change MeasurePreserving (Prod.map (Z.flow t) (Z.flow t)) _ _
    rw [Measure.volume_eq_prod]
    exact hflow.prod hflow
  have hrightPhase :
      (∫⁻ a : Phase × Phase,
        K ((Z.flow t a.1).1, (Z.flow t a.2).1) *
          ENNReal.ofReal (truncated Z N t (Z.flow t a.1)) *
          ENNReal.ofReal (truncated Z N t (Z.flow t a.2))) =
      ∫⁻ a : Phase × Phase,
        K (a.1.1,a.2.1) * ENNReal.ofReal (truncated Z N t a.1) *
          ENNReal.ofReal (truncated Z N t a.2) := by
    symm
    let e : Phase × Phase ≃ᵐ Phase × Phase :=
      (Z.flow t).prodCongr (Z.flow t)
    have he : MeasurePreserving e (volume : Measure (Phase × Phase)) volume := by
      change MeasurePreserving (Prod.map (Z.flow t) (Z.flow t)) _ _
      rw [Measure.volume_eq_prod]
      exact hflow.prod hflow
    exact (he.lintegral_comp_emb e.measurableEmbedding _).symm
  have htransport (z : Phase) :
      truncated Z N t (Z.flow t z) = truncated Z N 0 z := by
    have hzero : (Z.flow 0).symm z = z := by
      apply (Z.flow 0).injective
      simpa [Z.initial z] using (Z.flow 0).apply_symm_apply z
    simp [truncated, population, L, hzero]
  calc
    _ = ∫⁻ a : Phase, ∫⁻ b : Phase,
        K (a.1,b.1) * ENNReal.ofReal (truncated Z N t a) *
          ENNReal.ofReal (truncated Z N t b) := hleftPhase
    _ = ∫⁻ a : Phase × Phase,
        K (a.1.1,a.2.1) * ENNReal.ofReal (truncated Z N t a.1) *
          ENNReal.ofReal (truncated Z N t a.2) := by
      have hm : Measurable (fun a : Phase × Phase =>
          K (a.1.1,a.2.1) * ENNReal.ofReal (truncated Z N t a.1) *
            ENNReal.ofReal (truncated Z N t a.2)) :=
        ((hK.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_fst.comp measurable_snd))).mul
          (htr.ennreal_ofReal.comp measurable_fst)).mul
          (htr.ennreal_ofReal.comp measurable_snd)
      simpa only [Measure.volume_eq_prod] using (lintegral_prod _ hm.aemeasurable).symm
    _ = ∫⁻ a : Phase × Phase,
        K ((Z.flow t a.1).1,(Z.flow t a.2).1) *
          ENNReal.ofReal (truncated Z N t (Z.flow t a.1)) *
          ENNReal.ofReal (truncated Z N t (Z.flow t a.2)) := hrightPhase.symm
    _ = ∫⁻ z : Phase, ∫⁻ w : Phase,
        K ((Z.flow t z).1,(Z.flow t w).1) *
          ENNReal.ofReal (truncated Z N 0 z) *
          ENNReal.ofReal (truncated Z N 0 w) := by
      have hm : Measurable (fun a : Phase × Phase =>
          K ((Z.flow t a.1).1,(Z.flow t a.2).1) *
          ENNReal.ofReal (truncated Z N t (Z.flow t a.1)) *
          ENNReal.ofReal (truncated Z N t (Z.flow t a.2))) := by
        exact ((hK.comp (((Z.flow t).measurable.comp measurable_fst |>.fst).prodMk
          ((Z.flow t).measurable.comp measurable_snd |>.fst))).mul
          (htr.ennreal_ofReal.comp ((Z.flow t).measurable.comp measurable_fst))).mul
          (htr.ennreal_ofReal.comp ((Z.flow t).measurable.comp measurable_snd))
      rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
      apply lintegral_congr
      intro z
      apply lintegral_congr
      intro w
      rw [htransport z,htransport w]

end HFM.Evolution

#print axioms HFM.Evolution.truncated_label_pair_pushforward
