import HFM.Revised.Open
import HFM.Revised.RestartValue
import HFM.Framework.Main
noncomputable section
open MeasureTheory Filter
open scoped Topology
open scoped ENNReal
open HFM.Evolution
namespace HFM.Revised
 theorem rel_time_shift (W : Exponents) (f₀ : Phase → ℝ) (T a : ℝ)
    (ha : 0 ≤ a) (haT : a < T) (f : Distribution)
    (hf : LocalClassicalOpen W .relativistic f₀ T f) :
    LocalClassicalOpen W .relativistic (f a) (T-a) (fun t z => f (a+t) z) := by
  have tm (t : ℝ) (ht : t ∈ Set.Ico 0 (T-a)) : a+t ∈ Set.Ico 0 T := by constructor <;> linarith [ht.1,ht.2]
  have sc (R : ℝ) (hR : R ∈ Set.Ico 0 (T-a)) : a+R ∈ Set.Ico 0 T := tm R hR
  have timeeq (t : ℝ) (ht : t ∈ Set.Ico 0 (T-a)) (z : Phase) :
      derivWithin (fun r => f (a+r) z) (Set.Ici 0) t =
        derivWithin (fun r => f r z) (Set.Ici 0) (a+t) := by
    have hcs : ContDiffOn ℝ 1 (fun r : ℝ => f r z) (Set.Ico 0 T) :=
      hf.c1.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun r hr => hr)
    have hd := (hcs (a+t) (tm t ht)).differentiableWithinAt (by norm_num)
    have hdi : DifferentiableWithinAt ℝ (fun r => f r z) (Set.Ici 0) (a+t) := by
      apply hd.mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (tm t ht).2)] with r hr hrT
      exact ⟨hr,hrT⟩
    have hD := hdi.hasDerivWithinAt
    have hcomp := hD.comp t ((hasDerivAt_id t).const_add a).hasDerivWithinAt
      (show Set.MapsTo (fun r : ℝ => a+r) (Set.Ici 0) (Set.Ici 0) from fun r hr => add_nonneg ha hr)
    simpa [Function.comp_def] using hcomp.derivWithin (uniqueDiffOn_Ici 0 t ht.1)
  refine {
    positive_time := sub_pos.mpr haT
    c1 := ?_
    nonneg := fun t ht z => hf.nonneg (a+t) (tm t ht) z
    initial := fun z => by simp
    density_integrable := fun t ht x => hf.density_integrable (a+t) (tm t ht) x
    field_integrable := fun t ht x => hf.field_integrable (a+t) (tm t ht) x
    field_differentiable := fun t ht => hf.field_differentiable (a+t) (tm t ht)
    vlasov := ?_
    weighted_bound := ?_
    derivative_bound := ?_
    field_continuous := ?_
    field_derivative_continuous := ?_
    field_bounded := ?_ }
  · exact hf.c1.comp (by fun_prop : ContDiff ℝ 1 (fun q : ℝ × Phase => (a+q.1,q.2))).contDiffOn (fun q hq => tm q.1 hq)
  · intro t ht x p
    rw [timeeq t ht (x,p)]
    exact hf.vlasov (a+t) (tm t ht) x p
  · intro R hR
    obtain ⟨C,hC,hb⟩ := hf.weighted_bound (a+R) (sc R hR)
    refine ⟨C,hC,?_⟩
    intro t ht z
    have ht' : a+t ∈ Set.Icc 0 (a+R) := by constructor <;> linarith [ht.1,ht.2]
    simpa only [solutionWeight] using hb (a+t) ht' z
  · intro R hR
    obtain ⟨C,hC,hb⟩ := hf.derivative_bound (a+R) (sc R hR)
    refine ⟨C,hC,?_⟩
    intro t ht z
    exact hb (a+t) (by constructor <;> linarith [ht.1,ht.2]) z
  · intro R hR
    exact (hf.field_continuous (a+R) (sc R hR)).comp
      (by fun_prop : Continuous (fun q : ℝ × Space => (a+q.1,q.2))).continuousOn
      (fun q hq => by constructor <;> linarith [hq.1,hq.2])
  · intro R hR
    exact (hf.field_derivative_continuous (a+R) (sc R hR)).comp
      (by fun_prop : Continuous (fun q : ℝ × Space => (a+q.1,q.2))).continuousOn
      (fun q hq => by constructor <;> linarith [hq.1,hq.2])
  · intro R hR
    obtain ⟨C,hb⟩ := hf.field_bounded (a+R) (sc R hR)
    exact ⟨C,fun t ht x => hb (a+t) (by constructor <;> linarith [ht.1,ht.2]) x⟩


theorem continuous_slab_two_patches {V : Type*} [TopologicalSpace V]
    (a c T U R : ℝ) (ha : 0 ≤ a) (hac : a < c) (hcT : c < T)
    (hR : R ∈ Set.Ico 0 (a+U)) (hU : 0 < U)
    (P Q F : ℝ → Space → V)
    (hP : ContinuousOn (fun q : ℝ × Space => P q.1 q.2) (slab ((c+T)/2)))
    (hQ : ContinuousOn (fun q : ℝ × Space => Q q.1 q.2) (slab (max 0 (R-a))))
    (ho : ∀ t, 0 ≤ t → t ≤ c → ∀ᶠ r in 𝓝 t, ∀ x, F r x = P r x)
    (hn : ∀ t, c < t → ∀ᶠ r in 𝓝 t, ∀ x, F r x = Q (r-a) x) :
    ContinuousOn (fun q : ℝ × Space => F q.1 q.2) (slab R) := by
  intro q hq
  by_cases hqc : q.1 ≤ c
  · have hqP : q ∈ slab ((c+T)/2) := ⟨hq.1,by linarith⟩
    have hm : slab ((c+T)/2) ∈ 𝓝[slab R] q := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds (show q.1 < (c+T)/2 by linarith)))] with r hr hrT
      exact ⟨hr.1,hrT.le⟩
    apply ((hP q hqP).mono_of_mem_nhdsWithin hm).congr_of_eventuallyEq
    · have he := (continuous_fst.tendsto q).eventually (ho q.1 hq.1 hqc)
      filter_upwards [mem_nhdsWithin_of_mem_nhds he] with r hr
      exact hr r.2
    · exact (ho q.1 hq.1 hqc).self_of_nhds q.2
  · have hqc' : c < q.1 := lt_of_not_ge hqc
    have hqQ : (q.1-a,q.2) ∈ slab (max 0 (R-a)) := ⟨by linarith, (by linarith [hq.2] : q.1-a ≤ R-a).trans (le_max_right _ _)⟩
    have hcomp : ContinuousOn (fun q : ℝ × Space => Q (q.1-a) q.2)
        {q | q.1-a ∈ Set.Icc 0 (max 0 (R-a))} :=
      hQ.comp (by fun_prop : Continuous (fun q : ℝ × Space => (q.1-a,q.2))).continuousOn (fun q hq => hq)
    have hm : {q : ℝ × Space | q.1-a ∈ Set.Icc 0 (max 0 (R-a))} ∈ 𝓝[slab R] q := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (hac.trans hqc')))] with r hr har
      change a < r.1 at har
      exact ⟨by linarith, (by linarith [hr.2] : r.1-a ≤ R-a).trans (le_max_right _ _)⟩
    apply ((hcomp q hqQ).mono_of_mem_nhdsWithin hm).congr_of_eventuallyEq
    · have he := (continuous_fst.tendsto q).eventually (hn q.1 hqc')
      filter_upwards [mem_nhdsWithin_of_mem_nhds he] with r hr
      exact hr r.2
    · exact (hn q.1 hqc').self_of_nhds q.2

theorem rel_paste_open (W : Exponents) (f₀ : Phase → ℝ)
    (T a U c : ℝ) (f h : Distribution)
    (hf : LocalClassicalOpen W .relativistic f₀ T f)
    (hh : LocalClassicalOpen W .relativistic (f a) U h)
    (ha : 0 ≤ a) (hac : a < c) (hcT : c < T) (hcaU : c < a+U)
    (hag : ∀ t, a ≤ t → t < min T (a+U) → ∀ z, f t z = h (t-a) z) :
    LocalClassicalOpen W .relativistic f₀ (a+U)
      (fun t z => if t ≤ c then f t z else h (t-a) z) := by
  let F : Distribution := fun t z => if t ≤ c then f t z else h (t-a) z
  have hc0 : 0 < c := ha.trans_lt hac
  have hU : 0 < a+U := hc0.trans hcaU
  have feq (t : ℝ) (ht : t ≤ c) : F t = f t := by funext z; exact if_pos ht
  have heq (t : ℝ) (ht : c < t) : F t = h (t-a) := by funext z; exact if_neg (not_le.mpr ht)
  have eold (t : ℝ) (ht : t ≤ c) : electricField F t = electricField f t := by
    funext x
    unfold electricField density
    rw [feq t ht]
  have enew (t : ℝ) (ht : c < t) : electricField F t = electricField h (t-a) := by
    funext x
    unfold electricField density
    rw [heq t ht]
  have oldgerm (t : ℝ) (ht : 0 ≤ t) (htc : t ≤ c) :
      ∀ᶠ r in 𝓝 t, ∀ z, F r z = f r z := by
    have htT : t < T := htc.trans_lt hcT
    have htaU : t < a+U := htc.trans_lt hcaU
    by_cases hta : t ≤ a
    · filter_upwards [Iio_mem_nhds (hta.trans_lt hac)] with r hr z
      exact if_pos hr.le
    · have hat : a < t := lt_of_not_ge hta
      filter_upwards [Ioi_mem_nhds hat, Iio_mem_nhds htT, Iio_mem_nhds htaU] with r har hrT hraU z
      by_cases hrc : r ≤ c
      · exact if_pos hrc
      · rw [show F r z = h (r-a) z from if_neg hrc]
        exact (hag r har.le (lt_min hrT hraU) z).symm
  have newgerm (t : ℝ) (htc : c < t) :
      ∀ᶠ r in 𝓝 t, ∀ z, F r z = h (r-a) z := by
    filter_upwards [Ioi_mem_nhds htc] with r hr z
    exact if_neg (not_le.mpr hr)
  have tshift (t : ℝ) (htc : c < t) (htu : t < a+U) (z : Phase) :
    derivWithin (fun r => h (r-a) z) (Set.Ici 0) t =
      derivWithin (fun r => h r z) (Set.Ici 0) (t-a) := by
    have hta : 0 < t-a := by linarith
    have htu' : t-a < U := by linarith
    have hc1 : ContDiffOn ℝ 1 (fun r : ℝ => h r z) (Set.Ico 0 U) :=
      hh.c1.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun r hr => hr)
    have hd : DifferentiableAt ℝ (fun r : ℝ => h r z) (t-a) :=
      (hc1 (t-a) ⟨hta.le,htu'⟩).differentiableWithinAt (by norm_num) |>.differentiableAt
        (Ico_mem_nhds hta htu')
    have hD := hd.hasDerivAt
    have hcomp := hD.comp t ((hasDerivAt_id t).sub_const a)
    have ht0 : 0 ≤ t := by linarith
    have hcval := hcomp.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht0)
    have hdval := hD.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 (t-a) hta.le)
    simpa [Function.comp_def] using hcval.trans (by simpa using hdval.symm)
  have insideold (t : ℝ) (ht : 0 ≤ t) (htc : t ≤ c) : t ∈ Set.Ico 0 T := ⟨ht,htc.trans_lt hcT⟩
  have insidenew (t : ℝ) (htc : c < t) (htu : t < a+U) : t-a ∈ Set.Ico 0 U := by constructor <;> linarith
  change LocalClassicalOpen W .relativistic f₀ (a+U) F
  refine {
    positive_time := hU
    c1 := ?_
    nonneg := ?_
    initial := ?_
    density_integrable := ?_
    field_integrable := ?_
    field_differentiable := ?_
    vlasov := ?_
    weighted_bound := ?_
    derivative_bound := ?_
    field_continuous := ?_
    field_derivative_continuous := ?_
    field_bounded := ?_ }
  · intro q hq
    by_cases hqc : q.1 ≤ c
    · have hlocal := hf.c1 q (insideold q.1 hq.1 hqc)
      have hm : {r : ℝ × Phase | r.1 ∈ Set.Ico 0 T} ∈ 𝓝[{r | r.1 ∈ Set.Ico 0 (a+U)}] q := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (show {r : ℝ × Phase | r.1 < T} ∈ 𝓝 q from continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds (hqc.trans_lt hcT)))] with r hr hrT
        exact ⟨hr.1,hrT⟩
      apply (hlocal.mono_of_mem_nhdsWithin hm).congr_of_eventuallyEq
      · have hG := (continuous_fst.tendsto q).eventually (oldgerm q.1 hq.1 hqc)
        filter_upwards [mem_nhdsWithin_of_mem_nhds hG] with r hr
        exact hr r.2
      · exact congrFun (feq q.1 hqc) q.2
    · have hqc' : c < q.1 := lt_of_not_ge hqc
      have hlocal : ContDiffWithinAt ℝ 1 (fun r : ℝ × Phase => h (r.1-a) r.2)
          {r | r.1 ∈ Set.Ico 0 (a+U)} q := by
        have hn := hh.c1.comp (by fun_prop : ContDiff ℝ 1 (fun r : ℝ × Phase => (r.1-a,r.2))).contDiffOn
          (show Set.MapsTo (fun r : ℝ × Phase => (r.1-a,r.2)) {r | r.1-a ∈ Set.Ico 0 U} {r | r.1 ∈ Set.Ico 0 U} from fun r hr => hr)
        apply (hn q (insidenew q.1 hqc' hq.2)).mono_of_mem_nhdsWithin
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (show {r : ℝ × Phase | a < r.1} ∈ 𝓝 q from continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (hac.trans hqc')))] with r hr har
        exact ⟨sub_nonneg.mpr har.le, by linarith [hr.2]⟩
      apply hlocal.congr_of_eventuallyEq
      · have hG := (continuous_fst.tendsto q).eventually (newgerm q.1 hqc')
        filter_upwards [mem_nhdsWithin_of_mem_nhds hG] with r hr
        exact hr r.2
      · exact congrFun (heq q.1 hqc') q.2
  · intro t ht z
    by_cases htc : t ≤ c
    · rw [feq t htc]; exact hf.nonneg t (insideold t ht.1 htc) z
    · rw [heq t (lt_of_not_ge htc)]; exact hh.nonneg (t-a) (insidenew t (lt_of_not_ge htc) ht.2) z
  · intro z
    rw [feq 0 hc0.le]
    exact hf.initial z
  · intro t ht x
    by_cases htc : t ≤ c
    · change Integrable (fun p => F t (x,p))
      rw [feq t htc]; exact hf.density_integrable t (insideold t ht.1 htc) x
    · change Integrable (fun p => F t (x,p))
      rw [heq t (lt_of_not_ge htc)]; exact hh.density_integrable (t-a) (insidenew t (lt_of_not_ge htc) ht.2) x
  · intro t ht x
    by_cases htc : t ≤ c
    · simpa only [density,feq t htc] using hf.field_integrable t (insideold t ht.1 htc) x
    · simpa only [density,heq t (lt_of_not_ge htc)] using hh.field_integrable (t-a) (insidenew t (lt_of_not_ge htc) ht.2) x
  · intro t ht
    by_cases htc : t ≤ c
    · rw [eold t htc]; exact hf.field_differentiable t (insideold t ht.1 htc)
    · rw [enew t (lt_of_not_ge htc)]; exact hh.field_differentiable (t-a) (insidenew t (lt_of_not_ge htc) ht.2)
  · intro t ht x p
    by_cases htc : t ≤ c
    · have hg := (oldgerm t ht.1 htc).mono (fun r hr => hr ((x,p) : Phase))
      have hg' : (fun r => F r (x,p)) =ᶠ[𝓝[Set.Ici 0] t] (fun r => f r (x,p)) := hg.filter_mono nhdsWithin_le_nhds
      have hd := hg'.derivWithin_eq (congrFun (feq t htc) (x,p))
      rw [hd]
      simpa only [electricField,density,feq t htc] using hf.vlasov t (insideold t ht.1 htc) x p
    · have htc' := lt_of_not_ge htc
      have hg := (newgerm t htc').mono (fun r hr => hr ((x,p) : Phase))
      have hg' : (fun r => F r (x,p)) =ᶠ[𝓝[Set.Ici 0] t] (fun r => h (r-a) (x,p)) := hg.filter_mono nhdsWithin_le_nhds
      have hd := hg'.derivWithin_eq (congrFun (heq t htc') (x,p))
      rw [hd,tshift t htc' ht.2 (x,p)]
      simpa only [electricField,density,heq t htc'] using hh.vlasov (t-a) (insidenew t htc' ht.2) x p
  · intro R hR
    obtain ⟨B,hB,hbf⟩ := hf.weighted_bound c ⟨hc0.le,hcT⟩
    have hm : max 0 (R-a) ∈ Set.Ico 0 U := ⟨le_max_left _ _, max_lt hh.positive_time (by linarith [hR.2])⟩
    obtain ⟨D,hD,hbh⟩ := hh.weighted_bound (max 0 (R-a)) hm
    refine ⟨max B D, le_trans hB (le_max_left _ _), ?_⟩
    intro t ht z
    have hw : 0 ≤ spatialWeight W z.1 * momentumWeight W z.2 := by unfold spatialWeight momentumWeight gamma bracket; positivity
    by_cases htc : t ≤ c
    · rw [feq t htc]
      exact (hbf t ⟨ht.1,htc⟩ z).trans (by simpa [solutionWeight,mul_assoc] using mul_le_mul_of_nonneg_right (le_max_left B D) hw)
    · rw [heq t (lt_of_not_ge htc)]
      have hta : t-a ∈ Set.Icc 0 (max 0 (R-a)) := ⟨by linarith, (by linarith [ht.2] : t-a ≤ R-a).trans (le_max_right _ _)⟩
      exact (hbh (t-a) hta z).trans (by simpa [solutionWeight,mul_assoc] using mul_le_mul_of_nonneg_right (le_max_right B D) hw)
  · intro R hR
    obtain ⟨B,hB,hbf⟩ := hf.derivative_bound c ⟨hc0.le,hcT⟩
    have hm : max 0 (R-a) ∈ Set.Ico 0 U := ⟨le_max_left _ _, max_lt hh.positive_time (by linarith [hR.2])⟩
    obtain ⟨D,hD,hbh⟩ := hh.derivative_bound (max 0 (R-a)) hm
    refine ⟨max B D, le_trans hB (le_max_left _ _), ?_⟩
    intro t ht z
    by_cases htc : t ≤ c
    · rw [feq t htc]; exact (hbf t ⟨ht.1,htc⟩ z).trans (le_max_left _ _)
    · rw [heq t (lt_of_not_ge htc)]
      exact (hbh (t-a) ⟨by linarith, (by linarith [ht.2] : t-a ≤ R-a).trans (le_max_right _ _)⟩ z).trans (le_max_right _ _)
  · intro R hR
    apply continuous_slab_two_patches a c T U R ha hac hcT hR hh.positive_time
      (electricField f) (electricField h) (electricField F)
    · exact hf.field_continuous ((c+T)/2) ⟨by linarith,by linarith⟩
    · exact hh.field_continuous (max 0 (R-a)) ⟨le_max_left _ _,max_lt hh.positive_time (by linarith [hR.2])⟩
    · intro t ht htc
      filter_upwards [oldgerm t ht htc] with r hr x
      unfold electricField density
      simp only [funext hr]
    · intro t htc
      filter_upwards [newgerm t htc] with r hr x
      unfold electricField density
      simp only [funext hr]
  · intro R hR
    apply continuous_slab_two_patches a c T U R ha hac hcT hR hh.positive_time
      (spatialFieldDerivative f) (spatialFieldDerivative h) (spatialFieldDerivative F)
    · exact hf.field_derivative_continuous ((c+T)/2) ⟨by linarith,by linarith⟩
    · exact hh.field_derivative_continuous (max 0 (R-a)) ⟨le_max_left _ _,max_lt hh.positive_time (by linarith [hR.2])⟩
    · intro t ht htc
      filter_upwards [oldgerm t ht htc] with r hr x
      unfold spatialFieldDerivative electricField density
      simp only [funext hr]
    · intro t htc
      filter_upwards [newgerm t htc] with r hr x
      unfold spatialFieldDerivative electricField density
      simp only [funext hr]
  · intro R hR
    obtain ⟨B,hbf⟩ := hf.field_bounded c ⟨hc0.le,hcT⟩
    have hm : max 0 (R-a) ∈ Set.Ico 0 U := ⟨le_max_left _ _, max_lt hh.positive_time (by linarith [hR.2])⟩
    obtain ⟨D,hbh⟩ := hh.field_bounded (max 0 (R-a)) hm
    refine ⟨max B D,?_⟩
    intro t ht x
    by_cases htc : t ≤ c
    · have hb := hbf t ⟨ht.1,htc⟩ x
      change ‖electricField F t x‖ ≤ _ ∧ ‖fderiv ℝ (electricField F t) x‖ ≤ _
      rw [eold t htc]
      exact ⟨hb.1.trans (le_max_left _ _),hb.2.trans (le_max_left _ _)⟩
    · have hb := hbh (t-a) ⟨by linarith, (by linarith [ht.2] : t-a ≤ R-a).trans (le_max_right _ _)⟩ x
      change ‖electricField F t x‖ ≤ _ ∧ ‖fderiv ℝ (electricField F t) x‖ ≤ _
      rw [enew t (lt_of_not_ge htc)]
      exact ⟨hb.1.trans (le_max_right _ _),hb.2.trans (le_max_right _ _)⟩
theorem extend_using_value_time_of_local
    (W : Exponents)
    (hexists : ∀ B : ℝ, 0 ≤ B → ∃ δ : ℝ, 0 < δ ∧ ∀ g₀ : Phase → ℝ,
      InitialData W g₀ → (∀ z, |g₀ z| ≤ B*spatialWeight W z.1*momentumWeight W z.2) →
      ∃ g : Distribution, LocalClassicalOpen W .relativistic g₀ (2*δ) g)
    (hunique : ∀ (g₀ : Phase → ℝ), InitialData W g₀ → ∀ (S U : ℝ) (f g : Distribution),
      LocalClassicalOpen W .relativistic g₀ S f → LocalClassicalOpen W .relativistic g₀ U g →
      ∀ t ∈ Set.Ico 0 (min S U), ∀ z, f t z = g t z)
    (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution) (h₀ : InitialData W f₀)
    (hf : LocalClassicalOpen W .relativistic f₀ T f)
    (Z : HFM.Evolution.Characteristics .relativistic T f₀ f)
    (A : ℝ) (hA : 0 ≤ A)
    (hinc : ∀ S ∈ HFM.Evolution.times T,
      HFM.Evolution.energyIncrement Z S ≤ ENNReal.ofReal A) :
    ∃ T' : ℝ, T < T' ∧ ∃ g : Distribution,
      LocalClassicalOpen W .relativistic f₀ T' g ∧
      ∀ t ∈ HFM.Evolution.times T, ∀ z, g t z = f t z := by
  obtain ⟨B,hB,hrestart⟩ := restart_value_bound_of_increment W f₀ T f h₀ hf Z A hA hinc
  obtain ⟨δ,hδ,hlocal⟩ := hexists B hB
  let a : ℝ := max 0 (T-δ/2)
  have ha : 0 ≤ a := le_max_left _ _
  have haT : a < T := max_lt hf.positive_time (by linarith)
  have hgap : T-a ≤ δ/2 := by dsimp [a]; linarith [le_max_right 0 (T-δ/2)]
  have ha2 : T < a+2*δ := by linarith
  have ht : a ∈ HFM.Evolution.times T := ⟨ha,haT⟩
  obtain ⟨hinit,hvalue⟩ := hrestart a ht
  obtain ⟨h,hh⟩ := hlocal (f a) hinit hvalue
  have hshift := rel_time_shift W f₀ T a ha haT f hf
  have he := hunique (f a) hinit (T-a) (2*δ) (fun t z => f (a+t) z) h hshift hh
  let c : ℝ := (a+T)/2
  have hac : a < c := by dsimp [c]; linarith
  have hcT : c < T := by dsimp [c]; linarith
  have hca : c < a+2*δ := hcT.trans ha2
  have hag : ∀ t, a ≤ t → t < min T (a+2*δ) → ∀ z, f t z = h (t-a) z := by
    intro t hta htm z
    have hrel : t-a ∈ Set.Ico 0 (min (T-a) (2*δ)) := by
      constructor
      · linarith
      · exact lt_min (by linarith [lt_of_lt_of_le htm (min_le_left _ _)])
          (by linarith [lt_of_lt_of_le htm (min_le_right _ _)])
    simpa only [add_sub_cancel] using he (t-a) hrel z
  refine ⟨a+2*δ,ha2,(fun t z => if t ≤ c then f t z else h (t-a) z),
    rel_paste_open W f₀ T a (2*δ) c f h hf hh ha hac hcT hca hag,?_⟩
  intro t htime z
  by_cases htc : t ≤ c
  · exact if_pos htc
  · dsimp only
    rw [if_neg htc]
    exact (hag t (by linarith [lt_of_not_ge htc])
      (lt_min htime.2 (htime.2.trans ha2)) z).symm
end HFM.Revised

