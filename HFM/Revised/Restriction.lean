import HFM.Revised.Local
import HFM.Revised.Open

noncomputable section
namespace HFM.Revised

theorem closed_to_open (W : Exponents) (d : Dynamics) (f₀ : Phase → ℝ)
    (S : ℝ) (hS : 0 < S) (f : Distribution)
    (hf : LocalClassicalOn W d f₀ S f) : LocalClassicalOpen W d f₀ S f := by
  refine {
    positive_time := hS
    c1 := hf.c1.mono (fun q hq => ⟨hq.1,hq.2.le⟩)
    nonneg := fun t ht => hf.nonneg t ⟨ht.1,ht.2.le⟩
    initial := hf.initial
    density_integrable := fun t ht => hf.density_integrable t ⟨ht.1,ht.2.le⟩
    field_integrable := fun t ht => hf.field_integrable t ⟨ht.1,ht.2.le⟩
    field_differentiable := fun t ht => hf.field_differentiable t ⟨ht.1,ht.2.le⟩
    vlasov := fun t ht => hf.vlasov t ⟨ht.1,ht.2.le⟩
    weighted_bound := fun t ht => hf.weighted_bound t ⟨ht.1,ht.2.le⟩
    derivative_bound := fun t ht => hf.derivative_bound t ⟨ht.1,ht.2.le⟩
    field_continuous := fun t ht => hf.field_continuous t ⟨ht.1,ht.2.le⟩
    field_derivative_continuous := fun t ht => hf.field_derivative_continuous t ⟨ht.1,ht.2.le⟩
    field_bounded := fun t ht => hf.field_bounded t ⟨ht.1,ht.2.le⟩ }

theorem open_restrict_closed (W : Exponents) (d : Dynamics) (f₀ : Phase → ℝ)
    (S T : ℝ) (hS : 0 ≤ S) (hST : S < T) (f : Distribution)
    (hf : LocalClassicalOpen W d f₀ T f) : LocalClassicalOn W d f₀ S f := by
  have sub : {q : ℝ × Phase | q.1 ∈ Set.Icc 0 S} ⊆ {q | q.1 ∈ Set.Ico 0 T} :=
    fun q hq => ⟨hq.1,hq.2.trans_lt hST⟩
  have hs (t : ℝ) (ht : t ∈ Set.Icc 0 S) : t ∈ Set.Ico 0 T := ⟨ht.1,ht.2.trans_lt hST⟩
  refine {
    c1 := hf.c1.mono sub
    spatial_c1 := ?_
    time_differentiable := ?_
    nonneg := fun t ht => hf.nonneg t (hs t ht)
    initial := hf.initial
    density_integrable := fun t ht => hf.density_integrable t (hs t ht)
    field_integrable := fun t ht => hf.field_integrable t (hs t ht)
    field_differentiable := fun t ht => hf.field_differentiable t (hs t ht)
    vlasov := fun t ht => hf.vlasov t (hs t ht)
    weighted_bound := fun t ht => hf.weighted_bound t (hs t ht)
    derivative_bound := fun t ht => hf.derivative_bound t (hs t ht)
    field_continuous := fun t ht => hf.field_continuous t (hs t ht)
    field_derivative_continuous := fun t ht => hf.field_derivative_continuous t (hs t ht)
    field_bounded := fun t ht => hf.field_bounded t (hs t ht) }
  · intro t ht
    exact hf.c1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => hs t ht)
  · intro t ht x p
    have hc := hf.c1.comp (contDiff_id.prodMk (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => ((x,p) : Phase)))).contDiffOn
      (show Set.MapsTo (fun r : ℝ => (r, ((x,p) : Phase))) (Set.Ico 0 T) {q | q.1 ∈ Set.Ico 0 T} from fun r hr => hr)
    apply (hc t (hs t ht)).differentiableWithinAt (by norm_num) |>.mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hs t ht).2)] with r hr hrT
    exact ⟨hr,hrT⟩


end HFM.Revised
