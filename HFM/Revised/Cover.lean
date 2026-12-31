import HFM.Revised.Open
import HFM.Framework.Main
noncomputable section
open Filter
open scoped Topology
namespace HFM.Revised
open HFM.Evolution
theorem revised_local_cover_global {W d f₀} (f : Distribution) (locals : ℕ → Distribution)
    (hlocals : ∀ n : ℕ, LocalClassicalOpen W d f₀ (n+2) (locals n))
    (hagree : ∀ (n : ℕ) (t : ℝ), t ∈ times (n+2) → ∀ z, f t z = locals n t z) :
    GlobalClassical W d f₀ f := by
  have eqslice : ∀ (n : ℕ) (t : ℝ), t ∈ times ((n : ℝ)+2) → f t = locals n t := by
    intro n t ht
    exact funext (hagree n t ht)
  have eqdensity : ∀ (n : ℕ) (t : ℝ), t ∈ times ((n : ℝ)+2) → density f t = density (locals n) t := by
    intro n t ht
    unfold density
    rw [eqslice n t ht]
  have eqfield : ∀ (n : ℕ) (t : ℝ), t ∈ times ((n : ℝ)+2) → electricField f t = electricField (locals n) t := by
    intro n t ht
    unfold electricField
    rw [eqdensity n t ht]
  have eqderiv : ∀ (n : ℕ) (t : ℝ), t ∈ times ((n : ℝ)+2) → spatialFieldDerivative f t = spatialFieldDerivative (locals n) t := by
    intro n t ht
    unfold spatialFieldDerivative
    rw [eqfield n t ht]
  have cover : ∀ t : ℝ, ∃ n : ℕ, t < (n : ℝ)+2 := by
    intro t
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact ⟨n, by linarith⟩
  have hpref : ∀ n : ℕ, ContDiffOn ℝ 1 (fun q : ℝ × Phase => f q.1 q.2)
      {q | q.1 ∈ times ((n : ℝ)+2)} := by
    intro n
    exact (hlocals n).c1.congr (fun q hq => hagree n q.1 hq q.2)
  refine {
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
    obtain ⟨n, hn⟩ := cover q.1
    apply (hpref n q ⟨hq, hn⟩).mono_of_mem_nhdsWithin
    have hopen : {r : ℝ × Phase | r.1 < (n : ℝ)+2} ∈ 𝓝 q :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds hn
    filter_upwards [mem_nhdsWithin_of_mem_nhds hopen, self_mem_nhdsWithin] with r hr hs
    exact ⟨hs, hr⟩
  · intro t ht z
    obtain ⟨n, hn⟩ := cover t
    rw [hagree n t ⟨ht, hn⟩ z]
    exact (hlocals n).nonneg t ⟨ht, hn⟩ z
  · intro z
    rw [hagree 0 0 (by constructor <;> norm_num [times]) z]
    exact (hlocals 0).initial z
  · intro t ht x
    obtain ⟨n, hn⟩ := cover t
    rw [eqslice n t ⟨ht, hn⟩]
    exact (hlocals n).density_integrable t ⟨ht, hn⟩ x
  · intro t ht x
    obtain ⟨n, hn⟩ := cover t
    rw [eqdensity n t ⟨ht, hn⟩]
    exact (hlocals n).field_integrable t ⟨ht, hn⟩ x
  · intro t ht
    obtain ⟨n, hn⟩ := cover t
    rw [eqfield n t ⟨ht, hn⟩]
    exact (hlocals n).field_differentiable t ⟨ht, hn⟩
  · intro t ht x p
    obtain ⟨n, hn⟩ := cover t
    have hevent : (fun r : ℝ => f r (x,p)) =ᶠ[𝓝[Set.Ici 0] t]
        (fun r => locals n r (x,p)) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hn), self_mem_nhdsWithin] with r hr hs
      exact hagree n r ⟨hs, hr⟩ (x,p)
    rw [hevent.derivWithin_eq (hagree n t ⟨ht, hn⟩ (x,p)), eqslice n t ⟨ht, hn⟩,
      eqfield n t ⟨ht, hn⟩]
    exact (hlocals n).vlasov t ⟨ht, hn⟩ x p
  · intro T hT
    obtain ⟨n, hn⟩ := cover T
    obtain ⟨C, hC, hb⟩ := (hlocals n).weighted_bound T ⟨hT, hn⟩
    refine ⟨C, hC, ?_⟩
    intro t ht z
    rw [eqslice n t ⟨ht.1, lt_of_le_of_lt ht.2 hn⟩]
    exact hb t ht z
  · intro T hT
    obtain ⟨n, hn⟩ := cover T
    obtain ⟨C, hC, hb⟩ := (hlocals n).derivative_bound T ⟨hT, hn⟩
    refine ⟨C, hC, ?_⟩
    intro t ht z
    rw [eqslice n t ⟨ht.1, lt_of_le_of_lt ht.2 hn⟩]
    exact hb t ht z
  · intro T hT
    obtain ⟨n, hn⟩ := cover T
    apply ((hlocals n).field_continuous T ⟨hT, hn⟩).congr
    intro q hq
    exact congrFun (eqfield n q.1 ⟨hq.1, lt_of_le_of_lt hq.2 hn⟩) q.2
  · intro T hT
    obtain ⟨n, hn⟩ := cover T
    apply ((hlocals n).field_derivative_continuous T ⟨hT, hn⟩).congr
    intro q hq
    exact congrFun (eqderiv n q.1 ⟨hq.1, lt_of_le_of_lt hq.2 hn⟩) q.2
  · intro T hT
    obtain ⟨n, hn⟩ := cover T
    obtain ⟨C, hb⟩ := (hlocals n).field_bounded T ⟨hT, hn⟩
    refine ⟨C, ?_⟩
    intro t ht x
    rw [eqfield n t ⟨ht.1, lt_of_le_of_lt ht.2 hn⟩, eqderiv n t ⟨ht.1, lt_of_le_of_lt ht.2 hn⟩]
    exact hb t ht x


theorem global_exists_of_open_solutions_and_overlap (W : Exponents) (d : Dynamics) (f₀ : Phase → ℝ)
    (hex : ∀ S : ℝ, 0 ≤ S → ∃ T : ℝ, S < T ∧ ∃ f : Distribution, LocalClassicalOpen W d f₀ T f)
    (hunique : ∀ S T f g, LocalClassicalOpen W d f₀ S f → LocalClassicalOpen W d f₀ T g →
      ∀ t ∈ Set.Ico 0 (min S T), ∀ z, f t z = g t z) :
    ∃ f : Distribution, GlobalClassical W d f₀ f := by
  classical
  have hn (n : ℕ) : ∃ f : Distribution, LocalClassicalOpen W d f₀ (n+2) f := by
    obtain ⟨T, hT, f, hf⟩ := hex (n+2) (by positivity)
    refine ⟨f, { hf with
                        positive_time := by positivity
                        c1 := hf.c1.mono (fun q hq => ⟨hq.1, hq.2.trans hT⟩)
                        nonneg := fun t ht => hf.nonneg t ⟨ht.1,ht.2.trans hT⟩
                        density_integrable := fun t ht => hf.density_integrable t ⟨ht.1,ht.2.trans hT⟩
                        field_integrable := fun t ht => hf.field_integrable t ⟨ht.1,ht.2.trans hT⟩
                        field_differentiable := fun t ht => hf.field_differentiable t ⟨ht.1,ht.2.trans hT⟩
                        vlasov := fun t ht => hf.vlasov t ⟨ht.1,ht.2.trans hT⟩
                        weighted_bound := fun t ht => hf.weighted_bound t ⟨ht.1,ht.2.trans hT⟩
                        derivative_bound := fun t ht => hf.derivative_bound t ⟨ht.1,ht.2.trans hT⟩
                        field_continuous := fun t ht => hf.field_continuous t ⟨ht.1,ht.2.trans hT⟩
                        field_derivative_continuous := fun t ht => hf.field_derivative_continuous t ⟨ht.1,ht.2.trans hT⟩
                        field_bounded := fun t ht => hf.field_bounded t ⟨ht.1,ht.2.trans hT⟩ }⟩
  choose fs hfs using hn
  refine ⟨HFM.MainChain.paste fs, revised_local_cover_global _ fs hfs ?_⟩
  intro n t ht z
  have hh : t < (HFM.MainChain.chosenHorizon t : ℝ) :=
    Classical.choose_spec (HFM.MainChain.integer_horizon_exists t)
  have he := hunique _ _ _ _ (hfs (HFM.MainChain.chosenHorizon t)) (hfs n) t
    (show t ∈ Set.Ico 0 (min ((HFM.MainChain.chosenHorizon t : ℝ)+2) ((n:ℝ)+2)) from
      ⟨ht.1, lt_min (by linarith) ht.2⟩) z
  simpa [HFM.MainChain.paste, ht.1] using he

end HFM.Revised
