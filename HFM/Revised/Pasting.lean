import HFM.Revised.Restriction
import HFM.Revised.Cover
import HFM.Revised.LocalUniqueness
noncomputable section
open Filter
open scoped Topology
namespace HFM.Revised

theorem open_shorten {W d f₀ T f} (hf : LocalClassicalOpen W d f₀ T f)
    (S : ℝ) (hS : 0 < S) (hST : S ≤ T) : LocalClassicalOpen W d f₀ S f := by
  exact {
    positive_time := hS
    c1 := hf.c1.mono (fun q hq => ⟨hq.1,hq.2.trans_le hST⟩)
    nonneg := fun t ht => hf.nonneg t ⟨ht.1,ht.2.trans_le hST⟩
    initial := hf.initial
    density_integrable := fun t ht => hf.density_integrable t ⟨ht.1,ht.2.trans_le hST⟩
    field_integrable := fun t ht => hf.field_integrable t ⟨ht.1,ht.2.trans_le hST⟩
    field_differentiable := fun t ht => hf.field_differentiable t ⟨ht.1,ht.2.trans_le hST⟩
    vlasov := fun t ht => hf.vlasov t ⟨ht.1,ht.2.trans_le hST⟩
    weighted_bound := fun t ht => hf.weighted_bound t ⟨ht.1,ht.2.trans_le hST⟩
    derivative_bound := fun t ht => hf.derivative_bound t ⟨ht.1,ht.2.trans_le hST⟩
    field_continuous := fun t ht => hf.field_continuous t ⟨ht.1,ht.2.trans_le hST⟩
    field_derivative_continuous := fun t ht => hf.field_derivative_continuous t ⟨ht.1,ht.2.trans_le hST⟩
    field_bounded := fun t ht => hf.field_bounded t ⟨ht.1,ht.2.trans_le hST⟩ }

theorem local_open_unique (W : Exponents) (d : Dynamics) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀) (S T : ℝ) (f g : Distribution)
    (hf : LocalClassicalOpen W d f₀ S f) (hg : LocalClassicalOpen W d f₀ T g) :
    ∀ t ∈ Set.Ico 0 (min S T), ∀ z, f t z = g t z := by
  have hm : 0 < min S T := lt_min hf.positive_time hg.positive_time
  intro t ht z
  exact (same_open_unique W d f₀ (min S T) f g
    (open_shorten hf _ hm (min_le_left _ _))
    (open_shorten hg _ hm (min_le_right _ _)) t ht z).symm

theorem local_closed_unique (W : Exponents) (d : Dynamics) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀) (S T : ℝ) (f g : Distribution)
    (hf : LocalClassicalOn W d f₀ S f) (hg : LocalClassicalOn W d f₀ T g) :
    ∀ t ∈ Set.Icc 0 (min S T), ∀ z, f t z = g t z := by
  intro t ht z
  by_cases hm : 0 < min S T
  · have he : Set.EqOn (fun r => f r z) (fun r => g r z) (Set.Ico 0 (min S T)) := by
      intro r hr
      exact local_open_unique W d f₀ h₀ S T f g
        (closed_to_open W d f₀ S (hm.trans_le (min_le_left _ _)) f hf)
        (closed_to_open W d f₀ T (hm.trans_le (min_le_right _ _)) g hg) r hr z
    have cf : ContinuousOn (fun r => f r z) (Set.Icc 0 (min S T)) :=
      hf.c1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun r hr => ⟨hr.1,hr.2.trans (min_le_left _ _)⟩)
    have cg : ContinuousOn (fun r => g r z) (Set.Icc 0 (min S T)) :=
      hg.c1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun r hr => ⟨hr.1,hr.2.trans (min_le_right _ _)⟩)
    exact he.of_subset_closure cf cg (fun r hr => ⟨hr.1,hr.2.le⟩)
      (by rw [closure_Ico hm.ne]) ht
  · have ht0 : t = 0 := by linarith [ht.1,ht.2]
    rw [ht0,hf.initial,hg.initial]

theorem global_open_restrict {W d f₀ f} (hf : GlobalClassical W d f₀ f)
    (S : ℝ) (hS : 0 < S) : LocalClassicalOpen W d f₀ S f := by
  exact {
    positive_time := hS
    c1 := hf.c1.mono (fun q hq => hq.1)
    nonneg := fun t ht => hf.nonneg t ht.1
    initial := hf.initial
    density_integrable := fun t ht => hf.density_integrable t ht.1
    field_integrable := fun t ht => hf.field_integrable t ht.1
    field_differentiable := fun t ht => hf.field_differentiable t ht.1
    vlasov := fun t ht => hf.vlasov t ht.1
    weighted_bound := fun t ht => hf.weighted_bound t ht.1
    derivative_bound := fun t ht => hf.derivative_bound t ht.1
    field_continuous := fun t ht => hf.field_continuous t ht.1
    field_derivative_continuous := fun t ht => hf.field_derivative_continuous t ht.1
    field_bounded := fun t ht => hf.field_bounded t ht.1 }

theorem global_of_open_solutions (W : Exponents) (d : Dynamics) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀)
    (hex : ∀ S : ℝ, 0 ≤ S → ∃ T : ℝ, S < T ∧
      ∃ f : Distribution, LocalClassicalOpen W d f₀ T f) :
    ∃ f : Distribution, GlobalClassical W d f₀ f ∧
      ∀ g : Distribution, GlobalClassical W d f₀ g →
        ∀ t, 0 ≤ t → ∀ z, g t z = f t z := by
  obtain ⟨f,hf⟩ := global_exists_of_open_solutions_and_overlap W d f₀ hex
    (fun S T f g hF hG => local_open_unique W d f₀ h₀ S T f g hF hG)
  refine ⟨f,hf,?_⟩
  intro g hg t ht z
  exact local_open_unique W d f₀ h₀ (t+1) (t+1) g f
    (global_open_restrict hg _ (by linarith)) (global_open_restrict hf _ (by linarith))
    t (by simp only [min_self]; exact ⟨ht,by linarith⟩) z

theorem global_of_closed_solutions (W : Exponents) (d : Dynamics) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀)
    (hex : ∀ S : ℝ, 0 ≤ S → ∃ f : Distribution, LocalClassicalOn W d f₀ S f) :
    ∃ f : Distribution, GlobalClassical W d f₀ f ∧
      ∀ g : Distribution, GlobalClassical W d f₀ g →
        ∀ t, 0 ≤ t → ∀ z, g t z = f t z := by
  apply global_of_open_solutions W d f₀ h₀
  intro S hS
  obtain ⟨f,hf⟩ := hex (S+1) (by linarith)
  exact ⟨S+1,by linarith,f,closed_to_open W d f₀ _ (by linarith) f hf⟩

end HFM.Revised
