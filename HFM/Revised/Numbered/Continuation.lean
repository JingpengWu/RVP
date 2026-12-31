import HFM.Revised.Main

noncomputable section
open Filter
open scoped ENNReal Topology
namespace HFM.Revised.Numbered
open Evolution

/-- Inextendibility is relative to the given solution on the whole half-open interval. -/
def MaximalAt (W : Exponents) (d : Dynamics) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution) :=
  ¬ ∃ U : ℝ, T < U ∧ ∃ g : Distribution, LocalClassicalOpen W d f₀ U g ∧
    ∀ t ∈ times T, ∀ z, g t z = f t z

/-- This implication uses the local restart argument alone, independently of global existence. -/
theorem energy_blowup (W : Exponents) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀) (hf : LocalClassicalOpen W .relativistic f₀ T f)
    (hmax : MaximalAt W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) :
    Tendsto (energyIncrement Z) (𝓝[<] T) (𝓝 ⊤) := by
  refine tendsto_order.mpr ⟨?_, fun b hb => (not_top_lt hb).elim⟩
  intro b hb
  have hu : ∃ t ∈ times T, b < energyIncrement Z t := by
    by_contra! h
    apply hmax
    exact extend_using_value_time W f₀ T f h₀ hf Z b.toReal ENNReal.toReal_nonneg
      (fun t ht => by rw [ENNReal.ofReal_toReal hb.ne]; exact h t ht)
  obtain ⟨t,ht,hb'⟩ := hu
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.2)] with r hr
  exact hb'.trans_le (Prop48Scratch.energyIncrement_mono_endpoint Z (le_of_lt hr))

/-- Maximal-lifespan alternative of Proposition 2.2. -/
theorem proposition_2_2 (W : Exponents) (f₀ : Phase → ℝ) (h₀ : InitialData W f₀) :
    (∃ f : Distribution, GlobalClassical W .relativistic f₀ f ∧
      ∀ T g, LocalClassicalOpen W .relativistic f₀ T g →
        ∀ t ∈ times T, ∀ z, g t z = f t z) ∨
    (∃ T f, LocalClassicalOpen W .relativistic f₀ T f ∧ MaximalAt W .relativistic f₀ T f ∧
      (∀ U g, LocalClassicalOpen W .relativistic f₀ U g →
        ∀ t ∈ times U, ∀ z, g t z = f t z) ∧
      ∀ Z : Characteristics .relativistic T f₀ f,
        Tendsto (energyIncrement Z) (𝓝[<] T) (𝓝 ⊤)) := by
  obtain ⟨B,hB,hbound⟩ := h₀.2.2.1
  obtain ⟨δ,_,hlocal⟩ := local_exists_value_time W B hB
  have hne : (openLifespans W .relativistic f₀).Nonempty := ⟨2*δ,hlocal f₀ h₀ hbound⟩
  by_cases hb : BddAbove (openLifespans W .relativistic f₀)
  · right
    obtain ⟨f,hf,hu⟩ := finite_maximal_solution W .relativistic f₀ h₀ hne hb
      (local_open_unique W .relativistic f₀ h₀)
    have hm : MaximalAt W .relativistic f₀ (sSup (openLifespans W .relativistic f₀)) f := by
      rintro ⟨U,hU,g,hg,_⟩
      exact hU.not_ge (le_csSup hb ⟨g,hg⟩)
    exact ⟨_,f,hf,hm,fun U g hg t ht z => (hu U ⟨g,hg⟩ g hg t ht z).symm,
      energy_blowup W f₀ _ f h₀ hf hm⟩
  · left
    obtain ⟨f,hf,_⟩ := global_of_open_solutions W .relativistic f₀ h₀
      (fun S _ => by
        obtain ⟨U,hU,hSU⟩ := not_bddAbove_iff.mp hb S
        exact ⟨U,hSU,hU⟩)
    exact ⟨f,hf,fun T g hg => same_open_unique W _ f₀ T f g (global_open_restrict hf T hg.positive_time) hg⟩

/-- Lemma 6.6 holds even without the auxiliary bound on the spatial truncations.
The finite-horizon construction uses an independently controlled approximating family. -/
theorem lemma_6_6 (W : Exponents) (f₀ : Phase → ℝ) (h₀ : InitialData W f₀)
    (T : ℝ) (hT : 0 < T) :
    ∃ f : Distribution, LocalClassicalOn W .nonrelativistic f₀ T f := by
  obtain ⟨χ⟩ := MainChain.cutoff_exists
  exact nr_finite_horizon_exists W χ f₀ h₀ T hT.le
end HFM.Revised.Numbered
