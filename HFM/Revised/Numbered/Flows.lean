import HFM.Revised.Numbered.Nonrelativistic
import HFM.Revised.Numbered.Uniform
import HFM.Revised.Characteristics

noncomputable section
open MeasureTheory
namespace HFM.Revised.Numbered
open Evolution Evolution.Remaining

/-- A solution given only on the closed interval has a flow of the kind
used in (6.7). Compare with the finite-horizon construction by uniqueness. -/
theorem closedFlow_exists (W : Exponents) (f₀ : Phase → ℝ) (h₀ : InitialData W f₀)
    (T : ℝ) (hT : 0 < T) (f : Distribution) (hf : LocalClassicalOn W .nonrelativistic f₀ T f) :
    Nonempty (ClosedFlow T f₀ f) := by
  obtain ⟨g,hg⟩ := lemma_6_6 W f₀ h₀ (T+2) (by linarith)
  have he (t) (ht : t ∈ Set.Icc 0 T) : f t = g t :=
    funext (local_closed_unique W _ f₀ h₀ T (T+2) f g hf hg t
      (by rw [min_eq_left (by linarith : T ≤ T+2)]; exact ht))
  obtain ⟨Z,_⟩ := open_classical_characteristics W .nonrelativistic f₀ g (T+2)
    (closed_to_open W _ f₀ _ (by linarith) _ hg) (T+1) (by linarith) (by linarith)
  have hsub (t) (ht : t ∈ Set.Icc 0 T) : t ∈ times (T+1) :=
    ⟨ht.1,ht.2.trans_lt (by linarith)⟩
  have hop (t) (ht : t ∈ times T) := hsub t ⟨ht.1,ht.2.le⟩
  have htr (t) (ht : t ∈ Set.Icc 0 T) (z : Phase) : f t (Z.flow t z) = f₀ z := by
    rw [he t ht]
    exact Z.transport t (hsub t ht) z
  let Y : Characteristics .nonrelativistic T f₀ f := {
    flow := Z.flow
    initial := Z.initial
    preserve := fun t ht => Z.preserve t (hop t ht)
    position := fun t ht => Z.position t (hop t ht)
    momentum := fun t ht z => by
      have he' : electricField f t = electricField g t := by
        unfold electricField density
        rw [he t ⟨ht.1,ht.2.le⟩]
      rw [he']
      exact Z.momentum t (hop t ht) z
    transport := fun t ht => htr t ⟨ht.1,ht.2.le⟩ }
  exact ⟨⟨Y,fun t ht => Z.preserve t (hsub t ht),htr,fun z t ht =>
    (Z.momentum t (hsub t ht) z).continuousWithinAt.mono Set.Icc_subset_Ici_self⟩⟩

/-- The family quantified over in 6.5 exists for every single spatial cutoff. -/
theorem spatial_truncations_exist (W : Exponents) (χ : Cutoff) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀) (T : ℝ) (hT : 0 < T) (N : ℝ) (hN : 1 ≤ N) :
    ∃ f, GlobalClassical W .nonrelativistic (truncatedData χ f₀ N) f ∧
      Nonempty (Characteristics .nonrelativistic (T+1) (truncatedData χ f₀ N) f) := by
  obtain ⟨f,hf,_⟩ := proposition_6_2 W _ (spatial_cutoff_initial W χ f₀ h₀ N hN)
  obtain ⟨Z,_⟩ := HFM.Revised.classical_characteristics W _ _ f hf (T+1) (by linarith)
  exact ⟨f,hf,⟨Z⟩⟩

end HFM.Revised.Numbered
