import HFM.Revised.Open
import HFM.Framework.Main
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace HFM.Revised
def openLifespans (W : Exponents) (d : Dynamics) (f₀ : Phase → ℝ) : Set ℝ :=
  {T | ∃ f : Distribution, LocalClassicalOpen W d f₀ T f}

theorem finite_maximal_solution (W : Exponents) (d : Dynamics) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀)
    (hne : (openLifespans W d f₀).Nonempty)
    (hbdd : BddAbove (openLifespans W d f₀))
    (hunique : ∀ S T : ℝ, ∀ f g : Distribution,
      LocalClassicalOpen W d f₀ S f → LocalClassicalOpen W d f₀ T g →
      ∀ t ∈ Set.Ico 0 (min S T), ∀ z, f t z = g t z) :
    ∃ f : Distribution,
      LocalClassicalOpen W d f₀ (sSup (openLifespans W d f₀)) f ∧
      ∀ T ∈ openLifespans W d f₀, ∀ g : Distribution,
        LocalClassicalOpen W d f₀ T g →
        ∀ t ∈ Set.Ico 0 T, ∀ z, f t z = g t z := by
  classical
  let Q := {q : ℝ × Distribution // LocalClassicalOpen W d f₀ q.1 q.2}
  have hnonempty := hne
  obtain ⟨T₀,f,hf⟩ := hne
  let q₀ : Q := ⟨(T₀,f),hf⟩
  let U := sSup (openLifespans W d f₀)
  have hU : 0 < U := hf.positive_time.trans_le (le_csSup hbdd ⟨f,hf⟩)
  let covered (t : ℝ) := ∃ q : Q, t ∈ Evolution.times q.val.1
  let F : Distribution := fun t z => if ht : covered t then
    (Classical.choose ht).val.2 t z else 0
  have hagree (q : Q) (t : ℝ) (ht : t ∈ Evolution.times q.val.1) (z : Phase) :
      F t z = q.val.2 t z := by
    have hc : covered t := ⟨q, ht⟩
    dsimp only [F]
    rw [dif_pos hc]
    have hchosen := Classical.choose_spec hc
    apply hunique _ _ _ _ (Classical.choose hc).property q.property t _ z
    exact ⟨ht.1, lt_min hchosen.2 ht.2⟩
  have hslice (q : Q) (t : ℝ) (ht : t ∈ Evolution.times q.val.1) : F t = q.val.2 t :=
    funext (hagree q t ht)
  have hden (q : Q) (t : ℝ) (ht : t ∈ Evolution.times q.val.1) :
      density F t = density q.val.2 t := by
    funext x
    exact integral_congr_ae (Eventually.of_forall fun p => congrFun (hslice q t ht) (x,p))
  have hfield (q : Q) (t : ℝ) (ht : t ∈ Evolution.times q.val.1) :
      electricField F t = electricField q.val.2 t := by
    unfold electricField
    rw [hden q t ht]
  have hgrad (q : Q) (t : ℝ) (ht : t ∈ Evolution.times q.val.1) :
      spatialFieldDerivative F t = spatialFieldDerivative q.val.2 t := by
    unfold spatialFieldDerivative
    rw [hfield q t ht]
  have hlocal (U : ℝ) (hU : 0 < U)
      (hcover : ∀ t ∈ Evolution.times U, ∃ q : Q, t ∈ Evolution.times q.val.1) :
      LocalClassicalOpen W d f₀ U F := by
    refine ⟨hU, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr
      obtain ⟨q, hq⟩ := hcover r.1 hr
      have hn : {v : ℝ × Phase | v.1 ∈ Evolution.times q.val.1} ∈
          𝓝[{v : ℝ × Phase | v.1 ∈ Evolution.times U}] r := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds ((continuous_fst.tendsto r).eventually (eventually_lt_nhds hq.2))] with v hv hvq
        exact ⟨hv.1, hvq⟩
      apply ((q.property.c1 r hq).mono_of_mem_nhdsWithin hn).congr_of_eventuallyEq
      · filter_upwards [hn] with v hv
        exact hagree q v.1 hv v.2
      · exact hagree q r.1 hq r.2
    · intro t ht z
      obtain ⟨q, hq⟩ := hcover t ht
      rw [hagree q t hq]
      exact q.property.nonneg t hq z
    · intro z
      rw [hagree q₀ 0 ⟨le_rfl, hf.positive_time⟩]
      exact hf.initial z
    · intro t ht x
      obtain ⟨q, hq⟩ := hcover t ht
      rw [hslice q t hq]
      exact q.property.density_integrable t hq x
    · intro t ht x
      obtain ⟨q, hq⟩ := hcover t ht
      rw [hden q t hq]
      exact q.property.field_integrable t hq x
    · intro t ht
      obtain ⟨q, hq⟩ := hcover t ht
      rw [hfield q t hq]
      exact q.property.field_differentiable t hq
    · intro t ht x p
      obtain ⟨q, hq⟩ := hcover t ht
      have he : (fun r => F r (x,p)) =ᶠ[𝓝[Set.Ici 0] t]
          (fun r => q.val.2 r (x,p)) := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (eventually_lt_nhds hq.2)] with r hr hrq
        exact hagree q r ⟨hr, hrq⟩ (x,p)
      rw [he.derivWithin_eq (hagree q t hq (x,p)), hslice q t hq, hfield q t hq]
      exact q.property.vlasov t hq x p
    · intro R hR
      obtain ⟨q, hq⟩ := hcover R hR
      obtain ⟨C, hC, hb⟩ := q.property.weighted_bound R hq
      refine ⟨C, hC, ?_⟩
      intro t ht z
      rw [hslice q t ⟨ht.1, lt_of_le_of_lt ht.2 hq.2⟩]
      exact hb t ht z
    · intro R hR
      obtain ⟨q, hq⟩ := hcover R hR
      obtain ⟨C, hC, hb⟩ := q.property.derivative_bound R hq
      refine ⟨C, hC, ?_⟩
      intro t ht z
      rw [hslice q t ⟨ht.1, lt_of_le_of_lt ht.2 hq.2⟩]
      exact hb t ht z
    · intro R hR
      obtain ⟨q, hq⟩ := hcover R hR
      apply (q.property.field_continuous R hq).congr
      intro r hr
      exact congrFun (hfield q r.1 ⟨hr.1, lt_of_le_of_lt hr.2 hq.2⟩) r.2
    · intro R hR
      obtain ⟨q, hq⟩ := hcover R hR
      apply (q.property.field_derivative_continuous R hq).congr
      intro r hr
      exact congrFun (hgrad q r.1 ⟨hr.1, lt_of_le_of_lt hr.2 hq.2⟩) r.2
    · intro R hR
      obtain ⟨q, hq⟩ := hcover R hR
      obtain ⟨C, hb⟩ := q.property.field_bounded R hq
      refine ⟨C, ?_⟩
      intro t ht x
      rw [hfield q t ⟨ht.1, lt_of_le_of_lt ht.2 hq.2⟩,
        hgrad q t ⟨ht.1, lt_of_le_of_lt ht.2 hq.2⟩]
      exact hb t ht x
  have hcoverU (t : ℝ) (ht : t ∈ Evolution.times U) : ∃ q : Q, t ∈ Evolution.times q.val.1 := by
    obtain ⟨T,hT,hlt⟩ := exists_lt_of_lt_csSup hnonempty ht.2
    obtain ⟨g,hg⟩ := hT
    exact ⟨⟨(T,g),hg⟩,ht.1,hlt⟩
  refine ⟨F,hlocal U hU hcoverU,?_⟩
  intro T hT g hg t ht z
  exact hagree ⟨(T,g),hg⟩ t ht z

theorem open_lifespans_unbounded (W : Exponents) (d : Dynamics) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀)
    (hne : (openLifespans W d f₀).Nonempty)
    (hunique : ∀ S T : ℝ, ∀ f g : Distribution,
      LocalClassicalOpen W d f₀ S f → LocalClassicalOpen W d f₀ T g →
      ∀ t ∈ Set.Ico 0 (min S T), ∀ z, f t z = g t z)
    (hextend : ∀ T : ℝ, ∀ f : Distribution,
      LocalClassicalOpen W d f₀ T f →
      ∃ T' : ℝ, T < T' ∧ ∃ g : Distribution, LocalClassicalOpen W d f₀ T' g) :
    ∀ S : ℝ, ∃ T : ℝ, S < T ∧ ∃ f : Distribution, LocalClassicalOpen W d f₀ T f := by
  classical
  by_contra! hh
  obtain ⟨S,hS⟩ := hh
  have hbdd : BddAbove (openLifespans W d f₀) := by
    refine ⟨S,?_⟩
    intro T hT
    obtain ⟨f,hf⟩ := hT
    by_contra! hgt
    exact hS T hgt f hf
  obtain ⟨f,hf,hagree⟩ := finite_maximal_solution W d f₀ h₀ hne hbdd hunique
  obtain ⟨T,hT,g,hg⟩ := hextend _ f hf
  have hle : T ≤ sSup (openLifespans W d f₀) := le_csSup hbdd ⟨g,hg⟩
  exact (not_lt_of_ge hle) hT

theorem relativistic_arbitrary_horizons (W : Exponents) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀)
    (hlocal : ∃ T : ℝ, ∃ f : Distribution, LocalClassicalOpen W .relativistic f₀ T f)
    (hunique : ∀ S T : ℝ, ∀ f g : Distribution,
      LocalClassicalOpen W .relativistic f₀ S f →
      LocalClassicalOpen W .relativistic f₀ T g →
      ∀ t ∈ Set.Ico 0 (min S T), ∀ z, f t z = g t z)
    (hchar : ∀ T : ℝ, ∀ f : Distribution,
      LocalClassicalOpen W .relativistic f₀ T f →
      Nonempty (HFM.Evolution.Characteristics .relativistic T f₀ f))
    (henergy : ∀ T : ℝ, ∀ f : Distribution,
      LocalClassicalOpen W .relativistic f₀ T f →
      ∀ Z : HFM.Evolution.Characteristics .relativistic T f₀ f,
      ∃ A : ℝ, 0 ≤ A ∧ ∀ S ∈ HFM.Evolution.times T,
        HFM.Evolution.energyIncrement Z S ≤ ENNReal.ofReal A)
    (hextend : ∀ T : ℝ, ∀ f : Distribution,
      LocalClassicalOpen W .relativistic f₀ T f →
      ∀ Z : HFM.Evolution.Characteristics .relativistic T f₀ f,
      ∀ A : ℝ, 0 ≤ A →
      (∀ S ∈ HFM.Evolution.times T, HFM.Evolution.energyIncrement Z S ≤ ENNReal.ofReal A) →
      ∃ T' : ℝ, T < T' ∧ ∃ g : Distribution,
        LocalClassicalOpen W .relativistic f₀ T' g ∧
        ∀ t ∈ HFM.Evolution.times T, ∀ z, g t z = f t z) :
    ∀ S : ℝ, ∃ T : ℝ, S < T ∧ ∃ f : Distribution,
      LocalClassicalOpen W .relativistic f₀ T f := by
  obtain ⟨T,f,hf⟩ := hlocal
  apply open_lifespans_unbounded W .relativistic f₀ h₀ ⟨T,f,hf⟩ hunique
  intro T f hf
  obtain ⟨Z⟩ := hchar T f hf
  obtain ⟨A,hA,hinc⟩ := henergy T f hf Z
  obtain ⟨T',hT',g,hg,hagree⟩ := hextend T f hf Z A hA hinc
  exact ⟨T',hT',g,hg⟩

end HFM.Revised
