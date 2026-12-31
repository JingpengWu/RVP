import V3Local.SlabCompact
import V3Local.ExactCutoffs
import HFM.Revised.RelGlobal
import HFM.Revised.Numbered.Continuation

/-!
# Proposition 2.2 and the relativistic conclusion, via local approximants

The data are exactly the product cutoffs on p. 8. Existence initially
uses only the local strong-data theory. We can work with the original
Coulomb kernel rather than mollifying it. All compact solutions reach
a common time by a first crossing argument and local continuation.
This adapts HFM/Revised/ShortTime, ValueTime, RelGlobal, Numbered/Continuation.
-/
noncomputable section
open MeasureTheory Set Filter
open HFM.Evolution HFM.Evolution.CrossingScalar
open scoped Topology ENNReal
namespace HFM.Revised.V3Local
set_option maxHeartbeats 1500000

theorem local_increment (W : Exponents) (B : ℝ) (hB : 0 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (g₀ : Phase → ℝ) (f : Distribution),
      HFM.InitialData W.legacy g₀ →
      (∀ z, |g₀ z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
      ∀ T, LocalClassical W.legacy .relativistic g₀ T f →
      ∀ Z : Characteristics .relativistic T g₀ f, ∀ r ∈ times T, r ≤ δ →
        energyIncrement Z r ≤ ENNReal.ofReal 1 := by
  obtain ⟨C,hC,hfield⟩ := rel_field_unit W B hB
  let δ := min 1 (1/(2*(C+1)))
  have hd : 0 < δ := lt_min (by norm_num) (by positivity)
  have hd1 : δ ≤ 1 := min_le_left _ _
  have htime : C*δ < 1 := by
    have hh := min_le_right (1:ℝ) (1/(2*(C+1)))
    have hp : 0 < 2*(C+1) := by positivity
    have hm := (le_div_iff₀ hp).mp hh
    dsimp [δ]
    nlinarith [mul_nonneg hd.le hC]
  refine ⟨δ,hd,?_⟩
  intro g₀ f h₀ hval T hf Z r hr hrd
  obtain ⟨A,hAc,hA0,hA⟩ := energy_real_control hf Z r hr.1 hr.2
  by_cases hr0 : r = 0
  · rw [← (hA r ⟨hr.1,le_rfl⟩).2,hr0,hA0]
    simp
  have hrp := lt_of_le_of_ne hr.1 (Ne.symm hr0)
  have hd1' := hrd.trans hd1
  have htime' := (mul_le_mul_of_nonneg_left hrd hC).trans_lt htime
  have hboot : ∀ s ∈ Icc 0 r, (∀ u ∈ Icc 0 s,A u ≤ 1) → A s ≤ C*s := by
    intro s hs hprev
    have hinc : IncrementBound Z s 1 := by
      change energyIncrement Z s ≤ ENNReal.ofReal 1
      rw [← (hA s hs).2]
      exact ENNReal.ofReal_le_ofReal (hprev s ⟨hs.1,le_rfl⟩)
    have hfb := hfield s hs.1 (hs.2.trans hd1') g₀ T f h₀
      (hs.2.trans_lt hr.2) hval hf Z hinc
    let e : Phase → ℝ → ℝ := fun z t => gamma (Z.flow t z).2-gamma z.2
    have hgamma (p : Space) : 1 ≤ gamma p := by
      dsimp [gamma,bracket]
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith [sq_nonneg ‖p‖]
    have hgp (p : Space) : 0 < gamma p := by linarith [hgamma p]
    have hpn (p : Space) : ‖p‖ ≤ gamma p := by
      dsimp [gamma,bracket]
      rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
      nlinarith
    let v : Phase → ℝ → ℝ := fun z t =>
      (2 * inner ℝ (Z.flow t z).2 (electricField f t (Z.flow t z).1)) /
        (2 * gamma (Z.flow t z).2)
    have hder (z : Phase) (t : ℝ) (ht : t ∈ times T) :
        HasDerivWithinAt (e z) (v z t) (Set.Ici 0) t := by
      have hh := (((Z.momentum t ht z).norm_sq).const_add 1).sqrt
        (by positivity : 1 + ‖(Z.flow t z).2‖^2 ≠ 0)
      exact hh.sub_const (gamma z.2)
    have hbound (z : Phase) (t : ℝ) (ht : t ∈ Icc 0 s) : |v z t| ≤ C := by
      have he := (hfb t ht (Z.flow t z).1).2.2
      have hi := abs_real_inner_le_norm (Z.flow t z).2 (electricField f t (Z.flow t z).1)
      dsimp [v]
      rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
        abs_of_pos (mul_pos (by norm_num) (hgp _))]
      apply (div_le_iff₀ (mul_pos (by norm_num) (hgp _))).mpr
      nlinarith [hpn (Z.flow t z).2,norm_nonneg (Z.flow t z).2,
        norm_nonneg (electricField f t (Z.flow t z).1)]
    have he (z : Phase) (t : ℝ) (ht : t ∈ Icc 0 s) :
        gamma (Z.flow t z).2-gamma z.2 ≤ C*s := by
      have hh := norm_image_sub_le_of_norm_deriv_le_segment'
        (fun u hu => (hder z u ⟨hu.1,by linarith [hu.2,ht.2,hs.2,hr.2]⟩).mono
          (fun _ hv => hv.1))
        (fun u hu => by simpa only [Real.norm_eq_abs] using hbound z u ⟨hu.1,hu.2.le.trans ht.2⟩)
        t ⟨ht.1,le_rfl⟩
      have hinit : e z 0=0 := by simp [e,Z.initial]
      rw [hinit,sub_zero,Real.norm_eq_abs] at hh
      exact (le_abs_self _).trans (hh.trans (by nlinarith [mul_nonneg hC (sub_nonneg.mpr ht.2)]))
    have hE : energyIncrement Z s ≤ ENNReal.ofReal (C*s) := by
      apply iSup_le
      intro z
      apply iSup_le
      intro t
      exact ENNReal.ofReal_le_ofReal (he z t t.property)
    rw [← (hA s hs).2] at hE
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC hs.1)).mp hE
  have hall := short_bootstrap A r C hrp hC htime' hAc hA0 hboot
  rw [← (hA r ⟨hr.1,le_rfl⟩).2]
  exact ENNReal.ofReal_le_ofReal (hall r ⟨hr.1,le_rfl⟩)

/-- A single time depending on the value bound suffices. In particular,
the time does not shrink when the weighted derivative of a compact
approximation is large. The derivative estimate itself may depend on D. -/
theorem local_compact (W : Exponents) (B : ℝ) (hB : 0 ≤ B) :
    ∃ R : ℝ, 0 < R ∧ ∀ χ : Cutoff, ∀ D : ℝ, 0 ≤ D →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, InitialData W a →
      (∀ z, |a z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
      (∀ z, ‖fderiv ℝ a z‖ ≤ D) →
      ∃ u : ℕ → Distribution,
        (∀ n, LocalClassicalOn W .relativistic (cutoffData χ a n) R (u n)) ∧
        (∀ n t, t ∈ Icc 0 R → ∀ z, |u n t z| ≤ C * solutionWeight W .relativistic t z ∧
          ‖fderiv ℝ (u n t) z‖ ≤ C) ∧
        (∀ n t, t ∈ Icc 0 R → ∀ x, ‖electricField (u n) t x‖ ≤ C ∧
          ‖spatialFieldDerivative (u n) t x‖ ≤ C) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Distribution,
          LocalClassicalOn W .relativistic a R g ∧
          Limits .relativistic R (fun n => cutoffData χ a (φ n)) (fun n => u (φ n)) a g := by
  obtain ⟨R,hR,hi⟩ := local_increment W B hB
  refine ⟨R,hR,?_⟩
  intro χ D hD
  obtain ⟨G,hG,hcut⟩ := exact_initial_cutoffs W χ B D hB hD
  obtain ⟨C,hC,hslab⟩ := uniform_slab_apriori W .relativistic R B G 1 hR.le hB hG (by norm_num)
  refine ⟨C,hC,?_⟩
  intro a ha hv hd
  obtain ⟨h0,hbounds,hagree,_⟩ := hcut a ha hv hd
  let A := fun n => (segment_exists W .relativistic _ (h0 n) R hR).some
  have inc (n : ℕ) := hi _ (A n).f (h0 n) (fun z => (hbounds n z).1)
    (A n).T (A n).local_sol (A n).Z
  have ht (n : ℕ) : R < (A n).T :=
    (A n).past R 1 le_rfl (inc n)
  have hs (n : ℕ) := hslab _ (A n).T (A n).f (h0 n) (ht n)
    (fun z => (hbounds n z).1) (fun z => (hbounds n z).2) (A n).local_sol (A n).Z
    (inc n R ⟨hR.le,ht n⟩ le_rfl)
  have hclosed (n : ℕ) := restrict_inside W .relativistic _ _ R C hR.le (ht n)
    hC _ (A n).local_sol (hs n).1
  obtain ⟨φ,hφ,g,hg,hlim,_⟩ := compact_limit W .relativistic a ha R hR
    (cutoffData χ a) hagree (fun n => (A n).f) hclosed C hC
    (fun n t h z => ((hs n).1 t h z).1) (fun n t h z => ((hs n).1 t h z).2)
    (fun n => (hs n).2.1)
  exact ⟨_,hclosed,fun n => (hs n).1,fun n => (hs n).2.1,φ,hφ,g,hg,hlim⟩

theorem local_exists_value_time (W : Exponents) (B : ℝ) (hB : 0 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g₀ : Phase → ℝ,
      InitialData W g₀ →
      (∀ z, |g₀ z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
      ∃ g : Distribution, LocalClassicalOpen W .relativistic g₀ (2 * δ) g := by
  obtain ⟨R,hR,hex⟩ := local_compact W B hB
  refine ⟨R/2,by positivity,?_⟩
  intro a ha hv
  obtain ⟨D,hD,hd⟩ := ha.2.2.2
  obtain ⟨χ⟩ := MainChain.cutoff_exists
  obtain ⟨_,_,he⟩ := hex χ D hD
  obtain ⟨_,_,_,_,_,_,g,hg,_⟩ := he a ha hv hd
  rw [show 2*(R/2) = R by ring]
  exact ⟨g,closed_to_open W _ a R hR g hg⟩

theorem extend_using_value_time
    (W : Exponents) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀)
    (hf : LocalClassicalOpen W .relativistic f₀ T f)
    (Z : HFM.Evolution.Characteristics .relativistic T f₀ f)
    (A : ℝ) (hA : 0 ≤ A)
    (hinc : ∀ S ∈ HFM.Evolution.times T,
      HFM.Evolution.energyIncrement Z S ≤ ENNReal.ofReal A) :
    ∃ T' : ℝ, T < T' ∧ ∃ g : Distribution,
      LocalClassicalOpen W .relativistic f₀ T' g ∧
      ∀ t ∈ HFM.Evolution.times T, ∀ z, g t z = f t z := by
  exact extend_using_value_time_of_local W (local_exists_value_time W)
    (fun g₀ h₀ S U f g hf hg => local_open_unique W .relativistic g₀ h₀ S U f g hf hg)
    f₀ T f h₀ hf Z A hA hinc

theorem rel_unbounded_open_lifespan (W : Exponents) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀) :
    ∀ S : ℝ, 0 ≤ S → ∃ T : ℝ, S < T ∧
      ∃ f : Distribution, LocalClassicalOpen W .relativistic f₀ T f := by
  obtain ⟨B,hB,hbound⟩ := h₀.2.2.1
  obtain ⟨δ,hδ,hlocal⟩ := V3Local.local_exists_value_time W B hB
  obtain ⟨f,hf⟩ := hlocal f₀ h₀ hbound
  have hh := relativistic_arbitrary_horizons W f₀ h₀ ⟨2*δ,f,hf⟩
    (fun S T f g hf hg => local_open_unique W .relativistic f₀ h₀ S T f g hf hg)
    (fun T f hf => ⟨(HFM.Revised.OpenFlow.classical_characteristics W .relativistic f₀ T f hf).choose⟩)
    (fun T f hf Z => relativistic_increment_bounded W f₀ T f h₀ hf Z)
    (fun T f hf Z A hA hinc => V3Local.extend_using_value_time W f₀ T f h₀ hf Z A hA hinc)
  exact fun S _ => hh S

theorem energy_blowup (W : Exponents) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀) (hf : LocalClassicalOpen W .relativistic f₀ T f)
    (hmax : Numbered.MaximalAt W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) :
    Tendsto (energyIncrement Z) (𝓝[<] T) (𝓝 ⊤) := by
  refine tendsto_order.mpr ⟨?_, fun b hb => (not_top_lt hb).elim⟩
  intro b hb
  have hu : ∃ t ∈ times T, b < energyIncrement Z t := by
    by_contra! h
    apply hmax
    exact V3Local.extend_using_value_time W f₀ T f h₀ hf Z b.toReal ENNReal.toReal_nonneg
      (fun t ht => by rw [ENNReal.ofReal_toReal hb.ne]; exact h t ht)
  obtain ⟨t,ht,hb'⟩ := hu
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.2)] with r hr
  exact hb'.trans_le (Prop48Scratch.energyIncrement_mono_endpoint Z (le_of_lt hr))

/-- Maximal-lifespan alternative of Proposition 2.2. -/
theorem proposition_2_2 (W : Exponents) (f₀ : Phase → ℝ) (h₀ : InitialData W f₀) :
    (∃ f : Distribution, GlobalClassical W .relativistic f₀ f ∧
      ∀ T g, LocalClassicalOpen W .relativistic f₀ T g →
        ∀ t ∈ times T, ∀ z, g t z = f t z) ∨
    (∃ T f, LocalClassicalOpen W .relativistic f₀ T f ∧ Numbered.MaximalAt W .relativistic f₀ T f ∧
      (∀ U g, LocalClassicalOpen W .relativistic f₀ U g →
        ∀ t ∈ times U, ∀ z, g t z = f t z) ∧
      ∀ Z : Characteristics .relativistic T f₀ f,
        Tendsto (energyIncrement Z) (𝓝[<] T) (𝓝 ⊤)) := by
  obtain ⟨B,hB,hbound⟩ := h₀.2.2.1
  obtain ⟨δ,_,hlocal⟩ := V3Local.local_exists_value_time W B hB
  have hne : (openLifespans W .relativistic f₀).Nonempty := ⟨2*δ,hlocal f₀ h₀ hbound⟩
  by_cases hb : BddAbove (openLifespans W .relativistic f₀)
  · right
    obtain ⟨f,hf,hu⟩ := finite_maximal_solution W .relativistic f₀ h₀ hne hb
      (local_open_unique W .relativistic f₀ h₀)
    have hm : Numbered.MaximalAt W .relativistic f₀ (sSup (openLifespans W .relativistic f₀)) f := by
      rintro ⟨U,hU,g,hg,_⟩
      exact hU.not_ge (le_csSup hb ⟨g,hg⟩)
    exact ⟨_,f,hf,hm,fun U g hg t ht z => (hu U ⟨g,hg⟩ g hg t ht z).symm,
      V3Local.energy_blowup W f₀ _ f h₀ hf hm⟩
  · left
    obtain ⟨f,hf,_⟩ := global_of_open_solutions W .relativistic f₀ h₀
      (fun S _ => by
        obtain ⟨U,hU,hSU⟩ := not_bddAbove_iff.mp hb S
        exact ⟨U,hSU,hU⟩)
    exact ⟨f,hf,fun T g hg => same_open_unique W _ f₀ T f g (global_open_restrict hf T hg.positive_time) hg⟩



#print axioms local_compact
#print axioms proposition_2_2
#print axioms rel_unbounded_open_lifespan
end HFM.Revised.V3Local
