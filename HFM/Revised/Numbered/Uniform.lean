import HFM.Revised.NRGlobal
import HFM.Revised.Numbered.Continuation
noncomputable section
open Filter
open scoped ENNReal Topology
namespace HFM.Revised.Numbered
open Evolution Evolution.Remaining

/-- (6.6). The constant is chosen before the datum, the solution or its lifetime.
The global control of the approximants removes the need to assume a separate Q bound. -/
theorem proposition_6_2_bounds (W : Exponents) (B D S : ℝ)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f₀, InitialData W f₀ →
      (∀ z, |f₀ z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
      (∀ z, ‖fderiv ℝ f₀ z‖ ≤ D) →
      ∀ T, S < T → ∀ u, LocalClassicalOpen W .nonrelativistic f₀ T u →
        (∀ t ∈ Set.Icc 0 S, ∀ z, |u t z| ≤ C * solutionWeight W .nonrelativistic t z ∧
          ‖fderiv ℝ (u t) z‖ ≤ C) ∧
        (∀ t ∈ Set.Icc 0 S, ∀ x, ‖electricField u t x‖ ≤ C ∧
          ‖spatialFieldDerivative u t x‖ ≤ C) := by
  classical
  obtain ⟨χ⟩ := MainChain.cutoff_exists
  obtain ⟨G,hG,hfam⟩ := approximateInitialData_family W χ B D hB hD
  obtain ⟨R,Q,hR,hQ,hbound⟩ :=
    Evolution.Remaining.NRAssembly.Active64.lemma_6_4_candidate_value W.legacy χ B hB (S+1) (by linarith)
  obtain ⟨C,hC,hslab⟩ := uniform_slab_apriori W .nonrelativistic (S+1) B G Q
    (by linarith) hB hG hQ
  refine ⟨C,hC,?_⟩
  intro f₀ h₀ hval hder T hST u hu
  obtain ⟨A,hbounds⟩ := hfam f₀ h₀ hval hder
  have hbase (n : ℕ) : HFM.InitialData W.legacy (fun z => f₀ z * A.phase.cutoff n z) :=
    cutoff_initialData_legacy W f₀ (A.phase.cutoff n) h₀ (A.phase.smooth n)
      (A.phase.compact n) (A.phase.nonneg n) (A.phase.le_one n)
  have hvalue (n : ℕ) (z : Phase) :
      |f₀ z * A.phase.cutoff n z| ≤ B * HFM.spatialWeight W.legacy z.1 *
          HFM.momentumWeight W.legacy z.2 := by
    have hh : |f₀ z * A.phase.cutoff n z| ≤ |f₀ z| := by
      rw [abs_mul,abs_of_nonneg (A.phase.nonneg n z)]
      exact mul_le_of_le_one_right (abs_nonneg _) (A.phase.le_one n z)
    simpa [HFM.spatialWeight,HFM.momentumWeight,Exponents.legacy,spatialWeight,momentumWeight] using hh.trans (hval z)
  have hex (n : ℕ) := HFM.theorem_1_1 W.legacy .nonrelativistic _ (A.legacy n)
  choose f hf using fun n => Exists.imp (fun _ h => h.1) (hex n)
  have hZ : ∀ n, ∃ Z : Characteristics .nonrelativistic (S+1+1)
      (doubleCutoffData χ A.phase f₀ n) (f n), momentumIncrement Z (S+1) ≤ ENNReal.ofReal Q := by
    intro n
    have hl := HFM.MainChain.global_restrict (hf n) (S+1+1) (by linarith)
    obtain ⟨Z,_⟩ := HFM.Evolution.classical_characteristics W.legacy .nonrelativistic _ (S+1+1) (f n) (A.legacy n) hl
    refine ⟨Z,?_⟩
    have hb := (hbound _ (hbase n) (hvalue n)).2 ((n:ℝ)+1) (by have := Nat.cast_nonneg (α := ℝ) n; linarith) (S+1+1)
      (by linarith) (f n) hl Z
    exact hb.2.2
  have hs (n : ℕ) := HFM.MainChain.global_restrict (hf n) (S+1+1) (by linarith)
  let hz (n : ℕ) := (hZ n).choose
  have hinc (n : ℕ) : IncrementBound (hz n) (S+1) Q := by simpa [IncrementBound,hz] using (hZ n).choose_spec
  have hd (n : ℕ) := hslab _ (S+1+1) (f n) (A.legacy n) (by linarith)
    (fun z => (hbounds n z).1) (fun z => (hbounds n z).2) (hs n) (hz n) (hinc n)
  obtain ⟨g,hg,hg₁,hg₂⟩ := limit_of_uniform_approximants_with_bounds W .nonrelativistic χ
    f₀ h₀ A S (S+1) hS (by linarith) f hf C hC
    (fun n t ht z => (hd n).1 t ht z |>.1)
    (fun n t ht z => (hd n).1 t ht z |>.2)
    (fun n t ht x => (hd n).2.1 t ht x)
  have heq (t : ℝ) (ht : t ∈ Set.Icc 0 S) : u t = g t :=
    funext (local_closed_unique W _ f₀ h₀ S S u g
      (open_restrict_closed W _ f₀ S T hS hST u hu) hg t (by simpa only [min_self] using ht))
  constructor
  · intro t ht z
    rw [heq t ht]
    exact hg₁ t ht z
  · intro t ht x
    have he : electricField u t = electricField g t := by
      unfold electricField density
      rw [heq t ht]
    unfold spatialFieldDerivative
    rw [he]
    exact hg₂ t ht x

/-- The time supremum of the sum in (6.6), with a single positive constant.
The four suprema are taken in the extended nonnegative reals. -/
theorem proposition_6_2_sum (W : Exponents) (B D S : ℝ)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 < C ∧ ∀ f₀, InitialData W f₀ →
      (∀ z, |f₀ z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
      (∀ z, ‖fderiv ℝ f₀ z‖ ≤ D) →
      ∀ T, S < T → ∀ u, LocalClassicalOpen W .nonrelativistic f₀ T u →
        (⨆ t ∈ Set.Icc (0:ℝ) S,
          (⨆ z, ENNReal.ofReal (|u t z| / solutionWeight W .nonrelativistic t z)) +
          (⨆ z, ENNReal.ofReal ‖fderiv ℝ (u t) z‖) +
          (⨆ x, ENNReal.ofReal ‖electricField u t x‖) +
          (⨆ x, ENNReal.ofReal ‖spatialFieldDerivative u t x‖)) ≤ ENNReal.ofReal C := by
  obtain ⟨K,hK,h⟩ := proposition_6_2_bounds W B D S hB hD hS
  refine ⟨K+K+K+K+1, by positivity, ?_⟩
  intro f₀ h₀ hv hd T hT u hu
  obtain ⟨hf,he⟩ := h f₀ h₀ hv hd T hT u hu
  apply le_trans _ (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
  rw [ENNReal.ofReal_add (by positivity) hK, ENNReal.ofReal_add (by positivity) hK,
    ENNReal.ofReal_add hK hK]
  refine iSup₂_le fun t ht => add_le_add (add_le_add (add_le_add (iSup_le fun z => ?_)
    (iSup_le fun z => ENNReal.ofReal_le_ofReal (hf t ht z).2))
    (iSup_le fun x => ENNReal.ofReal_le_ofReal (he t ht x).1))
    (iSup_le fun x => ENNReal.ofReal_le_ofReal (he t ht x).2)
  have hw : 0 < solutionWeight W .nonrelativistic t z := by
    simp only [solutionWeight, spatialWeight, momentumWeight, gamma, bracket]
    positivity
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hw).mpr (hf t ht z).1)

/-- The unique maximal solution has infinite lifespan. -/
theorem proposition_6_2 (W : Exponents) (f₀ : Phase → ℝ) (h₀ : InitialData W f₀) :
    ∃ f, GlobalClassical W .nonrelativistic f₀ f ∧
      ∀ T g, LocalClassicalOpen W .nonrelativistic f₀ T g →
        ∀ t ∈ times T, ∀ z, g t z = f t z := by
  obtain ⟨f,hf,_⟩ := nr_global_exists_unique W f₀ h₀
  exact ⟨f,hf,fun T g hg => same_open_unique W _ f₀ T f g (global_open_restrict hf T hg.positive_time) hg⟩

/-- The finite-maximal-time premise is excluded by the preceding theorem. -/
theorem momentum_blowup (W : Exponents) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀) (hf : LocalClassicalOpen W .nonrelativistic f₀ T f)
    (hmax : MaximalAt W .nonrelativistic f₀ T f)
    (Z : Characteristics .nonrelativistic T f₀ f) :
    Tendsto (momentumIncrement Z) (𝓝[<] T) (𝓝 ⊤) := by
  obtain ⟨g,hg,hu⟩ := proposition_6_2 W f₀ h₀
  exact (hmax ⟨T+1,by linarith,g,global_open_restrict hg _ (by linarith [hf.positive_time]),
    fun t ht z => (hu T f hf t ht z).symm⟩).elim
end HFM.Revised.Numbered
