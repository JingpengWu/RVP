import V3Local.ShortRel
import V3Local.LocalNR
import V3.SpatialChain
import HFM.Revised.Numbered.Relativistic

/-!
# Both assertions of Theorem 1.1 without any earlier global theorem

For the relativistic conclusion use the new maximal-lifespan alternative
and the normalized statement of Proposition 5.5. For the nonrelativistic
conclusion, use the alternative based on local compact solutions and
then the spatial sequence of the paper. The last steps are adapted from
V3.SpatialChain. Both paths use results from the original local theory.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
open HFM.Evolution HFM.Evolution.Remaining
namespace HFM.Revised.V3Local
set_option maxHeartbeats 1600000

/-- The normalized Proposition 5.5 implies a bounded increment on the
whole half-open interval. -/
theorem from_5_5 (W : Exponents) (a : Phase → ℝ) (ha : InitialData W a)
    (T : ℝ) (u : Distribution) (hu : LocalClassicalOpen W .relativistic a T u)
    (Z : Characteristics .relativistic T a u) :
    (⨆ t : times T, energyIncrement Z t) < ⊤ := by
  obtain ⟨ε,he,_,hest⟩ := Numbered.proposition_5_5 W a T u ha hu Z
  apply Dyadic.increment_bounded hu.positive_time
    (fun H hH => by
      obtain ⟨B,hB⟩ := hu.field_bounded H hH
      exact ⟨B,fun t ht x => (hB t ht x).1⟩)
    hu.field_continuous Z ε he
  intro P hp s r hs hr ht hE z hz hi
  have hP : 0 < P := by linarith
  have h := (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hP).ne'
    ENNReal.ofReal_ne_top).mp (hest P hp s r hs hr ht hE z hz hi)
  rw [ENNReal.ofReal_mul hP.le,mul_comm]
  exact h

/-- The two alternatives of Proposition 2.2 are resolved by (5.14). -/
theorem rvp_global (W : Exponents) (a : Phase → ℝ) (ha : InitialData W a) :
    ∃ f : Distribution, GlobalClassical W .relativistic a f ∧
      ∀ g : Distribution, GlobalClassical W .relativistic a g →
        ∀ t, 0 ≤ t → ∀ z, g t z = f t z := by
  rcases V3Local.proposition_2_2 W a ha with ⟨f,hf,he⟩ | ⟨T,u,hu,_,_,hblow⟩
  · refine ⟨f,hf,?_⟩
    intro g hg t ht z
    exact he (t+1) g (global_open_restrict hg _ (by linarith)) t ⟨ht,by linarith⟩ z
  · obtain ⟨Z,_⟩ := OpenFlow.classical_characteristics W .relativistic a T u hu
    have h := from_5_5 W a ha T u hu Z
    have hlt := (hblow Z).eventually (Ioi_mem_nhds h)
    have hpos : ∀ᶠ t in 𝓝[<] T, 0 < t :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu.positive_time)
    obtain ⟨t,ht,ht0,htT⟩ := (hlt.and (hpos.and self_mem_nhdsWithin)).exists
    exact ((not_lt_of_ge (le_iSup (fun s : times T => energyIncrement Z s) ⟨t,ht0.le,htT⟩)) ht).elim

/-- Finite mass is used only for an individual approximation. -/
theorem finite_mass_global (W : Exponents) (a : Phase → ℝ) (ha : InitialData W a)
    (hm : (∫⁻ z : Phase, ENNReal.ofReal (a z)) < ⊤) :
    ∃ u, GlobalClassical W .nonrelativistic a u := by
  rcases V3Local.NR.proposition_6_2 W a ha with ⟨u,hu,_⟩ | ⟨T,u,hu,hmax,_⟩
  · exact ⟨u,hu⟩
  · obtain ⟨Z,_⟩ := OpenFlow.classical_characteristics W _ a T u hu
    obtain ⟨L,hL,hq⟩ := V3Chain.bounded_Q_of_finite_mass W a ha hm T u hu Z
    exact (hmax (V3Local.NR.extend W a ha T u hu Z L hL hq)).elim

theorem conditional_6_32 (W : Exponents) (χ : Cutoff) (a : Phase → ℝ) (ha : InitialData W a)
    (R : ℝ) (hR : 0 < R) (r : ℕ → ℝ) (hr : ∀ n, 1 ≤ r n)
    (f : ℕ → Distribution)
    (hf : ∀ n, GlobalClassical W .nonrelativistic (truncatedData χ a (r n)) (f n))
    (hq : V3Chain.QBound R (fun n => truncatedData χ a (r n)) f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (∀ t ∈ Icc 0 R, ∀ z, |f n t z| ≤ C * solutionWeight W .nonrelativistic t z ∧
        ‖fderiv ℝ (f n t) z‖ ≤ C) ∧
      (∀ t ∈ Icc 0 R, ∀ x, ‖electricField (f n) t x‖ ≤ C ∧
        ‖spatialFieldDerivative (f n) t x‖ ≤ C) := by
  obtain ⟨B,D,hB,hD,hbd⟩ := V3Single.cutoff_data_bounds W χ a ha
  obtain ⟨M,hM,hq'⟩ := hq
  obtain ⟨C,hC,h⟩ := V3Local.NR.conditional_bounds W B D R M hB hD hR hM
  refine ⟨C,hC,?_⟩
  intro n
  obtain ⟨Z,hZ⟩ := hq' n
  exact h _ (spatial_cutoff_initial W χ a ha (r n) (hr n))
    (hbd _ (hr n)).1 (hbd _ (hr n)).2 (R+1) (by linarith) (f n)
    (global_open_restrict (hf n) (R+1) (by linarith)) Z hZ

/-- Condition (6.31) implies the stated compactness, field and derivative
convergence and representation for the same single-cutoff sequence. -/
theorem lemma_6_6 (W : Exponents) (χ : Cutoff) (a : Phase → ℝ) (ha : InitialData W a)
    (R : ℝ) (hR : 0 < R) (r : ℕ → ℝ) (hr : ∀ n, 1 ≤ r n)
    (hrTop : Tendsto r atTop atTop) (f : ℕ → Distribution)
    (hf : ∀ n, GlobalClassical W .nonrelativistic (truncatedData χ a (r n)) (f n))
    (hq : V3Chain.QBound R (fun n => truncatedData χ a (r n)) f) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Distribution,
      LocalClassicalOn W .nonrelativistic a R g ∧
      V3Single.Limits R (fun n => truncatedData χ a (r (φ n))) (fun n => f (φ n)) a g := by
  obtain ⟨C,hC,hc⟩ := conditional_6_32 W χ a ha R hR r hr f hf hq
  obtain ⟨φ,hφ,g,hg,limits,_⟩ := V3Single.compact_limit W a ha R hR
    (fun n => truncatedData χ a (r n)) (V3Single.spatial_agreement χ a r hr hrTop)
    f hf C hC (fun n t ht z => ((hc n).1 t ht z).1)
    (fun n t ht z => ((hc n).1 t ht z).2) (fun n => (hc n).2)
  exact ⟨φ,hφ,g,hg,limits⟩

/-- Obtain actual spatial approximants and the hypothesis (6.31) by
applying Lemma 6.5 to those approximants. -/
theorem eq_6_31 (W : Exponents) (χ : Cutoff) (a : Phase → ℝ) (ha : InitialData W a)
    (R : ℝ) (hR : 0 < R) (r : ℕ → ℝ) (hr : ∀ n, 1 ≤ r n) :
    ∃ f : ℕ → Distribution,
      (∀ n, GlobalClassical W .nonrelativistic (truncatedData χ a (r n)) (f n)) ∧
      V3Chain.QBound R (fun n => truncatedData χ a (r n)) f := by
  obtain ⟨B,hB,hv⟩ := ha.2.2.1
  obtain ⟨_,C,_,hC,h⟩ := Numbered.lemma_6_5 W χ B R hB hR
  choose f hf using fun n => finite_mass_global W _
    (spatial_cutoff_initial W χ a ha (r n) (hr n)) (V3Chain.spatial_finite_mass W χ a ha (r n) (hr n))
  refine ⟨f,hf,C,hC.le,?_⟩
  intro n
  obtain ⟨Z,_⟩ := OpenFlow.classical_characteristics W _ _ (R+1) (f n)
    (global_open_restrict (hf n) _ (by linarith))
  exact ⟨Z,((h a ha hv).2 _ (hr n) (f n) (hf n) Z).2.2⟩

/-- On each finite horizon, the solution is a subsequential limit of
solutions with the actual single spatial cutoff χ(|x|/(n+1)). -/
theorem spatial_limit (W : Exponents) (χ : Cutoff) (a : Phase → ℝ) (ha : InitialData W a)
    (R : ℝ) (hR : 0 < R) :
    ∃ f : ℕ → Distribution,
      (∀ n : ℕ, GlobalClassical W .nonrelativistic (truncatedData χ a ((n:ℝ)+1)) (f n)) ∧
      V3Chain.QBound R (fun n => truncatedData χ a ((n:ℝ)+1)) f ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Distribution,
        LocalClassicalOn W .nonrelativistic a R g ∧
        V3Single.Limits R (fun n => truncatedData χ a ((φ n:ℝ)+1)) (fun n => f (φ n)) a g := by
  have hN (n : ℕ) : 1 ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have htop : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  obtain ⟨f,hf,hq⟩ := eq_6_31 W χ a ha R hR _ hN
  exact ⟨f,hf,hq,lemma_6_6 W χ a ha R hR _ hN htop f hf hq⟩

/-- The complete nonrelativistic conclusion through the spatial sequence. -/
theorem nr_global (W : Exponents) (a : Phase → ℝ) (ha : InitialData W a) :
    ∃ f : Distribution, GlobalClassical W .nonrelativistic a f ∧
      ∀ g : Distribution, GlobalClassical W .nonrelativistic a g →
        ∀ t, 0 ≤ t → ∀ z, g t z = f t z := by
  obtain ⟨χ⟩ := MainChain.cutoff_exists
  apply global_of_open_solutions W .nonrelativistic a ha
  intro S hS
  obtain ⟨_,_,_,_,_,g,hg,_⟩ := spatial_limit W χ a ha (S+1) (by linarith)
  exact ⟨S+1,by linarith,g,closed_to_open W _ a _ (by linarith) g hg⟩


theorem both : GlobalWellPosedness := by
  intro W d a ha
  cases d with
  | relativistic => exact rvp_global W a ha
  | nonrelativistic => exact nr_global W a ha

/-- This targets the independent formulation in V3.Statement. -/
theorem theorem_1_1_v3 : ArXivV3.Paper.BothSystems :=
  ArXivV3.Paper.statement_iff.mpr both

#print axioms rvp_global
#print axioms nr_global
#print axioms theorem_1_1_v3

end HFM.Revised.V3Local
