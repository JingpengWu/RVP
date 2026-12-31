import V3Local.Mass
import V3Local.ClosedFlow
import V3Local.NormEstimates

/-!
# Submission proof for arXiv:2611.01004v3, Theorem 1.1

The proof below uses local theory, the finite-lifespan alternatives,
Proposition 5.5 and the single spatial cutoff from pp. 47–50.
For (6.31) it applies Proposition 6.4 after the estimates (6.26)–(6.30)
with the exact first hitting time, tail exponent and smallness threshold.
No earlier global existence theorem is needed for either dynamics.
The local approximants solve the exact Poisson equation.
See the README for the scope of this statement and its proof.
-/
noncomputable section
open MeasureTheory Set Filter
open HFM.Evolution HFM.Evolution.Remaining HFM.Evolution.Remaining.NRAssembly.Active64
open HFM.RevisedReplay HFM.MinimalKernelPort
open scoped ENNReal Topology
namespace HFM.Revised.V3Local.Submission
open HFM.Revised.Numbered Exterior
set_option maxHeartbeats 14000000
set_option maxRecDepth 20000

private theorem value_estimates (W : Exponents) (a : Phase → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hv : ∀ z, |a z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) (z : Phase) :
    a z ≤ B * HFM.momentumWeight W.legacy z.2 ∧ a z ≤ B := by
  have hx : spatialWeight W z.1 ≤ 1 := by
    simpa [HFM.spatialWeight,Exponents.legacy,spatialWeight] using
      spatial_weight_le_one_revised W.legacy z.1
  have hp : 0 ≤ momentumWeight W z.2 := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hbr : 1 ≤ gamma z.2 := by
    unfold gamma bracket
    exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith [sq_nonneg ‖z.2‖])
  have hw : momentumWeight W z.2 ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hbr (by linarith [W.b_gt])
  have he := ((le_abs_self _).trans (hv z)).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hB hx) hp)
  exact ⟨he, he.trans (mul_le_of_le_one_right hB hw)⟩

def restrictFlow {g T f} (Z : Characteristics .nonrelativistic T g f) (S : ℝ)
    (hST : S < T) : ClosedFlow S g f where
  toOpen := characteristics_restrict_revised Z S hST.le
  preserve := fun t ht => Z.preserve t ⟨ht.1,ht.2.trans_lt hST⟩
  transport := fun t ht => Z.transport t ⟨ht.1,ht.2.trans_lt hST⟩
  momentum_continuous := fun z t ht =>
    ((Z.momentum t ⟨ht.1,ht.2.trans_lt hST⟩ z).mono (fun _ hh => hh.1)).continuousWithinAt

theorem restrict_increment {g T f} (Z : Characteristics .nonrelativistic T g f)
    (S : ℝ) (hST : S < T) :
    momentumIncrement Z S = momentumIncrement (restrictFlow Z S hST).toOpen S := rfl

theorem restrict_population {g T f} (Z : Characteristics .nonrelativistic T g f)
    (S : ℝ) (hST : S < T) (A : Set Phase) :
    population (restrictFlow Z S hST).toOpen A = population Z A := rfl

/-- Formula (6.31) for all real radii and every observation time S < T.
The bound precedes the data, N, T, solution and flow. -/
theorem eq_6_31 (W : Exponents) (χ : Cutoff) (B S : ℝ) (hB : 0 ≤ B) (hS : 0 < S) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : Phase → ℝ, InitialData W g →
      (∀ z, |g z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
      ∀ N : ℝ, 1 ≤ N → ∀ (T : ℝ), S < T → ∀ f : Distribution,
      LocalClassicalOpen W .nonrelativistic (truncatedData χ g N) T f →
      ∀ Z : Characteristics .nonrelativistic T (truncatedData χ g N) f,
        momentumIncrement Z S ≤ ENNReal.ofReal C := by
  obtain ⟨F,hF,hev⟩ := Exterior.lemma_6_5 W χ B S hB hS
  obtain ⟨R,_,M,hM,h⟩ := hev.exists
  obtain ⟨C,hC,hq⟩ := Numbered.proposition_6_4 W.b W.b_gt B B M F S hB hB hM hF.le hS
  refine ⟨C,hC,?_⟩
  intro g hg he N hN T hST f hf Z
  let a := truncatedData χ g N
  let A := activeLabels Z S R
  have ha := spatial_cutoff_initial W χ g hg N hN
  have hvalue (z : Phase) :=
    value_estimates W a B hB (fun w => (eq_6_26 W χ g hg B he N hN w).2.2) z
  have hA := active_labels_measurable_revised Z S R hS.le hST
  obtain ⟨hcore,hm⟩ := h g hg he
  obtain ⟨hZ,hrem⟩ := hm N hN T hST f hf Z
  let d : Active W a S f (restrictFlow Z S hST) B B M F := {
    labels := A
    measurable := hA
    initial_envelope := by
      intro z
      by_cases hz : z ∈ A
      · rw [indicator_of_mem hz]
        exact (hvalue z).1
      rw [indicator_of_notMem hz]
      exact mul_nonneg hB (by unfold momentumWeight gamma bracket; positivity)
    initial_bound := fun z => (hvalue z).2
    mass_bound := by
      rw [indicator_mass a A hA]
      exact hZ.trans hcore
    remainder_bound := by
      intro t ht x
      have hh := «HFM.Evolution.Remaining.NRAssembly.Active64.population_field_split_revised»
        (revised_to_value_initial W a ha) (open_to_value_local W _ _ _ _ hf)
        Z A hA t ⟨ht.1,ht.2.trans_lt hST⟩ x
      rw [restrict_population Z S hST A]
      rw [hh,add_sub_cancel_left]
      exact hrem t ht x }
  rw [restrict_increment Z S hST]
  exact hq W rfl a f ha (open_restrict_closed W _ a S T hS.le hST f hf) _ d

theorem approximants (W : Exponents) (χ : Cutoff) (a : Phase → ℝ) (ha : InitialData W a)
    (R : ℝ) (hR : 0 < R) (r : ℕ → ℝ) (hr : ∀ n, 1 ≤ r n) :
    ∃ f : ℕ → Distribution,
      (∀ n, GlobalClassical W .nonrelativistic (truncatedData χ a (r n)) (f n)) ∧
      V3Chain.QBound R (fun n => truncatedData χ a (r n)) f := by
  obtain ⟨B,hB,hv⟩ := ha.2.2.1
  obtain ⟨C,hC,h⟩ := eq_6_31 W χ B R hB hR
  choose f hf using fun n => finite_mass_global W _
    (spatial_cutoff_initial W χ a ha (r n) (hr n)) (V3Chain.spatial_finite_mass W χ a ha (r n) (hr n))
  refine ⟨f,hf,C,hC.le,?_⟩
  intro n
  obtain ⟨Z,_⟩ := OpenFlow.classical_characteristics W _ _ (R+1) (f n)
    (global_open_restrict (hf n) _ (by linarith))
  exact ⟨Z,h a ha hv _ (hr n) _ (by linarith : R < R+1) (f n)
    (global_open_restrict (hf n) _ (by linarith)) Z⟩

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
  obtain ⟨f,hf,hq⟩ := approximants W χ a ha R hR _ hN
  exact ⟨f,hf,hq,V3Local.lemma_6_6 W χ a ha R hR _ hN htop f hf hq⟩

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
theorem paper : ArXivV3.Paper.BothSystems :=
  ArXivV3.Paper.statement_iff.mpr both

end HFM.Revised.V3Local.Submission

namespace ArXivV3.Paper

/-- Theorem 1.1. Independent statement for both systems. -/
theorem v3_submission : BothSystems := HFM.Revised.V3Local.Submission.paper

/-- Equivalent one-sided formulation on every closed finite slab. -/
theorem v3_every_slab : SlabTarget := slab_target_iff.mpr v3_submission

/-- Also deduce the exact type of the archive's manuscript theorem,
with agreement on the domain of every competing local solution. -/
theorem v3_with_local_agreement : ManuscriptTarget := manuscript_target_iff.mpr v3_submission

#print axioms v3_submission
#print axioms v3_every_slab
#print axioms v3_with_local_agreement
end ArXivV3.Paper
