import V3.Continuation62
import V3.ArXivV3

/-!
# arXiv:2611.01004v3, Sections 6.2–6.3 and the nonrelativistic conclusion

The local alternative is V3Continuation.proposition_6_2. For a given finite
mass use all labels as the active population, the dyadic bounds in the
proof of Proposition 6.4, and the local continuation criterion. Apply this
to each single spatial cutoff, use Lemma 6.5 for uniformity, then use the
conditional (6.6) to prove the single-cutoff convergence in Lemma 6.6.

This path does not invoke the archive's global theorem for revised data.
The proof of the local alternative uses a different approximation from
the paper and uses the earlier, stronger-data theorem on compact cutoffs.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
open HFM.Evolution HFM.Evolution.Remaining
namespace HFM.Revised.V3Chain
open NRAssembly.Active64 RevisedReplay _root_.HFM.MinimalKernelPort
set_option maxHeartbeats 1600000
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

theorem spatial_finite_mass (W : Exponents) (χ : Cutoff) (a : Phase → ℝ) (ha : InitialData W a)
    (N : ℝ) (hN : 1 ≤ N) :
    (∫⁻ z : Phase, ENNReal.ofReal (truncatedData χ a N z)) < ⊤ := by
  have hd := spatial_cutoff_initial W χ a ha N hN
  obtain ⟨B,hB,hv⟩ := hd.2.2.1
  have hx : Integrable ((Metric.closedBall (0:Space) (2*N)).indicator (fun _ => B)) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  have hp : Integrable (HFM.momentumWeight W.legacy) := HFM.momentumWeight_integrable W.legacy
  have hi : Integrable (truncatedData χ a N) := by
    apply (hx.mul_prod hp).mono' hd.1.continuous.aestronglyMeasurable
    filter_upwards [] with z
    change ‖truncatedData χ a N z‖ ≤ (Metric.closedBall (0:Space) (2*N)).indicator
      (fun _ => B) z.1 * HFM.momentumWeight W.legacy z.2
    rw [Real.norm_eq_abs,abs_of_nonneg (hd.2.1 z)]
    by_cases hz : z.1 ∈ Metric.closedBall (0:Space) (2*N)
    · rw [indicator_of_mem hz]
      exact (value_estimates W _ B hB hv z).1
    · rw [indicator_of_notMem hz,zero_mul]
      have hs : 2*N < ‖z.1‖ := by
        simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hz
      have h2 : 2 ≤ ‖z.1‖/N := (le_div_iff₀ (by linarith : 0 < N)).mpr hs.le
      simp [truncatedData,χ.zero _ h2]
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hd.2.1)).mp hi.hasFiniteIntegral

/-- Application of the active-population argument to all initial labels.
The same dyadic level works at every time strictly before T. -/
theorem bounded_Q_of_finite_mass (W : Exponents) (a : Phase → ℝ) (ha : InitialData W a)
    (hm : (∫⁻ z : Phase, ENNReal.ofReal (a z)) < ⊤)
    (T : ℝ) (u : Distribution) (hu : LocalClassicalOpen W .nonrelativistic a T u)
    (Z : Characteristics .nonrelativistic T a u) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ times T, momentumIncrement Z s ≤ ENNReal.ofReal L := by
  obtain ⟨B,hB,hv⟩ := ha.2.2.1
  let M := (∫⁻ z : Phase, ENNReal.ofReal (a z)).toReal
  let A : ActivePopulation W.legacy a T u Z B B M 0 := {
    labels := Set.univ
    measurable := MeasurableSet.univ
    initial_envelope := fun z => by
      rw [indicator_of_mem (Set.mem_univ z)]
      exact (value_estimates W a B hB hv z).1
    initial_bound := fun z => (value_estimates W a B hB hv z).2
    mass_bound := by simp [M,ENNReal.ofReal_toReal hm.ne]
    remainder_bound := by
      intro t ht x
      have he : population Z Set.univ t = u t := by
        funext z
        simpa [population] using (Z.transport t ht ((Z.flow t).symm z)).symm
      unfold electricField density
      rw [he,sub_self,norm_zero] }
  obtain ⟨ε,hε,himp⟩ := «HFM.Evolution.Remaining.NRAssembly.Impulse.lemma_6_3_impulse_candidate»
    W.b W.b_gt B B M 0 hB hB ENNReal.toReal_nonneg le_rfl
  obtain ⟨N,hN⟩ := reciprocal_log_dyadic_diverges_revised 4 ε (by norm_num) hε T
  have hl := open_to_value_local W _ a T u hu
  refine ⟨dyadic_revised 4 N,by dsimp [dyadic_revised]; positivity,?_⟩
  intro s hs
  exact «HFM.Evolution.Remaining.NRAssembly.Active64.finite_bound_revised»
    hl Z s ε hs.1 hs.2 hε
    (himp W.legacy rfl a T u (revised_to_value_initial W _ ha) hl Z A) N (hs.2.trans hN)

/-- Finite mass is used only for an individual approximation. -/
theorem finite_mass_global (W : Exponents) (a : Phase → ℝ) (ha : InitialData W a)
    (hm : (∫⁻ z : Phase, ENNReal.ofReal (a z)) < ⊤) :
    ∃ u, GlobalClassical W .nonrelativistic a u := by
  rcases V3Continuation.proposition_6_2 W a ha with ⟨u,hu,_⟩ | ⟨T,u,hu,hmax,_⟩
  · exact ⟨u,hu⟩
  · obtain ⟨Z,_⟩ := OpenFlow.classical_characteristics W _ a T u hu
    obtain ⟨L,hL,hq⟩ := bounded_Q_of_finite_mass W a ha hm T u hu Z
    exact (hmax (V3Continuation.extend W a ha T u hu Z L hL hq)).elim

/-- The premise of Lemma 6.6, expressed by a uniform bound over all
members of the sequence at one fixed terminal time. -/
def QBound (R : ℝ) (a : ℕ → Phase → ℝ) (f : ℕ → Distribution) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∃ Z : Characteristics .nonrelativistic (R+1) (a n) (f n),
    momentumIncrement Z R ≤ ENNReal.ofReal M

theorem conditional_6_32 (W : Exponents) (χ : Cutoff) (a : Phase → ℝ) (ha : InitialData W a)
    (R : ℝ) (hR : 0 < R) (r : ℕ → ℝ) (hr : ∀ n, 1 ≤ r n)
    (f : ℕ → Distribution)
    (hf : ∀ n, GlobalClassical W .nonrelativistic (truncatedData χ a (r n)) (f n))
    (hq : QBound R (fun n => truncatedData χ a (r n)) f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (∀ t ∈ Icc 0 R, ∀ z, |f n t z| ≤ C * solutionWeight W .nonrelativistic t z ∧
        ‖fderiv ℝ (f n t) z‖ ≤ C) ∧
      (∀ t ∈ Icc 0 R, ∀ x, ‖electricField (f n) t x‖ ≤ C ∧
        ‖spatialFieldDerivative (f n) t x‖ ≤ C) := by
  obtain ⟨B,D,hB,hD,hbd⟩ := V3Single.cutoff_data_bounds W χ a ha
  obtain ⟨M,hM,hq'⟩ := hq
  obtain ⟨C,hC,h⟩ := V3Continuation.conditional_bounds W B D R M hB hD hR hM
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
    (hq : QBound R (fun n => truncatedData χ a (r n)) f) :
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
      QBound R (fun n => truncatedData χ a (r n)) f := by
  obtain ⟨B,hB,hv⟩ := ha.2.2.1
  obtain ⟨_,C,_,hC,h⟩ := Numbered.lemma_6_5 W χ B R hB hR
  choose f hf using fun n => finite_mass_global W _
    (spatial_cutoff_initial W χ a ha (r n) (hr n)) (spatial_finite_mass W χ a ha (r n) (hr n))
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
      QBound R (fun n => truncatedData χ a ((n:ℝ)+1)) f ∧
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
  | relativistic =>
    exact global_of_open_solutions W .relativistic a ha (rel_unbounded_open_lifespan W a ha)
  | nonrelativistic =>
    exact nr_global W a ha

/-- Second proof of the explicit arXiv formulation, using the chain above. -/
theorem theorem_1_1_v3 : ArXivV3.Paper.BothSystems :=
  ArXivV3.Paper.statement_iff.mpr both

open Lean in
run_cmd do
  for n in [``spatial_finite_mass,``bounded_Q_of_finite_mass,``finite_mass_global,``conditional_6_32,
      ``lemma_6_6,``eq_6_31,``spatial_limit,``nr_global,``both,``theorem_1_1_v3] do
    let axs ← collectAxioms n
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
    logInfo m!"{n} depends on {axs}"

end HFM.Revised.V3Chain
