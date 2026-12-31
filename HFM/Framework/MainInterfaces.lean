import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import HFM.Framework.CutoffUniformInterfaces
import HFM.Framework.ContinuationInterfaces
import HFM.Framework.OsgoodInterface
import HFM.Framework.LocalConstructionSupport
import HFM.Framework.VariationalIntegralInterface
import HFM.Framework.DerivativeMajorantInterfaces
import Mathlib.Tactic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import HFM.Framework.CrossingScalarInterfaces
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.MeasureTheory.Integral.Prod
import HFM.Framework.MainAuxInterfaces
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import HFM.Framework.Estimates
import Mathlib.Analysis.PSeries

/-! Source-aligned W4 interfaces. TECHNICAL leaves may remain explicit gaps.
MANDATORY_LOGIC declarations must receive actual proof bodies before framework delivery.
No theorem in this file is yet proved. -/
set_option maxHeartbeats 1200000
noncomputable section
open MeasureTheory Filter
open scoped ENNReal BigOperators Topology
namespace HFM.MainChain
open Set HFM.Evolution.CrossingScalar
open scoped NNReal
open HFM.Evolution HFM.Evolution.Remaining

/-- Actual bounded-increment continuation quantity for the indicated dynamics. -/
def increment {d T f₀ f} (Z : Characteristics d T f₀ f) (S : ℝ) : ℝ≥0∞ :=
  match d with
  | .relativistic => energyIncrement Z S
  | .nonrelativistic => momentumIncrement Z S

/-- One nonlinear solution and flow on its maximal half-open lifespan.
Finite endpoint local/flow clauses concern the ENTIRE [0,T), not merely prefixes. -/
structure MaximalTrajectory (W : Weights) (d : Dynamics) (f₀ : Phase → ℝ) where
  lifespan : ℝ≥0∞
  positive : 0 < lifespan
  solution : Distribution
  flow : ℝ → Phase ≃ᵐ Phase
  prefix_local : ∀ S : ℝ, 0 < S → ENNReal.ofReal S < lifespan →
    LocalClassical W d f₀ S solution
  prefix_characteristics : ∀ S : ℝ, ∀ hS : 0 < S,
    ∀ hL : ENNReal.ofReal S < lifespan, Characteristics d S f₀ solution
  prefix_flow : ∀ S hS hL, ∀ t ∈ times S, ∀ z,
    (prefix_characteristics S hS hL).flow t z = flow t z
  finite_local : ∀ T : ℝ, 0 < T → lifespan = ENNReal.ofReal T →
    LocalClassical W d f₀ T solution
  finite_characteristics : ∀ T : ℝ, ∀ hT : 0 < T,
    ∀ hL : lifespan = ENNReal.ofReal T, Characteristics d T f₀ solution
  finite_flow : ∀ T hT hL, ∀ t ∈ times T, ∀ z,
    (finite_characteristics T hT hL).flow t z = flow t z
  nonextension : ∀ T : ℝ, 0 < T → lifespan = ENNReal.ofReal T →
    ¬ Extends W d f₀ T solution

/-- TECHNICAL: maximal union construction from local theory; no globality premise. -/
theorem maximal_trajectory_exists (W : Weights) (d : Dynamics) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀) (theory : LocalTheory W d) :
    Nonempty (MaximalTrajectory W d f₀) := by
  classical
  let Q := {q : ℝ × Distribution // LocalClassical W d f₀ q.1 q.2}
  obtain ⟨T₀, f, hf, _⟩ := theory.local_unique f₀ h₀
  let q₀ : Q := ⟨(T₀, f), hf⟩
  let L : ℝ≥0∞ := ⨆ q : Q, ENNReal.ofReal q.val.1
  have hpos : 0 < L := lt_of_lt_of_le
    (ENNReal.ofReal_pos.mpr hf.positive_time) (le_iSup (fun q : Q => ENNReal.ofReal q.val.1) q₀)
  let covered (t : ℝ) := ∃ q : Q, t ∈ times q.val.1
  let F : Distribution := fun t z => if ht : covered t then
    (Classical.choose ht).val.2 t z else 0
  have hagree (q : Q) (t : ℝ) (ht : t ∈ times q.val.1) (z : Phase) :
      F t z = q.val.2 t z := by
    have hc : covered t := ⟨q, ht⟩
    dsimp only [F]
    rw [dif_pos hc]
    have hchosen := Classical.choose_spec hc
    apply theory.overlap_unique f₀ h₀ _ _ _ _ (Classical.choose hc).property q.property t _ z
    exact ⟨ht.1, lt_min hchosen.2 ht.2⟩
  have hslice (q : Q) (t : ℝ) (ht : t ∈ times q.val.1) : F t = q.val.2 t :=
    funext (hagree q t ht)
  have hden (q : Q) (t : ℝ) (ht : t ∈ times q.val.1) :
      density F t = density q.val.2 t := by
    funext x
    exact integral_congr_ae (Eventually.of_forall fun p => congrFun (hslice q t ht) (x,p))
  have hfield (q : Q) (t : ℝ) (ht : t ∈ times q.val.1) :
      electricField F t = electricField q.val.2 t := by
    unfold electricField
    rw [hden q t ht]
  have hgrad (q : Q) (t : ℝ) (ht : t ∈ times q.val.1) :
      spatialFieldDerivative F t = spatialFieldDerivative q.val.2 t := by
    unfold spatialFieldDerivative
    rw [hfield q t ht]
  have hlocal (U : ℝ) (hU : 0 < U)
      (hcover : ∀ t ∈ times U, ∃ q : Q, t ∈ times q.val.1) :
      LocalClassical W d f₀ U F := by
    refine ⟨hU, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr
      obtain ⟨q, hq⟩ := hcover r.1 hr
      have hn : {v : ℝ × Phase | v.1 ∈ times q.val.1} ∈
          𝓝[{v : ℝ × Phase | v.1 ∈ times U}] r := by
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
      obtain ⟨C, hC, hb⟩ := q.property.weighted R hq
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
      apply (q.property.derivative_continuous R hq).congr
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
  have hcoverL (t : ℝ) (ht : 0 ≤ t) (htL : ENNReal.ofReal t < L) : covered t := by
    obtain ⟨q, hq⟩ := lt_iSup_iff.mp htL
    exact ⟨q, ht, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mp hq⟩
  have hprefix (S : ℝ) (hS : 0 < S) (hSL : ENNReal.ofReal S < L) :
      LocalClassical W d f₀ S F := by
    apply hlocal S hS
    intro t ht
    exact hcoverL t ht.1 (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ht.2.le) hSL)
  have hfinite (T : ℝ) (hT : 0 < T) (hTL : L = ENNReal.ofReal T) :
      LocalClassical W d f₀ T F := by
    apply hlocal T hT
    intro t ht
    apply hcoverL t ht.1
    rw [hTL]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1).mpr ht.2
  let Z : (q : Q) → Characteristics d q.val.1 f₀ q.val.2 := fun q =>
    Classical.choose (classical_characteristics W d f₀ q.val.1 q.val.2 h₀ q.property)
  let flow : ℝ → Phase ≃ᵐ Phase := fun t => if ht : covered t then
    (Z (Classical.choose ht)).flow t else MeasurableEquiv.refl Phase
  have hflow (U : ℝ) (hU : LocalClassical W d f₀ U F)
      (ZU : Characteristics d U f₀ F) (t : ℝ) (ht : t ∈ times U)
      (hc : covered t) (z : Phase) : ZU.flow t z = flow t z := by
    dsimp only [flow]
    rw [dif_pos hc]
    let q := Classical.choose hc
    have hq : t ∈ times q.val.1 := Classical.choose_spec hc
    apply characteristics_flow_overlap W d f₀ U q.val.1 F q.val.2 hU q.property ZU (Z q)
      (fun s hs z => hagree q s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩ z)
      t ⟨ht.1, lt_min ht.2 hq.2⟩ z
  let Zprefix (S : ℝ) (hS : 0 < S) (hSL : ENNReal.ofReal S < L) :=
    Classical.choose (classical_characteristics W d f₀ S F h₀ (hprefix S hS hSL))
  let Zfinite (T : ℝ) (hT : 0 < T) (hTL : L = ENNReal.ofReal T) :=
    Classical.choose (classical_characteristics W d f₀ T F h₀ (hfinite T hT hTL))
  refine ⟨⟨L, hpos, F, flow, hprefix, Zprefix, ?_, hfinite, Zfinite, ?_, ?_⟩⟩
  · intro S hS hSL t ht z
    exact hflow S (hprefix S hS hSL) (Zprefix S hS hSL) t ht
      (hcoverL t ht.1 (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ht.2.le) hSL)) z
  · intro T hT hTL t ht z
    apply hflow T (hfinite T hT hTL) (Zfinite T hT hTL) t ht
    apply hcoverL t ht.1
    rw [hTL]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1).mpr ht.2
  · intro T hT hTL hext
    obtain ⟨S, hTS, g, hg, _⟩ := hext
    have hSbound : ENNReal.ofReal S ≤ L := le_iSup (fun q : Q => ENNReal.ofReal q.val.1) ⟨(S,g), hg⟩
    rw [hTL] at hSbound
    have hstrict : ENNReal.ofReal T < ENNReal.ofReal S :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hT.le).mpr hTS
    exact (not_lt_of_ge hSbound) hstrict


/-- TECHNICAL: restriction/locality, retaining all field and transported bounds. -/
theorem local_restrict {W d f₀ T f} (hf : LocalClassical W d f₀ T f)
    (S : ℝ) (hS : 0 < S) (hST : S ≤ T) : LocalClassical W d f₀ S f := by
  have hsub : times S ⊆ times T := fun _ ht => ⟨ht.1, lt_of_lt_of_le ht.2 hST⟩
  exact {
    positive_time := hS
    c1 := hf.c1.mono (fun _ hq => hsub hq)
    nonneg := fun t ht => hf.nonneg t (hsub ht)
    initial := hf.initial
    density_integrable := fun t ht => hf.density_integrable t (hsub ht)
    field_integrable := fun t ht => hf.field_integrable t (hsub ht)
    field_differentiable := fun t ht => hf.field_differentiable t (hsub ht)
    vlasov := fun t ht => hf.vlasov t (hsub ht)
    weighted := fun R hR => hf.weighted R (hsub hR)
    field_continuous := fun R hR => hf.field_continuous R (hsub hR)
    derivative_continuous := fun R hR => hf.derivative_continuous R (hsub hR)
    field_bounded := fun R hR => hf.field_bounded R (hsub hR)
  }

theorem global_restrict {W d f₀ f} (hf : GlobalClassical W d f₀ f)
    (T : ℝ) (hT : 0 < T) : LocalClassical W d f₀ T f := by
  exact {
    positive_time := hT
    c1 := hf.c1.mono (fun q hq => hq.1)
    nonneg := fun t ht => hf.nonneg t ht.1
    initial := hf.initial
    density_integrable := fun t ht => hf.density_integrable t ht.1
    field_integrable := fun t ht => hf.field_integrable t ht.1
    field_differentiable := fun t ht => hf.field_differentiable t ht.1
    vlasov := fun t ht => hf.vlasov t ht.1
    weighted := fun S hS => hf.transported_bound S hS.1
    field_continuous := fun S hS => hf.field_continuous S hS.1
    derivative_continuous := fun S hS => hf.field_derivative_continuous S hS.1
    field_bounded := fun S hS => hf.field_bounded S hS.1
  }

/-- MANDATORY_LOGIC: continuation and nonextension force unboundedness. -/
theorem finite_lifespan_unbounded_increment (W : Weights) (d : Dynamics)
    (f₀ : Phase → ℝ) (h₀ : InitialData W f₀) (theory : LocalTheory W d)
    (M : MaximalTrajectory W d f₀) (T : ℝ) (hT : 0 < T)
    (hL : M.lifespan = ENNReal.ofReal T) :
    (⨆ S : times T, increment (M.finite_characteristics T hT hL) S) = ⊤ := by
  by_contra hfinite
  apply M.nonextension T hT hL
  apply theory.continuation f₀ T M.solution h₀ (M.finite_local T hT hL)
    (M.finite_characteristics T hT hL)
  have hbound := lt_top_iff_ne_top.mpr hfinite
  cases d <;> simpa only [increment] using hbound

def dyadicLevel (R : ℝ) (n : ℕ) : ℝ := (2 : ℝ) ^ n * R

/-- MANDATORY_LOGIC scalar leaf: unbounded partial sums, proved from scalar analysis. -/
theorem reciprocal_log_dyadic_diverges (R c : ℝ) (hR : 2 ≤ R) (hc : 0 < c) :
    ∀ B : ℝ, ∃ N : ℕ,
      B < ∑ i ∈ Finset.range N, c / logWeight (dyadicLevel R (i+1)) := by
  have hRpos : 0 < R := by linarith
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  let K : ℝ := 1 + Real.log R + Real.log 2
  have hK : 0 < K := by dsimp [K]; positivity
  have hcomp (i : ℕ) :
      (c / K) * (1 / ((i : ℝ) + 1)) ≤ c / logWeight (dyadicLevel R (i+1)) := by
    have hi : 1 ≤ (i : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) i; linarith
    have heq : logWeight (dyadicLevel R (i+1)) =
        1 + (((i : ℝ) + 1) * Real.log 2 + Real.log R) := by
      simp [logWeight, dyadicLevel, Real.log_mul (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)) (ne_of_gt hRpos), Real.log_pow, Nat.cast_add, Nat.cast_one]
    have hden : 0 < logWeight (dyadicLevel R (i+1)) := by rw [heq]; positivity
    have hbound : logWeight (dyadicLevel R (i+1)) ≤ K * ((i : ℝ) + 1) := by
      rw [heq]; dsimp [K]; nlinarith [mul_nonneg (show 0 ≤ (i : ℝ) by positivity) hlogR]
    calc
      (c / K) * (1 / ((i : ℝ) + 1)) = c / (K * ((i : ℝ) + 1)) := by rw [div_mul_div_comm]; simp
      _ ≤ c / logWeight (dyadicLevel R (i+1)) := div_le_div_of_nonneg_left (le_of_lt hc) hden hbound
  have ht := Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (div_pos hc hK)
  intro B
  obtain ⟨N, _, hN⟩ := exists_lt_of_tendsto_atTop ht 0 B
  refine ⟨N, hN.trans_le ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => hcomp i)

/-- MANDATORY_LOGIC: finite telescoping identity, no asymptotic PDE premise. -/
theorem telescope_time_gaps (t : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, (t (i+1) - t i)) = t N - t 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- MANDATORY_LOGIC: finite telescoping plus the preceding divergence. -/
theorem dyadic_gap_contradiction (R c T : ℝ) (hR : 2 ≤ R) (hc : 0 < c)
    (t : ℕ → ℝ) (ht : ∀ n, 0 ≤ t n ∧ t n < T)
    (n₀ : ℕ) (hgap : ∀ n, n₀ ≤ n →
      c / logWeight (dyadicLevel R (n+1)) < t (n+1) - t n) : False := by
  let a : ℕ → ℝ := fun n => c / logWeight (dyadicLevel R (n+1))
  let B : ℝ := ∑ i ∈ Finset.range n₀, |a i|
  have hT : 0 < T := lt_of_le_of_lt (ht 0).1 (ht 0).2
  have hprefix : (∑ i ∈ Finset.range n₀, a i) ≤ B := by
    exact Finset.sum_le_sum (fun i _ => le_abs_self (a i))
  obtain ⟨N, hN⟩ := reciprocal_log_dyadic_diverges R c hR hc (B + T)
  change B + T < ∑ i ∈ Finset.range N, a i at hN
  by_cases hlarge : n₀ ≤ N
  · have htail : (∑ i ∈ Finset.Ico n₀ N, a i) ≤
        ∑ i ∈ Finset.Ico n₀ N, (t (i+1) - t i) := by
      exact Finset.sum_le_sum (fun i hi => (hgap i (Finset.mem_Ico.mp hi).1).le)
    have hsplit := Finset.sum_range_add_sum_Ico a hlarge
    have htel := Finset.sum_range_add_sum_Ico (fun i => t (i+1) - t i) hlarge
    rw [telescope_time_gaps, telescope_time_gaps] at htel
    have := (ht N).2
    have := (ht n₀).1
    linarith
  · have hsmall : N ≤ n₀ := by omega
    have hbound : (∑ i ∈ Finset.range N, a i) ≤ B := by
      calc
        _ ≤ ∑ i ∈ Finset.range N, |a i| :=
          Finset.sum_le_sum (fun i _ => le_abs_self (a i))
        _ ≤ B := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono hsmall) (fun i _ _ => abs_nonneg (a i))
    linarith

/-- The first-hit times, last-crossing starts and approximate maximizing labels. -/
structure CrossingTimes (T R : ℝ) where
  hit : ℕ → ℝ
  start : ℕ → ℝ
  label : ℕ → Phase
  radius : 4 ≤ R
  time : ∀ n, 0 ≤ hit n ∧ hit n < T
  window : ∀ n, hit n ≤ start n ∧ start n ≤ hit (n+1)

structure RelCrossings {T f₀ f} (Z : Characteristics .relativistic T f₀ f)
    (R : ℝ) extends CrossingTimes T R where
  level : ∀ n, energyIncrement Z (hit n) = ENNReal.ofReal (dyadicLevel R n)
  high : ∀ n, ∀ t ∈ Set.Icc (start n) (hit (n+1)),
    dyadicLevel R (n+1) / 2 ≤ gamma (Z.flow t (label n)).2
  gain : ∀ n, dyadicLevel R (n+1) / 4 <
    gamma (Z.flow (hit (n+1)) (label n)).2 - gamma (Z.flow (start n) (label n)).2

structure NRCrossings {T f₀ f} (Z : Characteristics .nonrelativistic T f₀ f)
    (R : ℝ) extends CrossingTimes T R where
  level : ∀ n, momentumIncrement Z (hit n) = ENNReal.ofReal (dyadicLevel R n)
  gain : ∀ n, dyadicLevel R (n+1) / 4 <
    ‖(Z.flow (hit (n+1)) (label n)).2 - (Z.flow (start n) (label n)).2‖

/-- TECHNICAL: compact-time continuity, first hits and supremum approximation. -/
theorem rel_crossings_extract {W f₀ T f} (h₀ : InitialData W f₀)
    (hf : LocalClassical W .relativistic f₀ T f) (Z : Characteristics .relativistic T f₀ f)
    (hu : (⨆ S : times T, energyIncrement Z S) = ⊤) :
    ∃ R : ℝ, Nonempty (RelCrossings Z R) := by
  classical
  let e : Phase → ℝ → ℝ := fun z t => gamma (Z.flow t z).2 - gamma z.2
  let a : Phase → ℝ → ℝ := fun z t => max (e z t) 0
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
  have hcont (z : Phase) (u w : ℝ) (hu : 0 ≤ u) (hw : w < T) :
      ContinuousOn (e z) (Set.Icc u w) := by
    intro t ht
    exact ((hder z t ⟨hu.trans ht.1, ht.2.trans_lt hw⟩).mono (fun _ h => hu.trans h.1)).continuousWithinAt
  have hfamily : CompactLipschitzFamily a T := by
    refine ⟨hf.positive_time, ?_, ?_, ?_⟩
    · intro z
      simp [a,e,Z.initial]
    · intro z t ht
      exact le_max_right _ _
    · intro H hH hHT
      obtain ⟨B,hB⟩ := hf.field_bounded H ⟨hH,hHT⟩
      let K : NNReal := ⟨max B 0,le_max_right _ _⟩
      have hbd (z : Phase) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) H) : |v z t| ≤ K := by
        have he := (hB t ht (Z.flow t z).1).1
        have hi := abs_real_inner_le_norm (Z.flow t z).2 (electricField f t (Z.flow t z).1)
        dsimp [v]
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (mul_pos (by norm_num) (hgp _))]
        apply (div_le_iff₀ (mul_pos (by norm_num) (hgp _))).mpr
        change 2 * |inner ℝ _ _| ≤ max B 0 * (2 * gamma _)
        nlinarith [hpn (Z.flow t z).2, norm_nonneg (Z.flow t z).2,
          norm_nonneg (electricField f t (Z.flow t z).1), le_max_left B 0, le_max_right B 0]
      have helip (z : Phase) : LipschitzOnWith K (e z) (Set.Icc (0 : ℝ) H) := by
        apply LipschitzOnWith.of_dist_le_mul
        intro x hx y hy
        wlog hxy : y ≤ x generalizing x y
        · simpa only [dist_comm] using this y hy x hx (le_of_not_ge hxy)
        have hd (t : ℝ) (ht : t ∈ Set.Icc y x) :
            HasDerivWithinAt (e z) (v z t) (Set.Icc y x) t :=
          (hder z t ⟨hy.1.trans ht.1, (ht.2.trans hx.2).trans_lt hHT⟩).mono (fun _ h => hy.1.trans h.1)
        have hh := norm_image_sub_le_of_norm_deriv_le_segment' hd
          (fun t ht => by simpa only [Real.norm_eq_abs] using hbd z t ⟨hy.1.trans ht.1,ht.2.le.trans hx.2⟩)
          x ⟨hxy,le_rfl⟩
        simpa only [Real.dist_eq, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] using hh
      refine ⟨K,?_⟩
      intro z
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      have hh : dist (a z x) (a z y) ≤ dist (e z x) (e z y) := by
        simpa only [a, id_eq, NNReal.coe_one, one_mul] using
          (LipschitzWith.max_const (LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)) 0).dist_le_mul (e z x) (e z y)
      exact hh.trans ((helip z).dist_le_mul x hx y hy)
  have hext (S : ℝ) : extendedRunning a S = energyIncrement Z S := by
    exact extendedRunning_positive_part e S
  have hua : (⨆ S : Set.Ico (0 : ℝ) T, extendedRunning a S) = ⊤ := by
    calc
      _ = (⨆ S : times T, energyIncrement Z S) := iSup_congr (fun S => hext S)
      _ = ⊤ := hu
  let q : ℕ → ℝ := fun n => (2:ℝ)^n * 4
  have hq (n : ℕ) : 0 < q n := by dsimp [q]; positivity
  have hq2 (n : ℕ) : q (n+1) = 2*q n := by dsimp [q]; rw [pow_succ]; ring
  have hhits (n : ℕ) := first_hit a T hfamily hua (q n) (hq n)
  choose hit hhit using hhits
  have horder (n : ℕ) : hit n < hit (n+1) := by
    by_contra hn
    have hh := (hhit n).2.2.2.2.1 (hit (n+1)) ⟨(hhit (n+1)).1.1.le,le_of_not_gt hn⟩
    rw [(hhit (n+1)).2.1] at hh
    linarith [hq2 n,hq n]
  have hlabel (n : ℕ) : ∃ z : Phase, 3*q (n+1)/4 < e z (hit (n+1)) := by
    obtain ⟨z,hz⟩ := (hhit (n+1)).2.2.2.2.2 (3*q (n+1)/4) (by linarith [hq (n+1)])
    refine ⟨z,?_⟩
    rcases lt_max_iff.mp hz with h | h
    · exact h
    · linarith [hq (n+1)]
  choose label hlabel using hlabel
  have heprev (n : ℕ) : e (label n) (hit n) ≤ q (n+1)/2 := by
    obtain ⟨_,_,K,hKi,hKr,hbounds⟩ := compact_supremum_control a T hfamily (hit n) (hhit n).1.1.le (hhit n).1.2
    obtain ⟨hne,hbe,hrne,hrbe,hpos,hir,hemb,hremb⟩ := hbounds (hit n) ⟨(hhit n).1.1.le,le_rfl⟩
    have hh := (le_max_left (e (label n) (hit n)) 0).trans
      ((le_csSup hbe (Set.mem_range_self (label n))).trans hir)
    rw [(hhit n).2.1] at hh
    linarith [hq2 n]
  have hstarts (n : ℕ) := last_crossing (e (label n)) (hit n) (hit (n+1)) (q (n+1)/2)
    (horder n).le (hcont _ _ _ (hhit n).1.1.le (hhit (n+1)).1.2)
    (heprev n) (by linarith [hlabel n,hq (n+1)])
  choose start hstart using hstarts
  refine ⟨4,⟨{
    hit := hit
    start := start
    label := label
    radius := by norm_num
    time := fun n => ⟨(hhit n).1.1.le,(hhit n).1.2⟩
    window := fun n => ⟨(hstart n).1.1,(hstart n).1.2.le⟩
    level := ?_
    high := ?_
    gain := ?_ }⟩⟩
  · intro n
    obtain ⟨_,_,K,hKi,hKr,hbounds⟩ := compact_supremum_control a T hfamily (hit n) (hhit n).1.1.le (hhit n).1.2
    have hemb := (hbounds (hit n) ⟨(hhit n).1.1.le,le_rfl⟩).2.2.2.2.2.2.2
    rw [←hext,←hemb,(hhit n).2.1]
    rfl
  · intro n t ht
    have hh := (hstart n).2.2 t ht
    change q (n+1)/2 ≤ _
    dsimp [e] at hh
    linarith [hgamma (label n).2]
  · intro n
    have hs := (hstart n).2.1
    have hh := hlabel n
    change q (n+1)/4 < _
    dsimp [e] at hs hh
    linarith


theorem nr_crossings_extract {W f₀ T f} (h₀ : InitialData W f₀)
    (hf : LocalClassical W .nonrelativistic f₀ T f)
    (Z : Characteristics .nonrelativistic T f₀ f)
    (hu : (⨆ S : times T, momentumIncrement Z S) = ⊤) :
    ∃ R : ℝ, Nonempty (NRCrossings Z R) := by
  classical
  let a : Phase → ℝ → ℝ := fun z t => ‖(Z.flow t z).2-z.2‖
  have ha : CompactLipschitzFamily a T := by
    refine ⟨hf.positive_time, ?_, ?_, ?_⟩
    · intro z
      simp [a,Z.initial]
    · intro z t ht
      exact norm_nonneg _
    · intro H hH hHT
      obtain ⟨B,hB⟩ := hf.field_bounded H ⟨hH,hHT⟩
      let K : NNReal := ⟨max B 0, le_max_right _ _⟩
      refine ⟨K,?_⟩
      intro z
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      have hODE (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) H) :=
        (Z.momentum u ⟨hu.1,hu.2.trans_lt hHT⟩ z).mono (fun v (hv : v ∈ Set.Icc (0 : ℝ) H) => hv.1)
      have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        hODE (fun u hu => ((hB u hu (Z.flow u z).1).1).trans (le_max_left B 0))
        (convex_Icc (0 : ℝ) H) hy hx
      change dist ‖(Z.flow x z).2-z.2‖ ‖(Z.flow y z).2-z.2‖ ≤ _
      rw [Real.dist_eq]
      have hn := abs_norm_sub_norm_le ((Z.flow x z).2-z.2) ((Z.flow y z).2-z.2)
      rw [sub_sub_sub_cancel_right] at hn
      apply hn.trans
      change ‖(Z.flow x z).2 - (Z.flow y z).2‖ ≤ max B 0 * |x-y|
      simpa only [Real.norm_eq_abs] using hh
  have hu' : (⨆ S : Set.Ico (0 : ℝ) T, extendedRunning a S) = ⊤ := hu
  have hpos (n : ℕ) : 0 < dyadicLevel 4 n := by dsimp [dyadicLevel]; positivity
  have htwo (n : ℕ) : dyadicLevel 4 (n+1) = 2 * dyadicLevel 4 n := by
    dsimp [dyadicLevel]
    rw [pow_succ]
    ring
  have hex (n : ℕ) := HFM.Evolution.CrossingScalar.first_hit a T ha hu' (dyadicLevel 4 n) (hpos n)
  choose hit hh using hex
  have htime (n : ℕ) : hit n ∈ times T := ⟨(hh n).1.1.le,(hh n).1.2⟩
  have hmono (n : ℕ) : hit n ≤ hit (n+1) := by
    by_contra hn
    have hs := (hh n).2.2.2.1 (hit (n+1)) ⟨(htime (n+1)).1,lt_of_not_ge hn⟩
    rw [(hh (n+1)).2.1,htwo n] at hs
    linarith [hpos n]
  have hlabels (n : ℕ) : ∃ z : Phase, 3 * dyadicLevel 4 (n+1) / 4 < a z (hit (n+1)) := by
    exact (hh (n+1)).2.2.2.2.2 _ (by linarith [hpos (n+1)])
  choose label hlabel using hlabels
  have hprevious (n : ℕ) : a (label n) (hit n) ≤ dyadicLevel 4 n := by
    obtain ⟨_,_,K,hKi,hKr,hbounds⟩ := compact_supremum_control a T ha (hit n) (htime n).1 (htime n).2
    have hb := hbounds (hit n) ⟨(htime n).1,le_rfl⟩
    have hi : a (label n) (hit n) ≤ instantaneous a (hit n) := le_csSup hb.2.1 (Set.mem_range_self _)
    rw [(hh n).2.2.1] at hi
    exact hi
  refine ⟨4, ⟨⟨⟨hit, hit, label, by norm_num, htime, fun n => ⟨le_rfl,hmono n⟩⟩, ?_, ?_⟩⟩⟩
  · intro n
    obtain ⟨_,_,K,hKi,hKr,hbounds⟩ := compact_supremum_control a T ha (hit n) (htime n).1 (htime n).2
    have he := (hbounds (hit n) ⟨(htime n).1,le_rfl⟩).2.2.2.2.2.2.2
    change momentumIncrement Z (hit n) = _
    rw [← show extendedRunning a (hit n) = momentumIncrement Z (hit n) from rfl, ← he, (hh n).2.1]
  · intro n
    have hp := hprevious n
    have hn := hlabel n
    have htriangle := norm_sub_le_norm_sub_add_norm_sub
      (Z.flow (hit (n+1)) (label n)).2 (Z.flow (hit n) (label n)).2 (label n).2
    dsimp [a] at hp hn
    rw [htwo n] at hn ⊢
    linarith

/-- TECHNICAL FTC leaves with the actual characteristic equation and no mass premise. -/
theorem rel_characteristic_variation {W f₀ T f}
    (hf : LocalClassical W .relativistic f₀ T f) (Z : Characteristics .relativistic T f₀ f)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T) (z : Phase) :
    ENNReal.ofReal (gamma (Z.flow t z).2 - gamma (Z.flow s z).2) ≤
      ∫⁻ u in Set.Icc s t,
        ENNReal.ofReal |derivWithin (fun r => gamma (Z.flow r z).2) (Set.Ici 0) u| := by
  rcases eq_or_lt_of_le hst with rfl | hst
  · simp
  have hsub : Set.Icc s t ⊆ Set.Ici (0 : ℝ) := fun u hu => le_trans hs hu.1
  have htime : ∀ u ∈ Set.Icc s t, u ∈ times T :=
    fun u hu => ⟨le_trans hs hu.1, lt_of_le_of_lt hu.2 ht⟩
  have hx : ContinuousOn (fun u => (Z.flow u z).1) (Set.Icc s t) := by
    intro u hu
    exact ((Z.position u (htime u hu) z).mono hsub).continuousWithinAt
  have hE : ContinuousOn (fun u => electricField f u (Z.flow u z).1) (Set.Icc s t) := by
    apply (hf.field_continuous t ⟨le_trans hs hst.le, ht⟩).comp
      (continuousOn_id.prodMk hx)
    intro u hu
    exact ⟨le_trans hs hu.1, hu.2⟩
  have hp : ContDiffOn ℝ 1 (fun u => (Z.flow u z).2) (Set.Icc s t) := by
    apply (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hst)).2
    constructor
    · intro u hu
      exact ((Z.momentum u (htime u hu) z).mono hsub).differentiableWithinAt
    · apply hE.congr
      intro u hu
      exact ((Z.momentum u (htime u hu) z).mono hsub).derivWithin
        (uniqueDiffOn_Icc hst u hu)
  have hg : ContDiff ℝ 1 gamma := by
    unfold gamma bracket
    exact (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt (fun p => by positivity)
  have hc := hg.comp_contDiffOn hp
  have hb := enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hc hst.le
  have heq : (∫⁻ u in Set.Icc s t,
      ‖derivWithin (fun r => gamma (Z.flow r z).2) (Set.Icc s t) u‖ₑ) =
      ∫⁻ u in Set.Icc s t,
        ENNReal.ofReal |derivWithin (fun r => gamma (Z.flow r z).2) (Set.Ici 0) u| := by
    apply lintegral_congr_ae
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with u hu
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2),
      derivWithin_of_mem_nhds (Ici_mem_nhds (lt_of_le_of_lt hs hu.1))]
    simp [Real.enorm_eq_ofReal_abs]
  simp only [Function.comp_def] at hb
  rw [heq] at hb
  exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans (by simpa [Real.enorm_eq_ofReal_abs] using hb)

theorem nr_characteristic_variation {W f₀ T f}
    (hf : LocalClassical W .nonrelativistic f₀ T f)
    (Z : Characteristics .nonrelativistic T f₀ f)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T) (z : Phase) :
    ENNReal.ofReal ‖(Z.flow t z).2 - (Z.flow s z).2‖ ≤
      ∫⁻ u in Set.Icc s t, ENNReal.ofReal ‖electricField f u (Z.flow u z).1‖ := by
  have htime : ∀ u ∈ Set.Icc s t, u ∈ times T := by
    intro u hu
    exact ⟨le_trans hs hu.1, lt_of_le_of_lt hu.2 ht⟩
  have hcpos : ContinuousOn (fun u => (Z.flow u z).1) (Set.Icc s t) := by
    intro u hu
    exact ((Z.position u (htime u hu) z).mono (fun v hv => le_trans hs hv.1)).continuousWithinAt
  have hcmom : ContinuousOn (fun u => (Z.flow u z).2) (Set.Icc s t) := by
    intro u hu
    exact ((Z.momentum u (htime u hu) z).mono (fun v hv => le_trans hs hv.1)).continuousWithinAt
  have hcfield : ContinuousOn (fun u => electricField f u (Z.flow u z).1) (Set.Icc s t) := by
    apply (hf.field_continuous t ⟨le_trans hs hst, ht⟩).comp (continuousOn_id.prodMk hcpos)
    intro u hu
    exact ⟨le_trans hs hu.1, hu.2⟩
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hst hcmom
    (fun u hu => (Z.momentum u ⟨le_trans hs hu.1.le, lt_trans hu.2 ht⟩ z).mono
      (fun v hv => le_trans (le_trans hs hu.1.le) hv.le))
    (hcfield.intervalIntegrable_of_Icc hst)
  have heq : (∫ u in Set.Icc s t, electricField f u (Z.flow u z).1) =
      (Z.flow t z).2 - (Z.flow s z).2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hst]
    exact hFTC
  rw [← heq]
  simpa only [ofReal_norm] using
    (enorm_integral_le_lintegral_enorm (μ := volume.restrict (Set.Icc s t))
      (fun u => electricField f u (Z.flow u z).1))

/-- MANDATORY_LOGIC: use ONE epsilon from Prop5.4 on the entire interval. -/
theorem rel_crossings_time_gap {W f₀ T f} (h₀ : InitialData W f₀)
    (hf : LocalClassical W .relativistic f₀ T f) (Z : Characteristics .relativistic T f₀ f)
    (R : ℝ) (D : RelCrossings Z R) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      (logWeight (dyadicLevel R (n+1)))⁻¹ < D.hit (n+1) - D.hit n := by
  obtain ⟨ε, hε, hest⟩ := proposition_5_4 W f₀ T f h₀ hf Z
  have hR : 0 < R := by linarith [D.radius]
  have hdy : Tendsto (fun n : ℕ => dyadicLevel R n) atTop atTop := by
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const hR
  have he : ∀ᶠ n : ℕ in atTop, ε (dyadicLevel R n) < 1/4 :=
    (hε.comp hdy).eventually_lt_const (by norm_num)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 he
  refine ⟨n₀, fun n hn => ?_⟩
  let P := dyadicLevel R (n+1)
  have hsmall : ε P < 1/4 := hn₀ (n+1) (by omega)
  have hP : 4 ≤ P := by
    have hp : (1 : ℝ) ≤ 2 ^ (n+1) := one_le_pow₀ (by norm_num)
    dsimp [P, dyadicLevel]
    nlinarith [D.radius]
  have hs : 0 ≤ D.start n := le_trans (D.time n).1 (D.window n).1
  have hst := (D.window n).2
  have hτ : 0 ≤ D.hit (n+1) - D.start n := sub_nonneg.2 hst
  by_contra hg
  have hshort : D.hit (n+1) - D.start n ≤ (logWeight P)⁻¹ := by
    have := le_of_not_gt hg
    dsimp [P] at *
    linarith [(D.window n).1]
  have hend : D.start n + (D.hit (n+1) - D.start n) = D.hit (n+1) := by ring
  have hi := hest P hP (D.start n) (D.hit (n+1) - D.start n) hs hτ
  rw [hend] at hi
  have hi := hi (D.time (n+1)).2 (by rw [D.level])
    (D.label n) (D.high n) hshort
  have hv := rel_characteristic_variation hf Z (D.start n) (D.hit (n+1)) hs hst
    (D.time (n+1)).2 (D.label n)
  have hgain := D.gain n
  have hpos : 0 < gamma (Z.flow (D.hit (n+1)) (D.label n)).2 -
      gamma (Z.flow (D.start n) (D.label n)).2 := by
    change P / 4 < _ at hgain
    linarith
  have hreal := ENNReal.ofReal_le_ofReal_iff'.1 (hv.trans hi)
  rcases hreal with hreal | hreal
  · have hmul : P * ε P < P / 4 := by nlinarith
    change P / 4 < _ at hgain
    linarith
  · linarith

/-- MANDATORY_LOGIC: finite-lifespan unboundedness -> crossings -> gaps -> contradiction. -/
theorem relativistic_no_finite_lifespan (W : Weights) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀) (M : MaximalTrajectory W .relativistic f₀) :
    M.lifespan = ⊤ := by
  by_contra hfinite
  let T : ℝ := M.lifespan.toReal
  have hT : 0 < T := ENNReal.toReal_pos (ne_of_gt M.positive) hfinite
  have hL : M.lifespan = ENNReal.ofReal T := (ENNReal.ofReal_toReal hfinite).symm
  have hu := finite_lifespan_unbounded_increment W .relativistic f₀ h₀
    (proposition_2_1 W) M T hT hL
  change (⨆ S : times T, energyIncrement (M.finite_characteristics T hT hL) S) = ⊤ at hu
  obtain ⟨R, ⟨D⟩⟩ := rel_crossings_extract h₀ (M.finite_local T hT hL)
    (M.finite_characteristics T hT hL) hu
  obtain ⟨n₀, hgap⟩ := rel_crossings_time_gap h₀ (M.finite_local T hT hL)
    (M.finite_characteristics T hT hL) R D
  exact dyadic_gap_contradiction R 1 T (by have := D.radius; linarith)
    (by norm_num) D.hit D.time n₀ (by simpa only [one_div] using hgap)

/-- TECHNICAL: finite-mass full-active admissibility, not available for arbitrary data. -/
theorem finite_mass_full_active (W : Weights) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀) (hm : (∫⁻ z : Phase, ENNReal.ofReal (f₀ z)) < ⊤) :
    ∃ C₀ F M : ℝ, 0 ≤ C₀ ∧ 0 ≤ F ∧ 0 ≤ M ∧
      ∀ T f, LocalClassical W .nonrelativistic f₀ T f →
      ∀ Z : Characteristics .nonrelativistic T f₀ f,
      ∃ A : ActivePopulation W f₀ T f Z C₀ F M 0, A.labels = Set.univ := by
  obtain ⟨C, hC, hbound⟩ := h₀.2.2
  have hbr : ∀ x : Space, 1 ≤ bracket x := by
    intro x
    unfold bracket
    apply (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by positivity)).2
    nlinarith [sq_nonneg ‖x‖]
  have hsp : ∀ x, 0 ≤ spatialWeight W x ∧ spatialWeight W x ≤ 1 := by
    intro x
    have hb := hbr x
    have hl : 1 ≤ logWeight (bracket x) := by
      dsimp [logWeight]
      linarith [Real.log_nonneg hb]
    have h1 := Real.rpow_le_one_of_one_le_of_nonpos hb (by linarith [W.a_gt] : -W.a ≤ 0)
    have h2 := Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr W.sigma_nonneg)
    have hp1 := Real.rpow_nonneg (by linarith : 0 ≤ bracket x) (-W.a)
    have hp2 := Real.rpow_nonneg (by linarith : 0 ≤ logWeight (bracket x)) (-W.sigma)
    exact ⟨mul_nonneg hp1 hp2, mul_le_one₀ h1 hp2 h2⟩
  have hmp : ∀ p, 0 ≤ momentumWeight W p ∧ momentumWeight W p ≤ 1 := by
    intro p
    exact ⟨Real.rpow_nonneg (by have := hbr p; dsimp [gamma]; linarith) _,
      Real.rpow_le_one_of_one_le_of_nonpos (hbr p) (by linarith [W.b_gt])⟩
  have hval : ∀ z, f₀ z ≤ firstOrderSize f₀ z := by
    intro z
    exact (le_abs_self _).trans (by
      dsimp [firstOrderSize]
      have h1 : 0 ≤ ∑ i : Fin 3, |fderiv ℝ f₀ z (basis i, 0)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have h2 : 0 ≤ ∑ i : Fin 3, |fderiv ℝ f₀ z (0, basis i)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      linarith)
  have henv : ∀ z, f₀ z ≤ C * momentumWeight W z.2 := by
    intro z
    calc
      f₀ z ≤ firstOrderSize f₀ z := hval z
      _ ≤ C * spatialWeight W z.1 * momentumWeight W z.2 := hbound z
      _ ≤ C * momentumWeight W z.2 :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC (hsp z.1).2) (hmp z.2).1
  refine ⟨C, C, (∫⁻ z : Phase, ENNReal.ofReal (f₀ z)).toReal, hC, hC,
    ENNReal.toReal_nonneg, ?_⟩
  intro T f hf Z
  refine ⟨{ labels := Set.univ
            measurable := MeasurableSet.univ
            initial_envelope := ?_
            initial_bound := ?_
            mass_bound := ?_
            remainder_bound := ?_ }, rfl⟩
  · simpa using henv
  · intro z
    exact (henv z).trans (mul_le_of_le_one_right hC (hmp z.2).2)
  · simp only [Set.indicator_univ]
    rw [ENNReal.ofReal_toReal hm.ne]
  · intro t ht x
    have heq : f t = population Z Set.univ t := by
      funext y
      simpa [population] using Z.transport t ht ((Z.flow t).symm y)
    have hfield : electricField f t x = electricField (population Z Set.univ) t x := by
      unfold electricField density
      simp only [heq]
    rw [hfield, sub_self, norm_zero]

/-- MANDATORY_LOGIC: apply Lemma6.3 impulse + FTC on first-hit windows. -/
theorem nr_crossings_time_gap {W f₀ T f} (h₀ : InitialData W f₀)
    (hf : LocalClassical W .nonrelativistic f₀ T f)
    (Z : Characteristics .nonrelativistic T f₀ f) (R : ℝ) (D : NRCrossings Z R)
    (C₀ F M : ℝ) (hC : 0 ≤ C₀) (hF : 0 ≤ F) (hM : 0 ≤ M)
    (A : ActivePopulation W f₀ T f Z C₀ F M 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ n,
      c / logWeight (dyadicLevel R (n+1)) < D.hit (n+1) - D.hit n := by
  obtain ⟨ε, hε, impulse⟩ := lemma_6_3_impulse W.b W.b_gt C₀ F M 0 hC hF hM (le_refl 0)
  refine ⟨ε, hε, ?_⟩
  intro n
  by_contra hgap
  have hshort : D.hit (n+1) - D.hit n ≤ ε / logWeight (dyadicLevel R (n+1)) := le_of_not_gt hgap
  have hp : 2 ≤ dyadicLevel R (n+1) := by
    have hpow : (1 : ℝ) ≤ 2 ^ (n+1) := one_le_pow₀ (by norm_num)
    dsimp [dyadicLevel]
    nlinarith [D.radius]
  have hs : 0 ≤ D.start n := le_trans (D.time n).1 (D.window n).1
  have hst := (D.window n).2
  have ht := (D.time (n+1)).2
  have hbound : ∀ τ ∈ Set.Icc (D.start n) (D.hit (n+1)),
      momentumIncrement Z τ ≤ ENNReal.ofReal (dyadicLevel R (n+1)) := by
    intro τ hτ
    rw [← D.level (n+1)]
    unfold momentumIncrement
    refine iSup_le fun z => iSup_le fun u => ?_
    exact le_iSup_of_le z (le_iSup_of_le ⟨u.1, u.2.1, le_trans u.2.2 hτ.2⟩ le_rfl)
  have hsmall : D.hit (n+1) - D.start n ≤ ε / logWeight (dyadicLevel R (n+1)) := by
    linarith [(D.window n).1]
  have hi := impulse W rfl f₀ T f h₀ hf Z A (dyadicLevel R (n+1)) hp
    (D.start n) (D.hit (n+1)) hs hst ht hbound hsmall (D.label n)
  have hv := nr_characteristic_variation hf Z (D.start n) (D.hit (n+1)) hs hst ht (D.label n)
  have hg := D.gain n
  have hreal : dyadicLevel R (n+1) / 8 <
      ‖(Z.flow (D.hit (n+1)) (D.label n)).2 - (Z.flow (D.start n) (D.label n)).2‖ := by
    linarith
  have hen : ENNReal.ofReal (dyadicLevel R (n+1) / 8) <
      ENNReal.ofReal ‖(Z.flow (D.hit (n+1)) (D.label n)).2 - (Z.flow (D.start n) (D.label n)).2‖ := by
    exact ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨hreal, by linarith⟩
  exact (not_lt_of_ge hv) (lt_trans hi hen)

/-- MANDATORY_LOGIC: finite mass only here; arbitrary mass uses the cutoff limit below. -/
theorem nr_finite_mass_no_finite_lifespan (W : Weights) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀) (hm : (∫⁻ z : Phase, ENNReal.ofReal (f₀ z)) < ⊤)
    (M : MaximalTrajectory W .nonrelativistic f₀) : M.lifespan = ⊤ := by
  by_contra hfinite
  let T := M.lifespan.toReal
  have hT : 0 < T := ENNReal.toReal_pos (ne_of_gt M.positive) hfinite
  have hL : M.lifespan = ENNReal.ofReal T :=
    (ENNReal.ofReal_toReal hfinite).symm
  let Z := M.finite_characteristics T hT hL
  have hf := M.finite_local T hT hL
  have hu : (⨆ S : times T, momentumIncrement Z S) = ⊤ := by
    simpa only [increment] using
      (finite_lifespan_unbounded_increment W .nonrelativistic f₀ h₀
        (proposition_6_1 W) M T hT hL)
  obtain ⟨R, ⟨D⟩⟩ := nr_crossings_extract h₀ hf Z hu
  obtain ⟨C₀, F, mass, hC, hF, hmass, hactive⟩ :=
    finite_mass_full_active W f₀ h₀ hm
  obtain ⟨A, _hlabels⟩ := hactive T M.solution hf Z
  obtain ⟨c, hc, hgap⟩ := nr_crossings_time_gap h₀ hf Z R D C₀ F mass hC hF hmass A
  exact dyadic_gap_contradiction R c T (by linarith [D.radius]) hc D.hit D.time 0
    (fun n _ => hgap n)

/-- MANDATORY_LOGIC: top lifespan yields each finite-mass positive prefix. -/
theorem nr_finite_mass_finite_horizon_exists (W : Weights) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀) (hm : (∫⁻ z : Phase, ENNReal.ofReal (f₀ z)) < ⊤)
    (T : ℝ) (hT : 0 < T) :
    ∃ f : Distribution, LocalClassical W .nonrelativistic f₀ T f := by
  obtain ⟨M⟩ := maximal_trajectory_exists W .nonrelativistic f₀ h₀ (proposition_6_1 W)
  have hL := nr_finite_mass_no_finite_lifespan W f₀ h₀ hm M
  refine ⟨M.solution, M.prefix_local T hT ?_⟩
  rw [hL]
  exact ENNReal.ofReal_lt_top

/-- TECHNICAL cutoff choice and admissibility; uniform bound in ORIGINAL weights. -/
theorem cutoff_exists : Nonempty Cutoff := by
  refine ⟨{ chi := fun r => Real.smoothTransition (2-r)
            smooth := by
              simpa only [Function.comp_def, id_eq] using
                (contDiff_all_iff_nat.2 (fun n =>
                  (Real.smoothTransition.contDiff (n := n)).comp
                    (contDiff_const.sub contDiff_id : ContDiff ℝ n (fun r : ℝ => 2-r))) ⊤)
            nonneg := ?_
            le_one := ?_
            decreasing := ?_
            one := ?_
            zero := ?_ }⟩
  · intro r hr
    exact Real.smoothTransition.nonneg _
  · intro r hr
    exact Real.smoothTransition.le_one _
  · intro a ha b hb hab
    exact Real.smoothTransition.monotone (by linarith)
  · intro r hr
    exact Real.smoothTransition.one_of_one_le (by linarith [hr.2])
  · intro r hr
    exact Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem radial_c1 (χ : Cutoff) (hc : ContDiff ℝ 1 χ.chi) (R : ℝ) (hR : 0 < R) :
    ContDiff ℝ 1 (fun z : Phase => χ.chi (‖z.1‖ / R)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z.1 = 0
  · have he : (fun q : Phase => χ.chi (‖q.1‖ / R)) =ᶠ[𝓝 z] (fun _ => (1 : ℝ)) := by
      have hev : ∀ᶠ q : Phase in 𝓝 z, ‖q.1‖ < R := by
        exact (continuous_norm.comp continuous_fst).continuousAt.eventually_lt_const
          (by simpa [hz] using hR)
      filter_upwards [hev] with q hq
      exact χ.one _ ⟨div_nonneg (norm_nonneg _) hR.le,
        (div_le_one hR).2 hq.le⟩
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact hc.contDiffAt.comp z ((contDiffAt_fst.norm ℝ hz).div_const R)

private theorem finite_mass (W : Weights) (χ : Cutoff) (f₀ : Phase → ℝ)
    (hc : ContDiff ℝ 1 χ.chi) (hf : ContDiff ℝ 1 f₀)
    (hn : ∀ z, 0 ≤ f₀ z) (C : ℝ) (hC : 0 ≤ C)
    (he : ∀ z, f₀ z ≤ C * momentumWeight W z.2)
    (R : ℝ) (hR : 0 < R) :
    (∫⁻ z : Phase, ENNReal.ofReal (truncatedData χ f₀ R z)) < ⊤ := by
  have hx : Integrable (fun x : Space => (Metric.closedBall (0 : Space) (2*R)).indicator (fun _ => C) x) := by
    apply (integrable_indicator_iff measurableSet_closedBall).2
    exact continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hp : Integrable (momentumWeight W) := by
    change Integrable (fun p : Space => gamma p ^ (-W.b))
    simpa [HFM.Static.L, momentumWeight, HFM.Static.γ] using
      HFM.Static.polynomial_log_tail_integrable W.b 0 W.b_gt (by norm_num)
  have hdom := hx.mul_prod hp
  have hnn : ∀ z, 0 ≤ truncatedData χ f₀ R z := by
    intro z
    exact mul_nonneg (χ.nonneg _ (div_nonneg (norm_nonneg _) hR.le)) (hn z)
  have hi : Integrable (truncatedData χ f₀ R) := by
    apply hdom.mono' (((radial_c1 χ hc R hR).mul hf).continuous.aestronglyMeasurable)
    filter_upwards [] with z
    rw [Real.norm_eq_abs]
    change |truncatedData χ f₀ R z| ≤ _
    rw [abs_of_nonneg (hnn z)]
    by_cases hz : z.1 ∈ Metric.closedBall (0 : Space) (2*R)
    · rw [Set.indicator_of_mem hz]
      exact (mul_le_of_le_one_left (hn z)
        (χ.le_one _ (div_nonneg (norm_nonneg _) hR.le))).trans (he z)
    · have hz' : 2 ≤ ‖z.1‖ / R := by
        have : 2*R < ‖z.1‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        exact (le_div_iff₀ hR).2 this.le
      simp [truncatedData, χ.zero _ hz', Set.indicator_of_notMem hz]
  exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn)).1 hi.hasFiniteIntegral

private theorem size_add (f g : Phase → ℝ) (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (z : Phase) :
    firstOrderSize (fun q => f q + g q) z ≤ firstOrderSize f z + firstOrderSize g z := by
  have hd : fderiv ℝ (fun q => f q + g q) z = fderiv ℝ f z + fderiv ℝ g z :=
    fderiv_add (hf.differentiable (by norm_num)).differentiableAt
      (hg.differentiable (by norm_num)).differentiableAt
  have h1 : (∑ i : Fin 3, |fderiv ℝ (fun q => f q + g q) z (basis i, 0)|) ≤
      (∑ i : Fin 3, |fderiv ℝ f z (basis i, 0)|) +
      (∑ i : Fin 3, |fderiv ℝ g z (basis i, 0)|) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => by simpa [hd] using abs_add_le (fderiv ℝ f z (basis i, 0)) (fderiv ℝ g z (basis i, 0)))
  have h2 : (∑ i : Fin 3, |fderiv ℝ (fun q => f q + g q) z (0, basis i)|) ≤
      (∑ i : Fin 3, |fderiv ℝ f z (0, basis i)|) +
      (∑ i : Fin 3, |fderiv ℝ g z (0, basis i)|) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => by simpa [hd] using abs_add_le (fderiv ℝ f z (0, basis i)) (fderiv ℝ g z (0, basis i)))
  dsimp [firstOrderSize]
  linarith [abs_add_le (f z) (g z)]

theorem cutoff_admissible (W : Weights) (χ : Cutoff) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ,
      InitialData W (truncatedData χ f₀ (N+1)) ∧
      (∫⁻ z : Phase, ENNReal.ofReal (truncatedData χ f₀ (N+1) z)) < ⊤ ∧
      ∀ z, firstOrderSize (truncatedData χ f₀ (N+1)) z ≤
        B * spatialWeight W z.1 * momentumWeight W z.2 := by
  obtain ⟨C, hC, hbound⟩ := h₀.2.2
  obtain ⟨A, hA, herr⟩ := radial_cutoff_error_firstOrder_tail W χ f₀ h₀
  have hc : ContDiff ℝ 1 χ.chi := χ.smooth.of_le (by simp)
  have hbr : ∀ x : Space, 1 ≤ bracket x := by
    intro x
    unfold bracket
    apply (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by positivity)).2
    nlinarith [sq_nonneg ‖x‖]
  have hsp : ∀ x, 0 ≤ spatialWeight W x ∧ spatialWeight W x ≤ 1 := by
    intro x
    have hb := hbr x
    have hl : 1 ≤ logWeight (bracket x) := by
      dsimp [logWeight]
      linarith [Real.log_nonneg hb]
    have h1 := Real.rpow_le_one_of_one_le_of_nonpos hb (by linarith [W.a_gt] : -W.a ≤ 0)
    have h2 := Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr W.sigma_nonneg)
    have hp1 := Real.rpow_nonneg (by linarith : 0 ≤ bracket x) (-W.a)
    have hp2 := Real.rpow_nonneg (by linarith : 0 ≤ logWeight (bracket x)) (-W.sigma)
    exact ⟨mul_nonneg hp1 hp2, mul_le_one₀ h1 hp2 h2⟩
  have hmp : ∀ p, 0 ≤ momentumWeight W p := by
    intro p
    exact Real.rpow_nonneg (by have := hbr p; dsimp [gamma]; linarith) _
  have henv : ∀ z, f₀ z ≤ C * momentumWeight W z.2 := by
    intro z
    have hval : f₀ z ≤ firstOrderSize f₀ z := by
      apply (le_abs_self _).trans
      dsimp [firstOrderSize]
      have h1 : 0 ≤ ∑ i : Fin 3, |fderiv ℝ f₀ z (basis i, 0)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have h2 : 0 ≤ ∑ i : Fin 3, |fderiv ℝ f₀ z (0, basis i)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      linarith
    exact (hval.trans (hbound z)).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC (hsp z.1).2) (hmp z.2))
  refine ⟨A+C, add_nonneg hA hC, ?_⟩
  intro N
  have hN : (1 : ℝ) ≤ (N : ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hNp : (0 : ℝ) < (N : ℝ)+1 := by linarith
  have htr : ContDiff ℝ 1 (truncatedData χ f₀ (N+1)) :=
    (radial_c1 χ hc _ hNp).mul h₀.1
  have hnn : ∀ z, 0 ≤ truncatedData χ f₀ (N+1) z := by
    intro z
    exact mul_nonneg (χ.nonneg _ (div_nonneg (norm_nonneg _) hNp.le)) (h₀.2.1 z)
  have hsize : ∀ z, firstOrderSize (truncatedData χ f₀ (N+1)) z ≤
      (A+C) * spatialWeight W z.1 * momentumWeight W z.2 := by
    intro z
    have ht := size_add (fun q => truncatedData χ f₀ (N+1) q - f₀ q) f₀ (htr.sub h₀.1) h₀.1 z
    simp only [sub_add_cancel] at ht
    have he := herr ((N : ℝ)+1) hN z
    have he' : firstOrderSize (fun q => truncatedData χ f₀ (N+1) q - f₀ q) z ≤
        A * spatialWeight W z.1 * momentumWeight W z.2 := by
      apply he.trans
      split_ifs
      · exact mul_nonneg (mul_nonneg hA (hsp z.1).1) (hmp z.2)
      · exact le_rfl
    calc
      _ ≤ firstOrderSize (fun q => truncatedData χ f₀ (N+1) q - f₀ q) z + firstOrderSize f₀ z := ht
      _ ≤ A * spatialWeight W z.1 * momentumWeight W z.2 + C * spatialWeight W z.1 * momentumWeight W z.2 := add_le_add he' (hbound z)
      _ = _ := by ring
  exact ⟨⟨htr, hnn, A+C, add_nonneg hA hC, hsize⟩,
    finite_mass W χ f₀ hc h₀.1 h₀.2.1 C hC henv _ hNp, hsize⟩


/-- TECHNICAL: local C1 datum convergence with the explicit weak-weight rate.
The logarithmic original weight is never replaced in InitialData or the limit. -/
theorem cutoff_initial_weak_C1 (W : Weights) (χ : Cutoff) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀) (α : ℝ) (hα : 1 < α) (hαa : α < min W.a 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∀ z,
      firstOrderSize (fun q => truncatedData χ f₀ (N+1) q - f₀ q) z ≤
        C * (N+1 : ℝ) ^ (α-W.a) *
          bracket z.1 ^ (-α) * momentumWeight W z.2 := by
  obtain ⟨A, hA, htail⟩ := radial_cutoff_error_firstOrder_tail W χ f₀ h₀
  refine ⟨A, hA, ?_⟩
  intro N z
  have hL : (1 : ℝ) ≤ N+1 := by have := Nat.cast_nonneg (α := ℝ) N; linarith
  have hLp : (0 : ℝ) < N+1 := by linarith
  have hb1 : 1 ≤ bracket z.1 := by
    dsimp [bracket]
    exact (Real.le_sqrt (by norm_num) (by nlinarith [sq_nonneg ‖z.1‖])).2 (by nlinarith [sq_nonneg ‖z.1‖])
  have hbp : 0 < bracket z.1 := by linarith
  have hmp : 0 ≤ momentumWeight W z.2 := by unfold momentumWeight gamma bracket; positivity
  have ht := htail (N+1) hL z
  by_cases hz : ‖z.1‖ ≤ (N+1 : ℝ)
  · rw [if_pos hz] at ht
    exact ht.trans (by positivity)
  · rw [if_neg hz] at ht
    have hnorm : ‖z.1‖ ≤ bracket z.1 := by
      dsimp [bracket]
      exact (Real.le_sqrt (norm_nonneg _) (by positivity)).2 (by nlinarith)
    have hLb : (N+1 : ℝ) ≤ bracket z.1 := (le_of_lt (lt_of_not_ge hz)).trans hnorm
    have hexp : α-W.a ≤ 0 := by have := (lt_min_iff.mp hαa).1; linarith
    have hpower : bracket z.1 ^ (α-W.a) ≤ (N+1 : ℝ) ^ (α-W.a) :=
      Real.rpow_le_rpow_of_nonpos hLp hLb hexp
    have hlog : logWeight (bracket z.1) ^ (-W.sigma) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos
        (by unfold logWeight; linarith [Real.log_nonneg hb1]) (neg_nonpos.mpr W.sigma_nonneg)
    have hs : spatialWeight W z.1 ≤ (N+1 : ℝ) ^ (α-W.a) * bracket z.1 ^ (-α) := by
      unfold spatialWeight
      calc
        _ ≤ bracket z.1 ^ (-W.a) * 1 := mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = bracket z.1 ^ (α-W.a) * bracket z.1 ^ (-α) := by
          rw [mul_one, ← Real.rpow_add hbp]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hpower (by positivity)
    calc
      _ ≤ A * spatialWeight W z.1 * momentumWeight W z.2 := ht
      _ ≤ A * ((N+1 : ℝ) ^ (α-W.a) * bracket z.1 ^ (-α)) * momentumWeight W z.2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hA) hmp
      _ = _ := by ring

/-- An actual family of already existing finite-mass cutoff solutions, not a
self-referential active-label construction. No uniform total mass is asserted. -/
structure CutoffFamily (W : Weights) (χ : Cutoff) (f₀ : Phase → ℝ) (T : ℝ) where
  solution : ℕ → Distribution
  classical : ∀ N : ℕ, LocalClassical W .nonrelativistic (truncatedData χ f₀ (N+1)) T (solution N)
  characteristics : ∀ N : ℕ, Characteristics .nonrelativistic T
    (truncatedData χ f₀ (N+1)) (solution N)

/-- MANDATORY_LOGIC: local maximal construction + finite-mass result for each cutoff. -/
theorem cutoff_family_exists (W : Weights) (χ : Cutoff) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀) (T : ℝ) (hT : 0 < T) :
    Nonempty (CutoffFamily W χ f₀ T) := by
  classical
  obtain ⟨B, hB, hadm⟩ := cutoff_admissible W χ f₀ h₀
  have hex : ∀ N : ℕ, ∃ f : Distribution,
      LocalClassical W .nonrelativistic (truncatedData χ f₀ (N+1)) T f := by
    intro N
    exact nr_finite_mass_finite_horizon_exists W _ (hadm N).1 (hadm N).2.1 T hT
  choose sol hsol using hex
  have hchar : ∀ N : ℕ, ∃ Z : Characteristics .nonrelativistic T
      (truncatedData χ f₀ (N+1)) (sol N), True := by
    intro N
    obtain ⟨Z, hZ⟩ := classical_characteristics W .nonrelativistic _ T (sol N)
      (hadm N).1 (hsol N)
    exact ⟨Z, trivial⟩
  choose char hchar using hchar
  exact ⟨{ solution := sol, classical := hsol, characteristics := char }⟩

/-- MANDATORY_LOGIC: numbered Lemma6.4 on a fixed horizon, constants before N.
This bounds momentum increments, never the total cutoff masses. -/
theorem cutoff_uniform_momentum {W χ f₀ T} (h₀ : InitialData W f₀)
    (A : CutoffFamily W χ f₀ T) (H : ℝ) (hH : 0 ≤ H) (hHT : H < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N, momentumIncrement (A.characteristics N) H ≤ ENNReal.ofReal C := by
  obtain ⟨B, hB, hbound⟩ := h₀.2.2
  obtain ⟨R₀, C, hR₀, hC, hlemma⟩ := lemma_6_4 W χ B hB H hH
  refine ⟨C, hC, ?_⟩
  intro N
  have hN : (1 : ℝ) ≤ (N : ℝ) + 1 := by exact le_add_of_nonneg_left (Nat.cast_nonneg N)
  exact ((hlemma f₀ h₀ hbound).2 ((N : ℝ) + 1) hN T hHT
    (A.solution N) (A.classical N) (A.characteristics N)).2.2

/-- Original-weight and field controls with the regularity needed by the limit.
A compact spatial modulus is explicit; bounded first derivatives alone are not
asserted to imply their uniform convergence. -/
structure OriginalSlabControl {W χ f₀ T} (A : CutoffFamily W χ f₀ T) (H : ℝ) where
  bound : ℝ
  nonneg : 0 ≤ bound
  weighted : ∀ N t, t ∈ Set.Icc 0 H → ∀ z,
    firstOrderSize (A.solution N t) z ≤ bound * transportedWeight W .nonrelativistic t z
  fields : ∀ N t, t ∈ Set.Icc 0 H → ∀ x,
    ‖electricField (A.solution N) t x‖ ≤ bound ∧
    ‖spatialFieldDerivative (A.solution N) t x‖ ≤ bound
  derivative_modulus : ∀ R ε : ℝ, 0 ≤ R → 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ N s t x y, s ∈ Set.Icc 0 H → t ∈ Set.Icc 0 H →
      ‖x‖ ≤ R → ‖y‖ ≤ R → |s-t| + ‖x-y‖ < δ →
      ‖spatialFieldDerivative (A.solution N) s x -
        spatialFieldDerivative (A.solution N) t y‖ < ε

open HFM.F05 HFM.F05WeightLogDisplacement
private theorem variable_pullback (W : Weights) (F : F04Flow.GlobalField Phase)
    (hdF : ∀ t : ℝ, Differentiable ℝ (F.toFun t))
    (hDF : Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2))
    (J : NNReal) (hJ : ∀ t z, ‖fderiv ℝ (F.toFun t) z‖ ≤ (J : ℝ))
    (f₀ : Phase → ℝ) (hf₀ : ContDiff ℝ 1 f₀)
    (M₀ V P K : ℝ) (hM₀ : 0 ≤ M₀) (hV : 0 ≤ V) (hP : 0 ≤ P)
    (hinit : ∀ z, |f₀ z| + ‖fderiv ℝ f₀ z‖ ≤ M₀ * phaseWeight W z)
    (hval : ∀ u z, ‖F.toFun u z‖ ≤ V)
    (hweight : ∀ z y, phaseWeight W y ≤ Real.exp (K*‖y-z‖) * phaseWeight W z)
    (hK : 0 ≤ K) (t : ℝ) (ht0 : 0 ≤ t)
    (b : ℝ → ℝ) (hb : IntervalIntegrable b volume 0 t)
    (hbn : ∀ u ∈ Set.Icc 0 t, 0 ≤ b u)
    (hDb : ∀ u ∈ Set.Icc 0 t, ∀ z, ‖fderiv ℝ (F.toFun u) z‖ ≤ P*(1+b u)) :
    ∀ z, |prescribedTransport F f₀ t z| + ‖fderiv ℝ (prescribedTransport F f₀ t) z‖ ≤
      M₀ * Real.exp ((K*V+P)*(t+∫ u in (0:ℝ)..t, b u)) * phaseWeight W z := by
  intro z
  have hdisp : ‖F04Flow.flow F 0 t z-z‖ ≤ V*t := by
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Set.univ) (f := fun u => F04Flow.flow F u t z)
      (f' := fun u => F.toFun u (F04Flow.flow F u t z))
      (fun u _ => ((F04Flow.flow_trajectory F t z).2 u).hasDerivWithinAt)
      (fun u _ => hval u _) convex_univ (Set.mem_univ t) (Set.mem_univ 0)
    simpa only [F04Flow.flow_initial, zero_sub, norm_neg, Real.norm_eq_abs,
      abs_of_nonneg ht0] using hh
  have hw' : phaseWeight W (F04Flow.flow F 0 t z) ≤
      Real.exp (K*V*t) * phaseWeight W z :=
    (hweight z _).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith)) ((phaseWeight_positive_contDiff W).2 z).le)
  obtain ⟨hcoeff,hflow⟩ := F04InitialDerivative.hasFDerivAt_flow_initial F hdF hDF J hJ t
  let D := F04InitialDerivative.variational F t J hcoeff hJ 0 z
  have hd : HasFDerivAt (fun y : Phase => F04Flow.flow F 0 t y) D z := hflow 0 z
  have hn : ‖D‖ ≤ Real.exp (P*(t+∫ u in (0:ℝ)..t, b u)) := by
    let A := F04InitialDerivative.coefficient F t z
    let U := Classical.choose (F04Variation.linear_variational_IVP A (hcoeff z) J
      (fun u => hJ u (F04Flow.flow F u t z)) t)
    have hU := Classical.choose_spec (F04Variation.linear_variational_IVP A (hcoeff z) J
      (fun u => hJ u (F04Flow.flow F u t z)) t)
    have hbi : IntervalIntegrable (fun u => P*(1+b u)) volume 0 t :=
      ((intervalIntegrable_const (c := (1:ℝ))).add hb).const_mul P
    have hh := VariationalIntegral.backward_variational_integral_bound 0 t ht0 A U
      (hcoeff z) hU.1 hU.2.1 (fun u _ => hU.2.2.1 u)
      (fun u => P*(1+b u)) hbi (fun u hu => mul_nonneg hP (by linarith [hbn u hu]))
      (fun u hu => hDb u hu (F04Flow.flow F u t z))
    have hi : (∫ u in (0:ℝ)..t, P*(1+b u)) = P*(t+∫ u in (0:ℝ)..t, b u) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const hb]
      simp
    simpa only [hi, D, F04InitialDerivative.variational, U, A] using hh
  have hchain := ((hf₀.differentiable (by norm_num)) (F04Flow.flow F 0 t z)).hasFDerivAt.comp z hd
  have hchain' : fderiv ℝ (prescribedTransport F f₀ t) z =
      (fderiv ℝ f₀ (F04Flow.flow F 0 t z)).comp D := hchain.fderiv
  have hIb : 0 ≤ ∫ u in (0:ℝ)..t, b u := intervalIntegral.integral_nonneg ht0 hbn
  have he1 : 1 ≤ Real.exp (P*(t+∫ u in (0:ℝ)..t, b u)) := Real.one_le_exp_iff.mpr (by positivity)
  have hlocal : |prescribedTransport F f₀ t z| + ‖fderiv ℝ (prescribedTransport F f₀ t) z‖ ≤
      M₀ * phaseWeight W (F04Flow.flow F 0 t z) *
        Real.exp (P*(t+∫ u in (0:ℝ)..t, b u)) := by
    rw [hchain']
    change |f₀ (F04Flow.flow F 0 t z)| + ‖_‖ ≤ _
    calc
      _ ≤ |f₀ (F04Flow.flow F 0 t z)| * Real.exp (P*(t+∫ u in (0:ℝ)..t, b u)) +
          ‖fderiv ℝ f₀ (F04Flow.flow F 0 t z)‖ * Real.exp (P*(t+∫ u in (0:ℝ)..t, b u)) :=
        add_le_add (le_mul_of_one_le_right (abs_nonneg _) he1)
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left hn (norm_nonneg _)))
      _ = (|f₀ (F04Flow.flow F 0 t z)| + ‖fderiv ℝ f₀ (F04Flow.flow F 0 t z)‖) *
          Real.exp (P*(t+∫ u in (0:ℝ)..t, b u)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hinit _) (Real.exp_pos _).le
  have hexp : Real.exp (K*V*t) * Real.exp (P*(t+∫ u in (0:ℝ)..t, b u)) ≤
      Real.exp ((K*V+P)*(t+∫ u in (0:ℝ)..t, b u)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (mul_nonneg hK hV) hIb])
  calc
    _ ≤ M₀ * (Real.exp (K*V*t)*phaseWeight W z) * Real.exp (P*(t+∫ u in (0:ℝ)..t, b u)) :=
      hlocal.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' hM₀) (Real.exp_pos _).le)
    _ = (M₀*phaseWeight W z) * (Real.exp (K*V*t)*Real.exp (P*(t+∫ u in (0:ℝ)..t, b u))) := by ring
    _ ≤ (M₀*phaseWeight W z) * Real.exp ((K*V+P)*(t+∫ u in (0:ℝ)..t, b u)) :=
      mul_le_mul_of_nonneg_left hexp (mul_nonneg hM₀ ((phaseWeight_positive_contDiff W).2 z).le)
    _ = _ := by ring
private theorem field_package (H : ℝ) (hH : 0 ≤ H) : ∃ C : ℝ, 0 < C ∧ ∀ (d : Dynamics) (E : ℝ → Space → Space) (B L : NNReal),
  F04PhaseClamp.PrescribedSlab H E B L →
  ∃ F : F04Flow.GlobalField Phase,
    (∀ (t : ℝ) (z : Phase), F.toFun t z = clampedFixedField d E H t z) ∧
    (∀ t ∈ Set.Icc 0 H, ∀ z : Phase, F.toFun t z = fixedField d E t z) ∧
    (∀ t : ℝ, ContDiff ℝ 1 (F.toFun t)) ∧
    Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) ∧
    (∀ (t : ℝ) (z : Phase), ‖fderiv ℝ (F.toFun t) z‖ ≤ C * (1 + (L : ℝ))) ∧
    (F.K : ℝ) ≤ C * (1 + (L : ℝ)) ∧
    (∀ (t : ℝ) (z : Phase), ‖F.toFun t z‖ ≤ C * (1 + (B : ℝ))) := by
  let C : ℝ := (1 + H) ^ 2
  have hC : 1 ≤ C := by dsimp [C]; nlinarith
  refine ⟨C, by linarith, ?_⟩
  intro d E B L hE
  have hc := F04PhaseClamp.clampTime_properties H hH
  have he := F04PhaseClamp.clampedField_properties H E B L hE
  let τ := F04PhaseClamp.clampTime H
  let e := F04PhaseClamp.clampedField E H
  have ht (t : ℝ) : |τ t| ≤ H := by
    rw [abs_of_nonneg (hc.2.1 t).1]
    exact (hc.2.1 t).2
  have hp (f : ℝ → Phase → Phase)
      (hf : Continuous (fun q : ℝ × Phase => f q.1 q.2))
      (hd : ∀ t, Differentiable ℝ (f t))
      (hD : Continuous (fun q : ℝ × Phase => fderiv ℝ (f q.1) q.2))
      (hn : ∀ t z, ‖fderiv ℝ (f t) z‖ ≤ C * (1 + (L : ℝ)))
      (hv : ∀ t z, ‖f t z‖ ≤ C * (1 + (B : ℝ)))
      (heq : ∀ t z, f t z = clampedFixedField d E H t z) :
      ∃ F : F04Flow.GlobalField Phase,
        (∀ t z, F.toFun t z = clampedFixedField d E H t z) ∧
        (∀ t ∈ Set.Icc 0 H, ∀ z, F.toFun t z = fixedField d E t z) ∧
        (∀ t, ContDiff ℝ 1 (F.toFun t)) ∧
        Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) ∧
        (∀ t z, ‖fderiv ℝ (F.toFun t) z‖ ≤ C * (1 + (L : ℝ))) ∧
        (F.K : ℝ) ≤ C * (1 + (L : ℝ)) ∧
        (∀ t z, ‖F.toFun t z‖ ≤ C * (1 + (B : ℝ))) := by
    let K : NNReal := ⟨C * (1 + (L : ℝ)), by positivity⟩
    have hlip (t : ℝ) : LipschitzWith K (f t) := by
      apply lipschitzWith_of_nnnorm_fderiv_le (hd t)
      intro z
      exact_mod_cast hn t z
    refine ⟨⟨f, hf, K, hlip⟩, heq, ?_, ?_, hD, hn, le_rfl, hv⟩
    · intro t htt z
      change f t z = _
      rw [heq, clampedFixedField, hc.2.2 t htt]
    · intro t
      exact contDiff_one_iff_fderiv.mpr ⟨hd t, hD.comp (continuous_const.prodMk continuous_id)⟩
  cases d with
  | relativistic =>
    let f := F04PhaseClamp.phaseField Dynamics.relativistic e
    have hd (t : ℝ) (z : Phase) := F04PhaseClamp.phaseField_hasFDerivAt Dynamics.relativistic e t (he.2.1 t) z
    have hj := F04PhaseClamp.phaseField_joint_continuity Dynamics.relativistic e he.1 he.2.2.1
    have hl := F04PhaseClamp.phaseField_lipschitz Dynamics.relativistic e L he.2.1 he.2.2.2.2.1
    apply hp f hj.1 (fun t z => (hd t z).1.differentiableAt)
    · convert hj.2 using 1
      funext q
      exact (hd q.1 q.2).2
    · intro t z
      rw [(hd t z).2]
      exact (hl.1 t z).trans (by
        change max (1 : ℝ) (L : ℝ) ≤ C * (1 + (L : ℝ))
        apply max_le <;> nlinarith [L.coe_nonneg])
    · intro t z
      apply max_le
      · exact (F04Velocity.norm_velocity_relativistic_le_one z.2).trans (by nlinarith [B.coe_nonneg])
      · exact (he.2.2.2.1 t z.1).trans (by nlinarith [B.coe_nonneg])
    · intro t z; rfl
  | nonrelativistic =>
    let S (t : ℝ) : Phase →L[ℝ] Space :=
      (ContinuousLinearMap.fst ℝ Space Space) + τ t • (ContinuousLinearMap.snd ℝ Space Space)
    let O (t : ℝ) : Space →L[ℝ] Phase :=
      ((-τ t) • ContinuousLinearMap.id ℝ Space).prod (ContinuousLinearMap.id ℝ Space)
    let f (t : ℝ) (z : Phase) : Phase := O t (e t (S t z))
    let D (t : ℝ) (z : Phase) : Phase →L[ℝ] Phase :=
      (O t).comp ((fderiv ℝ (e t) (S t z)).comp (S t))
    have hs : Continuous S := by
      exact continuous_const.add (hc.1.smul continuous_const)
    have ho : Continuous O := by
      exact (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := Space) (F := Space) (G := Space) ℝ).continuous.comp
        ((hc.1.neg.smul continuous_const).prodMk continuous_const)
    have hmap : Continuous (fun q : ℝ × Phase => (q.1, S q.1 q.2)) :=
      continuous_fst.prodMk ((hs.comp continuous_fst).clm_apply continuous_snd)
    have hfc : Continuous (fun q : ℝ × Phase => f q.1 q.2) :=
      (ho.comp continuous_fst).clm_apply (he.1.comp hmap)
    have hfd (t : ℝ) (z : Phase) : HasFDerivAt (f t) (D t z) z :=
      (O t).hasFDerivAt.comp z (((he.2.1 t) (S t z)).hasFDerivAt.comp z (S t).hasFDerivAt)
    have hDc : Continuous (fun q : ℝ × Phase => D q.1 q.2) :=
      (ho.comp continuous_fst).clm_comp ((he.2.2.1.comp hmap).clm_comp (hs.comp continuous_fst))
    have hsn (t : ℝ) : ‖S t‖ ≤ 1 + H := by
      calc
        ‖S t‖ ≤ ‖ContinuousLinearMap.fst ℝ Space Space‖ +
            ‖τ t • ContinuousLinearMap.snd ℝ Space Space‖ := norm_add_le _ _
        _ ≤ 1 + |τ t| * 1 := add_le_add (ContinuousLinearMap.norm_fst_le ..)
          (by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ..) (abs_nonneg _))
        _ ≤ 1 + H := by simpa using ht t
    have hon (t : ℝ) : ‖O t‖ ≤ 1 + H := by
      rw [ContinuousLinearMap.opNorm_prod]
      apply max_le
      · calc
          _ ≤ ‖-τ t‖ * ‖ContinuousLinearMap.id ℝ Space‖ := norm_smul_le _ _
          _ ≤ H * 1 := mul_le_mul (by simpa using ht t) (ContinuousLinearMap.norm_id_le) (norm_nonneg _) hH
          _ ≤ 1 + H := by linarith
      · exact (ContinuousLinearMap.norm_id_le).trans (by linarith)
    apply hp f hfc (fun t z => (hfd t z).differentiableAt)
    · convert hDc using 1
      funext q
      exact (hfd q.1 q.2).fderiv
    · intro t z
      rw [(hfd t z).fderiv]
      calc
        ‖D t z‖ ≤ ‖O t‖ * (‖fderiv ℝ (e t) (S t z)‖ * ‖S t‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ (1 + H) * ((L : ℝ) * (1 + H)) := mul_le_mul (hon t)
          (mul_le_mul (he.2.2.2.2.1 t (S t z)) (hsn t) (norm_nonneg _) L.coe_nonneg)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        _ ≤ C * (1 + (L : ℝ)) := by dsimp [C]; nlinarith [sq_nonneg (1 + H)]
    · intro t z
      calc
        ‖f t z‖ ≤ ‖O t‖ * ‖e t (S t z)‖ := (O t).le_opNorm _
        _ ≤ (1 + H) * (B : ℝ) := mul_le_mul (hon t) (he.2.2.2.1 t (S t z)) (norm_nonneg _) (by positivity)
        _ ≤ C * (1 + (B : ℝ)) := by dsimp [C]; nlinarith [B.coe_nonneg, mul_nonneg hH B.coe_nonneg]
    · intro t z
      rfl
private theorem transport_identity (W : Weights) (d : Dynamics) (f₀ : Phase → ℝ)
    (T : ℝ) (f : Distribution) (hf : LocalClassical W d f₀ T f)
    (t : ℝ) (ht : t ∈ times T) (F : F04Flow.GlobalField Phase)
    (hslab : ∀ u ∈ Set.Icc 0 t, ∀ z, F.toFun u z = fixedField d (electricField f) u z) :
    ∀ z, (match d with
      | .relativistic => f t z
      | .nonrelativistic => f t (z.1+t • z.2,z.2)) = prescribedTransport F f₀ t z := by
  intro z
  let Y (r : ℝ) : Phase := F04Flow.flow F r t z
  let P (r : ℝ) : Phase := match d with
    | .relativistic => Y r
    | .nonrelativistic => ((Y r).1+r • (Y r).2,(Y r).2)
  let q (r : ℝ) := f r (P r)
  have htime (r : ℝ) (hr : r ∈ Set.Icc 0 t) : r ∈ times T := ⟨hr.1,hr.2.trans_lt ht.2⟩
  have hY (r : ℝ) : HasDerivAt Y (F.toFun r (Y r)) r := (F04Flow.flow_trajectory F t z).2 r
  have hYc : Continuous Y := continuous_iff_continuousAt.mpr (fun r => (hY r).continuousAt)
  have hPc : Continuous P := by
    cases d with
    | relativistic => exact hYc
    | nonrelativistic => exact (hYc.fst.add (continuous_id.smul hYc.snd)).prodMk hYc.snd
  have hqc : ContinuousOn q (Set.Icc 0 t) :=
    hf.c1.continuousOn.comp (continuous_id.prodMk hPc).continuousOn (fun r hr => htime r hr)
  have hPd (r : ℝ) (hr : r ∈ Set.Icc 0 t) :
      HasDerivAt P (velocity d (P r).2,electricField f r (P r).1) r := by
    have hh := hY r
    rw [hslab r hr] at hh
    cases d with
    | relativistic => exact hh
    | nonrelativistic =>
      have hx : HasDerivAt (fun s => (Y s).1) (-r • electricField f r ((Y r).1+r • (Y r).2)) r := hh.fst
      have hp : HasDerivAt (fun s => (Y s).2) (electricField f r ((Y r).1+r • (Y r).2)) r := hh.snd
      have hh' := (hx.add ((hasDerivAt_id r).smul hp)).prodMk hp
      convert! hh' using 1 <;> simp [P,neg_smul,velocity]
  have hqd (r : ℝ) (hr : r ∈ Set.Ioo 0 t) : HasDerivAt q 0 r := by
    have hrt := htime r ⟨hr.1.le,hr.2.le⟩
    let Tj := fderiv ℝ (fun q : ℝ × Phase => f q.1 q.2) (r,P r)
    let Ds := fderiv ℝ (f r) (P r)
    have hj : HasFDerivAt (fun q : ℝ × Phase => f q.1 q.2) Tj (r,P r) := by
      apply ((hf.c1.contDiffAt ?_).differentiableAt (by norm_num)).hasFDerivAt
      exact continuous_fst.continuousAt.preimage_mem_nhds (Ico_mem_nhds hr.1 hrt.2)
    have hc1 : ContDiff ℝ 1 (f r) := hf.c1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => hrt)
    have hs : HasFDerivAt (f r) Ds (P r) := ((hc1.differentiable (by norm_num)) (P r)).hasFDerivAt
    have hspace : ∀ v : Phase, Tj (0,v) = Ds v := by
      have hh := (hj.comp (P r) ((hasFDerivAt_const (c := r) (P r)).prodMk (hasFDerivAt_id (P r)))).unique hs
      intro v
      simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,zero_apply,ContinuousLinearMap.id_apply] using congrArg (fun L => L v) hh
    have htimeD : HasDerivAt (fun s => f s (P r)) (Tj (1,0)) r := by
      convert! hj.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r (P r))) using 1
    have hPDE := hf.vlasov r hrt (P r).1 (P r).2
    change derivWithin (fun s => f s (P r)) (Set.Ici 0) r + Ds (velocity d (P r).2,electricField f r (P r).1) = 0 at hPDE
    rw [htimeD.hasDerivWithinAt.derivWithin ((uniqueDiffWithinAt_Ici r).mono (Set.Ici_subset_Ici.mpr hr.1.le))] at hPDE
    have hh := hj.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hPd r ⟨hr.1.le,hr.2.le⟩))
    have hh0 : Tj (1,(velocity d (P r).2,electricField f r (P r).1)) = 0 := by
      have he : ((1:ℝ),(velocity d (P r).2,electricField f r (P r).1)) =
          (1,0)+(0,(velocity d (P r).2,electricField f r (P r).1)) := by simp
      rw [he,map_add,hspace]
      exact hPDE
    exact hh.congr_deriv hh0
  have hi := norm_sub_le_integral_of_norm_deriv_le_of_le ht.1 hqc
    (fun r hr => (hqd r hr).differentiableAt.differentiableWithinAt)
    (ae_of_all _ (fun r hr => by simp [(hqd r hr).deriv])) (intervalIntegrable_const (c := (0:ℝ)) (μ := volume))
  have heq : q t = q 0 := by
    have hle : ‖q t-q 0‖ ≤ 0 := by simpa using hi
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
  have hP0 : P 0 = Y 0 := by cases d <;> simp [P]
  have hinit : q 0 = f₀ (Y 0) := by dsimp [q]; rw [hP0,hf.initial]
  rw [hinit] at heq
  cases d <;> simpa only [q,P,Y,F04Flow.flow_initial,prescribedTransport] using heq
private theorem uniform_integral_coefficient
    (W : Weights) (d : Dynamics) (T C₀ B : ℝ)
    (hT : 0 ≤ T) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) :
    ∃ A L : ℝ, 1 ≤ A ∧ 1 ≤ L ∧
      ∀ (f₀ : Phase → ℝ) (S : ℝ) (f : Distribution), T < S →
      LocalClassical W d f₀ S f → ContDiff ℝ 1 f₀ →
      (∀ z, firstOrderSize f₀ z ≤ C₀*spatialWeight W z.1*momentumWeight W z.2) →
      (∀ u ∈ Set.Icc 0 T, ∀ x, ‖electricField f u x‖ ≤ B) →
      ∀ b : ℝ → ℝ, Measurable b →
      (∀ u ∈ Set.Icc 0 T, 0 ≤ b u) →
      (∀ u ∈ Set.Icc 0 T, IntegrableOn b (Set.Icc (0:ℝ) u)) →
      (∀ u ∈ Set.Icc 0 T, ∀ x, ‖spatialFieldDerivative f u x‖ ≤ b u) →
      ∀ t ∈ Set.Icc 0 T, ∀ z,
        firstOrderSize (f t) z ≤ A*Real.exp (L*(t+∫ u in (0:ℝ)..t,b u))*transportedWeight W d t z := by
  have hpos (z : Phase) : 0 < phaseWeight W z := (phaseWeight_positive_contDiff W).2 z
  have htp (u : ℝ) (z : Phase) : 0 < transportedWeight W d u z := hpos (z.1-u • velocity d z.2,z.2)
  let Bn : NNReal := ⟨B,by linarith⟩
  obtain ⟨P,hP,hpackage⟩ := field_package T hT
  obtain ⟨K,hK,hweight⟩ := phaseWeight_displacement W
  obtain ⟨c,hc,hsize⟩ := firstOrderSize_operator_equivalent
  let V : ℝ := P*(1+B)
  let R : ℝ := K*V+P
  let A : ℝ := max 1 (c*(1+T)*(c*C₀))
  let L : ℝ := max 1 (R+K)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hA : 1 ≤ A := le_max_left _ _
  have hL : 1 ≤ L := le_max_left _ _
  refine ⟨A,L,hA,hL,?_⟩
  intro f₀ S f hTS hf hinitC1 hinit hfieldB b hb hbn hbi hDb t ht z
  have ht0 : 0 ≤ t := ht.1
  have htz : 0 ≤ transportedWeight W d t z := (htp t z).le
  have htime (u : ℝ) (hu : u ∈ Set.Icc 0 t) : u ∈ times S := ⟨hu.1,(hu.2.trans ht.2).trans_lt hTS⟩
  have htt : t ≤ T := ht.2
  have htT : t ∈ Set.Icc 0 T := ⟨ht.1,htt⟩
  have hbt : IntervalIntegrable b volume 0 t := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2 (hbi t ht)
  have hInt : 0 ≤ ∫ u in (0:ℝ)..t, b u := intervalIntegral.integral_nonneg ht.1 (fun u hu => hbn u ⟨hu.1,hu.2.trans ht.2⟩)
  obtain ⟨D₀,hD₀⟩ := hf.field_bounded t (htime t ⟨ht.1,le_rfl⟩)
  let Dn : NNReal := ⟨max 0 D₀,le_max_left _ _⟩
  have hE : F04PhaseClamp.PrescribedSlab t (electricField f) Bn Dn := by
    refine ⟨ht.1,hf.field_continuous t (htime t ⟨ht.1,le_rfl⟩),?_,hf.derivative_continuous t (htime t ⟨ht.1,le_rfl⟩),?_,?_⟩
    · exact fun u hu => hf.field_differentiable u (htime u hu)
    · exact fun u hu x => hfieldB u ⟨hu.1,hu.2.trans ht.2⟩ x
    · exact fun u hu x => (hD₀ u hu x).2.trans (le_max_right _ _)
  let E := F04PhaseClamp.clampedField (electricField f) t
  have he := F04PhaseClamp.clampedField_properties t (electricField f) Bn Dn hE
  have hET : F04PhaseClamp.PrescribedSlab T E Bn Dn :=
    ⟨hT,he.1.continuousOn,(fun u _ => he.2.1 u),he.2.2.1.continuousOn,
      (fun u _ => he.2.2.2.1 u),(fun u _ => he.2.2.2.2.1 u)⟩
  obtain ⟨F,hF,hslab,hFc1,hFjoint,hFD,hFK,hFV⟩ := hpackage d E Bn Dn hET
  have hEq (u : ℝ) (hu : u ∈ Set.Icc 0 t) (y : Phase) :
      F.toFun u y = fixedField d (electricField f) u y := by
    rw [hslab u ⟨hu.1,hu.2.trans htt⟩]
    have heq : E u = electricField f u := by
      funext x
      exact he.2.2.2.2.2 u hu x
    cases d <;> simp [fixedField,heq]
  have hFDb (u : ℝ) (hu : u ∈ Set.Icc 0 t) (y : Phase) :
      ‖fderiv ℝ (F.toFun u) y‖ ≤ P*(1+b u) := by
    let Q : NNReal := ⟨b u,hbn u ⟨hu.1,hu.2.trans ht.2⟩⟩
    have hEc : F04PhaseClamp.PrescribedSlab T (fun _ => electricField f u) Bn Q := by
      refine ⟨hT,?_,?_,?_,?_,?_⟩
      · exact ((hf.field_differentiable u (htime u hu)).continuous.comp continuous_snd).continuousOn
      · exact fun _ _ => hf.field_differentiable u (htime u hu)
      · have hs : Continuous (spatialFieldDerivative f u) := by
          exact (hf.derivative_continuous t (htime t ⟨ht.1,le_rfl⟩)).comp_continuous (continuous_const.prodMk continuous_id) (fun _ => hu)
        exact (hs.comp continuous_snd).continuousOn
      · exact fun _ _ x => hfieldB u ⟨hu.1,hu.2.trans ht.2⟩ x
      · exact fun _ _ x => hDb u ⟨hu.1,hu.2.trans ht.2⟩ x
    obtain ⟨Fc,hFc,hsc,hcc,hjc,hdc,hkc,hvc⟩ := hpackage d (fun _ => electricField f u) Bn Q hEc
    have heq : F.toFun u = Fc.toFun u := by
      funext q
      rw [hEq u hu, hsc u ⟨hu.1,hu.2.trans htt⟩]
      cases d <;> rfl
    rw [heq]
    exact hdc u y
  let J : NNReal := ⟨P*(1+(Dn:ℝ)),by positivity⟩
  have hJ : ∀ u y, ‖fderiv ℝ (F.toFun u) y‖ ≤ (J:ℝ) := hFD
  have hinitop (q : Phase) : |f₀ q|+‖fderiv ℝ f₀ q‖ ≤ (c*C₀)*phaseWeight W q := by
    exact (hsize f₀ hinitC1 q).2.trans ((mul_le_mul_of_nonneg_left (hinit q) hc.le).trans_eq (by dsimp [phaseWeight]; ring))
  have hbound := variable_pullback W F (fun u => (hFc1 u).differentiable (by norm_num)) hFjoint J hJ
    f₀ hinitC1 (c*C₀) V P K (by positivity) hV hP.le hinitop hFV hweight hK t ht.1 b hbt
    (fun u hu => hbn u ⟨hu.1,hu.2.trans ht.2⟩) hFDb
  have hident := transport_identity W d f₀ S f hf t (htime t ⟨ht.1,le_rfl⟩) F hEq
  have hc1 : ContDiff ℝ 1 (f t) := hf.c1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => htime t ⟨ht.1,le_rfl⟩)
  let U : Phase → ℝ := prescribedTransport F f₀ t
  have hfix : firstOrderSize (f t) z ≤
      c*(1+T)*((c*C₀)*Real.exp (R*(t+∫ u in (0:ℝ)..t,b u))) *
        (Real.exp (K*t) * transportedWeight W d t z) := by
    cases d with
    | relativistic =>
      have heq : f t = U := funext hident
      have hu := hbound z
      have hw : phaseWeight W z ≤ Real.exp (K*t)*transportedWeight W .relativistic t z := by
        have hd : ‖z-(z.1-t • velocity .relativistic z.2,z.2)‖ ≤ t := by
          simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,max_eq_left (norm_nonneg _)]
          rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
          nlinarith [F04Velocity.norm_velocity_relativistic_le_one z.2]
        exact (hweight (z.1-t • velocity .relativistic z.2,z.2) z).trans
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hK)) (htp t z).le)
      have hs := (hsize (f t) hc1 z).1
      rw [heq] at hs
      have hh := hs.trans (mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left hw (by positivity))) hc.le)
      rw [heq]
      dsimp [R,U] at *
      nlinarith [mul_nonneg hT (show 0 ≤ c*((c*C₀)*Real.exp ((K*V+P)*(t+∫ u in (0:ℝ)..t,b u)))*(Real.exp (K*t)*transportedWeight W .relativistic t z) by positivity)]
    | nonrelativistic =>
      let S : Phase →L[ℝ] Phase :=
        ((ContinuousLinearMap.fst ℝ Space Space)-t • (ContinuousLinearMap.snd ℝ Space Space)).prod
          (ContinuousLinearMap.snd ℝ Space Space)
      have hS : ‖S‖ ≤ 1+T := by
        simp only [S,ContinuousLinearMap.opNorm_prod]
        apply max_le
        · calc
            _ ≤ ‖ContinuousLinearMap.fst ℝ Space Space‖+‖t • ContinuousLinearMap.snd ℝ Space Space‖ := norm_sub_le _ _
            _ ≤ 1+|t| *1 := add_le_add (ContinuousLinearMap.norm_fst_le ..) (by
              rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ..) (abs_nonneg _))
            _ ≤ 1+T := by simpa [abs_of_nonneg ht.1] using add_le_add_left htt 1
        · exact (ContinuousLinearMap.norm_snd_le ..).trans (by linarith)
      have heq : f t = U ∘ S := by
        funext q
        have hh := hident (S q)
        simpa [S,U] using hh
      have hUc : ContDiff ℝ 1 U := by
        apply hinitC1.comp
        exact (F04BackwardFlow.contDiff_backward_label F (fun u => (hFc1 u).differentiable (by norm_num)) hFjoint J hJ).comp (contDiff_const.prodMk contDiff_id)
      have hd : fderiv ℝ (f t) z = (fderiv ℝ U (S z)).comp S := by
        rw [heq]
        exact (((hUc.differentiable (by norm_num)) (S z)).hasFDerivAt.comp z S.hasFDerivAt).fderiv
      have hop : |f t z|+‖fderiv ℝ (f t) z‖ ≤ (1+T)*(|U (S z)|+‖fderiv ℝ U (S z)‖) := by
        rw [hd,congrFun heq z,Function.comp_apply]
        have hn := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ U (S z)) S).trans
          (mul_le_mul_of_nonneg_left hS (norm_nonneg _))
        nlinarith [mul_nonneg hT (abs_nonneg (U (S z)))]
      have hw : phaseWeight W (S z) = transportedWeight W .nonrelativistic t z := by rfl
      have hh := (hsize (f t) hc1 z).1.trans (mul_le_mul_of_nonneg_left (hop.trans
        (mul_le_mul_of_nonneg_left (hbound (S z)) (by positivity))) hc.le)
      rw [hw] at hh
      have hexp : 1 ≤ Real.exp (K*t) := Real.one_le_exp (mul_nonneg hK ht.1)
      dsimp [R,U] at *
      nlinarith [mul_le_mul_of_nonneg_left hexp (show 0 ≤ c*(1+T)*((c*C₀)*Real.exp ((K*V+P)*(t+∫ u in (0:ℝ)..t,b u)))*transportedWeight W .nonrelativistic t z by positivity)]
  have he : Real.exp (R*(t+∫ u in (0:ℝ)..t,b u))*Real.exp (K*t) ≤
      Real.exp (L*(t+∫ u in (0:ℝ)..t,b u)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hRL : R+K ≤ L := le_max_right _ _
    nlinarith [mul_nonneg hK hInt,mul_le_mul_of_nonneg_right hRL (show 0 ≤ t+∫ u in (0:ℝ)..t,b u by positivity)]
  calc
    _ ≤ c*(1+T)*((c*C₀)*Real.exp (R*(t+∫ u in (0:ℝ)..t,b u)))*(Real.exp (K*t)*transportedWeight W d t z) := hfix
    _ = (c*(1+T)*(c*C₀))*(Real.exp (R*(t+∫ u in (0:ℝ)..t,b u))*Real.exp (K*t))*transportedWeight W d t z := by ring
    _ ≤ A*Real.exp (L*(t+∫ u in (0:ℝ)..t,b u))*transportedWeight W d t z := by
      apply mul_le_mul_of_nonneg_right _ (htp t z).le
      exact mul_le_mul (le_max_right _ _) he (by positivity) (by linarith)
open HFM.F03Field
private theorem uniform_log_gradient (W : Weights) (T M : ℝ) (hT : 0 ≤ T) (hM : 0 ≤ M) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (d : Dynamics) (f₀ : Phase → ℝ) (S : ℝ) (f : Distribution),
      T < S → LocalClassical W d f₀ S f →
      (∀ t ∈ Set.Icc 0 T, ∀ z, f t z ≤ M*transportedWeight W d t z) →
      ∀ t ∈ Set.Icc 0 T, ∀ G : ℝ, 1 ≤ G →
      (∀ z, firstOrderSize (f t) z ≤ G*transportedWeight W d t z) →
      (∀ x, ‖electricField f t x‖ ≤ K) ∧
      (∀ x, ‖spatialFieldDerivative f t x‖ ≤ K*(1+Real.log G)) := by
  obtain ⟨Ce,hCe,hmajor⟩ := transported_density_majorant W T hT
  obtain ⟨Cc,hCc,hcoord⟩ := physical_to_fixed_operator_control W T hT
  obtain ⟨Cd,hCd,hdensity⟩ := density_parameter_continuity_bound W T hT
  have hα : 1 < densityExponent W := by
    have hm : 1 < min W.a 3 := lt_min W.a_gt (by norm_num)
    dsimp [densityExponent]
    linarith
  let A : Weights := ⟨densityExponent W,W.b,0,hα,W.b_gt,le_rfl⟩
  obtain ⟨Cl,hCl,hlog⟩ := field_gradient_log_bound A (Ce*M) (mul_nonneg hCe.le hM)
  let J : ℝ := |8 * Real.pi * ∫ r in Set.Ici (0:ℝ), spatialProfile A r|
  let D : ℝ := Cd*Cc
  let L : ℝ := Cl * (1 + Real.log (1+D))
  let B : ℝ := Ce*M*J
  let K : ℝ := max 1 (max B L)
  have hD : 0 < D := mul_pos hCd hCc
  have hlogD : 0 ≤ Real.log (1+D) := Real.log_nonneg (by linarith)
  have hLK : L ≤ K := (le_max_right B L).trans (le_max_right 1 (max B L))
  have hBK : B ≤ K := (le_max_left B L).trans (le_max_right 1 (max B L))
  refine ⟨K,le_max_left _ _,?_⟩
  intro d f₀ S f hTS hf henv t ht G hG hfirst
  have hts : t ∈ times S := ⟨ht.1,ht.2.trans_lt hTS⟩
  have htT : t ∈ Set.Icc 0 T := ht
  have hG0 : 0 ≤ G := by linarith
  have hc1 : ContDiff ℝ 1 (f t) :=
    hf.c1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => hts)
  have he := hmajor d t htT (f t) M hc1.continuous.measurable hM (by
    intro z
    simpa [abs_of_nonneg (hf.nonneg t hts z)] using henv t ht z)
  have henvρ (x : Space) : |density f t x| ≤ (Ce*M)*spatialWeight A x := by
    simpa [density,spatialWeight,A] using (he x).2
  let U : Distribution := fun r z => if r=t then
    match d with
    | .relativistic => f t z
    | .nonrelativistic => f t (z.1+t • z.2,z.2)
    else 0
  have hpull : ∀ r, physicalPull d U r = if r=t then f t else 0 := by
    intro r
    funext z
    cases d <;> by_cases hr : r=t <;> simp [U,physicalPull,hr]
  have hu := hcoord d U G hG0 (by
    intro r hr
    rw [hpull]
    split_ifs
    · exact hc1
    · exact contDiff_const) (by
    intro r hr z
    rw [hpull]
    split_ifs with hrt
    · subst r
      exact hfirst z
    · have hn := mul_nonneg hG0 ((phaseWeight_positive_contDiff W).2
        (z.1-r • velocity d z.2,z.2)).le
      simpa [firstOrderSize,phaseWeight,transportedWeight] using hn)
  let V : Distribution := fun _ => U t
  have hV : FixedDensityControl W T (Cc*G) V := by
    refine ⟨mul_nonneg hCc.le hG0, ?_, ?_, ?_, ?_⟩
    · intro r hr
      exact (hu t htT).1
    · exact ((hu t htT).1.continuous.comp continuous_snd).continuousOn
    · exact (((hu t htT).1.continuous_fderiv (by norm_num)).comp continuous_snd).continuousOn
    · intro r hr z
      exact (hu t htT).2 z
  have hpullV : physicalPull d V t = f t := by
    funext z
    cases d <;> simp [V,U,physicalPull]
  have hρeq : HFM.density (physicalPull d V) t = HFM.density f t := by
    funext x
    change (∫ p : Space, (physicalPull d V t) (x,p)) = _
    rw [hpullV]
    rfl
  have hd := hdensity d (Cc*G) V hV
  have hgradρ (x : Space) : ‖fderiv ℝ (density f t) x‖ ≤ D*G := by
    have hh := (hd.2.2 t htT x).1
    rw [hρeq] at hh
    simpa only [D, mul_assoc] using hh
  have hcρ : ContDiff ℝ 1 (density f t) := by
    rw [← hρeq]
    exact (density_spatial_regular W T (Cc*G) hT d V hV t htT).1
  have hρ : DensityControl A (Ce*M) (density f t) := by
    refine ⟨mul_nonneg hCe.le hM,hcρ,henvρ,⟨D*G,?_⟩⟩
    rintro y ⟨x,rfl⟩
    exact hgradρ x
  have hgn : gradientNorm (density f t) ≤ D*G := by
    exact csSup_le (Set.range_nonempty _) (by rintro y ⟨x,rfl⟩; exact hgradρ x)
  have hgn0 : 0 ≤ gradientNorm (density f t) := by
    exact (norm_nonneg _).trans (le_csSup hρ.gradient_bounded (Set.mem_range_self (0 : Space)))
  constructor
  · intro x
    have habs := field_absolute_convergence A (Ce*M) (density f t) hρ x
    have hrad := spatialWeight_coulomb_majorant A x
    have hpt (y : Space) : ‖density f t y • coulomb (x-y)‖ ≤
        (Ce*M)*(spatialWeight A y / ‖x-y‖^2) := by
      rw [norm_smul,Real.norm_eq_abs,F03Kernel.norm_coulomb]
      exact (mul_le_mul_of_nonneg_right (henvρ y) (by positivity)).trans_eq (by ring)
    calc
      ‖electricField f t x‖ ≤ ∫ y : Space, ‖density f t y • coulomb (x-y)‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ y : Space, (Ce*M)*(spatialWeight A y / ‖x-y‖^2) :=
        integral_mono habs.norm (hrad.1.const_mul _) hpt
      _ = (Ce*M) * ∫ y : Space, spatialWeight A y / ‖x-y‖^2 := integral_const_mul _ _
      _ ≤ B := mul_le_mul_of_nonneg_left (hrad.2.trans (le_abs_self _)) (mul_nonneg hCe.le hM)
      _ ≤ K := hBK
  · intro x
    have hlogG : 0 ≤ Real.log G := Real.log_nonneg hG
    have hlogbound : Real.log (1+gradientNorm (density f t)) ≤
        Real.log (1+D) + Real.log G := by
      have hh : 1+gradientNorm (density f t) ≤ (1+D)*G := by nlinarith
      have hh' := Real.log_le_log (by linarith : 0 < 1+gradientNorm (density f t)) hh
      rwa [Real.log_mul (by positivity : (1+D) ≠ 0) (by positivity : G ≠ 0)] at hh'
    have hh := hlog (density f t) hρ x
    change ‖fderiv ℝ (field (density f t)) x‖ ≤ K*(1+Real.log G)
    calc
      _ ≤ Cl * (1+Real.log (1+gradientNorm (density f t))) := hh
      _ ≤ Cl * (1+Real.log (1+D)+Real.log G) := mul_le_mul_of_nonneg_left (by linarith) hCl.le
      _ ≤ L*(1+Real.log G) := by dsimp [L]; nlinarith [mul_nonneg hlogD hlogG]
      _ ≤ K*(1+Real.log G) := mul_le_mul_of_nonneg_right hLK (by linarith)
private theorem closed_envelope {W χ f₀ T} (h₀ : InitialData W f₀)
    (A : CutoffFamily W χ f₀ T) (H : ℝ) (hH : 0 ≤ H) (hHT : H < T)
    (hQ : ∃ C : ℝ, 0 ≤ C ∧ ∀ N,
      momentumIncrement (A.characteristics N) H ≤ ENNReal.ofReal C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ N t, t ∈ Set.Icc 0 H → ∀ z,
      A.solution N t z ≤ M*transportedWeight W .nonrelativistic t z := by
  obtain ⟨Q,hQ0,hQ⟩ := hQ
  obtain ⟨C,hC,hcut⟩ := cutoff_admissible W χ f₀ h₀
  obtain ⟨K,hK,hweight⟩ := phaseWeight_displacement W
  let D : ℝ := 2*H*Q+Q
  let M : ℝ := C*Real.exp (K*D)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨M,by dsimp [M]; positivity,?_⟩
  intro N t ht z
  let Z := A.characteristics N
  have htime (r : ℝ) (hr : r ∈ Set.Icc 0 H) : r ∈ times T := ⟨hr.1,hr.2.trans_lt hHT⟩
  have hinc (r : ℝ) (hr : r ∈ Set.Icc 0 H) (a : Phase) : ‖(Z.flow r a).2-a.2‖ ≤ Q := by
    apply (ENNReal.ofReal_le_ofReal_iff hQ0).mp
    have hh : ENNReal.ofReal ‖(Z.flow r a).2-a.2‖ ≤ momentumIncrement Z H := by
      unfold momentumIncrement
      exact le_iSup_of_le a (le_iSup_of_le (⟨r,hr⟩ : Set.Icc (0:ℝ) H) le_rfl)
    exact hh.trans (hQ N)
  have hdisp (r : ℝ) (hr : r ∈ Set.Icc 0 H) (a : Phase) :
      ‖(Z.flow r a).1-r • (Z.flow r a).2-a.1‖ ≤ 2*H*Q := by
    let X : ℝ → Space := fun u => (Z.flow u a).1-u • (Z.flow r a).2
    have hxc : ContinuousOn X (Set.Icc 0 r) := by
      apply ContinuousOn.sub
      · intro u hu
        exact (Z.position u (htime u ⟨hu.1,hu.2.trans hr.2⟩) a).continuousWithinAt.mono (fun v hv => hv.1)
      · exact continuousOn_id.smul continuousOn_const
    have hxd (u : ℝ) (hu : u ∈ Set.Ico 0 r) :
        HasDerivWithinAt X ((Z.flow u a).2-(Z.flow r a).2) (Set.Ici u) u := by
      have hd := Z.position u (htime u ⟨hu.1,hu.2.le.trans hr.2⟩) a
      simpa only [X,velocity,Pi.sub_apply,id_eq,one_smul] using!
        (hd.sub ((hasDerivAt_id u).smul_const (Z.flow r a).2).hasDerivWithinAt).mono
          (Set.Ici_subset_Ici.mpr hu.1)
    have hxb (u : ℝ) (hu : u ∈ Set.Ico 0 r) : ‖(Z.flow u a).2-(Z.flow r a).2‖ ≤ 2*Q := by
      have htri := norm_sub_le_norm_sub_add_norm_sub (Z.flow u a).2 a.2 (Z.flow r a).2
      have hp : ‖a.2-(Z.flow r a).2‖ ≤ Q := by rw [norm_sub_rev]; exact hinc r hr a
      linarith [hinc u ⟨hu.1,hu.2.le.trans hr.2⟩ a]
    have hh := norm_image_sub_le_of_norm_deriv_right_le_segment hxc hxd hxb r ⟨hr.1,le_rfl⟩
    have hb : ‖(Z.flow r a).1-r • (Z.flow r a).2-a.1‖ ≤ 2*Q*r := by
      simpa only [X,Z.initial,zero_smul,sub_zero] using hh
    exact hb.trans (by nlinarith [hr.2])
  let a : Phase := (Z.flow t).symm z
  have hend : Z.flow t a = z := (Z.flow t).apply_symm_apply z
  let b : Phase := (z.1-t • z.2,z.2)
  have hab : ‖a-b‖ ≤ D := by
    rw [Prod.norm_def]
    apply max_le
    · have hx := hdisp t ht a
      rw [hend,norm_sub_rev] at hx
      exact hx.trans (by dsimp [D]; linarith)
    · have hp := hinc t ht a
      rw [hend,norm_sub_rev] at hp
      exact hp.trans (by dsimp [D]; nlinarith [mul_nonneg hH hQ0])
  have hw : phaseWeight W a ≤ Real.exp (K*D)*phaseWeight W b :=
    (hweight b a).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hK)) ((phaseWeight_positive_contDiff W).2 b).le)
  have hval : A.solution N t z = truncatedData χ f₀ (N+1) a := by
    simpa only [hend] using Z.transport t (htime t ht) a
  have hsize : truncatedData χ f₀ (N+1) a ≤ firstOrderSize (truncatedData χ f₀ (N+1)) a := by
    unfold firstOrderSize
    have hs1 : 0 ≤ ∑ i : Fin 3, |fderiv ℝ (truncatedData χ f₀ (N+1)) a (basis i,0)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have hs2 : 0 ≤ ∑ i : Fin 3, |fderiv ℝ (truncatedData χ f₀ (N+1)) a (0,basis i)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith [le_abs_self (truncatedData χ f₀ (N+1) a)]
  rw [hval]
  calc
    _ ≤ C*phaseWeight W a := by simpa only [phaseWeight,mul_assoc] using hsize.trans ((hcut N).2.2 a)
    _ ≤ C*(Real.exp (K*D)*phaseWeight W b) := mul_le_mul_of_nonneg_left hw hC
    _ = M*transportedWeight W .nonrelativistic t z := by dsimp [M,b,phaseWeight,transportedWeight,velocity]; ring
private theorem uniform_weighted_fields {W χ f₀ T} (h₀ : InitialData W f₀)
    (F : CutoffFamily W χ f₀ T) (H : ℝ) (hH : 0 ≤ H) (hHT : H < T)
    (hQ : ∃ C : ℝ, 0 ≤ C ∧ ∀ N,
      momentumIncrement (F.characteristics N) H ≤ ENNReal.ofReal C) :
    ∃ Q : ℝ, 0 ≤ Q ∧
      (∀ N t, t ∈ Set.Icc 0 H → ∀ z,
        firstOrderSize (F.solution N t) z ≤ Q*transportedWeight W .nonrelativistic t z) ∧
      (∀ N t, t ∈ Set.Icc 0 H → ∀ x,
        ‖electricField (F.solution N) t x‖ ≤ Q ∧ ‖spatialFieldDerivative (F.solution N) t x‖ ≤ Q) := by
  obtain ⟨C₀,hC₀,hcut⟩ := cutoff_admissible W χ f₀ h₀
  obtain ⟨M,hM,henv⟩ := closed_envelope h₀ F H hH hHT hQ
  obtain ⟨K,hK,hlog⟩ := uniform_log_gradient W H M hH hM
  have htime (t : ℝ) (ht : t ∈ Set.Icc 0 H) : t ∈ times T := ⟨ht.1,ht.2.trans_lt hHT⟩
  have hvalue (N : ℕ) (t : ℝ) (ht : t ∈ Set.Icc 0 H) (x : Space) : ‖electricField (F.solution N) t x‖ ≤ K := by
    obtain ⟨G,hG,hGb⟩ := (F.classical N).weighted t (htime t ht)
    have hpos (z : Phase) : 0 ≤ transportedWeight W .nonrelativistic t z :=
      ((phaseWeight_positive_contDiff W).2 (z.1-t • z.2,z.2)).le
    have hfirst (z : Phase) : firstOrderSize (F.solution N t) z ≤ (1+G)*transportedWeight W .nonrelativistic t z :=
      (hGb t ⟨ht.1,le_rfl⟩ z).trans (mul_le_mul_of_nonneg_right (by linarith) (hpos z))
    exact (hlog .nonrelativistic _ T (F.solution N) hHT (F.classical N) (henv N) t ht (1+G) (by linarith) hfirst).1 x
  obtain ⟨A,L,hA,hL,htransport⟩ := uniform_integral_coefficient W .nonrelativistic H C₀ K hH hC₀ (by linarith)
  let C : ℝ := L*(1+K)
  have hC : 0 ≤ C := by dsimp [C]; nlinarith
  let B : ℝ := max A (Real.exp ((1+Real.log A)*Real.exp (C*H)-1))
  have hB : 1 ≤ B := hA.trans (le_max_left _ _)
  let Q : ℝ := B+K*(1+Real.log B)+K
  have hKB : 0 ≤ K*(1+Real.log B) := by nlinarith [Real.log_nonneg hB]
  have hBQ : B ≤ Q := by dsimp [Q]; linarith
  have hKQ : K ≤ Q := by dsimp [Q]; linarith
  have hgradQ : K*(1+Real.log B) ≤ Q := by dsimp [Q]; linarith
  have hBbound (N : ℕ) : ∀ t ∈ Set.Icc 0 H, ∀ z,
      firstOrderSize (F.solution N t) z ≤ B*transportedWeight W .nonrelativistic t z := by
    let f := F.solution N
    have hf := F.classical N
    obtain ⟨hbm,hbn,hbdom,hbi⟩ := ContinuationAux.fieldGradientSup_measurable_locally_integrable W .nonrelativistic _ T f hf
    let b := ContinuationAux.fieldGradientSup T f
    let I : ℝ → ℝ := fun t => ∫ u in (0:ℝ)..t,b u
    let D : ℝ → ℝ := fun t => A*Real.exp (L*(t+I t))
    have hint (S : ℝ) (hS : S ∈ times T) : IntervalIntegrable b volume 0 S :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hS.1).2 (hbi S hS)
    have hIn (t : ℝ) (ht : t ∈ times T) : 0 ≤ I t :=
      intervalIntegral.integral_nonneg ht.1 (fun u hu => hbn u ⟨hu.1,hu.2.trans_lt ht.2⟩)
    have hDone (t : ℝ) (ht : t ∈ times T) : 1 ≤ D t := by
      have he : 1 ≤ Real.exp (L*(t+I t)) := Real.one_le_exp_iff.mpr (by nlinarith [ht.1,hIn t ht])
      dsimp [D]; nlinarith
    have hbound (t : ℝ) (ht : t ∈ Set.Icc 0 H) (z : Phase) :
        firstOrderSize (f t) z ≤ D t*transportedWeight W .nonrelativistic t z :=
      htransport _ T f hHT hf (hcut N).1.1 (hcut N).2.2 (hvalue N) b hbm
        (fun u hu => hbn u (htime u hu)) (fun u hu => hbi u (htime u hu))
        (fun u hu => hbdom u (htime u hu)) t ht z
    have hbupper (t : ℝ) (ht : t ∈ Set.Icc 0 H) : b t ≤ K*(1+Real.log (D t)) := by
      change ContinuationAux.fieldGradientSup T f t ≤ _
      rw [ContinuationAux.fieldGradientSup,if_pos (htime t ht)]
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨x,rfl⟩
      exact (hlog .nonrelativistic _ T f hHT hf (henv N) t ht (D t) (hDone t (htime t ht)) (hbound t ht)).2 x
    have expAC {a c : ℝ} {Y : ℝ → ℝ} (hY : AbsolutelyContinuousOnInterval Y a c) :
        AbsolutelyContinuousOnInterval (fun x => Real.exp (Y x)) a c := by
      obtain ⟨B, hB⟩ := hY.exists_bound
      let k : NNReal := ⟨Real.exp B, (Real.exp_pos B).le⟩
      have hk : 0 < (k : ℝ) := Real.exp_pos B
      have hlip : LipschitzOnWith k Real.exp (Set.Iic B) := by
        apply Convex.lipschitzOnWith_of_nnnorm_deriv_le (fun x _ => Real.differentiableAt_exp)
          (fun x hx => ?_) (convex_Iic B)
        change |deriv Real.exp x| ≤ Real.exp B
        rw [Real.deriv_exp, abs_of_pos (Real.exp_pos x)]
        exact Real.exp_le_exp.mpr hx
      have hmem (x : ℝ) (hx : x ∈ Set.uIcc a c) : Y x ∈ Set.Iic B :=
        le_trans (le_abs_self _) (by simpa only [Real.norm_eq_abs] using hB x hx)
      rw [absolutelyContinuousOnInterval_iff] at hY ⊢
      intro ε hε
      obtain ⟨δ,hδ,hh⟩ := hY (ε / k) (div_pos hε hk)
      refine ⟨δ,hδ,fun E hE hlen => ?_⟩
      calc
        _ ≤ ∑ i ∈ Finset.range E.1, (k : ℝ) * dist (Y (E.2 i).1) (Y (E.2 i).2) := by
          apply Finset.sum_le_sum
          intro i hi
          exact hlip.dist_le_mul _ (hmem _ (hE.1 i hi).1) _ (hmem _ (hE.1 i hi).2)
        _ = (k : ℝ) * ∑ i ∈ Finset.range E.1, dist (Y (E.2 i).1) (Y (E.2 i).2) := by
          rw [Finset.mul_sum]
        _ < (k : ℝ) * (ε / k) := mul_lt_mul_of_pos_left (hh E hE hlen) hk
        _ = ε := by field_simp
    have hDAC : ∀ S ∈ times T, AbsolutelyContinuousOnInterval D 0 S := by
      intro S hS
      have hI := (hint S hS).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp [Set.uIcc_of_le hS.1, hS.1])
      have hid : AbsolutelyContinuousOnInterval (fun x : ℝ => x) 0 S :=
        contDiff_id.contDiffOn.absolutelyContinuousOnInterval
      exact (expAC ((hid.add hI).const_mul L)).const_mul A
    have hIder : ∀ᵐ t ∂volume, t ∈ times T → HasDerivAt I (b t) t := by
      have hq : ∀ q : ℚ, ∀ᵐ t ∂volume, (q : ℝ) ∈ times T →
          t ∈ Set.Icc (0 : ℝ) (q : ℝ) → HasDerivAt I (b t) t := by
        intro q
        by_cases hqt : (q : ℝ) ∈ times T
        · filter_upwards [(hint q hqt).ae_hasDerivAt_integral] with t ht _ htu
          exact ht (by simpa [Set.uIcc_of_le hqt.1] using htu) 0
            (show (0 : ℝ) ∈ Set.uIcc 0 (q : ℝ) from by rw [Set.uIcc_of_le hqt.1]; exact ⟨le_rfl, hqt.1⟩)
        · exact Filter.Eventually.of_forall (by simp [hqt])
      filter_upwards [ae_all_iff.mpr hq] with t ht htT
      obtain ⟨q, htq, hqT⟩ := exists_rat_btwn htT.2
      exact ht q ⟨by linarith [htT.1], hqT⟩ ⟨htT.1, htq.le⟩
    have hderiv : ∀ᵐ t ∂volume.restrict (Set.Ico (0:ℝ) H),
        deriv D t ≤ C*D t*(1+Real.log (D t)) := by
      filter_upwards [ae_restrict_of_ae hIder,self_mem_ae_restrict measurableSet_Ico] with t ht htH
      have htT : t ∈ times T := ⟨htH.1,htH.2.trans hHT⟩
      have hd := ((((hasDerivAt_id t).add (ht htT)).const_mul L).exp).const_mul A
      have heq : deriv D t = L*(1+b t)*D t := by
        rw [show deriv D t = _ from hd.deriv]; dsimp [D]; ring
      rw [heq]
      have hlogD : 0 ≤ Real.log (D t) := Real.log_nonneg (hDone t htT)
      have hDpos : 0 ≤ D t := by linarith [hDone t htT]
      have hh := mul_le_mul_of_nonneg_left (hbupper t ⟨htH.1,htH.2.le⟩) (mul_nonneg (by linarith : 0 ≤ L) hDpos)
      dsimp [C]
      nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ L) hDpos) hlogD]
    have hi0 : D 0 ≤ A := by simp [D,I]
    have hos := F06.locallyAC_log_osgood_bound H C A hH hC hA D
      (fun S hS => hDAC S ⟨hS.1,hS.2.trans hHT⟩)
      (fun t ht => hDone t ⟨ht.1,ht.2.trans hHT⟩) hi0 hderiv
    have hclosed (t : ℝ) (ht : t ∈ Set.Icc 0 H) : D t ≤ B := by
      by_cases hH0 : H = 0
      · have ht0 : t = 0 := by rw [hH0] at ht; linarith [ht.1,ht.2]
        rw [ht0]
        exact hi0.trans (le_max_left _ _)
      · have hHp : 0 < H := lt_of_le_of_ne hH (Ne.symm hH0)
        have hcl : closure (Set.Ico (0:ℝ) H) = Set.Icc 0 H := closure_Ico hHp.ne
        apply le_on_closure (s := Set.Ico (0:ℝ) H) (f := D) (g := fun _ => B)
          (fun u hu => (hos.2 u hu).trans (le_max_right _ _)) ?_ continuousOn_const
          (by rwa [hcl])
        rw [hcl]
        simpa [Set.uIcc_of_le hH] using (hDAC H ⟨hH,hHT⟩).continuousOn
    intro t ht z
    exact (hbound t ht z).trans (mul_le_mul_of_nonneg_right (hclosed t ht)
      ((phaseWeight_positive_contDiff W).2 (z.1-t • z.2,z.2)).le)
  refine ⟨Q,by linarith,?_,?_⟩
  · intro N t ht z
    exact (hBbound N t ht z).trans (mul_le_mul_of_nonneg_right hBQ
      ((phaseWeight_positive_contDiff W).2 (z.1-t • z.2,z.2)).le)
  · intro N t ht x
    exact ⟨(hvalue N t ht x).trans hKQ,
      ((hlog .nonrelativistic _ T (F.solution N) hHT (F.classical N) (henv N) t ht B hB (hBbound N t ht)).2 x).trans hgradQ⟩
/-- TECHNICAL analytic bounds from log-gradient evolution and original initial weights. -/
theorem cutoff_original_weight_control {W χ f₀ T} (h₀ : InitialData W f₀)
    (A : CutoffFamily W χ f₀ T) (H : ℝ) (hH : 0 ≤ H) (hHT : H < T)
    (hQ : ∃ C : ℝ, 0 ≤ C ∧ ∀ N,
      momentumIncrement (A.characteristics N) H ≤ ENNReal.ofReal C) :
    Nonempty (OriginalSlabControl A H) := by
  obtain ⟨Q,hQ0,hweighted,hfields⟩ := uniform_weighted_fields h₀ A H hH hHT hQ
  have hmod := HFM.Evolution.CutoffUniform.uniform_field_derivative_modulus
    W T H Q hH hHT hQ0 (fun N => truncatedData χ f₀ (N+1))
    A.solution A.classical hweighted (fun N t ht x => (hfields N t ht x).1)
  refine ⟨⟨Q,hQ0,hweighted,hfields,?_⟩⟩
  intro R ε hR hε
  obtain ⟨δ,hδ,hh⟩ := hmod R ε hR hε
  refine ⟨δ,hδ,?_⟩
  intro N s t x y hs ht hx hy hxy
  exact hh N s t hs ht x y hx hy hxy

def weakTransportedWeight (W : Weights) (α t : ℝ) (z : Phase) : ℝ :=
  bracket (z.1 - t • z.2) ^ (-α) * momentumWeight W z.2

def transportedLimit (f₀ : Phase → ℝ) (Z : ℝ → Phase ≃ᵐ Phase) : Distribution :=
  fun t z => f₀ ((Z t).symm z)

/-- Explicit modes of cutoff convergence. The weak exponent is only for
convergence; the final bound retains W.a and W.sigma. -/
structure CutoffConvergence {W χ f₀ T} (A : CutoffFamily W χ f₀ T)
    (H α : ℝ) (Z : ℝ → Phase ≃ᵐ Phase) : Prop where
  exponent_lower : 1 < α
  exponent_upper : α < min W.a 3
  density : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
    ∀ t ∈ Set.Icc 0 H, ∀ z,
      |A.solution N t z - transportedLimit f₀ Z t z| ≤ ε * weakTransportedWeight W α t z
  field : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
    ∀ t ∈ Set.Icc 0 H, ∀ x,
      ‖electricField (A.solution N) t x - electricField (transportedLimit f₀ Z) t x‖ ≤ ε
  field_gradient : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
    ∀ t ∈ Set.Icc 0 H, ∀ x,
      ‖spatialFieldDerivative (A.solution N) t x -
        spatialFieldDerivative (transportedLimit f₀ Z) t x‖ ≤ ε
  flow_C1 : ∀ R ε : ℝ, 0 ≤ R → 0 < ε → ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
    ∀ t ∈ Set.Icc 0 H, ∀ z : Phase, ‖z‖ ≤ R →
      ‖(A.characteristics N).flow t z - Z t z‖ ≤ ε ∧
      ‖fderiv ℝ (fun q => (A.characteristics N).flow t q) z -
        fderiv ℝ (fun q => Z t q) z‖ ≤ ε
  inverse_C1 : ∀ R ε : ℝ, 0 ≤ R → 0 < ε → ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
    ∀ t ∈ Set.Icc 0 H, ∀ z : Phase, ‖z‖ ≤ R →
      ‖((A.characteristics N).flow t).symm z - (Z t).symm z‖ ≤ ε ∧
      ‖fderiv ℝ (fun q => ((A.characteristics N).flow t).symm q) z -
        fderiv ℝ (fun q => (Z t).symm q) z‖ ≤ ε
  limit_flow_regular : ContDiffOn ℝ 1 (fun q : ℝ × Phase => Z q.1 q.2)
    {q | q.1 ∈ Set.Icc 0 H}
  limit_inverse_regular : ContDiffOn ℝ 1 (fun q : ℝ × Phase => (Z q.1).symm q.2)
    {q | q.1 ∈ Set.Icc 0 H}
  initial_flow : ∀ z, Z 0 z = z
  density_absolute : ∀ t ∈ Set.Icc 0 H, ∀ x,
    Integrable (fun p : Space => transportedLimit f₀ Z t (x,p))
  coulomb_absolute : ∀ t ∈ Set.Icc 0 H, ∀ x,
    Integrable (fun y : Space => HFM.density (transportedLimit f₀ Z) t y • coulomb (x-y))

section varying_data_stability
open HFM.F05
theorem varying_data_interval_source_bound
    (W : Weights) (α R M : ℝ)
    (hα : 1 < α) (hαa : α < W.a) (hα3 : α < 3)
    (hR : 0 ≤ R) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T S : ℝ) (f₀ g₀ : Phase → ℝ) (f g : Distribution),
      LocalClassical W .nonrelativistic f₀ T f →
      LocalClassical W .nonrelativistic g₀ S g →
      R < T → R < S →
      (∀ t ∈ Set.Icc 0 R, ∀ z : Phase,
        firstOrderSize (f t) z ≤ M * transportedWeight W .nonrelativistic t z) →
      (∀ t ∈ Set.Icc 0 R, ∀ z : Phase,
        firstOrderSize (g t) z ≤ M * transportedWeight W .nonrelativistic t z) →
      ∀ a b E₀ D : ℝ, 0 ≤ a → a ≤ b → b ≤ R → 0 ≤ E₀ → 0 ≤ D →
      (∀ z : Phase, |f a z - g a z| ≤ E₀ * weakTransportedWeight W α a z) →
      (∀ t ∈ Set.Icc a b, ∀ x : Space,
        ‖electricField f t x - electricField g t x‖ ≤ D) →
      ∀ t ∈ Set.Icc a b, ∀ z : Phase,
        |f t z - g t z| ≤
          C * (E₀ + (b - a) * D) * weakTransportedWeight W α t z := by

  have hR0 := hR
  let d : Dynamics := .nonrelativistic
  let Q : Weights := ⟨α,W.b,0,hα,W.b_gt,le_rfl⟩
  have hweight_le (z : Phase) :
      F05WeightLogDisplacement.phaseWeight W z ≤ F05WeightLogDisplacement.phaseWeight Q z := by
    have hb : 1 ≤ bracket z.1 := by
      unfold bracket
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖z.1‖])
    have hl : 1 ≤ logWeight (bracket z.1) := by
      unfold logWeight
      linarith [Real.log_nonneg hb]
    have ha := Real.rpow_le_rpow_of_exponent_le hb (show -W.a ≤ -α by linarith)
    have hs := Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr W.sigma_nonneg)
    unfold F05WeightLogDisplacement.phaseWeight spatialWeight
    simp only [Q,neg_zero,Real.rpow_zero,mul_one,momentumWeight]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg (by linarith) _)).trans (by simpa using ha))
      (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  obtain ⟨Cb,hCb,hfield⟩ := actual_field_difference_bound W R hR
  let B : NNReal := ⟨Cb*M, mul_nonneg hCb.le hM⟩
  have hpackage : ∃ C : ℝ, 0 < C ∧ ∀ (d : Dynamics) (E : ℝ → Space → Space) (B L : NNReal),
    F04PhaseClamp.PrescribedSlab R E B L →
    ∃ F : F04Flow.GlobalField Phase,
      (∀ (t : ℝ) (z : Phase), F.toFun t z = clampedFixedField d E R t z) ∧
      (∀ t ∈ Set.Icc 0 R, ∀ z : Phase, F.toFun t z = fixedField d E t z) ∧
      (∀ t : ℝ, ContDiff ℝ 1 (F.toFun t)) ∧
      Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) ∧
      (∀ (t : ℝ) (z : Phase), ‖fderiv ℝ (F.toFun t) z‖ ≤ C * (1 + (L : ℝ))) ∧
      (F.K : ℝ) ≤ C * (1 + (L : ℝ)) ∧
      (∀ (t : ℝ) (z : Phase), ‖F.toFun t z‖ ≤ C * (1 + (B : ℝ))) := by
    let C : ℝ := (1 + R) ^ 2
    have hC : 1 ≤ C := by dsimp [C]; nlinarith
    refine ⟨C, by linarith, ?_⟩
    intro d E B L hE
    have hc := F04PhaseClamp.clampTime_properties R hR0
    have he := F04PhaseClamp.clampedField_properties R E B L hE
    let τ := F04PhaseClamp.clampTime R
    let e := F04PhaseClamp.clampedField E R
    have ht (t : ℝ) : |τ t| ≤ R := by
      rw [abs_of_nonneg (hc.2.1 t).1]
      exact (hc.2.1 t).2
    have hp (f : ℝ → Phase → Phase)
        (hf : Continuous (fun q : ℝ × Phase => f q.1 q.2))
        (hd : ∀ t, Differentiable ℝ (f t))
        (hD : Continuous (fun q : ℝ × Phase => fderiv ℝ (f q.1) q.2))
        (hn : ∀ t z, ‖fderiv ℝ (f t) z‖ ≤ C * (1 + (L : ℝ)))
        (hv : ∀ t z, ‖f t z‖ ≤ C * (1 + (B : ℝ)))
        (heq : ∀ t z, f t z = clampedFixedField d E R t z) :
        ∃ F : F04Flow.GlobalField Phase,
          (∀ t z, F.toFun t z = clampedFixedField d E R t z) ∧
          (∀ t ∈ Set.Icc 0 R, ∀ z, F.toFun t z = fixedField d E t z) ∧
          (∀ t, ContDiff ℝ 1 (F.toFun t)) ∧
          Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) ∧
          (∀ t z, ‖fderiv ℝ (F.toFun t) z‖ ≤ C * (1 + (L : ℝ))) ∧
          (F.K : ℝ) ≤ C * (1 + (L : ℝ)) ∧
          (∀ t z, ‖F.toFun t z‖ ≤ C * (1 + (B : ℝ))) := by
      let K : NNReal := ⟨C * (1 + (L : ℝ)), by positivity⟩
      have hlip (t : ℝ) : LipschitzWith K (f t) := by
        apply lipschitzWith_of_nnnorm_fderiv_le (hd t)
        intro z
        exact_mod_cast hn t z
      refine ⟨⟨f, hf, K, hlip⟩, heq, ?_, ?_, hD, hn, le_rfl, hv⟩
      · intro t htt z
        change f t z = _
        rw [heq, clampedFixedField, hc.2.2 t htt]
      · intro t
        exact contDiff_one_iff_fderiv.mpr ⟨hd t, hD.comp (continuous_const.prodMk continuous_id)⟩
    cases d with
    | relativistic =>
      let f := F04PhaseClamp.phaseField Dynamics.relativistic e
      have hd (t : ℝ) (z : Phase) := F04PhaseClamp.phaseField_hasFDerivAt Dynamics.relativistic e t (he.2.1 t) z
      have hj := F04PhaseClamp.phaseField_joint_continuity Dynamics.relativistic e he.1 he.2.2.1
      have hl := F04PhaseClamp.phaseField_lipschitz Dynamics.relativistic e L he.2.1 he.2.2.2.2.1
      apply hp f hj.1 (fun t z => (hd t z).1.differentiableAt)
      · convert hj.2 using 1
        funext q
        exact (hd q.1 q.2).2
      · intro t z
        rw [(hd t z).2]
        exact (hl.1 t z).trans (by
          change max (1 : ℝ) (L : ℝ) ≤ C * (1 + (L : ℝ))
          apply max_le <;> nlinarith [L.coe_nonneg])
      · intro t z
        apply max_le
        · exact (F04Velocity.norm_velocity_relativistic_le_one z.2).trans (by nlinarith [B.coe_nonneg])
        · exact (he.2.2.2.1 t z.1).trans (by nlinarith [B.coe_nonneg])
      · intro t z; rfl
    | nonrelativistic =>
      let S (t : ℝ) : Phase →L[ℝ] Space :=
        (ContinuousLinearMap.fst ℝ Space Space) + τ t • (ContinuousLinearMap.snd ℝ Space Space)
      let O (t : ℝ) : Space →L[ℝ] Phase :=
        ((-τ t) • ContinuousLinearMap.id ℝ Space).prod (ContinuousLinearMap.id ℝ Space)
      let f (t : ℝ) (z : Phase) : Phase := O t (e t (S t z))
      let D (t : ℝ) (z : Phase) : Phase →L[ℝ] Phase :=
        (O t).comp ((fderiv ℝ (e t) (S t z)).comp (S t))
      have hs : Continuous S := by
        exact continuous_const.add (hc.1.smul continuous_const)
      have ho : Continuous O := by
        exact (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := Space) (F := Space) (G := Space) ℝ).continuous.comp
          ((hc.1.neg.smul continuous_const).prodMk continuous_const)
      have hmap : Continuous (fun q : ℝ × Phase => (q.1, S q.1 q.2)) :=
        continuous_fst.prodMk ((hs.comp continuous_fst).clm_apply continuous_snd)
      have hfc : Continuous (fun q : ℝ × Phase => f q.1 q.2) :=
        (ho.comp continuous_fst).clm_apply (he.1.comp hmap)
      have hfd (t : ℝ) (z : Phase) : HasFDerivAt (f t) (D t z) z :=
        (O t).hasFDerivAt.comp z (((he.2.1 t) (S t z)).hasFDerivAt.comp z (S t).hasFDerivAt)
      have hDc : Continuous (fun q : ℝ × Phase => D q.1 q.2) :=
        (ho.comp continuous_fst).clm_comp ((he.2.2.1.comp hmap).clm_comp (hs.comp continuous_fst))
      have hsn (t : ℝ) : ‖S t‖ ≤ 1 + R := by
        calc
          ‖S t‖ ≤ ‖ContinuousLinearMap.fst ℝ Space Space‖ +
              ‖τ t • ContinuousLinearMap.snd ℝ Space Space‖ := norm_add_le _ _
          _ ≤ 1 + |τ t| * 1 := add_le_add (ContinuousLinearMap.norm_fst_le ..)
            (by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ..) (abs_nonneg _))
          _ ≤ 1 + R := by simpa using ht t
      have hon (t : ℝ) : ‖O t‖ ≤ 1 + R := by
        rw [ContinuousLinearMap.opNorm_prod]
        apply max_le
        · calc
            _ ≤ ‖-τ t‖ * ‖ContinuousLinearMap.id ℝ Space‖ := norm_smul_le _ _
            _ ≤ R * 1 := mul_le_mul (by simpa using ht t) (ContinuousLinearMap.norm_id_le) (norm_nonneg _) hR0
            _ ≤ 1 + R := by linarith
        · exact (ContinuousLinearMap.norm_id_le).trans (by linarith)
      apply hp f hfc (fun t z => (hfd t z).differentiableAt)
      · convert hDc using 1
        funext q
        exact (hfd q.1 q.2).fderiv
      · intro t z
        rw [(hfd t z).fderiv]
        calc
          ‖D t z‖ ≤ ‖O t‖ * (‖fderiv ℝ (e t) (S t z)‖ * ‖S t‖) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
          _ ≤ (1 + R) * ((L : ℝ) * (1 + R)) := mul_le_mul (hon t)
            (mul_le_mul (he.2.2.2.2.1 t (S t z)) (hsn t) (norm_nonneg _) L.coe_nonneg)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
          _ ≤ C * (1 + (L : ℝ)) := by dsimp [C]; nlinarith [sq_nonneg (1 + R)]
      · intro t z
        calc
          ‖f t z‖ ≤ ‖O t‖ * ‖e t (S t z)‖ := (O t).le_opNorm _
          _ ≤ (1 + R) * (B : ℝ) := mul_le_mul (hon t) (he.2.2.2.1 t (S t z)) (norm_nonneg _) (by positivity)
          _ ≤ C * (1 + (B : ℝ)) := by dsimp [C]; nlinarith [B.coe_nonneg, mul_nonneg hR0 B.coe_nonneg]
      · intro t z
        rfl
  obtain ⟨A,hA,hpack⟩ := hpackage

  obtain ⟨K,hK0,hweight⟩ := F05WeightLogDisplacement.phaseWeight_displacement Q
  obtain ⟨c,hc,hsize⟩ := firstOrderSize_operator_equivalent
  let V : ℝ := A * (1 + (B : ℝ))
  let J : ℝ := Real.exp (K * (V*R+R))
  let C : ℝ := (c*M+1)*J+1
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hC : 0 < C := by dsimp [C,J]; positivity
  refine ⟨C,hC,?_⟩
  intro T S f₀ g₀ f g hf hg hRT hRS hbound hgbound
  have htT (r : ℝ) (hr : r ∈ Set.Icc 0 R) : r ∈ Evolution.times T := ⟨hr.1, hr.2.trans_lt hRT⟩
  have htS (r : ℝ) (hr : r ∈ Set.Icc 0 R) : r ∈ Evolution.times S := ⟨hr.1, hr.2.trans_lt hRS⟩
  have hslice (u₀ : Phase → ℝ) (Q : ℝ) (u : Distribution) (hu : Evolution.LocalClassical W d u₀ Q u)
      (r : ℝ) (hr : r ∈ Evolution.times Q) : ContDiff ℝ 1 (u r) := by
    exact hu.c1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => hr)
  let G : Distribution := fun t z => g t (z.1+t • z.2,z.2)
  have hGbound : Bound0 W R G M := by
    refine ⟨hM,?_⟩
    intro t ht z
    have hv : |g t (z.1+t • z.2,z.2)| ≤ firstOrderSize (g t) (z.1+t • z.2,z.2) := by
      unfold firstOrderSize
      have h1 : 0 ≤ ∑ i : Fin 3, |fderiv ℝ (g t) (z.1+t • z.2,z.2) (basis i,0)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have h2 : 0 ≤ ∑ i : Fin 3, |fderiv ℝ (g t) (z.1+t • z.2,z.2) (0,basis i)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      linarith
    simpa [G,transportedWeight,velocity,F05WeightLogDisplacement.phaseWeight] using hv.trans (hgbound t ht _)
  have hGb (t : ℝ) (ht : t ∈ Set.Icc 0 R) (x : Space) : ‖electricField g t x‖ ≤ (B:ℝ) := by
    have hh := hfield d R ⟨hR,le_rfl⟩ G (fun _ _ => 0) M 0
      (fun r hr => ((hslice g₀ S g hg r (htS r hr)).continuous.comp (by fun_prop)).measurable)
      (fun _ _ => measurable_const) hGbound ⟨le_rfl,by simp⟩ M
      (by simpa [Dist0,Bound0] using hGbound) t ht x
    change ‖electricField g t x‖ ≤ Cb*M
    simpa [G,physicalPull,d,electricField,density] using hh.2.2.2.2
  obtain ⟨Bg,hBg⟩ := hg.field_bounded R ⟨hR,hRS⟩
  let L : NNReal := ⟨max 0 Bg,le_max_left _ _⟩
  have hE : F04PhaseClamp.PrescribedSlab R (electricField g) B L := by
    refine ⟨hR,hg.field_continuous R ⟨hR,hRS⟩,?_,?_,?_,?_⟩
    · intro r hr; exact hg.field_differentiable r (htS r hr)
    · exact hg.derivative_continuous R ⟨hR,hRS⟩
    · exact hGb
    · intro r hr x; exact (hBg r hr x).2.trans (le_max_right _ _)
  obtain ⟨F,hF,hslab,hc1,hjoint,hder,hK,hval⟩ := hpack d (electricField g) B L hE
  have hjointD (u₀ : Phase → ℝ) (Q : ℝ) (u : Distribution) (hu : Evolution.LocalClassical W d u₀ Q u)
      (r : ℝ) (hr0 : 0 < r) (hrQ : r < Q) (z : Phase) :
      DifferentiableAt ℝ (fun q : ℝ × Phase => u q.1 q.2) (r,z) := by
    apply (hu.c1.contDiffAt ?_).differentiableAt (by norm_num)
    exact continuous_fst.continuousAt.preimage_mem_nhds
      (Ico_mem_nhds hr0 hrQ)
  intro a b E₀ D ha hab hb hE₀ hD heq herr t ht z₁
  let z : Phase := (z₁.1-t • z₁.2,z₁.2)
  have hpz : 0 < F05WeightLogDisplacement.phaseWeight Q z := (F05WeightLogDisplacement.phaseWeight_positive_contDiff Q).2 z
  have hat : a ≤ t := ht.1
  have htR : t ≤ R := ht.2.trans hb
  have ht0 : 0 ≤ t := ha.trans hat
  have htime (r : ℝ) (hr : r ∈ Set.Icc a t) : r ∈ Set.Icc 0 R :=
    ⟨ha.trans hr.1, hr.2.trans htR⟩
  let Y (r : ℝ) : Phase := F04Flow.flow F r t z
  let P (r : ℝ) : Phase := ((Y r).1+r • (Y r).2,(Y r).2)
  let q (r : ℝ) := f r (P r) - g r (P r)
  have hY (r : ℝ) : HasDerivAt Y (F.toFun r (Y r)) r :=
    (F04Flow.flow_trajectory F t z).2 r
  have hYc : Continuous Y := continuous_iff_continuousAt.mpr (fun r => (hY r).continuousAt)
  have hPc : Continuous P := (hYc.fst.add (continuous_id.smul hYc.snd)).prodMk hYc.snd
  have hqc : ContinuousOn q (Set.Icc a t) := by
    apply ContinuousOn.sub
    · exact hf.c1.continuousOn.comp (continuous_id.prodMk hPc).continuousOn
        (fun r hr => htT r (htime r hr))
    · exact hg.c1.continuousOn.comp (continuous_id.prodMk hPc).continuousOn
        (fun r hr => htS r (htime r hr))
  have hPd (r : ℝ) (hr : r ∈ Set.Icc a t) :
      HasDerivAt P (velocity d (P r).2, electricField g r (P r).1) r := by
    have hh := hY r
    rw [hslab r (htime r hr)] at hh
    have hx : HasDerivAt (fun s => (Y s).1) (-r • electricField g r ((Y r).1+r • (Y r).2)) r := hh.fst
    have hp : HasDerivAt (fun s => (Y s).2) (electricField g r ((Y r).1+r • (Y r).2)) r := hh.snd
    have hh' : HasDerivAt (fun s => ((Y s).1+s • (Y s).2,(Y s).2))
        (-r • electricField g r ((Y r).1+r • (Y r).2) +
          (r • electricField g r ((Y r).1+r • (Y r).2)+(Y r).2),
          electricField g r ((Y r).1+r • (Y r).2)) r :=
      by
        convert! (hx.add ((hasDerivAt_id r).smul hp)).prodMk hp using 1
        all_goals simp only [one_smul, id_eq]
    convert! hh' using 1
    all_goals simp [P, d, neg_smul, velocity]
  have hsource (u₀ : Phase → ℝ) (Q : ℝ) (u : Distribution) (hu : Evolution.LocalClassical W d u₀ Q u)
      (r : ℝ) (hr : r ∈ Set.Ioo a t) (hrQ : r < Q) :
      HasDerivAt (fun s => u s (P s))
        ((fderiv ℝ (u r) (P r))
          (0, electricField g r (P r).1 - electricField u r (P r).1)) r := by
    have hr0 : 0 < r := lt_of_le_of_lt ha hr.1
    have hrt : r ∈ Evolution.times Q := ⟨hr0.le,hrQ⟩
    let Tj := fderiv ℝ (fun q : ℝ × Phase => u q.1 q.2) (r,P r)
    let Ds := fderiv ℝ (u r) (P r)
    have hj : HasFDerivAt (fun q : ℝ × Phase => u q.1 q.2) Tj (r,P r) :=
      (hjointD u₀ Q u hu r hr0 hrQ (P r)).hasFDerivAt
    have hs : HasFDerivAt (u r) Ds (P r) :=
      (((hslice u₀ Q u hu r hrt).differentiable (by norm_num)) (P r)).hasFDerivAt
    have hspace : ∀ v : Phase, Tj (0,v) = Ds v := by
      have hh := (hj.comp (P r) ((hasFDerivAt_const (c := r) (P r)).prodMk (hasFDerivAt_id (P r)))).unique hs
      intro v
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        zero_apply, ContinuousLinearMap.id_apply] using congrArg (fun L => L v) hh
    have htimeD : HasDerivAt (fun s => u s (P r)) (Tj (1,0)) r := by
      convert! hj.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r (P r))) using 1
    have hPDE := hu.vlasov r hrt (P r).1 (P r).2
    change derivWithin (fun s => u s (P r)) (Set.Ici 0) r + Ds (velocity d (P r).2,electricField u r (P r).1) = 0 at hPDE
    rw [htimeD.hasDerivWithinAt.derivWithin ((uniqueDiffWithinAt_Ici r).mono (Set.Ici_subset_Ici.mpr hr0.le))] at hPDE
    have hh := hj.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hPd r ⟨hr.1.le,hr.2.le⟩))
    have calcT : Tj (1, (velocity d (P r).2, electricField g r (P r).1)) =
        Ds (0, electricField g r (P r).1 - electricField u r (P r).1) := by
      have he : ((1 : ℝ), (velocity d (P r).2, electricField g r (P r).1)) =
          (1,0) + (0,(velocity d (P r).2,electricField g r (P r).1)) := by simp
      rw [he, map_add, hspace]
      have he' : ((0 : Space),electricField g r (P r).1-electricField u r (P r).1) =
          (velocity d (P r).2,electricField g r (P r).1) -
          (velocity d (P r).2,electricField u r (P r).1) := by simp
      rw [he',map_sub]
      change Tj (1,0) + Ds (velocity d (P r).2, electricField g r (P r).1) = _
      change Tj (1,0) + Ds (velocity d (P r).2, electricField u r (P r).1) = 0 at hPDE
      linarith
    convert! hh using 1
    exact calcT.symm
  have hqd (r : ℝ) (hr : r ∈ Set.Ioo a t) :
      HasDerivAt q ((fderiv ℝ (f r) (P r))
        (0,electricField g r (P r).1-electricField f r (P r).1)) r := by
    have h1 := hsource f₀ T f hf r hr ((hr.2.trans_le htR).trans hRT)
    have h2 := hsource g₀ S g hg r hr ((hr.2.trans_le htR).trans hRS)
    simp only [sub_self] at h2
    change HasDerivAt (fun s => g s (P s)) ((fderiv ℝ (g r) (P r)) (0 : Phase)) r at h2
    rw [map_zero] at h2
    exact (h1.sub h2).congr_deriv (sub_zero _)
  have hdisp (r : ℝ) (hr : r ∈ Set.Icc a t) : ‖Y r-z‖ ≤ V*R := by
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Set.univ) (f := Y) (f' := fun s => F.toFun s (Y s))
      (fun s _ => (hY s).hasDerivWithinAt) (fun s _ => hval s _) convex_univ
      (Set.mem_univ t) (Set.mem_univ r)
    have habs : |r-t| ≤ R := by rw [abs_of_nonpos (by linarith [hr.2])]; linarith [(htime r hr).1]
    have hh' : ‖Y r-z‖ ≤ V*|r-t| := by simpa only [Y,F04Flow.flow_initial,Real.norm_eq_abs] using hh
    exact hh'.trans (mul_le_mul_of_nonneg_left habs hV)
  have hweightY (r : ℝ) (hr : r ∈ Set.Icc a t) :
      F05WeightLogDisplacement.phaseWeight Q (Y r) ≤ J * F05WeightLogDisplacement.phaseWeight Q z := by
    exact (hweight z (Y r)).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hdisp r hr]) hK0)) hpz.le)
  have hweakP (r : ℝ) : weakTransportedWeight W α r (P r) =
      F05WeightLogDisplacement.phaseWeight Q (Y r) := by
    simp [weakTransportedWeight,P,d,velocity,F05WeightLogDisplacement.phaseWeight,spatialWeight,Q,momentumWeight]
  have hweightP (r : ℝ) (hr : r ∈ Set.Icc a t) :
      transportedWeight W d r (P r) ≤ J * F05WeightLogDisplacement.phaseWeight Q z := by
    have hh := hweight_le (Y r)
    have he : transportedWeight W d r (P r) = F05WeightLogDisplacement.phaseWeight W (Y r) := by
      simp [P,d,velocity,transportedWeight,F05WeightLogDisplacement.phaseWeight]
    rw [he]
    exact hh.trans (hweightY r hr)
  have hqb (r : ℝ) (hr : r ∈ Set.Ioo a t) :
      ‖deriv q r‖ ≤ C * D * F05WeightLogDisplacement.phaseWeight Q z := by
    have hrcc : r ∈ Set.Icc a t := ⟨hr.1.le,hr.2.le⟩
    have hrs := htime r hrcc
    have hnorm := (hsize (f r) (hslice f₀ T f hf r (htT r hrs)) (P r)).2
    have hnorm' : ‖fderiv ℝ (f r) (P r)‖ ≤ c*M*transportedWeight W d r (P r) := by
      have hh := mul_le_mul_of_nonneg_left (hbound r hrs (P r)) hc.le
      nlinarith [abs_nonneg (f r (P r))]
    have herr' : ‖((0 : Space), electricField g r (P r).1-electricField f r (P r).1)‖ ≤ D := by
      rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),norm_sub_rev]
      exact herr r ⟨hr.1.le,hr.2.le.trans ht.2⟩ (P r).1
    rw [(hqd r hr).deriv]
    calc
      _ ≤ ‖fderiv ℝ (f r) (P r)‖ * ‖((0 : Space),electricField g r (P r).1-electricField f r (P r).1)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (c*M*(J*F05WeightLogDisplacement.phaseWeight Q z))*D :=
        mul_le_mul (hnorm'.trans (mul_le_mul_of_nonneg_left (hweightP r hrcc) (by positivity))) herr' (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        have he : c*M*J ≤ C := by dsimp [C]; nlinarith [Real.exp_pos (K*(V*R+R))]
        nlinarith [mul_nonneg (sub_nonneg.mpr he) (mul_nonneg hD hpz.le)]

  have hi := norm_sub_le_integral_of_norm_deriv_le_of_le hat hqc
    (fun r hr => (hqd r hr).differentiableAt.differentiableWithinAt)
    (ae_of_all _ (fun r hr => hqb r hr)) (intervalIntegrable_const (μ := volume))
  have hqa : |q a| ≤ E₀ * J * F05WeightLogDisplacement.phaseWeight Q z := by
    have hh := heq (P a)
    rw [hweakP] at hh
    exact hh.trans (by nlinarith [hweightY a ⟨le_rfl,hat⟩])
  have hdiff : |q t-q a| ≤ (t-a)*(C*D*F05WeightLogDisplacement.phaseWeight Q z) := by
    simpa only [Real.norm_eq_abs,intervalIntegral.integral_const,smul_eq_mul] using hi
  have hb' : |q t| ≤ C*(E₀+(b-a)*D)*F05WeightLogDisplacement.phaseWeight Q z := by
    have hJ : J ≤ C := by dsimp [C,J]; nlinarith [mul_nonneg (mul_nonneg hc.le hM) (Real.exp_pos (K*(V*R+R))).le]
    have hh := abs_add_le (q t-q a) (q a)
    rw [sub_add_cancel] at hh
    have hab' : 0 ≤ b-a := sub_nonneg.mpr hab
    have hta : t-a ≤ b-a := sub_le_sub_right ht.2 a
    nlinarith [mul_le_mul_of_nonneg_right hta (show 0 ≤ C*D*F05WeightLogDisplacement.phaseWeight Q z by positivity),
      mul_nonneg (mul_nonneg hE₀ (sub_nonneg.mpr hJ)) hpz.le]
  simpa [q,P,Y,d,z,F04Flow.flow_initial,weakTransportedWeight,F05WeightLogDisplacement.phaseWeight,spatialWeight,Q,momentumWeight] using hb'

end varying_data_stability

open HFM.Evolution HFM.Evolution.Remaining HFM.MainChain HFM.F04Flow HFM.F05 HFM.F04PhaseClamp
private theorem cutoff_weak_cauchy {W χ f₀ T} (h₀ : InitialData W f₀)
    (A : CutoffFamily W χ f₀ T) (H : ℝ) (hH : 0 < H) (hHT : H < T)
    (B : OriginalSlabControl A H) :
    ∃ α : ℝ, 1 < α ∧ α < min W.a 3 ∧
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N M : ℕ,
        N₀ ≤ N → N₀ ≤ M → ∀ t ∈ Icc 0 H, ∀ z : Phase,
        |A.solution N t z-A.solution M t z| ≤ ε*weakTransportedWeight W α t z := by
  obtain ⟨α,hα,hαa⟩ := exists_between (lt_min W.a_gt (by norm_num : (1 : ℝ) < 3))
  have hαWa : α < W.a := lt_of_lt_of_le hαa (min_le_left _ _)
  obtain ⟨C,hC,hinit⟩ := cutoff_initial_weak_C1 W χ f₀ h₀ α hα hαa
  have hbase : Tendsto (fun N : ℕ => (N+1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hrate : Tendsto (fun N : ℕ => (N+1 : ℝ) ^ (α-W.a)) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_neg_atTop (sub_pos.mpr hαWa)).comp hbase
    simpa only [neg_sub,Function.comp_def] using hh
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, ∀ z : Phase,
      firstOrderSize (fun q => truncatedData χ f₀ (N+1) q - f₀ q) z ≤
        ε * bracket z.1 ^ (-α) * momentumWeight W z.2 := by
    have hc0 : Tendsto (fun N : ℕ => C * (N+1 : ℝ) ^ (α-W.a)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hrate
    filter_upwards [hc0.eventually (eventually_lt_nhds hε)] with N hN z
    apply (hinit N z).trans
    apply mul_le_mul_of_nonneg_right
    · exact mul_le_mul_of_nonneg_right hN.le (Real.rpow_nonneg (by unfold bracket; positivity) _)
    · unfold momentumWeight gamma bracket
      positivity
  -- First missing evolution estimate: differing data must remain weak-weight Cauchy.
  have hsolutionCauchy : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N M : ℕ,
      N₀ ≤ N → N₀ ≤ M → ∀ t ∈ Icc 0 H, ∀ z : Phase,
      |A.solution N t z - A.solution M t z| ≤ ε * weakTransportedWeight W α t z := by
    let Q : Weights := ⟨α,W.b,0,hα,W.b_gt,le_rfl⟩
    let U : ℕ → Distribution := fun n t z => A.solution n t (z.1+t • z.2,z.2)
    have hp (z : Phase) : 0 < F05WeightLogDisplacement.phaseWeight Q z :=
      (F05WeightLogDisplacement.phaseWeight_positive_contDiff Q).2 z
    have hle (z : Phase) : F05WeightLogDisplacement.phaseWeight W z ≤ F05WeightLogDisplacement.phaseWeight Q z := by
      have hb : 1 ≤ bracket z.1 := by
        unfold bracket
        exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖z.1‖])
      have hl : 1 ≤ logWeight (bracket z.1) := by
        unfold logWeight
        linarith [Real.log_nonneg hb]
      have ha := Real.rpow_le_rpow_of_exponent_le hb (show -W.a ≤ -α by linarith)
      have hs := Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr W.sigma_nonneg)
      unfold F05WeightLogDisplacement.phaseWeight spatialWeight
      simp only [Q,neg_zero,Real.rpow_zero,mul_one,momentumWeight]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg (by linarith) _)).trans (by simpa using ha))
        (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    have hUb (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 H) (z : Phase) :
        |U n t z| ≤ B.bound * F05WeightLogDisplacement.phaseWeight Q z := by
      have hv : |A.solution n t (z.1+t • z.2,z.2)| ≤ firstOrderSize (A.solution n t) (z.1+t • z.2,z.2) := by
        unfold firstOrderSize
        have h1 : 0 ≤ ∑ i : Fin 3, |fderiv ℝ (A.solution n t) (z.1+t • z.2,z.2) (basis i,0)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        have h2 : 0 ≤ ∑ i : Fin 3, |fderiv ℝ (A.solution n t) (z.1+t • z.2,z.2) (0,basis i)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        linarith
      have hh : |U n t z| ≤ B.bound*F05WeightLogDisplacement.phaseWeight W z := by
        simpa [U,transportedWeight,velocity,F05WeightLogDisplacement.phaseWeight] using hv.trans (B.weighted n t ht _)
      exact hh.trans (mul_le_mul_of_nonneg_left (hle z) B.nonneg)
    have hmeas (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 H) : Measurable (U n t) := by
      have hs : ContDiff ℝ 1 (A.solution n t) :=
        (A.classical n).c1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht.1,ht.2.trans_lt hHT⟩)
      exact (hs.continuous.comp (by fun_prop)).measurable
    have hPU (n : ℕ) : HFM.F05.physicalPull .nonrelativistic (U n) = A.solution n := by
      funext t z
      simp [HFM.F05.physicalPull,U]
    obtain ⟨Cs,hCs,hsource⟩ := varying_data_interval_source_bound W α H B.bound hα hαWa
      (hαa.trans_le (min_le_right _ _)) hH.le B.nonneg
    obtain ⟨Ce,hCe,hfield⟩ := HFM.F05.actual_field_difference_bound Q H hH.le
    let δ : ℝ := (2*Cs*Ce)⁻¹
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hhalf : Cs*δ*Ce = (1/2 : ℝ) := by dsimp [δ]; field_simp
    let L : ℝ := 2*Cs+2
    have hL : 1 ≤ L := by dsimp [L]; linarith
    have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
    have hadvance (N M : ℕ) (a b E : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H)
        (hlen : b-a ≤ δ) (hE : 0 ≤ E)
        (hold : ∀ r ∈ Icc 0 a, ∀ z : Phase, |U N r z-U M r z| ≤ E*F05WeightLogDisplacement.phaseWeight Q z) :
        ∀ r ∈ Icc 0 b, ∀ z : Phase, |U N r z-U M r z| ≤ L*E*F05WeightLogDisplacement.phaseWeight Q z := by
      have hb0 : 0 ≤ b := ha.trans hab
      have hbr (r : ℝ) (hr : r ∈ Icc 0 b) : r ∈ Icc 0 H := ⟨hr.1,hr.2.trans hb⟩
      let Sset : Set ℝ := {v | ∃ r ∈ Icc 0 b, ∃ z : Phase, v=|U N r z-U M r z|/F05WeightLogDisplacement.phaseWeight Q z}
      have hne : Sset.Nonempty := ⟨_,0,⟨le_rfl,hb0⟩,0,rfl⟩
      have hbounded : BddAbove Sset := by
        refine ⟨2*B.bound,?_⟩
        rintro v ⟨r,hr,z,rfl⟩
        apply (div_le_iff₀ (hp z)).mpr
        calc
          _ ≤ |U N r z|+|U M r z| := abs_sub _ _
          _ ≤ B.bound*F05WeightLogDisplacement.phaseWeight Q z+B.bound*F05WeightLogDisplacement.phaseWeight Q z := add_le_add (hUb N r (hbr r hr) z) (hUb M r (hbr r hr) z)
          _ = _ := by ring
      let D : ℝ := sSup Sset
      have hquot (r : ℝ) (hr : r ∈ Icc 0 b) (z : Phase) :
          |U N r z-U M r z|/F05WeightLogDisplacement.phaseWeight Q z ≤ D := le_csSup hbounded ⟨r,hr,z,rfl⟩
      have hD : 0 ≤ D := (div_nonneg (abs_nonneg _) (hp 0).le).trans (hquot 0 ⟨le_rfl,hb0⟩ 0)
      have herr (r : ℝ) (hr : r ∈ Icc 0 b) (z : Phase) :
          |U N r z-U M r z| ≤ D*F05WeightLogDisplacement.phaseWeight Q z := (div_le_iff₀ (hp z)).mp (hquot r hr z)
      have hferr (r : ℝ) (hr : r ∈ Icc 0 b) (x : Space) :
          ‖electricField (A.solution N) r x-electricField (A.solution M) r x‖ ≤ Ce*D := by
        have hh := hfield .nonrelativistic b ⟨hb0,hb⟩ (U N) (U M) B.bound B.bound
          (fun s hs => hmeas N s (hbr s hs)) (fun s hs => hmeas M s (hbr s hs))
          ⟨B.nonneg,fun s hs z => hUb N s (hbr s hs) z⟩ ⟨B.nonneg,fun s hs z => hUb M s (hbr s hs) z⟩
          D ⟨hD,herr⟩ r hr x
        simpa only [hPU] using hh.2.2.2.2
      have hs := hsource T T _ _ (A.solution N) (A.solution M) (A.classical N) (A.classical M)
        hHT hHT (B.weighted N) (B.weighted M) a b E (Ce*D) ha hab hb hE (mul_nonneg hCe.le hD)
        (fun z => by
          simpa [U,weakTransportedWeight,F05WeightLogDisplacement.phaseWeight,spatialWeight,Q,momentumWeight]
            using hold a ⟨ha,le_rfl⟩ (z.1-a • z.2,z.2))
        (fun s hs x => hferr s ⟨ha.trans hs.1,hs.2⟩ x)
      have hcoef : Cs*(b-a)*Ce ≤ (1/2 : ℝ) := by
        calc
          _ ≤ Cs*δ*Ce := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen hCs.le) hCe.le
          _ = _ := hhalf
      have hDs : D ≤ (Cs+1)*E+(Cs*(b-a)*Ce)*D := by
        apply csSup_le hne
        rintro v ⟨r,hr,z,rfl⟩
        apply (div_le_iff₀ (hp z)).mpr
        by_cases hra : r ≤ a
        · have hh := hold r ⟨hr.1,hra⟩ z
          have hz := hp z
          nlinarith [mul_nonneg (mul_nonneg hCs.le hE) hz.le,
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCs.le (sub_nonneg.mpr hab)) hCe.le) hD) hz.le]
        · have hh := hs r ⟨le_of_not_ge hra,hr.2⟩ (z.1+r • z.2,z.2)
          have hh' : |U N r z-U M r z| ≤ Cs*(E+(b-a)*(Ce*D))*F05WeightLogDisplacement.phaseWeight Q z := by
            simpa [U,weakTransportedWeight,F05WeightLogDisplacement.phaseWeight,spatialWeight,Q,momentumWeight] using hh
          nlinarith [mul_nonneg hE (hp z).le]
      have hDb : D ≤ L*E := by
        dsimp [L]
        nlinarith [mul_le_mul_of_nonneg_right hcoef hD]
      intro r hr z
      exact (herr r hr z).trans (mul_le_mul_of_nonneg_right hDb (hp z).le)
    obtain ⟨n,hn⟩ := exists_nat_gt (H/δ)
    have hnh : H ≤ (n:ℝ)*δ := ((div_lt_iff₀ hδ).mp hn).le
    intro ε hε
    let η : ℝ := ε/(L^n)
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨N₀,hN₀⟩ := (hsmall (η/2) (by positivity)).exists_forall_of_atTop
    refine ⟨N₀,?_⟩
    intro N M hN hM
    have hinitial (z : Phase) : |U N 0 z-U M 0 z| ≤ η*F05WeightLogDisplacement.phaseWeight Q z := by
      have hval (k : ℕ) (hk : N₀ ≤ k) : |truncatedData χ f₀ (k+1) z-f₀ z| ≤ (η/2)*F05WeightLogDisplacement.phaseWeight Q z := by
        have hv : |truncatedData χ f₀ (k+1) z-f₀ z| ≤ firstOrderSize (fun q => truncatedData χ f₀ (k+1) q-f₀ q) z := by
          unfold firstOrderSize
          have hh1 : 0 ≤ ∑ i : Fin 3, |fderiv ℝ (fun q => truncatedData χ f₀ (k+1) q-f₀ q) z (basis i,0)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
          have hh2 : 0 ≤ ∑ i : Fin 3, |fderiv ℝ (fun q => truncatedData χ f₀ (k+1) q-f₀ q) z (0,basis i)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
          linarith
        simpa [F05WeightLogDisplacement.phaseWeight,spatialWeight,Q,momentumWeight,mul_assoc] using hv.trans (hN₀ k hk z)
      have hh := abs_sub_le (truncatedData χ f₀ (N+1) z) (f₀ z) (truncatedData χ f₀ (M+1) z)
      rw [abs_sub_comm (f₀ z)] at hh
      have hv : |truncatedData χ f₀ (N+1) z-truncatedData χ f₀ (M+1) z| ≤ η*F05WeightLogDisplacement.phaseWeight Q z := by linarith [hval N hN,hval M hM]
      simpa [U,(A.classical N).initial,(A.classical M).initial] using hv
    have hmesh : ∀ k : ℕ, ∀ r ∈ Icc 0 H, r ≤ (k:ℝ)*δ → ∀ z : Phase,
        |U N r z-U M r z| ≤ L^k*η*F05WeightLogDisplacement.phaseWeight Q z := by
      intro k
      induction k with
      | zero =>
        intro r hr hk z
        have he : r=0 := by simpa using le_antisymm hk (by simpa using hr.1)
        subst r
        simpa using hinitial z
      | succ k ih =>
        let a : ℝ := min ((k:ℝ)*δ) H
        let b : ℝ := min (((k+1:ℕ):ℝ)*δ) H
        have ha : 0 ≤ a := le_min (mul_nonneg (Nat.cast_nonneg _) hδ.le) hH.le
        have hab : a ≤ b := min_le_min (by push_cast; nlinarith) le_rfl
        have hb : b ≤ H := min_le_right _ _
        have hlen : b-a ≤ δ := by
          dsimp [a,b]
          by_cases hk : (k:ℝ)*δ ≤ H
          · rw [min_eq_left hk]
            have hh := min_le_left (((k+1:ℕ):ℝ)*δ) H
            push_cast at hh ⊢
            linarith
          · rw [min_eq_right (le_of_not_ge hk)]
            exact (sub_nonpos.mpr (min_le_right _ _)).trans hδ.le
        have hold : ∀ r ∈ Icc 0 a, ∀ z : Phase,
            |U N r z-U M r z| ≤ L^k*η*F05WeightLogDisplacement.phaseWeight Q z := by
          intro r hr z
          exact ih r ⟨hr.1,hr.2.trans (min_le_right _ _)⟩ (hr.2.trans (min_le_left _ _)) z
        have hs := hadvance N M a b (L^k*η) ha hab hb hlen (by positivity) hold
        intro r hr hk z
        simpa [pow_succ,mul_assoc,mul_left_comm,mul_comm] using hs r ⟨hr.1,le_min hk hr.2⟩ z
    intro t ht z
    have hh := hmesh n t ht (ht.2.trans hnh) (z.1-t • z.2,z.2)
    have he : L^n*η=ε := by dsimp [η]; field_simp
    rw [he] at hh
    simpa [U,weakTransportedWeight,F05WeightLogDisplacement.phaseWeight,spatialWeight,Q,momentumWeight] using hh
  exact ⟨α,hα,hαa,hsolutionCauchy⟩


private theorem cutoff_density_limit {W χ f₀ T} (h₀ : InitialData W f₀)
    (A : CutoffFamily W χ f₀ T) (H : ℝ) (hH : 0 < H) (hHT : H < T)
    (B : OriginalSlabControl A H) :
    ∃ α : ℝ, 1 < α ∧ α < min W.a 3 ∧ ∃ F : Distribution,
      ContinuousOn (fun q : ℝ × Phase => F q.1 q.2) {q | q.1 ∈ Icc 0 H} ∧
      (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ t ∈ Icc 0 H, ∀ z,
        |A.solution n t z-F t z| ≤ ε*weakTransportedWeight W α t z) ∧
      (∀ t ∈ Icc 0 H, ∀ z, |F t z| ≤ B.bound*transportedWeight W .nonrelativistic t z) := by
  obtain ⟨α,hα,hαa,hsolutionCauchy⟩ := cutoff_weak_cauchy h₀ A H hH hHT B
  classical
  let w : ℝ → Phase → ℝ := weakTransportedWeight W α
  have hw (t : ℝ) (z : Phase) : 0 < w t z := by
    dsimp [w,weakTransportedWeight,momentumWeight,gamma,bracket]
    positivity
  have hpoint (q : {q : ℝ × Phase | q.1 ∈ Icc 0 H}) :
      ∃ v : ℝ, Tendsto (fun n => A.solution n q.1.1 q.1.2) atTop (𝓝 v) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hsolutionCauchy (ε/(2*w q.1.1 q.1.2)) (div_pos hε (mul_pos (by norm_num) (hw _ _)))
    refine ⟨N,fun n hn m hm => ?_⟩
    rw [Real.dist_eq]
    have hh := hN n m hn hm q.1.1 q.2 q.1.2
    have he : ε/(2*w q.1.1 q.1.2)*w q.1.1 q.1.2=ε/2 := by field_simp [ne_of_gt (hw q.1.1 q.1.2)]
    exact hh.trans_lt (by change ε/(2*w q.1.1 q.1.2)*w q.1.1 q.1.2<ε;rw [he];linarith)
  choose fval hfval using hpoint
  let F : Distribution := fun t z => if ht : t ∈ Icc 0 H then fval ⟨(t,z),ht⟩ else 0
  have hFpoint (t : ℝ) (ht : t ∈ Icc 0 H) (z : Phase) :
      Tendsto (fun n => A.solution n t z) atTop (𝓝 (F t z)) := by
    simpa only [F,dif_pos ht] using hfval ⟨(t,z),ht⟩
  have hFlimit : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
      ∀ t ∈ Icc 0 H, ∀ z : Phase, |A.solution n t z-F t z| ≤ ε*w t z := by
    intro ε hε
    obtain ⟨N,hN⟩ := hsolutionCauchy ε hε
    refine ⟨N,?_⟩
    intro n hn t ht z
    apply le_of_tendsto ((tendsto_const_nhds.sub (hFpoint t ht z)).abs)
    exact eventually_atTop.mpr ⟨N,fun m hm => hN n m hn hm t ht z⟩
  have hwle (t : ℝ) (z : Phase) : w t z ≤ 1 := by
    have hb (x : Space) : 1 ≤ bracket x := by
      unfold bracket
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])
    have hs := Real.rpow_le_one_of_one_le_of_nonpos (hb (z.1-t • z.2)) (show -α ≤ 0 by linarith)
    have hm := Real.rpow_le_one_of_one_le_of_nonpos (hb z.2) (show -W.b ≤ 0 by linarith [W.b_gt])
    dsimp [w,weakTransportedWeight,momentumWeight,gamma]
    exact (mul_le_mul hs hm (Real.rpow_nonneg (by unfold bracket;positivity) _) zero_le_one).trans (by norm_num)
  have hFu : TendstoUniformlyOn (fun n (q : ℝ × Phase) => A.solution n q.1 q.2)
      (fun q => F q.1 q.2) atTop {q | q.1 ∈ Icc 0 H} := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hFlimit (ε/2) (by positivity)
    exact eventually_atTop.mpr ⟨N,fun n hn q hq => by
      rw [dist_comm,Real.dist_eq]
      calc
        _ ≤ (ε/2)*w q.1 q.2 := hN n hn q.1 hq q.2
        _ ≤ ε/2 := (mul_le_mul_of_nonneg_left (hwle q.1 q.2) (by positivity)).trans_eq (mul_one _)
        _ < ε := by linarith⟩
  have hFc : ContinuousOn (fun q : ℝ × Phase => F q.1 q.2) {q | q.1 ∈ Icc 0 H} :=
    hFu.continuousOn (Eventually.frequently (Eventually.of_forall (fun n =>
      (A.classical n).c1.continuousOn.mono (fun q hq => ⟨hq.1,hq.2.trans_lt hHT⟩))))
  have hFb (t : ℝ) (ht : t ∈ Icc 0 H) (z : Phase) :
      |F t z| ≤ B.bound*transportedWeight W .nonrelativistic t z := by
    apply le_of_tendsto (hFpoint t ht z).abs
    apply Eventually.of_forall
    intro n
    have hv : |A.solution n t z| ≤ firstOrderSize (A.solution n t) z := by
      unfold firstOrderSize
      have hh1 : 0 ≤ ∑ i : Fin 3, |fderiv ℝ (A.solution n t) z (basis i,0)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have hh2 : 0 ≤ ∑ i : Fin 3, |fderiv ℝ (A.solution n t) z (0,basis i)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      linarith
    exact hv.trans (B.weighted n t ht z)
  exact ⟨α,hα,hαa,F,hFc,hFlimit,hFb⟩

private theorem cutoff_field_gradient_cauchy {W χ f₀ T}
    (A : CutoffFamily W χ f₀ T) (H : ℝ) (hH : 0 < H) (hHT : H < T)
    (B : OriginalSlabControl A H) (α : ℝ) (hα : 1 < α) (hαa : α < min W.a 3)
    (hsolutionCauchy : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N M : ℕ,
      N₀ ≤ N → N₀ ≤ M → ∀ t ∈ Icc 0 H, ∀ z : Phase,
      |A.solution N t z-A.solution M t z| ≤ ε*weakTransportedWeight W α t z) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N M : ℕ,
      N₀ ≤ N → N₀ ≤ M → ∀ t ∈ Icc 0 H, ∀ x : Space,
      ‖spatialFieldDerivative (A.solution N) t x-spatialFieldDerivative (A.solution M) t x‖ ≤ ε := by
  let Q : Weights := ⟨α,W.b,0,hα,W.b_gt,le_rfl⟩
  let U : ℕ → Distribution := fun n t z => A.solution n t (z.1+t • z.2,z.2)
  have hle (z : Phase) : F05WeightLogDisplacement.phaseWeight W z ≤ F05WeightLogDisplacement.phaseWeight Q z := by
    have hb : 1 ≤ bracket z.1 := by
      unfold bracket
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖z.1‖])
    have hl : 1 ≤ logWeight (bracket z.1) := by
      unfold logWeight
      linarith [Real.log_nonneg hb]
    have ha := Real.rpow_le_rpow_of_exponent_le hb (show -W.a ≤ -α by linarith [hαa.trans_le (min_le_left _ _)] )
    have hs := Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr W.sigma_nonneg)
    unfold F05WeightLogDisplacement.phaseWeight spatialWeight
    simp only [Q,neg_zero,Real.rpow_zero,mul_one,momentumWeight]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg (by linarith) _)).trans (by simpa using ha))
      (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have hPU (n : ℕ) : HFM.F05.physicalPull .nonrelativistic (U n) = A.solution n := by
    funext t z
    simp [HFM.F05.physicalPull,U]
  obtain ⟨Cc,hCc,hcoord⟩ := HFM.F05.physical_to_fixed_operator_control W H hH.le
  let M : ℝ := Cc*B.bound
  have hM : 0 ≤ M := mul_nonneg hCc.le B.nonneg
  have hUr (n : ℕ) := hcoord .nonrelativistic (U n) B.bound B.nonneg (by
      rw [hPU]
      intro t ht
      exact (A.classical n).c1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht.1,ht.2.trans_lt hHT⟩))
    (by rw [hPU];exact B.weighted n)
  have hcontrol (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 H) :
      HFM.F05.FixedDensityControl Q H M (fun _ => U n t) := by
    refine ⟨hM,fun _ _ => (hUr n t ht).1,?_,?_,?_⟩
    · exact ((hUr n t ht).1.continuous.comp continuous_snd).continuousOn
    · exact (((hUr n t ht).1.continuous_fderiv (by norm_num)).comp continuous_snd).continuousOn
    · intro r hr z
      exact ((hUr n t ht).2 z).trans (mul_le_mul_of_nonneg_left (hle z) hM)
  obtain ⟨Cg,hCg,hgrad⟩ := HFM.F05.actual_field_gradient_difference_bound Q H M hH.le hM
  intro ε hε
  let η : ℝ := min 1 (ε/(4*Cg))
  have hη : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hη1 : η ≤ 1 := min_le_left _ _
  let a : ℝ := 1+|Real.log η|
  have ha : 0 < a := by dsimp [a];positivity
  let b : ℝ := ε/(4*Cg*a)
  have hb : 0 < b := by dsimp [b];positivity
  obtain ⟨N,hN⟩ := hsolutionCauchy b hb
  refine ⟨N,?_⟩
  intro n m hn hm t ht x
  have hdist : HFM.F05.Dist0 Q H (fun _ => U n t) (fun _ => U m t) b := by
    refine ⟨hb.le,?_⟩
    intro r hr z
    simpa [U,weakTransportedWeight,F05WeightLogDisplacement.phaseWeight,spatialWeight,Q,momentumWeight]
      using hN n m hn hm t ht (z.1+t • z.2,z.2)
  have hh := (hgrad .nonrelativistic H ⟨hH.le,le_rfl⟩ (fun _ => U n t) (fun _ => U m t)
    (hcontrol n t ht) (hcontrol m t ht) b hdist).2 η hη hη1 t ht x
  have hpull (k : ℕ) : HFM.F05.physicalPull .nonrelativistic (fun _ => U k t) t = A.solution k t := by
    funext z
    simp [U,HFM.F05.physicalPull]
  have hfieldpull (k : ℕ) : electricField (HFM.F05.physicalPull .nonrelativistic (fun _ => U k t)) t = electricField (A.solution k) t := by
    funext x
    simp only [electricField,density,hpull]
  rw [hfieldpull,hfieldpull] at hh
  have h1 : Cg*η ≤ ε/4 := by
    have hh := min_le_right (1:ℝ) (ε/(4*Cg))
    exact (mul_le_mul_of_nonneg_left hh hCg.le).trans_eq (by field_simp)
  have h2 : Cg*a*b = ε/4 := by dsimp [b];field_simp
  change ‖fderiv ℝ (electricField (A.solution n) t) x-fderiv ℝ (electricField (A.solution m) t) x‖ ≤ ε
  exact hh.trans (by dsimp [a] at h2; nlinarith)


private theorem cutoff_field_limit {W χ f₀ T}
    (A : CutoffFamily W χ f₀ T) (H : ℝ) (hH : 0 < H) (hHT : H < T)
    (B : OriginalSlabControl A H) (α : ℝ) (hα : 1 < α) (hαa : α < min W.a 3)
    (F : Distribution)
    (hFc : ContinuousOn (fun q : ℝ × Phase => F q.1 q.2) {q | q.1 ∈ Icc 0 H})
    (hFlimit : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ t ∈ Icc 0 H, ∀ z,
      |A.solution n t z-F t z| ≤ ε*weakTransportedWeight W α t z)
    (hFb : ∀ t ∈ Icc 0 H, ∀ z, |F t z| ≤ B.bound*transportedWeight W .nonrelativistic t z)
    (hgradient : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N M : ℕ,
      N₀ ≤ N → N₀ ≤ M → ∀ t ∈ Icc 0 H, ∀ x : Space,
      ‖spatialFieldDerivative (A.solution N) t x-spatialFieldDerivative (A.solution M) t x‖ ≤ ε) :
    ∃ β : NNReal, HFM.F04PhaseClamp.PrescribedSlab H (electricField F) β β ∧
      (∀ t ∈ Icc 0 H, ∀ x : Space,
        Integrable (fun p : Space => F t (x,p)) ∧
        Integrable (fun y : Space => density F t y • coulomb (x-y))) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ t ∈ Icc 0 H, ∀ x : Space,
      ‖electricField (A.solution n) t x-electricField F t x‖ ≤ ε ∧
      ‖spatialFieldDerivative (A.solution n) t x-spatialFieldDerivative F t x‖ ≤ ε := by
  classical
  let Q : Weights := ⟨α,W.b,0,hα,W.b_gt,le_rfl⟩
  let U : ℕ → Distribution := fun n t z => A.solution n t (z.1+t • z.2,z.2)
  have hle (z : Phase) : F05WeightLogDisplacement.phaseWeight W z ≤ F05WeightLogDisplacement.phaseWeight Q z := by
    have hb : 1 ≤ bracket z.1 := by
      unfold bracket
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖z.1‖])
    have hl : 1 ≤ logWeight (bracket z.1) := by
      unfold logWeight
      linarith [Real.log_nonneg hb]
    have ha := Real.rpow_le_rpow_of_exponent_le hb (show -W.a ≤ -α by linarith [hαa.trans_le (min_le_left _ _)] )
    have hs := Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr W.sigma_nonneg)
    unfold F05WeightLogDisplacement.phaseWeight spatialWeight
    simp only [Q,neg_zero,Real.rpow_zero,mul_one,momentumWeight]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg (by linarith) _)).trans (by simpa using ha))
      (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have hPU (n : ℕ) : HFM.F05.physicalPull .nonrelativistic (U n) = A.solution n := by
    funext t z
    simp [HFM.F05.physicalPull,U]
  obtain ⟨Cc,hCc,hcoord⟩ := HFM.F05.physical_to_fixed_operator_control W H hH.le
  let M : ℝ := Cc*B.bound
  have hM : 0 ≤ M := mul_nonneg hCc.le B.nonneg
  have hUr (n : ℕ) := hcoord .nonrelativistic (U n) B.bound B.nonneg (by
      rw [hPU]
      intro t ht
      exact (A.classical n).c1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht.1,ht.2.trans_lt hHT⟩))
    (by rw [hPU];exact B.weighted n)
  have hcontrol (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 H) :
      HFM.F05.FixedDensityControl Q H M (fun _ => U n t) := by
    refine ⟨hM,fun _ _ => (hUr n t ht).1,?_,?_,?_⟩
    · exact ((hUr n t ht).1.continuous.comp continuous_snd).continuousOn
    · exact (((hUr n t ht).1.continuous_fderiv (by norm_num)).comp continuous_snd).continuousOn
    · intro r hr z
      exact ((hUr n t ht).2 z).trans (mul_le_mul_of_nonneg_left (hle z) hM)
  let V : Distribution := fun t z => F t (z.1+t • z.2,z.2)
  have hPV : HFM.F05.physicalPull .nonrelativistic V = F := by
    funext t z
    simp [HFM.F05.physicalPull,V]
  have hVm (t : ℝ) (ht : t ∈ Icc 0 H) : Measurable (V t) := by
    have hc : Continuous (F t) := hFc.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ht)
    exact (hc.comp (by fun_prop)).measurable
  have hVb : HFM.F05.Bound0 Q H V B.bound := by
    refine ⟨B.nonneg,?_⟩
    intro t ht z
    have hh : |V t z| ≤ B.bound*F05WeightLogDisplacement.phaseWeight W z := by
      simpa [V,transportedWeight,velocity,F05WeightLogDisplacement.phaseWeight] using hFb t ht (z.1+t • z.2,z.2)
    exact hh.trans (mul_le_mul_of_nonneg_left (hle z) B.nonneg)
  have hUb (n : ℕ) : HFM.F05.Bound0 Q H (U n) M := by
    refine ⟨hM,?_⟩
    intro t ht z
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (((hUr n t ht).2 z).trans (mul_le_mul_of_nonneg_left (hle z) hM))
  have hlimfixed (ε : ℝ) (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → HFM.F05.Dist0 Q H (U n) V ε := by
    obtain ⟨N,hN⟩ := hFlimit ε hε
    refine ⟨N,fun n hn => ⟨hε.le,?_⟩⟩
    intro t ht z
    simpa [U,V,weakTransportedWeight,F05WeightLogDisplacement.phaseWeight,spatialWeight,Q,momentumWeight]
      using hN n hn t ht (z.1+t • z.2,z.2)
  obtain ⟨Cv,hCv,hv⟩ := HFM.F05.actual_field_difference_bound Q H hH.le
  let E := electricField F
  let En (n : ℕ) := electricField (A.solution n)
  have hvalues : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
      ∀ t ∈ Icc 0 H, ∀ x : Space, ‖En n t x-E t x‖ ≤ ε := by
    intro ε hε
    obtain ⟨N,hN⟩ := hlimfixed (ε/Cv) (div_pos hε hCv)
    refine ⟨N,fun n hn t ht x => ?_⟩
    have hh := hv .nonrelativistic H ⟨hH.le,le_rfl⟩ (U n) V M B.bound
      (fun t ht => (hUr n t ht).1.continuous.measurable) hVm (hUb n) hVb
      (ε/Cv) (hN n hn) t ht x
    rw [hPU,hPV] at hh
    exact hh.2.2.2.2.trans_eq (by field_simp)
  have hIntegrable (t : ℝ) (ht : t ∈ Icc 0 H) (x : Space) :
      Integrable (fun p : Space => F t (x,p)) ∧
      Integrable (fun y : Space => density F t y • coulomb (x-y)) := by
    obtain ⟨N,hN⟩ := hlimfixed 1 (by norm_num)
    have hh := hv .nonrelativistic H ⟨hH.le,le_rfl⟩ (U N) V M B.bound
      (fun t ht => (hUr N t ht).1.continuous.measurable) hVm (hUb N) hVb
      1 (hN N le_rfl) t ht x
    rw [hPU,hPV] at hh
    exact ⟨hh.2.1,hh.2.2.2.1⟩
  have hvc : TendstoUniformlyOn (fun n (q : ℝ × Space) => En n q.1 q.2)
      (fun q => E q.1 q.2) atTop (slab H) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hvalues (ε/2) (by positivity)
    exact eventually_atTop.mpr ⟨N,fun n hn q hq => by
      rw [dist_comm,dist_eq_norm]
      exact (hN n hn q.1 hq q.2).trans_lt (by linarith)⟩
  have hdc : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n m, N₀ ≤ n → N₀ ≤ m →
      ∀ t ∈ Icc 0 H, ∀ x : Space, ‖fderiv ℝ (En n t) x-fderiv ℝ (En m t) x‖ < ε := by
    intro ε hε
    obtain ⟨N,hN⟩ := hgradient (ε/2) (by positivity)
    exact ⟨N,fun n m hn hm t ht x => (hN n m hn hm t ht x).trans_lt (by linarith)⟩
  let Dn (n : ℕ) (q : ℝ × Space) := fderiv ℝ (En n q.1) q.2
  have huc : UniformCauchySeqOn Dn atTop (slab H) := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hdc ε hε
    exact ⟨N,fun n hn m hm q hq => by rw [dist_eq_norm];exact hN n m hn hm q.1 hq q.2⟩
  have hex (q : slab H) : ∃ v : Space →L[ℝ] Space, Tendsto (fun n => Dn n q) atTop (𝓝 v) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hdc ε hε
    exact ⟨N,fun n hn m hm => by rw [dist_eq_norm];exact hN n m hn hm q.1.1 q.2 q.1.2⟩
  choose K hK using hex
  let J (q : ℝ × Space) : Space →L[ℝ] Space := if hq : q ∈ slab H then K ⟨q,hq⟩ else 0
  have hJ (q : ℝ × Space) (hq : q ∈ slab H) : Tendsto (fun n => Dn n q) atTop (𝓝 (J q)) := by
    simpa only [J,dif_pos hq] using hK ⟨q,hq⟩
  have hdu : TendstoUniformlyOn Dn J atTop (slab H) := huc.tendstoUniformlyOn_of_tendsto hJ
  have hcontE : ContinuousOn (fun q : ℝ × Space => E q.1 q.2) (slab H) :=
    hvc.continuousOn (Eventually.frequently (Eventually.of_forall (fun n =>
      (A.classical n).field_continuous H ⟨hH.le,hHT⟩)))
  have hcontJ : ContinuousOn J (slab H) :=
    hdu.continuousOn (Eventually.frequently (Eventually.of_forall (fun n =>
      (A.classical n).derivative_continuous H ⟨hH.le,hHT⟩)))
  have hder (t : ℝ) (ht : t ∈ Icc 0 H) (x : Space) : HasFDerivAt (E t) (J (t,x)) x := by
    refine hasFDerivAt_of_tendstoUniformly
      (f := fun n => En n t) (f' := fun n x => Dn n (t,x))
      (l := atTop) (g := E t) (g' := fun y => J (t,y)) ?_ ?_ ?_ x
    · apply Metric.tendstoUniformly_iff.mpr
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hdu ε hε] with n hn x
      exact hn (t,x) ht
    · intro n y
      exact ((A.classical n).field_differentiable t ⟨ht.1,ht.2.trans_lt hHT⟩ y).hasFDerivAt
    · intro y
      exact hvc.tendsto_at (x := (t,y)) ht
  have hdf (t : ℝ) (ht : t ∈ Icc 0 H) (x : Space) : fderiv ℝ (E t) x=J (t,x) := (hder t ht x).fderiv
  have hjoint : ContinuousOn (fun q : ℝ × Space => fderiv ℝ (E q.1) q.2) (slab H) :=
    hcontJ.congr (fun q hq => hdf q.1 hq q.2)
  have hC1 (t : ℝ) (ht : t ∈ Icc 0 H) : ContDiff ℝ 1 (E t) := by
    apply contDiff_one_iff_fderiv.mpr
    refine ⟨fun x => (hder t ht x).differentiableAt,?_⟩
    exact hjoint.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ht)
  have hfinal : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
      ∀ t ∈ Icc 0 H, ∀ x : Space,
      ‖En n t x-E t x‖ ≤ ε ∧ ‖fderiv ℝ (En n t) x-fderiv ℝ (E t) x‖ ≤ ε := by
    intro ε hε
    obtain ⟨N,hN⟩ := hvalues ε hε
    obtain ⟨N',hN'⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hdu ε hε)
    refine ⟨max N N',fun n hn t ht x => ⟨hN n ((le_max_left _ _).trans hn) t ht x,?_⟩⟩
    rw [hdf t ht x]
    exact (by simpa only [dist_comm,dist_eq_norm] using hN' n ((le_max_right _ _).trans hn) (t,x) ht : ‖fderiv ℝ (En n t) x-J (t,x)‖ < ε).le
  let β : NNReal := ⟨B.bound,B.nonneg⟩
  refine ⟨β,?_,hIntegrable,hfinal⟩
  refine ⟨hH.le,hcontE,fun t ht x => (hder t ht x).differentiableAt,hjoint,?_,?_⟩
  · intro t ht x
    exact le_of_tendsto (hvc.tendsto_at (x := (t,x)) ht |>.norm)
      (Eventually.of_forall (fun n => (B.fields n t ht x).1))
  · intro t ht x
    rw [hdf t ht x]
    exact le_of_tendsto (hJ (t,x) ht |>.norm)
      (Eventually.of_forall (fun n => (B.fields n t ht x).2))


private theorem forward_label_derivative_tendsto_uniformly
    (H : ℝ) (Fₙ : ℕ → F04Flow.GlobalField Phase) (F : F04Flow.GlobalField Phase)
    (B K : NNReal) (h : FlowDerivativeApproximation H Fₙ F B K) :
    (∀ (n : ℕ) (t : ℝ) (z : Phase),
      HasFDerivAt (fun y : Phase => F04Flow.flow (Fₙ n) t 0 y)
        (fderiv ℝ (fun y : Phase => F04Flow.flow (Fₙ n) t 0 y) z) z) ∧
    (∀ (t : ℝ) (z : Phase),
      HasFDerivAt (fun y : Phase => F04Flow.flow F t 0 y)
        (fderiv ℝ (fun y : Phase => F04Flow.flow F t 0 y) z) z) ∧
    ∀ S : Set Phase, IsCompact S →
      TendstoUniformlyOn
        (fun n (q : ℝ × Phase) =>
          fderiv ℝ (fun y : Phase => F04Flow.flow (Fₙ n) q.1 0 y) q.2)
        (fun q : ℝ × Phase =>
          fderiv ℝ (fun y : Phase => F04Flow.flow F q.1 0 y) q.2)
        atTop (flowCylinder H S) := by
  have hdseq (n : ℕ) (t : ℝ) (z : Phase) : HasFDerivAt
      (fun y : Phase => F04Flow.flow (Fₙ n) t 0 y)
      (fderiv ℝ (fun y : Phase => F04Flow.flow (Fₙ n) t 0 y) z) z := by
    obtain ⟨hA, hh⟩ := F04InitialDerivative.hasFDerivAt_flow_initial (Fₙ n)
      (fun r => (h.sequence_c1 n r).differentiable (by norm_num))
      (h.sequence_derivative_continuous n) K (h.sequence_derivative_bound n) 0
    exact (hh t z).differentiableAt.hasFDerivAt
  have hdlim (t : ℝ) (z : Phase) : HasFDerivAt
      (fun y : Phase => F04Flow.flow F t 0 y)
      (fderiv ℝ (fun y : Phase => F04Flow.flow F t 0 y) z) z := by
    obtain ⟨hA, hh⟩ := F04InitialDerivative.hasFDerivAt_flow_initial F
      (fun r => (h.limit_c1 r).differentiable (by norm_num))
      h.limit_derivative_continuous K h.limit_derivative_bound 0
    exact (hh t z).differentiableAt.hasFDerivAt
  have hlinear (A D : ℝ → Phase →L[ℝ] Phase)
      (U V : ℝ → Phase →L[ℝ] Phase) (t η : ℝ)
      (ht : t ∈ Set.Icc 0 H) (hη : 0 ≤ η)
      (hU : ∀ r, HasDerivAt U ((A r).comp (U r)) r)
      (hV : ∀ r, HasDerivAt V ((D r).comp (V r)) r)
      (hinit : U 0 = V 0)
      (hA : ∀ r ∈ Set.Icc 0 t, ‖A r‖ ≤ (K : ℝ))
      (hVbound : ∀ r ∈ Set.Icc 0 t, ‖V r‖ ≤ Real.exp ((K : ℝ)*H))
      (hcoeff : ∀ r ∈ Set.Icc 0 t, ‖A r-D r‖ ≤ η) :
      ‖U t-V t‖ ≤ η * (Real.exp ((K : ℝ)*H) / ((K : ℝ)+1) *
        (Real.exp (((K : ℝ)+1)*H)-1)) := by
    let C := Real.exp ((K : ℝ)*H)
    let M : ℝ := (K : ℝ)+1
    have hC : 0 < C := Real.exp_pos _
    have hM : 0 < M := by dsimp [M]; positivity
    let R (r : ℝ) := U r-V r
    let E (r : ℝ) := (A r).comp (U r)-(D r).comp (V r)
    have hder (r : ℝ) : HasDerivAt R (E r) r := (hU r).sub (hV r)
    have hzero : R 0 = 0 := by simp [R,hinit]
    have hcont : Continuous R := continuous_iff_continuousAt.mpr (fun r => (hder r).continuousAt)
    have hforce (r : ℝ) (hr : r ∈ Set.Icc 0 t) : ‖E r‖ ≤ M*‖R r‖+η*C := by
      have hid : E r = (A r).comp (R r)+(A r-D r).comp (V r) := by
        simp only [E,R,ContinuousLinearMap.comp_sub,ContinuousLinearMap.sub_comp]
        abel
      rw [hid]
      calc
        ‖_ + _‖ ≤ ‖(A r).comp (R r)‖ + ‖(A r-D r).comp (V r)‖ := norm_add_le _ _
        _ ≤ (K : ℝ)*‖R r‖+η*C := add_le_add
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (hA r hr) (norm_nonneg _)))
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul (hcoeff r hr) (hVbound r hr) (norm_nonneg _) hη))
        _ ≤ M*‖R r‖+η*C := by dsimp [M]; nlinarith [norm_nonneg (R r)]
    have hg := norm_le_gronwallBound_of_norm_deriv_right_le
      (K := M) (ε := η*C) (δ := 0) (hcont.continuousOn : ContinuousOn R (Set.Icc 0 t))
      (fun r _ => (hder r).hasDerivWithinAt)
      (by rw [hzero];simp) (fun r hr => hforce r ⟨hr.1,hr.2.le⟩)
      t (show t ∈ Set.Icc 0 t from ⟨ht.1,le_rfl⟩)
    calc
      ‖U t-V t‖ ≤ gronwallBound 0 M (η*C) t := by simpa only [R,sub_zero] using hg
      _ ≤ gronwallBound 0 M (η*C) H :=
        (gronwallBound_mono (δ := 0) (K := M) (ε := η*C)
          (by norm_num) (mul_nonneg hη hC.le) hM.le) ht.2
      _ = _ := by rw [gronwallBound_of_K_ne_0 (ne_of_gt hM)]; dsimp [C,M]; ring
  have hactual (n : ℕ) (t : ℝ) (z : Phase) (η : ℝ)
      (ht : t ∈ Set.Icc 0 H) (hη : 0 ≤ η)
      (hcoeff : ∀ r ∈ Set.Icc 0 t,
        ‖fderiv ℝ ((Fₙ n).toFun r) (F04Flow.flow (Fₙ n) r 0 z) -
          fderiv ℝ (F.toFun r) (F04Flow.flow F r 0 z)‖ ≤ η) :
      ‖fderiv ℝ (fun y : Phase => F04Flow.flow (Fₙ n) t 0 y) z -
        fderiv ℝ (fun y : Phase => F04Flow.flow F t 0 y) z‖ ≤
      η * (Real.exp ((K : ℝ)*H) / ((K : ℝ)+1) *
        (Real.exp (((K : ℝ)+1)*H)-1)) := by
    obtain ⟨hAn, hdn⟩ := F04InitialDerivative.hasFDerivAt_flow_initial (Fₙ n)
      (fun r => (h.sequence_c1 n r).differentiable (by norm_num))
      (h.sequence_derivative_continuous n) K (h.sequence_derivative_bound n) 0
    obtain ⟨hA, hd⟩ := F04InitialDerivative.hasFDerivAt_flow_initial F
      (fun r => (h.limit_c1 r).differentiable (by norm_num))
      h.limit_derivative_continuous K h.limit_derivative_bound 0
    let U := F04InitialDerivative.variational (Fₙ n) 0 K hAn (h.sequence_derivative_bound n)
    let V := F04InitialDerivative.variational F 0 K hA h.limit_derivative_bound
    have hUn := Classical.choose_spec (F04Variation.linear_variational_IVP
      (F04InitialDerivative.coefficient (Fₙ n) 0 z) (hAn z) K
      (fun r => h.sequence_derivative_bound n r (F04Flow.flow (Fₙ n) r 0 z)) 0)
    have hVl := Classical.choose_spec (F04Variation.linear_variational_IVP
      (F04InitialDerivative.coefficient F 0 z) (hA z) K
      (fun r => h.limit_derivative_bound r (F04Flow.flow F r 0 z)) 0)
    rw [(hdn t z).fderiv, (hd t z).fderiv]
    refine hlinear (F04InitialDerivative.coefficient (Fₙ n) 0 z)
      (F04InitialDerivative.coefficient F 0 z) (fun r => U r z) (fun r => V r z) t η ht hη ?_ ?_ ?_ ?_ ?_ ?_
    · exact hUn.2.2.1
    · exact hVl.2.2.1
    · exact hUn.2.1.trans hVl.2.1.symm
    · intro r hr
      exact h.sequence_derivative_bound n r _
    · intro r hr
      have hh : |r-0| ≤ H := by rw [sub_zero,abs_of_nonneg hr.1];exact hr.2.trans ht.2
      exact (hVl.2.2.2.1 r).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh K.coe_nonneg))
    · exact hcoeff
  refine ⟨hdseq, hdlim, ?_⟩
  intro S hS
  have hcoeff_limit : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ t ∈ Set.Icc 0 H, ∀ z ∈ S, ∀ r ∈ Set.Icc 0 t,
        ‖fderiv ℝ ((Fₙ n).toFun r) (F04Flow.flow (Fₙ n) r 0 z) -
          fderiv ℝ (F.toFun r) (F04Flow.flow F r 0 z)‖ ≤ ε := by
    have hflow_limit : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
        ∀ t ∈ Set.Icc 0 H, ∀ z : Phase, ∀ r ∈ Set.Icc 0 t,
          ‖F04Flow.flow (Fₙ n) r 0 z-F04Flow.flow F r 0 z‖ ≤ δ := by
      intro δ hδ
      let M : ℝ := (K : ℝ)+1
      let D := (Real.exp (M*H)-1)/M
      have hM : 0 < M := by dsimp [M]; positivity
      have hD : 0 ≤ D := div_nonneg
        (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hM.le h.horizon_nonneg))) hM.le
      let μ := δ/(D+1)
      have hμ : 0 < μ := div_pos hδ (by linarith)
      have he := (Metric.tendstoUniformlyOn_iff.1 h.value_convergence) μ hμ
      filter_upwards [he] with n hn
      intro t ht z r hr
      let R (u : ℝ) := F04Flow.flow (Fₙ n) u 0 z-F04Flow.flow F u 0 z
      let E (u : ℝ) := (Fₙ n).toFun u (F04Flow.flow (Fₙ n) u 0 z)-F.toFun u (F04Flow.flow F u 0 z)
      have hd (u : ℝ) : HasDerivAt R (E u) u :=
        ((F04Flow.flow_trajectory (Fₙ n) 0 z).2 u).sub ((F04Flow.flow_trajectory F 0 z).2 u)
      have hzero : R 0 = 0 := by simp [R,F04Flow.flow_initial]
      have hcont : Continuous R := continuous_iff_continuousAt.mpr (fun u => (hd u).continuousAt)
      have hforce (u : ℝ) (hu : u ∈ Set.Icc 0 t) : ‖E u‖ ≤ M*‖R u‖+μ := by
        have huH : u ∈ Set.Icc 0 H := ⟨hu.1,hu.2.trans ht.2⟩
        have herr : ‖(Fₙ n).toFun u (F04Flow.flow F u 0 z)-F.toFun u (F04Flow.flow F u 0 z)‖ ≤ μ := by
          simpa only [dist_eq_norm,norm_sub_rev] using (hn (u,F04Flow.flow F u 0 z) huH).le
        have hl := (h.sequence_lipschitz n u).norm_sub_le
          (F04Flow.flow (Fₙ n) u 0 z) (F04Flow.flow F u 0 z)
        have hb := norm_sub_le_norm_sub_add_norm_sub
          ((Fₙ n).toFun u (F04Flow.flow (Fₙ n) u 0 z))
          ((Fₙ n).toFun u (F04Flow.flow F u 0 z)) (F.toFun u (F04Flow.flow F u 0 z))
        change ‖E u‖ ≤ _ at hb
        dsimp [R,E,M] at *
        nlinarith [norm_nonneg (F04Flow.flow (Fₙ n) u 0 z-F04Flow.flow F u 0 z)]
      have hg := norm_le_gronwallBound_of_norm_deriv_right_le
        (K := M) (ε := μ) (δ := 0) (hcont.continuousOn : ContinuousOn R (Set.Icc 0 r))
        (fun u _ => (hd u).hasDerivWithinAt)
        (by rw [hzero];simp)
        (fun u hu => hforce u ⟨hu.1,hu.2.le.trans hr.2⟩)
        r (show r ∈ Set.Icc 0 r from ⟨hr.1,le_rfl⟩)
      calc
        ‖F04Flow.flow (Fₙ n) r 0 z-F04Flow.flow F r 0 z‖ ≤ gronwallBound 0 M μ r := by
          simpa only [R,sub_zero] using hg
        _ ≤ gronwallBound 0 M μ H := (gronwallBound_mono (δ := 0) (K := M) (ε := μ)
          (by norm_num) hμ.le hM.le) (hr.2.trans ht.2)
        _ = μ*D := by rw [gronwallBound_of_K_ne_0 hM.ne']; dsimp [D]; ring
        _ ≤ δ := by
          have he : μ*(D+1)=δ := by dsimp [μ]; field_simp
          nlinarith
    obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
    let T := Metric.closedBall (0 : Phase) (R+(B : ℝ)*H)
    have hTc : IsCompact T := isCompact_closedBall _ _
    have htraj (G : F04Flow.GlobalField Phase) (hb : ∀ t z, ‖G.toFun t z‖ ≤ (B : ℝ))
        (t : ℝ) (ht : t ∈ Set.Icc 0 H) (z : Phase) (hz : z ∈ S)
        (r : ℝ) (hr : r ∈ Set.Icc 0 t) : F04Flow.flow G r 0 z ∈ T := by
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := (Set.univ : Set ℝ))
        (fun u _ => ((F04Flow.flow_trajectory G 0 z).2 u).hasDerivWithinAt)
        (fun u _ => hb u (F04Flow.flow G u 0 z)) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
        (Set.mem_univ (0:ℝ)) (Set.mem_univ r)
      rw [F04Flow.flow_initial] at hm
      have habs : ‖r-0‖ ≤ H := by rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg hr.1];exact hr.2.trans ht.2
      have hb' := norm_le_norm_sub_add (F04Flow.flow G r 0 z) z
      simp only [T, Metric.mem_closedBall, dist_zero_right]
      have hh := hb'.trans (add_le_add (hm.trans (mul_le_mul_of_nonneg_left habs B.coe_nonneg)) (hR z hz))
      simpa only [add_comm] using hh
    intro ε hε
    have hcpt : IsCompact (Set.Icc 0 H ×ˢ T) := isCompact_Icc.prod hTc
    obtain ⟨δ,hδ,huc⟩ := Metric.uniformContinuousOn_iff.mp
      (hcpt.uniformContinuousOn_of_continuous h.limit_derivative_continuous.continuousOn) (ε/2) (by positivity)
    have hd := Metric.tendstoUniformlyOn_iff.1 (h.derivative_convergence T hTc) (ε/2) (by positivity)
    filter_upwards [hflow_limit (δ/2) (by positivity),hd] with n hn hdn
    intro t ht z hz r hr
    have hrH : r ∈ Set.Icc 0 H := ⟨hr.1,hr.2.trans ht.2⟩
    have hxn := htraj (Fₙ n) (h.sequence_value_bound n) t ht z hz r hr
    have hx := htraj F h.limit_value_bound t ht z hz r hr
    have hdist : dist (r,F04Flow.flow (Fₙ n) r 0 z) (r,F04Flow.flow F r 0 z) < δ := by
      change max (dist r r) (dist (F04Flow.flow (Fₙ n) r 0 z) (F04Flow.flow F r 0 z)) < δ
      rw [dist_self, max_eq_right dist_nonneg]
      exact (show dist (F04Flow.flow (Fₙ n) r 0 z) (F04Flow.flow F r 0 z) ≤ δ/2 by
        simpa only [dist_eq_norm] using hn t ht z r hr).trans_lt (by linarith)
    have h1 := hdn (r,F04Flow.flow (Fₙ n) r 0 z) ⟨hrH,hxn⟩
    have h2 := huc (r,F04Flow.flow (Fₙ n) r 0 z) ⟨hrH,hxn⟩ (r,F04Flow.flow F r 0 z) ⟨hrH,hx⟩ hdist
    rw [dist_eq_norm,norm_sub_rev] at h1
    rw [dist_eq_norm] at h2
    exact (norm_sub_le_norm_sub_add_norm_sub
      (fderiv ℝ ((Fₙ n).toFun r) (F04Flow.flow (Fₙ n) r 0 z))
      (fderiv ℝ (F.toFun r) (F04Flow.flow (Fₙ n) r 0 z))
      (fderiv ℝ (F.toFun r) (F04Flow.flow F r 0 z))).trans (by linarith)
  let C := Real.exp ((K : ℝ)*H) / ((K : ℝ)+1) *
    (Real.exp (((K : ℝ)+1)*H)-1)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr
      (Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) h.horizon_nonneg)))
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  let η := ε/(C+1)
  have hη : 0 < η := div_pos hε (by linarith)
  filter_upwards [hcoeff_limit η hη] with n hn
  intro q hq
  have ht : q.1 ∈ Set.Icc 0 H := hq.1
  have hz : q.2 ∈ S := hq.2
  have hh := hactual n q.1 q.2 η ht hη.le (hn q.1 ht q.2 hz)
  rw [dist_eq_norm, norm_sub_rev]
  have he : η*(C+1)=ε := by dsimp [η]; field_simp
  change ‖fderiv ℝ (fun y : Phase => F04Flow.flow (Fₙ n) q.1 0 y) q.2 -
      fderiv ℝ (fun y : Phase => F04Flow.flow F q.1 0 y) q.2‖ < ε
  change _ ≤ η*C at hh
  nlinarith


private theorem flow_value_limits
    (H : ℝ) (Fₙ : ℕ → F04Flow.GlobalField Phase) (F : F04Flow.GlobalField Phase)
    (B K : NNReal) (h : FlowDerivativeApproximation H Fₙ F B K) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc 0 H, ∀ z : Phase,
      ‖F04Flow.flow (Fₙ n) t 0 z-F04Flow.flow F t 0 z‖ ≤ ε ∧
      ‖F04Flow.flow (Fₙ n) 0 t z-F04Flow.flow F 0 t z‖ ≤ ε := by
  have hback : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ∀ t ∈ Set.Icc 0 H, ∀ z : Phase, ∀ r ∈ Set.Icc 0 t,
        ‖F04Flow.flow (Fₙ n) r t z-F04Flow.flow F r t z‖ ≤ δ := by
    intro δ hδ
    let M : ℝ := (K : ℝ)+1
    let D := (Real.exp (M*H)-1)/M
    have hM : 0 < M := by dsimp [M]; positivity
    have hD : 0 ≤ D := div_nonneg
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hM.le h.horizon_nonneg))) hM.le
    let μ := δ/(D+1)
    have hμ : 0 < μ := div_pos hδ (by linarith)
    have he := (Metric.tendstoUniformlyOn_iff.1 h.value_convergence) μ hμ
    filter_upwards [he] with n hn
    intro t ht z r hr
    let R (u : ℝ) := F04Flow.flow (Fₙ n) u t z-F04Flow.flow F u t z
    let E (u : ℝ) := (Fₙ n).toFun u (F04Flow.flow (Fₙ n) u t z)-F.toFun u (F04Flow.flow F u t z)
    have hd (u : ℝ) : HasDerivAt R (E u) u :=
      ((F04Flow.flow_trajectory (Fₙ n) t z).2 u).sub ((F04Flow.flow_trajectory F t z).2 u)
    have hzero : R t = 0 := by simp [R,F04Flow.flow_initial]
    have hcont : Continuous R := continuous_iff_continuousAt.mpr (fun u => (hd u).continuousAt)
    have hforce (u : ℝ) (hu : u ∈ Set.Icc 0 t) : ‖E u‖ ≤ M*‖R u‖+μ := by
      have huH : u ∈ Set.Icc 0 H := ⟨hu.1,hu.2.trans ht.2⟩
      have herr : ‖(Fₙ n).toFun u (F04Flow.flow F u t z)-F.toFun u (F04Flow.flow F u t z)‖ ≤ μ := by
        simpa only [dist_eq_norm,norm_sub_rev] using (hn (u,F04Flow.flow F u t z) huH).le
      have hl := (h.sequence_lipschitz n u).norm_sub_le
        (F04Flow.flow (Fₙ n) u t z) (F04Flow.flow F u t z)
      have hb := norm_sub_le_norm_sub_add_norm_sub
        ((Fₙ n).toFun u (F04Flow.flow (Fₙ n) u t z))
        ((Fₙ n).toFun u (F04Flow.flow F u t z)) (F.toFun u (F04Flow.flow F u t z))
      change ‖E u‖ ≤ _ at hb
      dsimp [R,E,M] at *
      nlinarith [norm_nonneg (F04Flow.flow (Fₙ n) u t z-F04Flow.flow F u t z)]
    have hdneg (u : ℝ) : HasDerivAt (fun u => R (-u)) (-E (-u)) u := by
      simpa only [Function.comp_def,neg_one_smul] using (hd (-u)).scomp u (hasDerivAt_neg u)
    have hg := norm_le_gronwallBound_of_norm_deriv_right_le
      (K := M) (ε := μ) (δ := 0)
      ((hcont.comp continuous_neg).continuousOn : ContinuousOn (fun u => R (-u)) (Set.Icc (-t) (-r)))
      (fun u _ => (hdneg u).hasDerivWithinAt)
      (by simpa using (show ‖R t‖ ≤ 0 by rw [hzero]; simp))
      (fun u hu => by rw [norm_neg]; exact hforce (-u) ⟨by linarith [hu.2,hr.1],by linarith [hu.1]⟩)
      (-r) (show -r ∈ Set.Icc (-t) (-r) from ⟨by linarith [hr.2],le_rfl⟩)
    simp only [Function.comp_def,neg_neg] at hg
    have hh : t-r ≤ H := by linarith [ht.2,hr.1]
    calc
      ‖F04Flow.flow (Fₙ n) r t z-F04Flow.flow F r t z‖ ≤ gronwallBound 0 M μ (t-r) := by
        simpa only [R,sub_neg_eq_add,neg_add_eq_sub] using hg
      _ ≤ gronwallBound 0 M μ H := (gronwallBound_mono (δ := 0) (K := M) (ε := μ)
        (by norm_num) hμ.le hM.le) hh
      _ = μ*D := by rw [gronwallBound_of_K_ne_0 hM.ne']; dsimp [D]; ring
      _ ≤ δ := by
        have he : μ*(D+1)=δ := by dsimp [μ]; field_simp
        nlinarith
  have hforward : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ∀ t ∈ Set.Icc 0 H, ∀ z : Phase, ∀ r ∈ Set.Icc 0 t,
        ‖F04Flow.flow (Fₙ n) r 0 z-F04Flow.flow F r 0 z‖ ≤ δ := by
    intro δ hδ
    let M : ℝ := (K : ℝ)+1
    let D := (Real.exp (M*H)-1)/M
    have hM : 0 < M := by dsimp [M]; positivity
    have hD : 0 ≤ D := div_nonneg
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hM.le h.horizon_nonneg))) hM.le
    let μ := δ/(D+1)
    have hμ : 0 < μ := div_pos hδ (by linarith)
    have he := (Metric.tendstoUniformlyOn_iff.1 h.value_convergence) μ hμ
    filter_upwards [he] with n hn
    intro t ht z r hr
    let R (u : ℝ) := F04Flow.flow (Fₙ n) u 0 z-F04Flow.flow F u 0 z
    let E (u : ℝ) := (Fₙ n).toFun u (F04Flow.flow (Fₙ n) u 0 z)-F.toFun u (F04Flow.flow F u 0 z)
    have hd (u : ℝ) : HasDerivAt R (E u) u :=
      ((F04Flow.flow_trajectory (Fₙ n) 0 z).2 u).sub ((F04Flow.flow_trajectory F 0 z).2 u)
    have hzero : R 0 = 0 := by simp [R,F04Flow.flow_initial]
    have hcont : Continuous R := continuous_iff_continuousAt.mpr (fun u => (hd u).continuousAt)
    have hforce (u : ℝ) (hu : u ∈ Set.Icc 0 t) : ‖E u‖ ≤ M*‖R u‖+μ := by
      have huH : u ∈ Set.Icc 0 H := ⟨hu.1,hu.2.trans ht.2⟩
      have herr : ‖(Fₙ n).toFun u (F04Flow.flow F u 0 z)-F.toFun u (F04Flow.flow F u 0 z)‖ ≤ μ := by
        simpa only [dist_eq_norm,norm_sub_rev] using (hn (u,F04Flow.flow F u 0 z) huH).le
      have hl := (h.sequence_lipschitz n u).norm_sub_le
        (F04Flow.flow (Fₙ n) u 0 z) (F04Flow.flow F u 0 z)
      have hb := norm_sub_le_norm_sub_add_norm_sub
        ((Fₙ n).toFun u (F04Flow.flow (Fₙ n) u 0 z))
        ((Fₙ n).toFun u (F04Flow.flow F u 0 z)) (F.toFun u (F04Flow.flow F u 0 z))
      change ‖E u‖ ≤ _ at hb
      dsimp [R,E,M] at *
      nlinarith [norm_nonneg (F04Flow.flow (Fₙ n) u 0 z-F04Flow.flow F u 0 z)]
    have hg := norm_le_gronwallBound_of_norm_deriv_right_le
      (K := M) (ε := μ) (δ := 0) (hcont.continuousOn : ContinuousOn R (Set.Icc 0 r))
      (fun u _ => (hd u).hasDerivWithinAt)
      (by rw [hzero];simp)
      (fun u hu => hforce u ⟨hu.1,hu.2.le.trans hr.2⟩)
      r (show r ∈ Set.Icc 0 r from ⟨hr.1,le_rfl⟩)
    calc
      ‖F04Flow.flow (Fₙ n) r 0 z-F04Flow.flow F r 0 z‖ ≤ gronwallBound 0 M μ r := by
        simpa only [R,sub_zero] using hg
      _ ≤ gronwallBound 0 M μ H := (gronwallBound_mono (δ := 0) (K := M) (ε := μ)
        (by norm_num) hμ.le hM.le) (hr.2.trans ht.2)
      _ = μ*D := by rw [gronwallBound_of_K_ne_0 hM.ne']; dsimp [D]; ring
      _ ≤ δ := by
        have he : μ*(D+1)=δ := by dsimp [μ]; field_simp
        nlinarith
  intro ε hε
  filter_upwards [hback ε hε,hforward ε hε] with n hn hm
  intro t ht z
  exact ⟨hm t ht z t ⟨ht.1,le_rfl⟩,hn t ht z 0 ⟨le_rfl,ht.1⟩⟩

private theorem clamped_flow_approximation (d : Dynamics) (δ τ : ℝ) (B L : NNReal)
    (hτ : 0 ≤ τ) (hτδ : τ ≤ δ) (En : ℕ → ℝ → Space → Space) (E : ℝ → Space → Space)
    (hEn : ∀ n, PrescribedSlab δ (En n) B L) (hE : PrescribedSlab τ E B L)
    (hconvE : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n → ∀ t ∈ Icc 0 τ, ∀ x : Space,
      ‖En n t x-E t x‖ ≤ ε ∧ ‖fderiv ℝ (En n t) x-fderiv ℝ (E t) x‖ ≤ ε) :
    ∃ (G : ℕ → F04Flow.GlobalField Phase) (Glim : F04Flow.GlobalField Phase) (A K : NNReal),
      (∀ n t z, (G n).toFun t z=clampedFixedField d (En n) δ t z) ∧
      (∀ t z, Glim.toFun t z=clampedFixedField d E τ t z) ∧
      FlowDerivativeApproximation τ G Glim A K := by
  classical
  have hclamp (S : ℝ) (hS : 0 ≤ S) :
      Continuous (clampTime S) ∧
      (∀ t : ℝ, clampTime S t ∈ Set.Icc 0 S) ∧
      (∀ t ∈ Set.Icc 0 S, clampTime S t = t) := by
    refine ⟨(continuous_id.max continuous_const).min continuous_const, ?_, ?_⟩
    · intro t
      exact ⟨le_min (le_max_right t 0) hS, min_le_right _ _⟩
    · intro t ht
      simp only [clampTime, max_eq_left ht.1, min_eq_left ht.2]
  let clampedE (E : ℝ → Space → Space) (S t : ℝ) (x : Space) := E (clampTime S t) x
  have hclamped (S : ℝ) (E : ℝ → Space → Space)
      (B L : NNReal) (hE : PrescribedSlab S E B L) :
      Continuous (fun q : ℝ × Space => clampedE E S q.1 q.2) ∧
      (∀ t : ℝ, Differentiable ℝ (clampedE E S t)) ∧
      Continuous (fun q : ℝ × Space => fderiv ℝ (clampedE E S q.1) q.2) ∧
      (∀ t x, ‖clampedE E S t x‖ ≤ (B : ℝ)) ∧
      (∀ t x, ‖fderiv ℝ (clampedE E S t) x‖ ≤ (L : ℝ)) ∧
      (∀ t ∈ Set.Icc 0 S, ∀ x, clampedE E S t x = E t x) := by
    have hc := hclamp S hE.nonneg
    have hmap : Continuous (fun q : ℝ × Space => (clampTime S q.1, q.2)) :=
      (hc.1.comp continuous_fst).prodMk continuous_snd
    have hrange : ∀ q : ℝ × Space, (clampTime S q.1, q.2) ∈ slab S := by
      intro q
      exact hc.2.1 q.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hE.continuous.comp_continuous hmap hrange
    · intro t
      exact hE.spatial_differentiable _ (hc.2.1 t)
    · exact hE.derivative_continuous.comp_continuous hmap hrange
    · intro t x
      exact hE.field_bound _ (hc.2.1 t) x
    · intro t x
      exact hE.derivative_bound _ (hc.2.1 t) x
    · intro t ht x
      dsimp only [clampedE]
      rw [hc.2.2 t ht]
  have hglobal (H : ℝ) (hH : 0 ≤ H) :
      ∃ C : ℝ, 0 < C ∧ ∀ (d : Dynamics) (E : ℝ → Space → Space) (B L : NNReal),
        F04PhaseClamp.PrescribedSlab H E B L →
        ∃ F : F04Flow.GlobalField Phase,
          (∀ (t : ℝ) (z : Phase), F.toFun t z = clampedFixedField d E H t z) ∧
          (∀ t ∈ Set.Icc 0 H, ∀ z : Phase, F.toFun t z = fixedField d E t z) ∧
          (∀ t : ℝ, ContDiff ℝ 1 (F.toFun t)) ∧
          Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) ∧
          (∀ (t : ℝ) (z : Phase), ‖fderiv ℝ (F.toFun t) z‖ ≤ C * (1 + (L : ℝ))) ∧
          (F.K : ℝ) ≤ C * (1 + (L : ℝ)) ∧
          (∀ (t : ℝ) (z : Phase), ‖F.toFun t z‖ ≤ C * (1 + (B : ℝ))) := by
    let C : ℝ := (1 + H) ^ 2
    have hC : 1 ≤ C := by dsimp [C]; nlinarith
    refine ⟨C, by linarith, ?_⟩
    intro d E B L hE
    have hc := hclamp H hH
    have he := hclamped H E B L hE
    let τ := F04PhaseClamp.clampTime H
    let e := clampedE E H
    have ht (t : ℝ) : |τ t| ≤ H := by
      rw [abs_of_nonneg (hc.2.1 t).1]
      exact (hc.2.1 t).2
    have hp (f : ℝ → Phase → Phase)
        (hf : Continuous (fun q : ℝ × Phase => f q.1 q.2))
        (hd : ∀ t, Differentiable ℝ (f t))
        (hD : Continuous (fun q : ℝ × Phase => fderiv ℝ (f q.1) q.2))
        (hn : ∀ t z, ‖fderiv ℝ (f t) z‖ ≤ C * (1 + (L : ℝ)))
        (hv : ∀ t z, ‖f t z‖ ≤ C * (1 + (B : ℝ)))
        (heq : ∀ t z, f t z = clampedFixedField d E H t z) :
        ∃ F : F04Flow.GlobalField Phase,
          (∀ t z, F.toFun t z = clampedFixedField d E H t z) ∧
          (∀ t ∈ Set.Icc 0 H, ∀ z, F.toFun t z = fixedField d E t z) ∧
          (∀ t, ContDiff ℝ 1 (F.toFun t)) ∧
          Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) ∧
          (∀ t z, ‖fderiv ℝ (F.toFun t) z‖ ≤ C * (1 + (L : ℝ))) ∧
          (F.K : ℝ) ≤ C * (1 + (L : ℝ)) ∧
          (∀ t z, ‖F.toFun t z‖ ≤ C * (1 + (B : ℝ))) := by
      let K : NNReal := ⟨C * (1 + (L : ℝ)), by positivity⟩
      have hlip (t : ℝ) : LipschitzWith K (f t) := by
        apply lipschitzWith_of_nnnorm_fderiv_le (hd t)
        intro z
        exact_mod_cast hn t z
      refine ⟨⟨f, hf, K, hlip⟩, heq, ?_, ?_, hD, hn, le_rfl, hv⟩
      · intro t htt z
        change f t z = _
        rw [heq, clampedFixedField, hc.2.2 t htt]
      · intro t
        exact contDiff_one_iff_fderiv.mpr ⟨hd t, hD.comp (continuous_const.prodMk continuous_id)⟩
    cases d with
    | relativistic =>
      let f := F04PhaseClamp.phaseField Dynamics.relativistic e
      have hd (t : ℝ) (z : Phase) := F04PhaseClamp.phaseField_hasFDerivAt Dynamics.relativistic e t (he.2.1 t) z
      have hj := F04PhaseClamp.phaseField_joint_continuity Dynamics.relativistic e he.1 he.2.2.1
      have hl := F04PhaseClamp.phaseField_lipschitz Dynamics.relativistic e L he.2.1 he.2.2.2.2.1
      apply hp f hj.1 (fun t z => (hd t z).1.differentiableAt)
      · convert hj.2 using 1
        funext q
        exact (hd q.1 q.2).2
      · intro t z
        rw [(hd t z).2]
        exact (hl.1 t z).trans (by
          change max (1 : ℝ) (L : ℝ) ≤ C * (1 + (L : ℝ))
          apply max_le <;> nlinarith [L.coe_nonneg])
      · intro t z
        apply max_le
        · exact (F04Velocity.norm_velocity_relativistic_le_one z.2).trans (by nlinarith [B.coe_nonneg])
        · exact (he.2.2.2.1 t z.1).trans (by nlinarith [B.coe_nonneg])
      · intro t z; rfl
    | nonrelativistic =>
      let S (t : ℝ) : Phase →L[ℝ] Space :=
        (ContinuousLinearMap.fst ℝ Space Space) + τ t • (ContinuousLinearMap.snd ℝ Space Space)
      let O (t : ℝ) : Space →L[ℝ] Phase :=
        ((-τ t) • ContinuousLinearMap.id ℝ Space).prod (ContinuousLinearMap.id ℝ Space)
      let f (t : ℝ) (z : Phase) : Phase := O t (e t (S t z))
      let D (t : ℝ) (z : Phase) : Phase →L[ℝ] Phase :=
        (O t).comp ((fderiv ℝ (e t) (S t z)).comp (S t))
      have hs : Continuous S := by
        exact continuous_const.add (hc.1.smul continuous_const)
      have ho : Continuous O := by
        exact (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := Space) (F := Space) (G := Space) ℝ).continuous.comp
          ((hc.1.neg.smul continuous_const).prodMk continuous_const)
      have hmap : Continuous (fun q : ℝ × Phase => (q.1, S q.1 q.2)) :=
        continuous_fst.prodMk ((hs.comp continuous_fst).clm_apply continuous_snd)
      have hfc : Continuous (fun q : ℝ × Phase => f q.1 q.2) :=
        (ho.comp continuous_fst).clm_apply (he.1.comp hmap)
      have hfd (t : ℝ) (z : Phase) : HasFDerivAt (f t) (D t z) z :=
        (O t).hasFDerivAt.comp z (((he.2.1 t) (S t z)).hasFDerivAt.comp z (S t).hasFDerivAt)
      have hDc : Continuous (fun q : ℝ × Phase => D q.1 q.2) :=
        (ho.comp continuous_fst).clm_comp ((he.2.2.1.comp hmap).clm_comp (hs.comp continuous_fst))
      have hsn (t : ℝ) : ‖S t‖ ≤ 1 + H := by
        calc
          ‖S t‖ ≤ ‖ContinuousLinearMap.fst ℝ Space Space‖ +
              ‖τ t • ContinuousLinearMap.snd ℝ Space Space‖ := norm_add_le _ _
          _ ≤ 1 + |τ t| * 1 := add_le_add (ContinuousLinearMap.norm_fst_le ..)
            (by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ..) (abs_nonneg _))
          _ ≤ 1 + H := by simpa using ht t
      have hon (t : ℝ) : ‖O t‖ ≤ 1 + H := by
        rw [ContinuousLinearMap.opNorm_prod]
        apply max_le
        · calc
            _ ≤ ‖-τ t‖ * ‖ContinuousLinearMap.id ℝ Space‖ := norm_smul_le _ _
            _ ≤ H * 1 := mul_le_mul (by simpa using ht t) (ContinuousLinearMap.norm_id_le) (norm_nonneg _) hH
            _ ≤ 1 + H := by linarith
        · exact (ContinuousLinearMap.norm_id_le).trans (by linarith)
      apply hp f hfc (fun t z => (hfd t z).differentiableAt)
      · convert hDc using 1
        funext q
        exact (hfd q.1 q.2).fderiv
      · intro t z
        rw [(hfd t z).fderiv]
        calc
          ‖D t z‖ ≤ ‖O t‖ * (‖fderiv ℝ (e t) (S t z)‖ * ‖S t‖) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
          _ ≤ (1 + H) * ((L : ℝ) * (1 + H)) := mul_le_mul (hon t)
            (mul_le_mul (he.2.2.2.2.1 t (S t z)) (hsn t) (norm_nonneg _) L.coe_nonneg)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
          _ ≤ C * (1 + (L : ℝ)) := by dsimp [C]; nlinarith [sq_nonneg (1 + H)]
      · intro t z
        calc
          ‖f t z‖ ≤ ‖O t‖ * ‖e t (S t z)‖ := (O t).le_opNorm _
          _ ≤ (1 + H) * (B : ℝ) := mul_le_mul (hon t) (he.2.2.2.1 t (S t z)) (norm_nonneg _) (by positivity)
          _ ≤ C * (1 + (B : ℝ)) := by dsimp [C]; nlinarith [B.coe_nonneg, mul_nonneg hH B.coe_nonneg]
      · intro t z
        rfl
  have hδ : 0 ≤ δ := hτ.trans hτδ
  obtain ⟨Cδ,hCδ,hδreg⟩ := hglobal δ hδ
  obtain ⟨Cτ,hCτ,hτreg⟩ := hglobal τ hτ
  obtain ⟨Glim,heq,hslab,hc1,hDc,hDn,hK,hv⟩ := hτreg d E B L hE
  have hex (n : ℕ) := hδreg d (En n) B L (hEn n)
  choose G heqn hslabn hc1n hDcn hDnn hKn hvn using hex
  have hseq : ∀ n, (∀ t z, ‖(G n).toFun t z‖ ≤ Cδ*(1+(B:ℝ))) ∧
      (∀ t z, ‖fderiv ℝ ((G n).toFun t) z‖ ≤ Cδ*(1+(L:ℝ))) := fun n => ⟨hvn n,hDnn n⟩
  let A : NNReal := ⟨max Cδ Cτ * (1 + (B : ℝ)), by positivity⟩
  let K : NNReal := ⟨max Cδ Cτ * (1 + (L : ℝ)), by positivity⟩
  have hns : ∀ n t z, ‖fderiv ℝ ((G n).toFun t) z‖ ≤ (K : ℝ) := by
    intro n t z
    exact ((hseq n).2 t z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hnl : ∀ t z, ‖fderiv ℝ (Glim.toFun t) z‖ ≤ (K : ℝ) := by
    intro t z
    exact (hDn t z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hnsl : ∀ n t, LipschitzWith K ((G n).toFun t) := by
    intro n t
    apply lipschitzWith_of_nnnorm_fderiv_le ((hc1n n t).differentiable (by simp))
    intro z
    exact_mod_cast hns n t z
  have hnll : ∀ t, LipschitzWith K (Glim.toFun t) := by
    intro t
    apply lipschitzWith_of_nnnorm_fderiv_le ((hc1 t).differentiable (by simp))
    intro z
    exact_mod_cast hnl t z
  have hconv : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n →
      ∀ t ∈ Set.Icc 0 τ, ∀ z : Phase,
      ‖(G n).toFun t z - Glim.toFun t z‖ ≤ ε ∧
      ‖fderiv ℝ ((G n).toFun t) z - fderiv ℝ (Glim.toFun t) z‖ ≤ ε := by
    intro ε hε
    let Q : ℝ := (1 + τ) ^ 2
    have hQ : 1 ≤ Q := by dsimp [Q]; nlinarith
    obtain ⟨N, hN⟩ := hconvE (ε / Q) (by positivity)
    refine ⟨N, ?_⟩
    intro n hn t ht z
    let E₁ := En n
    let E₂ := E
    let S : Phase →L[ℝ] Space := match d with
      | .relativistic => ContinuousLinearMap.fst ℝ Space Space
      | .nonrelativistic => ContinuousLinearMap.fst ℝ Space Space + t • ContinuousLinearMap.snd ℝ Space Space
    let O : Space →L[ℝ] Phase := match d with
      | .relativistic => (0 : Space →L[ℝ] Space).prod (ContinuousLinearMap.id ℝ Space)
      | .nonrelativistic => ((-t) • ContinuousLinearMap.id ℝ Space).prod (ContinuousLinearMap.id ℝ Space)
    have hsn : ‖S‖ ≤ 1 + τ := by
      cases d with
      | relativistic => exact (ContinuousLinearMap.norm_fst_le ..).trans (by linarith)
      | nonrelativistic =>
        calc
          ‖S‖ ≤ ‖ContinuousLinearMap.fst ℝ Space Space‖ + ‖t • ContinuousLinearMap.snd ℝ Space Space‖ := norm_add_le _ _
          _ ≤ 1 + |t| * 1 := add_le_add (ContinuousLinearMap.norm_fst_le ..)
            (by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ..) (abs_nonneg _))
          _ ≤ 1 + τ := by rw [abs_of_nonneg ht.1]; linarith [ht.2]
    have hon : ‖O‖ ≤ 1 + τ := by
      cases d with
      | relativistic =>
        change ‖(0 : Space →L[ℝ] Space).prod (ContinuousLinearMap.id ℝ Space)‖ ≤ _
        rw [ContinuousLinearMap.opNorm_prod]
        exact max_le (by simp; positivity) (ContinuousLinearMap.norm_id_le.trans (by linarith))
      | nonrelativistic =>
        change ‖((-t) • ContinuousLinearMap.id ℝ Space).prod (ContinuousLinearMap.id ℝ Space)‖ ≤ _
        rw [ContinuousLinearMap.opNorm_prod]
        apply max_le
        · calc
            _ ≤ ‖-t‖ * ‖ContinuousLinearMap.id ℝ Space‖ := norm_smul_le _ _
            _ ≤ τ * 1 := mul_le_mul (by simpa [Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2)
              ContinuousLinearMap.norm_id_le (norm_nonneg _) hτ
            _ ≤ 1 + τ := by linarith
        · exact ContinuousLinearMap.norm_id_le.trans (by linarith)
    have hsub : (fun w => (G n).toFun t w - Glim.toFun t w) =
        fun w => O ((E₁ t - E₂ t) (S w)) := by
      funext w
      rw [heqn, heq]
      simp only [clampedFixedField, (hclamp δ hδ).2.2 t ⟨ht.1, ht.2.trans hτδ⟩,
        (hclamp τ hτ).2.2 t ht]
      cases d <;> simp [fixedField, S, O, E₁, E₂, smul_sub]
    have hd₁ := (hEn n).spatial_differentiable t ⟨ht.1, ht.2.trans hτδ⟩
    have hd₂ := hE.spatial_differentiable t ht
    have hfd : HasFDerivAt (fun w => (G n).toFun t w - Glim.toFun t w)
        (O.comp (((fderiv ℝ (E₁ t) (S z)) - (fderiv ℝ (E₂ t) (S z))).comp S)) z := by
      rw [hsub]
      exact O.hasFDerivAt.comp z (((hd₁ (S z)).hasFDerivAt.sub (hd₂ (S z)).hasFDerivAt).comp z S.hasFDerivAt)
    have heD : fderiv ℝ ((G n).toFun t) z - fderiv ℝ (Glim.toFun t) z =
        O.comp (((fderiv ℝ (E₁ t) (S z)) - (fderiv ℝ (E₂ t) (S z))).comp S) := by
      rw [← hfd.fderiv]
      exact (fderiv_sub ((hc1n n t).differentiable (by simp) z)
        ((hc1 t).differentiable (by simp) z)).symm
    have hb := hN n hn t ht (S z)
    constructor
    · change ‖(fun w => (G n).toFun t w - Glim.toFun t w) z‖ ≤ _
      rw [hsub]
      calc
        _ ≤ ‖O‖ * ‖E₁ t (S z) - E₂ t (S z)‖ := O.le_opNorm _
        _ ≤ (1 + τ) * (ε / Q) := mul_le_mul hon hb.1 (norm_nonneg _) (by positivity)
        _ ≤ Q * (ε / Q) := mul_le_mul_of_nonneg_right (by dsimp [Q]; nlinarith) (by positivity)
        _ = ε := mul_div_cancel₀ _ (by positivity)
    · rw [heD]
      calc
        _ ≤ ‖O‖ * (‖fderiv ℝ (E₁ t) (S z) - fderiv ℝ (E₂ t) (S z)‖ * ‖S‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ (1 + τ) * ((ε / Q) * (1 + τ)) := mul_le_mul hon
          (mul_le_mul hb.2 hsn (norm_nonneg _) (by positivity))
          (by positivity) (by positivity)
        _ = ε := by field_simp [Q]; ring
  refine ⟨G,Glim,A,K,heqn,heq,?_⟩
  refine {
    horizon_nonneg := hτ, sequence_value_bound := ?_, limit_value_bound := ?_,
    sequence_lipschitz := hnsl, limit_lipschitz := hnll, value_convergence := ?_,
    sequence_c1 := hc1n, limit_c1 := hc1,
    sequence_derivative_continuous := hDcn,
    limit_derivative_continuous := hDc, sequence_derivative_bound := hns,
    limit_derivative_bound := hnl, derivative_convergence := ?_ }
  · intro n t z
    exact ((hseq n).1 t z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro t z
    exact (hv t z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hconv (ε / 2) (by positivity)
    filter_upwards [Filter.eventually_atTop.2 ⟨N, fun n hn => hn⟩] with n hn
    intro q hq
    rw [dist_comm, dist_eq_norm]
    exact ((hN n hn q.1 hq q.2).1).trans_lt (by linarith)
  · intro S hS
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hconv (ε / 2) (by positivity)
    filter_upwards [Filter.eventually_atTop.2 ⟨N, fun n hn => hn⟩] with n hn
    intro q hq
    rw [dist_comm, dist_eq_norm]
    exact ((hN n hn q.1 hq.1 q.2).2).trans_lt (by linarith)


private theorem physical_flow_equivalence (F : GlobalField Phase)
    (hdF : ∀ t : ℝ, Differentiable ℝ (F.toFun t))
    (hDF : Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2))
    (L : NNReal) (hL : ∀ t z, ‖fderiv ℝ (F.toFun t) z‖ ≤ (L:ℝ)) :
    ∃ Z : ℝ → Phase ≃ᵐ Phase,
      (∀ t z, Z t z=((flow F t 0 z).1+t • (flow F t 0 z).2,(flow F t 0 z).2)) ∧
      (∀ t z, (Z t).symm z=flow F 0 t (z.1-t • z.2,z.2)) ∧
      ContDiff ℝ 1 (fun q : ℝ × Phase => Z q.1 q.2) ∧
      ContDiff ℝ 1 (fun q : ℝ × Phase => (Z q.1).symm q.2) ∧
      (∀ z, Z 0 z=z) := by
  classical
  have hforward (s : ℝ) : ContDiff ℝ 1 (fun q : ℝ × Phase => flow F q.1 s q.2) := by
    obtain ⟨hA, hspace⟩ := F04InitialDerivative.hasFDerivAt_flow_initial F hdF hDF L hL s
    have hsp (r : ℝ) (y : Phase) : HasFDerivAt (fun w => flow F r s w)
        (fderiv ℝ (fun w => flow F r s w) y) y :=
      (hspace r y).differentiableAt.hasFDerivAt
    have hcspace := F04InitialDerivative.fderiv_flow_joint_continuous F hdF hDF L hL s
    have htimecont : Continuous (fun q : ℝ × Phase => F.toFun q.1 (flow F q.1 s q.2)) :=
      F.continuous.comp (continuous_fst.prodMk (flow_joint_continuous F s))
    have hctime : Continuous (fun q : ℝ × Phase =>
        (1 : ℝ →L[ℝ] ℝ).smulRight (F.toFun q.1 (flow F q.1 s q.2))) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ Phase 1).continuous.comp htimecont
    apply contDiff_one_iff_hasFDerivAt.2
    refine ⟨fun q => ((1 : ℝ →L[ℝ] ℝ).smulRight (F.toFun q.1 (flow F q.1 s q.2))).coprod
      (fderiv ℝ (fun w => flow F q.1 s w) q.2), hctime.continuousLinearMapCoprod hcspace, ?_⟩
    intro q
    exact (hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := q)
      (f := fun r y => flow F r s y)
      (f₁ := fun r y => (1 : ℝ →L[ℝ] ℝ).smulRight (F.toFun r (flow F r s y)))
      (f₂ := fun r y => fderiv ℝ (fun w => flow F r s w) y)
      (Filter.Eventually.of_forall (fun p => ((flow_trajectory F s p.2).2 p.1).hasFDerivAt))
      (Filter.Eventually.of_forall (fun p => hsp p.1 p.2))
      hctime.continuousAt hcspace.continuousAt).hasFDerivAt
  have hback := F04BackwardFlow.contDiff_backward_label F hdF hDF L hL
  have hsmooth (t s : ℝ) := F04InitialDerivative.contDiff_flow_slice F hdF hDF L hL t s
  let Z : ℝ → Phase ≃ᵐ Phase := fun t => {
    toFun := fun z => ((flow F t 0 z).1+t • (flow F t 0 z).2,(flow F t 0 z).2)
    invFun := fun z => flow F 0 t (z.1-t • z.2,z.2)
    left_inv := by
      intro z
      change flow F 0 t ((flow F t 0 z).1+t • (flow F t 0 z).2-t • (flow F t 0 z).2,(flow F t 0 z).2)=z
      simpa using (flow_inverse F t 0).1 z
    right_inv := by
      intro z
      have hh := (flow_inverse F t 0).2 (z.1-t • z.2,z.2)
      change ((flow F t 0 (flow F 0 t (z.1-t • z.2,z.2))).1+t • (flow F t 0 (flow F 0 t (z.1-t • z.2,z.2))).2,
        (flow F t 0 (flow F 0 t (z.1-t • z.2,z.2))).2)=z
      dsimp only at hh
      rw [hh]
      simp
    measurable_toFun := by
      exact (((hsmooth t 0).continuous.fst.add ((continuous_const : Continuous (fun _ : Phase => (t : ℝ))).smul (hsmooth t 0).continuous.snd)).prodMk (hsmooth t 0).continuous.snd).measurable
    measurable_invFun := by
      exact ((hsmooth 0 t).continuous.comp (show Continuous (fun z : Phase => (z.1-t • z.2,z.2)) by fun_prop)).measurable }
  refine ⟨Z,fun _ _ => rfl,fun _ _ => rfl,?_,?_,?_⟩
  · exact ((hforward 0).fst.add (contDiff_fst.smul (hforward 0).snd)).prodMk (hforward 0).snd
  · exact hback.comp (contDiff_fst.prodMk
      ((contDiff_snd.fst.sub (contDiff_fst.smul contDiff_snd.snd)).prodMk contDiff_snd.snd))
  · intro z
    simp [Z,flow_initial]

private theorem cutoff_flow_match {W χ f₀ T}
    (A : CutoffFamily W χ f₀ T) (H : ℝ) (hH : 0 ≤ H) (hHT : H < T)
    (G : ℕ → GlobalField Phase)
    (hG : ∀ n t z, (G n).toFun t z=clampedFixedField .nonrelativistic (electricField (A.solution n)) H t z) :
    ∀ n t, t ∈ Icc 0 H → ∀ z : Phase,
      ((A.characteristics n).flow t z).1-t • ((A.characteristics n).flow t z).2 = (flow (G n) t 0 z).1 ∧
      ((A.characteristics n).flow t z).2 = (flow (G n) t 0 z).2 := by
  intro n b hb z
  let Y (r : ℝ) : Phase := (((A.characteristics n).flow r z).1-r • ((A.characteristics n).flow r z).2,
    ((A.characteristics n).flow r z).2)
  have htime (r : ℝ) (hr : r ∈ Icc 0 b) : r ∈ times T := ⟨hr.1,hr.2.trans_lt (hb.2.trans_lt hHT)⟩
  have hYd (r : ℝ) (hr : r ∈ Icc 0 b) : HasDerivWithinAt Y ((G n).toFun r (Y r)) (Ici 0) r := by
    have hx := (A.characteristics n).position r (htime r hr) z
    have hp := (A.characteristics n).momentum r (htime r hr) z
    have hc := (F04PhaseClamp.clampTime_properties H hH).2.2 r ⟨hr.1,hr.2.trans hb.2⟩
    rw [hG,clampedFixedField,hc]
    convert (hx.sub ((hasDerivWithinAt_id r (Ici (0:ℝ))).smul hp)).prodMk hp using 1 <;>
      simp [Y,fixedField,velocity,one_smul,sub_add_eq_sub_sub,neg_smul]
  have hYc : ContinuousOn Y (Icc 0 b) := fun r hr => (hYd r hr).continuousWithinAt.mono (fun _ hv => hv.1)
  have hinit : Y 0=flow (G n) 0 0 z := by simp [Y,(A.characteristics n).initial,flow_initial]
  have huniq := ODE_solution_unique_of_mem_Icc_right
    (v := (G n).toFun) (s := fun _ => (Set.univ : Set Phase)) (K := (G n).K)
    (fun r _ => ((G n).lipschitz r).lipschitzOnWith) hYc
    (fun r hr => (hYd r ⟨hr.1,hr.2.le⟩).mono (fun _ hu => hr.1.trans hu))
    (fun _ _ => Set.mem_univ _) ((flow_trajectory (G n) 0 z).1.continuous.continuousOn)
    (fun r _ => ((flow_trajectory (G n) 0 z).2 r).hasDerivWithinAt)
    (fun _ _ => Set.mem_univ _) hinit
  have heq := huniq ⟨hb.1,le_rfl⟩
  constructor
  · simpa only [Y] using congrArg (fun q : Phase => q.1) heq
  · simpa only [Y] using congrArg (fun q : Phase => q.2) heq

private theorem cutoff_physical_flow_C1 {W χ f₀ T}
    (A : CutoffFamily W χ f₀ T) (H : ℝ) (hHT : H < T)
    (G : ℕ → GlobalField Phase) (Glim : GlobalField Phase) (A₀ K : NNReal)
    (h : FlowDerivativeApproximation H G Glim A₀ K)
    (hG : ∀ n t z, (G n).toFun t z=clampedFixedField .nonrelativistic (electricField (A.solution n)) H t z)
    (Z : ℝ → Phase ≃ᵐ Phase)
    (hZ : ∀ t z, Z t z=((flow Glim t 0 z).1+t • (flow Glim t 0 z).2,(flow Glim t 0 z).2))
    (hZi : ∀ t z, (Z t).symm z=flow Glim 0 t (z.1-t • z.2,z.2)) :
    ∀ R ε : ℝ, 0 ≤ R → 0 < ε → ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ t ∈ Icc 0 H, ∀ z : Phase, ‖z‖ ≤ R →
      (‖(A.characteristics n).flow t z-Z t z‖ ≤ ε ∧
       ‖fderiv ℝ (fun q => (A.characteristics n).flow t q) z-fderiv ℝ (fun q => Z t q) z‖ ≤ ε) ∧
      (‖((A.characteristics n).flow t).symm z-(Z t).symm z‖ ≤ ε ∧
       ‖fderiv ℝ (fun q => ((A.characteristics n).flow t).symm q) z-fderiv ℝ (fun q => (Z t).symm q) z‖ ≤ ε) := by
  have hforward := forward_label_derivative_tendsto_uniformly H G Glim A₀ K h
  have hback := HFM.F05.backward_label_derivative_tendsto_uniformly H G Glim A₀ K h
  have hmatch := cutoff_flow_match A H h.horizon_nonneg hHT G hG
  have hfor (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 H) (z : Phase) :
      (A.characteristics n).flow t z=((F04Flow.flow (G n) t 0 z).1+t • (F04Flow.flow (G n) t 0 z).2,(F04Flow.flow (G n) t 0 z).2) := by
    obtain ⟨hx,hp⟩ := hmatch n t ht z
    apply Prod.ext
    · dsimp
      rw [← hx,← hp]
      simp
    · exact hp
  have hinv (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 H) (z : Phase) :
      ((A.characteristics n).flow t).symm z=F04Flow.flow (G n) 0 t (z.1-t • z.2,z.2) := by
    let q := ((A.characteristics n).flow t).symm z
    obtain ⟨hx,hp⟩ := hmatch n t ht q
    have hh : (z.1-t • z.2,z.2)=F04Flow.flow (G n) t 0 q := by
      apply Prod.ext
      · simpa [q] using hx
      · simpa [q] using hp
    have hh' := congrArg (F04Flow.flow (G n) 0 t) hh
    simpa only [F04Flow.flow_evolution,F04Flow.flow_initial] using hh'.symm
  intro R ε hR hε
  let R' := (1+H)*R
  have hRR : R ≤ R' := by dsimp [R'];nlinarith [h.horizon_nonneg]
  let S := Metric.closedBall (0 : Phase) R'
  have hSc : IsCompact S := isCompact_closedBall _ _
  let μ := ε/(1+H)
  have hμ : 0 < μ := div_pos hε (by linarith [h.horizon_nonneg])
  have hμeq : (1+H)*μ=ε := by dsimp [μ];field_simp [ne_of_gt (show 0 < 1+H by linarith [h.horizon_nonneg])]
  have hv := flow_value_limits H G Glim A₀ K h μ hμ
  have hdf := Metric.tendstoUniformlyOn_iff.mp (hforward.2.2 S hSc) μ hμ
  have hdb := Metric.tendstoUniformlyOn_iff.mp (hback.2.2 S hSc) μ hμ
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hv.and (hdf.and hdb))
  refine ⟨N,?_⟩
  intro n hn t ht z hz
  let P : Phase →L[ℝ] Phase :=
    ((ContinuousLinearMap.fst ℝ Space Space)+t • (ContinuousLinearMap.snd ℝ Space Space)).prod (ContinuousLinearMap.snd ℝ Space Space)
  let Q : Phase →L[ℝ] Phase :=
    ((ContinuousLinearMap.fst ℝ Space Space)-t • (ContinuousLinearMap.snd ℝ Space Space)).prod (ContinuousLinearMap.snd ℝ Space Space)
  have hnorm (s : ℝ) (hs : |s| ≤ H) :
      ‖((ContinuousLinearMap.fst ℝ Space Space)+s • (ContinuousLinearMap.snd ℝ Space Space)).prod (ContinuousLinearMap.snd ℝ Space Space)‖ ≤ 1+H := by
    rw [ContinuousLinearMap.opNorm_prod]
    apply max_le
    · calc
        _ ≤ ‖ContinuousLinearMap.fst ℝ Space Space‖+‖s • ContinuousLinearMap.snd ℝ Space Space‖ := norm_add_le _ _
        _ ≤ 1 + |s| * 1 := add_le_add (ContinuousLinearMap.norm_fst_le ..) (by
          rw [norm_smul,Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ..) (abs_nonneg _))
        _ ≤ 1+H := by simpa [mul_one, add_comm] using add_le_add_left hs 1
    · exact (ContinuousLinearMap.norm_snd_le ..).trans (by linarith [h.horizon_nonneg])
  have hP : ‖P‖ ≤ 1+H := hnorm t (by rw [abs_of_nonneg ht.1];exact ht.2)
  have hQ : ‖Q‖ ≤ 1+H := by
    have he : Q=((ContinuousLinearMap.fst ℝ Space Space)+(-t) • (ContinuousLinearMap.snd ℝ Space Space)).prod (ContinuousLinearMap.snd ℝ Space Space) := by
      ext q <;> simp [Q,sub_eq_add_neg,neg_smul]
    rw [he]
    exact hnorm (-t) (by rw [abs_neg,abs_of_nonneg ht.1];exact ht.2)
  have hzS : z ∈ S := by simpa [S,Metric.mem_closedBall,dist_zero_right] using hz.trans hRR
  have hQzS : Q z ∈ S := by
    have hh := (Q.le_opNorm z).trans (mul_le_mul hQ hz (norm_nonneg _) (by linarith [h.horizon_nonneg]))
    simpa [S,Metric.mem_closedBall,dist_zero_right,R'] using hh
  have hvn := (hN n hn).1 t ht z
  have hvni := (hN n hn).1 t ht (Q z)
  have hdn : ‖fderiv ℝ (fun q => F04Flow.flow (G n) t 0 q) z-fderiv ℝ (fun q => F04Flow.flow Glim t 0 q) z‖ ≤ μ := by
    simpa only [dist_eq_norm,norm_sub_rev] using ((hN n hn).2.1 (t,z) ⟨ht,hzS⟩).le
  have hdni : ‖fderiv ℝ (fun q => F04Flow.flow (G n) 0 t q) (Q z)-fderiv ℝ (fun q => F04Flow.flow Glim 0 t q) (Q z)‖ ≤ μ := by
    simpa only [dist_eq_norm,norm_sub_rev] using ((hN n hn).2.2 (t,Q z) ⟨ht,hQzS⟩).le
  have hforfun : (fun q => (A.characteristics n).flow t q) = fun q => P (F04Flow.flow (G n) t 0 q) := by
    funext q;exact hfor n t ht q
  have hZfun : (fun q => Z t q) = fun q => P (F04Flow.flow Glim t 0 q) := by
    funext q;exact hZ t q
  have hinvfun : (fun q => ((A.characteristics n).flow t).symm q) = fun q => F04Flow.flow (G n) 0 t (Q q) := by
    funext q;exact hinv n t ht q
  have hZinvfun : (fun q => (Z t).symm q) = fun q => F04Flow.flow Glim 0 t (Q q) := by
    funext q;exact hZi t q
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [show (A.characteristics n).flow t z=P (F04Flow.flow (G n) t 0 z) from congrFun hforfun z,
      show Z t z=P (F04Flow.flow Glim t 0 z) from congrFun hZfun z,← map_sub]
    exact ((P.le_opNorm _).trans (mul_le_mul hP hvn.1 (norm_nonneg _) (by linarith [h.horizon_nonneg]))).trans_eq hμeq
  · rw [hforfun,hZfun]
    change ‖fderiv ℝ (P ∘ (fun q => F04Flow.flow (G n) t 0 q)) z-fderiv ℝ (P ∘ (fun q => F04Flow.flow Glim t 0 q)) z‖ ≤ ε
    rw [(P.hasFDerivAt.comp z (hforward.1 n t z)).fderiv,
      (P.hasFDerivAt.comp z (hforward.2.1 t z)).fderiv,← ContinuousLinearMap.comp_sub]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hP hdn (norm_nonneg _) (by linarith [h.horizon_nonneg]))).trans_eq hμeq
  · rw [show ((A.characteristics n).flow t).symm z=F04Flow.flow (G n) 0 t (Q z) from congrFun hinvfun z,
      show (Z t).symm z=F04Flow.flow Glim 0 t (Q z) from congrFun hZinvfun z]
    exact hvni.2.trans (by rw [← hμeq];nlinarith [h.horizon_nonneg])
  · rw [hinvfun,hZinvfun]
    change ‖fderiv ℝ ((fun q => F04Flow.flow (G n) 0 t q) ∘ Q) z-fderiv ℝ ((fun q => F04Flow.flow Glim 0 t q) ∘ Q) z‖ ≤ ε
    rw [((hback.1 n t (Q z)).comp z Q.hasFDerivAt).fderiv,
      ((hback.2.1 t (Q z)).comp z Q.hasFDerivAt).fderiv,← ContinuousLinearMap.sub_comp]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hdni hQ (norm_nonneg _) hμ.le)).trans_eq (by rw [mul_comm];exact hμeq)


private theorem cutoff_transport_limit {W χ f₀ T} (h₀ : InitialData W f₀)
    (A : CutoffFamily W χ f₀ T) (H α : ℝ) (hHT : H < T)
    (F : Distribution)
    (hFlimit : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ t ∈ Icc 0 H, ∀ z,
      |A.solution n t z-F t z| ≤ ε*weakTransportedWeight W α t z)
    (Z : ℝ → Phase ≃ᵐ Phase)
    (hZi : ∀ R ε : ℝ, 0 ≤ R → 0 < ε → ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
      ∀ t ∈ Icc 0 H, ∀ z : Phase, ‖z‖ ≤ R → ‖((A.characteristics n).flow t).symm z-(Z t).symm z‖ ≤ ε) :
    ∀ t ∈ Icc 0 H, ∀ z : Phase, F t z=transportedLimit f₀ Z t z := by
  intro t ht z
  have hw : 0 < weakTransportedWeight W α t z := by
    unfold weakTransportedWeight momentumWeight gamma bracket
    positivity
  have hFp : Tendsto (fun n => A.solution n t z) atTop (𝓝 (F t z)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hFlimit (ε/(2*weakTransportedWeight W α t z)) (div_pos hε (mul_pos (by norm_num) hw))
    refine ⟨N,fun n hn => ?_⟩
    rw [Real.dist_eq]
    have he : ε/(2*weakTransportedWeight W α t z)*weakTransportedWeight W α t z=ε/2 := by field_simp [ne_of_gt hw]
    exact (hN n hn t ht z).trans_lt (by rw [he];linarith)
  let q (n : ℕ) : Phase := ((A.characteristics n).flow t).symm z
  let y : Phase := (Z t).symm z
  have hq : Tendsto q atTop (𝓝 y) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hZi ‖z‖ (ε/2) (norm_nonneg _) (by positivity)
    exact ⟨N,fun n hn => by rw [dist_eq_norm];exact (hN n hn t ht z le_rfl).trans_lt (by linarith)⟩
  have hfq : Tendsto (fun n => f₀ (q n)) atTop (𝓝 (f₀ y)) := h₀.1.continuous.continuousAt.tendsto.comp hq
  have hqbound : ∀ᶠ n in atTop, ‖(q n).1‖ < ‖y.1‖+1 :=
    ((continuous_norm.comp continuous_fst).continuousAt.tendsto.comp hq).eventually (eventually_lt_nhds (by linarith : ‖y.1‖ < ‖y.1‖+1))
  have hnbound : ∀ᶠ n : ℕ in atTop, ‖y.1‖+1 < (n+1:ℝ) :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  have hevent : (fun n => A.solution n t z) =ᶠ[atTop] (fun n => f₀ (q n)) := by
    filter_upwards [hqbound,hnbound] with n hn hm
    have htransport := (A.characteristics n).transport t ⟨ht.1,ht.2.trans_lt hHT⟩ (q n)
    have hNp : 0 < (n+1:ℝ) := by positivity
    have hχ : χ.chi (‖(q n).1‖/(n+1:ℝ))=1 :=
      χ.one _ ⟨div_nonneg (norm_nonneg _) hNp.le,(div_le_one hNp).mpr (hn.trans hm).le⟩
    simpa [q,truncatedData,hχ] using htransport
  exact tendsto_nhds_unique hFp (hfq.congr' hevent.symm)


/-- TECHNICAL: actual weak-weight/difference-transport and variational-equation
limit package, with all convergence modes exposed, not a global-existence leaf. -/
theorem cutoff_convergence {W χ f₀ T} (h₀ : InitialData W f₀)
    (A : CutoffFamily W χ f₀ T) (H : ℝ) (hH : 0 < H) (hHT : H < T)
    (B : OriginalSlabControl A H) :
    ∃ α : ℝ, ∃ Z : ℝ → Phase ≃ᵐ Phase, CutoffConvergence A H α Z := by
  obtain ⟨α,hα,hαa,F,hFc,hFlimit,hFb⟩ := cutoff_density_limit h₀ A H hH hHT B
  have hcauchy : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n m : ℕ, N₀ ≤ n → N₀ ≤ m →
      ∀ t ∈ Icc 0 H, ∀ z : Phase, |A.solution n t z-A.solution m t z| ≤ ε*weakTransportedWeight W α t z := by
    intro ε hε
    obtain ⟨N,hN⟩ := hFlimit (ε/2) (by positivity)
    refine ⟨N,fun n m hn hm t ht z => ?_⟩
    have hh := norm_sub_le_norm_sub_add_norm_sub (A.solution n t z) (F t z) (A.solution m t z)
    simp only [Real.norm_eq_abs,abs_sub_comm (F t z)] at hh
    linarith [hN n hn t ht z,hN m hm t ht z]
  have hgradient := cutoff_field_gradient_cauchy A H hH hHT B α hα hαa hcauchy
  obtain ⟨β,hE,hIntegrable,hfieldconv⟩ := cutoff_field_limit A H hH hHT B α hα hαa F hFc hFlimit hFb hgradient
  let B₀ : NNReal := ⟨B.bound,B.nonneg⟩
  let κ : NNReal := max β B₀
  have hβκ : (β:ℝ) ≤ (κ:ℝ) := by exact_mod_cast le_max_left β B₀
  have hBκ : B.bound ≤ (κ:ℝ) := by exact_mod_cast le_max_right β B₀
  have hElim : PrescribedSlab H (electricField F) κ κ :=
    ⟨hH.le,hE.continuous,hE.spatial_differentiable,hE.derivative_continuous,
      fun t ht x => (hE.field_bound t ht x).trans hβκ,
      fun t ht x => (hE.derivative_bound t ht x).trans hβκ⟩
  have hEn (n : ℕ) : PrescribedSlab H (electricField (A.solution n)) κ κ := by
    refine ⟨hH.le,(A.classical n).field_continuous H ⟨hH.le,hHT⟩,?_,
      (A.classical n).derivative_continuous H ⟨hH.le,hHT⟩,?_,?_⟩
    · intro t ht
      exact (A.classical n).field_differentiable t ⟨ht.1,ht.2.trans_lt hHT⟩
    · intro t ht x
      exact (B.fields n t ht x).1.trans hBκ
    · intro t ht x
      exact (B.fields n t ht x).2.trans hBκ
  obtain ⟨G,Glim,A₀,K,hG,hGlim,happrox⟩ := clamped_flow_approximation .nonrelativistic H H κ κ
    hH.le le_rfl (fun n => electricField (A.solution n)) (electricField F) hEn hElim hfieldconv
  obtain ⟨Z,hZ,hZi,hZc,hZic,hZinit⟩ := physical_flow_equivalence Glim
    (fun t => (happrox.limit_c1 t).differentiable (by norm_num))
    happrox.limit_derivative_continuous K happrox.limit_derivative_bound
  have hflow := cutoff_physical_flow_C1 A H hHT G Glim A₀ K happrox hG Z hZ hZi
  have hinv : ∀ R ε : ℝ, 0 ≤ R → 0 < ε → ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
      ∀ t ∈ Icc 0 H, ∀ z : Phase, ‖z‖ ≤ R → ‖((A.characteristics n).flow t).symm z-(Z t).symm z‖ ≤ ε := by
    intro R ε hR hε
    obtain ⟨N,hN⟩ := hflow R ε hR hε
    exact ⟨N,fun n hn t ht z hz => (hN n hn t ht z hz).2.1⟩
  have hident := cutoff_transport_limit h₀ A H α hHT F hFlimit Z hinv
  have hfield_eq (t : ℝ) (ht : t ∈ Icc 0 H) : electricField F t=electricField (transportedLimit f₀ Z) t := by
    funext x
    simp only [electricField,density,hident t ht]
  refine ⟨α,Z,?_⟩
  refine {
    exponent_lower := hα
    exponent_upper := hαa
    density := ?_
    field := ?_
    field_gradient := ?_
    flow_C1 := ?_
    inverse_C1 := ?_
    limit_flow_regular := hZc.contDiffOn
    limit_inverse_regular := hZic.contDiffOn
    initial_flow := hZinit
    density_absolute := ?_
    coulomb_absolute := ?_ }
  · intro ε hε
    obtain ⟨N,hN⟩ := hFlimit ε hε
    refine ⟨N,fun n hn t ht z => ?_⟩
    simpa only [hident t ht] using hN n hn t ht z
  · intro ε hε
    obtain ⟨N,hN⟩ := hfieldconv ε hε
    refine ⟨N,fun n hn t ht x => ?_⟩
    rw [← hfield_eq t ht]
    exact (hN n hn t ht x).1
  · intro ε hε
    obtain ⟨N,hN⟩ := hfieldconv ε hε
    refine ⟨N,fun n hn t ht x => ?_⟩
    change ‖fderiv ℝ (electricField (A.solution n) t) x-fderiv ℝ (electricField (transportedLimit f₀ Z) t) x‖ ≤ ε
    rw [← hfield_eq t ht]
    exact (hN n hn t ht x).2
  · intro R ε hR hε
    obtain ⟨N,hN⟩ := hflow R ε hR hε
    exact ⟨N,fun n hn t ht z hz => (hN n hn t ht z hz).1⟩
  · intro R ε hR hε
    obtain ⟨N,hN⟩ := hflow R ε hR hε
    exact ⟨N,fun n hn t ht z hz => (hN n hn t ht z hz).2⟩
  · intro t ht x
    simpa only [hident t ht] using (hIntegrable t ht x).1
  · intro t ht x
    simpa only [density,hident t ht] using (hIntegrable t ht x).2

theorem cutoff_limit_characteristic_ODE {W χ f₀ T} (h₀ : InitialData W f₀)
    (A : CutoffFamily W χ f₀ T) (H S α : ℝ) (hS : 0 < S) (hSH : S < H)
    (hHT : H < T) (B : OriginalSlabControl A H)
    (Z : ℝ → Phase ≃ᵐ Phase) (hc : CutoffConvergence A H α Z) :
    ∀ t ∈ times S, ∀ z : Phase,
      HasDerivWithinAt (fun r => (Z r z).1) (Z t z).2 (Set.Ici (0 : ℝ)) t ∧
      HasDerivWithinAt (fun r => (Z r z).2)
        (electricField (transportedLimit f₀ Z) t (Z t z).1) (Set.Ici (0 : ℝ)) t := by
  intro t ht z
  have hH : 0 < H := lt_trans hS hSH
  let fN (N : ℕ) (r : ℝ) := (A.characteristics N).flow r z
  let fL (r : ℝ) := Z r z
  let vN (N : ℕ) (r : ℝ) : Phase :=
    ((fN N r).2, electricField (A.solution N) r (fN N r).1)
  let vL (r : ℝ) : Phase := ((fL r).2, electricField (transportedLimit f₀ Z) r (fL r).1)
  let K : NNReal := ⟨max B.bound 0, le_max_right _ _⟩
  have hLip (N : ℕ) (r : ℝ) (hr : r ∈ Icc 0 H) :
      LipschitzWith K (electricField (A.solution N) r) := by
    apply lipschitzWith_of_nnnorm_fderiv_le
      ((A.classical N).field_differentiable r ⟨hr.1,lt_of_le_of_lt hr.2 hHT⟩)
    intro x
    change ‖spatialFieldDerivative (A.solution N) r x‖₊ ≤ K
    exact_mod_cast le_trans (B.fields N r hr x).2 (le_max_left B.bound 0)
  have hval : TendstoUniformlyOn fN fL atTop (Icc 0 H) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨N₀,hN₀⟩ := hc.flow_C1 ‖z‖ (ε/2) (norm_nonneg _) (by positivity)
    filter_upwards [eventually_ge_atTop N₀] with N hN r hr
    rw [dist_eq_norm, norm_sub_rev]
    exact lt_of_le_of_lt (hN₀ N hN r hr z le_rfl).1 (by linarith)
  have hvel : TendstoUniformlyOn vN vL atTop (Icc 0 H) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    let δ := ε / (2 * ((K : ℝ)+1))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨N₀,hN₀⟩ := hc.flow_C1 ‖z‖ δ (norm_nonneg _) hδ
    obtain ⟨N₁,hN₁⟩ := hc.field δ hδ
    filter_upwards [eventually_ge_atTop (max N₀ N₁)] with N hN r hr
    have hn0 := le_trans (le_max_left N₀ N₁) hN
    have hn1 := le_trans (le_max_right N₀ N₁) hN
    have hflow : ‖fN N r - fL r‖ ≤ δ := (hN₀ N hn0 r hr z le_rfl).1
    have hpos : ‖(fN N r).1 - (fL r).1‖ ≤ δ :=
      le_trans (norm_fst_le (fN N r - fL r)) hflow
    have hmom : ‖(fN N r).2 - (fL r).2‖ ≤ δ :=
      le_trans (norm_snd_le (fN N r - fL r)) hflow
    have he : ‖electricField (A.solution N) r (fN N r).1 -
        electricField (transportedLimit f₀ Z) r (fL r).1‖ ≤ (K : ℝ)*δ+δ := by
      calc
        _ ≤ ‖electricField (A.solution N) r (fN N r).1 - electricField (A.solution N) r (fL r).1‖ +
            ‖electricField (A.solution N) r (fL r).1 - electricField (transportedLimit f₀ Z) r (fL r).1‖ := by
          simpa only [dist_eq_norm] using dist_triangle
            (electricField (A.solution N) r (fN N r).1)
            (electricField (A.solution N) r (fL r).1)
            (electricField (transportedLimit f₀ Z) r (fL r).1)
        _ ≤ (K : ℝ)*δ+δ := add_le_add
          (le_trans (by simpa only [dist_eq_norm] using (hLip N r hr).dist_le_mul (fN N r).1 (fL r).1)
            (mul_le_mul_of_nonneg_left hpos K.coe_nonneg))
          (hN₁ N hn1 r hr (fL r).1)
    rw [dist_eq_norm, norm_sub_rev]
    change max ‖(fN N r).2 - (fL r).2‖
      ‖electricField (A.solution N) r (fN N r).1 - electricField (transportedLimit f₀ Z) r (fL r).1‖ < ε
    have hδeq : 2*((K : ℝ)+1)*δ = ε := by
      dsimp [δ]
      field_simp
    apply max_lt
    · have := K.coe_nonneg; nlinarith
    · have := K.coe_nonneg; nlinarith
  have hder (N : ℕ) (r : ℝ) (hr : r ∈ Ioo 0 H) : HasDerivAt (fN N) (vN N r) r := by
    have hrT : r ∈ times T := ⟨hr.1.le,lt_trans hr.2 hHT⟩
    have hd := ((A.characteristics N).position r hrT z).prodMk
      ((A.characteristics N).momentum r hrT z)
    simpa only [velocity, Prod.mk.eta] using hd.hasDerivAt (Ici_mem_nhds hr.1)
  have hlimit (r : ℝ) (hr : r ∈ Ioo 0 H) : HasDerivAt fL (vL r) r := by
    exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo
      (hvel.mono Ioo_subset_Icc_self) (Eventually.of_forall hder)
      (fun r hr => hval.tendsto_at (Ioo_subset_Icc_self hr)) hr
  have hfc : ContDiffOn ℝ 1 fL (Icc 0 H) := by
    exact hc.limit_flow_regular.comp (contDiffOn_id.prodMk contDiffOn_const) (fun r hr => hr)
  have hfieldU : TendstoUniformlyOn
      (fun N (q : ℝ × Space) => electricField (A.solution N) q.1 q.2)
      (fun q => electricField (transportedLimit f₀ Z) q.1 q.2) atTop (slab H) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨N₀,hN₀⟩ := hc.field (ε/2) (by positivity)
    filter_upwards [eventually_ge_atTop N₀] with N hN q hq
    rw [dist_eq_norm,norm_sub_rev]
    exact lt_of_le_of_lt (hN₀ N hN q.1 hq q.2) (by linarith)
  have hEc : ContinuousOn (fun q : ℝ × Space => electricField (transportedLimit f₀ Z) q.1 q.2)
      (slab H) := hfieldU.continuousOn (Eventually.frequently (Eventually.of_forall
        (fun N => (A.classical N).field_continuous H ⟨hH.le,hHT⟩)))
  have hvc : ContinuousOn vL (Icc 0 H) := by
    exact hfc.continuousOn.snd.prodMk (hEc.comp
      (continuousOn_id.prodMk hfc.continuousOn.fst) (fun r hr => hr))
  obtain ⟨hfd, hdc⟩ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hH)).mp hfc
  have heq : EqOn (derivWithin fL (Icc 0 H)) vL (Icc 0 H) := by
    apply (show EqOn (derivWithin fL (Icc 0 H)) vL (Ioo 0 H) from
      fun r hr => (hlimit r hr).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hH r (Ioo_subset_Icc_self hr))).of_subset_closure
      hdc hvc Ioo_subset_Icc_self
    rw [closure_Ioo hH.ne]
  have htH : t ∈ Icc 0 H := ⟨ht.1,(lt_trans ht.2 hSH).le⟩
  have hd := (hfd t htH).hasDerivWithinAt
  rw [heq htH] at hd
  have hn : Icc 0 H ∈ 𝓝[Ici 0] t := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_lt_nhds (lt_trans ht.2 hSH))] with r hr hrH
    exact ⟨hr,hrH.le⟩
  have hd0 := hd.mono_of_mem_nhdsWithin hn
  constructor
  · simpa [fL, vL, Function.comp_def] using
      (hasFDerivAt_fst (p := fL t)).comp_hasDerivWithinAt t hd0
  · simpa [fL, vL, Function.comp_def] using
      (hasFDerivAt_snd (p := fL t)).comp_hasDerivWithinAt t hd0



theorem cutoff_limit_original_firstOrder {W χ f₀ T} (h₀ : InitialData W f₀)
    (A : CutoffFamily W χ f₀ T) (H S α : ℝ) (hS : 0 < S) (hSH : S < H)
    (hHT : H < T) (B : OriginalSlabControl A H)
    (Z : ℝ → Phase ≃ᵐ Phase) (hc : CutoffConvergence A H α Z) :
    ∀ t ∈ Set.Icc (0 : ℝ) S, ∀ z : Phase,
      firstOrderSize (transportedLimit f₀ Z t) z ≤
        B.bound * transportedWeight W .nonrelativistic t z := by
  classical
  intro t ht z
  have htH : t ∈ Set.Icc (0 : ℝ) H := ⟨ht.1, le_trans ht.2 hSH.le⟩
  have htT : t ∈ times T := ⟨ht.1, lt_of_le_of_lt htH.2 hHT⟩
  let Y : Phase → Phase := fun q => (Z t).symm q
  let YN : ℕ → Phase → Phase := fun N q => ((A.characteristics N).flow t).symm q
  have hYC : ContDiff ℝ 1 Y := by
    rw [← contDiffOn_univ]
    exact hc.limit_inverse_regular.comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun q _ => htH)
  have hZC : ContDiff ℝ 1 (fun q => Z t q) := by
    rw [← contDiffOn_univ]
    exact hc.limit_flow_regular.comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun q _ => htH)
  have hYi : Tendsto (fun N : ℕ => YN N z) atTop (nhds (Y z)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hc.inverse_C1 ‖z‖ (ε/2) (norm_nonneg _) (by linarith)
    exact ⟨N₀, fun N hN => lt_of_le_of_lt ((by simpa [dist_eq_norm, YN, Y] using
      (hN₀ N hN t htH z le_rfl).1) : dist (YN N z) (Y z) ≤ ε/2) (by linarith)⟩
  have hDi : Tendsto (fun N : ℕ => fderiv ℝ (YN N) z) atTop (nhds (fderiv ℝ Y z)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hc.inverse_C1 ‖z‖ (ε/2) (norm_nonneg _) (by linarith)
    exact ⟨N₀, fun N hN => lt_of_le_of_lt ((by simpa [dist_eq_norm, YN, Y] using
      (hN₀ N hN t htH z le_rfl).2) : dist (fderiv ℝ (YN N) z) (fderiv ℝ Y z) ≤ ε/2) (by linarith)⟩
  have hDne : fderiv ℝ Y z ≠ 0 := by
    intro heq
    have hh := (hZC.differentiable one_ne_zero (Y z)).hasFDerivAt.comp z
      (hYC.differentiable one_ne_zero z).hasFDerivAt
    have hid : (fun q : Phase => Z t (Y q)) = id := by funext q; exact (Z t).apply_symm_apply q
    simp only [Function.comp_def] at hh
    rw [hid, heq, ContinuousLinearMap.comp_zero] at hh
    have hzero := hh.unique (hasFDerivAt_id z)
    have happly := congrArg (fun L : Phase →L[ℝ] Phase => L (basis 0, (0 : Space))) hzero
    have hh0 := congrArg (fun q : Phase => q.1 0) happly
    simpa [basis] using hh0
  have hediff : ∀ᶠ N : ℕ in atTop, DifferentiableAt ℝ (YN N) z := by
    filter_upwards [hDi.eventually (isOpen_compl_singleton.mem_nhds hDne)] with N hN
    by_contra hbad
    exact hN (fderiv_zero_of_not_differentiableAt hbad)
  have htrans : ∀ N : ℕ, A.solution N t = fun q => truncatedData χ f₀ (N+1) (YN N q) := by
    intro N
    funext q
    have hh := (A.characteristics N).transport t htT (YN N q)
    simpa [YN] using hh
  have heloc : ∀ᶠ N : ℕ in atTop,
      (A.solution N t =ᶠ[nhds z] fun q => f₀ (YN N q)) := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (‖(Y z).1‖ + 1)
    have hevent := (((continuous_fst.tendsto (Y z)).comp hYi).norm).eventually_lt_const (by linarith : ‖(Y z).1‖ < ‖(Y z).1‖+1)
    filter_upwards [hediff, hevent, eventually_ge_atTop N₀] with N hNd hNY hNN
    change ‖(YN N z).1‖ < ‖(Y z).1‖+1 at hNY
    have hlarge : ‖(YN N z).1‖ < (N : ℝ)+1 := by
      have hcast : (N₀ : ℝ) ≤ N := by exact_mod_cast hNN
      linarith
    have hNp : 0 < (N : ℝ)+1 := by positivity
    have hloc : ∀ᶠ q : Phase in nhds (YN N z), truncatedData χ f₀ (N+1) q = f₀ q := by
      have hlt := (continuous_fst.norm : Continuous (fun q : Phase => ‖q.1‖)).continuousAt.eventually
        (Iio_mem_nhds hlarge)
      filter_upwards [hlt] with q hq
      unfold truncatedData
      rw [χ.one _ ⟨div_nonneg (norm_nonneg _) hNp.le, (div_le_one hNp).2 hq.le⟩, one_mul]
    filter_upwards [hNd.continuousAt.eventually hloc] with q hq
    rw [htrans]
    exact hq
  have heD : ∀ᶠ N : ℕ in atTop,
      fderiv ℝ (A.solution N t) z = (fderiv ℝ f₀ (YN N z)).comp (fderiv ℝ (YN N) z) := by
    filter_upwards [heloc, hediff] with N hloc hNd
    rw [hloc.fderiv_eq]
    exact fderiv_comp z (h₀.1.differentiable one_ne_zero _) hNd
  have hDf : Tendsto (fun N : ℕ => fderiv ℝ f₀ (YN N z)) atTop
      (nhds (fderiv ℝ f₀ (Y z))) :=
    ((h₀.1.continuous_fderiv one_ne_zero).tendsto _).comp hYi
  have hcomp : Tendsto (fun N : ℕ => (fderiv ℝ f₀ (YN N z)).comp (fderiv ℝ (YN N) z)) atTop
      (nhds ((fderiv ℝ f₀ (Y z)).comp (fderiv ℝ Y z))) :=
    ((ContinuousLinearMap.compL ℝ Phase Phase ℝ).continuous₂.tendsto _).comp (hDf.prodMk_nhds hDi)
  have hgD : fderiv ℝ (transportedLimit f₀ Z t) z =
      (fderiv ℝ f₀ (Y z)).comp (fderiv ℝ Y z) :=
    fderiv_comp z (h₀.1.differentiable one_ne_zero _) (hYC.differentiable one_ne_zero z)
  have hD : Tendsto (fun N : ℕ => fderiv ℝ (A.solution N t) z) atTop
      (nhds (fderiv ℝ (transportedLimit f₀ Z t) z)) := by
    rw [hgD]
    exact hcomp.congr' (Filter.EventuallyEq.symm heD)
  have hv : Tendsto (fun N : ℕ => A.solution N t z) atTop (nhds (transportedLimit f₀ Z t z)) := by
    have hh := (h₀.1.continuous.tendsto (Y z)).comp hYi
    exact hh.congr' (Filter.EventuallyEq.symm (heloc.mono (fun N hN => hN.eq_of_nhds)))
  have happ : ∀ v : Phase, Tendsto (fun N : ℕ => fderiv ℝ (A.solution N t) z v) atTop
      (nhds (fderiv ℝ (transportedLimit f₀ Z t) z v)) := by
    intro v
    exact ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto _).comp hD
  have hsize : Tendsto (fun N : ℕ => firstOrderSize (A.solution N t) z) atTop
      (nhds (firstOrderSize (transportedLimit f₀ Z t) z)) := by
    unfold firstOrderSize
    exact (hv.abs.add (tendsto_finsetSum _ (fun i _ => (happ (basis i, 0)).abs))).add
      (tendsto_finsetSum _ (fun i _ => (happ (0, basis i)).abs))
  exact le_of_tendsto hsize (Eventually.of_forall (fun N => B.weighted N t htH z))


/-- TECHNICAL: transfer C1/transport/actual Coulomb PDE and original weighted
bounds from explicit convergent flows. A strict interior horizon avoids endpoint gaps. -/
theorem cutoff_limit_identification {W χ f₀ T} (h₀ : InitialData W f₀)
    (A : CutoffFamily W χ f₀ T) (H S α : ℝ) (hS : 0 < S) (hSH : S < H)
    (hHT : H < T) (B : OriginalSlabControl A H)
    (Z : ℝ → Phase ≃ᵐ Phase) (hc : CutoffConvergence A H α Z) :
    LocalClassical W .nonrelativistic f₀ S (transportedLimit f₀ Z) := by
  have hsub : ∀ t ∈ times S, t ∈ Icc 0 H := fun t ht => ⟨ht.1, (lt_trans ht.2 hSH).le⟩
  have hc1 : ContDiffOn ℝ 1 (fun q : ℝ × Phase => transportedLimit f₀ Z q.1 q.2)
      {q | q.1 ∈ times S} := by
    exact (h₀.1.comp_contDiffOn hc.limit_inverse_regular).mono (fun q hq => hsub q.1 hq)
  have hinit (z : Phase) : transportedLimit f₀ Z 0 z = f₀ z := by
    have hZ : Z 0 = MeasurableEquiv.refl Phase := by
      apply MeasurableEquiv.ext
      funext z
      exact hc.initial_flow z
    simp [transportedLimit, hZ]
  have hfieldU : TendstoUniformlyOn
      (fun N (q : ℝ × Space) => electricField (A.solution N) q.1 q.2)
      (fun q => electricField (transportedLimit f₀ Z) q.1 q.2) atTop (slab H) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hc.field (ε/2) (by positivity)
    filter_upwards [eventually_ge_atTop N₀] with N hN q hq
    rw [dist_eq_norm, norm_sub_rev]
    exact lt_of_le_of_lt (hN₀ N hN q.1 hq q.2) (by linarith)
  have hgradU : TendstoUniformlyOn
      (fun N (q : ℝ × Space) => spatialFieldDerivative (A.solution N) q.1 q.2)
      (fun q => spatialFieldDerivative (transportedLimit f₀ Z) q.1 q.2) atTop (slab H) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hc.field_gradient (ε/2) (by positivity)
    filter_upwards [eventually_ge_atTop N₀] with N hN q hq
    rw [dist_eq_norm, norm_sub_rev]
    exact lt_of_le_of_lt (hN₀ N hN q.1 hq q.2) (by linarith)
  have hfieldcont : ContinuousOn (fun q : ℝ × Space => electricField (transportedLimit f₀ Z) q.1 q.2)
      (slab H) := hfieldU.continuousOn (Eventually.frequently (Eventually.of_forall
        (fun N => (A.classical N).field_continuous H ⟨(lt_trans hS hSH).le,hHT⟩)))
  have hgradcont : ContinuousOn (fun q : ℝ × Space => spatialFieldDerivative (transportedLimit f₀ Z) q.1 q.2)
      (slab H) := hgradU.continuousOn (Eventually.frequently (Eventually.of_forall
        (fun N => (A.classical N).derivative_continuous H ⟨(lt_trans hS hSH).le,hHT⟩)))
  have hfielddiff (t : ℝ) (ht : t ∈ Icc 0 H) : Differentiable ℝ (electricField (transportedLimit f₀ Z) t) := by
    have hgu : TendstoUniformly (fun N x => spatialFieldDerivative (A.solution N) t x)
        (fun x => spatialFieldDerivative (transportedLimit f₀ Z) t x) atTop := by
      apply Metric.tendstoUniformly_iff.mpr
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := hc.field_gradient (ε/2) (by positivity)
      filter_upwards [eventually_ge_atTop N₀] with N hN x
      rw [dist_eq_norm, norm_sub_rev]
      exact lt_of_le_of_lt (hN₀ N hN t ht x) (by linarith)
    intro x
    exact (hasFDerivAt_of_tendstoUniformly hgu
      (fun N x => ((A.classical N).field_differentiable t ⟨ht.1,lt_of_le_of_lt ht.2 hHT⟩ x).hasFDerivAt)
      (fun x => hfieldU.tendsto_at (show (t,x) ∈ slab H from ht)) x).differentiableAt
  have hbounds (t : ℝ) (ht : t ∈ Icc 0 H) (x : Space) :
      ‖electricField (transportedLimit f₀ Z) t x‖ ≤ B.bound ∧
      ‖spatialFieldDerivative (transportedLimit f₀ Z) t x‖ ≤ B.bound := by
    constructor
    · exact le_of_tendsto (hfieldU.tendsto_at (show (t,x) ∈ slab H from ht)).norm
        (Eventually.of_forall fun N => (B.fields N t ht x).1)
    · exact le_of_tendsto (hgradU.tendsto_at (show (t,x) ∈ slab H from ht)).norm
        (Eventually.of_forall fun N => (B.fields N t ht x).2)
  refine ⟨hS, hc1, ?_, hinit, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht z
    exact h₀.2.1 ((Z t).symm z)
  · intro t ht x
    exact hc.density_absolute t (hsub t ht) x
  · intro t ht x
    exact hc.coulomb_absolute t (hsub t ht) x
  · intro t ht
    exact hfielddiff t (hsub t ht)
  · intro t ht x p
    let q : ℝ × Phase := (t,(x,p))
    let D : Set (ℝ × Phase) := {r | 0 ≤ r.1}
    let G : ℝ × Phase → ℝ := fun r => transportedLimit f₀ Z r.1 r.2
    have hg : ContDiffWithinAt ℝ 1 G D q := by
      have hn : {r : ℝ × Phase | r.1 ∈ Icc 0 H} ∈ 𝓝[D] q := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds ((continuous_fst.tendsto q).eventually
            (eventually_lt_nhds (lt_trans ht.2 hSH)))] with r hr hrH
        exact ⟨hr,hrH.le⟩
      exact ((h₀.1.comp_contDiffOn hc.limit_inverse_regular) q (hsub t ht)).mono_of_mem_nhdsWithin hn
    let L := fderivWithin ℝ G D q
    have hL : HasFDerivWithinAt G L D q :=
      (hg.differentiableWithinAt (by norm_num)).hasFDerivWithinAt
    let V : Phase := (p,electricField (transportedLimit f₀ Z) t x)
    have htime : HasDerivWithinAt (fun r => transportedLimit f₀ Z r (x,p))
        (L (1,0)) (Ici 0) t := by
      exact hL.comp_hasDerivWithinAt t
        ((hasDerivAt_id t).hasDerivWithinAt.prodMk (hasDerivWithinAt_const t (Ici 0) (x,p)))
        (fun r hr => hr)
    have hspace : HasFDerivAt (transportedLimit f₀ Z t)
        (L.comp (ContinuousLinearMap.inr ℝ ℝ Phase)) (x,p) := by
      apply hasFDerivWithinAt_univ.mp
      exact hL.comp (x,p) (hasFDerivAt_prodMk_right t (x,p)).hasFDerivWithinAt
        (fun r _ => ht.1)
    let z := (Z t).symm (x,p)
    obtain ⟨hX,hP⟩ := cutoff_limit_characteristic_ODE h₀ A H S α hS hSH hHT B Z hc t ht z
    have hphase : HasDerivWithinAt (fun r => Z r z) V (Ici 0) t := by
      have hh := hX.prodMk hP
      simpa only [V,z,MeasurableEquiv.apply_symm_apply,Prod.mk.eta] using hh
    have hcurve : HasDerivWithinAt (fun r => (r,Z r z)) (1,V) (Ici 0) t :=
      (hasDerivAt_id t).hasDerivWithinAt.prodMk hphase
    have hLcurve : HasFDerivWithinAt G L D (t,Z t z) := by
      simpa only [z,MeasurableEquiv.apply_symm_apply] using hL
    have hh := hLcurve.comp_hasDerivWithinAt t hcurve (fun r hr => hr)
    have heq : (G ∘ (fun r => (r,Z r z))) = (fun _ => f₀ z) := by
      funext r
      simp [G,transportedLimit]
    rw [heq] at hh
    have hzero : L (1,V) = 0 := (uniqueDiffOn_Ici 0 t ht.1).eq_deriv (Ici 0) hh
      (hasDerivWithinAt_const t (Ici 0) (f₀ z))
    have hsplit : L (1,V) = L (1,0) + fderiv ℝ (transportedLimit f₀ Z t) (x,p) V := by
      rw [hspace.fderiv]
      change L (1,V) = L (1,0) + L (0,V)
      rw [← map_add]
      congr 1
      simp
    rw [hsplit] at hzero
    rw [htime.derivWithin (uniqueDiffOn_Ici 0 t ht.1)]
    exact hzero
  · intro R hR
    refine ⟨B.bound, B.nonneg, ?_⟩
    intro t ht z
    exact cutoff_limit_original_firstOrder h₀ A H S α hS hSH hHT B Z hc t
      ⟨ht.1, le_trans ht.2 hR.2.le⟩ z
  · intro R hR
    exact hfieldcont.mono (fun q hq => ⟨hq.1, le_trans hq.2 (hsub R hR).2⟩)
  · intro R hR
    exact hgradcont.mono (fun q hq => ⟨hq.1, le_trans hq.2 (hsub R hR).2⟩)
  · intro R hR
    exact ⟨B.bound, fun t ht x => hbounds t ⟨ht.1, le_trans ht.2 (hsub R hR).2⟩ x⟩

/-- MANDATORY_LOGIC: cutoff admissibility -> finite-mass family -> Lemma6.4 ->
original-weight control -> convergence -> limit identification. -/
theorem nr_finite_horizon_exists (W : Weights) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀) (n : ℕ) :
    ∃ f : Distribution, LocalClassical W .nonrelativistic f₀ (n+2) f := by
  obtain ⟨χ⟩ := cutoff_exists
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨A⟩ := cutoff_family_exists W χ f₀ h₀ ((n : ℝ)+4) (by linarith)
  have hQ := cutoff_uniform_momentum h₀ A ((n : ℝ)+3) (by linarith) (by linarith)
  obtain ⟨B⟩ := cutoff_original_weight_control h₀ A ((n : ℝ)+3)
    (by linarith) (by linarith) hQ
  obtain ⟨α, Z, hc⟩ := cutoff_convergence h₀ A ((n : ℝ)+3)
    (by linarith) (by linarith) B
  exact ⟨transportedLimit f₀ Z,
    cutoff_limit_identification h₀ A ((n : ℝ)+3) ((n : ℝ)+2) α
      (by linarith) (by linarith) (by linarith) B Z hc⟩

/-- MANDATORY_LOGIC: maximal lifespan top gives every finite positive prefix. -/
theorem relativistic_finite_horizon_exists (W : Weights) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀) (n : ℕ) :
    ∃ f : Distribution, LocalClassical W .relativistic f₀ (n+2) f := by
  obtain ⟨M⟩ := maximal_trajectory_exists W .relativistic f₀ h₀ (proposition_2_1 W)
  have htop := HFM.MainChain.relativistic_no_finite_lifespan W f₀ h₀ M
  refine ⟨M.solution, M.prefix_local (n+2) (by positivity) ?_⟩
  rw [htop]
  exact ENNReal.ofReal_lt_top

/-- Technical Archimedean selection; both bounds are explicit, negative time irrelevant. -/
theorem integer_horizon_exists (t : ℝ) : ∃ n : ℕ, t < (n : ℝ) := by
  exact exists_nat_gt t

def chosenHorizon (t : ℝ) : ℕ := Classical.choose (integer_horizon_exists t)

def paste (f : ℕ → Distribution) : Distribution :=
  fun t z => if 0 ≤ t then f (chosenHorizon t) t z else 0

/-- MANDATORY_LOGIC: overlap uniqueness gives pointwise agreement for this paste. -/
theorem paste_agrees {W d f₀} (h₀ : InitialData W f₀) (theory : LocalTheory W d)
    (f : ℕ → Distribution) (hf : ∀ n : ℕ, LocalClassical W d f₀ (n+2) (f n)) :
    ∀ (n : ℕ) (t : ℝ), t ∈ times (n+2) → ∀ z, paste f t z = f n t z := by
  intro n t ht z
  have ht0 : 0 ≤ t := ht.1
  have hchosen : t < (chosenHorizon t : ℝ) :=
    Classical.choose_spec (integer_horizon_exists t)
  have hbound : t < (chosenHorizon t : ℝ) + 2 := by linarith
  have hmem : t ∈ times (min ((chosenHorizon t : ℝ) + 2) ((n : ℝ) + 2)) :=
    ⟨ht0, lt_min hbound ht.2⟩
  simpa only [paste, if_pos ht0] using
    theory.overlap_unique f₀ h₀ _ _ _ _ (hf (chosenHorizon t)) (hf n) t hmem z

/-- TECHNICAL locality closure only: already pasted local solutions, common f,
all compact slabs bounded by one member of the unbounded cover. -/
theorem local_cover_global {W d f₀} (f : Distribution) (locals : ℕ → Distribution)
    (hlocals : ∀ n : ℕ, LocalClassical W d f₀ (n+2) (locals n))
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
    transported_bound := ?_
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
    obtain ⟨C, hC, hb⟩ := (hlocals n).weighted T ⟨hT, hn⟩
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
    apply ((hlocals n).derivative_continuous T ⟨hT, hn⟩).congr
    intro q hq
    exact congrFun (eqderiv n q.1 ⟨hq.1, lt_of_le_of_lt hq.2 hn⟩) q.2
  · intro T hT
    obtain ⟨n, hn⟩ := cover T
    obtain ⟨C, hb⟩ := (hlocals n).field_bounded T ⟨hT, hn⟩
    refine ⟨C, ?_⟩
    intro t ht x
    rw [eqfield n t ⟨ht.1, lt_of_le_of_lt ht.2 hn⟩, eqderiv n t ⟨ht.1, lt_of_le_of_lt ht.2 hn⟩]
    exact hb t ht x

/-- MANDATORY_LOGIC: choose finite-horizon solutions, use overlap and locality. -/
theorem coherent_pasting (W : Weights) (d : Dynamics) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀) (theory : LocalTheory W d)
    (hex : ∀ n : ℕ, ∃ f : Distribution, LocalClassical W d f₀ (n+2) f) :
    ∃ f : Distribution, GlobalClassical W d f₀ f := by
  let locals : ℕ → Distribution := fun n => Classical.choose (hex n)
  have hlocals : ∀ n : ℕ, LocalClassical W d f₀ (n+2) (locals n) :=
    fun n => Classical.choose_spec (hex n)
  refine ⟨paste locals, local_cover_global (paste locals) locals hlocals ?_⟩
  exact paste_agrees h₀ theory locals hlocals

/-- MANDATORY_LOGIC: restrict globals to a common finite horizon and use local
uniqueness. No equality at negative times is asserted. -/
theorem global_uniqueness (W : Weights) (d : Dynamics) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀) (theory : LocalTheory W d) (f g : Distribution)
    (hf : GlobalClassical W d f₀ f) (hg : GlobalClassical W d f₀ g) :
    ∀ t, 0 ≤ t → ∀ z, g t z = f t z := by
  intro t ht z
  have hT : 0 < t + 1 := by linarith
  have hmem : t ∈ times (min (t+1) (t+1)) := by
    simp only [min_self, times, Set.mem_Ico]
    exact ⟨ht, by linarith⟩
  exact theory.overlap_unique f₀ h₀ (t+1) (t+1) g f
    (global_restrict hg (t+1) hT) (global_restrict hf (t+1) hT) t hmem z

/-- MANDATORY_LOGIC: optional finite-mass global endpoint; not used to assume
arbitrary-mass globality in the cutoff construction. -/
theorem nr_finite_mass_global (W : Weights) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀) (hm : (∫⁻ z : Phase, ENNReal.ofReal (f₀ z)) < ⊤) :
    ∃ f : Distribution, GlobalClassical W .nonrelativistic f₀ f := by
  apply HFM.MainChain.coherent_pasting W .nonrelativistic f₀ h₀ (proposition_6_1 W)
  intro n
  exact HFM.MainChain.nr_finite_mass_finite_horizon_exists W f₀ h₀ hm
    (n+2) (by positivity)

end HFM.MainChain
