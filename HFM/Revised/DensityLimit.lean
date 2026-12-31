import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import HFM.Revised
import HFM.Framework.Main
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace HFM.Revised
theorem solution_weight_le_momentum (W : Exponents) (d : Dynamics)
    (t : ℝ) (z : Phase) : solutionWeight W d t z ≤ momentumWeight W z.2 := by
  have hw (x : Space) : spatialWeight W x ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · unfold bracket
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith [sq_nonneg ‖x‖]
    · linarith [W.a_gt]
  have hp : 0 ≤ momentumWeight W z.2 := by
    unfold momentumWeight gamma bracket
    positivity
  cases d <;> exact (mul_le_mul_of_nonneg_right (hw _) hp).trans_eq (one_mul _)
theorem slice_integrable_of_value_bound (W : Exponents) (d : Dynamics)
    (t C : ℝ) (hC : 0 ≤ C) (f : Phase → ℝ) (hc : Continuous f)
    (hv : ∀ z, |f z| ≤ C * solutionWeight W d t z) :
    ∀ x : Space, Integrable (fun p : Space => f (x,p)) := by
  intro x
  have hi := (HFM.momentumWeight_integrable W.legacy).const_mul C
  apply hi.mono'
  · exact (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [] with p
    change |f (x,p)| ≤ C * HFM.momentumWeight W.legacy p
    exact (hv _).trans (mul_le_mul_of_nonneg_left (solution_weight_le_momentum W d t (x,p)) hC)
theorem density_pointwise_convergence (W : Exponents) (d : Dynamics) (S C : ℝ)
    (hC : 0 ≤ C) (f : ℕ → Distribution) (g : Distribution)
    (hc : ∀ n t, t ∈ Set.Icc 0 S → Continuous (f n t))
    (hgc : ∀ t ∈ Set.Icc 0 S, Continuous (g t))
    (hv : ∀ n t, t ∈ Set.Icc 0 S → ∀ z,
      |f n t z| ≤ C * solutionWeight W d t z)
    (hgv : ∀ t ∈ Set.Icc 0 S, ∀ z, |g t z| ≤ C * solutionWeight W d t z)
    (hconv : ∀ t ∈ Set.Icc 0 S, ∀ z, Tendsto (fun n => f n t z) atTop (𝓝 (g t z))) :
    ∀ t ∈ Set.Icc 0 S, ∀ x, Tendsto (fun n => density (f n) t x) atTop (𝓝 (density g t x)) := by
  intro t ht x
  apply tendsto_integral_of_dominated_convergence (fun p : Space => C * HFM.momentumWeight W.legacy p)
  · intro n
    exact ((hc n t ht).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (HFM.momentumWeight_integrable W.legacy).const_mul C
  · intro n
    filter_upwards [] with p
    change |f n t (x,p)| ≤ _
    exact (hv n t ht _).trans
      (mul_le_mul_of_nonneg_left (solution_weight_le_momentum W d t (x,p)) hC)
  · filter_upwards [] with p
    exact hconv t ht (x,p)

theorem momentum_tail_vanishes (W : Exponents) :
    Tendsto (fun n : ℕ => ∫ p : Space in {p | (n:ℝ) < ‖p‖}, momentumWeight W p)
      atTop (𝓝 0) := by
  have hi : Integrable (momentumWeight W) := HFM.momentumWeight_integrable W.legacy
  have hset (n : ℕ) : MeasurableSet {p : Space | (n:ℝ) < ‖p‖} :=
    isOpen_lt continuous_const continuous_norm |>.measurableSet
  have ha : Antitone (fun n : ℕ => {p : Space | (n:ℝ) < ‖p‖}) := by
    intro n m hnm p hp
    exact lt_of_le_of_lt (show (n:ℝ) ≤ (m:ℝ) from Nat.cast_le.mpr hnm) (show (m:ℝ) < ‖p‖ from hp)
  have hem : (⋂ n : ℕ, {p : Space | (n:ℝ) < ‖p‖}) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨n,hn⟩ := exists_nat_ge ‖p‖
    have hh := Set.mem_iInter.mp hp n
    exact (not_lt_of_ge hn) hh
  have h := tendsto_setIntegral_of_antitone hset ha ⟨0,hi.integrableOn⟩
  simpa [hem] using h

theorem uniform_integral_of_dominated {P : Type*} (s : Set P)
    (F : ℕ → P → Space → ℝ) (B : Space → ℝ)
    (hB : Integrable B)
    (hm : ∀ n q, q ∈ s → AEStronglyMeasurable (F n q))
    (hb : ∀ n q, q ∈ s → ∀ p, ‖F n q p‖ ≤ B p)
    (hu : ∀ p, TendstoUniformlyOn (fun n q => F n q p) (fun _ => 0) atTop s) :
    TendstoUniformlyOn (fun n q => ∫ p, F n q p) (fun _ => 0) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra h
  have hn : ∀ N : ℕ, ∃ n ≥ N, ∃ q ∈ s, ε ≤ |∫ p, F n q p| := by
    simpa only [exists_prop, Filter.eventually_atTop, not_exists, not_forall, not_lt, Classical.not_imp,
      Real.dist_eq, zero_sub, abs_neg] using h
  choose n hn q hq hbad using hn
  have hnt : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  have hint : Tendsto (fun k => ∫ p, F (n k) (q k) p) atTop (𝓝 0) := by
    have hh := tendsto_integral_of_dominated_convergence B
      (fun k => hm _ _ (hq k)) hB
      (fun k => ae_of_all _ (hb _ _ (hq k)))
      (show ∀ᵐ p, Tendsto (fun k => F (n k) (q k) p) atTop (𝓝 0) from by
        filter_upwards [] with p
        rw [Metric.tendsto_nhds]
        intro δ hδ
        have ht := (Metric.tendstoUniformlyOn_iff.mp (hu p) δ hδ)
        filter_upwards [hnt.eventually ht] with k hk
        simpa [Real.dist_eq,abs_sub_comm] using hk (q k) (hq k))
    simpa using hh
  have he := (Metric.tendsto_nhds.mp hint) ε hε
  obtain ⟨k,hk⟩ := (he.and (Eventually.of_forall hbad)).exists
  exact (not_lt_of_ge hk.2) (by simpa [Real.dist_eq] using hk.1)
theorem phase_uniform_at_fixed_momentum (S R : ℝ) (f : ℕ → Distribution)
    (g : Distribution)
    (hconv : ∀ K : Set (ℝ × Phase), IsCompact K →
      K ⊆ {q | q.1 ∈ Set.Icc 0 S} →
      TendstoUniformlyOn (fun n (q : ℝ × Phase) => f n q.1 q.2)
        (fun q => g q.1 q.2) atTop K) (p : Space) :
    TendstoUniformlyOn (fun n (q : ℝ × Space) => f n q.1 (q.2,p))
      (fun q => g q.1 (q.2,p)) atTop
      {q | q.1 ∈ Set.Icc 0 S ∧ ‖q.2‖ ≤ R} := by
  let K := Set.Icc (0:ℝ) S ×ˢ Metric.closedBall (0:Space) R
  let e : ℝ × Space → ℝ × Phase := fun q => (q.1,(q.2,p))
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have he : Continuous e := by fun_prop
  have h := hconv (e '' K) (hk.image he) (by
    rintro q ⟨r,hr,rfl⟩
    exact hr.1)
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with n hn q hq
  exact hn (e q) ⟨q,⟨hq.1,by simpa using hq.2⟩,rfl⟩
theorem uniform_integral_on_bounded_positions (W : Weights) (S R C : ℝ)
    (hC : 0 ≤ C) (f : ℕ → Distribution) (g : Distribution)
    (hc : ∀ n t, t ∈ Set.Icc 0 S → Continuous (f n t))
    (hgc : ∀ t ∈ Set.Icc 0 S, Continuous (g t))
    (hv : ∀ n t, t ∈ Set.Icc 0 S → ∀ x p,
      |f n t (x,p)| ≤ C * HFM.momentumWeight W p)
    (hgv : ∀ t ∈ Set.Icc 0 S, ∀ x p,
      |g t (x,p)| ≤ C * HFM.momentumWeight W p)
    (hconv : ∀ K : Set (ℝ × Phase), IsCompact K →
      K ⊆ {q | q.1 ∈ Set.Icc 0 S} →
      TendstoUniformlyOn (fun n (q : ℝ × Phase) => f n q.1 q.2)
        (fun q => g q.1 q.2) atTop K) :
    TendstoUniformlyOn
      (fun n (q : ℝ × Space) => ∫ p : Space, f n q.1 (q.2,p)-g q.1 (q.2,p))
      (fun _ => 0) atTop {q | q.1 ∈ Set.Icc 0 S ∧ ‖q.2‖ ≤ R} := by
  apply uniform_integral_of_dominated _ _ (fun p => (2*C)*HFM.momentumWeight W p)
  · exact (HFM.momentumWeight_integrable W).const_mul _
  · intro n q hq
    exact (((hc n q.1 hq.1).comp (continuous_const.prodMk continuous_id)).sub
      ((hgc q.1 hq.1).comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · intro n q hq p
    rw [Real.norm_eq_abs]
    have h := abs_sub (f n q.1 (q.2,p)) (g q.1 (q.2,p))
    have h1 := hv n q.1 hq.1 q.2 p
    have h2 := hgv q.1 hq.1 q.2 p
    linarith
  · intro p
    have h := phase_uniform_at_fixed_momentum S R f g hconv p
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε hε
    filter_upwards [h ε hε] with n hn q hq
    simpa [Real.dist_eq, abs_sub_comm] using hn q hq
theorem uniform_of_bounded_and_tail (S : ℝ) (F : ℕ → (ℝ × Space) → ℝ)
    (hlocal : ∀ R : ℝ, TendstoUniformlyOn F (fun _ => 0) atTop
      {q | q.1 ∈ Set.Icc 0 S ∧ ‖q.2‖ ≤ R})
    (htail : ∀ ε > 0, ∃ R : ℝ, ∀ n q,
      q.1 ∈ Set.Icc 0 S → R < ‖q.2‖ → |F n q| < ε) :
    TendstoUniformlyOn F (fun _ => 0) atTop (slab S) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨R,hR⟩ := htail ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hlocal R) ε hε] with n hn q hq
  by_cases h : ‖q.2‖ ≤ R
  · exact hn q ⟨hq,h⟩
  · simpa [Real.dist_eq] using hR n q hq (lt_of_not_ge h)
/-- Momentum tails give local density convergence, spatial tails upgrade it globally. -/
theorem density_limit_global (W : Exponents) (d : Dynamics) (S C : ℝ)
    (hS : 0 ≤ S) (hC : 0 ≤ C) (f : ℕ → Distribution) (g : Distribution)
    (hc : ∀ n t, t ∈ Set.Icc 0 S → Continuous (f n t))
    (hgc : ∀ t ∈ Set.Icc 0 S, Continuous (g t))
    (hv : ∀ n t, t ∈ Set.Icc 0 S → ∀ z,
      |f n t z| ≤ C * solutionWeight W d t z)
    (hgv : ∀ t ∈ Set.Icc 0 S, ∀ z, |g t z| ≤ C * solutionWeight W d t z)
    (hconv : ∀ K : Set (ℝ × Phase), IsCompact K →
      K ⊆ {q | q.1 ∈ Set.Icc 0 S} →
      TendstoUniformlyOn (fun n (q : ℝ × Phase) => f n q.1 q.2)
        (fun q => g q.1 q.2) atTop K) :
    (∀ n t, t ∈ Set.Icc 0 S → ∀ x, Integrable (fun p : Space => f n t (x,p))) ∧
    (∀ t ∈ Set.Icc 0 S, ∀ x, Integrable (fun p : Space => g t (x,p))) ∧
    TendstoUniformlyOn (fun n (q : ℝ × Space) => density (f n) q.1 q.2)
      (fun q => density g q.1 q.2) atTop (slab S) := by
  have hfint := fun n t ht => slice_integrable_of_value_bound W d t C hC (f n t) (hc n t ht) (hv n t ht)
  have hgint := fun t ht => slice_integrable_of_value_bound W d t C hC (g t) (hgc t ht) (hgv t ht)
  refine ⟨hfint,hgint,?_⟩
  let F := fun n (q : ℝ × Space) => density (f n) q.1 q.2 - density g q.1 q.2
  have hlocal (R : ℝ) : TendstoUniformlyOn F (fun _ => 0) atTop
      {q | q.1 ∈ Set.Icc 0 S ∧ ‖q.2‖ ≤ R} := by
    have h := uniform_integral_on_bounded_positions W.legacy S R C hC f g hc hgc
      (fun n t ht x p => (hv n t ht _).trans (mul_le_mul_of_nonneg_left (solution_weight_le_momentum W d t (x,p)) hC))
      (fun t ht x p => (hgv t ht _).trans (mul_le_mul_of_nonneg_left (solution_weight_le_momentum W d t (x,p)) hC)) hconv
    apply h.congr
    · filter_upwards [] with n q hq
      exact integral_sub (hfint n q.1 hq.1 q.2) (hgint q.1 hq.1 q.2)
  obtain ⟨A,hA,hmajor⟩ := HFM.F05.transported_density_majorant W.legacy S hS
  have henv (v : Distribution) (hvcont : ∀ t ∈ Set.Icc 0 S, Continuous (v t))
      (hval : ∀ t ∈ Set.Icc 0 S, ∀ z, |v t z| ≤ C*solutionWeight W d t z)
      (t : ℝ) (ht : t ∈ Set.Icc 0 S) (x : Space) :
      |density v t x| ≤ A*C*bracket x ^ (-HFM.F05.densityExponent W.legacy) := by
    let τ := match d with | .relativistic => 0 | .nonrelativistic => t
    have hτ : τ ∈ Set.Icc 0 S := by cases d <;> simp [τ,ht,hS]
    apply (hmajor d τ hτ (v t) C (hvcont t ht).measurable hC _ x).2
    intro z
    have h := hval t ht z
    cases d <;> simpa [τ,solutionWeight,HFM.transportedWeight,HFM.spatialWeight,
      HFM.momentumWeight,Exponents.legacy,spatialWeight,momentumWeight,velocity] using h
  have hα : 0 < HFM.F05.densityExponent W.legacy := by
    unfold HFM.F05.densityExponent
    have hh := lt_min W.a_gt (show (1:ℝ)<3 by norm_num)
    change 0 < (1+min W.a 3)/2
    linarith
  have htail : ∀ ε > 0, ∃ R : ℝ, ∀ n q,
      q.1 ∈ Set.Icc 0 S → R < ‖q.2‖ → |F n q| < ε := by
    intro ε hε
    have hlim := (tendsto_rpow_neg_atTop hα).const_mul (2*A*C)
    have he := (Metric.tendsto_nhds.mp hlim) ε hε
    obtain ⟨R,hR⟩ := eventually_atTop.mp he
    refine ⟨max 1 R,?_⟩
    intro n q hq hr
    have hb : ‖q.2‖ ≤ bracket q.2 := by
      unfold bracket
      rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
      nlinarith
    have ht := hR (bracket q.2) ((le_max_right 1 R).trans (hr.le.trans hb))
    have hp : 0 ≤ (2*A*C)*bracket q.2 ^ (-HFM.F05.densityExponent W.legacy) := mul_nonneg (by positivity) (Real.rpow_nonneg (by unfold bracket; positivity) _)
    rw [Real.dist_eq,mul_zero,sub_zero,abs_of_nonneg hp] at ht
    have h1 := henv (f n) (hc n) (hv n) q.1 hq q.2
    have h2 := henv g hgc hgv q.1 hq q.2
    dsimp [F]
    have hh := abs_sub (density (f n) q.1 q.2) (density g q.1 q.2)
    nlinarith
  have hh := uniform_of_bounded_and_tail S F hlocal htail
  rw [Metric.tendstoUniformlyOn_iff] at hh ⊢
  intro ε hε
  filter_upwards [hh ε hε] with n hn q hq
  simpa [Real.dist_eq,F,abs_sub_comm] using hn q hq



end HFM.Revised
