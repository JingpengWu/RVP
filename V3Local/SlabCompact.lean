import V3.SingleCutoff

/-!
# Finite-interval compactness, prior to any global existence theorem

This variant of V3.SingleCutoff needs solutions only on a given closed
interval. It works for both dynamics. The approximants below may have
different maximal lifetimes. No lower bound on those lifetimes is assumed.
-/
noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology ENNReal
open HFM.Evolution HFM.Evolution.Remaining
namespace HFM.Revised.V3Local
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

/-- Pass to a closed subinterval. The unweighted bounds can be supplied by
the a priori estimate, uniformly in the cutoff radius. -/
theorem restrict_inside (W : Exponents) (d : Dynamics) (a : Phase → ℝ)
    (T R C : ℝ) (_hR : 0 ≤ R) (hr : R < T) (hC : 0 ≤ C)
    (f : Distribution) (hf : LocalClassical W.legacy d a T f)
    (h : ∀ t ∈ Set.Icc 0 R, ∀ z, |f t z| ≤ C * solutionWeight W d t z ∧
      ‖fderiv ℝ (f t) z‖ ≤ C) :
    LocalClassicalOn W d a R f := by
  have hs (t : ℝ) (ht : t ∈ Set.Icc 0 R) : t ∈ times T := ⟨ht.1,ht.2.trans_lt hr⟩
  refine {
    c1 := hf.c1.mono (fun q hq => hs q.1 hq)
    spatial_c1 := fun t ht => hf.c1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => hs t ht)
    time_differentiable := ?_
    nonneg := fun t ht => hf.nonneg t (hs t ht)
    initial := hf.initial
    density_integrable := fun t ht => hf.density_integrable t (hs t ht)
    field_integrable := fun t ht => hf.field_integrable t (hs t ht)
    field_differentiable := fun t ht => hf.field_differentiable t (hs t ht)
    vlasov := fun t ht => hf.vlasov t (hs t ht)
    weighted_bound := fun s hS => ⟨C,hC,fun t ht z => (h t ⟨ht.1,ht.2.trans hS.2⟩ z).1⟩
    derivative_bound := fun s hS => ⟨C,hC,fun t ht z => (h t ⟨ht.1,ht.2.trans hS.2⟩ z).2⟩
    field_continuous := fun t ht => hf.field_continuous t (hs t ht)
    field_derivative_continuous := fun t ht => hf.derivative_continuous t (hs t ht)
    field_bounded := fun t ht => hf.field_bounded t (hs t ht) }
  intro t ht x p
  have hc := hf.c1.comp (contDiff_id.prodMk (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => ((x,p) : Phase)))).contDiffOn
    (show Set.MapsTo (fun r : ℝ => (r, ((x,p) : Phase))) (Set.Ico 0 T) {q | q.1 ∈ Set.Ico 0 T} from fun r hr => hr)
  apply (hc t (hs t ht)).differentiableWithinAt (by norm_num) |>.mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hs t ht).2)] with r hr hrT
  exact ⟨hr,hrT⟩

theorem phase_slice_lipschitz (W : Exponents) (d : Dynamics)
    (a : Phase → ℝ) (f : Distribution) {S : ℝ} (hf : LocalClassicalOn W d a S f)
    (t C : ℝ) (ht : t ∈ Set.Icc 0 S)
    (hg : ∀ z, ‖fderiv ℝ (f t) z‖ ≤ C) :
    ∀ z w, |f t z - f t w| ≤ C * ‖z-w‖ := by
  have hc : ContDiff ℝ 1 (f t) :=
    hf.c1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ht)
  intro z w
  have h := (convex_univ : Convex ℝ (Set.univ : Set Phase)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hc.differentiable (by norm_num) x)
    (fun x _ => hg x) (Set.mem_univ w) (Set.mem_univ z)
  simpa only [Real.norm_eq_abs] using h


theorem time_slice_lipschitz (W : Exponents) (d : Dynamics)
    (a : Phase → ℝ) (f : Distribution) (S : ℝ) (hf : LocalClassicalOn W d a S f)
    (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hg : ∀ t ∈ Set.Icc 0 S, ∀ z, ‖fderiv ℝ (f t) z‖ ≤ C)
    (he : ∀ t ∈ Set.Icc 0 S, ∀ x, ‖electricField f t x‖ ≤ C)
    (z : Phase) (hz : ‖z‖ ≤ R) :
    ∀ t u, t ∈ Set.Icc 0 S → u ∈ Set.Icc 0 S →
      |f t z - f u z| ≤ C*(R+1+C)*|t-u| := by
  have hd (r : ℝ) (hr : r ∈ Set.Icc 0 S) :
      HasDerivWithinAt (fun u => f u z)
        (-fderiv ℝ (f r) z (velocity d z.2,electricField f r z.1)) (Set.Icc 0 S) r := by
    have hdt := (hf.time_differentiable r hr z.1 z.2).hasDerivWithinAt
    have hpde := hf.vlasov r hr z.1 z.2
    rw [hdt.derivWithin (uniqueDiffOn_Ici 0 r hr.1)] at hpde
    have hid : derivWithin (fun u => f u z) (Set.Ici 0) r =
        -fderiv ℝ (f r) z (velocity d z.2,electricField f r z.1) := by linarith
    exact (hdt.congr_deriv hid).mono (fun u hu => hu.1)
  have hv : ‖velocity d z.2‖ ≤ R+1 := by
    cases d
    · have h := (HFM.Evolution.Complete53.velocity_norm_lt_one z.2).le
      exact h.trans (by linarith)
    · change ‖z.2‖ ≤ R+1
      exact (norm_snd_le z).trans (by linarith)
  have hb (r : ℝ) (hr : r ∈ Set.Icc 0 S) :
      ‖-fderiv ℝ (f r) z (velocity d z.2,electricField f r z.1)‖ ≤ C*(R+1+C) := by
    rw [norm_neg]
    apply ((fderiv ℝ (f r) z).le_opNorm _).trans
    apply mul_le_mul (hg r hr z) _ (norm_nonneg _) hC
    rw [Prod.norm_def]
    exact max_le (hv.trans (by linarith)) ((he r hr z.1).trans (by linarith))
  intro t u ht hu
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc 0 S) hu ht

theorem vlasov_compact_equicontinuity (W : Exponents) (d : Dynamics)
    (S C : ℝ) (_hS : 0 < S) (hC : 0 ≤ C)
    (a : ℕ → Phase → ℝ) (f : ℕ → Distribution)
    (hf : ∀ n, LocalClassicalOn W d (a n) S (f n))
    (_hv : ∀ n t, t ∈ Set.Icc 0 S → ∀ z, |f n t z| ≤ C)
    (hg : ∀ n t, t ∈ Set.Icc 0 S → ∀ z, ‖fderiv ℝ (f n t) z‖ ≤ C)
    (he : ∀ n t, t ∈ Set.Icc 0 S → ∀ x, ‖electricField (f n) t x‖ ≤ C) :
    ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ n t u, t ∈ Set.Icc 0 S → u ∈ Set.Icc 0 S →
      ∀ z w : Phase, ‖z‖ ≤ R → ‖w‖ ≤ R →
        |f n t z - f n u w| ≤ L * (|t-u| + ‖z-w‖) := by
  intro R hR
  refine ⟨C*(R+1+C)+C, by positivity, ?_⟩
  intro n t u ht hu z w hz _hw
  have htime := time_slice_lipschitz W d (a n) (f n) S (hf n) C R hC hR
    (hg n) (he n) z hz t u ht hu
  have hspace := phase_slice_lipschitz W d (a n) (f n) (hf n) u C hu
    (hg n u hu) z w
  have htri := abs_sub_le (f n t z) (f n u z) (f n u w)
  nlinarith [abs_nonneg (t-u), norm_nonneg (z-w), mul_nonneg (show 0 ≤ C*(R+1+C) by positivity) (norm_nonneg (z-w)), mul_nonneg hC (abs_nonneg (t-u))]

theorem extract_family (W : Exponents) (d : Dynamics)
    (a : ℕ → Phase → ℝ) (R : ℝ) (hR : 0 < R)
    (f : ℕ → Distribution) (hf : ∀ n, LocalClassicalOn W d (a n) R (f n))
    (C : ℝ) (hC : 0 ≤ C)
    (hvalue : ∀ n t, t ∈ Set.Icc 0 R → ∀ z,
      |f n t z| ≤ C * solutionWeight W d t z)
    (hgrad : ∀ n t, t ∈ Set.Icc 0 R → ∀ z,
      ‖fderiv ℝ (f n t) z‖ ≤ C)
    (hfield : ∀ n t, t ∈ Set.Icc 0 R → ∀ x,
      ‖electricField (f n) t x‖ ≤ C ∧
      ‖spatialFieldDerivative (f n) t x‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Distribution,
      ContinuousOn (fun q : ℝ × Phase => g q.1 q.2) {q | q.1 ∈ Set.Icc 0 R} ∧
      (∀ t ∈ Set.Icc 0 R, ∀ z, Tendsto (fun n => f (φ n) t z) atTop (𝓝 (g t z))) ∧
      (∀ t ∈ Set.Icc 0 R, ∀ z, 0 ≤ g t z) ∧
      (∀ t ∈ Set.Icc 0 R, ∀ z, |g t z| ≤ C*solutionWeight W d t z) ∧
      (∀ K : Set (ℝ × Phase), IsCompact K → K ⊆ {q | q.1 ∈ Set.Icc 0 R} →
        TendstoUniformlyOn (fun n (q : ℝ × Phase) => f (φ n) q.1 q.2)
          (fun q => g q.1 q.2) atTop K) := by
  have hw : ∀ t z, solutionWeight W d t z ≤ 1 := by
    have hb (x : Space) : 1 ≤ bracket x := by
      unfold bracket
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])
    have hx (x : Space) : spatialWeight W x ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hb x) (by linarith [W.a_gt])
    have hp (p : Space) : momentumWeight W p ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hb p) (by linarith [W.b_gt])
    intro t z
    cases d <;> dsimp [solutionWeight] <;>
      exact mul_le_one₀ (hx _) (Real.rpow_nonneg (show 0 ≤ gamma z.2 from Real.sqrt_nonneg _) _) (hp _)
  have hv : ∀ n t, t ∈ Set.Icc 0 R → ∀ z, |f n t z| ≤ C := by
    intro n t ht z
    exact (hvalue n t ht z).trans (mul_le_of_le_one_right hC (hw t z))
  have hcont (n : ℕ) : ContinuousOn (fun q : ℝ × Phase => f n q.1 q.2)
      {q | q.1 ∈ Set.Icc 0 R} :=
    (hf n).c1.continuousOn
  have heq := vlasov_compact_equicontinuity W d R C hR hC a f hf hv hgrad
    (fun n t ht x => (hfield n t ht x).1)
  obtain ⟨φ,hφ,g,hgc,hconv⟩ := phase_subsequence_extraction R C hR.le hC f hcont hv heq
  have hl (t : ℝ) (ht : t ∈ Set.Icc 0 R) (z : Phase) :
      Tendsto (fun n => f (φ n) t z) atTop (𝓝 (g t z)) := by
    exact (hconv {(t,z)} isCompact_singleton (by intro q hq; have he := Set.mem_singleton_iff.mp hq; subst q; exact ht)).tendsto_at (Set.mem_singleton _)
  refine ⟨φ,hφ,g,hgc,hl,?_,?_,hconv⟩
  · intro t ht z
    exact ge_of_tendsto (hl t ht z) (Eventually.of_forall (fun n => (hf (φ n)).nonneg t ht z))
  · intro t ht z
    exact le_of_tendsto (hl t ht z).abs (Eventually.of_forall (fun n => hvalue (φ n) t ht z))

open Set in
theorem revised_transport (W : Exponents) (d : Dynamics)
    (f₀ : Phase → ℝ) (f : Distribution) (T : ℝ) (hf : LocalClassicalOn W d f₀ T f)
    (Z : ℝ → Phase → Phase)
    (hinit : ∀ z, Z 0 z = z)
    (hZcont : ∀ z, Continuous (fun r => Z r z))
    (htraj : ∀ r, r ∈ Icc 0 T → ∀ z,
      HasDerivAt (fun s => Z s z)
        (velocity d (Z r z).2,electricField f r (Z r z).1) r) :
    ∀ t ∈ Icc 0 T, ∀ z, f t (Z t z) = f₀ z := by
  intro t ht z
  by_cases htz : t = 0
  · subst t
    rw [hinit]
    exact hf.initial z
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htz)
  let u : ℝ → ℝ := fun r => f r (Z r z)
  have hucont : ContinuousOn u (Icc 0 t) := by
    change ContinuousOn ((fun q : ℝ × Phase => f q.1 q.2) ∘ (fun r => (r,Z r z))) (Icc 0 t)
    apply hf.c1.continuousOn.comp
      (continuous_id.prodMk (hZcont z)).continuousOn
    intro r hr
    exact ⟨hr.1,hr.2.trans ht.2⟩
  have hdu (r : ℝ) (hr : r ∈ Ioo 0 t) : HasDerivAt u 0 r := by
    let q : ℝ × Phase := (r, Z r z)
    let V : Phase := (velocity d (Z r z).2, electricField f r (Z r z).1)
    have hrT : r ∈ Icc (0:ℝ) T := ⟨hr.1.le,hr.2.le.trans ht.2⟩
    have hn : {v : ℝ × Phase | v.1 ∈ Icc 0 T} ∈ 𝓝 q :=
      continuous_fst.continuousAt.preimage_mem_nhds
        (Icc_mem_nhds hr.1 (hr.2.trans_le ht.2))
    have hj := ((hf.c1 q hrT).contDiffAt hn).differentiableAt (by norm_num)
    let A := fderiv ℝ (fun q : ℝ × Phase => f q.1 q.2) q
    have hA : HasFDerivAt (fun q : ℝ × Phase => f q.1 q.2) A q := hj.hasFDerivAt
    have htime : HasDerivAt (fun s => f s (Z r z)) (A (1,0)) r := by
      exact hA.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r (Z r z)))
    have hspace : HasFDerivAt (f r)
        (A.comp (ContinuousLinearMap.inr ℝ ℝ Phase)) (Z r z) := by
      exact hA.comp (Z r z) (hasFDerivAt_prodMk_right r (Z r z))
    have hsplit : A (1,V) = A (1,0) + fderiv ℝ (f r) (Z r z) V := by
      rw [hspace.fderiv]
      change A (1,V) = A (1,0) + A (0,V)
      rw [← map_add]
      congr 1
      simp
    have hpde := hf.vlasov r hrT (Z r z).1 (Z r z).2
    have hz : A (1,V) = 0 := by
      rw [hsplit]
      rw [← htime.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_of_mem_nhds (Ici_mem_nhds hr.1) : UniqueDiffWithinAt ℝ (Ici 0) r)]
      exact hpde
    have hh := hA.comp_hasDerivAt r ((hasDerivAt_id r).prodMk
      (htraj r ⟨hr.1.le, le_trans hr.2.le ht.2⟩ z))
    change HasDerivAt u (A (1,V)) r at hh
    rw [hz] at hh
    exact hh
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo 0 t).isPreconnected
    (fun r hr => (hdu r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hdu r hr).deriv)
  have hcl : EqOn u (fun _ => c) (Icc 0 t) := by
    apply (show EqOn u (fun _ => c) (Ioo 0 t) from hc).of_subset_closure
      hucont continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo htpos.ne])
  have htval := hcl (right_mem_Icc.mpr htpos.le)
  have hzero := hcl (left_mem_Icc.mpr htpos.le)
  have heq : u t = u 0 := htval.trans hzero.symm
  have hzero : u 0 = f₀ z := by
    change f 0 (Z 0 z) = f₀ z
    rw [hinit]
    exact hf.initial z
  exact heq.trans hzero

theorem slice_holder (W : Exponents) (d : Dynamics) (R C : ℝ) (hC : 0 ≤ C) :
    ∃ β H : ℝ, β = 1-3/W.b ∧ 0 < β ∧ β < 1 ∧ 0 ≤ H ∧
    ∀ f : Distribution, ∀ t ∈ Set.Icc 0 R, ContDiff ℝ 1 (f t) →
      (∀ z, 0 ≤ f t z) →
      (∀ z, |f t z| ≤ C * solutionWeight W d t z) →
      (∀ z, ‖fderiv ℝ (f t) z‖ ≤ C) →
      F03Field.HolderControl β H (density f t) := by
  obtain ⟨J,hJ,hholder⟩ := density_holder_estimate W.b W.b_gt
  let β := 1-3/W.b
  have hb : 0 < W.b := by linarith [W.b_gt]
  have hβ : 0 < β := by dsimp [β]; rw [sub_pos, div_lt_one hb]; exact W.b_gt
  have hβ1 : β < 1 := by dsimp [β]; linarith [div_pos (show (0:ℝ)<3 by norm_num) hb]
  refine ⟨β,J*C^(3/W.b)*C^β,rfl,hβ,hβ1,by positivity,?_⟩
  intro f t _ hc1 _ hV hg
  have hv := hV
  have hm (x p : Space) : |f t (x,p)| ≤ C*gamma p^(-W.b) :=
    (hv _).trans (mul_le_mul_of_nonneg_left
      (solution_weight_le_momentum W d t (x,p)) hC)
  have hl (x y p : Space) : |f t (x,p)-f t (y,p)| ≤ C*‖x-y‖ := by
    have h := (convex_univ : Convex ℝ (Set.univ : Set Phase)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hc1.differentiable (by norm_num) z) (fun z _ => hg z)
      (Set.mem_univ (y,p)) (Set.mem_univ (x,p))
    simpa [Real.norm_eq_abs, Prod.norm_def] using h
  obtain ⟨_,hh⟩ := hholder (f t) C C hC hC hc1.continuous hm hl
  refine ⟨by positivity,?_⟩
  · intro x y
    have h := hh x y
    dsimp [density]
    rw [Real.mul_rpow hC (norm_nonneg _)] at h
    simpa [β,mul_assoc] using h

/-- Compact convergence of the distributions, uniform convergence of
the densities (6.34), of the fields and their derivatives (6.35),
and convergence of the forward and inverse characteristic maps. -/
structure Limits (d : Dynamics) (R : ℝ) (a : ℕ → Phase → ℝ) (f : ℕ → Distribution)
    (f₀ : Phase → ℝ) (g : Distribution) : Prop where
  local_phase : ∀ K : Set (ℝ × Phase), IsCompact K → K ⊆ {q | q.1 ∈ Set.Icc 0 R} →
    TendstoUniformlyOn (fun n (q : ℝ × Phase) => f n q.1 q.2)
      (fun q => g q.1 q.2) atTop K
  densities : TendstoUniformlyOn (fun n (q : ℝ × Space) => density (f n) q.1 q.2)
      (fun q => density g q.1 q.2) atTop (slab R)
  fields : TendstoUniformlyOn (fun n (q : ℝ × Space) => electricField (f n) q.1 q.2)
      (fun q => electricField g q.1 q.2) atTop (slab R)
  derivatives : TendstoUniformlyOn (fun n (q : ℝ × Space) => spatialFieldDerivative (f n) q.1 q.2)
      (fun q => spatialFieldDerivative g q.1 q.2) atTop (slab R)
  transport : ∃ Fn : ℕ → F04Flow.GlobalField Phase, ∃ F : F04Flow.GlobalField Phase,
    (∀ n t, t ∈ Set.Icc 0 R → ∀ z, (Fn n).toFun t z = (velocity d z.2, electricField (f n) t z.1)) ∧
    (∀ t ∈ Set.Icc 0 R, ∀ z, F.toFun t z = (velocity d z.2, electricField g t z.1)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Set.Icc 0 R, ∀ z : Phase,
      ‖F04Flow.flow (Fn n) t 0 z - F04Flow.flow F t 0 z‖ ≤ ε ∧
      ‖F04Flow.flow (Fn n) 0 t z - F04Flow.flow F 0 t z‖ ≤ ε) ∧
    (∀ n t, t ∈ Set.Icc 0 R → ∀ z, f n t z = a n (F04Flow.flow (Fn n) 0 t z)) ∧
    (∀ t ∈ Set.Icc 0 R, ∀ z, g t z = f₀ (F04Flow.flow F 0 t z))

/-- Compact convergence from uniform bounds. The proof does not call any
global existence theorem, or any estimate of the increments. -/
theorem compact_limit (W : Exponents) (d : Dynamics) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀) (R : ℝ) (hR : 0 < R)
    (a : ℕ → Phase → ℝ)
    (ha : ∀ K : Set Phase, IsCompact K → ∃ N : ℕ, ∀ n, N ≤ n → ∀ z ∈ K, a n z = f₀ z)
    (f : ℕ → Distribution) (hf : ∀ n, LocalClassicalOn W d (a n) R (f n))
    (C : ℝ) (hC : 0 ≤ C)
    (hvalue : ∀ n t, t ∈ Set.Icc 0 R → ∀ z,
      |f n t z| ≤ C * solutionWeight W d t z)
    (hgrad : ∀ n t, t ∈ Set.Icc 0 R → ∀ z,
      ‖fderiv ℝ (f n t) z‖ ≤ C)
    (hfield : ∀ n t, t ∈ Set.Icc 0 R → ∀ x,
      ‖electricField (f n) t x‖ ≤ C ∧ ‖spatialFieldDerivative (f n) t x‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Distribution,
      LocalClassicalOn W d f₀ R g ∧
      Limits d R (fun n => a (φ n)) (fun n => f (φ n)) f₀ g ∧
      (∀ t ∈ Set.Icc 0 R, ∀ z, |g t z| ≤ C * solutionWeight W d t z ∧
        ‖fderiv ℝ (g t) z‖ ≤ C) ∧
      (∀ t ∈ Set.Icc 0 R, ∀ x, ‖electricField g t x‖ ≤ C ∧
        ‖spatialFieldDerivative g t x‖ ≤ C) := by
  classical
  obtain ⟨φ,hφ,g,hgc,hpoint,hgn,hgv,hcompact⟩ :=
    extract_family W d a R hR f hf C hC hvalue hgrad hfield
  let fn : ℕ → Distribution := fun n => f (φ n)
  have hfn (n : ℕ) := hf (φ n)
  have hvs : ∀ n t, t ∈ Set.Icc 0 R → ∀ z, |fn n t z| ≤ C*solutionWeight W d t z :=
    fun n t ht z => hvalue (φ n) t ht z
  have hgs : ∀ n t, t ∈ Set.Icc 0 R → ∀ z, ‖fderiv ℝ (fn n t) z‖ ≤ C :=
    fun n t ht z => hgrad (φ n) t ht z
  have hgcont (t : ℝ) (ht : t ∈ Set.Icc 0 R) : Continuous (g t) :=
    hgc.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ht)
  obtain ⟨hintn,hintg,hrhou⟩ := density_limit_global W d R C hR.le hC fn g
    (fun n t ht => ((hf (φ n)).c1.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun _ => ht)).continuous)
    hgcont hvs hgv hcompact
  let V : Exponents := ⟨F05.densityExponent W.legacy,W.b,by
    change 1 < (1+min W.a 3)/2
    have := lt_min W.a_gt (show (1:ℝ) < 3 by norm_num)
    linarith, W.b_gt⟩
  obtain ⟨D,hD,hlimit⟩ := density_limit_envelope W d R C hR.le hC
  have henvn (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc 0 R) :=
    hlimit (fn n) (fun s hs => ((hfn n).c1.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun _ => hs)).continuous) (hvs n) t ht
  have heqV (x : Space) : HFM.spatialWeight V.legacy x = bracket x ^ (-HFM.F05.densityExponent W.legacy) := by
    simp [HFM.spatialWeight,Exponents.legacy,V]
  have hden (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc 0 R) (x : Space) :
      |density (fn n) t x| ≤ D*HFM.spatialWeight V.legacy x := by
    rw [heqV]; exact (henvn n t ht).2 x
  have henvg (t : ℝ) (ht : t ∈ Set.Icc 0 R) (x : Space) :
      |density g t x| ≤ D*HFM.spatialWeight V.legacy x := by
    rw [heqV]; exact (hlimit g hgcont hgv t ht).2 x
  have hfieldconv := uniform_coulomb_convergence V D R hD
    (fun n => density (fn n)) (density g)
    (fun n t ht => (henvn n t ht).1) (fun t ht => (hlimit g hgcont hgv t ht).1)
    hden henvg hrhou
  obtain ⟨β,H,_,hβ0,hβ1,hH,hpackage⟩ := slice_holder W d R C hC
  have hgradcauchy := V3Single.holder_field_cauchy V β D H R hβ0 hβ1 hD hH
    (fun n => density (fn n)) (density g) hden
    (fun n t ht => (hpackage (fn n) t ht
      ((hfn n).c1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ht))
      ((hfn n).nonneg t ht) (hvs n t ht) (hgs n t ht)))
    (fun n t ht => (hfn n).field_differentiable t ht)
    (fun n t ht => (hfn n).field_integrable t ht) hrhou
  have hgradient := (field_C1_limit R C hR.le hC (fun n => electricField (fn n)) (electricField g)
    (fun n => (hfn n).field_continuous R ⟨hR.le,le_rfl⟩)
    (fun n t ht => (hfn n).field_differentiable t ht)
    (fun n => (hfn n).field_derivative_continuous R ⟨hR.le,le_rfl⟩)
    (fun n t ht x => (hfield (φ n) t ht x).2) hfieldconv hgradcauchy).2.2.1
  have hprescribed := prescribed_limit_field R C hR.le hC fn g
    (fun n => (hf (φ n)).field_continuous R ⟨hR.le,le_rfl⟩)
    (fun n t ht => (hf (φ n)).field_differentiable t ht)
    (fun n => (hf (φ n)).field_derivative_continuous R ⟨hR.le,le_rfl⟩)
    (fun n t ht x => hfield (φ n) t ht x)
    hfieldconv hgradcauchy
  let B : NNReal := ⟨C,hC⟩
  let F := prescribedPhaseField d R B (electricField g) hprescribed
  have hregular := prescribedPhaseField_regular d R B (electricField g) hprescribed
  let a₀ : Distribution := fun t z => f₀ (HFM.F04Flow.flow F 0 t z)
  have hC1 := (flow_pullback_C1_vlasov F hregular.1 hregular.2.1
    (max 1 B) hregular.2.2 f₀ h₀.1).1
  have hpde := (flow_pullback_C1_vlasov F hregular.1 hregular.2.1
    (max 1 B) hregular.2.2 f₀ h₀.1).2
  have hpresn (n : ℕ) : HFM.F04PhaseClamp.PrescribedSlab R (electricField (fn n)) B B := by
    refine ⟨hR.le,(hf (φ n)).field_continuous R ⟨hR.le,le_rfl⟩,?_,
      (hf (φ n)).field_derivative_continuous R ⟨hR.le,le_rfl⟩,?_,?_⟩
    · intro t ht
      exact (hf (φ n)).field_differentiable t ht
    · intro t ht x
      exact (hfield (φ n) t ht x).1
    · intro t ht x
      exact (hfield (φ n) t ht x).2
  let Fn := fun n => prescribedPhaseField d R B (electricField (fn n)) (hpresn n)
  have hphaseconv := prescribedPhaseField_convergence d R B (fun n => electricField (fn n))
    (electricField g) hpresn hprescribed hfieldconv
  have hflowconv := uniform_field_flow_value_limits R Fn F (max 1 B) hR.le
    (fun n t => (Fn n).lipschitz t) hphaseconv
  have hlabels (t : ℝ) (ht : t ∈ Set.Icc 0 R) (z : Phase) :
      Tendsto (fun n => HFM.F04Flow.flow (Fn n) 0 t z) atTop
        (𝓝 (HFM.F04Flow.flow F 0 t z)) := by
    apply Metric.tendsto_atTop.mpr
    intro eps heps
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hflowconv (eps/2) (by positivity))
    refine ⟨N,fun n hn => ?_⟩
    rw [dist_eq_norm]
    exact (hN n hn t ht z).2.trans_lt (by linarith)
  have hrepn (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc 0 R) (z : Phase) :
      fn n t z = a (φ n) (HFM.F04Flow.flow (Fn n) 0 t z) := by
    have htraj (r : ℝ) (hr : r ∈ Set.Icc 0 R) (w : Phase) :
        HasDerivAt (fun s => HFM.F04Flow.flow (Fn n) s 0 w)
          (velocity d (HFM.F04Flow.flow (Fn n) r 0 w).2,
            electricField (fn n) r (HFM.F04Flow.flow (Fn n) r 0 w).1) r := by
      have hh := (HFM.F04Flow.flow_trajectory (Fn n) 0 w).2 r
      have he := (HFM.F04PhaseClamp.clampedField_properties R (electricField (fn n)) B B (hpresn n)).2.2.2.2.2 r hr
      simpa only [Fn,prescribedPhaseField,HFM.F04PhaseClamp.phaseField,he] using hh
    have htr := revised_transport W d _ (fn n) R (hfn n)
      (fun r w => HFM.F04Flow.flow (Fn n) r 0 w)
      (HFM.F04Flow.flow_initial (Fn n) 0)
      (fun w => (HFM.F04Flow.flow_trajectory (Fn n) 0 w).1.continuous)
      htraj t ht (HFM.F04Flow.flow (Fn n) 0 t z)
    have hi := (HFM.F04Flow.flow_inverse (Fn n) t 0).2 z
    simpa only [hi] using htr
  have haini (K : Set Phase) (hK : IsCompact K) :
      ∃ N : ℕ, ∀ n, N ≤ n → ∀ z ∈ K, a (φ n) z = f₀ z := by
    obtain ⟨N,hN⟩ := ha K hK
    exact ⟨N,fun n hn z hz => hN (φ n) (hn.trans (hφ.id_le n)) z hz⟩
  have heq := flow_transport_limit R f₀ h₀.1.continuous
    (fun n => a (φ n)) fn g
    (fun n t z => HFM.F04Flow.flow (Fn n) 0 t z)
    (fun t z => HFM.F04Flow.flow F 0 t z) haini hrepn hlabels hpoint
  have hsub (t : ℝ) (ht : t ∈ Set.Icc 0 R) : t ∈ Set.Icc 0 R :=
    ⟨ht.1,ht.2.trans (le_refl R)⟩
  have hslice (t : ℝ) (ht : t ∈ Set.Icc 0 R) : a₀ t = g t :=
    funext (fun z => (heq t ht z).symm)
  have hEf (t : ℝ) (ht : t ∈ Set.Icc 0 R) : electricField a₀ t = electricField g t := by
    unfold electricField density
    rw [hslice t ht]
  have hgradlim := gradient_bound_of_pointwise_limit fn g R C hC
    (fun n t ht => ((hf (φ n)).c1.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun _ => ht)).differentiable (by norm_num)) hgs hpoint
  have ha₀c (t : ℝ) : ContDiff ℝ 1 (a₀ t) :=
    hC1.comp (contDiff_const.prodMk contDiff_id)
  have ha₀t (t : ℝ) (z : Phase) : DifferentiableAt ℝ (fun r => a₀ r z) t :=
    (hC1.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) t
  have hfi (t : ℝ) (ht : t ∈ Set.Icc 0 R) (x : Space) :
      Integrable (fun y => density a₀ t y • coulomb (x-y)) := by
    have hh := HFM.spatialWeight_coulomb_majorant V.legacy x
    have he (y : Space) : |density a₀ t y| ≤ D*HFM.spatialWeight V.legacy y := by
      dsimp only [density]
      rw [hslice t ht]
      exact henvg t ht y
    have hm : Measurable (density a₀ t) := by
      unfold density
      rw [hslice t ht]
      exact (hlimit g hgcont hgv t ht).1
    apply (hh.1.const_mul D).mono'
      ((hm.smul (by unfold coulomb; fun_prop)).aestronglyMeasurable)
    filter_upwards [] with y
    change ‖density a₀ t y • coulomb (x-y)‖ ≤ D*(HFM.spatialWeight V.legacy y/‖x-y‖^2)
    rw [norm_smul,Real.norm_eq_abs,HFM.F03Kernel.norm_coulomb]
    exact (mul_le_mul_of_nonneg_right (he y) (by positivity)).trans_eq (by ring)
  refine ⟨φ,hφ,a₀,?_,?_,?_,?_⟩
  refine ⟨hC1.contDiffOn,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    exact ha₀c t
  · intro t ht x p
    exact (ha₀t t (x,p)).differentiableWithinAt
  · intro t ht z
    rw [hslice t (hsub t ht)]
    exact hgn t (hsub t ht) z
  · intro z
    change f₀ (HFM.F04Flow.flow F 0 0 z) = f₀ z
    rw [HFM.F04Flow.flow_initial]
  · intro t ht x
    rw [hslice t (hsub t ht)]
    exact hintg t (hsub t ht) x
  · intro t ht x
    exact hfi t (hsub t ht) x
  · intro t ht
    rw [hEf t (hsub t ht)]
    exact hprescribed.spatial_differentiable t (hsub t ht)
  · intro t ht x p
    have htime := (ha₀t t (x,p)).hasDerivAt.hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Ici 0) t ht.1)
    rw [htime]
    have he := (HFM.F04PhaseClamp.clampedField_properties R (electricField g) B B hprescribed).2.2.2.2.2 t (hsub t ht)
    have hh := hpde t (x,p)
    have hFs : F.toFun t (x,p) = (velocity d p,electricField a₀ t x) := by
      change (velocity d p,HFM.F04PhaseClamp.clampedField (electricField g) R t x) = _
      rw [he,hEf t (hsub t ht)]
    rw [hFs] at hh
    exact hh
  · intro T hT
    refine ⟨C,hC,?_⟩
    intro t ht z
    have htr : t ∈ Set.Icc 0 R := ⟨ht.1,ht.2.trans (hT.2.trans (le_refl R))⟩
    rw [hslice t htr]
    exact hgv t htr z
  · intro T hT
    refine ⟨C,hC,?_⟩
    intro t ht z
    have htr : t ∈ Set.Icc 0 R := ⟨ht.1,ht.2.trans (hT.2.trans (le_refl R))⟩
    rw [hslice t htr]
    exact (hgradlim t htr).2 z
  · intro T hT
    exact (hprescribed.continuous.mono (fun q hq =>
      ⟨hq.1,hq.2.trans (hT.2.trans (le_refl R))⟩)).congr
      (fun q hq => congrFun (hEf q.1 ⟨hq.1,hq.2.trans (hT.2.trans (le_refl R))⟩) q.2)
  · intro T hT
    exact (hprescribed.derivative_continuous.mono (fun q hq =>
      ⟨hq.1,hq.2.trans (hT.2.trans (le_refl R))⟩)).congr
      (fun q hq => by
        change fderiv ℝ (electricField a₀ q.1) q.2 = fderiv ℝ (electricField g q.1) q.2
        rw [hEf q.1 ⟨hq.1,hq.2.trans (hT.2.trans (le_refl R))⟩])
  · intro T hT
    refine ⟨C,?_⟩
    intro t ht x
    have htr : t ∈ Set.Icc 0 R := ⟨ht.1,ht.2.trans (hT.2.trans (le_refl R))⟩
    have he := hEf t htr
    unfold spatialFieldDerivative
    rw [he]
    exact ⟨hprescribed.field_bound t htr x,hprescribed.derivative_bound t htr x⟩

  · refine ⟨?_,?_,?_,?_,?_⟩
    · intro K hK hsubK
      exact (hcompact K hK hsubK).congr_right fun q hq =>
        (congrFun (hslice q.1 (hsubK hq)) q.2).symm
    · refine hrhou.congr_right ?_
      intro q hq
      dsimp only [density]
      rw [hslice q.1 hq]
    · exact hfieldconv.congr_right fun q hq => (congrFun (hEf q.1 hq) q.2).symm
    · refine hgradient.congr_right ?_
      intro q hq
      dsimp only [spatialFieldDerivative]
      rw [hEf q.1 hq]
    · refine ⟨Fn,F,?_,?_,hflowconv,hrepn,fun _ _ _ => rfl⟩
      · intro n t ht z
        have hc' := (HFM.F04PhaseClamp.clampedField_properties R
          (electricField (fn n)) B B (hpresn n)).2.2.2.2.2 t ht
        change (velocity d z.2,HFM.F04PhaseClamp.clampedField (electricField (fn n)) R t z.1) =
          (velocity d z.2,electricField (fn n) t z.1)
        rw [hc']
      · intro t ht z
        have hc' := (HFM.F04PhaseClamp.clampedField_properties R
          (electricField g) B B hprescribed).2.2.2.2.2 t ht
        change (velocity d z.2,HFM.F04PhaseClamp.clampedField (electricField g) R t z.1) =
          (velocity d z.2,electricField a₀ t z.1)
        rw [hc',hEf t ht]
  · intro t ht z
    rw [hslice t ht]
    exact ⟨hgv t ht z,(hgradlim t ht).2 z⟩
  · intro t ht x
    unfold spatialFieldDerivative
    rw [hEf t ht]
    exact ⟨hprescribed.field_bound t ht x,hprescribed.derivative_bound t ht x⟩

#print axioms HFM.Revised.V3Local.compact_limit
end HFM.Revised.V3Local
