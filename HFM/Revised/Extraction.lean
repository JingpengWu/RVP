import HFM.Revised
import HFM.Framework.Main
import Mathlib
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace HFM.Revised
 theorem phase_slice_lipschitz (W : HFM.Weights) (d : Dynamics)
    (a : Phase → ℝ) (f : Distribution) (hf : HFM.GlobalClassical W d a f)
    (t C : ℝ) (ht : 0 ≤ t)
    (hg : ∀ z, ‖fderiv ℝ (f t) z‖ ≤ C) :
    ∀ z w, |f t z - f t w| ≤ C * ‖z-w‖ := by
  have hc : ContDiff ℝ 1 (f t) :=
    hf.c1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ht)
  intro z w
  have h := (convex_univ : Convex ℝ (Set.univ : Set Phase)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hc.differentiable (by norm_num) x)
    (fun x _ => hg x) (Set.mem_univ w) (Set.mem_univ z)
  simpa only [Real.norm_eq_abs] using h


theorem time_slice_lipschitz (W : HFM.Weights) (d : Dynamics)
    (a : Phase → ℝ) (f : Distribution) (hf : HFM.GlobalClassical W d a f)
    (S C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hg : ∀ t ∈ Set.Icc 0 S, ∀ z, ‖fderiv ℝ (f t) z‖ ≤ C)
    (he : ∀ t ∈ Set.Icc 0 S, ∀ x, ‖electricField f t x‖ ≤ C)
    (z : Phase) (hz : ‖z‖ ≤ R) :
    ∀ t u, t ∈ Set.Icc 0 S → u ∈ Set.Icc 0 S →
      |f t z - f u z| ≤ C*(R+1+C)*|t-u| := by
  have hd (r : ℝ) (hr : r ∈ Set.Icc 0 S) :
      HasDerivWithinAt (fun u => f u z)
        (-fderiv ℝ (f r) z (velocity d z.2,electricField f r z.1)) (Set.Icc 0 S) r := by
    have hc1 : ContDiffOn ℝ 1 (fun u : ℝ => f u z) (Set.Ici 0) :=
      hf.c1.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun u hu => hu)
    have hdt := ((hc1.differentiableOn (by norm_num)) r hr.1).hasDerivWithinAt
    have hpde := hf.vlasov r hr.1 z.1 z.2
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
    (S C : ℝ) (hS : 0 < S) (hC : 0 ≤ C)
    (a : ℕ → Phase → ℝ) (f : ℕ → Distribution)
    (hf : ∀ n, HFM.GlobalClassical W.legacy d (a n) (f n))
    (hv : ∀ n t, t ∈ Set.Icc 0 S → ∀ z, |f n t z| ≤ C)
    (hg : ∀ n t, t ∈ Set.Icc 0 S → ∀ z, ‖fderiv ℝ (f n t) z‖ ≤ C)
    (he : ∀ n t, t ∈ Set.Icc 0 S → ∀ x, ‖electricField (f n) t x‖ ≤ C) :
    ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ n t u, t ∈ Set.Icc 0 S → u ∈ Set.Icc 0 S →
      ∀ z w : Phase, ‖z‖ ≤ R → ‖w‖ ≤ R →
        |f n t z - f n u w| ≤ L * (|t-u| + ‖z-w‖) := by
  intro R hR
  refine ⟨C*(R+1+C)+C, by positivity, ?_⟩
  intro n t u ht hu z w hz hw
  have htime := time_slice_lipschitz W.legacy d (a n) (f n) (hf n) S C R hC hR
    (hg n) (he n) z hz t u ht hu
  have hspace := phase_slice_lipschitz W.legacy d (a n) (f n) (hf n) u C hu.1
    (hg n u hu) z w
  have htri := abs_sub_le (f n t z) (f n u z) (f n u w)
  nlinarith [abs_nonneg (t-u), norm_nonneg (z-w), mul_nonneg (show 0 ≤ C*(R+1+C) by positivity) (norm_nonneg (z-w)), mul_nonneg hC (abs_nonneg (t-u))]

theorem phase_subsequence_extraction (S C : ℝ) (hS : 0 ≤ S) (hC : 0 ≤ C)
    (f : ℕ → Distribution)
    (hc : ∀ n, ContinuousOn (fun q : ℝ × Phase => f n q.1 q.2)
      {q | q.1 ∈ Set.Icc 0 S})
    (hv : ∀ n t, t ∈ Set.Icc 0 S → ∀ z, |f n t z| ≤ C)
    (hlip : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ n t u, t ∈ Set.Icc 0 S → u ∈ Set.Icc 0 S →
      ∀ z w : Phase, ‖z‖ ≤ R → ‖w‖ ≤ R →
        |f n t z - f n u w| ≤ L * (|t-u| + ‖z-w‖)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Distribution,
      ContinuousOn (fun q : ℝ × Phase => g q.1 q.2) {q | q.1 ∈ Set.Icc 0 S} ∧
      ∀ K : Set (ℝ × Phase), IsCompact K →
        K ⊆ {q | q.1 ∈ Set.Icc 0 S} →
        TendstoUniformlyOn (fun n (q : ℝ × Phase) => f (φ n) q.1 q.2)
          (fun q => g q.1 q.2) atTop K := by
  classical
  let X := {q : ℝ × Phase | q.1 ∈ Set.Icc 0 S}
  have hclosed : IsClosed {q : ℝ × Phase | q.1 ∈ Set.Icc 0 S} := isClosed_Icc.preimage continuous_fst
  letI : CompleteSpace X := hclosed.completeSpace_coe
  letI : LocallyCompactSpace X := hclosed.locallyCompactSpace
  let F : ℕ → C(X,ℝ) := fun n => ⟨fun x => f n x.1.1 x.1.2, (hc n).restrict⟩
  have heq : Equicontinuous (fun n (x : X) => F n x) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨L,hL,hbound⟩ := hlip (‖x.1.2‖+1) (by positivity)
    refine ⟨min 1 (ε/(2*(L+1))), lt_min zero_lt_one (div_pos hε (by positivity)), ?_⟩
    intro y hy n
    have hdist : dist y x < 1 := hy.trans_le (min_le_left _ _)
    have hp : ‖y.1.2-x.1.2‖ < 1 := lt_of_le_of_lt (norm_snd_le (y.1-x.1)) hdist
    have hyR : ‖y.1.2‖ ≤ ‖x.1.2‖+1 := by
      have hh := norm_sub_norm_le y.1.2 x.1.2
      linarith
    have hh := hbound n y.1.1 x.1.1 y.2 x.2 y.1.2 x.1.2 hyR (by linarith)
    have ht : |y.1.1-x.1.1| ≤ dist y x := norm_fst_le (y.1-x.1)
    have hz : ‖y.1.2-x.1.2‖ ≤ dist y x := norm_snd_le (y.1-x.1)
    rw [Real.dist_eq, abs_sub_comm]
    change |f n y.1.1 y.1.2 - f n x.1.1 x.1.2| < ε
    have hδ := hy.trans_le (min_le_right 1 (ε/(2*(L+1))))
    have hmul : dist y x * (2*(L+1)) < ε := (lt_div_iff₀ (by positivity)).mp hδ
    nlinarith [dist_nonneg (x := y) (y := x)]
  letI : T2Space (UniformOnFun X ℝ {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (by
      apply Set.eq_univ_of_forall
      intro x
      exact Set.mem_sUnion.mpr ⟨{x},isCompact_singleton,Set.mem_singleton x⟩)
  have hcompact : IsCompact (closure (Set.range F)) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun (g : C(X,ℝ)) => (g : X → ℝ))
      (fun K hK => hK)
      ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    · intro K hK
      let pick : Set.range F → ℕ := fun i => i.2.choose
      have hpick : ∀ i : Set.range F, F (pick i) = i.1 := fun i => i.2.choose_spec
      convert (heq.comp pick).equicontinuousOn K using 1
      funext i x
      change i.1 x = F (pick i) x
      rw [hpick]
    · intro K hK x hx
      refine ⟨Set.Icc (-C) C,isCompact_Icc,?_⟩
      intro i hi
      obtain ⟨n,rfl⟩ := hi
      exact abs_le.mp (hv n x.1.1 x.2 x.1.2)
  obtain ⟨G,hG,φ,hφ,hconv⟩ := hcompact.tendsto_subseq (fun n => subset_closure ⟨n,rfl⟩)
  let g : Distribution := fun t z => if h : (t,z) ∈ {q : ℝ × Phase | q.1 ∈ Set.Icc 0 S} then G ⟨(t,z),h⟩ else 0
  refine ⟨φ,hφ,g,?_,?_⟩
  · exact continuousOn_iff_continuous_restrict.mpr (by
      convert G.continuous using 1
      ext x
      simp only [Set.domRestrict_apply, g, dif_pos x.2]
      congr 1)
  · intro K hK hsub
    have hh := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hconv
    have hcK : IsCompact (Subtype.val ⁻¹' K : Set X) := by
      exact hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hK
    have hu := (tendstoLocallyUniformly_iff_forall_isCompact.mp hh) _ hcK
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    filter_upwards [hu ε hε] with n hn q hq
    have hx : q.1 ∈ Set.Icc 0 S := hsub hq
    change dist (g q.1 q.2) (f (φ n) q.1 q.2) < ε
    dsimp only [g]
    rw [dif_pos (show (q.1,q.2) ∈ {q : ℝ × Phase | q.1 ∈ Set.Icc 0 S} from hx)]
    exact hn ⟨q,hsub hq⟩ hq


end HFM.Revised

