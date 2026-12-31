import HFM.Revised
import HFM.Framework.MainInterfaces

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace HFM.Revised

theorem field_C1_limit (S C : ℝ) (hS : 0 ≤ S) (hC : 0 ≤ C)
    (E : ℕ → ℝ → Space → Space) (e : ℝ → Space → Space)
    (hcontinuous : ∀ n, ContinuousOn (fun q : ℝ × Space => E n q.1 q.2) (slab S))
    (hdiff : ∀ n t, t ∈ Set.Icc 0 S → Differentiable ℝ (E n t))
    (hderiv : ∀ n, ContinuousOn
      (fun q : ℝ × Space => fderiv ℝ (E n q.1) q.2) (slab S))
    (hbound : ∀ n t, t ∈ Set.Icc 0 S → ∀ x, ‖fderiv ℝ (E n t) x‖ ≤ C)
    (hvalue : TendstoUniformlyOn (fun n (q : ℝ × Space) => E n q.1 q.2)
      (fun q => e q.1 q.2) atTop (slab S))
    (hcauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n →
      ∀ q ∈ slab S, ‖fderiv ℝ (E m q.1) q.2 - fderiv ℝ (E n q.1) q.2‖ < ε) :
    (∀ t ∈ Set.Icc 0 S, ContDiff ℝ 1 (e t)) ∧
    ContinuousOn (fun q : ℝ × Space => fderiv ℝ (e q.1) q.2) (slab S) ∧
    TendstoUniformlyOn (fun n (q : ℝ × Space) => fderiv ℝ (E n q.1) q.2)
      (fun q => fderiv ℝ (e q.1) q.2) atTop (slab S) ∧
    (∀ t ∈ Set.Icc 0 S, ∀ x, ‖fderiv ℝ (e t) x‖ ≤ C) := by
  classical
  let Dn (n : ℕ) (q : ℝ × Space) := fderiv ℝ (E n q.1) q.2
  have huc : UniformCauchySeqOn Dn atTop (slab S) := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hcauchy ε hε
    exact ⟨N,fun n hn m hm q hq => by rw [dist_eq_norm]; exact hN n m hn hm q hq⟩
  have hex (q : slab S) : ∃ v : Space →L[ℝ] Space, Tendsto (fun n => Dn n q) atTop (𝓝 v) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hcauchy ε hε
    exact ⟨N,fun n hn m hm => by rw [dist_eq_norm]; exact hN n m hn hm q.1 q.2⟩
  choose K hK using hex
  let J (q : ℝ × Space) : Space →L[ℝ] Space := if hq : q ∈ slab S then K ⟨q,hq⟩ else 0
  have hJ (q : ℝ × Space) (hq : q ∈ slab S) : Tendsto (fun n => Dn n q) atTop (𝓝 (J q)) := by
    simpa only [J,dif_pos hq] using hK ⟨q,hq⟩
  have hdu : TendstoUniformlyOn Dn J atTop (slab S) := huc.tendstoUniformlyOn_of_tendsto hJ
  have hcontJ : ContinuousOn J (slab S) :=
    hdu.continuousOn (Eventually.frequently (Eventually.of_forall hderiv))
  have hder (t : ℝ) (ht : t ∈ Set.Icc 0 S) (x : Space) : HasFDerivAt (e t) (J (t,x)) x := by
    refine hasFDerivAt_of_tendstoUniformly
      (f := fun n => E n t) (f' := fun n x => Dn n (t,x))
      (l := atTop) (g := e t) (g' := fun y => J (t,y)) ?_ ?_ ?_ x
    · apply Metric.tendstoUniformly_iff.mpr
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hdu ε hε] with n hn x
      exact hn (t,x) ht
    · intro n y
      exact (hdiff n t ht y).hasFDerivAt
    · intro y
      exact hvalue.tendsto_at (x := (t,y)) ht
  have hdf (t : ℝ) (ht : t ∈ Set.Icc 0 S) (x : Space) : fderiv ℝ (e t) x=J (t,x) := (hder t ht x).fderiv
  have hjoint : ContinuousOn (fun q : ℝ × Space => fderiv ℝ (e q.1) q.2) (slab S) :=
    hcontJ.congr (fun q hq => hdf q.1 hq q.2)
  refine ⟨?_,hjoint,?_,?_⟩
  · intro t ht
    apply contDiff_one_iff_fderiv.mpr
    refine ⟨fun x => (hder t ht x).differentiableAt,?_⟩
    exact hjoint.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ht)
  · exact hdu.congr_right (fun q hq => (hdf q.1 hq q.2).symm)
  · intro t ht x
    have hn := (hJ (t,x) ht).norm
    have hb : ‖J (t,x)‖ ≤ C := le_of_tendsto hn (Eventually.of_forall (fun n => hbound n t ht x))
    simpa [hdf t ht x] using hb

theorem flow_transport_limit (S : ℝ) (f₀ : Phase → ℝ) (hc : Continuous f₀)
    (a : ℕ → Phase → ℝ) (fn : ℕ → Distribution) (g : Distribution)
    (Y : ℕ → ℝ → Phase → Phase) (y : ℝ → Phase → Phase)
    (ha : ∀ K : Set Phase, IsCompact K → ∃ N : ℕ,
      ∀ n, N ≤ n → ∀ z ∈ K, a n z = f₀ z)
    (htransport : ∀ n t, t ∈ Set.Icc 0 S → ∀ z, fn n t z = a n (Y n t z))
    (hlabels : ∀ t ∈ Set.Icc 0 S, ∀ z, Tendsto (fun n => Y n t z) atTop (𝓝 (y t z)))
    (hfn : ∀ t ∈ Set.Icc 0 S, ∀ z, Tendsto (fun n => fn n t z) atTop (𝓝 (g t z))) :
    ∀ t ∈ Set.Icc 0 S, ∀ z, g t z = f₀ (y t z) := by
  intro t ht z
  have hl := hlabels t ht z
  let K := insert (y t z) (Set.range (fun n => Y n t z))
  obtain ⟨N,hN⟩ := ha K hl.isCompact_insert_range
  have he : (fun n => fn n t z) =ᶠ[atTop] (fun n => f₀ (Y n t z)) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [htransport n t ht z]
    exact hN n hn _ (Set.mem_insert_of_mem _ ⟨n,rfl⟩)
  exact tendsto_nhds_unique (hfn t ht z) ((hc.continuousAt.tendsto.comp hl).congr' he.symm)

end HFM.Revised
