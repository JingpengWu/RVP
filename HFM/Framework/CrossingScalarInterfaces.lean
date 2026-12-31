import HFM.Framework.Remaining
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic
import HFM.Framework.Remaining
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
noncomputable section
namespace HFM.Evolution.CrossingScalar
theorem last_crossing (e : ℝ → ℝ) (a b c : ℝ)
    (hab : a ≤ b) (he : ContinuousOn e (Set.Icc a b))
    (ha : e a ≤ c) (hb : c < e b) :
    ∃ s : ℝ, s ∈ Set.Ico a b ∧ e s = c ∧
      ∀ t ∈ Set.Icc s b, c ≤ e t := by
  let K := Set.Icc a b ∩ e ⁻¹' {c}
  have hKc : IsCompact K := by
    exact isCompact_Icc.of_isClosed_subset
      (he.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) Set.inter_subset_left
  have hKn : K.Nonempty := by
    obtain ⟨x, hx, heq⟩ := intermediate_value_Icc hab he ⟨ha, hb.le⟩
    exact ⟨x, hx, heq⟩
  obtain ⟨s, hs, hmax⟩ := hKc.exists_isGreatest hKn
  have hes : e s = c := hs.2
  have hsb : s < b := lt_of_le_of_ne hs.1.2 (by intro heq; subst s; linarith)
  refine ⟨s, ⟨hs.1.1, hsb⟩, hes, ?_⟩
  intro t ht
  by_contra hlt
  have het : e t < c := lt_of_not_ge hlt
  have hcont : ContinuousOn e (Set.Icc t b) := he.mono (by intro u hu; exact ⟨le_trans hs.1.1 (le_trans ht.1 hu.1), hu.2⟩)
  obtain ⟨v, hv, hev⟩ := intermediate_value_Icc ht.2 hcont ⟨het.le, hb.le⟩
  have hvK : v ∈ K := ⟨⟨le_trans hs.1.1 (le_trans ht.1 hv.1), hv.2⟩, hev⟩
  have hvs := hmax hvK
  have hst : s < t := lt_of_le_of_ne ht.1 (by intro heq; subst t; linarith)
  linarith [hv.1]

end HFM.Evolution.CrossingScalar
#print axioms HFM.Evolution.CrossingScalar.last_crossing

noncomputable section
open scoped ENNReal
namespace HFM.Evolution.CrossingScalar
/-- Scalar increments on the actual half-open lifespan. The same compact-time
Lipschitz constant works for every label; no label maximum is assumed. -/
structure CompactLipschitzFamily {ι : Type*} (a : ι → ℝ → ℝ) (T : ℝ) : Prop where
  time_pos : 0 < T
  initial : ∀ z, a z 0 = 0
  nonneg : ∀ z, ∀ t ∈ Set.Ico (0 : ℝ) T, 0 ≤ a z t
  uniform_lipschitz : ∀ H : ℝ, 0 ≤ H → H < T →
    ∃ K : NNReal, ∀ z, LipschitzOnWith K (a z) (Set.Icc (0 : ℝ) H)

/-- Only used on the lifespan, after proving the range nonempty and bounded. -/
def instantaneous {ι : Type*} (a : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup (Set.range (fun z => a z t))

/-- Closed running interval includes the initial time. -/
def running {ι : Type*} (a : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) t, ∃ z, v = a z s}

/-- Extended running supremum, matching the order of the physical definitions. -/
def extendedRunning {ι : Type*} (a : ι → ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ⨆ z : ι, ⨆ s : Set.Icc (0 : ℝ) t, ENNReal.ofReal (a z s)

theorem compact_supremum_control {ι : Type*} [Nonempty ι]
    (a : ι → ℝ → ℝ) (T : ℝ) (ha : CompactLipschitzFamily a T)
    (H : ℝ) (hH : 0 ≤ H) (hHT : H < T) :
    instantaneous a 0 = 0 ∧ running a 0 = 0 ∧
    ∃ K : NNReal,
      LipschitzOnWith K (instantaneous a) (Set.Icc (0 : ℝ) H) ∧
      LipschitzOnWith K (running a) (Set.Icc (0 : ℝ) H) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) H,
        (Set.range (fun z => a z t)).Nonempty ∧
        BddAbove (Set.range (fun z => a z t)) ∧
        ({v : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) t, ∃ z, v = a z s}).Nonempty ∧
        BddAbove {v : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) t, ∃ z, v = a z s} ∧
        0 ≤ instantaneous a t ∧ instantaneous a t ≤ running a t ∧
        ENNReal.ofReal (instantaneous a t) = (⨆ z : ι, ENNReal.ofReal (a z t)) ∧
        ENNReal.ofReal (running a t) = extendedRunning a t := by
  classical
  obtain ⟨K, hK⟩ := ha.uniform_lipschitz H hH hHT
  have hb (z : ι) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) H) : a z t ≤ (K : ℝ) * H := by
    have hh := (hK z).dist_le_mul t ht 0 ⟨le_rfl,hH⟩
    rw [ha.initial, Real.dist_eq, sub_zero, Real.dist_eq, sub_zero, abs_of_nonneg ht.1] at hh
    exact (le_abs_self _).trans (hh.trans (mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg))
  have hn (t : ℝ) : (Set.range (fun z => a z t)).Nonempty := Set.range_nonempty _
  have hiB (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) H) : BddAbove (Set.range (fun z => a z t)) := by
    refine ⟨(K : ℝ)*H, ?_⟩
    rintro v ⟨z,rfl⟩
    exact hb z t ht
  have hrn (t : ℝ) (ht : 0 ≤ t) : ({v : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) t, ∃ z, v = a z s}).Nonempty := by
    exact ⟨0,0,⟨le_rfl,ht⟩,Classical.arbitrary ι,(ha.initial _).symm⟩
  have hrB (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) H) : BddAbove {v : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) t, ∃ z, v = a z s} := by
    refine ⟨(K : ℝ)*H, ?_⟩
    rintro v ⟨s,hs,z,rfl⟩
    exact hb z s ⟨hs.1,hs.2.trans ht.2⟩
  have hi_le (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) H) (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) H) :
      instantaneous a x ≤ instantaneous a y + (K : ℝ) * dist x y := by
    apply csSup_le (hn x)
    rintro v ⟨z,rfl⟩
    have hh := (hK z).dist_le_mul x hx y hy
    have hs : a z y ≤ instantaneous a y := le_csSup (hiB y hy) (Set.mem_range_self z)
    rw [Real.dist_eq] at hh
    linarith [le_abs_self (a z x-a z y)]
  have hr_le (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) H) (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) H) :
      running a x ≤ running a y + (K : ℝ) * dist x y := by
    apply csSup_le (hrn x hx.1)
    rintro v ⟨s,hs,z,rfl⟩
    let u := min s y
    have hu : u ∈ Set.Icc (0 : ℝ) H := ⟨le_min hs.1 hy.1, (min_le_right _ _).trans hy.2⟩
    have hsu : s ∈ Set.Icc (0 : ℝ) H := ⟨hs.1,hs.2.trans hx.2⟩
    have hd : dist s u ≤ dist x y := by
      dsimp [u]
      by_cases hh : s ≤ y
      · simp [min_eq_left hh]
      · rw [min_eq_right (le_of_not_ge hh), Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ s-y), Real.dist_eq]
        exact (sub_le_sub_right hs.2 y).trans (le_abs_self _)
    have hh := ((hK z).dist_le_mul s hsu u hu).trans (mul_le_mul_of_nonneg_left hd K.coe_nonneg)
    have hsR : a z u ≤ running a y := le_csSup (hrB y hy) ⟨u,⟨hu.1,min_le_right _ _⟩,z,rfl⟩
    rw [Real.dist_eq] at hh
    linarith [le_abs_self (a z s-a z u)]
  have hiLip : LipschitzOnWith K (instantaneous a) (Set.Icc (0 : ℝ) H) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq, abs_le]
    constructor
    · have hh := hi_le y hy x hx
      rw [dist_comm y x] at hh
      linarith
    · linarith [hi_le x hx y hy]
  have hrLip : LipschitzOnWith K (running a) (Set.Icc (0 : ℝ) H) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq, abs_le]
    constructor
    · have hh := hr_le y hy x hx
      rw [dist_comm y x] at hh
      linarith
    · linarith [hr_le x hx y hy]
  have hi0 : instantaneous a 0 = 0 := by simp [instantaneous,ha.initial]
  have hr0 : running a 0 = 0 := by
    have he : {v : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) 0, ∃ z, v = a z s} = {0} := by
      ext v
      constructor
      · rintro ⟨s,hs,z,rfl⟩
        have hh : s=0 := le_antisymm hs.2 hs.1
        simp [hh,ha.initial]
      · intro hv
        have hv' : v=0 := hv
        subst v
        exact ⟨0,⟨le_rfl,le_rfl⟩,Classical.arbitrary ι,(ha.initial _).symm⟩
    change sSup _ = 0
    rw [he,csSup_singleton]
  have lift_sup (V : Set ℝ) (hV : V.Nonempty) (E : ℝ≥0∞)
      (hE : ∀ v ∈ V, ENNReal.ofReal v ≤ E) : ENNReal.ofReal (sSup V) ≤ E := by
    by_cases he : E = ⊤
    · rw [he]; exact le_top
    · apply (ENNReal.ofReal_le_iff_le_toReal he).mpr
      exact csSup_le hV (fun v hv => (ENNReal.ofReal_le_iff_le_toReal he).mp (hE v hv))
  refine ⟨hi0,hr0,K,hiLip,hrLip,?_⟩
  intro t ht
  have hi_nonneg : 0 ≤ instantaneous a t := by
    exact (ha.nonneg (Classical.arbitrary ι) t ⟨ht.1,ht.2.trans_lt hHT⟩).trans
      (le_csSup (hiB t ht) (Set.mem_range_self _))
  have hiR : instantaneous a t ≤ running a t := by
    apply csSup_le (hn t)
    rintro v ⟨z,rfl⟩
    exact le_csSup (hrB t ht) ⟨t,⟨ht.1,le_rfl⟩,z,rfl⟩
  have hiEmbed : ENNReal.ofReal (instantaneous a t) = ⨆ z : ι, ENNReal.ofReal (a z t) := by
    apply le_antisymm
    · apply lift_sup _ (hn t)
      rintro v ⟨z,rfl⟩
      exact le_iSup (fun z => ENNReal.ofReal (a z t)) z
    · apply iSup_le
      intro z
      exact ENNReal.ofReal_le_ofReal (le_csSup (hiB t ht) (Set.mem_range_self z))
  refine ⟨hn t,hiB t ht,hrn t ht.1,hrB t ht,hi_nonneg,hiR,hiEmbed,?_⟩
  apply le_antisymm
  · apply lift_sup _ (hrn t ht.1)
    rintro v ⟨s,hs,z,rfl⟩
    exact le_iSup_of_le z (le_iSup_of_le ⟨s,hs⟩ le_rfl)
  · apply iSup_le
    intro z
    apply iSup_le
    intro s
    exact ENNReal.ofReal_le_ofReal (le_csSup (hrB t ht) ⟨s,s.2,z,rfl⟩)

theorem running_monotone {ι : Type*} [Nonempty ι]
    (a : ι → ℝ → ℝ) (T : ℝ) (ha : CompactLipschitzFamily a T) :
    MonotoneOn (running a) (Set.Ico (0 : ℝ) T) := by
  intro x hx y hy hxy
  obtain ⟨_,_,K,hKi,hKr,hbounds⟩ := compact_supremum_control a T ha y hy.1 hy.2
  have hxR := (hbounds x ⟨hx.1,hxy⟩).2.2.1
  have hyB := (hbounds y ⟨hy.1,le_rfl⟩).2.2.2.1
  apply csSup_le hxR
  rintro v ⟨s,hs,z,rfl⟩
  exact le_csSup hyB ⟨s,⟨hs.1,hs.2.trans hxy⟩,z,rfl⟩
theorem extendedRunning_positive_part {ι : Type*}
    (e : ι → ℝ → ℝ) (S : ℝ) :
    extendedRunning (fun z t => max (e z t) 0) S =
      (⨆ z : ι, ⨆ t : Set.Icc (0 : ℝ) S, ENNReal.ofReal (e z t)) := by
  simp [extendedRunning, ENNReal.ofReal_max]
end HFM.Evolution.CrossingScalar
#print axioms HFM.Evolution.CrossingScalar.compact_supremum_control
#print axioms HFM.Evolution.CrossingScalar.running_monotone
#print axioms HFM.Evolution.CrossingScalar.extendedRunning_positive_part

namespace HFM.Evolution.CrossingScalar
theorem first_hit {ι : Type*} [Nonempty ι]
    (a : ι → ℝ → ℝ) (T : ℝ) (ha : CompactLipschitzFamily a T)
    (hu : (⨆ S : Set.Ico (0 : ℝ) T, extendedRunning a S) = ⊤)
    (q : ℝ) (hq : 0 < q) :
    ∃ h : ℝ, h ∈ Set.Ioo (0 : ℝ) T ∧
      running a h = q ∧ instantaneous a h = q ∧
      (∀ s ∈ Set.Ico (0 : ℝ) h, running a s < q) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) h, running a s ≤ q) ∧
      (∀ c : ℝ, c < q → ∃ z : ι, c < a z h) := by
  have hex : ∃ H : Set.Ico (0 : ℝ) T, ENNReal.ofReal q < extendedRunning a H := by
    by_contra! hn
    have hh := iSup_le hn
    rw [hu] at hh
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hh)
  obtain ⟨H,hHq⟩ := hex
  obtain ⟨hi0,hr0,K,hLi,hLr,hcontrol⟩ :=
    compact_supremum_control a T ha H H.property.1 H.property.2
  have hcont : ContinuousOn (running a) (Set.Icc (0 : ℝ) H) := hLr.continuousOn
  have hqH : q < running a H := by
    rw [← (hcontrol H ⟨H.property.1,le_rfl⟩).2.2.2.2.2.2.2] at hHq
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hq.le).mp hHq
  have hhit : ∃ s ∈ Set.Icc (0 : ℝ) H, running a s = q := by
    exact intermediate_value_Icc H.property.1 hcont ⟨by rw [hr0]; exact hq.le,hqH.le⟩
  let F : Set ℝ := Set.Icc (0 : ℝ) H ∩ (running a) ⁻¹' {q}
  have hFc : IsCompact F := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) Set.inter_subset_left
  have hFn : F.Nonempty := by
    obtain ⟨s,hs,he⟩ := hhit
    exact ⟨s,hs,he⟩
  obtain ⟨h,hh,hmin⟩ := hFc.exists_isMinOn hFn continuousOn_id
  have hhI : h ∈ Set.Icc (0 : ℝ) H := hh.1
  have hhq : running a h = q := hh.2
  have hhpos : 0 < h := by
    by_contra! hn
    have hz : h=0 := le_antisymm hn hhI.1
    rw [hz,hr0] at hhq
    linarith
  have hhT : h < T := hhI.2.trans_lt H.property.2
  have hmono := running_monotone a T ha
  have hle (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) h) : running a s ≤ q := by
    rw [← hhq]
    exact hmono ⟨hs.1,hs.2.trans_lt hhT⟩ ⟨hhI.1,hhT⟩ hs.2
  have hbefore (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) h) : running a s < q := by
    refine lt_of_le_of_ne (hle s ⟨hs.1,hs.2.le⟩) ?_
    intro he
    have hsh : h ≤ s := hmin ⟨⟨hs.1,hs.2.le.trans hhI.2⟩,he⟩
    exact (not_le_of_gt hs.2) hsh
  have hicont : ContinuousOn (instantaneous a) (Set.Icc (0 : ℝ) h) :=
    hLi.continuousOn.mono (Set.Icc_subset_Icc_right hhI.2)
  obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,le_rfl,hhpos.le⟩ hicont
  have hmH : m ∈ Set.Icc (0 : ℝ) H := ⟨hm.1,hm.2.trans hhI.2⟩
  have hrmax : running a h ≤ instantaneous a m := by
    apply csSup_le (hcontrol h hhI).2.2.1
    rintro v ⟨s,hs,z,rfl⟩
    exact (le_csSup (hcontrol s ⟨hs.1,hs.2.trans hhI.2⟩).2.1
      (Set.mem_range_self z)).trans (hmax hs)
  have hmval : instantaneous a m = q := le_antisymm
    (((hcontrol m hmH).2.2.2.2.2.1).trans (hle m hm)) (by rw [← hhq]; exact hrmax)
  have hmh : m=h := by
    by_contra hn
    have hml : m<h := lt_of_le_of_ne hm.2 hn
    have hh' := (hcontrol m hmH).2.2.2.2.2.1
    rw [hmval] at hh'
    exact (not_le_of_gt (hbefore m ⟨hm.1,hml⟩)) hh'
  have hiq : instantaneous a h = q := by simpa only [hmh] using hmval
  refine ⟨h,⟨hhpos,hhT⟩,hhq,hiq,hbefore,hle,?_⟩
  intro c hc
  have hh' : c < instantaneous a h := by rwa [hiq]
  obtain ⟨v,⟨z,rfl⟩,hz⟩ := (lt_csSup_iff (hcontrol h hhI).2.1
    (hcontrol h hhI).1).mp hh'
  exact ⟨z,hz⟩

end HFM.Evolution.CrossingScalar
#print axioms HFM.Evolution.CrossingScalar.first_hit
