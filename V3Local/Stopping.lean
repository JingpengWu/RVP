import V3Local.Main

/-!
# The first crossing on page 48

We use the strict time cutoff in v3. This file proves existence of the
first hit, the strict history test, and measurability of the extended
hitting time, with value infinity for every other label. Adapted from
HFM.Revised.NonrelativisticMomentum, with strict endpoint control.
-/
noncomputable section
open MeasureTheory Set Filter
open HFM.Evolution HFM.Evolution.Remaining HFM.Evolution.Remaining.NRAssembly.Active64
open scoped ENNReal Topology
namespace HFM.Revised.V3Local.Exterior
set_option maxHeartbeats 1800000
open Classical

theorem first_hit (e : ℝ → ℝ) (H : ℝ) (hH : 0 ≤ H)
    (he : ContinuousOn e (Set.Icc (0:ℝ) H)) (hzero : e 0 = 0) (hlarge : 1 < e H) :
    ∃ σ : ℝ, σ ∈ Set.Ioo (0:ℝ) H ∧ e σ = 1 ∧
      ∀ t ∈ Set.Ico (0:ℝ) σ, e t < 1 := by
  let K := Set.Icc (0:ℝ) H ∩ e ⁻¹' {(1:ℝ)}
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset
    (he.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) Set.inter_subset_left
  have hKn : K.Nonempty := by
    obtain ⟨σ,hσ,heq⟩ := intermediate_value_Icc hH he
      (show (1:ℝ) ∈ Set.Icc (e 0) (e H) by rw [hzero]; exact ⟨by norm_num,hlarge.le⟩)
    exact ⟨σ,hσ,heq⟩
  obtain ⟨σ,hσ,hmin⟩ := hK.exists_isLeast hKn
  have hpos : 0 < σ := by
    by_contra! hh
    have hz : σ = 0 := le_antisymm hh hσ.1.1
    have hv : e σ = 1 := hσ.2
    rw [hz,hzero] at hv
    norm_num at hv
  have hlt : σ < H := by
    refine lt_of_le_of_ne hσ.1.2 ?_
    intro heq
    have hh : e σ = 1 := hσ.2
    exact (ne_of_gt hlarge) (heq ▸ hh)
  refine ⟨σ,⟨hpos,hlt⟩,hσ.2,?_⟩
  intro t ht
  by_contra! hh
  have hc : ContinuousOn e (Set.Icc (0:ℝ) t) := he.mono
    (Set.Icc_subset_Icc_right (ht.2.le.trans hσ.1.2))
  obtain ⟨u,hu,heq⟩ := intermediate_value_Icc ht.1 hc
    (show (1:ℝ) ∈ Set.Icc (e 0) (e t) by rw [hzero]; exact ⟨by norm_num,hh⟩)
  have humin : σ ≤ u := hmin ⟨⟨hu.1,hu.2.trans (ht.2.le.trans hσ.1.2)⟩,heq⟩
  exact not_le.mpr ht.2 (humin.trans hu.2)

variable {T : ℝ} {g : Phase → ℝ} {f : Distribution}

def stopped (Z : Characteristics .nonrelativistic T g f) (S R t : ℝ) : Set Phase :=
  exteriorActive_revised Z S R ∩ {z : Phase | historyEN_revised Z t z < 1}

theorem stopped_measurable {T f₀ f}
    (Z : Characteristics .nonrelativistic T f₀ f) (S R t : ℝ) (hS : 0 ≤ S) (hST : S < T)
    (ht : t ∈ Set.Icc (0:ℝ) S) : MeasurableSet (stopped Z S R t) := by
  have hh := (history_joint_measurable_revised Z S hST).comp
    (measurable_const.prodMk measurable_id : Measurable (fun z : Phase => ((⟨t,ht⟩ : Set.Icc (0:ℝ) S),z)))
  change Measurable (fun z : Phase => historyEN_revised Z t z) at hh
  exact (exteriorActive_measurable_revised Z S R hS hST).inter (measurableSet_lt hh measurable_const)


theorem history_lt (Z : Characteristics .nonrelativistic T g f) (t : ℝ) (ht : t ∈ times T)
    (z : Phase) :
    historyEN_revised Z t z < 1 ↔ ∀ s ∈ Icc 0 t, ‖(Z.flow s z).2-z.2‖ < 1 := by
  let e (s : ℝ) := ‖(Z.flow s z).2-z.2‖
  have hc : ContinuousOn e (Icc 0 t) := by
    apply ContinuousOn.norm
    apply ContinuousOn.sub _ continuousOn_const
    intro u hu
    exact ((Z.momentum u ⟨hu.1,hu.2.trans_lt ht.2⟩ z).mono
      (fun v (hv : v ∈ Set.Icc (0:ℝ) t) => hv.1)).continuousWithinAt
  constructor
  · intro hh s hs
    by_cases htpos : 0 < t
    · have hθ : s/t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hs.1 htpos.le,(div_le_one htpos).2 hs.2⟩
      have hv : ENNReal.ofReal (e (s/t*t)) ≤ historyEN_revised Z t z :=
        le_iSup (fun θ : Icc (0:ℝ) 1 => ENNReal.ofReal (e (θ*t))) ⟨s/t,hθ⟩
      rw [div_mul_cancel₀ _ htpos.ne'] at hv
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1)).mp (by simpa only [ENNReal.ofReal_one] using hv.trans_lt hh)
    · have hs0 : s = 0 := le_antisymm (hs.2.trans (not_lt.mp htpos)) hs.1
      simp [hs0,Z.initial]
  · intro hh
    obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.1) hc
    have hv : historyEN_revised Z t z ≤ ENNReal.ofReal (e s) := by
      apply iSup_le
      intro θ
      apply ENNReal.ofReal_le_ofReal
      exact hmax (show θ.val*t ∈ Icc (0:ℝ) t from
        ⟨mul_nonneg θ.2.1 ht.1,mul_le_of_le_one_left ht.1 θ.2.2⟩)
    apply hv.trans_lt
    simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1)).mpr (show e s < 1 from hh s hs)

theorem first_time (Z : Characteristics .nonrelativistic T g f) (S R : ℝ) (hST : S < T)
    (z : Phase) (hz : z ∈ exteriorActive_revised Z S R) :
    ∃ σ : ℝ, σ ∈ Ioo 0 S ∧ ‖(Z.flow σ z).2 - z.2‖ = 1 ∧
      ∀ t ∈ Ico 0 σ, ‖(Z.flow t z).2 - z.2‖ < 1 := by
  have hex : ∃ t ∈ Icc (0:ℝ) S, 1 < ‖(Z.flow t z).2-z.2‖ := by
    rcases hz.1 with hh | ⟨_,hh⟩
    · exact False.elim (not_le_of_gt hz.2 hh)
    · exact hh
  obtain ⟨t,ht,hlarge⟩ := hex
  have hc : ContinuousOn (fun u => ‖(Z.flow u z).2-z.2‖) (Icc (0:ℝ) t) := by
    apply ContinuousOn.norm
    apply ContinuousOn.sub _ continuousOn_const
    intro u hu
    exact ((Z.momentum u ⟨hu.1,hu.2.trans_lt (ht.2.trans_lt hST)⟩ z).mono
      (fun v (hv : v ∈ Icc (0:ℝ) t) => hv.1)).continuousWithinAt
  obtain ⟨σ,hσ,hval,hhist⟩ := first_hit _ t ht.1 hc (by simp [Z.initial]) hlarge
  exact ⟨σ,⟨hσ.1,hσ.2.trans_le ht.2⟩,hval,hhist⟩

def hit (Z : Characteristics .nonrelativistic T g f) (S R : ℝ) (hST : S < T)
    (z : Phase) : ℝ≥0∞ :=
  if hz : z ∈ exteriorActive_revised Z S R then
    ENNReal.ofReal (first_time Z S R hST z hz).choose else ⊤

theorem before (Z : Characteristics .nonrelativistic T g f) (S R : ℝ) (hST : S < T)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) S) (z : Phase) (hz : z ∈ exteriorActive_revised Z S R) :
    historyEN_revised Z t z < 1 ↔ ENNReal.ofReal t < hit Z S R hST z := by
  let s := (first_time Z S R hST z hz).choose
  obtain ⟨hs,hval,hprev⟩ := (first_time Z S R hST z hz).choose_spec
  rw [history_lt Z t ⟨ht.1,ht.2.trans_lt hST⟩,hit,dif_pos hz,
    ENNReal.ofReal_lt_ofReal_iff hs.1]
  constructor
  · intro ha
    exact lt_of_not_ge fun h => (ne_of_lt (ha s ⟨hs.1.le,h⟩)) hval
  · intro hh r hr
    exact hprev r ⟨hr.1,hr.2.trans_lt hh⟩

theorem stopped_eq (Z : Characteristics .nonrelativistic T g f) (S R : ℝ) (hST : S < T)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) S) :
    stopped Z S R t = exteriorActive_revised Z S R ∩ {z : Phase | ENNReal.ofReal t < hit Z S R hST z} := by
  ext z
  exact and_congr_right (fun hz => before Z S R hST t ht z hz)

theorem hit_measurable (Z : Characteristics .nonrelativistic T g f) (S R : ℝ)
    (hS : 0 ≤ S) (hST : S < T) : Measurable (hit Z S R hST) := by
  have hE := exteriorActive_measurable_revised Z S R hS hST
  apply measurable_of_Ioi
  intro y
  by_cases hy : y = ⊤
  · simp [hy]
  let t := min y.toReal S
  have ht : t ∈ Icc (0:ℝ) S := ⟨le_min ENNReal.toReal_nonneg hS,min_le_right _ _⟩
  have he : hit Z S R hST ⁻¹' Ioi y = (exteriorActive_revised Z S R)ᶜ ∪ stopped Z S R t := by
    rw [stopped_eq Z S R hST t ht]
    ext z
    by_cases hz : z ∈ exteriorActive_revised Z S R
    · have hs := (first_time Z S R hST z hz).choose_spec.1
      simp only [Set.mem_preimage,mem_Ioi,Set.mem_union,mem_compl_iff,hz,not_true_eq_false,
        false_or,mem_inter_iff,true_and,mem_ofPred_eq,hit]
      by_cases hys : y.toReal ≤ S
      · rw [show t = y.toReal from min_eq_left hys,ENNReal.ofReal_toReal hy]
      · rw [show t = S from min_eq_right (not_le.mp hys).le]
        have hh := ENNReal.ofReal_le_ofReal (hs.2.le.trans (not_le.mp hys).le)
        rw [ENNReal.ofReal_toReal hy] at hh
        exact iff_of_false (not_lt.mpr hh) (not_lt.mpr (ENNReal.ofReal_le_ofReal hs.2.le))
    · simp [hit,hz,lt_top_iff_ne_top.mpr hy]
  rw [he]
  exact hE.compl.union (stopped_measurable Z S R t hS hST ht)

#print axioms hit_measurable
end HFM.Revised.V3Local.Exterior
