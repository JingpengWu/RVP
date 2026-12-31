import HFM.Revised.Numbered

/-!
# arXiv:2611.01004v3, page 36, equation (4.39)

Pass from the admissible initial-energy cutoffs to the full selected
population in (4.27), (4.28), (4.33). Both factors of the potential
correction and both phase factors of the interaction increase. The electric
field in force and work remains the full field. All bounds below are
uniform in the family with fixed exponents, horizon and initial value bound.
-/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace ArXivV3.Moment
open HFM HFM.Evolution HFM.Evolution.Remaining HFM.Revised
open HFM.Revised.Numbered.Family HFM.RevisedReplay HFM.MinimalKernelPort
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

/-- A monotone sequence with its specified limit. -/
structure Rises (u : ℕ → ℝ≥0∞) (a : ℝ≥0∞) : Prop where
  mono : Monotone u
  eq : a = ⨆ i, u i

namespace Rises
variable {u v : ℕ → ℝ≥0∞} {a b : ℝ≥0∞}

theorem le (h : Rises u a) (n : ℕ) : u n ≤ a := h.eq.symm ▸ le_iSup u n
theorem bounded (h : Rises u a) (hb : ∀ n, u n ≤ b) : a ≤ b :=
  h.eq.le.trans (iSup_le hb)

theorem const (a : ℝ≥0∞) : Rises (fun _ => a) a :=
  ⟨monotone_const,iSup_const.symm⟩

theorem add (h : Rises u a) (k : Rises v b) :
    Rises (fun n => u n + v n) (a+b) := by
  refine ⟨fun _ _ hij => add_le_add (h.mono hij) (k.mono hij),?_⟩
  rw [h.eq,k.eq,ENNReal.iSup_add_iSup_of_monotone h.mono k.mono]

theorem mul (h : Rises u a) (k : Rises v b) :
    Rises (fun n => u n * v n) (a*b) := by
  refine ⟨fun _ _ hij => mul_le_mul' (h.mono hij) (k.mono hij),le_antisymm ?_ ?_⟩
  · rw [h.eq,k.eq,ENNReal.iSup_mul]
    apply iSup_le
    intro i
    rw [ENNReal.mul_iSup]
    exact iSup_le fun j => le_iSup_of_le (max i j)
      (mul_le_mul' (h.mono (le_max_left i j)) (k.mono (le_max_right i j)))
  · exact iSup_le fun n => mul_le_mul' (h.le n) (k.le n)

theorem integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : ℕ → α → ℝ≥0∞) (G : α → ℝ≥0∞)
    (hm : ∀ n, AEMeasurable (g n) μ)
    (h : ∀ x, Rises (fun n => g n x) (G x)) :
    Rises (fun n => ∫⁻ x, g n x ∂μ) (∫⁻ x, G x ∂μ) := by
  refine ⟨fun _ _ hij => lintegral_mono (fun x => (h x).mono hij),?_⟩
  exact (lintegral_congr (fun x => (h x).eq)).trans
    (lintegral_iSup' hm (Eventually.of_forall fun x => (h x).mono))

theorem cutoff (r K : ℝ) (a : ℝ≥0∞) :
    Rises (fun n : ℕ => if r ≤ K+n then a else 0) a := by
  constructor
  · intro i j hij
    have he : K + (i:ℝ) ≤ K+j := by exact_mod_cast add_le_add_right (Nat.cast_le.mpr hij) _
    by_cases hi : r ≤ K+i
    · simp only [if_pos hi,if_pos (hi.trans he),le_refl]
    · simp [hi]
  · obtain ⟨n,hn⟩ := exists_nat_gt (r-K)
    apply le_antisymm
    · exact le_iSup_of_le n (by rw [if_pos (by linarith : r ≤ K+n)])
    · apply iSup_le
      intro n
      split <;> simp

end Rises

variable {W : Exponents} {T B : ℝ} (d : Sample W T B) (K t : ℝ)
private def q (z : Phase) := gamma ((d.flow.flow t).symm z).2

private theorem trunc_eq (N : ℝ) (z : Phase) :
    truncated d.flow N t z = if q d t z ≤ N then selected d.flow t z else 0 := by
  let u := (d.flow.flow t).symm z
  let A := selectedLabels d.flow
  let B : Set Phase := {v | gamma v.2 ≤ N}
  change (A ∩ B).indicator d.initial u = if q d t z ≤ N then A.indicator d.initial u else 0
  by_cases h : q d t z ≤ N
  · rw [if_pos h]
    by_cases ha : u ∈ A
    · rw [Set.indicator_of_mem (show u ∈ A ∩ B from ⟨ha,h⟩),Set.indicator_of_mem ha]
    · rw [Set.indicator_of_notMem (show u ∉ A ∩ B from fun hm => ha hm.1),
        Set.indicator_of_notMem ha]
  · rw [if_neg h,Set.indicator_of_notMem (show u ∉ A ∩ B from fun hm => h hm.2)]

private theorem tm (N : ℝ) : Measurable (truncated d.flow N t) := by
  have hm : Measurable gamma := by unfold gamma bracket; fun_prop
  exact (d.data.1.continuous.measurable.indicator
    ((Complete51.selected_labels_measurable d.flow).inter
      (measurableSet_le (hm.comp measurable_snd) measurable_const))).comp
    (d.flow.flow t).symm.measurable

private theorem one_label (z : Phase) (v : ℝ) :
    Rises (fun n : ℕ => ENNReal.ofReal (v * truncated d.flow (K+n) t z))
      (ENNReal.ofReal (v * selected d.flow t z)) := by
  simp_rw [trunc_eq, mul_ite, mul_zero, apply_ite ENNReal.ofReal, ENNReal.ofReal_zero]
  exact Rises.cutoff (q d t z) K _

private theorem two_labels (z w : Phase) (v : ℝ) :
    Rises (fun n : ℕ => ENNReal.ofReal
      (v * truncated d.flow (K+n) t z * truncated d.flow (K+n) t w))
      (ENNReal.ofReal (v * selected d.flow t z * selected d.flow t w)) := by
  let a := ENNReal.ofReal (v * selected d.flow t z * selected d.flow t w)
  have he (n : ℕ) :
      ENNReal.ofReal (v * truncated d.flow (K+n) t z * truncated d.flow (K+n) t w) =
      if max (q d t z) (q d t w) ≤ K+n then a else 0 := by
    simp only [trunc_eq,max_le_iff]
    by_cases hz : q d t z ≤ K+n <;> by_cases hw : q d t w ≤ K+n <;> simp [hz,hw,a]
  simp_rw [he]
  exact Rises.cutoff _ _ _

private theorem linear (v : Phase → ℝ) (hm : Measurable v) :
    Rises (fun n : ℕ => ∫⁻ z, ENNReal.ofReal (v z * truncated d.flow (K+n) t z))
      (∫⁻ z, ENNReal.ofReal (v z * selected d.flow t z)) :=
  Rises.integral _ _ (fun n => (hm.mul (tm d t (K+n))).ennreal_ofReal.aemeasurable)
    (fun z => one_label d K t z (v z))

private theorem dm (N : ℝ) : Measurable (densityEN (truncated d.flow N) t) := by
  change Measurable (fun x : Space => ∫⁻ p : Space, ENNReal.ofReal (1 * truncated d.flow N t (x,p)))
  simp only [one_mul]
  exact
    (tm d t N).ennreal_ofReal.lintegral_prod_right' (ν := (volume : Measure Space))

private theorem densities (x : Space) :
    Rises (fun n : ℕ => densityEN (truncated d.flow (K+n)) t x) (densityEN (selected d.flow) t x) := by
  unfold densityEN Static.ρ Static.mom Static.nn
  exact Rises.integral _ _ (fun n =>
    (measurable_const.mul ((tm d t (K+n)).comp (measurable_const.prodMk measurable_id))).ennreal_ofReal.aemeasurable)
    (fun p => one_label d K t (x,p) 1)

private theorem km (χ : Cutoff) : Measurable (potentialKernel χ) := by
  have ha : Antitone (potentialKernel χ) := fun _ _ h => lintegral_mono_set (Set.Ioi_subset_Ioi h)
  exact ha.measurable

private theorem pm (χ : Cutoff) (N : ℝ) :
    Measurable (selfPotential χ (truncated d.flow N) t) := by
  have hm : Measurable (fun u : Space × Space =>
      potentialKernel χ ‖u.1-u.2‖ * densityEN (truncated d.flow N) t u.2) :=
    ((km χ).comp (measurable_fst.sub measurable_snd).norm).mul ((dm d t N).comp measurable_snd)
  exact hm.lintegral_prod_right'

private theorem potentials (χ : Cutoff) (x : Space) :
    Rises (fun n : ℕ => selfPotential χ (truncated d.flow (K+n)) t x)
      (selfPotential χ (selected d.flow) t x) := by
  unfold selfPotential
  exact Rises.integral _ _ (fun n =>
    (((km χ).comp (measurable_const.sub measurable_id).norm).mul (dm d t (K+n))).aemeasurable)
    (fun y => (Rises.const _).mul (densities d K t y))

theorem corrected (χ : Cutoff) (s : ℝ) (c : Space) :
    Rises (fun n : ℕ => correctedMoment χ (truncated d.flow (K+n)) s t c)
      (correctedMoment χ (selected d.flow) s t c) := by
  let v := fun z : Phase => phi (gamma z.2) * omega s c z.1
  let w := fun z : Phase => (logWeight (gamma z.2)^2+2*logWeight (gamma z.2))*omega s c z.1
  have hv : Measurable v := by unfold v phi gamma omega bracket logWeight; fun_prop
  have hw : Measurable w := by unfold w gamma omega bracket logWeight; fun_prop
  unfold correctedMoment
  refine (linear d K t v hv).add ((Rises.const _).mul ?_)
  exact Rises.integral _ _ (fun n =>
    (((pm d t χ (K+n)).comp measurable_fst).mul
      (hw.mul (tm d t (K+n))).ennreal_ofReal).aemeasurable)
    (fun z => (potentials d K t χ z.1).mul (one_label d K t z (w z)))

private def kernel (s : ℝ) (c : Space) (z w : Phase) : ℝ :=
  ‖transverse (z.1-w.1) (velocity .relativistic z.2 - velocity .relativistic w.2)‖^2 /
    ‖z.1-w.1‖ * gamma w.2 * psi (gamma z.2) * omega s c z.1

private def ij (g : Distribution) (s t : ℝ) (c : Space) (z w : Phase) : ℝ≥0∞ :=
  if ‖z.1-w.1‖ < 4 then ENNReal.ofReal (kernel s c z w * g t z * g t w) else 0

private theorem ij_m (N s : ℝ) (c : Space) :
    Measurable (Function.uncurry (ij (truncated d.flow N) s t c)) := by
  have hv : Measurable (velocity .relativistic) := by unfold velocity gamma bracket; fun_prop
  have hg : Measurable gamma := by unfold gamma bracket; fun_prop
  have hp : Measurable psi := by unfold psi logWeight; fun_prop
  have hw : Measurable (omega s c) := by unfold omega bracket; fun_prop
  have hr : Measurable (fun u : Phase × Phase => u.1.1 - u.2.1) := measurable_fst.fst.sub measurable_snd.fst
  have htr : Measurable (fun u : Phase × Phase =>
      transverse (u.1.1-u.2.1) (velocity .relativistic u.1.2 - velocity .relativistic u.2.2)) :=
    Packing62.transverse_joint_measurable.comp
      (hr.prodMk ((hv.comp measurable_fst.snd).sub (hv.comp measurable_snd.snd)))
  have hk : Measurable (fun u : Phase × Phase => kernel s c u.1 u.2) :=
    ((((htr.norm.pow_const 2).div hr.norm).mul (hg.comp measurable_snd.snd)).mul
      (hp.comp (hg.comp measurable_fst.snd))).mul (hw.comp measurable_fst.fst)
  have hg' := tm d t N
  exact Measurable.ite (measurableSet_lt hr.norm measurable_const)
    ((hk.mul (hg'.comp measurable_fst)).mul (hg'.comp measurable_snd)).ennreal_ofReal measurable_const

theorem interaction_rises (s : ℝ) (c : Space) :
    Rises (fun n : ℕ => interaction (truncated d.flow (K+n)) s 4 t c)
      (interaction (selected d.flow) s 4 t c) := by
  let g := fun (n : ℕ) => ij (truncated d.flow (K+n)) s t c
  let G := ij (selected d.flow) s t c
  have hm (n : ℕ) : Measurable (Function.uncurry (g n)) := ij_m d t _ _ _
  refine Rises.integral (fun n z => ∫⁻ w, g n z w) (fun z => ∫⁻ w, G z w)
    (fun n => (hm n).lintegral_prod_right'.aemeasurable) ?_
  intro z
  refine Rises.integral (fun n => g n z) (G z)
    (fun n => ((hm n).comp (measurable_prodMk_left (x := z))).aemeasurable) ?_
  intro w
  by_cases h : ‖z.1 - w.1‖ < 4
  · simp only [g,G,ij,if_pos h]
    exact two_labels d K t z w _
  · simp only [g,G,ij,if_neg h]
    exact Rises.const 0

private theorem field_m (ht : t ∈ times T) : Measurable (electricField d.solution t) :=
  (d.classical.field_differentiable t ht).continuous.measurable

theorem forces (ht : t ∈ times T) (s : ℝ) (c : Space) :
    Rises (fun n : ℕ => absoluteForce (truncated d.flow (K+n)) d.solution s t c)
      (absoluteForce (selected d.flow) d.solution s t c) := by
  exact linear d K t (fun z => ‖electricField d.solution t z.1‖ * omega s c z.1)
    (((field_m d t ht).comp measurable_fst).norm.mul
      ((show Measurable (omega s c) by unfold omega bracket; fun_prop).comp measurable_fst))

theorem works (ht : t ∈ times T) (s : ℝ) (c : Space) :
    Rises (fun n : ℕ => absoluteWork (truncated d.flow (K+n)) d.solution s t c)
      (absoluteWork (selected d.flow) d.solution s t c) := by
  refine linear d K t (fun z =>
    |inner ℝ (velocity .relativistic z.2) (electricField d.solution t z.1)| *
    logWeight (gamma z.2) * omega s c z.1) ?_
  have hv : Measurable (velocity .relativistic) := by unfold velocity gamma bracket; fun_prop
  have he := field_m d t ht
  have hg : Measurable gamma := by unfold gamma bracket; fun_prop
  have hl : Measurable logWeight := by unfold logWeight; fun_prop
  have hw : Measurable (omega s c) := by unfold omega bracket; fun_prop
  fun_prop

private theorem integrated (S : ℝ) (hS : S ∈ times T) (s : ℝ) (c : Space) :
    Rises (fun n : ℕ => ∫⁻ t in Set.Icc (0:ℝ) S, interaction (truncated d.flow (K+n)) s 4 t c)
      (∫⁻ t in Set.Icc (0:ℝ) S, interaction (selected d.flow) s 4 t c) := by
  refine Rises.integral (fun (n : ℕ) t => interaction (truncated d.flow (K+n)) s 4 t c)
    _ ?_ (fun t => interaction_rises d K t s c)
  intro n
  apply aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
  exact «HFM.Evolution.Prop48Scratch.interaction_truncated_measurable_Icc»
    (revised_to_value_initial W d.initial d.data) d.flow S (K+n) s c hS

private theorem admissible (S : ℝ) (hS : S ∈ times T) :
    ∃ L : ℝ, ∀ n : ℕ, 1 ≤ L+n ∧ energyIncrement d.flow S ≤ ENNReal.ofReal (L+n) := by
  obtain ⟨L,hL,hA⟩ := «HFM.Evolution.Complete51.energy_increment_finite»
    (open_to_value_local W _ _ _ _ d.classical) d.flow S hS
  refine ⟨L,fun n => ?_⟩
  have h : L ≤ L+n := le_add_of_nonneg_right (Nat.cast_nonneg _)
  exact ⟨hL.trans h,hA.trans (ENNReal.ofReal_le_ofReal h)⟩

private theorem exhaust (g : ℝ → ℝ≥0∞) (C : ℝ≥0∞)
    (h : ∀ S ∈ times T, (∫⁻ t in Set.Icc (0:ℝ) S, g t) ≤ C) :
    (∫⁻ t in times T, g t) ≤ C := by
  let J := {q : ℚ | (q:ℝ) ∈ times T}
  let U : J → Set ℝ := fun q => Set.Icc (0:ℝ) q.val
  have hd : Directed (· ⊆ ·) U := by
    intro q r
    rcases le_total (q.val:ℝ) (r.val:ℝ) with hqr|hrq
    · exact ⟨r,Set.Icc_subset_Icc_right hqr,Set.Subset.rfl⟩
    · exact ⟨q,Set.Subset.rfl,Set.Icc_subset_Icc_right hrq⟩
  have he : times T = ⋃ q, U q := by
    ext r
    constructor
    · intro hr
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hr.2
      exact Set.mem_iUnion.mpr ⟨⟨q,hr.1.trans hq.le,hq'⟩,hr.1,hq.le⟩
    · intro hr
      obtain ⟨q,hq⟩ := Set.mem_iUnion.mp hr
      exact ⟨hq.1,hq.2.trans_lt q.2.2⟩
  rw [he,setLIntegral_iUnion_of_directed _ hd]
  exact iSup_le fun q => h _ q.2

/-- Full, untruncated expression on the left side of (4.39). -/
def budget (χ : Cutoff) (s : ℝ) (c : Space) : ℝ≥0∞ :=
  (⨆ t : times T, correctedMoment χ (selected d.flow) s t c) +
    ∫⁻ t in times T, interaction (selected d.flow) s 4 t c +
      absoluteForce (selected d.flow) d.solution s t c +
      absoluteWork (selected d.flow) d.solution s t c

/-- Constants are chosen before the datum, center, and all time endpoints. -/
theorem eq_4_39 (W : Exponents) (T B : ℝ) (χ : Cutoff) (s : ℝ) (hs : 3 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Sample W T B, (⨆ c, budget d χ s c) ≤ ENNReal.ofReal C := by
  obtain ⟨A,hA,h48⟩ := lemma_4_8 W T B χ s hs
  obtain ⟨M,hM,h411⟩ := proposition_4_11 W T B χ s hs
  let a := ENNReal.ofReal A
  let m := ENNReal.ofReal M
  let L := a*(1+2*m)
  let C := m + (L*ENNReal.ofReal T+(1+a)*m)
  have hf : C ≠ ⊤ := by unfold C L a m; finiteness
  refine ⟨C.toReal+1,by positivity,?_⟩
  intro d
  apply iSup_le
  intro c
  have hg (S : ℝ) (hS : S ∈ times T) :
      correctedMoment χ (selected d.flow) s S c ≤ m := by
    obtain ⟨K,hK⟩ := admissible d S hS
    apply (corrected d K S χ s c).bounded
    intro n
    have h := h411 d S hS (K+n) (hK n).1 (hK n).2 c
    have hb := le_iSup (fun t : Set.Icc (0:ℝ) S =>
      correctedMoment χ (truncated d.flow (K+n)) s t c) ⟨S,hS.1,le_rfl⟩
    exact hb.trans ((le_add_of_nonneg_right bot_le).trans h)
  let I := fun t => interaction (selected d.flow) s 4 t c
  let V := fun t => absoluteForce (selected d.flow) d.solution s t c
  let R := fun t => absoluteWork (selected d.flow) d.solution s t c
  have hi : (∫⁻ t in times T, I t) ≤ m := by
    apply exhaust
    intro S hS
    obtain ⟨K,hK⟩ := admissible d S hS
    apply (integrated d K S hS s c).bounded
    intro n
    exact (le_add_of_nonneg_left bot_le).trans (h411 d S hS (K+n) (hK n).1 (hK n).2 c)
  have hvr (t : ℝ) (ht : t ∈ times T) : V t + R t ≤ a * ((1+2*m)+I t) := by
    obtain ⟨K,hK⟩ := admissible d t ht
    apply ((forces d K t ht s c).add (works d K t ht s c)).bounded
    intro n
    let g := truncated d.flow (K+n)
    let Y := logMoment g s t c
    let J := interaction g s 4 t c
    have hY : Y ≤ m :=
      (show Y ≤ correctedMoment χ g s t c from le_add_of_nonneg_right bot_le).trans
        (((corrected d K t χ s c).le n).trans (hg t ht))
    have hJ : J ≤ I t := (interaction_rises d K t s c).le n
    have hb := (h48 d t ht (K+n) (hK n).1 (hK n).2 t ⟨ht.1,le_rfl⟩ c).1
    calc
      _ ≤ absoluteForce g d.solution s t c + absoluteWork g d.solution s t c +
          pairQ g s t c + pairC g s t c :=
        (le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le)
      _ ≤ a * (1+Y+(Y*J)^(1/2:ℝ)) := hb
      _ ≤ a * (1+Y+(Y+J)) :=
        mul_le_mul' le_rfl (add_le_add le_rfl (Complete51.sqrt_product_le_sum Y J))
      _ = a * ((1+2*Y)+J) := by ring
      _ ≤ _ := by gcongr
  have htot : budget d χ s c ≤ C := by
    unfold budget C
    refine add_le_add (iSup_le fun t => hg t t.2) ?_
    calc
      (∫⁻ t in times T, I t + V t + R t)
          ≤ ∫⁻ t in times T, L + (1+a)*I t := by
            apply setLIntegral_mono' measurableSet_Ico
            intro t ht
            rw [add_assoc]
            exact (add_le_add le_rfl (hvr t ht)).trans_eq (by unfold L; ring)
      _ = L * ENNReal.ofReal T + (1+a)*(∫⁻ t in times T, I t) := by
            rw [lintegral_add_left measurable_const,lintegral_const_mul' (1+a) I (by unfold a; finiteness),
              lintegral_const,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,
              times,Real.volume_Ico,sub_zero]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul' le_rfl hi)
  exact htot.trans ((ENNReal.ofReal_toReal hf).symm.le.trans
    (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)))

open Lean in
run_cmd do
  let axs ← collectAxioms ``eq_4_39
  for ax in axs do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "eq_4_39: unexpected axiom {ax}"
  logInfo m!"{ ``eq_4_39 } depends on {axs}"
end ArXivV3.Moment
