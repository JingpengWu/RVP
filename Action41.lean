import Page44

/-!
# The action estimate on page 41 of arXiv:2611.01004v3

This proof uses the local constructions for both systems in Page44.lean.

We use the joint estimate (4.39) and the full exponent in (5.5) for
the transition to the label moments and the uniform force tail.
The main comparison is between the original normalized Proposition 5.5
and ArXivV3.Page41.proposition_5_5. We derive the latter by the pointwise
identity (5.16) for the actual action. The proof goes through (4.20),
(5.8) and (5.15), controls both sources, and integrates using the FTC.
The rest of the argument reuses velocity, work and scalar estimates from
the HFM project. Its organization and portions of the proof follow
HFM/Framework/Estimates.lean:76286–76398, 76564–76615, 80922–80944,
81012–81030 and 82306–82394, HFM/Revised/Numbered/Relativistic.lean,
V3Local/Main.lean, PaperDetails.lean and Page44.lean.

This is a check of one further route to the same theorem. It does not assert
a line-by-line transcript of the manuscript. See Verification.lean for positive
and negative dependency checks, and for exact statement comparisons.
-/

noncomputable section
open MeasureTheory Set Filter HFM HFM.Evolution HFM.Evolution.Remaining
open HFM.Evolution.Complete54 HFM.Revised.Numbered HFM.MinimalKernelPort
open HFM.RevisedReplay ArXivV3.Action ArXivV3.Details
open scoped ENNReal Topology
namespace ArXivV3.Page41
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {T : ℝ} {f₀ : Phase → ℝ} {f : Distribution} {W : Revised.Exponents}

open ArXivV3.Moment HFM.Evolution.Complete51
attribute [local instance] Measure.Subtype.measureSpace

/-- From the *complete* estimate (4.39), recover simultaneous finite-time
bounds for every initial-energy cutoff, with no admissibility restriction.
Use the pointwise monotonicity at cutoff N and restrict the time integral. -/
theorem on_cutoffs (W : Revised.Exponents) (T B : ℝ) (χ : Cutoff) (s : ℝ) (hs : 3 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : Family.Sample W T B, ∀ S ∈ times T, ∀ N : ℝ, ∀ c : Space,
      (∫⁻ t in Icc (0:ℝ) S, absoluteForce (truncated d.flow N) d.solution s t c +
        absoluteWork (truncated d.flow N) d.solution s t c) ≤ ENNReal.ofReal C := by
  obtain ⟨C,hC,h⟩ := eq_4_39 W T B χ s hs
  refine ⟨C,hC.le,?_⟩
  intro d S hS N c
  have hsub : Icc 0 S ⊆ times T := fun t ht => ⟨ht.1,ht.2.trans_lt hS.2⟩
  apply le_trans _ ((le_iSup (budget d χ s) c).trans (h d))
  unfold budget
  apply le_trans _ (le_add_of_nonneg_left bot_le)
  apply le_trans _ (lintegral_mono_set hsub)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht
  have hf := (forces d N t (hsub ht) s c).le 0
  have hw := (works d N t (hsub ht) s c).le 0
  simp only [Nat.cast_zero,add_zero] at hf hw
  exact add_le_add (hf.trans (le_add_of_nonneg_left bot_le)) hw

#print axioms on_cutoffs
end ArXivV3.Page41

end

noncomputable section
open MeasureTheory Set Filter HFM HFM.Evolution HFM.Evolution.Remaining
open HFM.Evolution.Complete54 HFM.Revised.Numbered HFM.MinimalKernelPort
open HFM.RevisedReplay ArXivV3.Action ArXivV3.Details
open scoped ENNReal Topology
namespace ArXivV3.Page41
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {T : ℝ} {f₀ : Phase → ℝ} {f : Distribution} {W : Revised.Exponents}

open ArXivV3.Moment HFM.Evolution.Complete51
attribute [local instance] Measure.Subtype.measureSpace

/- Transfer to initial labels by the actual flow. The change-of-variables
argument from Estimates.lean is applied only to bounds recovered from
(4.39). The initial logarithmic moment is a separate input from Sect. 4. -/
theorem label_force {W : Revised.Exponents} {f₀ T f}
    (h₀ : Revised.InitialData W f₀) (hf : Revised.LocalClassicalOpen W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (χ : Cutoff)
    (s : ℝ) (hs : 3 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : Space,
      (∫⁻ q in selectedLabels Z, ENNReal.ofReal (omega s c q.1*f₀ q) *
        forceIntegral Z q) ≤ ENNReal.ofReal C := by
  have hi := revised_to_value_initial W _ h₀
  have hl := open_to_value_local W _ _ _ _ hf
  obtain ⟨D,hD,hb₀⟩ := h₀.2.2.1
  let d : Family.Sample W T D := ⟨f₀,f,h₀,hD,hb₀,hf,Z⟩
  obtain ⟨B,hB,hbound⟩ := on_cutoffs W T D χ s hs
  refine ⟨(T+2)^s*B,mul_nonneg (Real.rpow_nonneg (by linarith [hf.positive_time]) s) hB,?_⟩
  intro c
  have ha : Measurable (fun q : times T × Phase => ‖electricField f q.1 q.2.1‖) :=
    ((«HFM.Evolution.Remaining.Complete52.middle_joint_field» hl).measurable.comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).norm
  have hb (S : ℝ) (hS : S ∈ times T) (N : ℝ) (_hN : 1 ≤ N)
      (_hAN : energyIncrement Z S ≤ ENNReal.ofReal N) :
      (∫⁻ t in Set.Icc (0 : ℝ) S, ∫⁻ z : Phase,
        ENNReal.ofReal (omega s c z.1*‖electricField f t z.1‖*truncated Z N t z)) ≤
          ENNReal.ofReal B := by
    calc
      _ = ∫⁻ t in Set.Icc (0 : ℝ) S, absoluteForce (truncated Z N) f s t c := by
        apply lintegral_congr
        intro t
        apply lintegral_congr
        intro z
        congr 1
        ring
      _ ≤ ∫⁻ t in Set.Icc (0 : ℝ) S,
          absoluteForce (truncated Z N) f s t c + absoluteWork (truncated Z N) f s t c :=
        lintegral_mono (fun _ => le_add_right le_rfl)
      _ ≤ _ := hbound d S hS N c
  have hh := «HFM.Evolution.Complete51.full_label_occupation_from_truncated_bound» hi hl Z s (by linarith) c
    (fun t z => ‖electricField f t z.1‖) ha (fun _ _ _ => norm_nonneg _) _ hb
  have htime (q : Phase) :
      (∫⁻ τ : times T, ENNReal.ofReal ‖electricField f τ (Z.flow τ q).1‖) =
      forceIntegral Z q :=
    by
      rw [Measure.Subtype.volume_def]
      simpa only [forceIntegral] using
        (lintegral_subtype_comap (μ := (volume : Measure ℝ)) (s := times T) measurableSet_Ico
          (fun u => ENNReal.ofReal ‖electricField f u (Z.flow u q).1‖))
  simp_rw [htime] at hh
  have hbase : 0 ≤ (T+2)^s := Real.rpow_nonneg (by linarith [hf.positive_time]) s
  simpa only [ENNReal.ofReal_mul hbase] using hh

theorem label_work {W : Revised.Exponents} {f₀ T f}
    (h₀ : Revised.InitialData W f₀) (hf : Revised.LocalClassicalOpen W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (χ : Cutoff)
    (s : ℝ) (hs : 3 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : Space,
      (∫⁻ q in selectedLabels Z, ENNReal.ofReal (omega s c q.1*f₀ q) *
        (∫⁻ u in times T, ENNReal.ofReal (logWeight (gamma (Z.flow u q).2) * |inner ℝ (velocity .relativistic (Z.flow u q).2) (electricField f u (Z.flow u q).1)|))) ≤ ENNReal.ofReal C := by
  have hi := revised_to_value_initial W _ h₀
  have hl := open_to_value_local W _ _ _ _ hf
  obtain ⟨D,hD,hb₀⟩ := h₀.2.2.1
  let d : Family.Sample W T D := ⟨f₀,f,h₀,hD,hb₀,hf,Z⟩
  obtain ⟨B,hB,hbound⟩ := on_cutoffs W T D χ s hs
  refine ⟨(T+2)^s*B,mul_nonneg (Real.rpow_nonneg (by linarith [hf.positive_time]) s) hB,?_⟩
  intro c
  let a : ℝ → Phase → ℝ := fun t z => logWeight (gamma z.2) *
    |inner ℝ (velocity .relativistic z.2) (electricField f t z.1)|
  have hfield : Measurable (fun q : times T × Phase => electricField f q.1 q.2.1) :=
    («HFM.Evolution.Remaining.Complete52.middle_joint_field» hl).measurable.comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hgamma : Measurable (fun q : times T × Phase => gamma q.2.2) := by
    unfold gamma bracket; fun_prop
  have hvelocity : Measurable (fun q : times T × Phase => velocity .relativistic q.2.2) :=
    (F04Velocity.contDiff_velocity .relativistic).continuous.measurable.comp
      (measurable_snd.comp measurable_snd)
  have ha0 : Measurable (fun q : times T × Phase =>
      (1 + Real.log (gamma q.2.2)) * ‖inner ℝ (velocity .relativistic q.2.2)
        (electricField f q.1 q.2.1)‖) := by
    convert (((show Measurable (fun _ : times T × Phase => (1 : ℝ)) from measurable_const).add
      hgamma.log).mul (hvelocity.inner (𝕜 := ℝ) hfield).norm) using 1; funext q; simp
  have ha : Measurable (fun q : times T × Phase => a q.1 q.2) := by
    convert ha0 using 1; funext q; simp [a,logWeight,Real.norm_eq_abs]
  have hapos : ∀ t ∈ times T, ∀ z, 0 ≤ a t z := by
    intro t ht z
    apply mul_nonneg _ (abs_nonneg _)
    have hg : 1 ≤ gamma z.2 := by
      unfold gamma bracket
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖z.2‖])
    unfold logWeight
    linarith [Real.log_nonneg hg]
  have hb (S : ℝ) (hS : S ∈ times T) (N : ℝ) (_hN : 1 ≤ N)
      (_hAN : energyIncrement Z S ≤ ENNReal.ofReal N) :
      (∫⁻ t in Set.Icc (0 : ℝ) S, ∫⁻ z : Phase,
        ENNReal.ofReal (omega s c z.1*a t z*truncated Z N t z)) ≤
          ENNReal.ofReal B := by
    calc
      _ = ∫⁻ t in Set.Icc (0 : ℝ) S, absoluteWork (truncated Z N) f s t c := by
        apply lintegral_congr
        intro t
        apply lintegral_congr
        intro z
        congr 1
        dsimp [a]
        ring
      _ ≤ ∫⁻ t in Set.Icc (0 : ℝ) S,
          absoluteForce (truncated Z N) f s t c + absoluteWork (truncated Z N) f s t c :=
        lintegral_mono (fun _ => le_add_left le_rfl)
      _ ≤ _ := hbound d S hS N c
  have hh := «HFM.Evolution.Complete51.full_label_occupation_from_truncated_bound» hi hl Z s (by linarith) c
    a ha hapos _ hb
  have htime (q : Phase) :
      (∫⁻ τ : times T, ENNReal.ofReal (a τ (Z.flow τ q))) =
      ∫⁻ u in times T, ENNReal.ofReal (a u (Z.flow u q)) :=
    by
      rw [Measure.Subtype.volume_def]
      simpa using (lintegral_subtype_comap (μ := (volume : Measure ℝ)) (s := times T) measurableSet_Ico
        (fun u => ENNReal.ofReal (a u (Z.flow u q))))
  simp_rw [htime] at hh
  have hbase : 0 ≤ (T+2)^s := Real.rpow_nonneg (by linarith [hf.positive_time]) s
  simpa only [a,ENNReal.ofReal_mul hbase] using hh

theorem maximal_log {W : Revised.Exponents} {f₀ T f}
    (h₀ : Revised.InitialData W f₀) (hf : Revised.LocalClassicalOpen W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (χ : Cutoff) (s : ℝ) (hs : 3 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : Space,
      (∫⁻ z in selectedLabels Z, ENNReal.ofReal (omega s c z.1*f₀ z) *
        (maximalEnergy Z z * ENNReal.ofReal (logWeight (maximalEnergy Z z).toReal))) ≤
          ENNReal.ofReal C := by
  have hi := revised_to_value_initial W _ h₀
  have hl := open_to_value_local W _ _ _ _ hf
  obtain ⟨B,hB,hinit⟩ := «HFM.Evolution.Complete51.selected_initial_psi_bound» hi hl Z χ s hs
  obtain ⟨D,hD,hwork⟩ := label_work h₀ hf Z χ s hs
  refine ⟨B+2*D,by positivity,fun c => ?_⟩
  let K : Phase → ℝ≥0∞ := fun z => ∫⁻ u in times T, ENNReal.ofReal
    (logWeight (gamma (Z.flow u z).2) *
      |inner ℝ (velocity .relativistic (Z.flow u z).2)
        (electricField f u (Z.flow u z).1)|)
  have hflow := Remaining.Complete52.middle_joint_flow Z
  have hgam : Measurable (fun q : times T × Phase => gamma (Z.flow q.1 q.2).2) := by
    exact (show Continuous gamma by unfold gamma bracket; fun_prop).measurable.comp hflow.snd
  have hvel : Measurable (fun q : times T × Phase => velocity .relativistic (Z.flow q.1 q.2).2) :=
    (F04Velocity.contDiff_velocity .relativistic).continuous.measurable.comp hflow.snd
  have hfield : Measurable (fun q : times T × Phase => electricField f q.1 (Z.flow q.1 q.2).1) :=
    («HFM.Evolution.Remaining.Complete52.middle_joint_field» hl).measurable.comp
      (measurable_fst.prodMk hflow.fst)
  have hjoint : Measurable (fun q : times T × Phase => ENNReal.ofReal
      (logWeight (gamma (Z.flow q.1 q.2).2) *
        |inner ℝ (velocity .relativistic (Z.flow q.1 q.2).2)
          (electricField f q.1 (Z.flow q.1 q.2).1)|)) := by
    simpa only [logWeight,Real.norm_eq_abs,Pi.mul_apply,Pi.add_apply] using
      (((show Measurable (fun _ : times T × Phase => (1 : ℝ)) from measurable_const).add hgam.log).mul (hvel.inner (𝕜 := ℝ) hfield).norm).ennreal_ofReal
  let : IsFiniteMeasure (volume : Measure (times T)) := ⟨by
    rw [Measure.Subtype.volume_univ (show NullMeasurableSet (times T) from
      measurableSet_Ico.nullMeasurableSet)]
    simp [times]⟩
  have hKm : Measurable K := by
    have hm := (hjoint.comp measurable_swap).lintegral_prod_right'
      (ν := (volume : Measure (times T)))
    convert hm using 1
    funext z
    exact (lintegral_subtype_comap measurableSet_Ico _).symm
  have hw : Measurable (fun z : Phase => ENNReal.ofReal (omega s c z.1*f₀ z)) := by
    apply Measurable.ennreal_ofReal
    exact (show Measurable (fun z : Phase => omega s c z.1) by
      unfold omega bracket; fun_prop).mul h₀.1.continuous.measurable
  have hfin : (∫⁻ z in selectedLabels Z, ENNReal.ofReal (omega s c z.1*f₀ z)*K z) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hwork c)
  calc
    _ ≤ (∫⁻ z in selectedLabels Z, ENNReal.ofReal (omega s c z.1*f₀ z) *
        ENNReal.ofReal (psi (gamma z.2))) +
      2 * (∫⁻ z in selectedLabels Z, ENNReal.ofReal (omega s c z.1*f₀ z)*K z) :=
        «HFM.Evolution.Complete51.maximal_log_moment_from_actual_work» hi hl Z s c (hw.mul hKm) hfin
    _ ≤ ENNReal.ofReal B+2*ENNReal.ofReal D :=
      add_le_add (hinit c) (mul_le_mul' le_rfl (hwork c))
    _ = _ := by rw [ENNReal.ofReal_add hB (by positivity),ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
#print axioms label_force
#print axioms label_work
#print axioms maximal_log
end ArXivV3.Page41

end

noncomputable section
open MeasureTheory Set Filter HFM HFM.Evolution HFM.Evolution.Remaining
open HFM.Evolution.Complete54 HFM.Revised.Numbered HFM.MinimalKernelPort
open HFM.RevisedReplay ArXivV3.Action ArXivV3.Details
open scoped ENNReal Topology
namespace ArXivV3.Page41
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {T : ℝ} {f₀ : Phase → ℝ} {f : Distribution} {W : Revised.Exponents}

open ArXivV3.Moment HFM.Evolution.Complete51
attribute [local instance] Measure.Subtype.measureSpace

/-- Page 38, Step 2. Use the sharp spatial envelope for J₂ *exactly*
as printed, so only the range Q ≥ 2 needs a uniform exterior estimate.
For each fixed center use the moments already derived from (4.39). -/
theorem tails {W : Revised.Exponents} {T B : ℝ} (d : Family.Sample W T B)
    (χ : Cutoff) (s : ℝ) (hs : 3 < s) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ Q : ℝ, 1 < Q → ∀ c : Space,
      energyTail d.flow s Q c ≤ ENNReal.ofReal (C / logWeight Q)) ∧
    Tendsto (fun Q : ℝ => ⨆ c : Space, forceTail d.flow s Q c) atTop (nhds 0) := by
  obtain ⟨A,hA,hlog⟩ := maximal_log d.bounded d.classical d.flow χ s hs
  obtain ⟨D,_,hforce⟩ := label_force d.bounded d.classical d.flow χ s hs
  constructor
  · exact ⟨A,hA,energy_tail_from_maximal_log_moment d.flow s A hA
      (selected_labels_measurable d.flow) (Complete51.maximal_energy_measurable d.flow)
      (fun c => by simpa only [mul_assoc] using hlog c)⟩
  have h0 : Tendsto (fun Q => forceTail d.flow s Q 0) atTop (𝓝 0) := by
    apply «HFM.Evolution.Complete51.force_tail_fixed_center_from_moments»
      (revised_to_value_initial W _ d.data) (open_to_value_local W _ _ _ _ d.classical)
      d.flow s 0
    · apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      simpa only [mul_assoc] using hlog 0
    · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hforce 0)
  obtain ⟨M,_,h55,hdecay⟩ := ArXivV3.Lattice.eq_5_5 W T B χ s hs
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨R,hR⟩ := eventually_atTop.1
    (eventually_comap.mp (ENNReal.tendsto_nhds_zero.mp hdecay ε hε))
  let r := max R 0
  let K := ENNReal.ofReal ((r+2)^s)
  have hlim : Tendsto (fun Q => K*forceTail d.flow s Q 0) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h0 (Or.inr (show K ≠ ⊤ from ENNReal.ofReal_ne_top))
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hlim ε hε,eventually_ge_atTop (2:ℝ)] with Q hQ h2
  apply iSup_le
  intro c
  by_cases hc : ‖c‖ ≤ r
  · exact (force_tail_center_comparison d.flow s r (by linarith)
      (le_max_right _ _) d.data.2.1 Q c hc).trans hQ
  · have hRc : R ≤ ‖c‖ := (le_max_left _ _).trans (lt_of_not_ge hc).le
    exact (force_tail_antitone d.flow s h2 c).trans
      ((h55 d c).trans (hR ‖c‖ hRc c rfl))

/-- Use the new tails at Q = P^(1/4) to form the uniform majorant. -/
theorem force_profile {W : Revised.Exponents} {T B : ℝ}
    (d : Family.Sample W T B) (χ : Cutoff) (s : ℝ) (hs : 3 < s) :
    Tendsto (uniformForceProfile d.flow s) atTop (nhds 0) ∧
    (∀ P, 0 ≤ uniformForceProfile d.flow s P) ∧
    (∀ᶠ P : ℝ in atTop, ∀ c : Space,
      forceTail d.flow s (P^(1/4:ℝ)) c ≤ ENNReal.ofReal (uniformForceProfile d.flow s P)) := by
  have hQ := tendsto_rpow_atTop (by norm_num : 0 < (1/4:ℝ))
  have htail := (tails d χ s hs).2.comp hQ
  refine ⟨?_,fun P => ENNReal.toReal_nonneg,?_⟩
  · change Tendsto (fun P : ℝ =>
      (⨆ c : Space, forceTail d.flow s (P^(1/4:ℝ)) c).toReal) atTop (nhds 0)
    exact (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).comp htail
  · have hsmall : ∀ᶠ P : ℝ in atTop,
        (⨆ c : Space, forceTail d.flow s (P^(1/4:ℝ)) c) < 1 :=
      htail.eventually (Iio_mem_nhds (by norm_num : (0:ℝ≥0∞) < 1))
    filter_upwards [hsmall] with P hP c
    have hfin : (⨆ c : Space, forceTail d.flow s (P^(1/4:ℝ)) c) ≠ ⊤ :=
      ne_top_of_lt hP
    change _ ≤ ENNReal.ofReal ((⨆ c : Space, forceTail d.flow s (P^(1/4:ℝ)) c).toReal)
    rw [ENNReal.ofReal_toReal hfin]
    exact le_iSup (fun c : Space => forceTail d.flow s (P^(1/4:ℝ)) c) c

/-- Use L(P) ≤ 4 L(Q). -/
theorem energy_profile {W : Revised.Exponents} {T B : ℝ}
    (d : Family.Sample W T B) (χ : Cutoff) (s : ℝ) (hs : 3 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ℝ, 4 ≤ P → ∀ c : Space,
      energyTail d.flow s (P^(1/4:ℝ)) c ≤ ENNReal.ofReal (C/logWeight P) := by
  obtain ⟨C,hC,hbound⟩ := (tails d χ s hs).1
  refine ⟨4*C,by positivity,?_⟩
  intro P hP c
  have hp : 0 < P := by linarith
  have hQ : 1 < P^(1/4:ℝ) := Real.one_lt_rpow (by linarith) (by norm_num)
  have hLP : 0 < logWeight P := by unfold logWeight; linarith [Real.log_pos (by linarith : 1 < P)]
  have hLQ : 0 < logWeight (P^(1/4:ℝ)) := by unfold logWeight; linarith [Real.log_pos hQ]
  have hcomp : logWeight P ≤ 4*logWeight (P^(1/4:ℝ)) := by
    unfold logWeight
    rw [Real.log_rpow hp]
    linarith
  exact (hbound _ hQ c).trans (ENNReal.ofReal_le_ofReal
    ((div_le_div_iff₀ hLQ hLP).mpr (by nlinarith)))

/-- Exact same type as Details.eq_5_15. Its finiteness proof now uses the
label estimates following (4.39) and the tail theorem immediately above. -/
theorem eq_5_15 (W : Revised.Exponents) (T B s : ℝ) (hs : 3 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Family.Sample W T B, ∀ P : ℝ, 4 ≤ P →
      ∀ χ : Cutoff, ∀ z : Phase, ∀ t ∈ times T,
        let g := middlePopulation d.flow P
        let x := X d.flow z t
        let u := U d.flow z t
        let h := energyTail d.flow s (P^(1/4 : ℝ)) z.1
        h < ⊤ ∧ |kineticA χ g t x u| + ‖kineticB χ g t x‖ ≤ C*h.toReal ∧
          IdentityAt χ d.flow g z t := by
  obtain ⟨C,hC,hh⟩ := Family.lemma_5_3 W T B s hs
  let K := 3*localWeightCost s (8+T)
  have hK : 0 < K := by unfold K localWeightCost; positivity
  refine ⟨K*C,mul_pos hK hC,?_⟩
  intro d P hP χ z t ht g x u h
  have h0 : 0 ≤ T := ht.1.trans ht.2.le
  have hQ : 1 < P^(1/4 : ℝ) := Real.one_lt_rpow (by linarith) (by norm_num)
  obtain ⟨D,_,hD⟩ := (tails d χ s hs).1
  have hfin : h < ⊤ := (hD _ hQ z.1).trans_lt ENNReal.ofReal_lt_top
  have hn (q : Phase) : 0 ≤ g t q := indicator_nonneg (fun y _ => d.data.2.1 y) _
  have hx : ‖x-z.1‖ ≤ T := (Complete52.middle_finite_speed d.flow t ht z).trans ht.2.le
  have ha := weighted_actions χ g t hn s T (by linarith) h0 x z.1 u hx (v_bound _)
  have hb : ENNReal.ofReal (|kineticA χ g t x u| + ‖kineticB χ g t x‖) ≤
      ENNReal.ofReal (K*C)*h := by
    rw [ENNReal.ofReal_mul hK.le,mul_assoc]
    exact ha.trans (mul_le_mul_right ((hh d P hP).1 z.1 t ht) _)
  refine ⟨hfin,?_,eq_5_16 χ d.bounded d.classical d.flow P (by linarith) z t ht⟩
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) hb
  rwa [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at he

#print axioms eq_5_15

#print axioms tails
end ArXivV3.Page41

end

noncomputable section
open MeasureTheory Set Filter HFM HFM.Evolution HFM.Evolution.Remaining
open HFM.Evolution.Complete54 HFM.Revised.Numbered HFM.MinimalKernelPort
open HFM.RevisedReplay ArXivV3.Action ArXivV3.Details
open scoped ENNReal Topology
namespace ArXivV3.Page41
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {T : ℝ} {f₀ : Phase → ℝ} {f : Distribution} {W : Revised.Exponents}

/-! A non-sharp finiteness check. The singularity is locally integrable.
This step does not use the integrated regularized action inequality. -/
theorem phase_cap (Z : Characteristics .relativistic T f₀ f) (g : Distribution)
    {S : ℝ} (H : Band Z g S) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t ∈ Icc 0 S, ∀ x p : Space,
      localizedInteraction g 4 t x (v p) ≤ C := by
  let F : Space → ℝ := (Metric.ball 0 4).indicator (fun y : Space => ‖y-0‖⁻¹)
  let G : Space → ℝ := (Metric.ball 0 (H.A+1)).indicator (fun _ => (1:ℝ))
  let R : Phase → ℝ := fun q => 4*H.A*H.B*(F q.1 * G q.2)
  have hF : Integrable F := (integrable_indicator_iff measurableSet_ball).mpr
    (singular_integrable 0 4)
  have hG : Integrable G := (integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_const (by finiteness))
  have hR : Integrable R := (hF.mul_prod hG).const_mul _
  have hRfin : (∫⁻ q, ENNReal.ofReal (R q)) < ⊤ := by
    refine lt_of_le_of_lt ?_ hR.2
    apply lintegral_mono
    intro q
    change ENNReal.ofReal (R q) ≤ ‖R q‖ₑ
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  refine ⟨∫⁻ q, ENNReal.ofReal (R q),hRfin.ne,?_⟩
  intro t ht x p
  let Rx : Phase → ℝ := fun q => 4*H.A*H.B*(F (q.1-x)*G q.2)
  have hi : Integrable Rx := ((hF.comp_sub_right x).mul_prod hG).const_mul _
  have he : (∫⁻ q, ENNReal.ofReal (Rx q)) = ∫⁻ q, ENNReal.ofReal (R q) := by
    refine (lintegral_prod _ hi.aemeasurable.ennreal_ofReal).trans
      (Eq.trans ?_ (lintegral_prod _ hR.aemeasurable.ennreal_ofReal).symm)
    exact lintegral_sub_right_eq_self
      (fun y : Space => ∫⁻ p : Space, ENNReal.ofReal (4*H.A*H.B*(F y*G p))) x
  rw [← he]
  let D := {q : Phase | ‖q.1-x‖ < 4}
  have md : MeasurableSet D := measurableSet_lt (by fun_prop) measurable_const
  refine le_trans ?_ (setLIntegral_le_lintegral D _)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem md] with q h
  apply ENNReal.ofReal_le_ofReal
  change _ ≤ 4*H.A*H.B*(F (q.1-x)*G q.2)
  have hq : q.1-x ∈ Metric.ball (0 : Space) 4 := by
    rw [Metric.mem_ball,dist_zero_right]; exact h
  rw [show F (q.1-x) = ‖q.1-x‖⁻¹ by simp [F,hq]]
  have hA := H.hA
  have hB := H.hB
  by_cases hn : g t q = 0
  · have hp : 0 ≤ G q.2 := indicator_nonneg (fun _ _ => zero_le_one) _
    rw [hn,mul_zero]
    positivity
  have hγ := H.energy t ht q hn
  have hh : q.2 ∈ Metric.ball (0:Space) (H.A+1) := by
    rw [Metric.mem_ball,dist_zero_right]
    linarith [(norm_le_gamma q.2).trans hγ]
  rw [show G q.2 = 1 by exact indicator_of_mem hh _, mul_one,div_eq_mul_inv]
  have hpr := Prop48Scratch.transverse_velocity_difference_le_two (q.1-x) q.2 p
  have hsq : ‖transverse (q.1-x) (velocity .relativistic q.2 - v p)‖^2 ≤ 4 :=
    (pow_le_pow_left₀ (norm_nonneg _) hpr 2).trans (by norm_num)
  have hg := gamma_nonneg q.2
  have hk := (le_abs_self _).trans (H.bounded t ht q)
  calc
    _ ≤ 4*‖q.1-x‖⁻¹*H.A*H.B := by
      apply (mul_le_mul_of_nonneg_left hk (by positivity)).trans
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right hsq (by positivity)) hγ hg (by positivity)) hB
    _ = _ := by ring

#print axioms phase_cap
end ArXivV3.Page41

end

noncomputable section
open MeasureTheory Set Filter HFM HFM.Evolution HFM.Evolution.Remaining
open HFM.Evolution.Complete54 HFM.Revised.Numbered HFM.MinimalKernelPort
open HFM.RevisedReplay ArXivV3.Action ArXivV3.Details
open scoped ENNReal Topology
namespace ArXivV3.Page41
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {T : ℝ} {f₀ : Phase → ℝ} {f : Distribution} {W : Revised.Exponents}

/-- A scalar form of the integration in Step 2, page 41. The error envelope
M need not be measurable: its upper Lebesgue integral suffices. We first
prove that the action derivative is integrable and only then use the FTC. -/
theorem integrate_action (a b H R : ℝ) (hab : a ≤ b) (hH : 0 ≤ H) (hR : 0 ≤ R)
    (A u : ℝ → ℝ) (D M : ℝ → ℝ≥0∞)
    (hu : Integrable u (volume.restrict (Icc a b)))
    (hu0 : ∀ t, 0 ≤ u t)
    (hD : AEMeasurable D (volume.restrict (Icc a b)))
    (hdf : (∫⁻ t in Icc a b, D t) ≠ ⊤)
    (hM : (∫⁻ t in Icc a b, M t) ≤ ENNReal.ofReal R)
    (h : ∀ t ∈ Icc a b, |A t| ≤ H ∧ ∃ w : ℝ, HasDerivWithinAt A w (Ici 0) t ∧
      0 ≤ t ∧ ENNReal.ofReal |(D t).toReal - w| ≤ ENNReal.ofReal (H*(1+u t)) + M t) :
    (∫⁻ t in Icc a b, D t).toReal ≤
      2*H + H*(b-a + (∫ t in Icc a b, u t)) + R := by
  let μ := volume.restrict (Icc a b)
  let r := fun t => derivWithin A (Ici t) t
  have hr (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt A (r t) (Ici 0) t ∧
      ENNReal.ofReal |(D t).toReal - r t| ≤ ENNReal.ofReal (H*(1+u t)) + M t := by
    obtain ⟨w,hw,ht0,hbd⟩ := (h t ht).2
    have he : r t = w := (hw.mono (Ici_subset_Ici.mpr ht0)).derivWithin (uniqueDiffWithinAt_Ici t)
    rw [he]; exact ⟨hw,hbd⟩
  let L : ℝ → ℝ := fun t => H*(1+u t)
  have hL : Integrable L μ := ((integrableOn_const (C:= (1:ℝ))
    (measure_Icc_lt_top (μ := volume) (a:=a) (b:=b)).ne).add hu).const_mul H
  have hLn : 0 ≤ᵐ[μ] L := Eventually.of_forall fun t =>
    mul_nonneg hH (add_nonneg zero_le_one (hu0 t))
  have htotal : (∫⁻ t, ‖(D t).toReal - r t‖ₑ ∂μ) ≤ ENNReal.ofReal ((∫ t, L t ∂μ)+R) := by
    refine (lintegral_mono_ae (g := fun t => ENNReal.ofReal (L t)+M t) ?_).trans ?_
    · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=a) (b:=b))] with t ht
      rw [Real.enorm_eq_ofReal_abs]
      exact (hr t ht).2
    rw [lintegral_add_left' hL.aemeasurable.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hL hLn,
      ENNReal.ofReal_add (integral_nonneg_of_ae hLn) hR]
    exact add_le_add le_rfl hM
  have hE : Integrable (fun t => (D t).toReal - r t) μ :=
    ⟨(hD.ennreal_toReal.sub (measurable_derivWithin_Ici A).aemeasurable).aestronglyMeasurable,
      htotal.trans_lt ENNReal.ofReal_lt_top⟩
  have hdi : Integrable (fun t => (D t).toReal) μ := integrable_toReal_of_lintegral_ne_top hD hdf
  have hri : Integrable r μ := by
    exact (hdi.sub hE).congr (Eventually.of_forall fun t =>
      show (D t).toReal - ((D t).toReal - r t) = r t from sub_sub_cancel _ _)
  have hc : ContinuousOn A (Icc a b) := by
    intro x hx
    obtain ⟨_,_,hx0,_⟩ := (h a (left_mem_Icc.mpr hab)).2
    exact (hr x hx).1.continuousWithinAt.mono (fun t ht => hx0.trans ht.1)
  have hder : ∀ t ∈ Ioo a b, HasDerivAt A (r t) t := by
    intro t ht
    obtain ⟨_,_,ha0,_⟩ := (h a (left_mem_Icc.mpr hab)).2
    exact (hr t ⟨ht.1.le,ht.2.le⟩).1.hasDerivAt (Ici_mem_nhds (ha0.trans_lt ht.1))
  have hFTC : (∫ t, r t ∂μ) = A b - A a := by
    rw [show μ = volume.restrict (Icc a b) from rfl,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hder
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hri)
  have hz := (enorm_integral_le_lintegral_enorm _).trans htotal
  rw [Real.enorm_eq_ofReal_abs, integral_sub hdi hri, integral_toReal hD
    (ae_lt_top' hD hdf), hFTC] at hz
  have hz' := ENNReal.ofReal_le_ofReal_iff (add_nonneg (integral_nonneg_of_ae hLn) hR) |>.mp hz
  have hval : (∫ t, L t ∂μ) = H*(b-a+(∫ t in Icc a b,u t)) := by
    have hone : Integrable (fun _ : ℝ => (1:ℝ)) (volume.restrict (Icc a b)) :=
      integrableOn_const (C:= (1:ℝ)) (measure_Icc_lt_top (μ := volume) (a:=a) (b:=b)).ne
    unfold L μ
    rw [integral_const_mul, integral_add hone hu,
      setIntegral_const,Real.volume_real_Icc_of_le hab,smul_eq_mul,mul_one]
  rw [hval] at hz'
  have ha := (abs_le.mp (h a (left_mem_Icc.mpr hab)).1).1
  have hb := (abs_le.mp (h b (right_mem_Icc.mpr hab)).1).2
  change (∫⁻ t, D t ∂μ).toReal ≤ _
  linarith [(le_abs_self _).trans hz']

#print axioms integrate_action
end ArXivV3.Page41

end

noncomputable section
open MeasureTheory Set Filter HFM HFM.Evolution HFM.Evolution.Remaining
open HFM.Evolution.Complete54 HFM.Revised.Numbered HFM.MinimalKernelPort
open HFM.RevisedReplay ArXivV3.Action ArXivV3.Details
open scoped ENNReal Topology
namespace ArXivV3.Page41
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {T : ℝ} {f₀ : Phase → ℝ} {f : Distribution} {W : Revised.Exponents}

/-- The weight can be removed on the moving annulus of (4.20). -/
theorem annulus (s T : ℝ) (hs : 0 ≤ s) (hT : 0 ≤ T) (x c : Space)
    (hx : ‖x-c‖ ≤ T) (G : Space → ℝ≥0∞) :
    (∫⁻ y in ring48 x, G y) ≤ ENNReal.ofReal (localWeightCost s (8+T)) *
      ∫⁻ y, ENNReal.ofReal (omega s c y)*G y := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (setLIntegral_le_lintegral (ring48 x) _)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurable_ring x)] with y hy
  rw [← mul_assoc]
  exact le_mul_of_one_le_left' (weighted_local s T hs hT x c y hx hy.2)

/-- Both absolute currents are bounded by the nonnegative density. -/
theorem rho_j (g : Distribution) (t : ℝ) (hn : ∀ q, 0 ≤ g t q) (y : Space) :
    ENNReal.ofReal |density g t y| ≤ densityEN g t y ∧
    ENNReal.ofReal ‖current g t y‖ ≤ densityEN g t y := by
  constructor
  · rw [← Real.enorm_eq_ofReal_abs,density]
    apply (enorm_integral_le_lintegral_enorm _).trans
    apply lintegral_mono
    intro p
    change ‖g t (y,p)‖ₑ ≤ ENNReal.ofReal (1*g t (y,p))
    rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg (hn _),one_mul]
  rw [ofReal_norm,current,HFM.Static.current]
  apply (enorm_integral_le_lintegral_enorm _).trans
  apply lintegral_mono
  intro p
  change ‖g t (y,p) • v p‖ₑ ≤ ENNReal.ofReal (1*g t (y,p))
  rw [← ofReal_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hn _),one_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (hn _) (v_bound _))

def forcing (g f : Distribution) (s : ℝ) (c : Space) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (omega s c y * ‖electricField f t y‖) * densityEN g t y

/-- Sum of absolute values of both integrals at the end of (5.16).
The right side is exactly the spatial integrand in the second part of (5.8)
times twice the weight-removal factor. -/
theorem last_two (χ : Cutoff) (g f : Distribution) (t : ℝ) (hn : ∀ q, 0 ≤ g t q)
    (s T : ℝ) (hs : 0 ≤ s) (hT : 0 ≤ T) (x c u : Space)
    (hx : ‖x-c‖ ≤ T) (hu : ‖u‖ ≤ 1) :
    ENNReal.ofReal (|∫ y, rhoSource χ g f t x y| + |∫ y, jSource χ g f t x u y|) ≤
      ENNReal.ofReal (2*localWeightCost s (8+T))*forcing g f s c t := by
  let k := localWeightCost s (8+T)
  let F := fun y => ENNReal.ofReal k *
    (ENNReal.ofReal (omega s c y * ‖electricField f t y‖) * densityEN g t y)
  have hm (y : Space) (hy : ‖y-x‖ ≤ 8) :
      densityEN g t y * ENNReal.ofReal ‖electricField f t y‖ ≤ F y := by
    have ho : 0 ≤ omega s c y := Real.rpow_nonneg (Real.sqrt_nonneg _) _
    have hw := weighted_local s T hs hT x c y hx hy
    unfold F k
    rw [ENNReal.ofReal_mul ho]
    exact (le_mul_of_one_le_left' hw).trans_eq (by ring)
  have hr : ENNReal.ofReal |∫ y, rhoSource χ g f t x y| ≤ ∫⁻ y, F y := by
    rw [← Real.enorm_eq_ofReal_abs]
    apply (enorm_integral_le_lintegral_enorm _).trans
    apply lintegral_mono
    intro y
    rcases le_total 8 ‖y-x‖ with hfar|hnear
    · simp [rhoSource,radial_gradient_support χ _ hfar]
    change ‖rhoSource χ g f t x y‖ₑ ≤ F y
    rw [Real.enorm_eq_ofReal_abs,rhoSource,abs_mul,ENNReal.ofReal_mul (abs_nonneg _)]
    apply le_trans _ (hm y hnear)
    exact mul_le_mul (rho_j g t hn y).1
      (ENNReal.ofReal_le_ofReal ((abs_real_inner_le_norm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (radial_gradient_norm χ _)))) (by positivity) (by positivity)
  have hj : ENNReal.ofReal |∫ y, jSource χ g f t x u y| ≤ ∫⁻ y, F y := by
    rw [← Real.enorm_eq_ofReal_abs]
    apply (enorm_integral_le_lintegral_enorm _).trans
    apply lintegral_mono
    intro y
    rcases le_total 8 ‖y-x‖ with hfar|hnear
    · simp [jSource,radial_gradient_support χ _ hfar]
    have hi := (abs_real_inner_le_norm u (gradDistance χ (y-x))).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hu).trans (radial_gradient_norm χ _))
    change ‖jSource χ g f t x u y‖ₑ ≤ F y
    rw [Real.enorm_eq_ofReal_abs,jSource,abs_mul]
    refine (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (abs_nonneg _) hi)).trans ?_
    apply (ENNReal.ofReal_le_ofReal (abs_real_inner_le_norm _ _)).trans
    rw [ENNReal.ofReal_mul (norm_nonneg _)]
    exact (mul_le_mul_of_nonneg_right (rho_j g t hn y).2 (by positivity)).trans (hm y hnear)
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  apply (add_le_add hr hj).trans
  unfold F k forcing
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← two_mul,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  norm_num [mul_assoc]

#print axioms last_two
end ArXivV3.Page41

end

noncomputable section
open MeasureTheory Set Filter HFM HFM.Evolution HFM.Evolution.Remaining
open HFM.Evolution.Complete54 HFM.Revised.Numbered HFM.MinimalKernelPort
open HFM.RevisedReplay ArXivV3.Action ArXivV3.Details
open scoped ENNReal Topology
namespace ArXivV3.Page41
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {T : ℝ} {f₀ : Phase → ℝ} {f : Distribution} {W : Revised.Exponents}

/-- Combining absolute errors without suppressing either signed source. -/
private theorem triangle (D F b r j H u : ℝ) (hF : |F - D| ≤ H) (hb : |b| ≤ u*H) :
    |D - (F - b + r - j)| ≤ H*(1+u) + (|r| + |j|) := by
  rw [show D - (F - b + r - j) = ((D-F)+b)+(j-r) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_sub_comm F D] at hF
  linarith [abs_add_le (D-F) b, abs_sub j r]

/-- Page 41, Step 1. The derivative here is that of the actual action A,
not a regularization. The constant K precedes the sample, target and P. -/
theorem step1 (W : Revised.Exponents) (T B : ℝ) (χ : Cutoff) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d : Family.Sample W T B, ∀ P : ℝ, 4 ≤ P →
      ∀ z : Phase, ∀ t ∈ times T,
        let g := middlePopulation d.flow P
        let h := (energyTail d.flow 4 (P^(1/4 : ℝ)) z.1).toReal
        let A := fun r => kineticA χ g r (X d.flow z r) (U d.flow z r)
        let D := localizedInteraction g 4 t (X d.flow z t) (U d.flow z t)
        |A t| ≤ K*h ∧ ∃ w : ℝ, HasDerivWithinAt A w (Ici 0) t ∧
          0 ≤ t ∧ ENNReal.ofReal |D.toReal-w| ≤
            ENNReal.ofReal (K*h*(1+‖dU d.flow z t‖)) +
              ENNReal.ofReal (2*localWeightCost 4 (8+T))*forcing g d.solution 4 z.1 t := by
  obtain ⟨M,hM,hact⟩ := eq_5_15 W T B 4 (by norm_num)
  obtain ⟨C,hC,h53⟩ := Family.lemma_5_3 W T B 4 (by norm_num)
  obtain ⟨L,hL,herr⟩ := eq_4_20 χ
  let k := localWeightCost 4 (8+T)
  have hk : 0 ≤ k := local_weight_cost_nonneg _ _
  let K := M+L*k*C
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  intro d P hP z t ht g h A D
  let x := X d.flow z t
  let u := U d.flow z t
  let b := kineticB χ g t x
  let F := kineticActionTerm χ g t x u
  let r := ∫ y, rhoSource χ g d.solution t x y
  let j := ∫ y, jSource χ g d.solution t x u y
  have hn (q : Phase) : 0 ≤ g t q := indicator_nonneg (fun y _ => d.data.2.1 y) _
  have hu : ‖u‖ ≤ 1 := v_bound _
  have hx : ‖x-z.1‖ ≤ T := (Complete52.middle_finite_speed d.flow t ht z).trans ht.2.le
  have hT : 0 ≤ T := ht.1.trans ht.2.le
  have hh : 0 ≤ h := ENNReal.toReal_nonneg
  obtain ⟨hfin,hAB,hid⟩ := hact d P hP χ z t ht
  have hAB' : |A t| + ‖b‖ ≤ K*h := hAB.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hh)
  refine ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hAB',
    F - inner ℝ (dU d.flow z t) b + r - j, hid.action_derivative,ht.1,?_⟩
  obtain ⟨H⟩ := middle_band d.bounded d.classical d.flow t P ht (by linarith)
  have he := (herr g t x u (H.measurable t ⟨ht.1,le_rfl⟩).aemeasurable hn hu hid.K).2
  have he' : ENNReal.ofReal |F-D.toReal| ≤
      ENNReal.ofReal (L*k*C)*energyTail d.flow 4 (P^(1/4 : ℝ)) z.1 := by
    apply he.trans
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ L*k),ENNReal.ofReal_mul hL.le,
      mul_assoc,mul_assoc]
    exact mul_le_mul_right ((annulus 4 T (by norm_num) hT x z.1 hx (kineticEN g t)).trans
      (mul_le_mul_right ((h53 d P hP).1 z.1 t ht) _)) _
  have hF : |F-D.toReal| ≤ K*h := by
    have hv := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) he'
    rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM.le) hh)
  have hb : |inner ℝ (dU d.flow z t) b| ≤ ‖dU d.flow z t‖*(K*h) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (abs_nonneg _)).trans hAB') (norm_nonneg _))
  apply (ENNReal.ofReal_le_ofReal (triangle D.toReal F _ r j (K*h) _ hF hb)).trans
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add le_rfl (last_two χ g d.solution t hn 4 T (by norm_num) hT x z.1 u hx hu)

#print axioms step1
end ArXivV3.Page41

end

noncomputable section
open MeasureTheory Set Filter HFM HFM.Evolution HFM.Evolution.Remaining
open HFM.Evolution.Complete54 HFM.Revised.Numbered HFM.MinimalKernelPort
open HFM.RevisedReplay ArXivV3.Action ArXivV3.Details
open scoped ENNReal Topology
namespace ArXivV3.Page41
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {T : ℝ} {f₀ : Phase → ℝ} {f : Distribution} {W : Revised.Exponents}

/-- Page 41, Step 2, first inequality. Time integration of the actual
identity (5.16). This also establishes finiteness of the interaction.
In the application j is the uniform majorant of J_Q. -/
theorem step2 (W : Revised.Exponents) (T B : ℝ) (χ : Cutoff) :
    ∃ K N : ℝ, 0 ≤ K ∧ 0 ≤ N ∧ ∀ d : Family.Sample W T B, ∀ P : ℝ, 4 ≤ P →
      ∀ a τ : ℝ, 0 ≤ a → 0 ≤ τ → a+τ < T →
      ∀ z : Phase, ∀ j : ℝ, 0 ≤ j →
      forceTail d.flow 4 (P^(1/4 : ℝ)) z.1 ≤ ENNReal.ofReal j →
        let g := middlePopulation d.flow P
        let h := (energyTail d.flow 4 (P^(1/4 : ℝ)) z.1).toReal
        let D := ∫⁻ t in Icc a (a+τ), localizedInteraction g 4 t (X d.flow z t) (U d.flow z t)
        let V := ∫⁻ t in Icc a (a+τ), ENNReal.ofReal ‖dU d.flow z t‖
        D ≠ ⊤ ∧ D.toReal ≤ 2*(K*h) + K*h*(τ+V.toReal) + N*j := by
  obtain ⟨K,hK,hstep⟩ := step1 W T B χ
  obtain ⟨C,hC,h53⟩ := Family.lemma_5_3 W T B 4 (by norm_num)
  let k := 2*localWeightCost 4 (8+T)
  have hk : 0 ≤ k := mul_nonneg (by norm_num) (local_weight_cost_nonneg _ _)
  refine ⟨K,k*C,hK,mul_nonneg hk hC.le,?_⟩
  intro d P hP a τ ha hτ hb z j hj hJ g h D V
  let A := fun r => kineticA χ g r (X d.flow z r) (U d.flow z r)
  let F := fun t => localizedInteraction g 4 t (X d.flow z t) (U d.flow z t)
  let M := fun t => ENNReal.ofReal k * forcing g d.solution 4 z.1 t
  let u := fun t => ‖dU d.flow z t‖
  have hab : a ≤ a+τ := by linarith
  have hsub : Icc a (a+τ) ⊆ times T :=
    fun _ ht => ⟨ha.trans ht.1,ht.2.trans_lt hb⟩
  have hi := revised_to_value_initial W _ d.data
  have hl := open_to_value_local W _ _ _ _ d.classical
  have hm : AEMeasurable F (volume.restrict (Icc a (a+τ))) :=
    time_aemeasurable_of_times T a (a+τ) ha hab hb F
      («HFM.Evolution.Complete54.localized_interaction_measurable» hi hl d.flow P hP z)
  have hu : Integrable u (volume.restrict (Icc a (a+τ))) :=
    «HFM.Evolution.Complete54.target_velocity_acceleration_integrable» hl d.flow a (a+τ) ha hab hb z
  have hdf : D ≠ ⊤ := by
    obtain ⟨H⟩ := middle_band d.bounded d.classical d.flow (a+τ) P ⟨ha.trans hab,hb⟩ (by linarith)
    obtain ⟨cap,hcap,hbnd⟩ := phase_cap d.flow g H
    have hb' : D ≤ ∫⁻ _t in Icc a (a+τ), cap := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht
      exact hbnd t ⟨ha.trans ht.1,ht.2⟩ (X d.flow z t) (d.flow.flow t z).2
    rw [setLIntegral_const] at hb'
    exact (hb'.trans_lt (ENNReal.mul_lt_top hcap.lt_top measure_Icc_lt_top)).ne
  have hM : (∫⁻ t in Icc a (a+τ), M t) ≤ ENNReal.ofReal (k*C*j) := by
    unfold M
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul (mul_nonneg hk hC.le),
      ENNReal.ofReal_mul hk,mul_assoc]
    apply mul_le_mul_right
    exact ((h53 d P hP).2.1 z.1 (Icc a (a+τ)) measurableSet_Icc hsub).trans
      (mul_le_mul_right hJ _)
  refine ⟨hdf,?_⟩
  have hiu : (∫ t in Icc a (a+τ), u t) = V.toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)
      hu.aestronglyMeasurable
  have hbnd := integrate_action a (a+τ) (K*h) (k*C*j) hab
    (mul_nonneg hK ENNReal.toReal_nonneg) (by positivity) A u F M hu (fun _ => norm_nonneg _)
    hm hdf hM (fun t ht => hstep d P hP z t (hsub ht))
  rw [hiu,add_sub_cancel_left] at hbnd
  exact hbnd

#print axioms step2
end ArXivV3.Page41

end

noncomputable section
open MeasureTheory Set Filter HFM HFM.Evolution HFM.Evolution.Remaining
open HFM.Evolution.Complete54 HFM.Revised.Numbered HFM.MinimalKernelPort
open HFM.RevisedReplay ArXivV3.Action ArXivV3.Details
open scoped ENNReal Topology
namespace ArXivV3.Page41
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {T : ℝ} {f₀ : Phase → ℝ} {f : Distribution} {W : Revised.Exponents}

/-- Making the constants in the first two lines of Step 2 explicit. -/
private theorem rescale (K N C h L τ V j : ℝ)
    (hK : 0 ≤ K) (hN : 0 ≤ N) (hC : 0 ≤ C) (hL : 0 < L)
    (hτ : 0 ≤ τ) (hV : 0 ≤ V) (hj : 0 ≤ j) (hh : h ≤ C/L) :
    2*(K*h) + K*h*(τ+V) + N*j ≤ (2*K*C+N)*((1+τ+V)/L+j) := by
  have h1 : K*h ≤ K*(C/L) := mul_le_mul_of_nonneg_left hh hK
  calc
    _ ≤ 2*(K*(C/L)) + K*(C/L)*(τ+V) + N*j :=
      add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
        (mul_le_mul_of_nonneg_right h1 (by positivity))) _
    _ = K*C*((2+τ+V)/L) + N*j := by ring
    _ ≤ K*C*((2+2*τ+2*V)/L) + N*j := by
      gcongr <;> linarith
    _ = 2*K*C*((1+τ+V)/L) + N*j := by ring
    _ ≤ (2*K*C+N)*((1+τ+V)/L) + (2*K*C+N)*j := by
      exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hN) (by positivity))
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hj)
    _ = _ := by ring

/-- Same normalized-work argument as the archive after the integrated
bound. The bound itself now comes from the unregularized identity. -/
theorem work_estimate (W : Revised.Exponents) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : Revised.InitialData W f₀) (hf : Revised.LocalClassicalOpen W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) :
    ∃ ε : ℝ → ℝ, Tendsto ε atTop (nhds 0) ∧
      ∀ P : ℝ, 4 ≤ P → ∀ t₀ τ : ℝ, 0 ≤ t₀ → 0 ≤ τ → t₀+τ < T →
        energyIncrement Z (t₀+τ) ≤ ENNReal.ofReal P →
        ∀ z : Phase, (∀ t ∈ Set.Icc t₀ (t₀+τ), P/2 ≤ gamma (Z.flow t z).2) →
        τ ≤ (logWeight P)⁻¹ →
        (∫⁻ t in Set.Icc t₀ (t₀+τ), ENNReal.ofReal
          |derivWithin (fun r => gamma (Z.flow r z).2) (Set.Ici 0) t|) ≤
          ENNReal.ofReal (P*ε P) := by
  classical
  obtain ⟨χ⟩ := HFM.MainChain.cutoff_exists
  obtain ⟨B,hB,hb₀⟩ := h₀.2.2.1
  let d : Family.Sample W T B := ⟨f₀,f,h₀,hB,hb₀,hf,Z⟩
  obtain ⟨K,N,hK,hN,hstep⟩ := step2 W T B χ
  have hi := revised_to_value_initial W _ h₀
  have hl := open_to_value_local W _ _ _ _ hf
  obtain ⟨CE,hCE,henergy⟩ := energy_profile d χ 4 (by norm_num)
  obtain ⟨hjlim,hj0,hforce⟩ := force_profile d χ 4 (by norm_num)
  obtain ⟨Cv,hCv,hvelocity⟩ := «HFM.Evolution.Complete54.actual_velocity_time_bound» hi hl Z
  obtain ⟨Cw,hCw,hwork⟩ := «HFM.Evolution.Complete54.actual_work_time_bound» hi hl Z
  let CI := 2*K*CE+N
  have hCI : 0 ≤ CI := by dsimp [CI]; positivity
  obtain ⟨C,hC,hscalar⟩ := unified_scalar_closure CI Cv Cw hCI hCv hCw
  let j : ℝ → ℝ := uniformForceProfile Z 4
  apply «HFM.Evolution.Complete54.all_parameters_of_eventual» hi hl Z (epsilon C j) (epsilon_tendsto_zero C j hjlim)
  filter_upwards [hforce] with P hforceP
  intro hP a τ ha hτ hb hIncrement z hhigh htime
  have hP0 : 0 ≤ P := by linarith
  have hPpos : 0 < P := by linarith
  have hab : a ≤ a+τ := by linarith
  have hL : 1 ≤ logWeight P := by
    unfold logWeight
    linarith [Real.log_nonneg (show 1 ≤ P by linarith)]
  have hLpos : 0 < logWeight P := by linarith
  let D : ℝ≥0∞ := ∫⁻ t in Set.Icc a (a+τ), localizedInteraction (middlePopulation Z P) 4 t
    (Z.flow t z).1 (velocity .relativistic (Z.flow t z).2)
  let U : ℝ≥0∞ := ∫⁻ t in Set.Icc a (a+τ), ENNReal.ofReal
    ‖F04Velocity.velocityDerivative .relativistic (Z.flow t z).2 (electricField f t (Z.flow t z).1)‖
  let V : ℝ≥0∞ := ∫⁻ t in Set.Icc a (a+τ), ENNReal.ofReal
    (|derivWithin (fun r => gamma (Z.flow r z).2) (Set.Ici 0) t|/P)
  let h := (energyTail Z 4 (P^(1/4:ℝ)) z.1).toReal
  have hcap : h ≤ CE/logWeight P := by
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top (henergy P hP z.1)
    rw [ENNReal.toReal_ofReal (by positivity)] at h'
    exact h'
  obtain ⟨hDfinite,hint⟩ : D ≠ ⊤ ∧
      D.toReal ≤ 2*(K*h)+K*h*(τ+U.toReal)+N*j P :=
    hstep d P hP a τ ha hτ hb z (j P) (hj0 P) (hforceP z.1)
  have hrealD : D.toReal ≤ CI*((1+τ+U.toReal)/logWeight P+j P) :=
    hint.trans (rescale K N CE h _ _ _ _ hK hN hCE hLpos hτ ENNReal.toReal_nonneg (hj0 P) hcap)
  have hvelocityEN := hvelocity P hP a τ ha hτ hb hIncrement z hhigh
  have hvelocityR : U.toReal ≤ Cv*(τ+logWeight P*Real.sqrt (τ*D.toReal)) :=
    velocity_time_toReal U D Cv (logWeight P) τ hDfinite hCv hLpos.le hτ hvelocityEN
  have hworkEN := hwork P hP a τ ha hτ hb hIncrement z hhigh
  have hVfinite : V ≠ ⊤ := normalized_work_bound_finite V D Cw (logWeight P) τ hDfinite hworkEN
  have hworkR : V.toReal ≤ Cw*(τ+Real.sqrt (logWeight P*τ*D.toReal)) :=
    work_time_toReal V D Cw (logWeight P) τ hDfinite hCw hLpos.le hτ hworkEN
  have hfinal : V.toReal ≤ epsilon C j P :=
    hscalar (logWeight P) τ U.toReal D.toReal V.toReal (j P) hL hτ
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg (hj0 P) htime hrealD hvelocityR hworkR
  have hVcap : V ≤ ENNReal.ofReal (epsilon C j P) := by
    rw [← ENNReal.ofReal_toReal hVfinite]
    exact ENNReal.ofReal_le_ofReal hfinal
  rw [normalized_work_integral P hPpos a (a+τ)
    (fun t => derivWithin (fun r => gamma (Z.flow r z).2) (Set.Ici 0) t)]
  calc
    ENNReal.ofReal P*V ≤ ENNReal.ofReal P*ENNReal.ofReal (epsilon C j P) :=
      mul_le_mul (le_refl _) hVcap (by positivity) (by positivity)
    _ = ENNReal.ofReal (P*epsilon C j P) := (ENNReal.ofReal_mul hP0).symm

/-- Proposition 5.5 in the exact normalized form of (5.14). -/
theorem proposition_5_5 (W : Revised.Exponents) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : Revised.InitialData W f₀) (hf : Revised.LocalClassicalOpen W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) :
    ∃ ε : ℝ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ P, 0 ≤ ε P) ∧
      ∀ P : ℝ, 4 ≤ P → ∀ t₀ τ : ℝ, 0 ≤ t₀ → 0 ≤ τ → t₀ + τ < T →
        energyIncrement Z (t₀+τ) ≤ ENNReal.ofReal P →
        ∀ z : Phase, (∀ t ∈ Set.Icc t₀ (t₀+τ), P/2 ≤ gamma (Z.flow t z).2) →
        τ ≤ (logWeight P)⁻¹ →
        (∫⁻ t in Set.Icc t₀ (t₀+τ),
          ENNReal.ofReal |derivWithin (fun r => gamma (Z.flow r z).2) (Set.Ici 0) t|)
            / ENNReal.ofReal P ≤ ENNReal.ofReal (ε P) := by
  obtain ⟨ε,he,h⟩ := work_estimate W f₀ T f h₀ hf Z
  refine ⟨fun P => |ε P|,by simpa using he.abs,fun _ => abs_nonneg _,?_⟩
  intro P hP t₀ τ ht hτ hT hE z hz hi
  have hp : 0 < P := by linarith
  apply (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top).mpr
  refine (h P hP t₀ τ ht hτ hT hE z hz hi).trans ?_
  rw [mul_comm _ (ENNReal.ofReal P),← ENNReal.ofReal_mul hp.le]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_abs_self _) hp.le)


#print axioms proposition_5_5
end ArXivV3.Page41

end

noncomputable section
open MeasureTheory Filter Set HFM HFM.Evolution HFM.Evolution.Remaining HFM.Revised
open scoped ENNReal NNReal Topology
namespace ArXivV3.Page41
set_option maxHeartbeats 2000000

/-- The normalized Proposition 5.5 implies a bounded increment on the
whole half-open interval. -/
theorem from_5_5 (W : Exponents) (a : Phase → ℝ) (ha : Revised.InitialData W a)
    (T : ℝ) (u : Distribution) (hu : LocalClassicalOpen W .relativistic a T u)
    (Z : Characteristics .relativistic T a u) :
    (⨆ t : times T, energyIncrement Z t) < ⊤ := by
  obtain ⟨ε,he,_,hest⟩ := ArXivV3.Page41.proposition_5_5 W a T u ha hu Z
  apply Dyadic.increment_bounded hu.positive_time
    (fun H hH => by
      obtain ⟨B,hB⟩ := hu.field_bounded H hH
      exact ⟨B,fun t ht x => (hB t ht x).1⟩)
    hu.field_continuous Z ε he
  intro P hp s r hs hr ht hE z hz hi
  have hP : 0 < P := by linarith
  have h := (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hP).ne'
    ENNReal.ofReal_ne_top).mp (hest P hp s r hs hr ht hE z hz hi)
  rw [ENNReal.ofReal_mul hP.le,mul_comm]
  exact h

/-- Resolve the maximal alternative by Proposition 5.5. -/
theorem rvp_global (W : Exponents) (a : Phase → ℝ) (ha : Revised.InitialData W a) :
    ∃ f : Distribution, Revised.GlobalClassical W .relativistic a f ∧
      ∀ g : Distribution, Revised.GlobalClassical W .relativistic a g →
        ∀ t, 0 ≤ t → ∀ z, g t z = f t z := by
  rcases ArXivV3.Details.Regularization.proposition_2_2 W a ha with ⟨f,hf,he⟩ | ⟨T,u,hu,_,_,hblow⟩
  · refine ⟨f,hf,?_⟩
    intro g hg t ht z
    exact he (t+1) g (global_open_restrict hg _ (by linarith)) t ⟨ht,by linarith⟩ z
  · obtain ⟨Z,_⟩ := OpenFlow.classical_characteristics W .relativistic a T u hu
    have h := from_5_5 W a ha T u hu Z
    have hlt := (hblow Z).eventually (Ioi_mem_nhds h)
    have hpos : ∀ᶠ t in 𝓝[<] T, 0 < t :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu.positive_time)
    obtain ⟨t,ht,ht0,htT⟩ := (hlt.and (hpos.and self_mem_nhdsWithin)).exists
    exact ((not_lt_of_ge (le_iSup (fun s : times T => energyIncrement Z s) ⟨t,ht0.le,htT⟩)) ht).elim

theorem both : Revised.GlobalWellPosedness := by
  intro W d a ha
  cases d with
  | relativistic => exact rvp_global W a ha
  | nonrelativistic => exact HFM.Revised.V3Page44.nr_global W a ha

end ArXivV3.Page41

namespace ArXivV3.Paper

/-- Same future-time theorem. Uses both mollified constructions and
the unregularized route on p. 41 of the v3 manuscript. -/
theorem theorem_1_1_action :
    ∀ a b : ℝ, 1 < a → 3 < b → ∀ u : Z → ℝ, Data a b u →
      ∀ rel : Bool, ∃! f : ℝ≥0 → Z → ℝ, ∀ T : ℝ, 0 < T → Slab a b rel u T (futureValues f) :=
  future_iff.mpr (statement_iff.mpr ArXivV3.Page41.both)

#print axioms theorem_1_1_action
end ArXivV3.Paper

end
