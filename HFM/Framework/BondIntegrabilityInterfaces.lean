import HFM.Framework.Estimates

noncomputable section
set_option maxHeartbeats 1600000
open MeasureTheory Filter
open scoped ENNReal Topology
namespace HFM.Evolution.Remaining

private theorem joint_flow {d T f₀ f} (Z : Characteristics d T f₀ f) :
    Measurable (fun q : times T × Phase => Z.flow q.1 q.2) := by
  apply measurable_uncurry_of_continuous_of_measurable (u := fun (t : times T) (z : Phase) => Z.flow t z)
  · intro z
    change Continuous ((times T).domRestrict (fun t : ℝ => Z.flow t z))
    apply ContinuousOn.domRestrict
    intro t ht
    exact (((Z.position t ht z).prodMk (Z.momentum t ht z)).continuousWithinAt).mono
      (fun u hu => hu.1)
  · intro t
    exact (Z.flow t).measurable

private theorem joint_inverse {d T f₀ f} (Z : Characteristics d T f₀ f) :
    Measurable (fun q : times T × Phase => (Z.flow q.1).symm q.2) := by
  by_cases hT : Nonempty (times T)
  · letI : Nonempty (times T) := hT
    letI : StandardBorelSpace (times T) := measurableSet_Ico.standardBorel
    let F : times T × Phase → times T × Phase := fun q => (q.1, Z.flow q.1 q.2)
    have hm : Measurable F := measurable_fst.prodMk (joint_flow Z)
    have hi : Function.Injective F := by
      rintro ⟨t, z⟩ ⟨u, w⟩ h
      have ht : t = u := congrArg Prod.fst h
      subst u
      have hz : Z.flow t z = Z.flow t w := congrArg Prod.snd h
      congr 1
      exact (Z.flow t).injective hz
    have he := hm.measurableEmbedding hi
    have hh : (fun q : times T × Phase => (q.1, (Z.flow q.1).symm q.2)) = he.invFun := by
      funext ⟨t, z⟩
      have := he.leftInverse_invFun (t, (Z.flow t).symm z)
      simpa [F] using this.symm
    have h := he.measurable_invFun
    rw [← hh] at h
    exact measurable_snd.comp h
  · haveI : IsEmpty (times T) := not_nonempty_iff.mp hT
    haveI : IsEmpty (times T × Phase) := ⟨fun q => isEmptyElim q.1⟩
    exact measurable_of_empty (fun q : times T × Phase => (Z.flow q.1).symm q.2)

private theorem selected_measurable {T f₀ f} (Z : Characteristics .relativistic T f₀ f) :
    MeasurableSet (selectedLabels Z) := by
  have hgam : Continuous gamma := by unfold gamma bracket; fun_prop
  have hm : ∀ t : times T, Measurable (fun z : Phase => ENNReal.ofReal (gamma (Z.flow t z).2)) := by
    intro t
    exact ENNReal.measurable_ofReal.comp (hgam.measurable.comp ((Z.flow t).measurable.snd))
  have hc : ∀ z : Phase, Continuous (fun t : times T => ENNReal.ofReal (gamma (Z.flow t z).2)) := by
    intro z
    apply ENNReal.continuous_ofReal.comp
    apply hgam.comp
    have hp : ContinuousOn (fun u : ℝ => (Z.flow u z).2) (times T) := by
      intro u hu
      exact ((Z.momentum u hu z).continuousWithinAt.mono (fun v hv => hv.1))
    exact hp.domRestrict
  have hs := measurable_iSup_of_lowerSemicontinuous hm (fun z => (hc z).lowerSemicontinuous)
  have hs' : Measurable (fun z : Phase => ⨆ t : times T, ENNReal.ofReal (gamma (Z.flow t z).2)) := by
    convert hs using 1
    funext z
    simp only [iSup_apply]
  have heq : selectedLabels Z = {z : Phase | ENNReal.ofReal (2*gamma z.2) <
      ⨆ t : times T, ENNReal.ofReal (gamma (Z.flow t z).2)} := by
    ext z
    simp only [selectedLabels, Set.mem_ofPred_eq, lt_iSup_iff]
    constructor
    · rintro ⟨t, ht, hh⟩
      exact ⟨⟨t, ht⟩, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by unfold gamma bracket; positivity) |>.2 hh⟩
    · rintro ⟨t, hh⟩
      exact ⟨t, t.2, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by unfold gamma bracket; positivity)).1 hh⟩
  rw [heq]
  exact measurableSet_lt (ENNReal.measurable_ofReal.comp ((measurable_const.mul (hgam.measurable.comp measurable_snd)))) hs'

private theorem truncated_slice_measurable {W T f₀ f} (h₀ : InitialData W f₀)
    (Z : Characteristics .relativistic T f₀ f) (N t : ℝ) :
    Measurable (truncated Z N t) := by
  have hg : Continuous gamma := by unfold gamma bracket; fun_prop
  have hs : MeasurableSet (selectedLabels Z ∩ {z : Phase | gamma z.2 ≤ N}) :=
    (selected_measurable Z).inter (isClosed_le (hg.comp continuous_snd) continuous_const).measurableSet
  exact (h₀.1.continuous.measurable.indicator hs).comp (Z.flow t).symm.measurable

private theorem truncated_joint_measurable {W T f₀ f} (h₀ : InitialData W f₀)
    (Z : Characteristics .relativistic T f₀ f) (N : ℝ) :
    Measurable (fun q : times T × Phase => truncated Z N q.1 q.2) := by
  have hg : Continuous gamma := by unfold gamma bracket; fun_prop
  have hs : MeasurableSet (selectedLabels Z ∩ {z : Phase | gamma z.2 ≤ N}) :=
    (selected_measurable Z).inter (isClosed_le (hg.comp continuous_snd) continuous_const).measurableSet
  exact (h₀.1.continuous.measurable.indicator hs).comp (joint_inverse Z)

private theorem support {T f₀ f} (Z : Characteristics .relativistic T f₀ f)
    (S N t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) S) (x p : Space)
    (hne : truncated Z N t (x,p) ≠ 0) :
    ENNReal.ofReal (gamma p) ≤ ENNReal.ofReal N + energyIncrement Z S := by
  let q := (Z.flow t).symm (x,p)
  have hmem : q ∈ selectedLabels Z ∩ {z | gamma z.2 ≤ N} := by
    by_contra hh
    apply hne
    simp [truncated, population, q, Set.indicator_of_notMem hh]
  have hinc : ENNReal.ofReal (gamma p - gamma q.2) ≤ energyIncrement Z S := by
    unfold energyIncrement
    have hh : ENNReal.ofReal (gamma (Z.flow t q).2 - gamma q.2) ≤
        ⨆ z : Phase, ⨆ u : Set.Icc (0 : ℝ) S, ENNReal.ofReal (gamma (Z.flow u z).2 - gamma z.2) :=
      le_iSup_of_le q (le_iSup_of_le (⟨t, ht⟩ : Set.Icc (0 : ℝ) S) le_rfl)
    simpa [q] using hh
  have hq : gamma q.2 ≤ N := hmem.2
  calc
    ENNReal.ofReal (gamma p) ≤ ENNReal.ofReal (N + (gamma p - gamma q.2)) :=
      ENNReal.ofReal_le_ofReal (by linarith [hq])
    _ ≤ ENNReal.ofReal N + ENNReal.ofReal (gamma p - gamma q.2) := ENNReal.ofReal_add_le
    _ ≤ _ := by gcongr

private theorem momentum_bound {T f₀ f} (Z : Characteristics .relativistic T f₀ f)
    (S N t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) S) (hN : 1 ≤ N)
    (hinc : energyIncrement Z S ≤ ENNReal.ofReal N) (x p : Space)
    (hne : truncated Z N t (x,p) ≠ 0) : gamma p ≤ 2*N := by
  have h := (support Z S N t ht x p hne).trans (add_le_add_right hinc _)
  rw [← ENNReal.ofReal_add (by linarith : 0 ≤ N) (by linarith : 0 ≤ N)] at h
  have h' := (ENNReal.ofReal_le_ofReal_iff (by linarith : 0 ≤ N+N)).1 h
  linarith

private theorem truncated_pointwise_bound (W : Weights) (f₀ : Phase → ℝ) (T : ℝ)
    (f : Distribution) (h₀ : InitialData W f₀)
    (hf : LocalClassical W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ times T, ∀ x p,
      0 ≤ truncated Z N t (x,p) ∧ truncated Z N t (x,p) ≤ C := by
  let a : ℝ := (1 + min W.a 2) / 2
  have hmin : (1 : ℝ) < min W.a 2 := lt_min W.a_gt (by norm_num)
  have ha : 1 < a := by dsimp [a]; linarith
  have ha' : a ≤ min W.a 2 := by dsimp [a]; linarith
  obtain ⟨C, hC, hfbound⟩ := (HFM.Evolution.lemma_4_1 W f₀ T f h₀ hf a ha ha').1
  refine ⟨C, hC, ?_⟩
  intro t ht x p
  let q := (Z.flow t).symm (x,p)
  have hw : wZero a x ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · unfold bracket
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])
    · linarith
  have hft : f t (x,p) ≤ C := (hfbound t ht x p).trans (by nlinarith)
  have heq : f t (x,p) = f₀ q := by
    simpa [q] using Z.transport t ht q
  by_cases hq : q ∈ selectedLabels Z ∩ {z | gamma z.2 ≤ N}
  · simpa [truncated, population, q, hq, ← heq] using
      (show 0 ≤ f t (x,p) ∧ f t (x,p) ≤ C from ⟨hf.nonneg t ht _, hft⟩)
  · simp [truncated, population, q, hq, hC]

private theorem truncated_density_bound (W : Weights) (f₀ : Phase → ℝ) (T : ℝ)
    (f : Distribution) (h₀ : InitialData W f₀)
    (hf : LocalClassical W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (S N : ℝ)
    (hS : S ∈ times T) (hN : 1 ≤ N)
    (hinc : energyIncrement Z S ≤ ENNReal.ofReal N) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Set.Icc (0 : ℝ) S, ∀ x,
      Integrable (fun p : Space => truncated Z N t (x,p)) ∧
      0 ≤ density (truncated Z N) t x ∧ density (truncated Z N) t x ≤ D := by
  obtain ⟨C, hC, hbound⟩ := truncated_pointwise_bound W f₀ T f h₀ hf Z (N := N)
  let K : Set Space := Metric.closedBall 0 (2*N)
  let M : Space → ℝ := K.indicator (fun _ => C)
  have hM : Integrable M :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  refine ⟨∫ p, M p, integral_nonneg (fun p => by
    by_cases hp : p ∈ K <;> simp [M, hp, hC]), ?_⟩
  intro t ht x
  have htt : t ∈ times T := ⟨ht.1, ht.2.trans_lt hS.2⟩
  have hmeas : Measurable (fun p : Space => truncated Z N t (x,p)) :=
    (truncated_slice_measurable h₀ Z N t).comp (measurable_const.prodMk measurable_id)
  have hdom (p : Space) : 0 ≤ truncated Z N t (x,p) ∧ truncated Z N t (x,p) ≤ M p := by
    obtain ⟨hn, hb⟩ := hbound t htt x p
    by_cases hp : p ∈ K
    · simpa [M, hp] using And.intro hn hb
    · have hz : truncated Z N t (x,p) = 0 := by
        by_contra hne
        have hg := momentum_bound Z S N t ht hN hinc x p hne
        have hp' : ‖p‖ ≤ gamma p := by
          unfold gamma bracket
          have hs := Real.sq_sqrt (show 0 ≤ 1 + ‖p‖^2 by positivity)
          have hn' := Real.sqrt_nonneg (1 + ‖p‖^2)
          nlinarith [norm_nonneg p]
        apply hp
        simpa [K, Metric.mem_closedBall, dist_zero_right] using hp'.trans hg
      simp [hz, M, hp]
  have hi : Integrable (fun p : Space => truncated Z N t (x,p)) := by
    apply hM.mono' hmeas.aestronglyMeasurable
    filter_upwards [] with p
    rw [Real.norm_eq_abs, abs_of_nonneg (hdom p).1]
    exact (hdom p).2
  refine ⟨hi, ?_, ?_⟩
  · exact integral_nonneg (fun p => (hdom p).1)
  · exact integral_mono hi hM (fun p => (hdom p).2)

private theorem truncated_current_bound (W : Weights) (f₀ : Phase → ℝ) (T : ℝ)
    (f : Distribution) (h₀ : InitialData W f₀)
    (hf : LocalClassical W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (S N : ℝ)
    (hS : S ∈ times T) (hN : 1 ≤ N)
    (hinc : energyIncrement Z S ≤ ENNReal.ofReal N) :
    ∀ t ∈ Set.Icc (0 : ℝ) S, ∀ x,
      Integrable (fun p : Space => truncated Z N t (x,p) • velocity .relativistic p) ∧
      ‖current (truncated Z N) t x‖ ≤ density (truncated Z N) t x := by
  obtain ⟨D, hD, hdensity⟩ := truncated_density_bound W f₀ T f h₀ hf Z S N hS hN hinc
  obtain ⟨C, hC, hbound⟩ := truncated_pointwise_bound W f₀ T f h₀ hf Z (N := N)
  intro t ht x
  have htt : t ∈ times T := ⟨ht.1, ht.2.trans_lt hS.2⟩
  have hi := (hdensity t ht x).1
  have hv : Continuous (velocity .relativistic) := by
    unfold velocity gamma bracket
    exact ((Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))).inv₀
      (fun p => ne_of_gt (Real.sqrt_pos.mpr (by change 0 < 1 + ‖p‖ ^ 2; positivity)))).smul continuous_id
  have hm : AEStronglyMeasurable (fun p : Space => truncated Z N t (x,p) • velocity .relativistic p) volume :=
    hi.aestronglyMeasurable.smul hv.aestronglyMeasurable
  have hpoint (p : Space) : ‖truncated Z N t (x,p) • velocity .relativistic p‖ ≤ truncated Z N t (x,p) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hbound t htt x p).1]
    nlinarith [F04Velocity.norm_velocity_relativistic_le_one p, (hbound t htt x p).1]
  refine ⟨hi.mono' hm (Filter.Eventually.of_forall hpoint), ?_⟩
  change ‖∫ p : Space, truncated Z N t (x,p) • velocity .relativistic p‖ ≤ ∫ p : Space, truncated Z N t (x,p)
  exact norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall hpoint)

private theorem reassoc_measurable {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] :
    Measurable (fun q : (α × β) × γ => (q.1.1, (q.1.2, q.2))) := by
  exact measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)

private theorem measurable_integrate_reassoc {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (ν : Measure γ) [SFinite ν]
    (F : α × (β × γ) → ℝ) (hF : Measurable F) :
    Measurable (fun q : α × β => ∫ z, F (q.1, (q.2, z)) ∂ν) := by
  have hm : Measurable (fun q : (α × β) × γ => F (q.1.1, (q.1.2, q.2))) :=
    hF.comp reassoc_measurable
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

private theorem measurable_integrate_reassoc_space {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (ν : Measure γ) [SFinite ν]
    (F : α × (β × γ) → Space) (hF : Measurable F) :
    Measurable (fun q : α × β => ∫ z, F (q.1, (q.2, z)) ∂ν) := by
  have hm : Measurable (fun q : (α × β) × γ => F (q.1.1, (q.1.2, q.2))) :=
    hF.comp reassoc_measurable
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

private theorem truncated_density_joint_measurable {W T f₀ f} (h₀ : InitialData W f₀)
    (Z : Characteristics .relativistic T f₀ f) (N : ℝ) :
    Measurable (fun q : times T × Space => density (truncated Z N) q.1 q.2) := by
  exact measurable_integrate_reassoc (volume : Measure Space)
    (fun q : times T × Phase => truncated Z N q.1 q.2)
    (truncated_joint_measurable h₀ Z N)

private theorem truncated_current_joint_measurable {W T f₀ f} (h₀ : InitialData W f₀)
    (Z : Characteristics .relativistic T f₀ f) (N : ℝ) :
    Measurable (fun q : times T × Space => current (truncated Z N) q.1 q.2) := by
  have hv : Continuous (velocity .relativistic) := by
    unfold velocity gamma bracket
    exact ((Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))).inv₀
      (fun p => ne_of_gt (Real.sqrt_pos.mpr (by change 0 < 1 + ‖p‖ ^ 2; positivity)))).smul continuous_id
  have hm : Measurable (fun q : times T × Phase =>
      truncated Z N q.1 q.2 • velocity .relativistic q.2.2) :=
    (truncated_joint_measurable h₀ Z N).smul (hv.measurable.comp measurable_snd.snd)
  exact measurable_integrate_reassoc_space (volume : Measure Space)
    (fun q : times T × Phase => truncated Z N q.1 q.2 • velocity .relativistic q.2.2) hm

private theorem local_inverse_kernel_integrable :
    Integrable ((Metric.ball (0 : Space) 2).indicator (fun r : Space => ‖r‖⁻¹)) := by
  have h := (HFM.Static.local_inverse_power_integrable 1 (by norm_num) (by norm_num) 2)
  have hi := h.integrable_indicator measurableSet_ball
  simpa only [Real.rpow_neg (norm_nonneg _), Real.rpow_one] using hi

private theorem local_inverse_square_kernel_integrable :
    Integrable ((Metric.ball (0 : Space) 2).indicator (fun r : Space => (‖r‖^2)⁻¹)) := by
  have h := (HFM.Static.local_inverse_power_integrable 2 (by norm_num) (by norm_num) 2)
  have hi := h.integrable_indicator measurableSet_ball
  simpa only [Real.rpow_neg (norm_nonneg _), Real.rpow_two] using hi


#print axioms joint_flow
#print axioms truncated_slice_measurable
#print axioms truncated_joint_measurable
#print axioms momentum_bound
#print axioms truncated_pointwise_bound
#print axioms truncated_density_bound
#print axioms truncated_current_bound
#print axioms truncated_density_joint_measurable
#print axioms truncated_current_joint_measurable
#print axioms local_inverse_kernel_integrable
#print axioms local_inverse_square_kernel_integrable
end HFM.Evolution.Remaining

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace HFM.Evolution.Remaining

/-- This bound includes the diagonal `r=0`, where division is zero. -/
private theorem stress_kernel_majorant (χ : Cutoff) (D a b : ℝ)
    (hD : 0 ≤ D) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haD : a ≤ D) (hbD : b ≤ D) (r : Space) (i j : Fin 3) :
    ‖χ.chi ‖r‖ / ‖r‖^3 * a * b * r i * r j‖ ≤
      D^2 * (Metric.ball (0 : Space) 2).indicator (fun u => ‖u‖⁻¹) r := by
  by_cases hr : r = 0
  · simp [hr]
  have hn : 0 < ‖r‖ := norm_pos_iff.mpr hr
  by_cases hr2 : 2 ≤ ‖r‖
  · rw [χ.zero _ hr2]
    simp only [zero_div, zero_mul, norm_zero]
    exact mul_nonneg (sq_nonneg D) (Set.indicator_nonneg (fun u _ => inv_nonneg.mpr (norm_nonneg u)) r)
  have hball : r ∈ Metric.ball (0 : Space) 2 := by
    simpa [Metric.mem_ball, dist_zero_right] using lt_of_not_ge hr2
  rw [Set.indicator_of_mem hball]
  have hab : a*b ≤ D^2 := by nlinarith [mul_le_mul haD hbD hb hD]
  have hchi0 : 0 ≤ χ.chi ‖r‖ / ‖r‖^3 :=
    div_nonneg (χ.nonneg _ (norm_nonneg r)) (by positivity)
  have hc : 0 ≤ χ.chi ‖r‖ / ‖r‖^3 * a * b := by positivity
  calc
    ‖χ.chi ‖r‖ / ‖r‖^3 * a * b * r i * r j‖ =
        (χ.chi ‖r‖ / ‖r‖^3 * a * b) * (‖r i‖ * ‖r j‖) := by
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hchi0,
        abs_of_nonneg ha, abs_of_nonneg hb]
      ring
    _ ≤ (χ.chi ‖r‖ / ‖r‖^3 * a * b) * (‖r‖ * ‖r‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (PiLp.norm_apply_le r i) (PiLp.norm_apply_le r j)
          (norm_nonneg _) (norm_nonneg _)) hc
    _ = χ.chi ‖r‖ * (a*b) * ‖r‖⁻¹ := by
      have hne : ‖r‖ ≠ 0 := ne_of_gt hn
      field_simp
    _ ≤ 1 * D^2 * ‖r‖⁻¹ := by
      gcongr
      · exact χ.le_one _ (norm_nonneg r)
    _ = _ := by ring

private theorem stress_entry_uniform_bound (χ : Cutoff) (g : Distribution)
    (D : ℝ) (hD : 0 ≤ D) (t : ℝ)
    (hd : ∀ x, 0 ≤ density g t x ∧ density g t x ≤ D)
    (x : Space) (i j : Fin 3)
    (hkernel : Integrable ((Metric.ball (0 : Space) 2).indicator
      (fun r : Space => ‖r‖⁻¹))) :
    ‖bondStress χ g t x i j‖ ≤ (1/2 : ℝ) *
      (D^2 * ∫ r : Space, (Metric.ball (0 : Space) 2).indicator (fun u => ‖u‖⁻¹) r) := by
  let K : Space → ℝ := (Metric.ball (0 : Space) 2).indicator (fun u => ‖u‖⁻¹)
  let C : ℝ := D^2 * ∫ r : Space, K r
  have hc : ∀ θ : ℝ,
      ‖∫ r : Space, χ.chi ‖r‖ / ‖r‖^3 * density g t (x-θ • r) *
        density g t (x+(1-θ) • r) * r i * r j‖ ≤ C := by
    intro θ
    have hh := norm_integral_le_of_norm_le (hkernel.const_mul (D^2))
      (Eventually.of_forall (fun r => stress_kernel_majorant χ D
        (density g t (x-θ • r)) (density g t (x+(1-θ) • r)) hD
        (hd _).1 (hd _).1 (hd _).2 (hd _).2 r i j))
    simpa only [integral_const_mul] using hh
  change ‖(1/2 : ℝ) * _‖ ≤ _
  rw [norm_mul]
  have h := norm_integral_le_of_norm_le_const
    (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
    (Eventually.of_forall hc)
  have hm : (volume.restrict (Set.Icc (0 : ℝ) 1)).real Set.univ = 1 := by
    simp [Measure.real, Real.volume_Icc]
  rw [hm, mul_one] at h
  norm_num only [Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

end HFM.Evolution.Remaining

namespace HFM.Evolution.Remaining

private theorem unit_norm_le (r : Space) : ‖unit r‖ ≤ 1 := by
  by_cases hr : r = 0
  · simp [unit, HFM.Static.unit, hr]
  · simp [unit, HFM.Static.unit, norm_smul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg r)),
      norm_ne_zero_iff.mpr hr]

private theorem bond_flux_vector_majorant (θ a b D : ℝ) (u v r : Space)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hD : 0 ≤ D)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (haD : a ≤ D) (hbD : b ≤ D)
    (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ b) :
    ‖(((1-θ)*b) • u + (θ*a) • v) +
      inner ℝ (unit r) (((1-θ)*b) • u + (θ*a) • v) • unit r‖ ≤ 2*D^2 := by
  let J := ((1-θ)*b) • u + (θ*a) • v
  have hab : a*b ≤ D^2 := by nlinarith [mul_le_mul haD hbD hb hD]
  have hJ : ‖J‖ ≤ D^2 := by
    calc
      ‖J‖ ≤ ‖((1-θ)*b) • u‖ + ‖(θ*a) • v‖ := norm_add_le _ _
      _ = ((1-θ)*b)*‖u‖ + (θ*a)*‖v‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hθ.2) hb),
          abs_of_nonneg (mul_nonneg hθ.1 ha)]
      _ ≤ ((1-θ)*b)*a + (θ*a)*b := by
        exact add_le_add (mul_le_mul_of_nonneg_left hu (mul_nonneg (sub_nonneg.mpr hθ.2) hb))
          (mul_le_mul_of_nonneg_left hv (mul_nonneg hθ.1 ha))
      _ = a*b := by ring
      _ ≤ D^2 := hab
  have hn := unit_norm_le r
  have hip : ‖inner ℝ (unit r) J‖ ≤ ‖J‖ := by
    exact (norm_inner_le_norm _ _).trans (by nlinarith [norm_nonneg J])
  calc
    ‖J + inner ℝ (unit r) J • unit r‖ ≤ ‖J‖ + ‖inner ℝ (unit r) J • unit r‖ := norm_add_le _ _
    _ = ‖J‖ + ‖inner ℝ (unit r) J‖ * ‖unit r‖ := by rw [norm_smul]
    _ ≤ ‖J‖ + ‖J‖ := by
      calc
        _ ≤ ‖J‖ + (‖J‖ * ‖unit r‖) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hip (norm_nonneg (unit r)))
        _ ≤ ‖J‖ + (‖J‖ * 1) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hn (norm_nonneg J))
        _ = ‖J‖ + ‖J‖ := by simp
    _ ≤ 2*D^2 := by nlinarith

end HFM.Evolution.Remaining

namespace HFM.Evolution.Remaining

private theorem compact_test_product_integrable
    (A ψ : ℝ × Space → ℝ) (S C : ℝ)
    (hA : Measurable A) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (htψ : Function.support ψ ⊆ {q | q.1 ∈ Set.Icc (0 : ℝ) S})
    (hbound : ∀ q : ℝ × Space, q.1 ∈ Set.Icc (0 : ℝ) S → ‖A q‖ ≤ C) :
    Integrable (fun q => A q * ψ q) := by
  obtain ⟨B,hB⟩ := hcψ.exists_bound_of_continuous hψ
  have hC : 0 ≤ |C| := abs_nonneg C
  have hmajor : Integrable (fun q : ℝ × Space => |C| * ‖ψ q‖) :=
    (hψ.integrable_of_hasCompactSupport hcψ).norm.const_mul _
  apply hmajor.mono' ((hA.mul hψ.measurable).aestronglyMeasurable)
  filter_upwards [] with q
  by_cases hq : ψ q = 0
  · simp [hq]
  · have ht : q.1 ∈ Set.Icc (0 : ℝ) S := htψ hq
    change ‖A q * ψ q‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hbound q ht).trans (le_abs_self C)) (norm_nonneg _)

end HFM.Evolution.Remaining

namespace HFM.Evolution.Remaining

private theorem time_test_derivative_properties (S : ℝ) (φ : ℝ × Space → ℝ)
    (hφ : testFunction S φ) :
    Continuous (fun q : ℝ × Space => deriv (fun t => φ (t,q.2)) q.1) ∧
    HasCompactSupport (fun q : ℝ × Space => deriv (fun t => φ (t,q.2)) q.1) ∧
    Function.support (fun q : ℝ × Space => deriv (fun t => φ (t,q.2)) q.1) ⊆
      {q | q.1 ∈ Set.Icc (0 : ℝ) S} := by
  have heq (q : ℝ × Space) : deriv (fun t => φ (t,q.2)) q.1 =
      fderiv ℝ φ q (1,0) := by
    have hA := (hφ.1.differentiable (by norm_num) q).hasFDerivAt
    exact (hA.comp_hasDerivAt q.1
      ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
  have hs : Function.support (fun q : ℝ × Space => deriv (fun t => φ (t,q.2)) q.1) ⊆
      tsupport φ := by
    intro q hq
    by_contra hn
    have hzero := fderiv_of_notMem_tsupport (𝕜 := ℝ) hn
    change deriv (fun t => φ (t,q.2)) q.1 ≠ 0 at hq
    rw [heq, hzero] at hq
    exact hq rfl
  refine ⟨?_, hφ.2.1.mono' hs, ?_⟩
  · simp_rw [heq]
    exact (hφ.1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  · intro q hq
    have ht := hφ.2.2 (hs hq)
    exact ⟨ht.1.le, ht.2.le⟩

end HFM.Evolution.Remaining

namespace HFM.Evolution.Remaining

private theorem near_field_uniform_bound (χ : Cutoff) (g : Distribution)
    (D : ℝ) (hD : 0 ≤ D) (t : ℝ)
    (hd : ∀ x, 0 ≤ density g t x ∧ density g t x ≤ D)
    (hkernel : Integrable ((Metric.ball (0 : Space) 2).indicator
      (fun r : Space => (‖r‖^2)⁻¹))) (x : Space) :
    ‖nearField χ g t x‖ ≤ D *
      ∫ r : Space, (Metric.ball (0 : Space) 2).indicator (fun u => (‖u‖^2)⁻¹) r := by
  let K : Space → ℝ := (Metric.ball (0 : Space) 2).indicator (fun u => (‖u‖^2)⁻¹)
  have hcoul (r : Space) : ‖coulomb r‖ = (‖r‖^2)⁻¹ := by
    by_cases hr : r = 0
    · simp [coulomb, hr]
    · have hn : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
      simp only [coulomb, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg r) 3))]
      field_simp
  have hi : Integrable (fun y : Space => D * K (x-y)) :=
    (hkernel.comp_sub_left x).const_mul D
  have hb (y : Space) : ‖(χ.chi ‖x-y‖ * density g t y) • coulomb (x-y)‖ ≤ D*K (x-y) := by
    by_cases hh : 2 ≤ ‖x-y‖
    · rw [χ.zero _ hh]
      simp only [zero_mul, zero_smul, norm_zero]
      exact mul_nonneg hD (Set.indicator_nonneg (fun u _ => inv_nonneg.mpr (sq_nonneg ‖u‖)) _)
    · have hm : x-y ∈ Metric.ball (0 : Space) 2 := by
        simpa [Metric.mem_ball,dist_zero_right] using lt_of_not_ge hh
      rw [norm_smul, hcoul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (χ.nonneg _ (norm_nonneg _)) (hd y).1)]
      dsimp only [K]
      rw [Set.indicator_of_mem hm]
      gcongr
      calc
        χ.chi ‖x-y‖ * density g t y ≤ 1 * D :=
          mul_le_mul (χ.le_one _ (norm_nonneg _)) (hd y).2 (hd y).1 (by norm_num)
        _ = D := one_mul _
  have hh := norm_integral_le_of_norm_le hi (Eventually.of_forall hb)
  change ‖∫ y : Space, _‖ ≤ _
  convert hh using 1
  rw [integral_const_mul, integral_sub_left_eq_self]

end HFM.Evolution.Remaining

namespace HFM.Evolution.Remaining

private theorem test_product_sum_integrable
    (A B C D ψ dtψ : ℝ × Space → ℝ)
    (hA : Integrable (fun q => A q * dtψ q))
    (hB : Integrable B)
    (hC : Integrable (fun q => C q * ψ q))
    (hD : Integrable (fun q => D q * ψ q)) :
    Integrable (fun q => A q * dtψ q + B q + (-C q + D q)*ψ q) := by
  have h := (hA.add hB).add (hC.neg.add hD)
  exact h.congr (Eventually.of_forall (fun q => by dsimp; ring))

end HFM.Evolution.Remaining

namespace HFM.Evolution.Remaining

private theorem energy_uniform_bound (χ : Cutoff) (g : Distribution)
    (D : ℝ) (hD : 0 ≤ D) (t : ℝ)
    (hd : ∀ x, 0 ≤ density g t x ∧ density g t x ≤ D)
    (hkernel : Integrable ((Metric.ball (0 : Space) 2).indicator
      (fun r : Space => ‖r‖⁻¹))) (x : Space) :
    ‖bondEnergy χ g t x‖ ≤ 3 * ((1/2 : ℝ) *
      (D^2 * ∫ r : Space, (Metric.ball (0 : Space) 2).indicator (fun u => ‖u‖⁻¹) r)) := by
  unfold bondEnergy trace
  calc
    ‖∑ i : Fin 3, bondStress χ g t x i i‖ ≤ ∑ i : Fin 3, ‖bondStress χ g t x i i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, (1/2 : ℝ) * (D^2 * ∫ r : Space,
        (Metric.ball (0 : Space) 2).indicator (fun u => ‖u‖⁻¹) r) := by
      exact Finset.sum_le_sum (fun i _ => stress_entry_uniform_bound χ g D hD t hd x i i hkernel)
    _ = _ := by simp

end HFM.Evolution.Remaining

namespace HFM.Evolution.Remaining

private theorem bond_flux_kernel_majorant (χ : Cutoff) (θ a b D : ℝ) (u v r : Space)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hD : 0 ≤ D)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (haD : a ≤ D) (hbD : b ≤ D)
    (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ b) :
    ‖(χ.chi ‖r‖ / ‖r‖) •
      ((((1-θ)*b) • u + (θ*a) • v) +
        inner ℝ (unit r) (((1-θ)*b) • u + (θ*a) • v) • unit r)‖ ≤
      (2*D^2) * (Metric.ball (0 : Space) 2).indicator (fun w => ‖w‖⁻¹) r := by
  by_cases hr : r = 0
  · simp [hr]
  by_cases hr2 : 2 ≤ ‖r‖
  · rw [χ.zero _ hr2]
    simp only [zero_div,zero_smul,norm_zero]
    exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => by positivity) _)
  have hm : r ∈ Metric.ball (0 : Space) 2 := by
    simpa [Metric.mem_ball,dist_zero_right] using lt_of_not_ge hr2
  rw [Set.indicator_of_mem hm, norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (χ.nonneg _ (norm_nonneg r)) (norm_nonneg r))]
  calc
    _ ≤ (1 / ‖r‖) * (2*D^2) :=
      mul_le_mul (div_le_div_of_nonneg_right (χ.le_one _ (norm_nonneg r)) (norm_nonneg r))
        (bond_flux_vector_majorant θ a b D u v r hθ hD ha hb haD hbD hu hv)
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

end HFM.Evolution.Remaining

namespace HFM.Evolution.Remaining

private theorem flux_uniform_bound (χ : Cutoff) (g : Distribution)
    (D : ℝ) (hD : 0 ≤ D) (t : ℝ)
    (hd : ∀ x, 0 ≤ density g t x ∧ density g t x ≤ D)
    (hj : ∀ x, ‖current g t x‖ ≤ density g t x)
    (hkernel : Integrable ((Metric.ball (0 : Space) 2).indicator
      (fun r : Space => ‖r‖⁻¹))) (x : Space) :
    ‖bondFlux χ g t x‖ ≤ (1/2 : ℝ) *
      ((2*D^2) * ∫ r : Space, (Metric.ball (0 : Space) 2).indicator (fun u => ‖u‖⁻¹) r) := by
  let C := (2*D^2) * ∫ r : Space,
    (Metric.ball (0 : Space) 2).indicator (fun u => ‖u‖⁻¹) r
  have hc : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖∫ r : Space,
        let J := ((1-θ)*density g t (x+(1-θ) • r)) • current g t (x-θ • r) +
          (θ*density g t (x-θ • r)) • current g t (x+(1-θ) • r)
        (χ.chi ‖r‖ / ‖r‖) • (J + (inner ℝ (unit r) J) • unit r)‖ ≤ C := by
    intro θ hθ
    have hh := norm_integral_le_of_norm_le (hkernel.const_mul (2*D^2))
      (Eventually.of_forall (fun r => bond_flux_kernel_majorant χ θ
        (density g t (x-θ • r)) (density g t (x+(1-θ) • r)) D
        (current g t (x-θ • r)) (current g t (x+(1-θ) • r)) r hθ hD
        (hd _).1 (hd _).1 (hd _).2 (hd _).2 (hj _) (hj _)))
    simpa only [integral_const_mul] using hh
  unfold bondFlux
  rw [norm_smul]
  have h := norm_integral_le_of_norm_le_const
    (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hc))
  have hm : (volume.restrict (Set.Icc (0 : ℝ) 1)).real Set.univ = 1 := by
    simp [Measure.real, Real.volume_Icc]
  rw [hm,mul_one] at h
  norm_num only [Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

end HFM.Evolution.Remaining

namespace HFM.Evolution.Remaining

private theorem cutoff_derivative_bound (χ : Cutoff) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r, 0 ≤ r → ‖deriv χ.chi r‖ ≤ M := by
  have hc : ContDiff ℝ 2 χ.chi := χ.smooth.of_le
    (by change ((2 : ℕ∞) : WithTop ℕ∞) ≤ _; exact WithTop.coe_le_coe.mpr le_top)
  have hd : Continuous (deriv χ.chi) := hc.continuous_deriv (by norm_num)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hd.continuousOn
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro r hr
  by_cases hr2 : r ≤ 2
  · exact (hM r ⟨hr,hr2⟩).trans (le_max_left _ _)
  · have he : χ.chi =ᶠ[𝓝 r] (fun _ => (0 : ℝ)) := by
      filter_upwards [eventually_gt_nhds (lt_of_not_ge hr2)] with s hs
      exact χ.zero s hs.le
    rw [he.deriv_eq,deriv_const,norm_zero]
    exact le_max_right _ _

private theorem cutoff_derivative_zero (χ : Cutoff) (r : ℝ) (hr : 2 ≤ r) :
    deriv χ.chi r = 0 := by
  have hd : Continuous (deriv χ.chi) := χ.smooth.continuous_deriv (by norm_num)
  by_cases hh : r = 2
  · subst r
    have hz : ∀ s ∈ Set.Ioi (2 : ℝ), deriv χ.chi s = 0 := by
      intro s hs
      have he : χ.chi =ᶠ[𝓝 s] (fun _ => (0 : ℝ)) := by
        filter_upwards [eventually_gt_nhds hs] with u hu
        exact χ.zero u hu.le
      rw [he.deriv_eq,deriv_const]
    exact (closure_minimal hz (isClosed_eq hd continuous_const))
      (by simp [closure_Ioi])
  · have he : χ.chi =ᶠ[𝓝 r] (fun _ => (0 : ℝ)) := by
      filter_upwards [eventually_gt_nhds (lt_of_le_of_ne hr (Ne.symm hh))] with u hu
      exact χ.zero u hu.le
    rw [he.deriv_eq,deriv_const]

end HFM.Evolution.Remaining

namespace HFM.Evolution.Remaining

private theorem error_vector_majorant (a b D : ℝ) (u v r : Space)
    (hD : 0 ≤ D) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haD : a ≤ D) (hbD : b ≤ D) (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ b) :
    ‖inner ℝ (unit r) (a • v - b • u)‖ ≤ 2*D^2 := by
  have hab : a*b ≤ D^2 := by nlinarith [mul_le_mul haD hbD hb hD]
  calc
    ‖inner ℝ (unit r) (a • v - b • u)‖ ≤ ‖unit r‖ * ‖a • v - b • u‖ := norm_inner_le_norm _ _
    _ ≤ 1 * ‖a • v - b • u‖ := mul_le_mul_of_nonneg_right (unit_norm_le r) (norm_nonneg _)
    _ ≤ ‖a • v‖ + ‖b • u‖ := by simpa using norm_sub_le (a • v) (b • u)
    _ = a*‖v‖ + b*‖u‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg ha,abs_of_nonneg hb]
    _ ≤ a*b + b*a := by gcongr
    _ ≤ 2*D^2 := by nlinarith

private theorem bond_error_kernel_majorant (χ : Cutoff) (a b D M : ℝ) (u v r : Space)
    (hD : 0 ≤ D) (hM : 0 ≤ M)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (haD : a ≤ D) (hbD : b ≤ D)
    (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ b)
    (hdχ : ‖deriv χ.chi ‖r‖‖ ≤ M) :
    ‖deriv χ.chi ‖r‖ / ‖r‖ * inner ℝ (unit r) (a • v - b • u)‖ ≤
      (M*(2*D^2)) * (Metric.ball (0 : Space) 2).indicator (fun w => ‖w‖⁻¹) r := by
  by_cases hr2 : 2 ≤ ‖r‖
  · rw [cutoff_derivative_zero χ _ hr2]
    simp only [zero_div,zero_mul,norm_zero]
    exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => by positivity) _)
  · have hm : r ∈ Metric.ball (0 : Space) 2 := by
      simpa [Metric.mem_ball,dist_zero_right] using lt_of_not_ge hr2
    rw [Set.indicator_of_mem hm,norm_mul,norm_div,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg r)]
    calc
      _ ≤ (M / ‖r‖) * (2*D^2) :=
        mul_le_mul (div_le_div_of_nonneg_right hdχ (norm_nonneg r))
          (error_vector_majorant a b D u v r hD ha hb haD hbD hu hv)
          (norm_nonneg _) (by positivity)
      _ = _ := by ring

end HFM.Evolution.Remaining

namespace HFM.Evolution.Remaining

private theorem error_uniform_bound (χ : Cutoff) (g : Distribution)
    (D M : ℝ) (hD : 0 ≤ D) (hM : 0 ≤ M) (t : ℝ)
    (hd : ∀ x, 0 ≤ density g t x ∧ density g t x ≤ D)
    (hj : ∀ x, ‖current g t x‖ ≤ density g t x)
    (hdχ : ∀ r, 0 ≤ r → ‖deriv χ.chi r‖ ≤ M)
    (hkernel : Integrable ((Metric.ball (0 : Space) 2).indicator
      (fun r : Space => ‖r‖⁻¹))) (x : Space) :
    ‖bondError χ g t x‖ ≤ (1/2 : ℝ) *
      ((M*(2*D^2)) * ∫ r : Space, (Metric.ball (0 : Space) 2).indicator (fun u => ‖u‖⁻¹) r) := by
  let C := (M*(2*D^2)) * ∫ r : Space,
    (Metric.ball (0 : Space) 2).indicator (fun u => ‖u‖⁻¹) r
  have hc : ∀ θ : ℝ,
      ‖∫ r : Space, deriv χ.chi ‖r‖ / ‖r‖ * inner ℝ (unit r)
        (density g t (x-θ • r) • current g t (x+(1-θ) • r) -
          density g t (x+(1-θ) • r) • current g t (x-θ • r))‖ ≤ C := by
    intro θ
    have hh := norm_integral_le_of_norm_le (hkernel.const_mul (M*(2*D^2)))
      (Eventually.of_forall (fun r => bond_error_kernel_majorant χ
        (density g t (x-θ • r)) (density g t (x+(1-θ) • r)) D M
        (current g t (x-θ • r)) (current g t (x+(1-θ) • r)) r hD hM
        (hd _).1 (hd _).1 (hd _).2 (hd _).2 (hj _) (hj _)
        (hdχ _ (norm_nonneg r))))
    simpa only [integral_const_mul] using hh
  unfold bondError
  rw [norm_mul]
  have h := norm_integral_le_of_norm_le_const
    (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) (Eventually.of_forall hc)
  have hm : (volume.restrict (Set.Icc (0 : ℝ) 1)).real Set.univ = 1 := by
    simp [Measure.real, Real.volume_Icc]
  rw [hm,mul_one] at h
  norm_num only [Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

end HFM.Evolution.Remaining

namespace HFM.Evolution.Remaining

set_option maxHeartbeats 5000000 in
private theorem spatial_test_component_properties (S : ℝ) (φ : ℝ × Space → ℝ)
    (hφ : testFunction S φ) (i : Fin 3) :
    Continuous (fun q : ℝ × Space => spatialGradient φ q.1 q.2 i) ∧
    HasCompactSupport (fun q : ℝ × Space => spatialGradient φ q.1 q.2 i) ∧
    Function.support (fun q : ℝ × Space => spatialGradient φ q.1 q.2 i) ⊆
      {q | q.1 ∈ Set.Icc (0 : ℝ) S} := by
  have heq (q : ℝ × Space) : spatialGradient φ q.1 q.2 i =
      fderiv ℝ φ q (0,basis i) := by
    have hA := (hφ.1.differentiable (by norm_num) q).hasFDerivAt
    have hz : HasFDerivAt (fun y : Space => φ (q.1,y))
        ((fderiv ℝ φ q).comp (ContinuousLinearMap.inr ℝ ℝ Space)) q.2 :=
      hA.comp _ (hasFDerivAt_prodMk_right _ _)
    change (WithLp.toLp 2 (fun j : Fin 3 =>
      fderiv ℝ (fun y => φ (q.1,y)) q.2 (basis j))) i = _
    rw [PiLp.toLp_apply]
    change (fderiv ℝ (fun y => φ (q.1,y)) q.2) (basis i) = _
    rw [hz.fderiv]
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  have hs : Function.support (fun q : ℝ × Space => spatialGradient φ q.1 q.2 i) ⊆
      tsupport φ := by
    intro q hq
    by_contra hn
    have hz := fderiv_of_notMem_tsupport (𝕜 := ℝ) hn
    change spatialGradient φ q.1 q.2 i ≠ 0 at hq
    rw [heq,hz] at hq
    exact hq rfl
  refine ⟨?_,hφ.2.1.mono' hs,?_⟩
  · simp_rw [heq]
    exact (hφ.1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  · intro q hq
    have ht := hφ.2.2 (hs hq)
    exact ⟨ht.1.le,ht.2.le⟩

end HFM.Evolution.Remaining

namespace HFM.Evolution.Remaining

set_option maxHeartbeats 5000000 in
private theorem clamped_truncated_measurable {W T f₀ f} (h₀ : InitialData W f₀)
    (Z : Characteristics .relativistic T f₀ f) (S N : ℝ) (hS : S ∈ times T) :
    Measurable (fun q : ℝ × Phase =>
      truncated Z N (max 0 (min q.1 S)) q.2) := by
  let c : ℝ → times T := fun t => ⟨max 0 (min t S),
    ⟨le_max_left _ _, (max_le hS.1 (min_le_right _ _)).trans_lt hS.2⟩⟩
  have hc0 : Measurable (fun t : ℝ => max 0 (min t S)) :=
    measurable_const.max (measurable_id.min measurable_const)
  have hc : Measurable c := hc0.subtype_mk
  have pullback (G : ℝ → Phase → ℝ)
      (hG : Measurable (fun q : times T × Phase => G q.1 q.2)) :
      Measurable (fun q : ℝ × Phase => G (max 0 (min q.1 S)) q.2) := by
    exact hG.comp ((hc.comp measurable_fst).prodMk measurable_snd)
  exact pullback (truncated Z N) (truncated_joint_measurable h₀ Z N)

private theorem clamped_density_measurable {W T f₀ f} (h₀ : InitialData W f₀)
    (Z : Characteristics .relativistic T f₀ f) (S N : ℝ) (hS : S ∈ times T) :
    Measurable (fun q : ℝ × Space =>
      density (truncated Z N) (max 0 (min q.1 S)) q.2) := by
  exact measurable_integrate_reassoc (volume : Measure Space)
    (fun q : ℝ × Phase => truncated Z N (max 0 (min q.1 S)) q.2)
    (clamped_truncated_measurable h₀ Z S N hS)

private theorem clamped_current_measurable {W T f₀ f} (h₀ : InitialData W f₀)
    (Z : Characteristics .relativistic T f₀ f) (S N : ℝ) (hS : S ∈ times T) :
    Measurable (fun q : ℝ × Space =>
      current (truncated Z N) (max 0 (min q.1 S)) q.2) := by
  have hv : Continuous (velocity .relativistic) := by
    unfold velocity gamma bracket
    exact ((Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))).inv₀
      (fun p => ne_of_gt (Real.sqrt_pos.mpr (by change 0 < 1 + ‖p‖ ^ 2; positivity)))).smul continuous_id
  exact measurable_integrate_reassoc_space (volume : Measure Space)
    (fun q : ℝ × Phase => truncated Z N (max 0 (min q.1 S)) q.2 • velocity .relativistic q.2.2)
    ((clamped_truncated_measurable h₀ Z S N hS).smul
      (hv.measurable.comp measurable_snd.snd))

end HFM.Evolution.Remaining

namespace HFM.Evolution.Remaining

private theorem measurable_density_pairs {g : Distribution}
    (hρ : Measurable (fun q : ℝ × Space => density g q.1 q.2)) :
    Measurable (fun q : (ℝ × Space) × (ℝ × Space) =>
      density g q.1.1 (q.1.2-q.2.1 • q.2.2)) ∧
    Measurable (fun q : (ℝ × Space) × (ℝ × Space) =>
      density g q.1.1 (q.1.2+(1-q.2.1) • q.2.2)) := by
  constructor
  · exact hρ.comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.sub (measurable_snd.fst.smul measurable_snd.snd)))
  · exact hρ.comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.add ((measurable_const.sub measurable_snd.fst).smul measurable_snd.snd)))

private theorem stress_entry_joint_measurable (χ : Cutoff) (g : Distribution)
    (hρ : Measurable (fun q : ℝ × Space => density g q.1 q.2)) (i j : Fin 3) :
    Measurable (fun q : ℝ × Space => bondStress χ g q.1 q.2 i j) := by
  obtain ⟨ha,hb⟩ := measurable_density_pairs hρ
  have hr : Measurable (fun q : (ℝ × Space) × (ℝ × Space) => ‖q.2.2‖) :=
    measurable_snd.snd.norm
  have hri : Measurable (fun q : (ℝ × Space) × (ℝ × Space) => q.2.2 i) := by fun_prop
  have hrj : Measurable (fun q : (ℝ × Space) × (ℝ × Space) => q.2.2 j) := by fun_prop
  have hm := (((((χ.smooth.continuous.measurable.comp hr).div (hr.pow_const 3)).mul ha).mul hb).mul hri).mul hrj
  have hint : Measurable (fun q : (ℝ × Space) × ℝ => ∫ r : Space,
      χ.chi ‖r‖ / ‖r‖^3 * density g q.1.1 (q.1.2-q.2 • r) *
        density g q.1.1 (q.1.2+(1-q.2) • r) * r i * r j) := by
    exact measurable_integrate_reassoc volume _ hm
  exact measurable_const.mul (hint.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Set.Icc (0 : ℝ) 1))).measurable

end HFM.Evolution.Remaining

namespace HFM.Evolution.Remaining

private theorem energy_joint_measurable (χ : Cutoff) (g : Distribution)
    (hρ : Measurable (fun q : ℝ × Space => density g q.1 q.2)) :
    Measurable (fun q : ℝ × Space => bondEnergy χ g q.1 q.2) := by
  unfold bondEnergy trace
  exact Finset.measurable_sum _ (fun i _ => stress_entry_joint_measurable χ g hρ i i)

private theorem near_field_joint_measurable (χ : Cutoff) (g : Distribution)
    (hρ : Measurable (fun q : ℝ × Space => density g q.1 q.2)) :
    Measurable (fun q : ℝ × Space => nearField χ g q.1 q.2) := by
  have hd : Measurable (fun q : (ℝ × Space) × Space => density g q.1.1 q.2) :=
    hρ.comp (measurable_fst.fst.prodMk measurable_snd)
  have hr : Measurable (fun q : (ℝ × Space) × Space => q.1.2-q.2) :=
    measurable_fst.snd.sub measurable_snd
  have hc : Measurable (fun q : (ℝ × Space) × Space => coulomb (q.1.2-q.2)) := by
    unfold coulomb
    exact (hr.norm.pow_const 3).inv.smul hr
  exact (((χ.smooth.continuous.measurable.comp hr.norm).mul hd).smul hc).stronglyMeasurable.integral_prod_right'.measurable

end HFM.Evolution.Remaining

namespace HFM.Evolution.Remaining

private theorem measurable_current_pairs {g : Distribution}
    (hj : Measurable (fun q : ℝ × Space => current g q.1 q.2)) :
    Measurable (fun q : (ℝ × Space) × (ℝ × Space) =>
      current g q.1.1 (q.1.2-q.2.1 • q.2.2)) ∧
    Measurable (fun q : (ℝ × Space) × (ℝ × Space) =>
      current g q.1.1 (q.1.2+(1-q.2.1) • q.2.2)) := by
  constructor
  · exact hj.comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.sub (measurable_snd.fst.smul measurable_snd.snd)))
  · exact hj.comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.add ((measurable_const.sub measurable_snd.fst).smul measurable_snd.snd)))

private theorem flux_joint_measurable (χ : Cutoff) (g : Distribution)
    (hρ : Measurable (fun q : ℝ × Space => density g q.1 q.2))
    (hj : Measurable (fun q : ℝ × Space => current g q.1 q.2)) :
    Measurable (fun q : ℝ × Space => bondFlux χ g q.1 q.2) := by
  obtain ⟨ha,hb⟩ := measurable_density_pairs hρ
  obtain ⟨hua,hub⟩ := measurable_current_pairs hj
  have hr : Measurable (fun q : (ℝ × Space) × (ℝ × Space) => q.2.2) := measurable_snd.snd
  have hunit : Measurable (fun q : (ℝ × Space) × (ℝ × Space) => unit q.2.2) :=
    hr.norm.inv.smul hr
  let J : (ℝ × Space) × (ℝ × Space) → Space := fun q =>
    ((1-q.2.1)*density g q.1.1 (q.1.2+(1-q.2.1) • q.2.2)) •
      current g q.1.1 (q.1.2-q.2.1 • q.2.2) +
    (q.2.1*density g q.1.1 (q.1.2-q.2.1 • q.2.2)) •
      current g q.1.1 (q.1.2+(1-q.2.1) • q.2.2)
  have hJ : Measurable J := by
    dsimp [J]
    exact (((measurable_const.sub measurable_snd.fst).mul hb).smul hua).add
      ((measurable_snd.fst.mul ha).smul hub)
  have hip : Measurable (fun q : (ℝ × Space) × (ℝ × Space) => inner ℝ (unit q.2.2) (J q)) :=
    (continuous_inner.measurable.comp (hunit.prodMk hJ))
  have hcoef : Measurable (fun q : (ℝ × Space) × (ℝ × Space) => χ.chi ‖q.2.2‖ / ‖q.2.2‖) :=
    (χ.smooth.continuous.measurable.comp hr.norm).div hr.norm
  have hipJ : Measurable (fun q : (ℝ × Space) × (ℝ × Space) =>
      inner ℝ (unit q.2.2) (J q)) := continuous_inner.measurable.comp (hunit.prodMk hJ)
  have hvec : Measurable (fun q : (ℝ × Space) × (ℝ × Space) =>
      J q + inner ℝ (unit q.2.2) (J q) • unit q.2.2) :=
    hJ.add (hipJ.smul hunit)
  have hm0 := hcoef.smul hvec
  have hint := measurable_integrate_reassoc_space volume _ hm0
  exact (measurable_const : Measurable (fun _ : ℝ × Space => (1/2 : ℝ))).smul
    (hint.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Set.Icc (0 : ℝ) 1))).measurable

end HFM.Evolution.Remaining

namespace HFM.Evolution.Remaining

private theorem error_joint_measurable (χ : Cutoff) (g : Distribution)
    (hρ : Measurable (fun q : ℝ × Space => density g q.1 q.2))
    (hj : Measurable (fun q : ℝ × Space => current g q.1 q.2)) :
    Measurable (fun q : ℝ × Space => bondError χ g q.1 q.2) := by
  obtain ⟨ha,hb⟩ := measurable_density_pairs hρ
  obtain ⟨hua,hub⟩ := measurable_current_pairs hj
  have hr : Measurable (fun q : (ℝ × Space) × (ℝ × Space) => q.2.2) := measurable_snd.snd
  have hunit : Measurable (fun q : (ℝ × Space) × (ℝ × Space) => unit q.2.2) :=
    hr.norm.inv.smul hr
  have hJ : Measurable (fun q : (ℝ × Space) × (ℝ × Space) =>
      density g q.1.1 (q.1.2-q.2.1 • q.2.2) • current g q.1.1 (q.1.2+(1-q.2.1) • q.2.2) -
      density g q.1.1 (q.1.2+(1-q.2.1) • q.2.2) • current g q.1.1 (q.1.2-q.2.1 • q.2.2)) := by
    exact (ha.smul hub).sub (hb.smul hua)
  have hip : Measurable (fun q : (ℝ × Space) × (ℝ × Space) => inner ℝ (unit q.2.2)
      (density g q.1.1 (q.1.2-q.2.1 • q.2.2) • current g q.1.1 (q.1.2+(1-q.2.1) • q.2.2) -
       density g q.1.1 (q.1.2+(1-q.2.1) • q.2.2) • current g q.1.1 (q.1.2-q.2.1 • q.2.2))) := by
    exact continuous_inner.measurable.comp (hunit.prodMk hJ)
  have hd : Continuous (deriv χ.chi) := χ.smooth.continuous_deriv (by norm_num)
  have hcoef : Measurable (fun q : (ℝ × Space) × (ℝ × Space) => deriv χ.chi ‖q.2.2‖ / ‖q.2.2‖) :=
    (hd.measurable.comp hr.norm).div hr.norm
  have hm := hcoef.mul hip
  have hint := measurable_integrate_reassoc volume _ hm
  exact measurable_const.mul (hint.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Set.Icc (0 : ℝ) 1))).measurable

end HFM.Evolution.Remaining

namespace HFM.Evolution.Remaining

private theorem clamp_eq_of_mem {S t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) S) :
    max 0 (min t S) = t := by
  calc
    max 0 (min t S) = max 0 t := congrArg (max 0) (min_eq_left ht.2)
    _ = t := max_eq_right ht.1

private theorem test_product_clamp_congr (S : ℝ) (F ψ : ℝ × Space → ℝ)
    (hψ : Function.support ψ ⊆ {q | q.1 ∈ Set.Icc (0 : ℝ) S}) :
    (fun q => F q * ψ q) =
      (fun q => F (max 0 (min q.1 S),q.2) * ψ q) := by
  funext q
  by_cases hz : ψ q = 0
  · simp [hz]
  · have hq : q ∈ Function.support ψ := hz
    have ht := hψ hq
    rw [clamp_eq_of_mem ht]

end HFM.Evolution.Remaining

namespace HFM.Evolution.Remaining

private theorem clamp_mem_Icc (S t : ℝ) (hS : 0 ≤ S) :
    max 0 (min t S) ∈ Set.Icc (0 : ℝ) S := by
  exact ⟨le_max_left _ _, (max_le hS (min_le_right _ _))⟩

private theorem kernel_integrals_nonneg :
    0 ≤ ∫ r : Space, (Metric.ball (0 : Space) 2).indicator (fun u => ‖u‖⁻¹) r ∧
    0 ≤ ∫ r : Space, (Metric.ball (0 : Space) 2).indicator (fun u => (‖u‖^2)⁻¹) r := by
  constructor <;> apply integral_nonneg <;> intro r
  · exact Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr (norm_nonneg _)) _
  · exact Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr (sq_nonneg _)) _

private theorem clamped_density_bounds (W : Weights) (f₀ : Phase → ℝ)
    (T : ℝ) (f : Distribution) (h₀ : InitialData W f₀)
    (hf : LocalClassical W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (S N : ℝ)
    (hS : S ∈ times T) (hN : 1 ≤ N)
    (hinc : energyIncrement Z S ≤ ENNReal.ofReal N) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t x,
      0 ≤ density (truncated Z N) (max 0 (min t S)) x ∧
      density (truncated Z N) (max 0 (min t S)) x ≤ D := by
  obtain ⟨D,hD,hd⟩ := truncated_density_bound W f₀ T f h₀ hf Z S N hS hN hinc
  refine ⟨D,hD,?_⟩
  intro t x
  exact (hd _ (clamp_mem_Icc S t hS.1) x).2

private theorem clamped_current_bounds (W : Weights) (f₀ : Phase → ℝ)
    (T : ℝ) (f : Distribution) (h₀ : InitialData W f₀)
    (hf : LocalClassical W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (S N : ℝ)
    (hS : S ∈ times T) (hN : 1 ≤ N)
    (hinc : energyIncrement Z S ≤ ENNReal.ofReal N) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t x,
      ‖current (truncated Z N) (max 0 (min t S)) x‖ ≤
        density (truncated Z N) (max 0 (min t S)) x := by
  obtain ⟨D,hD,hd⟩ := truncated_density_bound W f₀ T f h₀ hf Z S N hS hN hinc
  have hj := truncated_current_bound W f₀ T f h₀ hf Z S N hS hN hinc
  refine ⟨D,hD,?_⟩
  intro t x
  exact (hj _ (clamp_mem_Icc S t hS.1) x).2

end HFM.Evolution.Remaining

namespace HFM.Evolution.Remaining

private theorem truncated_energy_test_integrable
    (W : Weights) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀) (hf : LocalClassical W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (χ : Cutoff) (S N : ℝ)
    (hS : S ∈ times T) (hN : 1 ≤ N)
    (hinc : energyIncrement Z S ≤ ENNReal.ofReal N)
    (φ : ℝ × Space → ℝ) (hφ : testFunction S φ) :
    Integrable (fun q : ℝ × Space => bondEnergy χ (truncated Z N) q.1 q.2 *
      deriv (fun t => φ (t,q.2)) q.1) := by
  obtain ⟨D,hD,hd⟩ := clamped_density_bounds W f₀ T f h₀ hf Z S N hS hN hinc
  obtain ⟨hK,_⟩ := kernel_integrals_nonneg
  let k : ℝ := ∫ r : Space, (Metric.ball (0 : Space) 2).indicator (fun u => ‖u‖⁻¹) r
  have hk : k = ∫ r : Space, (Metric.ball (0 : Space) 2).indicator (fun u => ‖u‖⁻¹) r := rfl
  let C := 3 * ((1/2 : ℝ) * (D^2*k))
  let ψ := fun q : ℝ × Space => deriv (fun t => φ (t,q.2)) q.1
  have hψ := time_test_derivative_properties S φ hφ
  have hmeas : Measurable (fun q : ℝ × Space =>
      bondEnergy χ (truncated Z N) (max 0 (min q.1 S)) q.2) := by
    let gc : Distribution := fun t z => truncated Z N (max 0 (min t S)) z
    exact energy_joint_measurable χ gc (clamped_density_measurable h₀ Z S N hS)
  have hbound : ∀ q : ℝ × Space, q.1 ∈ Set.Icc (0 : ℝ) S →
      ‖bondEnergy χ (truncated Z N) (max 0 (min q.1 S)) q.2‖ ≤ C := by
    intro q hq
    have hdq := hd q.1 q.2
    simpa only [hk] using energy_uniform_bound χ (truncated Z N) D hD (max 0 (min q.1 S))
      (fun x => hd q.1 x) (local_inverse_kernel_integrable) q.2
  have hclamp := compact_test_product_integrable
    (fun q : ℝ × Space => bondEnergy χ (truncated Z N) (max 0 (min q.1 S)) q.2)
    ψ S C hmeas hψ.1 hψ.2.1 hψ.2.2 hbound
  have heq := test_product_clamp_congr S
    (fun q : ℝ × Space => bondEnergy χ (truncated Z N) q.1 q.2) ψ hψ.2.2
  exact hclamp.congr (Eventually.of_forall (fun q => (congrFun heq q).symm))

end HFM.Evolution.Remaining

namespace HFM.Evolution.Remaining

set_option maxHeartbeats 5000000 in
private theorem truncated_flux_test_integrable
    (W : Weights) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀) (hf : LocalClassical W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (χ : Cutoff) (S N : ℝ)
    (hS : S ∈ times T) (hN : 1 ≤ N)
    (hinc : energyIncrement Z S ≤ ENNReal.ofReal N)
    (φ : ℝ × Space → ℝ) (hφ : testFunction S φ) :
    Integrable (fun q : ℝ × Space => inner ℝ
      (bondFlux χ (truncated Z N) q.1 q.2) (spatialGradient φ q.1 q.2)) := by
  obtain ⟨D,hD,hd⟩ := clamped_density_bounds W f₀ T f h₀ hf Z S N hS hN hinc
  obtain ⟨hjD,hj0,hj⟩ := clamped_current_bounds W f₀ T f h₀ hf Z S N hS hN hinc
  obtain ⟨hK,_⟩ := kernel_integrals_nonneg
  let k : ℝ := ∫ r : Space, (Metric.ball (0 : Space) 2).indicator (fun u => ‖u‖⁻¹) r
  have hk : k = ∫ r : Space, (Metric.ball (0 : Space) 2).indicator (fun u => ‖u‖⁻¹) r := rfl
  let C := (1/2 : ℝ) * ((2*D^2)*k)
  have hρ : Measurable (fun q : ℝ × Space =>
      density (truncated Z N) (max 0 (min q.1 S)) q.2) :=
    clamped_density_measurable h₀ Z S N hS
  have hJ : Measurable (fun q : ℝ × Space =>
      current (truncated Z N) (max 0 (min q.1 S)) q.2) :=
    clamped_current_measurable h₀ Z S N hS
  have hB : Measurable (fun q : ℝ × Space =>
      bondFlux χ (truncated Z N) (max 0 (min q.1 S)) q.2) := by
    let gc : Distribution := fun t z => truncated Z N (max 0 (min t S)) z
    exact flux_joint_measurable χ gc hρ hJ
  have hbound (q : ℝ × Space) (hq : q.1 ∈ Set.Icc (0 : ℝ) S) :
      ‖bondFlux χ (truncated Z N) (max 0 (min q.1 S)) q.2‖ ≤ C := by
    exact flux_uniform_bound χ (truncated Z N) D hD (max 0 (min q.1 S))
      (fun x => hd q.1 x) (fun x => hj q.1 x)
      local_inverse_kernel_integrable q.2
  have hparts : ∀ i : Fin 3, Integrable (fun q : ℝ × Space =>
      bondFlux χ (truncated Z N) q.1 q.2 i * spatialGradient φ q.1 q.2 i) := by
    intro i
    let ψ := fun q : ℝ × Space => spatialGradient φ q.1 q.2 i
    have hp := spatial_test_component_properties S φ hφ i
    have hcoef : Measurable (fun q : ℝ × Space =>
        bondFlux χ (truncated Z N) (max 0 (min q.1 S)) q.2 i) := by
      exact (by fun_prop : Continuous (fun v : Space => v i)).measurable.comp hB
    have hb (q : ℝ × Space) (hq : q.1 ∈ Set.Icc (0 : ℝ) S) :
        ‖bondFlux χ (truncated Z N) (max 0 (min q.1 S)) q.2 i‖ ≤ C :=
      (PiLp.norm_apply_le _ i).trans (hbound q hq)
    have hprod := compact_test_product_integrable
      (fun q : ℝ × Space => bondFlux χ (truncated Z N) (max 0 (min q.1 S)) q.2 i)
      ψ S C hcoef hp.1 hp.2.1 hp.2.2 hb
    have heq := test_product_clamp_congr S
      (fun q : ℝ × Space => bondFlux χ (truncated Z N) q.1 q.2 i) ψ hp.2.2
    exact hprod.congr (Eventually.of_forall (fun q => (congrFun heq q).symm))
  have hsum := integrable_finsetSum Finset.univ (fun i _ => hparts i)
  have heq : (fun q : ℝ × Space => inner ℝ
      (bondFlux χ (truncated Z N) q.1 q.2) (spatialGradient φ q.1 q.2)) =
      (fun q => ∑ i : Fin 3,
        bondFlux χ (truncated Z N) q.1 q.2 i * spatialGradient φ q.1 q.2 i) := by
    funext q
    simp [PiLp.inner_apply, mul_comm]
  exact hsum.congr (Eventually.of_forall (fun q => (congrFun heq q).symm))

end HFM.Evolution.Remaining

namespace HFM.Evolution.Remaining

private theorem truncated_nearfield_test_integrable
    (W : Weights) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀) (hf : LocalClassical W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (χ : Cutoff) (S N : ℝ)
    (hS : S ∈ times T) (hN : 1 ≤ N)
    (hinc : energyIncrement Z S ≤ ENNReal.ofReal N)
    (φ : ℝ × Space → ℝ) (hφ : testFunction S φ) :
    Integrable (fun q : ℝ × Space =>
      inner ℝ (current (truncated Z N) q.1 q.2)
        (nearField χ (truncated Z N) q.1 q.2) * φ q) := by
  obtain ⟨D,hD,hd⟩ := clamped_density_bounds W f₀ T f h₀ hf Z S N hS hN hinc
  obtain ⟨hjD,hj0,hj⟩ := clamped_current_bounds W f₀ T f h₀ hf Z S N hS hN hinc
  obtain ⟨_,hK⟩ := kernel_integrals_nonneg
  let k : ℝ := ∫ r : Space, (Metric.ball (0 : Space) 2).indicator (fun u => (‖u‖^2)⁻¹) r
  have hk : k = ∫ r : Space, (Metric.ball (0 : Space) 2).indicator (fun u => (‖u‖^2)⁻¹) r := rfl
  let C := D * (D*k)
  let ψ := φ
  have hρ : Measurable (fun q : ℝ × Space =>
      density (truncated Z N) (max 0 (min q.1 S)) q.2) := clamped_density_measurable h₀ Z S N hS
  have hJ : Measurable (fun q : ℝ × Space =>
      current (truncated Z N) (max 0 (min q.1 S)) q.2) := clamped_current_measurable h₀ Z S N hS
  have hn : Measurable (fun q : ℝ × Space =>
      nearField χ (truncated Z N) (max 0 (min q.1 S)) q.2) := by
    let gc : Distribution := fun t z => truncated Z N (max 0 (min t S)) z
    exact near_field_joint_measurable χ gc hρ
  have hcoef : Measurable (fun q : ℝ × Space =>
      inner ℝ (current (truncated Z N) (max 0 (min q.1 S)) q.2)
        (nearField χ (truncated Z N) (max 0 (min q.1 S)) q.2)) :=
    continuous_inner.measurable.comp (hJ.prodMk hn)
  have hb (q : ℝ × Space) (hq : q.1 ∈ Set.Icc (0 : ℝ) S) :
      ‖inner ℝ (current (truncated Z N) (max 0 (min q.1 S)) q.2)
        (nearField χ (truncated Z N) (max 0 (min q.1 S)) q.2)‖ ≤ C := by
    have hcurrent := hj q.1 q.2
    have hdensity := hd q.1 q.2
    have hnear := near_field_uniform_bound χ (truncated Z N) D hD
      (max 0 (min q.1 S)) (fun x => hd q.1 x) local_inverse_square_kernel_integrable q.2
    calc
      _ ≤ ‖current (truncated Z N) (max 0 (min q.1 S)) q.2‖ *
          ‖nearField χ (truncated Z N) (max 0 (min q.1 S)) q.2‖ := norm_inner_le_norm _ _
      _ ≤ D * (D*k) := mul_le_mul (le_trans hcurrent (hdensity.2)) hnear
          (norm_nonneg _) (by nlinarith [hD])
  have hprod := compact_test_product_integrable
    (fun q : ℝ × Space => inner ℝ
      (current (truncated Z N) (max 0 (min q.1 S)) q.2)
      (nearField χ (truncated Z N) (max 0 (min q.1 S)) q.2)) ψ S C hcoef
    hφ.1.continuous hφ.2.1
    (fun q hq => ⟨(hφ.2.2 (subset_tsupport φ hq)).1.le,
      (hφ.2.2 (subset_tsupport φ hq)).2.le⟩) hb
  have heq := test_product_clamp_congr S
    (fun q : ℝ × Space => inner ℝ (current (truncated Z N) q.1 q.2)
      (nearField χ (truncated Z N) q.1 q.2)) ψ
    (fun q hq => ⟨(hφ.2.2 (subset_tsupport φ hq)).1.le,
      (hφ.2.2 (subset_tsupport φ hq)).2.le⟩)
  exact hprod.congr (Eventually.of_forall (fun q => (congrFun heq q).symm))

end HFM.Evolution.Remaining

namespace HFM.Evolution.Remaining

private theorem truncated_error_test_integrable
    (W : Weights) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀) (hf : LocalClassical W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (χ : Cutoff) (S N : ℝ)
    (hS : S ∈ times T) (hN : 1 ≤ N)
    (hinc : energyIncrement Z S ≤ ENNReal.ofReal N)
    (φ : ℝ × Space → ℝ) (hφ : testFunction S φ) :
    Integrable (fun q : ℝ × Space => bondError χ (truncated Z N) q.1 q.2 * φ q) := by
  obtain ⟨D,hD,hd⟩ := clamped_density_bounds W f₀ T f h₀ hf Z S N hS hN hinc
  obtain ⟨hjD,hj0,hj⟩ := clamped_current_bounds W f₀ T f h₀ hf Z S N hS hN hinc
  obtain ⟨M,hM,hdχ⟩ := cutoff_derivative_bound χ
  obtain ⟨hK,_⟩ := kernel_integrals_nonneg
  let k : ℝ := ∫ r : Space, (Metric.ball (0 : Space) 2).indicator (fun u => ‖u‖⁻¹) r
  have hk : k = ∫ r : Space, (Metric.ball (0 : Space) 2).indicator (fun u => ‖u‖⁻¹) r := rfl
  let C := (1/2 : ℝ) * ((M*(2*D^2))*k)
  have hρ : Measurable (fun q : ℝ × Space =>
      density (truncated Z N) (max 0 (min q.1 S)) q.2) := clamped_density_measurable h₀ Z S N hS
  have hJ : Measurable (fun q : ℝ × Space =>
      current (truncated Z N) (max 0 (min q.1 S)) q.2) := clamped_current_measurable h₀ Z S N hS
  have hcoef : Measurable (fun q : ℝ × Space =>
      bondError χ (truncated Z N) (max 0 (min q.1 S)) q.2) := by
    let gc : Distribution := fun t z => truncated Z N (max 0 (min t S)) z
    exact error_joint_measurable χ gc hρ hJ
  have hb (q : ℝ × Space) (hq : q.1 ∈ Set.Icc (0 : ℝ) S) :
      ‖bondError χ (truncated Z N) (max 0 (min q.1 S)) q.2‖ ≤ C := by
    exact error_uniform_bound χ (truncated Z N) D M hD hM (max 0 (min q.1 S))
      (fun x => hd q.1 x) (fun x => hj q.1 x) hdχ
      local_inverse_kernel_integrable q.2
  have hprod := compact_test_product_integrable
    (fun q : ℝ × Space => bondError χ (truncated Z N) (max 0 (min q.1 S)) q.2)
    φ S C hcoef hφ.1.continuous hφ.2.1
    (fun q hq => ⟨(hφ.2.2 (subset_tsupport φ hq)).1.le,
      (hφ.2.2 (subset_tsupport φ hq)).2.le⟩) hb
  have heq := test_product_clamp_congr S
    (fun q : ℝ × Space => bondError χ (truncated Z N) q.1 q.2) φ
    (fun q hq => ⟨(hφ.2.2 (subset_tsupport φ hq)).1.le,
      (hφ.2.2 (subset_tsupport φ hq)).2.le⟩)
  exact hprod.congr (Eventually.of_forall (fun q => (congrFun heq q).symm))

end HFM.Evolution.Remaining

namespace HFM.Evolution.Remaining

theorem truncated_bond_test_integrability
    (W : Weights) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀)
    (hf : LocalClassical W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f)
    (χ : Cutoff) (S N : ℝ) (hS : S ∈ times T)
    (hN : 1 ≤ N)
    (hinc : energyIncrement Z S ≤ ENNReal.ofReal N)
    (φ : ℝ × Space → ℝ) (hφ : testFunction S φ) :
    Integrable (fun q : ℝ × Space =>
      bondEnergy χ (truncated Z N) q.1 q.2 *
        deriv (fun s => φ (s,q.2)) q.1) ∧
    Integrable (fun q : ℝ × Space =>
      inner ℝ (bondFlux χ (truncated Z N) q.1 q.2)
        (spatialGradient φ q.1 q.2)) ∧
    Integrable (fun q : ℝ × Space =>
      inner ℝ (current (truncated Z N) q.1 q.2)
        (nearField χ (truncated Z N) q.1 q.2) * φ q) ∧
    Integrable (fun q : ℝ × Space =>
      bondError χ (truncated Z N) q.1 q.2 * φ q) ∧
    Integrable (fun q : ℝ × Space =>
      bondEnergy χ (truncated Z N) q.1 q.2 *
          deriv (fun s => φ (s,q.2)) q.1 +
        inner ℝ (bondFlux χ (truncated Z N) q.1 q.2)
          (spatialGradient φ q.1 q.2) +
        (-(inner ℝ (current (truncated Z N) q.1 q.2)
            (nearField χ (truncated Z N) q.1 q.2)) +
          bondError χ (truncated Z N) q.1 q.2) * φ q) := by
  have henergy := truncated_energy_test_integrable W f₀ T f h₀ hf Z χ S N hS hN hinc φ hφ
  have hflux := truncated_flux_test_integrable W f₀ T f h₀ hf Z χ S N hS hN hinc φ hφ
  have hnear := truncated_nearfield_test_integrable W f₀ T f h₀ hf Z χ S N hS hN hinc φ hφ
  have herr := truncated_error_test_integrable W f₀ T f h₀ hf Z χ S N hS hN hinc φ hφ
  refine ⟨henergy,hflux,hnear,herr,?_⟩
  exact test_product_sum_integrable
    (fun q => bondEnergy χ (truncated Z N) q.1 q.2)
    (fun q => inner ℝ (bondFlux χ (truncated Z N) q.1 q.2)
      (spatialGradient φ q.1 q.2))
    (fun q => inner ℝ (current (truncated Z N) q.1 q.2)
      (nearField χ (truncated Z N) q.1 q.2))
    (fun q => bondError χ (truncated Z N) q.1 q.2)
    φ (fun q => deriv (fun s => φ (s,q.2)) q.1)
    henergy hflux hnear herr

#print axioms truncated_bond_test_integrability

end HFM.Evolution.Remaining
