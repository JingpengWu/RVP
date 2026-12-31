import HFM.Revised.Main
open Lean Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable section
open HFM HFM.Evolution HFM.Evolution.Remaining HFM.RevisedReplay MeasureTheory
open HFM.Evolution.Remaining.NRAssembly.Active64
open scoped ENNReal
namespace HFM.RevisedReplay

theorem restrictValue {W d f₀ T f} (hf : ValueLocal W d f₀ T f)
    (S : ℝ) (hS : 0 < S) (hST : S ≤ T) : ValueLocal W d f₀ S f := by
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
    derivative_bound := fun R hR => hf.derivative_bound R (hsub hR)
    field_continuous := fun R hR => hf.field_continuous R (hsub hR)
    derivative_continuous := fun R hR => hf.derivative_continuous R (hsub hR)
    field_bounded := fun R hR => hf.field_bounded R (hsub hR)
  }
theorem cutoffValue (W : Weights) (χ : Cutoff) (f₀ : Phase → ℝ)
    (h₀ : ValueInitial W f₀) (N : ℝ) (hN : 1 ≤ N) :
    ValueInitial W (truncatedData χ f₀ N) := by
  obtain ⟨C,hC,hbound⟩ := h₀.2.2
  have hc : ContDiff ℝ 1 χ.chi := χ.smooth.of_le (by simp)
  have hNp : 0 < N := by linarith
  have htr : ContDiff ℝ 1 (truncatedData χ f₀ N) :=
    (radial_c1_revised χ hc N hNp).mul h₀.1
  have hnon : ∀ z, 0 ≤ truncatedData χ f₀ N z := fun z =>
    mul_nonneg (χ.nonneg _ (div_nonneg (norm_nonneg _) hNp.le)) (h₀.2.1 z)
  refine ⟨htr,hnon,C,hC,?_⟩
  intro z
  rw [abs_of_nonneg (hnon z)]
  exact (mul_le_of_le_one_left (h₀.2.1 z)
    (χ.le_one _ (div_nonneg (norm_nonneg _) hNp.le))).trans
      ((le_abs_self _).trans (hbound z))

theorem tailValue (W : Weights) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : ValueInitial W f₀) (hf : ValueLocal W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f)
    (a₀ : ℝ) (ha₀ : 1 < a₀) (ha : a₀ ≤ min W.a 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ℝ, 4 ≤ P → ∀ t ∈ times T,
      energyIncrement Z t ≤ ENNReal.ofReal P → ∀ x p,
      tailPopulation Z P t (x,p) ≤ C * wZero a₀ x * (P+gamma p)^(-W.b) := by
  have hbr (x : Space) : 1 ≤ bracket x ∧ ‖x‖ ≤ bracket x ∧ bracket x ≤ 1+‖x‖ := by
    have hs := Real.sq_sqrt (show 0 ≤ 1+‖x‖^2 by positivity)
    have hp := Real.sqrt_nonneg (1+‖x‖^2)
    dsimp [bracket]
    constructor
    · nlinarith [sq_nonneg ‖x‖]
    · constructor <;> nlinarith [norm_nonneg x]
  have hcomp (D : ℝ) (hD : 0 ≤ D) (x y : Space) (hxy : ‖y-x‖ ≤ D) :
      wZero a₀ y ≤ (D+2)^a₀ * wZero a₀ x := by
    have hc : 0 < D+2 := by linarith
    have hn : ‖x‖ ≤ ‖y‖+D := by
      have hh := norm_le_insert' x y
      rw [norm_sub_rev] at hh
      linarith
    have hbxy : bracket x ≤ (D+2)*bracket y := by
      nlinarith [(hbr x).2.2,(hbr y).1,(hbr y).2.1]
    have hb : bracket x / (D+2) ≤ bracket y := (div_le_iff₀ hc).mpr (by simpa only [mul_comm] using hbxy)
    have hh := Real.rpow_le_rpow_of_nonpos (div_pos (by linarith [(hbr x).1]) hc) hb
      (show -a₀ ≤ 0 by linarith)
    rw [Real.div_rpow (by linarith [(hbr x).1]) hc.le, Real.rpow_neg hc.le, div_inv_eq_mul] at hh
    simpa only [wZero,mul_comm] using hh
  obtain ⟨B,hB,henv⟩ := initial_phase_envelope W f₀ h₀ a₀ (ha.trans (min_le_left _ _))
  have hdatum (q : Phase) := henv q.1 q.2
  have hspeed (t : ℝ) (ht : t ∈ times T) (z : Phase) : ‖(Z.flow t z).1 - z.1‖ ≤ t := by
    have hc : ContinuousOn (fun u => (Z.flow u z).1) (Set.Icc (0 : ℝ) t) := by
      intro u hu
      exact ((Z.position u ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩ z).mono
        (fun v hv => hv.1)).continuousWithinAt
    have hd : ∀ u ∈ Set.Ico (0 : ℝ) t,
        HasDerivWithinAt (fun v => (Z.flow v z).1)
          (velocity .relativistic (Z.flow u z).2) (Set.Ici u) u := by
      intro u hu
      exact (Z.position u ⟨hu.1, lt_trans hu.2 ht.2⟩ z).mono
        (fun v hv => le_trans hu.1 hv)
    have hh := norm_image_sub_le_of_norm_deriv_right_le_segment hc hd
      (fun u hu => F04Velocity.norm_velocity_relativistic_le_one (Z.flow u z).2)
      t ⟨ht.1, le_rfl⟩
    simpa [Z.initial] using hh
  have hT := hf.positive_time
  refine ⟨B*(T+2)^a₀*3^W.b, by positivity, ?_⟩
  intro P hP t ht hE x p
  let L : Set Phase := selectedLabels Z ∩ {z | P < gamma z.2}
  let q : Phase := (Z.flow t).symm (x,p)
  have hq : Z.flow t q = (x,p) := (Z.flow t).apply_symm_apply _
  change population Z L t (x,p) ≤ _
  by_cases hsel : q ∉ L
  · have hz : population Z L t (x,p) = 0 := by simp [population, q, hsel]
    rw [hz]
    unfold wZero gamma bracket
    positivity
  have hsel : q ∈ L := not_not.mp hsel
  have hbg : population Z L t (x,p) = f₀ q := by simp [population, q, hsel]
  have hdist : ‖q.1-x‖ ≤ T := by
    have hh := hspeed t ht q
    rw [hq] at hh
    rw [norm_sub_rev]
    exact hh.trans ht.2.le
  have he : P + gamma p ≤ 3 * gamma q.2 := by
    have hqi : P < gamma q.2 := hsel.2
    have hh : ENNReal.ofReal (gamma (Z.flow t q).2 - gamma q.2) ≤ energyIncrement Z t := by
      exact le_iSup_of_le q (le_iSup_of_le ⟨t, ht.1, le_rfl⟩ le_rfl)
    have hd : gamma p - gamma q.2 ≤ P := by
      apply (ENNReal.ofReal_le_ofReal_iff (by linarith : 0 ≤ P)).mp
      simpa only [hq] using hh.trans hE
    linarith
  have hgp : 0 < P + gamma p := by
    have hgam : 0 < gamma p := by unfold gamma bracket; positivity
    linarith
  have hmom : gamma q.2^(-W.b) ≤ 3^W.b * (P+gamma p)^(-W.b) := by
    have hh := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (P+gamma p) / 3)
      (show (P+gamma p) / 3 ≤ gamma q.2 by linarith) (show -W.b ≤ 0 by linarith [W.b_gt])
    rw [Real.div_rpow hgp.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), div_inv_eq_mul] at hh
    simpa [mul_comm] using hh
  rw [hbg]
  calc
    f₀ q ≤ B * wZero a₀ q.1 * gamma q.2^(-W.b) := hdatum q
    _ ≤ B * ((T+2)^a₀*wZero a₀ x) * (3^W.b*(P+gamma p)^(-W.b)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (hcomp T hf.positive_time.le x q.1 hdist) hB
      · exact hmom
      · unfold gamma bracket; positivity
      · dsimp [wZero, gamma, bracket]; positivity
    _ = _ := by ring

end HFM.RevisedReplay

run_cmd do
  let cache ← liftIO <| IO.mkRef ({} : NameMap Name)
  for (key, _) in (← getEnv).constants.toList do
    if let .str `HFM.MinimalKernelPort s := key then
      liftIO <| cache.modify (·.insert s.toName key)
  liftIO <| cache.modify fun m => m
    |>.insert `HFM.Evolution.Remaining.NRAssembly.Active64.local_restrict_revised `HFM.RevisedReplay.restrictValue
    |>.insert `HFM.Evolution.Remaining.NRAssembly.Active64.cutoff_initial_real_revised `HFM.RevisedReplay.cutoffValue
    |>.insert `HFM.Evolution.Remaining.Complete52.tail_pointwise `HFM.RevisedReplay.tailValue
  for n in [`HFM.Evolution.Remaining.lemma_5_2_estimates,
      `HFM.Evolution.Remaining.lemma_6_2, `HFM.Evolution.Remaining.lemma_6_3_impulse,
      `HFM.Evolution.Remaining.lemma_6_3_momentum_bound,
      `HFM.Evolution.Remaining.NRAssembly.Active64.compact_active_momentum_revised,
      `HFM.Evolution.Remaining.NRAssembly.Active64.mass_and_remainder_uniform_revised,
      `HFM.Evolution.Remaining.NRAssembly.Active64.lemma_6_4_candidate_value] do
    logInfo m!"START {n}"
    let r ← MinimalKernelPort.port cache n
    logInfo m!"OK {r}"
