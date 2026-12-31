import V3.ActiveScope

/-! arXiv:2611.01004v3, page 45, equation (6.12).
    The original formalization bounds the high velocity part uniformly.
    Here we retain the decay in P, using the shifted tail integral from §3.
    The constant is independent of the mass of the full solution. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace ArXivV3
open HFM HFM.Revised HFM.Revised.Numbered HFM.Evolution HFM.Evolution.Remaining
set_option maxHeartbeats 1200000

private theorem gamma_bounds (q : Space) :
    1 ≤ gamma q ∧ ‖q‖ ≤ gamma q ∧ gamma q ≤ 1 + ‖q‖ := by
  have hs : gamma q ^ 2 = 1 + ‖q‖^2 := by
    unfold gamma bracket
    exact Real.sq_sqrt (by positivity)
  have hn : 0 ≤ gamma q := by unfold gamma bracket; positivity
  constructor
  · nlinarith [sq_nonneg ‖q‖]
  constructor <;> nlinarith [norm_nonneg q]

private theorem shifted_phase_bound
    (W : Exponents) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (Z : ClosedFlow T f₀ f) (C₀ F M B₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (A : Active W f₀ T f Z C₀ F M B₀)
    (P t : ℝ) (hP : 2 ≤ P) (ht : t ∈ Set.Icc 0 T)
    (hQ : momentumIncrement Z.toOpen t ≤ ENNReal.ofReal P) (z : Phase) :
    population Z.toOpen (A.labels ∩ {q : Phase | P < ‖q.2‖}) t z ≤
      (C₀ * (4:ℝ)^W.b) * (P + gamma z.2)^(-W.b) := by
  let q := (Z.toOpen.flow t).symm z
  let L := A.labels ∩ {q : Phase | P < ‖q.2‖}
  have hp : 0 < P := by linarith
  have hg : 0 < P + gamma z.2 := by linarith [(gamma_bounds z.2).1]
  change L.indicator f₀ q ≤ _
  by_cases hq : q ∈ L
  · rw [Set.indicator_of_mem hq]
    have he : f₀ q ≤ C₀ * gamma q.2 ^ (-W.b) := by
      simpa only [Set.indicator_of_mem hq.1, HFM.Revised.momentumWeight] using A.initial_envelope q
    have hinc : ‖(Z.toOpen.flow t q).2-q.2‖ ≤ P := by
      apply (ENNReal.ofReal_le_ofReal_iff hp.le).mp
      apply le_trans _ hQ
      exact le_iSup_of_le q (le_iSup_of_le ⟨t,ht.1,le_rfl⟩ le_rfl)
    have hqz : Z.toOpen.flow t q = z := (Z.toOpen.flow t).apply_symm_apply z
    rw [hqz] at hinc
    have htr := norm_add_le (z.2-q.2) q.2
    rw [sub_add_cancel] at htr
    have hnorm : P < ‖q.2‖ := hq.2
    have hb : (P + gamma z.2)/4 ≤ gamma q.2 := by
      linarith [(gamma_bounds z.2).2.2,(gamma_bounds q.2).2.1,(gamma_bounds q.2).1]
    have hm := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (P+gamma z.2)/4)
      hb (by linarith [W.b_gt] : -W.b ≤ 0)
    rw [Real.div_rpow hg.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4),
      div_inv_eq_mul] at hm
    exact he.trans ((mul_le_mul_of_nonneg_left hm hC₀).trans_eq (by ring))
  · rw [Set.indicator_of_notMem hq]
    positivity

/-- The high population is fˢ − g, not just an unrelated upper envelope. -/
theorem high_eq_difference {W : Exponents} {f₀ : Phase → ℝ} {T : ℝ} {f : Distribution}
    {Z : ClosedFlow T f₀ f} {C₀ F M B₀ : ℝ} (A : Active W f₀ T f Z C₀ F M B₀)
    (P : ℝ) :
    population Z.toOpen A.labels - activeLow A.toOpen P =
    population Z.toOpen (A.labels ∩ {q : Phase | P < ‖q.2‖}) := by
  funext t z
  let q := (Z.toOpen.flow t).symm z
  change A.labels.indicator f₀ q - (A.labels ∩ {u : Phase | ‖u.2‖ ≤ P}).indicator f₀ q =
    (A.labels ∩ {u : Phase | P < ‖u.2‖}).indicator f₀ q
  by_cases hq : q ∈ A.labels
  · rw [Set.indicator_of_mem hq]
    by_cases hp : ‖q.2‖ ≤ P
    · rw [Set.indicator_of_mem (Set.mem_inter hq hp),
        Set.indicator_of_notMem (fun h => (not_lt.mpr hp) h.2),sub_self]
    rw [Set.indicator_of_notMem (fun h => hp h.2),
      Set.indicator_of_mem (show q ∈ A.labels ∩ {u : Phase | P < ‖u.2‖} from ⟨hq,lt_of_not_ge hp⟩),sub_zero]
  · rw [Set.indicator_of_notMem hq,Set.indicator_of_notMem (fun h => hq h.1),
      Set.indicator_of_notMem (fun h => hq h.1),sub_zero]

/-- Both inequalities of (6.12), including the right endpoint. The pointwise
bound on the nonnegative density implies the stated L∞ bound. -/
theorem eq_6_12 (b C₀ : ℝ) (hb : 3 < b) (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : Exponents, W.b = b → ∀ f₀ T f,
      Scope.Datum f₀ → ∀ Z : ClosedFlow T f₀ f,
      ∀ F M B₀ : ℝ, 0 ≤ M → ∀ A : Active W f₀ T f Z C₀ F M B₀,
      ∀ P t : ℝ, 2 ≤ P → t ∈ Set.Icc 0 T →
      momentumIncrement Z.toOpen t ≤ ENNReal.ofReal P →
      let r := density (population Z.toOpen A.labels - activeLow A.toOpen P) t
      (∀ x, 0 ≤ r x ∧ r x ≤ C * P ^ (3-b)) ∧
      Integrable r ∧ (∫ x, |r x|) ≤ M := by
  obtain ⟨D,hD,hI⟩ := HFM.Static.shifted_tail_bound b hb
  let K := C₀ * (4:ℝ)^b
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K * D + 1, by positivity, ?_⟩
  intro W hW f₀ T f h₀ Z F M B₀ hM A P t hP ht hQ
  rw [high_eq_difference A P]
  let L := A.labels ∩ {q : Phase | P < ‖q.2‖}
  let g := population Z.toOpen L
  have hL : MeasurableSet L := A.measurable.inter
    (isOpen_lt continuous_const continuous_snd.norm).measurableSet
  obtain ⟨_,hi,hm⟩ := Scope.Checked.«HFM.Revised.Numbered.Terminal.subpopulation_density_finite» W f₀ T f h₀ Z C₀ F M B₀ hM A L
    hL Set.inter_subset_left t ht
  have hgn (z : Phase) : 0 ≤ g t z := Set.indicator_nonneg (fun q _ => h₀.2 q) _
  have hgm : Measurable (g t) := (h₀.1.continuous.measurable.indicator hL).comp
    (Z.toOpen.flow t).symm.measurable
  have hn (x : Space) : 0 ≤ density g t x := integral_nonneg (fun p => hgn (x,p))
  refine ⟨fun x => ⟨hn x,?_⟩,hi,?_⟩
  · have hp : 0 < P := by linarith
    have hmj (p : Space) : g t (x,p) ≤ K * (P + gamma p)^(-b) := by
      simpa only [hW] using shifted_phase_bound W f₀ T f Z C₀ F M B₀ hC₀ A P t hP ht hQ (x,p)
    have he : (∫⁻ p : Space, ENNReal.ofReal (g t (x,p))) ≤
        ENNReal.ofReal ((K*D+1) * P^(3-b)) := by
      calc
        _ ≤ ∫⁻ p : Space, ENNReal.ofReal (K * (P+gamma p)^(-b)) :=
          lintegral_mono (fun p => ENNReal.ofReal_le_ofReal (hmj p))
        _ = ENNReal.ofReal K * ∫⁻ p : Space, ENNReal.ofReal ((P+gamma p)^(-b)) := by
          simp_rw [ENNReal.ofReal_mul hK]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal K * ENNReal.ofReal (D*P^(3-b)) :=
          mul_le_mul_right (hI P (by linarith)) _
        _ ≤ _ := by
          rw [← ENNReal.ofReal_mul hK,← mul_assoc]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right zero_le_one) (by positivity))
    change (∫ p : Space, g t (x,p)) ≤ _
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun p => hgn (x,p)))
      (hgm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal (by positivity))
  · change (∫ x : Space, |density g t x|) ≤ M
    simp_rw [abs_of_nonneg (hn _)]
    exact hm

open Lean in
run_cmd do
  let axs ← collectAxioms ``eq_6_12
  for ax in axs do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"{ ``eq_6_12 } depends on {axs}"
end ArXivV3
