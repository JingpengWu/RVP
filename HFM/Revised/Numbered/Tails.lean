import HFM.Revised.Main
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace HFM.Revised.Numbered

/-- (6.4), in uniform epsilon-radius form. -/
theorem density_tail (W : Exponents) (T : ℝ) (hT : 0 ≤ T) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x : Space, R ≤ ‖x‖ → ∀ t ∈ Icc (0:ℝ) T,
      |∫ p : Space, spatialWeight W (x-t • p)*momentumWeight W p| < ε := by
  obtain ⟨A,_,hmajor⟩ := F05.transported_density_majorant W.legacy T hT
  have hα : 0 < F05.densityExponent W.legacy := by
    have hh := lt_min W.a_gt (show (1:ℝ)<3 by norm_num)
    change 0 < (1+min W.a 3)/2
    linarith
  intro ε hε
  have hlim := (tendsto_rpow_neg_atTop hα).const_mul (A*1)
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (by simpa using hε)))
  refine ⟨R,?_⟩
  intro x hx t ht
  let g := solutionWeight W .nonrelativistic t
  have hm : Measurable g := by
    unfold g solutionWeight spatialWeight momentumWeight gamma bracket
    fun_prop
  have he (z : Phase) : |g z| ≤ 1 * transportedWeight W.legacy .nonrelativistic t z := by
    have hp : 0 ≤ g z := by dsimp [g,solutionWeight,spatialWeight,momentumWeight,gamma,bracket]; positivity
    rw [abs_of_nonneg hp]
    simp [g,solutionWeight,transportedWeight,HFM.spatialWeight,HFM.momentumWeight,Exponents.legacy,
      spatialWeight,momentumWeight,velocity]
  exact (hmajor _ t ht g 1 hm zero_le_one he x).2.trans_lt
    (hR (bracket x) (hx.trans (Real.le_sqrt_of_sq_le (by linarith))))

private def nuMass (W : Exponents) := ∫⁻ p, ENNReal.ofReal (momentumWeight W p)

private theorem nu_finite (W : Exponents) : nuMass W ≠ ⊤ := by
  have hi : Integrable (momentumWeight W) := HFM.momentumWeight_integrable W.legacy
  exact (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
    (.of_forall fun p => by unfold momentumWeight gamma bracket; positivity)).mpr hi

def distant (W : Exponents) (R t : ℝ) (x : Space) :=
  ∫⁻ y in {y : Space | R < ‖x-y‖}, ∫⁻ p : Space,
    ENNReal.ofReal (spatialWeight W (y-t • p)*momentumWeight W p / ‖x-y‖^2)

set_option maxHeartbeats 1300000 in
private theorem distant_le (W : Exponents) (L R t : ℝ) (hR : 0 < R) (x : Space) :
    distant W R t x ≤ nuMass W * (volume (Metric.closedBall (0 : Space) L) *
      ENNReal.ofReal ((R^2)⁻¹)) +
      nuMass W * coulombPotential ({z : Space | L < ‖z‖}.indicator (spatialWeight W)) := by
  let b := Metric.closedBall (0 : Space) L
  let h := {z : Space | L < ‖z‖}.indicator (spatialWeight W)
  have hh : Measurable h := by
    apply Measurable.indicator _ (by measurability)
    unfold spatialWeight bracket
    fun_prop
  have hn : ∀ z, 0 ≤ h z := indicator_nonneg fun _ _ => by unfold spatialWeight bracket; positivity
  let core (y p : Space) := ENNReal.ofReal (momentumWeight W p) *
    b.indicator (fun _ => ENNReal.ofReal ((R^2)⁻¹)) (y-t • p)
  have hm : Measurable (Function.uncurry core) := by
    have hm : Measurable (b.indicator (fun _ => ENNReal.ofReal ((R^2)⁻¹))) :=
      measurable_const.indicator measurableSet_closedBall
    unfold Function.uncurry core momentumWeight gamma bracket
    fun_prop
  have he : (∫⁻ y, ∫⁻ p, core y p) = nuMass W * (volume b * ENNReal.ofReal ((R^2)⁻¹)) := by
    rw [lintegral_lintegral_swap hm.aemeasurable]
    unfold nuMass
    rw [← lintegral_mul_const'' _ (by unfold momentumWeight gamma bracket; fun_prop)]
    apply lintegral_congr
    intro p
    unfold core
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sub_right_eq_self,
      lintegral_indicator measurableSet_closedBall, setLIntegral_const, mul_comm (ENNReal.ofReal _)]
    unfold b
    ac_rfl
  apply le_trans _ (add_le_add he.le (transported_potential_le W h hh hn t x))
  have hcore : Measurable (fun y => ∫⁻ p, core y p) := hm.lintegral_prod_right'
  rw [← lintegral_add_left hcore]
  unfold distant
  rw [← lintegral_indicator (by measurability)]
  apply lintegral_mono
  intro y
  dsimp only
  have hm' : Measurable (core y) := by
    have hb : Measurable (b.indicator (fun _ => ENNReal.ofReal ((R^2)⁻¹))) :=
      measurable_const.indicator measurableSet_closedBall
    unfold core momentumWeight gamma bracket
    fun_prop
  by_cases hy : R < ‖x-y‖
  · rw [indicator_of_mem (show y ∈ {y : Space | R < ‖x-y‖} from hy),
      ← lintegral_add_left hm']
    apply lintegral_mono
    intro p
    by_cases hp : L < ‖y-t • p‖
    · apply le_add_left
      simp [h,hp]
    · apply le_add_right
      have hb : y-t • p ∈ b := by simpa [b,Metric.mem_closedBall] using le_of_not_gt hp
      unfold core
      rw [indicator_of_mem hb, ← ENNReal.ofReal_mul (show 0 ≤ momentumWeight W p by
        unfold momentumWeight gamma bracket; positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [div_eq_mul_inv]
      have hs : spatialWeight W (y-t • p)*momentumWeight W p ≤ momentumWeight W p :=
        solution_weight_le_momentum W .nonrelativistic t (y,p)
      exact mul_le_mul hs (inv_anti₀ (by positivity) (by gcongr)) (by positivity)
        (by unfold momentumWeight gamma bracket; positivity)
  · simp [hy]

/-- (6.5). The inner cutoff is on observation distance. The bound is uniform
even if time ranges over the entire real line. -/
theorem observation_tail (W : Exponents) :
    Tendsto (fun R => ⨆ t : ℝ, ⨆ x : Space, distant W R t x) atTop (𝓝 0) := by
  let K := 4 * Real.pi * (1 + 1 / (W.a - 1))
  have hs : Tendsto (fun L : ℝ => Real.sqrt (1+L^2)) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro L
    exact Real.le_sqrt_of_sq_le (by simp)
  have hw := ((tendsto_rpow_neg_atTop (sub_pos.mpr W.a_gt)).comp hs).const_mul K
  have htail := ENNReal.Tendsto.const_mul (a := nuMass W) (ENNReal.tendsto_ofReal hw)
    (Or.inr (nu_finite W))
  simp only [Function.comp_def, mul_zero, ENNReal.ofReal_zero, neg_sub] at htail
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have half := ENNReal.half_pos hε.ne'
  obtain ⟨L,hL,hsmall⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (ENNReal.tendsto_nhds_zero.mp htail (ε/2) half)).exists
  have hcore : Tendsto (fun R : ℝ => (R^2)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).inv_tendsto_atTop
  have hb := ENNReal.Tendsto.const_mul (a := volume (Metric.closedBall (0:Space) L))
    (ENNReal.tendsto_ofReal hcore) (Or.inr measure_closedBall_lt_top.ne)
  have hc := ENNReal.Tendsto.const_mul (a := nuMass W) hb (Or.inr (nu_finite W))
  simp only [ENNReal.ofReal_zero,mul_zero] at hc
  filter_upwards [eventually_gt_atTop (0:ℝ), ENNReal.tendsto_nhds_zero.mp hc (ε/2) half] with R hR hr
  refine iSup_le fun t => iSup_le fun x => (distant_le W L R t hR x).trans ?_
  exact (add_le_add hr ((mul_le_mul_right (spatial_tail_potential_le W L hL) _).trans hsmall)).trans_eq
    (ENNReal.add_halves ε)
end HFM.Revised.Numbered
