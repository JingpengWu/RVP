import HFM.Framework.Static

/-! Keep the spatial restriction throughout the triangular shell sum in Lemma 3.7.
The logarithm is on the second endpoint, so (y,q) is the target in (3.21). -/
noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal
namespace HFM.Static.EnergyShell

def nearInteraction (g : Density) : ℝ≥0∞ :=
  ∫⁻ x : E, ∫⁻ y : E, ∫⁻ p : E, ∫⁻ q : E,
    if ‖x-y‖ < 1 then nn (γ p * γ q * L (γ q) / ‖x-y‖ *
      ‖proj (unit (x-y)) (v p-v q)‖^2 * g x p * g y q) else 0

def nearRHS (C F : ℝ) (g : Density) (r : ℕ) : ℝ≥0∞ :=
  nn C * (nn F * Y g r * nearInteraction g) ^ (1 / 2 : ℝ) + nn (C * F) * H g

set_option maxHeartbeats 1800000 in
theorem near_budget :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Density) (F : ℝ), BoundedPhase g F →
      (∑' j : ℕ, ∑' k : {k : ℕ // j ≤ k}, interaction g j k.val) ≤ nn C * nearInteraction g := by
  refine ⟨1, by norm_num, ?_⟩
  intro g F hg
  let μ : Measure (E × E) := volume.prod volume
  have hsection {α β T : Type} [MeasurableSpace α] [MeasurableSpace β]
      [MeasurableSpace T] {ν : Measure α} {η : Measure β} [SFinite η]
      {f : α × β → T} (hf : AEMeasurable f (ν.prod η)) :
      ∀ᵐ x ∂ν, AEMeasurable (fun y => f (x,y)) η := by
    filter_upwards [Measure.ae_ae_of_ae_prod hf.ae_eq_mk] with x hx
    have hx' : (fun y => f (x,y)) =ᵐ[η] (fun y => hf.mk f (x,y)) := hx
    exact ((hf.measurable_mk.comp (measurable_prodMk_left (x := x))).aemeasurable).congr hx'.symm
  have hpack (f : (E × E) → (E × E) → ℝ≥0∞)
      (hf : AEMeasurable (Function.uncurry f) (μ.prod μ)) :
      (∫⁻ z, Function.uncurry f z ∂μ.prod μ) =
        ∫⁻ x, ∫⁻ y, ∫⁻ p, ∫⁻ q, f (x,y) (p,q) := by
    rw [lintegral_prod _ hf, lintegral_prod _ hf.lintegral_prod_right']
    have hs := Measure.ae_ae_of_ae_prod (hsection hf)
    apply lintegral_congr_ae
    filter_upwards [hs] with x hx
    apply lintegral_congr_ae
    filter_upwards [hx] with y hy
    exact lintegral_prod _ hy
  have hγ (p : E) : 0 ≤ γ p := Real.sqrt_nonneg _
  have hscale (j : ℕ) : 0 < scale j := by unfold scale; positivity
  have hlog (j : ℕ) : 0 ≤ logScale j := by
    unfold logScale L
    exact add_nonneg (by norm_num) (Real.log_nonneg (one_le_pow₀ (by norm_num)))
  have hpiece (j : ℕ) : AEMeasurable (Function.uncurry (piece g j)) μ := by
    have he : Function.uncurry (piece g j) = (Prod.snd ⁻¹' shell j).indicator (Function.uncurry g) := by
      funext z
      by_cases hz : z.2 ∈ shell j <;> simp [piece, Function.uncurry_def, Set.indicator, hz]
    rw [he]
    exact hg.measurable.indicator ((shell_partition.1 j).preimage measurable_snd)
  let A (j k : ℕ) (z w : E × E) := nn (γ w.1 * γ w.2 * logScale k / ‖z.1-z.2‖ *
    ‖proj (unit (z.1-z.2)) (v w.1-v w.2)‖^2 * piece g j z.1 w.1 * piece g k z.2 w.2)
  let B (z w : E × E) := nn (γ w.1 * γ w.2 * L (γ w.2) / ‖z.1-z.2‖ *
    ‖proj (unit (z.1-z.2)) (v w.1-v w.2)‖^2 * g z.1 w.1 * g z.2 w.2)
  have hfst : QuasiMeasurePreserving (Prod.fst : E × E → E) μ volume := Measure.quasiMeasurePreserving_fst
  have hsnd : QuasiMeasurePreserving (Prod.snd : E × E → E) μ volume := Measure.quasiMeasurePreserving_snd
  have hmaps₁ := MeasureTheory.QuasiMeasurePreserving.prodMap hfst hfst
  have hmaps₂ := MeasureTheory.QuasiMeasurePreserving.prodMap hsnd hsnd
  have hA (j k : ℕ) : AEMeasurable (Function.uncurry (A j k)) (μ.prod μ) := by
    have ha := (hpiece j).comp_quasiMeasurePreserving hmaps₁
    have hb := (hpiece k).comp_quasiMeasurePreserving hmaps₂
    let T (z : (E × E) × (E × E)) := γ z.2.1 * γ z.2.2 * logScale k / ‖z.1.1-z.1.2‖ *
      ‖proj (unit (z.1.1-z.1.2)) (v z.2.1-v z.2.2)‖^2
    have ht : Measurable T := by dsimp [T]; simp only [proj,unit,v,γ,dot]; simp only [HFM.gamma, HFM.bracket, HFM.velocity]; fun_prop
    exact ((ht.aemeasurable.mul ha).mul hb).ennreal_ofReal
  have hB : AEMeasurable (Function.uncurry B) (μ.prod μ) := by
    have ha := hg.measurable.comp_quasiMeasurePreserving hmaps₁
    have hb := hg.measurable.comp_quasiMeasurePreserving hmaps₂
    let T (z : (E × E) × (E × E)) := γ z.2.1 * γ z.2.2 * L (γ z.2.2) / ‖z.1.1-z.1.2‖ *
      ‖proj (unit (z.1.1-z.1.2)) (v z.2.1-v z.2.2)‖^2
    have ht : Measurable T := by dsimp [T]; simp only [L,proj,unit,v,γ,dot]; simp only [HFM.gamma, HFM.bracket, HFM.velocity, HFM.logWeight]; fun_prop
    exact ((ht.aemeasurable.mul ha).mul hb).ennreal_ofReal
  have hsingle (z w : E × E) : (∑' j, ∑' k, A j k z w) ≤ B z w := by
    obtain ⟨_,hd,hcover⟩ := shell_partition
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (show w.1 ∈ ⋃ j, shell j by rw [hcover]; trivial)
    obtain ⟨l,hl⟩ := Set.mem_iUnion.mp (show w.2 ∈ ⋃ j, shell j by rw [hcover]; trivial)
    have hzj (j : ℕ) (hj : j ≠ i) : ∀ k, A j k z w = 0 := by
      have hn : w.1 ∉ shell j := fun h => Set.disjoint_left.mp (hd j i hj) h hi
      intro k
      simp [A,piece,Set.indicator_of_notMem hn,nn]
    have hzk (k : ℕ) (hk : k ≠ l) : A i k z w = 0 := by
      have hn : w.2 ∉ shell k := fun h => Set.disjoint_left.mp (hd k l hk) h hl
      simp [A,piece,Set.indicator_of_notMem hn,nn]
    rw [tsum_eq_single i (fun j hj => by simp [hzj j hj]), tsum_eq_single l hzk]
    have hweight : logScale l ≤ L (γ w.2) := by
      exact add_le_add_right (Real.log_le_log (hscale l) hl.1) 1 |>.trans_eq (by simp [L,HFM.logWeight])
    apply ENNReal.ofReal_le_ofReal
    simp only [piece,Set.indicator_of_mem hi,Set.indicator_of_mem hl]
    gcongr
    · exact hg.nonneg _ _
    · exact hg.nonneg _ _
    · exact mul_nonneg (hγ _) (hγ _)

  let cut (K : E × E → E × E → ℝ≥0∞) (z w : E × E) :=
    if ‖z.1-z.2‖ < 1 then K z w else 0
  have hcut (K : E × E → E × E → ℝ≥0∞)
      (hm : AEMeasurable (Function.uncurry K) (μ.prod μ)) :
      AEMeasurable (Function.uncurry (cut K)) (μ.prod μ) :=
    hm.indicator (s := {z : (E × E) × (E × E) | ‖z.1.1-z.1.2‖ < 1}) (by measurability)
  have hinter (j k : ℕ) : interaction g j k ≤
      ∫⁻ z, Function.uncurry (cut (A j k)) z ∂μ.prod μ := by
    rw [hpack _ (hcut _ (hA j k))]
    unfold interaction
    rw [← lintegral_const_mul' (nn (logScale k)) _ ENNReal.ofReal_ne_top]
    apply lintegral_mono; intro x
    dsimp only
    rw [← lintegral_const_mul' (nn (logScale k)) _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [show ∀ᵐ y : E, y ∉ Metric.sphere x 1 from
      ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using (Measure.addHaar_sphere (volume : Measure E) x 1))] with y hy
    have hn : ‖x-y‖ ≠ 1 := by simpa [Metric.mem_sphere,dist_eq_norm,norm_sub_rev] using hy
    rcases lt_or_gt_of_ne hn with h|h
    · simp only [Set.indicator, Set.mem_ofPred_eq, if_pos h.le,cut,if_pos h]
      apply le_of_eq
      unfold pairKernel pairShell
      rw [← mul_assoc]
      have hc : nn (logScale k) * nn (‖x-y‖⁻¹) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      rw [← lintegral_const_mul' (nn (logScale k) * nn (‖x-y‖⁻¹)) _ hc]
      apply lintegral_congr; intro p
      rw [← lintegral_const_mul' (nn (logScale k) * nn (‖x-y‖⁻¹)) _ hc]
      apply lintegral_congr; intro q
      dsimp [A]
      unfold nn
      rw [← ENNReal.ofReal_mul (hlog k), ← ENNReal.ofReal_mul (mul_nonneg (hlog k) (inv_nonneg.mpr (norm_nonneg _)))]
      congr 1
      ring
    · simp [Set.indicator,cut,not_le.mpr h,not_lt.mpr h.le]
  calc
    _ ≤ ∑' j : ℕ, ∑' k : ℕ, interaction g j k := ENNReal.tsum_le_tsum fun j =>
      ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _
    _ ≤ ∑' j : ℕ, ∑' k : ℕ, ∫⁻ z, Function.uncurry (cut (A j k)) z ∂μ.prod μ :=
      ENNReal.tsum_le_tsum fun j => ENNReal.tsum_le_tsum fun k => hinter j k
    _ = ∫⁻ z, ∑' j : ℕ, ∑' k : ℕ, Function.uncurry (cut (A j k)) z ∂μ.prod μ := by
      simp_rw [← lintegral_tsum (fun k => hcut _ (hA _ k))]
      exact (lintegral_tsum (fun j => AEMeasurable.tsum (fun k => hcut _ (hA j k)))).symm
    _ ≤ ∫⁻ z, Function.uncurry (cut B) z ∂μ.prod μ := by
      apply lintegral_mono
      intro z
      by_cases hz : ‖z.1.1-z.1.2‖ < 1
      · simpa only [Function.uncurry,cut,if_pos hz] using hsingle z.1 z.2
      · simp [Function.uncurry,cut,hz]
    _ = nearInteraction g := hpack _ (hcut _ hB)
    _ = nn 1 * nearInteraction g := by simp [nn]
end HFM.Static.EnergyShell

open Lean Elab Command
namespace HFM.Static.EnergyShell
set_option maxHeartbeats 0
set_option Elab.async false

/-- Reuse just the shell summation arguments downstream of the budget. -/
private partial def localize (n : Name) : CommandElabM Name := do
  if n == ``I₁ then return ``nearInteraction
  if n == ``averagedRHS then return ``nearRHS
  if n == ``triangular_interaction_budget then return ``near_budget
  let r := Name.str `HFM.LocalShell n.getString!
  if (← getEnv).contains r then return r
  let some (.thmInfo ci) := (← getEnv).find? n | return n
  let uses := ci.type.getUsedConstants
  unless uses.contains ``I₁ || uses.contains ``averagedRHS do return n
  let mut mp : NameMap Name := {}
  for k in uses ++ ci.value.getUsedConstants do
    if !(`HFM.Static).isPrefixOf k then continue
    let k' ← localize k
    if k' != k then mp := mp.insert k k'
  let tr := fun e : Expr => e.replace fun t => do
    let .const k us := t | none
    return mkConst (← mp.find? k) us
  liftCoreM <| addDecl (.thmDecl {name := r, levelParams := ci.levelParams, type := tr ci.type, value := tr ci.value})
  return r

run_cmd do
  for n in [``near_density_ordered_sum,``near_sym_work_bound,``near_phi_bound,
      ``near_log_bound_one,``averagedRHS_scale,``averagedRHS_mono_constant,
      ``averagedRHS_add,``averagedRHS_one_le_two] do
    let _ ← localize n

def strictNear (K : (E × E) × (E × E) → ℝ≥0∞) :=
  {z : (E × E) × (E × E) | ‖z.1.1-z.2.1‖ < 1}.indicator K

private theorem strict_le_closed (g : Density) (K : (E × E) × (E × E) → ℝ≥0∞) :
    phasePairCost (strictNear K) g ≤ phasePairCost (nearPhaseKernel K) g := by
  apply phase_pair_cost_mono
  intro z
  by_cases h : ‖z.1.1-z.2.1‖ < 1
  · simp [strictNear,nearPhaseKernel,h,h.le]
  · simp [strictNear,h]

theorem lemma_3_7 : ∃ C : ℝ, 0 < C ∧ ∀ (g : Density) (F : ℝ), BoundedPhase g F → H g < ⊤ →
    (∫⁻ z : E × E in {z | ‖z.1-z.2‖ < 1},
      nn (‖z.1-z.2‖⁻¹)^2 * ρ (g z.1) * ρ (g z.2)
        ∂((volume : Measure E).prod volume)) ≤ nearRHS C F g 1 ∧
    phasePairCost (strictNear workPairKernel) g ≤ nearRHS C F g 2 ∧
    phasePairCost (strictNear phiPairKernel) g +
      phasePairCost (strictNear logPairKernel) g ≤ nearRHS C F g 2 := by
  obtain ⟨A,hA,ha⟩ := LocalShell.near_density_ordered_sum
  obtain ⟨B,hB,hb⟩ := LocalShell.near_sym_work_bound
  obtain ⟨C,hC,hc⟩ := LocalShell.near_phi_bound
  obtain ⟨D,hD,hd⟩ := LocalShell.near_log_bound_one
  refine ⟨2*A+B+C+D,by positivity,?_⟩
  intro g F hg hH
  have hF := (hg.nonneg 0 0).trans (hg.bound 0 0)
  refine ⟨?_,?_,?_⟩
  · apply le_trans (lintegral_mono_set (show {z : E × E | ‖z.1-z.2‖ < 1} ⊆
        {z | ‖z.1-z.2‖ ≤ 1} from fun z h => (show ‖z.1-z.2‖ < 1 from h).le))
    apply (near_density_pair_le_ordered g F hg).trans
    apply (mul_le_mul' le_rfl (ha g F hg hH)).trans
    rw [show (2:ℝ≥0∞) = nn 2 by norm_num [nn], LocalShell.averagedRHS_scale _ _ _ _ _ (by norm_num)]
    exact LocalShell.averagedRHS_mono_constant _ _ _ _ _ (by linarith) hF
  · apply (strict_le_closed g workPairKernel).trans
    apply le_trans (phase_pair_cost_mono g _ (nearPhaseKernel symWorkPairKernel) ?_)
    · exact (hb g F hg hH).trans (LocalShell.averagedRHS_mono_constant _ _ _ _ _ (by linarith) hF)
    intro z
    exact Set.indicator_mono work_kernel_le_sym z
  · apply (add_le_add (strict_le_closed g phiPairKernel) (strict_le_closed g logPairKernel)).trans
    apply (add_le_add (hc g F hg hH)
      ((hd g F hg hH).trans (LocalShell.averagedRHS_one_le_two D F g hg.nonneg))).trans
    rw [LocalShell.averagedRHS_add C D F g 2 hC.le hD.le hF]
    exact LocalShell.averagedRHS_mono_constant _ _ _ _ _ (by linarith) hF
end HFM.Static.EnergyShell
