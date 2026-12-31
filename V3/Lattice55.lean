import HFM.Revised.Numbered

/-!
# arXiv:2611.01004v3, page 38, equation (5.5)

This uses the *full* spatial exponent a. The original proof of (5.3)
uses a weaker exponent at this intermediate step. Extend the checked
specialization of HFM.Revised.Numbered.Spatial to the weighted time-cell
lemma in Framework/Estimates. Two auxiliary names are private in the
original project. They are resolved by module and name. No source edits
or new mathematical axioms are needed.
-/
open Lean Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace ArXivV3.Lattice

/- Invoke the project's proof-term specialization for one additional root.
It submits each newly generated theorem to Lean using addDecl. -/
open Lean Elab Term in
elab "specializeSpatialProof" : term => do
  return mkConst (mkPrivateNameCore `HFM.Revised.Numbered.Spatial `HFM.SpatialReplay.replay)

run_cmd do
  let orig := mkPrivateNameCore `HFM.Framework.Estimates
      `HFM.Evolution.Remaining.Lemma51GeometryReplay.actual_weighted_time_cell_bound
  let port := Name.str `HFM.MinimalKernelPort orig.toString
  unless (← getEnv).contains port do
    throwError "The value-only version of {orig} is missing"
  let n ← specializeSpatialProof port
  if n == port then throwError "Spatial exponent unchanged"
  logInfo m!"Rechecked {n}"

open Lean Elab Term in
elab "timeCellEstimate" : term => do
  let orig := mkPrivateNameCore `HFM.Framework.Estimates
      `HFM.Evolution.Remaining.Lemma51GeometryReplay.actual_weighted_time_cell_bound
  return mkConst (Name.str `HFM.SpatialReplay orig.toString)

open Lean Elab Term in
elab "latticeRow" : term => do
  return mkConst (mkPrivateNameCore `HFM.Framework.Estimates
    `HFM.Evolution.Complete51.lattice_row_bound)

noncomputable section
open MeasureTheory Filter HFM HFM.Evolution HFM.Evolution.Remaining
open HFM.Revised HFM.Revised.Numbered HFM.RevisedReplay HFM.MinimalKernelPort
open scoped ENNReal Topology
attribute [local instance] Measure.Subtype.measureSpace

def point (i : Fin 3 → ℤ) : Space := WithLp.toLp 2 (fun k => (i k : ℝ))

/-- ⟨i-c⟩^(-s) times ⟨i⟩^(-a/2), summed over ℤ³. -/
def envelope (a s : ℝ) (c : Space) :=
  ∑' i : Fin 3 → ℤ, ENNReal.ofReal (omega s c (point i)) *
    ENNReal.ofReal (omega (a/2) 0 (point i))

theorem vanish (a s : ℝ) (ha : 1 < a) (hs : 3 < s) :
    Tendsto (envelope a s) (comap (fun c : Space => ‖c‖) atTop) (𝓝 0) := by
  obtain ⟨R,hR,hrow⟩ := latticeRow s hs
  exact Complete51.paper_lattice_convolution_tendsto s (a/2)
    (by linarith) (by linarith) R hR hrow

theorem individual (W : Exponents) (T : ℝ) (f₀ : Phase → ℝ) (f : Distribution)
    (h₀ : HFM.Revised.InitialData W f₀)
    (hf : LocalClassicalOpen W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (χ : Cutoff) (s : ℝ) (hs : 3 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : Space,
      forceTail Z s 2 c ≤ ENNReal.ofReal C * envelope W.a s c := by
  have hi := revised_to_value_initial W _ h₀
  have hl := open_to_value_local W _ _ _ _ hf
  obtain ⟨A,hA,hcell⟩ := timeCellEstimate hi hl Z χ s W.a hs W.a_gt (le_min le_rfl le_rfl)
  let K := ENNReal.ofReal ((T+2)^s)
  have hK : K * A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA
  refine ⟨(K*A).toReal,ENNReal.toReal_nonneg,?_⟩
  intro c
  have ha : Measurable (fun q : times T × Phase => ‖electricField f q.1 q.2.1‖) :=
    ((«HFM.Evolution.Remaining.Complete52.middle_joint_field» hl).measurable.comp
      (measurable_fst.prodMk measurable_snd.fst)).norm
  have hp (S : ℝ) (hS : S ∈ times T) (N : ℝ) (hN : 1 ≤ N)
      (hAN : energyIncrement Z S ≤ ENNReal.ofReal N) :
      (∫⁻ t in Set.Icc (0:ℝ) S, ∫⁻ z : Phase,
        ENNReal.ofReal (omega s c z.1*‖electricField f t z.1‖*truncated Z N t z)) ≤
        A * envelope W.a s c := by
    convert hcell S hS N hN hAN c using 1
    apply lintegral_congr
    intro t
    apply lintegral_congr
    intro z
    congr 1
    ring
    rfl
  have hfull := «HFM.Evolution.Complete51.full_label_occupation_from_truncated_bound» hi hl Z s
    (by linarith) c (fun t z => ‖electricField f t z.1‖) ha (fun _ _ _ => norm_nonneg _) _ hp
  have ht (q : Phase) :
      (∫⁻ τ : times T, ENNReal.ofReal ‖electricField f τ (Z.flow τ q).1‖) =
        forceIntegral Z q := by
    rw [Measure.Subtype.volume_def]
    exact lintegral_subtype_comap (μ := (volume : Measure ℝ)) (s := times T) measurableSet_Ico
      (fun u => ENNReal.ofReal ‖electricField f u (Z.flow u q).1‖)
  rw [ENNReal.ofReal_toReal hK, mul_assoc]
  unfold forceTail
  refine (lintegral_mono_set Set.inter_subset_left).trans ?_
  simpa only [ht,K] using hfull

/-- The spatial estimate holds uniformly in the initial datum. -/
theorem eq_5_5 (W : Exponents) (T B : ℝ) (χ : Cutoff) (s : ℝ) (hs : 3 < s) :
    ∃ C : ℝ, 0 < C ∧ (∀ d : Family.Sample W T B, ∀ c : Space,
      forceTail d.flow s 2 c ≤ ENNReal.ofReal C * envelope W.a s c) ∧
      Tendsto (fun c : Space => ENNReal.ofReal C * envelope W.a s c)
        (comap (fun c : Space => ‖c‖) atTop) (𝓝 0) := by
  have hb : ∃ C : ℝ, 0 < C ∧ ∀ d : Family.Sample W T B, ∀ c : Space,
      forceTail d.flow s 2 c ≤ ENNReal.ofReal C * envelope W.a s c := by
    apply Extract.promote
    · intro C D h d hh c
      exact (hh c).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal h) le_rfl)
    intro ref
    family_bound ref using fun d : Family.Sample W T B =>
      individual W T d.initial d.solution d.bounded d.classical d.flow χ s hs
  obtain ⟨C,hC,hb'⟩ := hb
  refine ⟨C,hC,hb',?_⟩
  simpa only [mul_zero] using ENNReal.Tendsto.const_mul
    (vanish W.a s W.a_gt hs) (Or.inr (ENNReal.ofReal_ne_top (r := C)))

open Lean in
run_cmd do
  let axs ← collectAxioms ``eq_5_5
  for ax in axs do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "eq_5_5: unexpected axiom {ax}"
  logInfo m!"{ ``eq_5_5 } depends on {axs}"

end
end ArXivV3.Lattice
