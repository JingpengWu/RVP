import HFM.Revised.Numbered.Replay

/-! Replay the estimates that take a spatial exponent as an explicit argument.
Only replay declarations whose *type* mentions min W.a 2. Internal uses of
the weaker fixed exponent in other results are left alone. Each new proof
is type-checked by the kernel before it can be used. -/
open Lean Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace HFM.SpatialReplay

private def uncap (e : Expr) : Expr := e.replace fun t => do
  guard (t.isAppOf ``Min.min || t.isAppOf ``min_le_left)
  let .app (.app f a) b := t | none
  guard (a.isAppOf ``Weights.a && b.isAppOf ``OfNat.ofNat)
  guard (b.getAppArgs[1]?.bind Expr.rawNatLit? == some 2)
  return mkApp2 f a a

private partial def replay (n : Name) : CommandElabM Name := do
  let r := Name.str `HFM.SpatialReplay n.getString!
  if (← getEnv).contains r then return r
  let some (.thmInfo ci) := (← getEnv).find? n | return n
  let ty := uncap ci.type
  if ty == ci.type then return n
  let mut refs : NameMap Name := {}
  for k in ci.value.getUsedConstants do
    if !(`HFM).isPrefixOf k then continue
    let k' ← replay k
    if k' != k then refs := refs.insert k k'
  let v := (uncap ci.value).replace fun t => do
    let .const k us := t | none
    return mkConst (← refs.find? k) us
  try
    liftCoreM <| addDecl (.thmDecl {name := r, levelParams := ci.levelParams, type := ty, value := v})
  catch ex =>
    logError m!"While checking {n}"
    throw ex
  return r

run_cmd do
  for suffix in ["lemma_4_1","lemma_4_2","lemma_4_3","Remaining.lemma_4_4",
      "Remaining.lemma_5_2_estimates"] do
    let n := Name.str `HFM.MinimalKernelPort ("HFM.Evolution." ++ suffix)
    let r ← replay n
    if r == n then throwError "No spatial generalization for {n}"
    logInfo m!"{r}"

end HFM.SpatialReplay

noncomputable section
open MeasureTheory HFM.Evolution HFM.Evolution.Remaining HFM.RevisedReplay
open scoped ENNReal
namespace HFM.Revised.Numbered
variable (W : Exponents) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀) (hf : LocalClassicalOpen W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f)

include h₀ hf in
theorem lemma_4_1 :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ times T, ∀ x p, f t (x,p) ≤ C * wZero W.a x) ∧
    (∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ times T, ∀ c,
      ∫⁻ x in Metric.ball c R, densityEN f t x ≤ ENNReal.ofReal (C * wZero W.a c)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ times T, ∀ x,
      ∫⁻ y in {y : Space | 1 ≤ ‖x-y‖}, densityEN f t y / ENNReal.ofReal (‖x-y‖^2)
        ≤ ENNReal.ofReal C) ∧
    (∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ times T, ∀ c,
      ∫⁻ x in Metric.ball c R, ENNReal.ofReal ‖electricField f t x‖ ≤ ENNReal.ofReal C) := by
  exact SpatialReplay.«HFM.Evolution.lemma_4_1» W.legacy f₀ T f
    (revised_to_value_initial W f₀ h₀) (open_to_value_local W _ f₀ T f hf) W.a W.a_gt (le_min le_rfl le_rfl)

include h₀ hf in
theorem lemma_4_2 (R k : ℝ) (hR : 0 < R) (hk : 0 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : Space,
      ∫⁻ z in selectedLabels Z ∩ {z | ‖z.1-c‖ < R},
        ENNReal.ofReal (f₀ z * gamma z.2 * logWeight (gamma z.2)^k)
          ≤ ENNReal.ofReal (C * wZero W.a c) := by
  exact SpatialReplay.«HFM.Evolution.lemma_4_2» W.legacy f₀ T f
    (revised_to_value_initial W f₀ h₀) (open_to_value_local W _ f₀ T f hf) Z W.a R k W.a_gt (le_min le_rfl le_rfl) hR hk

include h₀ hf in
theorem lemma_4_3 :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ t ∈ times T, ∀ x p, background Z t (x,p) ≤ C * wZero W.a x * gamma p^(-W.b)) ∧
      (∀ t ∈ times T, ∀ x, ‖electricField (background Z) t x‖ ≤ C) ∧
      (∀ S ∈ times T, ∀ N : ℝ, 1 ≤ N → energyIncrement Z S ≤ ENNReal.ofReal N →
        (∀ t ∈ Set.Icc 0 S, ∀ x p, truncated Z N t (x,p) ≠ 0 →
          ENNReal.ofReal (gamma p) ≤ ENNReal.ofReal N + energyIncrement Z S) ∧
        (∀ t ∈ Set.Icc 0 S, ∀ x,
          ‖electricField f t x - electricField (truncated Z N) t x‖ ≤ C)) := by
  exact SpatialReplay.«HFM.Evolution.lemma_4_3» W.legacy f₀ T f
    (revised_to_value_initial W f₀ h₀) (open_to_value_local W _ f₀ T f hf) Z W.a W.a_gt (le_min le_rfl le_rfl)

include h₀ hf in
theorem corollary_4_5 (χ : Cutoff) :
    ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧ ∀ S ∈ times T, ∀ N : ℝ,
      1 ≤ N → energyIncrement Z S ≤ ENNReal.ofReal N →
      ∀ t ∈ Set.Icc (0 : ℝ) S, ∀ c : Space,
        ∫⁻ x in Metric.ball c R, ENNReal.ofReal (localEnergy χ (truncated Z N) t x) ≤
          ENNReal.ofReal (C*wZero W.a c) := by
  exact (SpatialReplay.«HFM.Evolution.Remaining.lemma_4_4» W.legacy f₀ T f
    (revised_to_value_initial W f₀ h₀) (open_to_value_local W _ f₀ T f hf) Z χ W.a W.a_gt (le_min le_rfl le_rfl)).2

include h₀ hf in
theorem lemma_5_3 (s : ℝ) (hs : 3 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ℝ, 4 ≤ P →
      (∀ c : Space, ∀ t ∈ times T,
        ∫⁻ y : Space, ENNReal.ofReal (omega s c y) * kineticEN (middlePopulation Z P) t y ≤
          ENNReal.ofReal C * energyTail Z s (P^(1/4 : ℝ)) c) ∧
      (∀ c : Space, ∀ I : Set ℝ, MeasurableSet I → I ⊆ times T →
        ∫⁻ t in I, ∫⁻ y : Space,
          ENNReal.ofReal (omega s c y * ‖electricField f t y‖) * densityEN (middlePopulation Z P) t y ≤
          ENNReal.ofReal C * forceTail Z s (P^(1/4 : ℝ)) c) ∧
      (∀ t ∈ times T, ∀ x,
        densityEN (lowPopulation Z P) t x ≤ ENNReal.ofReal (C * wZero W.a x * (P^(1/4 : ℝ))^3) ∧
        ‖electricField (lowPopulation Z P) t x‖ ≤ C * (1+(P^(1/4 : ℝ))^3)) ∧
      (∀ t ∈ times T, energyIncrement Z t ≤ ENNReal.ofReal P → ∀ x p,
        tailPopulation Z P t (x,p) ≤ C * wZero W.a x * (P+gamma p)^(-W.b)) ∧
      (∀ t ∈ times T, energyIncrement Z t ≤ ENNReal.ofReal P → ∀ x,
        densityEN (tailPopulation Z P) t x ≤ ENNReal.ofReal (C*wZero W.a x*P^(3-W.b)) ∧
        ‖electricField (tailPopulation Z P) t x‖ ≤ C*P^(3-W.b)) := by
  exact SpatialReplay.«HFM.Evolution.Remaining.lemma_5_2_estimates» W.legacy f₀ T f
    (revised_to_value_initial W f₀ h₀) (open_to_value_local W _ f₀ T f hf) Z s W.a hs W.a_gt (le_min le_rfl le_rfl)

end HFM.Revised.Numbered
