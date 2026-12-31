import HFM.Revised.Numbered

/-! Evidence for the 33 numbered results in arXiv:2611.01004v3.
The first declaration of each entry is the numbered result. Additional
declarations record complementary clauses, finiteness or flow existence.
See CORRESPONDENCE.md for the mathematical comparison. -/

open Lean
namespace NumberedPaperAudit

private def port (original : String) : Name := Name.str `HFM.MinimalKernelPort original

private def entries : List (String × List Name) := [
  ("1.1", [
    `HFM.Revised.theorem_1_1_manuscript,
    `HFM.Revised.theorem_1_1,
    `HFM.Revised.initialData_iff_manuscriptData,
    `HFM.Revised.GlobalClassical.slab_norm_lt_top]),
  ("2.1", [
    `HFM.Revised.Numbered.lemma_2_1,
    `HFM.Revised.field_le_radial,
    `HFM.Revised.radial_potential_eq]),
  ("2.2", [
    `HFM.Revised.Numbered.proposition_2_2,
    `HFM.Revised.Numbered.energy_blowup,
    `HFM.Revised.OpenFlow.classical_characteristics]),
  ("3.1", [
    `HFM.Revised.Numbered.lemma_3_1]),
  ("3.2", [
    `HFM.Revised.Numbered.Essential.proposition_3_2]),
  ("3.3", [
    `HFM.Revised.Numbered.Essential.lemma_3_3]),
  ("3.4", [
    `HFM.Revised.Numbered.lemma_3_4]),
  ("3.5", [
    `HFM.Revised.Numbered.lemma_3_5]),
  ("3.6", [
    `HFM.Revised.Numbered.Essential.proposition_3_6]),
  ("3.7", [
    `HFM.Revised.Numbered.Essential.lemma_3_7]),
  ("3.8", [
    `HFM.Revised.Numbered.Essential.lemma_3_8]),
  ("4.1", [
    `HFM.Revised.Numbered.Family.lemma_4_1,
    `HFM.Revised.Numbered.Family.covers]),
  ("4.2", [
    `HFM.Revised.Numbered.Family.lemma_4_2]),
  ("4.3", [
    `HFM.Revised.Numbered.Family.lemma_4_3]),
  ("4.4", [
    `HFM.Revised.Numbered.proposition_4_4]),
  ("4.5", [
    `HFM.Revised.Numbered.Family.corollary_4_5]),
  ("4.6", [
    `HFM.Revised.Numbered.Family.lemma_4_6]),
  ("4.7", [
    `HFM.Revised.Numbered.Family.lemma_4_7]),
  ("4.8", [
    `HFM.Revised.Numbered.Family.lemma_4_8]),
  ("4.9", [
    `HFM.Revised.Numbered.Family.lemma_4_9,
    port "HFM.Evolution.Prop48Scratch.truncated_correctedMoment_finite",
    port "HFM.Evolution.Prop48Scratch.interaction_truncated_lt_top"]),
  ("4.10", [
    `HFM.Revised.Numbered.Family.lemma_4_10]),
  ("4.11", [
    `HFM.Revised.Numbered.Family.proposition_4_11]),
  ("5.1", [
    `HFM.Revised.Numbered.Family.lemma_5_1]),
  ("5.2", [
    `HFM.Revised.Numbered.Family.lemma_5_2]),
  ("5.3", [
    `HFM.Revised.Numbered.Family.lemma_5_3]),
  ("5.4", [
    `HFM.Revised.Numbered.Family.lemma_5_4]),
  ("5.5", [
    `HFM.Revised.Numbered.proposition_5_5,
    `HFM.RevisedReplay.proposition_5_4_port,
    `HFM.Revised.relativistic_increment_bounded]),
  ("6.1", [
    `HFM.Revised.Numbered.lemma_6_1]),
  ("6.2", [
    `HFM.Revised.Numbered.proposition_6_2,
    `HFM.Revised.Numbered.proposition_6_2_sum,
    `HFM.Revised.Numbered.momentum_blowup]),
  ("6.3", [
    `HFM.Revised.Numbered.lemma_6_3,
    `HFM.Revised.Numbered.lemma_6_3_coefficients,
    `HFM.Revised.Numbered.closedFlow_exists]),
  ("6.4", [
    `HFM.Revised.Numbered.proposition_6_4]),
  ("6.5", [
    `HFM.Revised.Numbered.lemma_6_5,
    `HFM.Revised.spatial_cutoff_initial,
    `HFM.Revised.Numbered.spatial_truncations_exist]),
  ("6.6", [
    `HFM.Revised.Numbered.lemma_6_6,
    `HFM.Revised.nr_finite_horizon_exists])
]

/-- Follow references through project declarations only. This distinguishes
supporting results used by the proof from other theorems in the environment. -/
private partial def visit (env : Environment) (n : Name) : StateM NameSet Unit := do
  if !(`HFM).isPrefixOf (privateToUserName n) || (← get).contains n then return
  let some ci := env.find? n | return
  modify (·.insert n)
  for ref in ci.type.getUsedConstants do visit env ref
  if let some val := ci.value? (allowOpaque := true) then
    for ref in val.getUsedConstants do visit env ref

/-- Count only branches with a positive real bound followed immediately by
all samples for the original W, T, B. Stop at any earlier sample binder.
At depth k, those three outer parameters have indices k-1, k-2, k-3.
The lambda binding C then increases each index by one. -/
private partial def familyBounds (e : Expr) (depth : Nat := 0) : Nat := Id.run do
  let sample := ``HFM.Revised.Numbered.Family.Sample
  if let .forallE _ ty body _ := e then
    if ty.isAppOf sample then return 0
    return familyBounds body (depth + 1)
  if let some (a,b) := e.app2? ``And then
    return familyBounds a depth + familyBounds b depth
  let some (ty, p) := e.app2? ``Exists | return 0
  unless ty.isConstOf ``Real && p.isLambda && depth ≥ 3 do return 0
  let some (pos, all) := p.bindingBody!.app2? ``And | return 0
  unless pos.isAppOfArity ``LT.lt 4 && pos.appArg! == mkBVar 0 do return 0
  let zero := pos.appFn!.appArg!
  unless zero.isAppOfArity ``OfNat.ofNat 3 && zero.getAppArgs[1]!.rawNatLit? == some 0 do
    return 0
  let .forallE _ domain _ _ := all | return 0
  let expected := mkApp3 (mkConst sample) (mkBVar depth) (mkBVar (depth-1)) (mkBVar (depth-2))
  return if domain == expected then 1 else 0

/-- Pointwise existence with an unbounded witness must fail extraction. -/
example (_ref : ℝ) : True := by
  fail_if_success
    have : ∃ C : ℝ, ∀ x : ℝ, 0 ≤ C ∧ x ≤ C := by
      family_bound _ref using fun x : ℝ =>
        (show ∃ C : ℝ, 0 ≤ C ∧ x ≤ C from ⟨|x|, abs_nonneg _, le_abs_self _⟩)
  trivial

set_option maxHeartbeats 0 in
run_cmd do
  let counts := [1, 2, 8, 11, 5, 6]
  let expected := counts.zipIdx.flatMap fun (count, i) =>
    (List.range count).map fun j => s!"{i+1}.{j+1}"
  unless entries.map Prod.fst == expected do
    throwError "The paper inventory is incomplete, duplicated or out of order"
  let env ← getEnv
  let used := ((visit env ``HFM.Revised.theorem_1_1).run {}).2
  let mut checked : NameSet := {}
  let mut primary : NameSet := {}
  let mut uniformCount := 0
  for (label, ns) in entries do
    let head :: _ := ns | throwError "No evidence listed for {label}"
    if primary.contains head then throwError "Repeated primary theorem {head}"
    primary := primary.insert head
    for n in ns do
      let some (.thmInfo ci) := env.find? n | throwError "{label} missing theorem {n}"
      if n == head && (label.startsWith "4." || label.startsWith "5.") &&
          label != "4.4" && label != "5.5" then
        let want := if label == "4.1" then 4 else if label == "5.1" then 2 else 1
        let got := familyBounds ci.type
        unless got == want do
          throwError "{label} expected {want} positive bounds before the data, found {got}"
        uniformCount := uniformCount + got
      let axs ← collectAxioms n
      for ax in axs do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{label} {n} depends on {ax}"
      checked := checked.insert n
      let reach := if used.contains n then "reachable" else "separate"
      logInfo m!"[{label}] {n} ({reach})\n  axioms {axs}\n{ci.type}"
  unless uniformCount == 18 do throwError "Incorrect number of uniform estimates"
  logInfo m!"Checked {uniformCount} positive bounds shared across initial data."
  let reachable := (checked.toList.filter used.contains).length
  logInfo m!"Checked {entries.length} paper entries, {checked.toList.length} distinct Lean theorems, {reachable} reachable."

end NumberedPaperAudit
