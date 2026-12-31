import Lean
import HFM.Revised.Numbered.Relativistic

/-! Extract a common real witness from the constructive part of an estimate.
Opening a proof is only a way to synthesize a candidate. The resulting proof
must type-check with the data universally quantified *inside* the existential.
In particular, a pointwise existence proof alone cannot discharge the goal. -/
open Lean Meta Elab Tactic
namespace HFM.Revised.Numbered.Extract

/-- The auxiliary reference sample is available only when the family is
nonempty. The common witness can then be increased to a positive one. -/
theorem promote {α : Type} {P : ℝ → α → Prop}
    (mono : ∀ C D : ℝ, C ≤ D → ∀ x, P C x → P D x)
    (h : ∀ _ : α, ∃ C : ℝ, ∀ x, 0 ≤ C ∧ P C x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, P C x := by
  by_cases he : Nonempty α
  · obtain ⟨x⟩ := he
    obtain ⟨C,hC⟩ := h x
    exact ⟨C+1,add_pos_of_nonneg_of_pos (hC x).1 one_pos,
      fun y => mono C _ (le_add_of_nonneg_right zero_le_one) y (hC y).2⟩
  · exact ⟨1,one_pos,fun x => (he ⟨x⟩).elim⟩

structure Context where
  varying : Expr
  fixed : Expr
  cache : IO.Ref (Std.HashMap Expr Expr)

private def substitute (ctx : Context) (e : Expr) : Expr :=
  e.replaceFVar ctx.varying ctx.fixed

private def choosePair (e : Expr) : MetaM (Expr × Expr) := do
  return (← mkAppM ``Exists.choose #[e], ← mkAppM ``Exists.choose_spec #[e])

private def unfoldProof (n : Name) (us : List Level) : MetaM Expr := do
  let ci ← getConstInfo n
  let some val := ci.value? (allowOpaque := true) | throwError "No proof body for {n}"
  return val.instantiateLevelParams ci.levelParams us

private def head (e : Expr) : Name := e.getAppFn.constName?.getD .anonymous

/-- Reduce only the proof spine that constructs the bound. For a choice
whose proposition is independent of the sample, use the reference sample.
For dependent numerical estimates, expose their actual witnesses recursively.
Keep each intermediate justification as a kernel-checked auxiliary theorem
to avoid repeatedly inlining long proofs. -/
private partial def expose (ctx : Context) (e : Expr) (path : List Name := []) : MetaM Expr := do
  if let some r := (← ctx.cache.get)[e]? then return r
  let f := e.getAppFn
  let args := e.getAppArgs
  let n := head e
  let next := fun t => expose ctx t path
  let mut r := e
  if n == ``Exists.intro || n == ``And.intro then return e
  if f.isLambda || f.isLet || f.isMData then
    let v := f.consumeMData.betaRev args.reverse (useZeta := true)
    if v == e then
      let .letE _ _ a b _ := f | throwError "cannot reduce {n}"
      return ← next (mkAppN (b.instantiate1 a) args)
    return ← next v
  if n == ``Exists.casesOn || n == ``Exists.rec || n == ``Exists.elim then
    let major := if n == ``Exists.rec then args[4]! else args[3]!
    let k := if n == ``Exists.rec then args[3]! else args[4]!
    let ty ← inferType major
    let (w, hw) ← if ← isDefEq ty (substitute ctx ty) then
        choosePair (substitute ctx major)
      else if args[0]!.isConstOf ``Real || args[0]!.isConstOf ``ENNReal || args[0]!.isConstOf ``Nat then do
        let a ← next major
        unless a.isAppOfArity ``Exists.intro 4 do throwError "Expected existential constructor"
        let w := a.getAppArgs[2]!
        let h := a.getAppArgs[3]!
        let hw ← mkAuxTheorem (mkApp a.getAppArgs[1]! w).headBeta h
        pure (w, hw)
      else choosePair major
    r ← next (mkAppN (mkApp2 k w hw) (args.extract 5 args.size))
  else if n == ``And.casesOn || n == ``And.rec then
    let major := if n == ``And.rec then args[4]! else args[3]!
    let k := if n == ``And.rec then args[3]! else args[4]!
    r ← next (mkAppN (mkApp2 k (.proj ``And 0 major) (.proj ``And 1 major)) (args.extract 5 args.size))
  else if n == ``And.left || n == ``And.right then
    r ← next (mkAppN (.proj ``And (if n == ``And.left then 0 else 1) args[2]!) (args.extract 3 args.size))
  else if let .proj ``And i major := f then
    let a ← next major
    unless a.isAppOfArity ``And.intro 4 do throwError "Expected conjunction constructor"
    r ← next (mkAppN a.getAppArgs[i+2]! args)
  else if n == ``Nonempty.rec || n == ``Nonempty.casesOn then
    let major := if n == ``Nonempty.rec then args[3]! else args[2]!
    let k := if n == ``Nonempty.rec then args[2]! else args[3]!
    let ty ← inferType major
    let p := if ← isDefEq ty (substitute ctx ty) then substitute ctx major else major
    let w ← mkAppM ``Classical.choice #[p]
    r ← next (mkAppN (mkApp k w) (args.extract 4 args.size))
  else if let .const c us := f then
    if path.length > 120 then throwError "Deep reduction: {path.take 20}"
    let v ← unfoldProof c us
    r ← expose ctx (mkAppN v args) (c::path)
  else
    throwError "Cannot extract witness at {f.ctorName} in {path.take 16}"
  ctx.cache.modify (·.insert e r)
  return r

elab "family_bound " ref:ident " using " proof:term : tactic => withMainContext do
  let fixed ← elabTerm ref none
  let fn ← instantiateMVars (← elabTerm proof none)
  let g ← getMainGoal
  let goal ← g.getType
  withLocalDeclD `sample (← inferType fixed) fun x => do
    let ctx : Context := ⟨x,fixed,← IO.mkRef {}⟩
    let a ← expose ctx (mkApp fn x)
    unless a.isAppOfArity ``Exists.intro 4 do throwError "Expected a real bound"
    let w := a.getAppArgs[2]!
    let c := substitute ctx w
    unless ← isDefEq w c do throwError "The proposed bound still varies with the sample: {w}"
    let h ← mkLambdaFVars #[x] a.getAppArgs[3]!
    let some (_,p) := goal.app2? ``Exists | throwError "Expected a family existential"
    let v := mkApp4 (mkConst ``Exists.intro [.succ .zero]) (mkConst ``Real) p c h
    unless ← isDefEq (← inferType h) (mkApp p c) do throwError "Wrong family predicate"
    g.assign v
    replaceMainGoal []

end HFM.Revised.Numbered.Extract
