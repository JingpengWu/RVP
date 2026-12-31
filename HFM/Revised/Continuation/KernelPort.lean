import HFM.Revised.Continuation.ValueClass
import HFM.Revised.Continuation.Population
import HFM.Revised.Continuation.LocalEstimates
import HFM.Revised.Continuation.WeakTransport
import HFM.Revised.Continuation.InitialBand
import HFM.Revised.Continuation.InitialDensity
import HFM.Revised.OpenCharacteristics
import HFM.Revised.Continuation.WeightBridge
import Lean

/-! Deterministic proof-term adaptation of original proposition_5_4 to reviewed
value-only interfaces, corresponding to revised Proposition 5.5, (5.14).
Every adapted declaration is checked by Lean through addDecl. -/
open Lean Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem HFM.RevisedReplay.classical_characteristics_port (W : HFM.Weights) (d : HFM.Dynamics)
 (f₀ : HFM.Phase → ℝ) (T : ℝ) (f : HFM.Distribution)
 (_h₀ : HFM.RevisedReplay.ValueInitial W f₀) (hf : HFM.RevisedReplay.ValueLocal W d f₀ T f) :
 ∃ Z : HFM.Evolution.Characteristics d T f₀ f, ∀ t ∈ HFM.Evolution.times T,
 ContDiff ℝ 1 (fun z : HFM.Phase => Z.flow t z) ∧
 ContDiff ℝ 1 (fun z : HFM.Phase => (Z.flow t).symm z) :=
 HFM.Revised.OpenFlow.classical_characteristics _ d f₀ T f
 (HFM.RevisedReplay.value_to_polynomial_open W d f₀ T f hf)
namespace MinimalKernelPort
def direct (env : Environment) (n : Name) : Option Name := Id.run do
  if n == `HFM.Evolution.classical_characteristics then return some `HFM.RevisedReplay.classical_characteristics_port
  if n == `HFM.InitialData then return some `HFM.RevisedReplay.ValueInitial
  if n == `HFM.Evolution.LocalClassical then return some `HFM.RevisedReplay.ValueLocal
  if n.toString.endsWith ".population_envelope" then return some `HFM.RevisedReplay.population_envelope
  if n == `HFM.firstOrderSize then return some `HFM.RevisedReplay.valueSize
  let s := n.toString
  if s.startsWith "HFM.Evolution.LocalClassical." then
    return some (String.toName ("HFM.RevisedReplay.ValueLocal." ++ (s.drop "HFM.Evolution.LocalClassical.".length).toString))
  if n.toString.endsWith ".pointwise_component" then return some `HFM.RevisedReplay.pointwise_component
  if n.toString.endsWith ".local_mass_component" then return some `HFM.RevisedReplay.local_mass_component
  if n.toString.endsWith ".far_component" then return some `HFM.RevisedReplay.far_component
  if n.toString.endsWith ".initial_band_weight" then return some `HFM.RevisedReplay.initial_band_weight
  if n.toString.endsWith ".initial_phase_envelope" then return some `HFM.RevisedReplay.initial_phase_envelope
  if n.toString.endsWith ".KineticTraceCandidate.initial_datum_bounded" then return some `HFM.RevisedReplay.WeakTransport.KineticTraceCandidate.initial_datum_bounded_port
  if n.toString.endsWith ".Lemma44Momentum.initial_datum_bounded" then return some `HFM.RevisedReplay.WeakTransport.Lemma44Momentum.initial_datum_bounded_port
  if n.toString.endsWith ".Prop48Scratch.initial_truncated_density_uniform" then return some `HFM.RevisedReplay.Prop48Scratch.initial_truncated_density_uniform
  return none

partial def port (cache : IO.Ref (NameMap Name)) (n : Name) : CommandElabM Name := do
  if let some r := (← liftIO cache.get).find? n then return r
  liftIO <| cache.modify (fun m => m.insert n n)
  let env ← getEnv
  if let some r := direct env n then
    liftIO <| cache.modify (fun m => m.insert n r)
    return r
  let r := Name.str `HFM.MinimalKernelPort n.toString
  if env.contains r then return r
  let some ci := env.find? n | return n
  unless n.toString.startsWith "HFM." || n.toString.startsWith "_private.HFM" do return n
  let some value := ci.value? (allowOpaque := true) | return n
  let refs := ci.type.getUsedConstants ++ value.getUsedConstants
  let mut mp : NameMap Name := {}
  for k in refs do
    if k == n then continue
    let k' ← port cache k
    if k' != k then mp := mp.insert k k'
  if mp.isEmpty then return n
  let tr := fun e : Expr => e.replace fun e =>
    match e with
    | .const k us => (mp.find? k).map (fun k' => .const k' us)
    | .proj k i b =>
      if k == `HFM.Evolution.LocalClassical then
        some (.proj `HFM.RevisedReplay.ValueLocal (if i ≥ 10 then i+1 else i) b)
      else none
    | _ => none
  let ty := tr ci.type
  let val := tr value
  try
    match ci with
    | .defnInfo di =>
      liftCoreM <| addDecl (.defnDecl {name := r, levelParams := ci.levelParams, type := ty, value := val, hints := di.hints, safety := di.safety})
    | _ => liftCoreM <| addDecl (.thmDecl {name := r, levelParams := ci.levelParams, type := ty, value := val})
    liftIO <| cache.modify (fun m => m.insert n r)
    logInfo m!"PORTED {n}"
    return r
  catch ex =>
    logInfo m!"FAILED {n}\n{← ex.toMessageData.toString}"
    throw ex
end MinimalKernelPort
run_cmd do
  let cache ← liftIO <| IO.mkRef ({} : NameMap Name)
  let n ← MinimalKernelPort.port cache `HFM.Evolution.proposition_5_4
  logInfo m!"FINAL {n}"
run_cmd do
  let n := Name.str `HFM.MinimalKernelPort "HFM.Evolution.proposition_5_4"
  let ci ← getConstInfo n
  liftCoreM <| addDecl (.thmDecl {name := `HFM.RevisedReplay.proposition_5_4_port, levelParams := ci.levelParams, type := ci.type, value := mkConst n (ci.levelParams.map Level.param)})
