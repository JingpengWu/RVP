import Theorem11

/-!
# Page 44 of arXiv:2611.01004v3 — nonrelativistic regularization and restart

This file constructs both local approximations with a smooth kernel.
ArXivV3.Paper.theorem_1_1_both_mollified has the type in Theorem11.lean.
Action41.lean and Steps45.lean use these constructions.
Verification.lean compares their statements and proof dependencies.

Time in the restarted problem is measured from σ. Thus W_(σ+t), including
the spatial factor ⟨x-(σ+t)p⟩^(-a), is used at relative time t. The common
time and constants are uniform in σ ∈ [0,T] and the approximation index.
The coefficient estimate for inverse flow derivatives requires compactness
only of the limiting trajectories. There is no global particle speed bound.

The continuation argument joins at a positive time. Equality of the spatial
derivatives on the common slice and the Vlasov equation imply equality of
the full first derivatives. Local uniqueness on the original interval then
identifies the extension. This makes the gluing argument explicit.

Written with AI assistance. The local analysis is adapted from PaperDetails,
HFM/Revised/{Local,DensityLimit,Extension}.lean,
HFM/Framework/LocalConstructionSupport.lean and
V3Local/{ExactCutoffs,LocalNR,Main,Submission}.lean.
All citations refer to the sources in this repository.
-/

/-! ## 1. Regularization. The Banach-space equation, the lifted flow and the initial data. -/

noncomputable section
open Set hiding unit
open MeasureTheory Filter HFM HFM.Evolution HFM.Evolution.Remaining
open scoped ENNReal Topology NNReal
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

namespace ArXivV3.Details.Regularization
open Mollified F04Flow
attribute [local instance] Measure.Subtype.measureSpace
namespace Cloud
variable {r : ℝ} {η : Blob r} {S : Set Phase} [CompactSpace S] (c : Cloud S η)

/-- This is the autonomous vector field on C(supp gₙ, ℝ⁶). -/
def drive44 (X : C(S,Phase)) : C(S,Phase) :=
  ⟨fun z => (velocity .nonrelativistic (X z).2, c.force X (X z).1),by
    have h₁ : Continuous (fun z : S => velocity .nonrelativistic (X z).2) :=
      (F04Velocity.contDiff_velocity .nonrelativistic).continuous.comp X.continuous.snd
    have hfix : Continuous (c.force X) :=
      continuous_iff_continuousAt.mpr fun y => (c.derivative X y).continuousAt
    have h₂ : Continuous (fun z : S => c.force X (X z).1) := hfix.comp X.continuous.fst
    exact h₁.prodMk h₂⟩

theorem drive_lip44 : ∃ L : ℝ≥0, LipschitzWith L c.drive44 := by
  let L := max 1 (2*c.count)
  have hL : 0 ≤ L := zero_le_one.trans (le_max_left _ _)
  refine ⟨⟨L,hL⟩,LipschitzWith.of_dist_le_mul fun X Y => ?_⟩
  simp only [dist_eq_norm]
  apply (ContinuousMap.norm_le (c.drive44 X - c.drive44 Y) (mul_nonneg hL (norm_nonneg (X-Y)))).2
  intro v
  change ‖(velocity .nonrelativistic (X v).2, c.force X (X v).1) -
    (velocity .nonrelativistic (Y v).2, c.force Y (Y v).1)‖ ≤ _
  rw [Prod.norm_def]
  apply max_le
  · have hh := (F04Velocity.lipschitzWith_velocity .nonrelativistic).dist_le_mul (X v).2 (Y v).2
    rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul] at hh
    exact (hh.trans ((norm_snd_le (X v-Y v)).trans ((X-Y).norm_coe_le_norm v))).trans
      (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
  · exact (c.force_lip X Y v).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

theorem ensemble44 : ∃ X : ℝ → C(S,Phase), ContDiff ℝ 1 X ∧ X 0 = labels S ∧
    (∀ t, HasDerivAt X (c.drive44 (X t)) t) ∧
    (∀ Y : ℝ → C(S,Phase), Y 0 = labels S → (∀ t, HasDerivAt Y (c.drive44 (Y t)) t) → Y = X) := by
  obtain ⟨L,hL⟩ := c.drive_lip44
  exact F04Generic.prescribed_global_IVP (fun _ => c.drive44)
    (hL.continuous.comp continuous_snd) L (fun _ => hL) 0 (labels S)
end Cloud
end ArXivV3.Details.Regularization

namespace ArXivV3.Details.Regularization
open Mollified F04Flow
attribute [local instance] Measure.Subtype.measureSpace
open F04PhaseClamp

/-- A regular force and its global phase-space field. -/
structure SmoothField44 (b : ℝ → Space → Space) (F : GlobalField Phase) : Prop where
  actual : ∀ t z, F.toFun t z = (velocity .nonrelativistic z.2, b t z.1)
  value_cont : Continuous (fun q : ℝ × Space => b q.1 q.2)
  gradient_cont : Continuous (fun q : ℝ × Space => fderiv ℝ (b q.1) q.2)
  differentiable : ∀ t, Differentiable ℝ (b t)
  uniform : ∃ B : ℝ≥0, ∀ t x, ‖b t x‖ ≤ B ∧ ‖fderiv ℝ (b t) x‖ ≤ B
  phase_diff : ∀ t, Differentiable ℝ (F.toFun t)
  phase_grad : Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2)
  phase_bound : ∀ t z, ‖fderiv ℝ (F.toFun t) z‖ ≤ F.K
  vol : ∀ t s, MeasurePreserving (flow F t s) volume volume

namespace Cloud
variable {r : ℝ} {η : Blob r} {S : Set Phase} [CompactSpace S] (c : Cloud S η)
theorem regular_field44 (X : ℝ → C(S,Phase)) (hX : Continuous X) :
    ∃ F : GlobalField Phase, SmoothField44 (fun t => c.force (X t)) F := by
  let b := fun t => c.force (X t)
  let B : ℝ≥0 := ⟨c.count,c.nonnegative⟩
  have hpair : Continuous (fun q : ℝ × Space => (X q.1,q.2)) :=
    (hX.comp continuous_fst).prodMk continuous_snd
  have hv : Continuous (fun q : ℝ × Space => b q.1 q.2) := by
    simpa only [Function.comp_def,b] using c.force_cont.comp hpair
  have hd : Continuous (fun q : ℝ × Space => fderiv ℝ (b q.1) q.2) :=
    by simpa only [Function.comp_def,b] using c.force_Dcont.comp hpair
  have hdiff (t : ℝ) : Differentiable ℝ (b t) := fun x =>
    (c.derivative (X t) x).differentiableAt
  have hb (t : ℝ) (x : Space) : ‖fderiv ℝ (b t) x‖ ≤ B := by
    rw [(c.derivative (X t) x).fderiv]
    exact c.sample_bound _ (fun y => (c.hK y).2) (X t) x
  have hp := phaseField_joint_continuity .nonrelativistic b hv hd
  have hl := phaseField_lipschitz .nonrelativistic b B hdiff hb
  let F : GlobalField Phase := ⟨phaseField .nonrelativistic b,hp.1,max 1 B,hl.2⟩
  have hdF (t : ℝ) : Differentiable ℝ (F.toFun t) := fun z =>
    (phaseField_hasFDerivAt .nonrelativistic b t (hdiff t) z).1.differentiableAt
  have hDF : Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) := by
    have he : (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) =
        (fun q : ℝ × Phase => phaseDerivative .nonrelativistic b q.1 q.2) :=
      funext fun q => (phaseField_hasFDerivAt .nonrelativistic b q.1 (hdiff q.1) q.2).2
    rw [he]
    exact hp.2
  have hbound (t : ℝ) (z : Phase) : ‖fderiv ℝ (F.toFun t) z‖ ≤ F.K := by
    rw [(phaseField_hasFDerivAt .nonrelativistic b t (hdiff t) z).2]
    exact hl.1 t z
  have htrace (t : ℝ) (z : Phase) :
      LinearMap.trace ℝ Phase (fderiv ℝ (F.toFun t) z).toLinearMap = 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℝ phaseBasis]
    exact phaseField_fderiv_trace_zero .nonrelativistic b t (hdiff t) z
  refine ⟨F,fun _ _ => rfl,hv,hd,hdiff,⟨B,?_⟩,hdF,hDF,hbound,fun t s =>
    (F04JacobianVolume.flow_measurePreserving F hdF hDF F.K hbound htrace t s).1⟩
  exact fun t x => ⟨c.sample_bound _ (fun y => (c.hK y).1) (X t) x,hb t x⟩

theorem lifted44 : ∃ X : ℝ → C(S,Phase), X 0 = labels S ∧
    (∀ t, HasDerivAt X (c.drive44 (X t)) t) ∧
    (∀ Y : ℝ → C(S,Phase), Y 0 = labels S → (∀ t, HasDerivAt Y (c.drive44 (Y t)) t) → Y = X) ∧
    ∃ F : GlobalField Phase, SmoothField44 (fun t => c.force (X t)) F ∧
      ∀ t (z : S), flow F t 0 z = X t z := by
  obtain ⟨X,hX,h0,hx,hunique⟩ := c.ensemble44
  obtain ⟨F,hF⟩ := c.regular_field44 X hX.continuous
  refine ⟨X,h0,hx,hunique,F,hF,?_⟩
  intro t z
  have h := Classical.choose_spec (F04Generic.prescribed_global_IVP F.toFun F.continuous F.K
    F.lipschitz 0 (z:Phase))
  have he := h.2.2.2 (fun t => X t z) (by rw [h0];rfl) (by
    intro u
    rw [hF.actual]
    exact (ContinuousMap.evalCLM ℝ z (M := Phase)).hasFDerivAt.comp_hasDerivAt u (hx u))
  exact (congrFun he t).symm
end Cloud
end ArXivV3.Details.Regularization

namespace ArXivV3.Details.Regularization
open Mollified F04Flow
attribute [local instance] Measure.Subtype.measureSpace
open HFM.Revised
variable {r : ℝ}

/-- Exact regularized44 system on all of phase space. The characteristic
description, Eulerian description, and their integrability are all recorded. -/
structure Approximation44 (η : Blob r) (a : Phase → ℝ)
    (F : GlobalField Phase) (f : Distribution) (b : ℝ → Space → Space) : Prop where
  regular : SmoothField44 b F
  c1 : ContDiff ℝ 1 (fun q : ℝ × Phase => f q.1 q.2)
  initial : ∀ z, f 0 z = a z
  pos : ∀ t z, 0 ≤ f t z
  compact : ∀ t, HasCompactSupport (f t)
  trans : ∀ t z, f t (flow F t 0 z) = a z
  pull : ∀ t z, f t z = a (flow F 0 t z)
  differential : ∀ t z, deriv (fun s => f s z) t +
    fderiv ℝ (f t) z (velocity .nonrelativistic z.2,b t z.1) = 0
  lagrangian : ∀ t x,
    Integrable (fun z : Phase => a z • Mollified.K η (x-(flow F t 0 z).1)) ∧
    b t x = ∫ z : Phase, a z • Mollified.K η (x-(flow F t 0 z).1)
  eulerian : ∀ t x, Integrable (fun y => density f t y • Mollified.K η (x-y)) ∧
    b t x = Mollified.E η (density f t) x

/-- Solve the regularized44 system for arbitrary compactly supported C¹ data
by the global C(supp a; ℝ⁶) ODE and lift to all labels. -/
theorem regularized44 (η : Blob r) (a : Phase → ℝ) (ha : ContDiff ℝ 1 a)
    (hs : HasCompactSupport a) (hn : ∀ z, 0 ≤ a z) :
    ∃ F f b, Approximation44 η a F f b := by
  have : CompactSpace (tsupport a) := isCompact_iff_compactSpace.mp hs.isCompact
  obtain ⟨L,hL,hK,hLip⟩ := fixed_kernel η
  have hi : Integrable a := ha.continuous.integrable_of_hasCompactSupport hs
  let c : Cloud (tsupport a) η := ⟨fun z => a z,finite_labels hi,L,hL,hK,hLip⟩
  obtain ⟨X,_,_,_,F,hF,hX⟩ := c.lifted44
  let b := fun t => c.force (X t)
  let f : Distribution := fun t z => a (flow F 0 t z)
  have hC (t s : ℝ) := F04InitialDerivative.contDiff_flow_slice F hF.phase_diff hF.phase_grad
    F.K hF.phase_bound t s
  have hT (t : ℝ) (z : Phase) : f t (flow F t 0 z) = a z :=
    congrArg a ((flow_inverse F t 0).1 z)
  have hE (t : ℝ) (x : Space) : b t x = ∫ z : Phase, a z • Mollified.K η (x-(flow F t 0 z).1) := by
    rw [← labels_integral (a := a) (fun z => Mollified.K η (x-(flow F t 0 z).1))]
    unfold b Cloud.force Cloud.sample
    apply integral_congr_ae
    filter_upwards [] with z
    rw [hX]
  obtain ⟨hc,hd⟩ := flow_pullback_C1_vlasov F hF.phase_diff hF.phase_grad F.K
    hF.phase_bound a ha
  refine ⟨F,f,b,hF,hc,fun z => congrArg a (flow_initial F 0 z),
    fun _ _ => hn _,?_,hT,fun _ _ => rfl,?_,fun t x =>
      ⟨kinetic_integrable η hi _ (hC t 0).continuous.fst x,hE t x⟩,?_⟩
  · intro t
    let Y : Phase ≃ₜ Phase := {
      toFun := flow F 0 t
      invFun := flow F t 0
      left_inv := (flow_inverse F 0 t).1
      right_inv := (flow_inverse F 0 t).2
      continuous_toFun := (hC 0 t).continuous
      continuous_invFun := (hC t 0).continuous }
    exact hs.comp_homeomorph Y
  · intro t z
    have h := hd t z
    rw [hF.actual] at h
    exact h
  · intro t x
    let Y : Phase ≃ᵐ Phase := {
      toFun := flow F t 0
      invFun := flow F 0 t
      left_inv := (flow_inverse F t 0).1
      right_inv := (flow_inverse F t 0).2
      measurable_toFun := (hC t 0).continuous.measurable
      measurable_invFun := (hC 0 t).continuous.measurable }
    obtain ⟨hp,he⟩ := push η a f t Y (hF.vol _ _) hi (hT t) x
    exact ⟨hp,(hE t x).trans he⟩

#print axioms regularized44
end ArXivV3.Details.Regularization

namespace ArXivV3.Details.Regularization
open Mollified F04Flow
attribute [local instance] Measure.Subtype.measureSpace

variable {r : ℝ} {η : Blob r} {a : Phase → ℝ} {f : Distribution}
  {F : GlobalField Phase} {b : ℝ → Space → Space}

namespace Approximation44
theorem values (h : Approximation44 η a F f b) :
    (∀ t, 0 ≤ amplitude b t) ∧ (∀ t x, ‖b t x‖ ≤ amplitude b t) ∧
    (∀ u v : ℝ, IntervalIntegrable (amplitude b) volume u v) := by
  obtain ⟨B,hB⟩ := h.regular.uniform
  exact sup_profile b h.regular.value_cont B (fun t x => (hB t x).1)

theorem slopes (h : Approximation44 η a F f b) :
    (∀ t, 0 ≤ slope b t) ∧ (∀ t x, ‖fderiv ℝ (b t) x‖ ≤ slope b t) ∧
    (∀ u v : ℝ, IntervalIntegrable (slope b) volume u v) := by
  obtain ⟨B,hB⟩ := h.regular.uniform
  exact sup_profile (fun t => fderiv ℝ (b t)) h.regular.gradient_cont B
    (fun t x => (hB t x).2)

theorem force_lip (h : Approximation44 η a F f b) (t : ℝ) (x y : Space) :
    ‖b t x - b t y‖ ≤ slope b t * ‖x-y‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => h.regular.differentiable t z) (fun z _ => h.slopes.2.1 t z)
    (convex_univ : Convex ℝ (univ : Set Space)) (mem_univ y) (mem_univ x)

theorem trajectory (h : Approximation44 η a F f b) (t : ℝ) (z : Phase) :
    HasDerivAt (fun u => flow F u 0 z)
      (velocity .nonrelativistic (flow F t 0 z).2,b t (flow F t 0 z).1) t := by
  have hd := (flow_trajectory F 0 z).2 t
  rw [h.regular.actual] at hd
  exact hd

theorem growth_nonneg (h : Approximation44 η a F f b) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ growth b s :=
  add_nonneg hs (intervalIntegral.integral_nonneg hs (fun t _ => h.slopes.1 t))

theorem budget_mono (h : Approximation44 η a F f b) {s t : ℝ} (_hs : 0 ≤ s) (ht : s ≤ t) :
    budget b s ≤ budget b t := by
  unfold budget
  have ha := intervalIntegral.integral_add_adjacent_intervals (h.values.2.2 0 s) (h.values.2.2 s t)
  rw [← ha]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht (fun t _ => h.values.1 t))
end Approximation44
end ArXivV3.Details.Regularization

namespace ArXivV3.Details.Regularization
open Mollified F04Flow
attribute [local instance] Measure.Subtype.measureSpace
open HFM.Revised
variable {r : ℝ} {η : Blob r} {a : Phase → ℝ} {f : Distribution}
  {F : GlobalField Phase} {b : ℝ → Space → Space}
namespace Approximation44
open Growth

theorem inverse_lip (h : Approximation44 η a F f b) (S : ℝ) (hS : 0 ≤ S) (z y : Phase) :
    ‖flow F 0 S z - flow F 0 S y‖ ≤ 2 * Real.exp (growth b S) * ‖z-y‖ := by
  by_cases hzy : z = y
  · simp [hzy]
  let a₁ := flow F 0 S z
  let a₂ := flow F 0 S y
  have hne : a₁ ≠ a₂ := (flow_inverse F 0 S).1.injective.ne hzy
  apply log_to_lip hne hzy (h.growth_nonneg hS)
  let Z := fun t => flow F t 0
  let x := fun t => (Z t a₁).1 - (Z t a₂).1
  let p := fun t => (Z t a₁).2 - (Z t a₂).2
  let u := fun t => velocity .nonrelativistic (Z t a₁).2 - velocity .nonrelativistic (Z t a₂).2
  let w := fun t => b t (Z t a₁).1 - b t (Z t a₂).1
  let d := fun t => d2 (Z t a₁) (Z t a₂)
  let q := fun t => (2*inner ℝ (x t) (u t) + 2*inner ℝ (p t) (w t)) / d t
  have hpos (t : ℝ) : 0 < d t := d2_pos ((flow_inverse F t 0).1.injective.ne hne)
  have hz (v : Phase) : Continuous (fun t => Z t v) := (flow_trajectory F 0 v).1.continuous
  have hx : Continuous x := (hz a₁).fst.sub (hz a₂).fst
  have hp : Continuous p := (hz a₁).snd.sub (hz a₂).snd
  have hv := (F04Velocity.contDiff_velocity .nonrelativistic).continuous
  have hu : Continuous u := (hv.comp (hz a₁).snd).sub (hv.comp (hz a₂).snd)
  have hb (v : Phase) : Continuous (fun t => b t (Z t v).1) :=
    h.regular.value_cont.comp (continuous_id.prodMk (hz v).fst)
  have hw : Continuous w := (hb a₁).sub (hb a₂)
  have hd : Continuous d := (hx.norm.pow 2).add (hp.norm.pow 2)
  have hq : Continuous q :=
    ((continuous_const.mul (hx.inner hu)).add (continuous_const.mul (hp.inner hw))).div hd
      (fun t => (hpos t).ne')
  have hder (t : ℝ) : HasDerivAt (fun s => Real.log (d s)) (q t) t := by
    have h1 : HasDerivAt x (u t) t :=
      (hasFDerivAt_fst.comp_hasDerivAt t (h.trajectory t a₁)).sub
        (hasFDerivAt_fst.comp_hasDerivAt t (h.trajectory t a₂))
    have h2 : HasDerivAt p (w t) t :=
      (hasFDerivAt_snd.comp_hasDerivAt t (h.trajectory t a₁)).sub
        (hasFDerivAt_snd.comp_hasDerivAt t (h.trajectory t a₂))
    exact (h1.norm_sq.add h2.norm_sq).log (hpos t).ne'
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hS
    (hd.log (fun t => (hpos t).ne')).continuousOn (fun t _ => hder t) (hq.intervalIntegrable 0 S)
  have h0 : d 0 = d2 a₁ a₂ := by simp [d,Z,flow_initial]
  have h1 : d S = d2 z y := by
    unfold d Z a₁ a₂
    exact congrArg₂ d2 ((flow_inverse F S 0).2 z) ((flow_inverse F S 0).2 y)
  rw [h1,h0] at hft
  rw [← neg_sub (Real.log (d2 z y)) (Real.log (d2 a₁ a₂))]
  apply (neg_le_abs _).trans
  rw [← hft, ← Real.norm_eq_abs]
  have hbi := h.slopes.2.2 0 S
  have heq : (∫ t in (0:ℝ)..S, 1 + slope b t) = growth b S := by
    rw [intervalIntegral.integral_add intervalIntegrable_const hbi]; simp [growth]
  rw [← heq]
  apply intervalIntegral.norm_integral_le_of_norm_le hS _ (intervalIntegrable_const.add hbi)
  filter_upwards [] with t _
  have huv : ‖u t‖ ≤ ‖p t‖ := by
    simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using
      (F04Velocity.lipschitzWith_velocity .nonrelativistic).dist_le_mul (Z t a₁).2 (Z t a₂).2
  have hwv : ‖w t‖ ≤ slope b t * ‖x t‖ := h.force_lip t _ _
  unfold q
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (hpos t),div_le_iff₀ (hpos t)]
  exact pair_rate _ _ _ _ _ (h.slopes.1 t) huv hwv
end Approximation44
end ArXivV3.Details.Regularization
namespace ArXivV3.Details.Regularization
open Mollified F04Flow
attribute [local instance] Measure.Subtype.measureSpace
open HFM.Revised
variable {r : ℝ} {η : Blob r} {a : Phase → ℝ} {f : Distribution}
  {F : GlobalField Phase} {b : ℝ → Space → Space}
namespace Approximation44
open Growth

theorem grad (h : Approximation44 η a F f b)
    (ha : ContDiff ℝ 1 a) (G : ℝ) (hG : 0 ≤ G) (hg : ∀ z, ‖fderiv ℝ a z‖ ≤ G)
    (s : ℝ) (hs : 0 ≤ s) (z : Phase) :
    ‖fderiv ℝ (f s) z‖ ≤ (2*G)*Real.exp (growth b s) := by
  have hd := F04InitialDerivative.contDiff_flow_slice F h.regular.phase_diff h.regular.phase_grad
    F.K h.regular.phase_bound 0 s
  have h1 : ‖fderiv ℝ (flow F 0 s) z‖ ≤ 2*Real.exp (growth b s) :=
    norm_fderiv_le_of_lip' ℝ (by positivity) (Eventually.of_forall (fun v => h.inverse_lip s hs v z))
  have he : f s = a ∘ (flow F 0 s) := funext (h.pull s)
  rw [he,fderiv_comp _ (ha.differentiable one_ne_zero _) (hd.differentiable one_ne_zero z)]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (hg _) h1 (norm_nonneg _) hG).trans_eq (by ring))

theorem slice (h : Approximation44 η a F f b) (t : ℝ) : ContDiff ℝ 1 (f t) :=
  h.c1.comp (contDiff_const.prodMk contDiff_id)

end Approximation44
end ArXivV3.Details.Regularization

namespace ArXivV3.Details.Page44
open Growth HFM.Revised HFM.Revised.V3Local

/-- The full shifted W, with the absolute physical time as its argument. -/
def weight (W : Exponents) (s : ℝ) (z : Phase) :=
  wZero W.a (z.1-s • z.2) * gamma z.2 ^ (-W.b)

theorem weight_eq (W : Exponents) (s : ℝ) (z : Phase) :
    weight W s z = HFM.transportedWeight W.legacy .nonrelativistic s z := by
  simp [weight,wZero,HFM.transportedWeight,HFM.spatialWeight,HFM.momentumWeight,
    Exponents.legacy,velocity]

theorem weight_le (W : Exponents) (s : ℝ) (z : Phase) :
    weight W s z ≤ gamma z.2 ^ (-W.b) :=
  mul_le_of_le_one_left (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (weight_unit W _)

theorem weight_unit44 (W : Exponents) (s : ℝ) (z : Phase) :
    weight W s z ≤ 1 := by
  have h1 : 1 ≤ gamma z.2 := by
    unfold gamma bracket
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖z.2‖])
  exact (weight_le W s z).trans
    (Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith [W.b_gt]))

theorem positive_weight (W : Exponents) (s : ℝ) (z : Phase) : 0 ≤ weight W s z :=
  by unfold weight gamma wZero bracket; positivity

/-- Data at initial time s, with separate value and derivative budgets. -/
structure Datum (W : Exponents) (s B D : ℝ) (a : Phase → ℝ) : Prop where
  c1 : ContDiff ℝ 1 a
  pos : ∀ z, 0 ≤ a z
  value : ∀ z, |a z| ≤ B * weight W s z
  gradient : ∀ z, ‖fderiv ℝ a z‖ ≤ D

/- The cutoffs from V3Local.ExactCutoffs are differentiated directly, since
the new datum is bounded by W_s, with no W_0 requirement. -/
private theorem radial_c1 (χ : Cutoff) (hc : ContDiff ℝ 1 χ.chi) (R : ℝ) (hR : 0 < R) :
    ContDiff ℝ 1 (fun z : Phase => χ.chi (‖z.1‖ / R)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z.1 = 0
  · have he : (fun q : Phase => χ.chi (‖q.1‖ / R)) =ᶠ[𝓝 z] (fun _ => (1 : ℝ)) := by
      have hev : ∀ᶠ q : Phase in 𝓝 z, ‖q.1‖ < R := by
        exact (continuous_norm.comp continuous_fst).continuousAt.eventually_lt_const
          (by simpa [hz] using hR)
      filter_upwards [hev] with q hq
      exact χ.one _ ⟨div_nonneg (norm_nonneg _) hR.le,
        (div_le_one hR).2 hq.le⟩
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact hc.contDiffAt.comp z ((contDiffAt_fst.norm ℝ hz).div_const R)

private theorem radial_lip (χ : Cutoff) : ∃ K : NNReal, ∀ L : ℝ, 1 ≤ L →
    LipschitzWith K (fun z : Phase => χ.chi (‖z.1‖ / L)) := by
  have hc : ContDiff ℝ 2 χ.chi := χ.smooth.of_le (by change ((2 : ℕ∞) : WithTop ℕ∞) ≤ _; exact WithTop.coe_le_coe.mpr le_top)
  have hcont : Continuous (deriv χ.chi) := hc.continuous_deriv (by norm_num)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  let K : NNReal := ⟨max M 0, le_max_right _ _⟩
  have hb (r : ℝ) (hr : 0 ≤ r) : ‖deriv χ.chi r‖ ≤ K := by
    by_cases h2 : r ≤ 2
    · exact (hM r ⟨hr,h2⟩).trans (le_max_left _ _)
    · have he : χ.chi =ᶠ[𝓝 r] (fun _ => (0 : ℝ)) := by
        filter_upwards [eventually_gt_nhds (lt_of_not_ge h2)] with s hs
        exact χ.zero s hs.le
      rw [he.deriv_eq, deriv_const]
      simp
  have hχ : LipschitzOnWith K χ.chi (Set.Ici 0) :=
    (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnnorm_deriv_le
      (fun r _ => (hc.differentiable (by norm_num)).differentiableAt)
      (fun r hr => by exact_mod_cast hb r hr)
  refine ⟨K, fun L hL => LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
  have hLp : 0 < L := by linarith
  have ht := hχ.dist_le_mul (x := ‖x.1‖ / L) (div_nonneg (norm_nonneg _) hLp.le)
    (y := ‖y.1‖ / L) (div_nonneg (norm_nonneg _) hLp.le)
  refine ht.trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hLp]
  calc
    |‖x.1‖ - ‖y.1‖| / L ≤ ‖x.1 - y.1‖ / L := by gcongr; exact abs_norm_sub_norm_le _ _
    _ ≤ ‖x.1 - y.1‖ := div_le_self (norm_nonneg _) hL
    _ ≤ dist x y := by simpa [dist_eq_norm] using norm_fst_le (x-y)

private theorem snd_c1 (χ : Cutoff) (hc : ContDiff ℝ 1 χ.chi) (R : ℝ) (hR : 0 < R) :
    ContDiff ℝ 1 (fun z : Phase => χ.chi (‖z.2‖ / R)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z.2 = 0
  · have he : (fun q : Phase => χ.chi (‖q.2‖ / R)) =ᶠ[𝓝 z] (fun _ => (1 : ℝ)) := by
      have hev : ∀ᶠ q : Phase in 𝓝 z, ‖q.2‖ < R := by
        exact (continuous_norm.comp continuous_snd).continuousAt.eventually_lt_const
          (by simpa [hz] using hR)
      filter_upwards [hev] with q hq
      exact χ.one _ ⟨div_nonneg (norm_nonneg _) hR.le,
        (div_le_one hR).2 hq.le⟩
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact hc.contDiffAt.comp z ((contDiffAt_snd.norm ℝ hz).div_const R)

private theorem snd_bound (χ : Cutoff) (r : ℝ) (L : NNReal)
    (h : LipschitzWith L (fun z : Phase => χ.chi (‖z.1‖ / r))) (z : Phase) :
    ‖fderiv ℝ (fun z : Phase => χ.chi (‖z.2‖ / r)) z‖ ≤ L := by
  have hh : LipschitzWith L (fun z : Phase => χ.chi (‖z.2‖ / r)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have he : dist x.swap y.swap = dist x y := by
      simp only [Prod.dist_eq,Prod.fst_swap,Prod.snd_swap]
      exact max_comm _ _
    have hb := h.dist_le_mul x.swap y.swap
    rw [he] at hb
    exact hb
  exact norm_fderiv_le_of_lipschitz ℝ hh

private theorem grad_product {u v : Phase → ℝ} (hu : ContDiff ℝ 1 u)
    (hv : ContDiff ℝ 1 v) (z : Phase) (A B C D : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h1 : |u z| ≤ A) (h2 : |v z| ≤ B)
    (h3 : ‖fderiv ℝ u z‖ ≤ C) (h4 : ‖fderiv ℝ v z‖ ≤ D) :
    ‖fderiv ℝ (u*v) z‖ ≤ A*D + B*C := by
  rw [fderiv_mul (hu.differentiable (by norm_num) z) (hv.differentiable (by norm_num) z)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul h1 h4 (norm_nonneg _) ha) (mul_le_mul h2 h3 (norm_nonneg _) hb)


theorem cutoffs (W : Exponents) (χ : Cutoff) (B D : ℝ)
    (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ s a, Datum W s B D a →
      (∀ n, Datum W s B G (cutoffData χ a n)) ∧
      (∀ K : Set Phase, IsCompact K → ∃ N : ℕ, ∀ n, N ≤ n → ∀ z ∈ K, cutoffData χ a n z = a z) ∧
      (∀ n, HasCompactSupport (cutoffData χ a n)) := by
  obtain ⟨L,hL⟩ := radial_lip χ
  refine ⟨B*(2*(L:ℝ))+D,by positivity,?_⟩
  intro s a ha
  let R (n : ℕ) : ℝ := (n:ℝ)+1
  have hp (n : ℕ) : 0 < R n := by unfold R; positivity
  have h1 (n : ℕ) : 1 ≤ R n := by unfold R; linarith [Nat.cast_nonneg (α := ℝ) n]
  let u (n : ℕ) (z : Phase) := χ.chi (‖z.1‖ / R n)
  let v (n : ℕ) (z : Phase) := χ.chi (‖z.2‖ / R n)
  let k (n : ℕ) : Phase → ℝ := u n * v n
  have su (n : ℕ) : ContDiff ℝ 1 (u n) := radial_c1 χ (χ.smooth.of_le (by simp)) _ (hp n)
  have sv (n : ℕ) : ContDiff ℝ 1 (v n) :=
    snd_c1 χ (χ.smooth.of_le (by simp)) _ (hp n)
  have sk (n : ℕ) : ContDiff ℝ 1 (k n) := (su n).mul (sv n)
  have un (n : ℕ) (z : Phase) : 0 ≤ u n z := χ.nonneg _ (div_nonneg (norm_nonneg _) (hp n).le)
  have vn (n : ℕ) (z : Phase) : 0 ≤ v n z := χ.nonneg _ (div_nonneg (norm_nonneg _) (hp n).le)
  have ul (n : ℕ) (z : Phase) : u n z ≤ 1 := χ.le_one _ (div_nonneg (norm_nonneg _) (hp n).le)
  have vl (n : ℕ) (z : Phase) : v n z ≤ 1 := χ.le_one _ (div_nonneg (norm_nonneg _) (hp n).le)
  have kn (n : ℕ) (z : Phase) : 0 ≤ k n z := mul_nonneg (un n z) (vn n z)
  have kl (n : ℕ) (z : Phase) : k n z ≤ 1 := mul_le_one₀ (ul n z) (vn n z) (vl n z)
  have kc (n : ℕ) : HasCompactSupport (k n) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0:Phase) (2*R n))
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,not_le,lt_max_iff] at hz
    change u n z * v n z = 0
    rcases hz with hx|hp'
    · exact mul_eq_zero_of_left (χ.zero _ ((le_div_iff₀ (hp n)).mpr hx.le)) _
    · exact mul_eq_zero_of_right _ (χ.zero _ ((le_div_iff₀ (hp n)).mpr hp'.le))
  have du (n : ℕ) (z : Phase) : ‖fderiv ℝ (u n) z‖ ≤ L :=
    norm_fderiv_le_of_lipschitz ℝ (hL _ (h1 n))
  have dv (n : ℕ) (z : Phase) : ‖fderiv ℝ (v n) z‖ ≤ L := by
    exact snd_bound χ _ L (hL _ (h1 n)) z
  have dk (n : ℕ) (z : Phase) : ‖fderiv ℝ (k n) z‖ ≤ 2*(L:ℝ) := by
    have h := grad_product (su n) (sv n) z 1 1 L L zero_le_one zero_le_one
      (by rw [abs_of_nonneg (un n z)]; exact ul n z) (by rw [abs_of_nonneg (vn n z)]; exact vl n z)
      (du n z) (dv n z)
    simpa only [one_mul,two_mul] using h
  have hkeq (n : ℕ) : cutoffData χ a n = a * k n := rfl

  refine ⟨?_,?_,?_⟩
  · intro n
    refine ⟨ha.c1.mul (sk n),fun z => mul_nonneg (ha.pos z) (kn n z),?_,?_⟩
    · intro z
      rw [hkeq,Pi.mul_apply,abs_mul,abs_of_nonneg (kn n z)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (kl n z)).trans (ha.value z)
    · intro z
      have hh : |a z| ≤ B := (ha.value z).trans (mul_le_of_le_one_right hB (weight_unit44 _ _ _))
      have hb : |k n z| ≤ 1 := by rw [abs_of_nonneg (kn n z)]; exact kl n z
      have h := grad_product ha.c1 (sk n) z B 1 D (2*(L:ℝ)) hB zero_le_one
        hh hb (ha.gradient z) (dk n z)
      rw [one_mul] at h
      exact h
  · intro K hK
    obtain ⟨m,_,hm⟩ := hK.isBounded.exists_pos_norm_lt
    obtain ⟨N,hN⟩ := exists_nat_ge m
    refine ⟨N,fun n hn z hz => ?_⟩
    have hh : ‖z‖ ≤ R n := by
      unfold R
      linarith [hm z hz,(Nat.cast_le.mpr hn : (N:ℝ) ≤ (n:ℝ))]
    have he (x : Space) (h : ‖x‖ ≤ ‖z‖) := χ.one (‖x‖/R n)
      ⟨div_nonneg (norm_nonneg _) (hp n).le,(div_le_one (hp n)).mpr (h.trans hh)⟩
    change a z * (u n z * v n z) = _
    unfold u v
    rw [he z.1 (norm_fst_le z),he z.2 (norm_snd_le z),mul_one,mul_one]

  · intro n
    rw [hkeq n]
    exact (kc n).mul_left

#print axioms cutoffs
end ArXivV3.Details.Page44

end

/-! ## 2. Transported weights, the uniform logarithmic estimate and common time. -/

noncomputable section
open Set hiding unit
open MeasureTheory Filter HFM HFM.Evolution HFM.Evolution.Remaining
open scoped ENNReal Topology NNReal
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

namespace ArXivV3.Details.Page44
open Growth HFM.Revised

/-- The spatial exponent used only for an integrable field envelope. The
weight of the distribution itself retains the full exponent of (1.4). -/
def major (W : Exponents) : Exponents :=
  ⟨F05.densityExponent W.legacy, W.b, by
    have h : 1 < min W.a 3 := lt_min W.a_gt (by norm_num)
    change 1 < (1 + min W.a 3)/2
    linarith, W.b_gt⟩

theorem majorant (W : Exponents) (T B : ℝ) (hT : 0 ≤ T) (hB : 0 ≤ B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc (0:ℝ) (T+1), ∀ g : Phase → ℝ,
      Measurable g → (∀ z, |g z| ≤ B * weight W s z) → ∀ x : Space,
      Integrable (fun p : Space => g (x,p)) ∧
      |∫ p : Space, g (x,p)| ≤ M*wZero (major W).a x := by
  obtain ⟨L,hL,h⟩ := F05.transported_density_majorant W.legacy (T+1) (by positivity)
  refine ⟨L*B,by positivity,?_⟩
  intro s hs g hmeas he x
  exact h .nonrelativistic s hs g B hmeas hB
    (fun z => (he z).trans_eq (by rw [weight_eq])) x


theorem momentum_regular (W : Exponents) (K G : ℝ) (hK : 0 ≤ K) (hG : 0 ≤ G) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (g : Phase → ℝ) (D : ℝ), 1 ≤ D →
      ContDiff ℝ 1 g → (∀ z, |g z| ≤ K*gamma z.2^(-W.b)) →
      (∀ z, ‖fderiv ℝ g z‖ ≤ G*D) →
      ∀ x y : Space, |(∫ p : Space, g (x,p))-(∫ p : Space, g (y,p))| ≤
        A*D^(1-3/W.b)*‖x-y‖^(1-3/W.b) := by
  obtain ⟨A,hA,hh⟩ := density_holder_estimate W.b W.b_gt
  refine ⟨A*K^(3/W.b)*G^(1-3/W.b),by positivity,?_⟩
  intro g D hd hc hv hg x y
  have hD : 0 ≤ D := by linarith
  have hh1 (a p : Space) : |g (a,p)| ≤ K*gamma p^(-W.b) := by
    exact hv (a,p)
  have hh2 (a c p : Space) : |g (a,p)-g (c,p)| ≤ G*D*‖a-c‖ := by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hc.differentiable (by norm_num) z) (fun z _ => hg z)
      (convex_univ : Convex ℝ (univ : Set Phase)) (mem_univ (c,p)) (mem_univ (a,p))
    simpa [Real.norm_eq_abs,Prod.norm_def] using h
  apply ((hh g K (G*D) hK (by positivity) hc.continuous hh1 hh2).2 x y).trans_eq
  rw [Real.mul_rpow (by positivity : 0 ≤ G*D) (norm_nonneg _), Real.mul_rpow hG hD]
  ring

end ArXivV3.Details.Page44

namespace ArXivV3.Details.Regularization
open Mollified F04Flow HFM.Revised Page44
variable {r : ℝ} {η : Blob r} {a : Phase → ℝ} {f : Distribution}
  {F : GlobalField Phase} {b : ℝ → Space → Space}
namespace Approximation44
open Growth

theorem momentum (h : Approximation44 η a F f b) (s : ℝ) (hs : 0 ≤ s) (z : Phase) :
    ‖(flow F s 0 z).2-z.2‖ ≤ budget b s := by
  let Z := fun t => flow F t 0 z
  have hz : Continuous Z := (flow_trajectory F 0 z).1.continuous
  have he : Continuous (fun t => b t (Z t).1) :=
    h.regular.value_cont.comp (continuous_id.prodMk hz.fst)
  have h0 : Z 0 = z := flow_initial F _ z
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hz.snd.continuousOn
    (fun t _ => hasFDerivAt_snd.comp_hasDerivAt t (h.trajectory t z)) (he.intervalIntegrable _ _)
  rw [h0] at hf
  change ‖(Z s).2-z.2‖ ≤ _
  rw [← hf]
  apply intervalIntegral.norm_integral_le_of_norm_le hs _ (h.values.2.2 0 s)
  filter_upwards [] with t _
  exact h.values.2.1 t _

/-- Absolute restart time σ. Relative time s runs from 0 to 1.
The proof works with the transported coordinate rather than the position. -/
theorem drift (h : Approximation44 η a F f b)
    (T σ s : ℝ) (hσ : σ ∈ Icc 0 T) (hs : s ∈ Icc 0 1)
    (he : budget b s ≤ 1) (z : Phase) :
    let q := flow F s 0 z
    ‖(q.1 - (σ+s) • q.2) - (z.1 - σ • z.2)‖ ≤ T+2 := by
  let Z := fun t => flow F t 0 z
  let X := fun t : ℝ => (Z t).1 - t • z.2
  have hx (t : ℝ) (ht : t ∈ Icc 0 s) : HasDerivWithinAt X ((Z t).2-z.2) (Icc 0 s) t := by
    have h1 := hasFDerivAt_fst.comp_hasDerivAt t (h.trajectory t z)
    have hd := h1.sub ((hasDerivAt_id t).smul_const z.2)
    rw [one_smul] at hd
    exact hd.hasDerivWithinAt
  have hp (t : ℝ) (ht : t ∈ Icc 0 s) : ‖(Z t).2-z.2‖ ≤ 1 :=
    (h.momentum t ht.1 z).trans ((h.budget_mono ht.1 ht.2).trans he)
  have hZ : X 0 = z.1 := by simp [X,Z,flow_initial]
  have hv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hx hp (convex_Icc 0 s)
    (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1)
  rw [hZ,sub_zero,Real.norm_eq_abs,abs_of_nonneg hs.1,one_mul] at hv
  have hpos := add_nonneg hσ.1 hs.1
  have hh : ‖(σ+s) • ((Z s).2-z.2)‖ ≤ σ+s := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hpos]
    exact mul_le_of_le_one_right hpos (hp s ⟨hs.1,le_rfl⟩)
  have hid : (Z s).1 - (σ+s) • (Z s).2 - (z.1 - σ • z.2) =
      (X s-z.1) - (σ+s) • ((Z s).2-z.2) := by
    unfold X
    rw [smul_sub,add_smul σ s z.2]
    abel
  change ‖(Z s).1 - (σ+s) • (Z s).2 - (z.1 - σ • z.2)‖ ≤ _
  rw [hid]
  exact (norm_sub_le _ _).trans (by linarith [hs.2,hσ.2])

def weightedCap (W : Exponents) (T B : ℝ) := B*((T+2+2)^W.a * (1+1:ℝ)^W.b)

theorem value (h : Approximation44 η a F f b)
    (W : Exponents) (T σ B : ℝ) (hσ : σ ∈ Icc 0 T)
    (hB : 0 ≤ B) (hv : ∀ z, |a z| ≤ B*weight W σ z)
    (s : ℝ) (hs : s ∈ Icc 0 1) (he : budget b s ≤ 1) (z : Phase) :
    |f s z| ≤ weightedCap W T B*weight W (σ+s) z := by
  let y := flow F 0 s z
  have hy : flow F s 0 y = z := (flow_inverse F s 0).2 z
  have hx := h.drift T σ s hσ hs he y
  dsimp only at hx
  have hp := h.momentum s hs.1 y
  rw [hy,norm_sub_rev] at hx
  rw [hy] at hp
  have hw := displacement_weight W _ _ (T+2) hx
  have hm := momentum_shift W z.2 y.2 1 zero_le_one
    ((le_abs_self _).trans ((Action.gamma_lip _ _).trans (hp.trans he)))
  rw [h.pull]
  apply (hv y).trans
  have hT : 0 ≤ T := hσ.1.trans hσ.2
  unfold weightedCap weight
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hw hm
    (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (by unfold wZero bracket; positivity)) hB).trans_eq
    (by ring)


/-- The dependence on a fixed regularization radius disappears here.
The constants are chosen before the mollifier, datum and flow. -/
theorem logarithmic (W : Exponents) (B G : ℝ) (hB : 0 ≤ B) (hG : 0 ≤ G) (T : ℝ) (hT : 0 ≤ T) :
    ∃ A V C : ℝ, 1 ≤ A ∧ 0 ≤ V ∧ 0 ≤ C ∧
    ∀ σ ∈ Icc (0:ℝ) T, ∀ {r : ℝ} {η : Blob r} {a : Phase → ℝ} {f : Distribution}
      {F : GlobalField Phase} {b : ℝ → Space → Space}, Approximation44 η a F f b →
      ContDiff ℝ 1 a → (∀ z, |a z| ≤ B*weight W σ z) → (∀ z, ‖fderiv ℝ a z‖ ≤ G) →
      ∀ s ∈ Icc (0:ℝ) 1, budget b s ≤ 1 →
      amplitude b s ≤ V ∧ slope b s ≤ C*(1+Real.log (A*Real.exp (growth b s))) := by
  let β := 1 - 3/W.b
  have hb : 0 < W.b := by linarith [W.b_gt]
  have hβ : 0 < β := by unfold β; rw [sub_pos,div_lt_one hb]; exact W.b_gt
  have hb' : β < 1 := by unfold β; linarith [div_pos (show (0:ℝ) < 3 by norm_num) hb]
  let U := weightedCap W T B
  have hU : 0 ≤ U := by unfold U weightedCap;positivity
  obtain ⟨M,hM,hρ⟩ := majorant W T U hT hU
  let N := M*(1+2:ℝ)^(major W).a
  have hN : 0 ≤ N := by unfold N;positivity
  let J := 4*Real.pi*∫ r in Ici (0:ℝ), spatialProfile (major W).legacy r
  obtain ⟨H,hH,hh⟩ := momentum_regular W U (2*G) hU (by positivity)
  obtain ⟨C,hC,hg⟩ := F03Field.field_gradient_holder_log_bound (major W).legacy β N hβ hb' hN
  refine ⟨1+H,N*|J|,C,le_add_of_nonneg_right hH,by positivity,hC.le,?_⟩
  intro σ hσ r η a f F b h ha hv hd s hs he
  let D := Real.exp (growth b s)
  have hD : 1 ≤ D := Real.one_le_exp_iff.mpr (h.growth_nonneg hs.1)
  have hD0 := zero_le_one.trans hD
  have hu := h.value W T σ B hσ hB hv s hs he
  have hρs (x : Space) := (hρ (σ+s) ⟨add_nonneg hσ.1 hs.1,add_le_add hσ.2 hs.2⟩
    (f s) (h.slice s).continuous.measurable hu x).2
  have hh' : F03Field.HolderControl β (H * D^β) (density f s) :=
    ⟨by positivity,hh _ D hD (h.slice s)
      (fun z => (hu z).trans (mul_le_mul_of_nonneg_left (weight_le W _ _) hU)) (h.grad ha G hG hd s hs.1)⟩
  have hc := continuous_holder hβ hh'
  let q := avg η (density f s)
  have hq : F03Field.DensityControl (major W).legacy N q := control η (major W) M hM _ hc hρs
  have heq : b s = F03Field.field q := funext fun x =>
    (h.eulerian s x).2.trans (kernel_swap η (major W) M hM _ hc hρs x).2
  constructor
  · unfold amplitude
    rw [heq]
    apply ciSup_le
    intro x
    obtain ⟨hi,hj⟩ := spatial_majorant (major W).legacy x
    apply (norm_integral_le_of_norm_le (hi.const_mul N) ?_).trans
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hj.trans (le_abs_self J)) hN
    filter_upwards [] with y
    rw [norm_smul,Real.norm_eq_abs,F03Kernel.norm_coulomb]
    exact (mul_le_mul_of_nonneg_right (hq.envelope y) (by positivity)).trans_eq (by ring)
  · have hle : 1 + H*D^β ≤ (1+H)*D := by
      have hpow : D^β ≤ D := (Real.rpow_le_rpow_of_exponent_le hD hb'.le).trans_eq (Real.rpow_one _)
      rw [add_mul,one_mul]
      exact add_le_add hD (mul_le_mul_of_nonneg_left hpow hH)
    unfold slope
    rw [heq]
    apply ciSup_le
    intro x
    apply (hg _ _ hq (holder η _ _ _ hc hh') x).trans
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (Real.log_le_log (by positivity) hle)) hC.le
end Approximation44
end ArXivV3.Details.Regularization

namespace ArXivV3.Details.Regularization
open Mollified F04Flow
attribute [local instance] Measure.Subtype.measureSpace
open HFM.Revised Page44
variable {r : ℝ} {η : Blob r} {a : Phase → ℝ} {f : Distribution}
  {F : GlobalField Phase} {b : ℝ → Space → Space}
namespace Approximation44
open Growth

/-- A uniform C¹ bound under the bootstrap assumptions on page 44.
The constants are fixed before the choice of r, η, and data. -/
theorem conditional (W : Exponents) (B G : ℝ) (hB : 0 ≤ B) (hG : 0 ≤ G) (T : ℝ) (hT : 0 ≤ T) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ σ ∈ Icc (0:ℝ) T, ∀ {r : ℝ} {η : Blob r} {a : Phase → ℝ} {f : Distribution}
      {F : GlobalField Phase} {b : ℝ → Space → Space}, Approximation44 η a F f b →
      ContDiff ℝ 1 a → (∀ z, |a z| ≤ B*weight W σ z) → (∀ z, ‖fderiv ℝ a z‖ ≤ G) →
      ∀ s ∈ Icc (0:ℝ) 1, budget b s ≤ 1 →
        (∀ z, |f s z| ≤ U*weight W (σ+s) z ∧ ‖fderiv ℝ (f s) z‖ ≤ U) ∧
        amplitude b s ≤ U ∧ slope b s ≤ U := by
  obtain ⟨A,V,C,hA,hV,hC,hh⟩ := logarithmic W B G hB hG T hT
  let R := Real.exp ((1+Real.log A)*Real.exp (1*(1+C)*1)-1)
  let Y := C*(1+Real.log R)
  let U := max (max (weightedCap W T B) ((2*G)*R)) (max V Y)
  have hR : 0 < R := Real.exp_pos _
  have hV' : V ≤ U := (le_max_left _ _).trans (le_max_right _ _)
  have hY : Y ≤ U := (le_max_right _ _).trans (le_max_right _ _)
  have huWeight : weightedCap W T B ≤ U := (le_max_left _ _).trans (le_max_left _ _)
  have huGrad : (2*G)*R ≤ U := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨U,hV.trans hV',?_⟩
  intro σ hσ r η a f F b h ha hv hd s hs he
  have hloc (t : ℝ) (ht : t ∈ Icc 0 s) :=
    hh σ hσ h ha hv hd t ⟨ht.1,ht.2.trans hs.2⟩ ((h.budget_mono ht.1 ht.2).trans he)
  have hb := integral_exp_endpoint_bound s A 1 C hs.1 hA zero_le_one hC (slope b)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mp (h.slopes.2.2 0 s))
    (fun t _ => h.slopes.1 t) (fun t ht => by
      rw [one_mul]
      exact (hloc t ht).2) s ⟨hs.1,le_rfl⟩
  rw [one_mul] at hb
  have h1 : A*Real.exp (growth b s) ≤ R := by
    apply hb.trans
    have h0 := Real.log_nonneg hA
    unfold R
    gcongr
    exact hs.2
  have h2 : Real.exp (growth b s) ≤ R :=
    (le_mul_of_one_le_left (Real.exp_pos _).le hA).trans h1
  obtain ⟨h3,h4⟩ := hloc s ⟨hs.1,le_rfl⟩
  refine ⟨fun z => ⟨?_,?_⟩,h3.trans hV',h4.trans ?_⟩
  · exact (h.value W T σ B hσ hB hv s hs he z).trans (mul_le_mul_of_nonneg_right huWeight
      (by unfold weight wZero gamma bracket; positivity))
  · exact (h.grad ha G hG hd s hs.1 z).trans
      ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans huGrad)
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (Real.log_le_log (mul_pos (zero_lt_one.trans_le hA) (Real.exp_pos _)) h1)) hC).trans hY

#print axioms conditional
end Approximation44
end ArXivV3.Details.Regularization

namespace ArXivV3.Details.Regularization
open Mollified F04Flow
attribute [local instance] Measure.Subtype.measureSpace
open HFM.Revised Page44
variable {r : ℝ} {η : Blob r} {a : Phase → ℝ} {f : Distribution}
  {F : GlobalField Phase} {b : ℝ → Space → Space}
namespace Approximation44

/-- The true time derivative is controlled by the regularized44 Vlasov law. -/
theorem dt (h : Approximation44 η a F f b)
    (U t : ℝ) (hU : 0 ≤ U) (hv : amplitude b t ≤ U)
    (hg : ∀ z, ‖fderiv ℝ (f t) z‖ ≤ U) (z : Phase) :
    ‖deriv (fun s => f s z) t‖ ≤ U*(1+U)*(1+‖z.2‖) := by
  rw [eq_neg_of_add_eq_zero_left (h.differential t z), norm_neg]
  apply ((fderiv ℝ (f t) z).le_opNorm _).trans
  rw [mul_assoc]
  apply mul_le_mul (hg z) _ (norm_nonneg _) hU
  rw [Prod.norm_def]
  have hb := (h.values.2.1 t z.1).trans hv
  change max ‖z.2‖ ‖b t z.1‖ ≤ _
  exact max_le (by nlinarith [norm_nonneg z.2]) (by nlinarith [norm_nonneg z.2])


theorem small_budget (h : Approximation44 η a F f b)
    (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ t ∈ Icc (0:ℝ) 1, budget b t ≤ 1 → amplitude b t ≤ C) :
    ∀ s ∈ Icc 0 (1+C)⁻¹, budget b s < 1 := by
  have h1 : 0 < 1+C := by positivity
  have h2 : (1+C)⁻¹ ≤ 1 := (inv_le_one₀ h1).mpr (by linarith)
  have h0 : budget b 0 = 0 := by simp [budget]
  have hct : Continuous (budget b) := intervalIntegral.continuous_primitive h.values.2.2 0
  intro s hs
  by_contra! ha
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hs.1 hct.continuousOn
    (show (1:ℝ) ∈ Icc (budget b 0) (budget b s) from ⟨by rw [h0]; exact zero_le_one,ha⟩)
  have hle (v : ℝ) (hv : v ∈ Icc 0 t) : amplitude b v ≤ C :=
    hc v ⟨hv.1,hv.2.trans (ht.2.trans (hs.2.trans h2))⟩
      ((h.budget_mono hv.1 hv.2).trans_eq he)
  have hu : budget b t ≤ ∫ _ in (0:ℝ)..t, C :=
    intervalIntegral.integral_mono_on ht.1 (h.values.2.2 _ _) intervalIntegrable_const hle
  rw [he,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hu
  have hlt : (1+C)⁻¹*C < 1 := (inv_mul_lt_iff₀ h1).mpr (by linarith)
  exact (not_le_of_gt hlt) (hu.trans (mul_le_mul_of_nonneg_right (ht.2.trans hs.2) hC))

end Approximation44

structure Uniform44 (W : Exponents) (σ S C : ℝ) (f : Distribution)
    (b : ℝ → Space → Space) : Prop where
  value : ∀ t ∈ Icc 0 S, ∀ z, |f t z| ≤ C * weight W (σ+t) z
  gradient : ∀ t ∈ Icc 0 S, ∀ z, ‖fderiv ℝ (f t) z‖ ≤ C
  time : ∀ t ∈ Icc 0 S, ∀ z, ‖deriv (fun r => f r z) t‖ ≤ C*(1+‖z.2‖)
  field : ∀ t ∈ Icc 0 S, ∀ x, ‖b t x‖ ≤ C ∧ ‖fderiv ℝ (b t) x‖ ≤ C
  restriction : ∀ t ∈ Icc 0 S, budget b t < 1

end ArXivV3.Details.Regularization

namespace ArXivV3.Details.Regularization
open Mollified F04Flow
attribute [local instance] Measure.Subtype.measureSpace
open HFM.Revised Page44
variable {r : ℝ} {η : Blob r} {a : Phase → ℝ} {f : Distribution}
  {F : GlobalField Phase} {b : ℝ → Space → Space}
namespace Approximation44
open Growth
/-- Uniform44 existence time δ = (1+C)⁻¹ in the proof on page 44. -/
theorem uniform_interval (W : Exponents) (B G : ℝ) (hB : 0 ≤ B) (hG : 0 ≤ G) (T : ℝ) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Icc (0:ℝ) T, ∀ {r : ℝ} {η : Blob r} {a : Phase → ℝ} {f : Distribution}
      {F : GlobalField Phase} {b : ℝ → Space → Space}, Approximation44 η a F f b →
      ContDiff ℝ 1 a → (∀ z, |a z| ≤ B*weight W σ z) → (∀ z, ‖fderiv ℝ a z‖ ≤ G) →
      Uniform44 W σ (1+C)⁻¹ C f b := by
  obtain ⟨U,hU,hu⟩ := conditional W B G hB hG T hT
  let C := U*(1+U)+4*U
  have hle : U ≤ C := by unfold C; nlinarith
  have hC := hU.trans hle
  have hs : (1+C)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity : 0 < 1+C)).mpr (by linarith)
  refine ⟨C,hC,?_⟩
  intro σ hσ r η a f F b h ha hv hd
  have hm := hu σ hσ h ha hv hd
  have hh := h.small_budget C hC (fun t ht he => (hm t ht he).2.1.trans hle)
  have hb (t : ℝ) (ht : t ∈ Icc 0 (1+C)⁻¹) :=
    hm t ⟨ht.1,ht.2.trans hs⟩ (hh t ht).le
  refine ⟨fun t ht z => ?_,fun t ht z => ((hb t ht).1 z).2.trans hle,?_,?_,hh⟩
  · exact ((hb t ht).1 z).1.trans (mul_le_mul_of_nonneg_right hle
      (by unfold weight wZero gamma bracket; positivity))
  · intro t ht z
    exact (h.dt U t hU (hb t ht).2.1 (fun z => ((hb t ht).1 z).2) z).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
  · intro t ht x
    exact ⟨((h.values.2.1 t x).trans (hb t ht).2.1).trans hle,
      ((h.slopes.2.1 t x).trans (hb t ht).2.2).trans hle⟩
end Approximation44

open Growth
open HFM.Revised.V3Local

/-- Uniform approximation on [σ, σ+δ]. The constant is independent of both the
restart time and the regularization parameters, for fixed T, B, G. -/
theorem page_44_family (W : Exponents) (χ : Cutoff) (B G T : ℝ)
    (hB : 0 ≤ B) (hG : 0 ≤ G) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Icc 0 T, ∀ a, Datum W σ B G a →
      (∀ K : Set Phase, IsCompact K → ∃ N : ℕ, ∀ n, N ≤ n → ∀ z ∈ K, cutoffData χ a n z = a z) ∧
      ∀ (n : ℕ) {r : ℝ} (η : Blob r), ∃ F f b, Approximation44 η (cutoffData χ a n) F f b ∧
        Uniform44 W σ (1+C)⁻¹ C f b := by
  obtain ⟨G',hG',hd⟩ := cutoffs W χ B G hB hG
  obtain ⟨C,hC,hu⟩ := Approximation44.uniform_interval W B G' hB hG' T hT
  refine ⟨C,hC,?_⟩
  intro σ hσ a ha
  obtain ⟨hI,he,hc⟩ := hd σ a ha
  refine ⟨he,?_⟩
  intro n r η
  obtain ⟨F,f,b,h⟩ := regularized44 η _ (hI n).c1 (hc n) (hI n).pos
  exact ⟨F,f,b,h,hu σ hσ h (hI n).c1 (hI n).value (hI n).gradient⟩

#print axioms page_44_family
end ArXivV3.Details.Regularization

end

/-! ## 3. Subsequence, uniform density limit and convergence in the field and gradient. -/

noncomputable section
open Set hiding unit
open MeasureTheory Filter HFM HFM.Evolution HFM.Evolution.Remaining
open scoped ENNReal Topology NNReal
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

namespace ArXivV3.Details.Regularization
open Mollified F04Flow
attribute [local instance] Measure.Subtype.measureSpace
open HFM.Revised Growth Page44
variable {W : Exponents} {S C : ℝ} {r : ℕ → ℝ} {η : ∀ n, Blob (r n)}
  {a : ℕ → Phase → ℝ} {f : ℕ → Distribution}
  {F : ℕ → GlobalField Phase} {b : ℕ → ℝ → Space → Space}

theorem extract44 {W : Exponents} {σ : ℝ} (S C : ℝ) (hS : 0 ≤ S) (hC : 0 ≤ C)
    (h : ∀ n, Approximation44 (η n) (a n) (F n) (f n) (b n))
    (hu : ∀ n, Uniform44 W σ S C (f n) (b n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Distribution,
      ContinuousOn (fun q : ℝ × Phase => g q.1 q.2) {q | q.1 ∈ Icc 0 S} ∧
      CompactLimit S (fun n => f (φ n)) g := by
  refine phase_subsequence_extraction S C hS hC f
    (fun n => (h n).c1.continuous.continuousOn) ?_ ?_
  · intro n t ht z
    exact ((hu n).value t ht z).trans
      (mul_le_of_le_one_right hC (weight_unit44 W (σ+t) z))
  intro R hR
  refine ⟨C*(1+R),by positivity,?_⟩
  intro n t u ht hu' z w hz _
  have htime (s : ℝ) (_hs : s ∈ Icc 0 S) :
      HasDerivWithinAt (fun v => f n v z) (deriv (fun v => f n v z) s) (Icc 0 S) s := by
    have hl : ContDiff ℝ 1 (fun v => f n v z) :=
      (h n).c1.comp (contDiff_id.prodMk contDiff_const)
    exact (hl.differentiable one_ne_zero s).hasDerivAt.hasDerivWithinAt
  have hv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le htime
    (fun s hs => (hu n).time s hs z) (convex_Icc 0 S) hu' ht
  have hw := (convex_univ : Convex ℝ (Set.univ : Set Phase)).norm_image_sub_le_of_norm_fderiv_le
    (fun v _ => ((h n).slice u).differentiable one_ne_zero v)
    (fun v _ => (hu n).gradient u hu' v) (Set.mem_univ w) (Set.mem_univ z)
  rw [mul_add]
  apply (abs_sub_le _ (f n u z) _).trans
  have h1 : C*(1+‖z.2‖) ≤ C*(1+R) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl ((norm_snd_le z).trans hz)) hC
  have h2 : C ≤ C*(1+R) := le_mul_of_one_le_right hC (by linarith)
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at hv
  rw [Real.norm_eq_abs] at hw
  exact add_le_add (hv.trans (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)))
    (hw.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)))
end ArXivV3.Details.Regularization

namespace ArXivV3.Details.Page44
open HFM.Revised Mollified

theorem inherited (W : Exponents) (σ : ℝ) (S C : ℝ) (f : ℕ → Distribution) (g : Distribution)
    (hc : ∀ n t, t ∈ Icc 0 S → Continuous (f n t))
    (hv : ∀ n t, t ∈ Icc 0 S → ∀ z, |f n t z| ≤ C * weight W (σ+t) z)
    (hu : CompactLimit S f g) :
    (∀ t ∈ Icc 0 S, Continuous (g t)) ∧
    (∀ t ∈ Icc 0 S, ∀ z, |g t z| ≤ C * weight W (σ+t) z) := by
  constructor
  · intro t ht
    apply continuous_iff_continuousAt.mpr
    intro z
    have h := hu ({t} ×ˢ Metric.closedBall z 1)
      (isCompact_singleton.prod (isCompact_closedBall _ _))
      (fun q hq => by change q.1 ∈ Icc 0 S; rw [mem_singleton_iff.mp hq.1]; exact ht)
    have hl : TendstoUniformlyOn (fun n => f n t) (g t) atTop (Metric.closedBall z 1) := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with n hn y hy
      exact hn (t,y) ⟨rfl,hy⟩
    exact (hl.continuousOn (Eventually.frequently
      (Eventually.of_forall fun n => (hc n t ht).continuousOn))).continuousAt
        (Metric.closedBall_mem_nhds _ zero_lt_one)
  · intro t ht z
    have h := hu {(t,z)} isCompact_singleton (singleton_subset_iff.mpr ht)
    exact le_of_tendsto (h.tendsto_at (mem_singleton (t,z))).abs
      (Eventually.of_forall fun n => hv n t ht z)

theorem density_limit_global (W : Exponents) (σ : ℝ) (hσ : 0 ≤ σ) (S C : ℝ)
    (hS : 0 ≤ S) (hC : 0 ≤ C) (f : ℕ → Distribution) (g : Distribution)
    (hc : ∀ n t, t ∈ Set.Icc 0 S → Continuous (f n t))
    (hgc : ∀ t ∈ Set.Icc 0 S, Continuous (g t))
    (hv : ∀ n t, t ∈ Set.Icc 0 S → ∀ z,
      |f n t z| ≤ C * weight W (σ+t) z)
    (hgv : ∀ t ∈ Set.Icc 0 S, ∀ z, |g t z| ≤ C * weight W (σ+t) z)
    (hconv : ∀ K : Set (ℝ × Phase), IsCompact K →
      K ⊆ {q | q.1 ∈ Set.Icc 0 S} →
      TendstoUniformlyOn (fun n (q : ℝ × Phase) => f n q.1 q.2)
        (fun q => g q.1 q.2) atTop K) :
    (∀ n t, t ∈ Set.Icc 0 S → ∀ x, Integrable (fun p : Space => f n t (x,p))) ∧
    (∀ t ∈ Set.Icc 0 S, ∀ x, Integrable (fun p : Space => g t (x,p))) ∧
    TendstoUniformlyOn (fun n (q : ℝ × Space) => density (f n) q.1 q.2)
      (fun q => density g q.1 q.2) atTop (slab S) := by
  have hfint := fun n t ht => slice_integrable_of_value_bound W .nonrelativistic (σ+t) C hC
    (f n t) (hc n t ht) (hv n t ht)
  have hgint := fun t ht => slice_integrable_of_value_bound W .nonrelativistic (σ+t) C hC
    (g t) (hgc t ht) (hgv t ht)
  refine ⟨hfint,hgint,?_⟩
  let F := fun n (q : ℝ × Space) => density (f n) q.1 q.2 - density g q.1 q.2
  have hlocal (R : ℝ) : TendstoUniformlyOn F (fun _ => 0) atTop
      {q | q.1 ∈ Set.Icc 0 S ∧ ‖q.2‖ ≤ R} := by
    have h := uniform_integral_on_bounded_positions W.legacy S R C hC f g hc hgc
      (fun n t ht x p => (hv n t ht _).trans (mul_le_mul_of_nonneg_left (solution_weight_le_momentum W .nonrelativistic (σ+t) (x,p)) hC))
      (fun t ht x p => (hgv t ht _).trans (mul_le_mul_of_nonneg_left (solution_weight_le_momentum W .nonrelativistic (σ+t) (x,p)) hC)) hconv
    apply h.congr
    · filter_upwards [] with n q hq
      exact integral_sub (hfint n q.1 hq.1 q.2) (hgint q.1 hq.1 q.2)
  obtain ⟨A,hA,hmajor⟩ := HFM.F05.transported_density_majorant W.legacy (σ+S) (add_nonneg hσ hS)
  have henv (v : Distribution) (hvcont : ∀ t ∈ Set.Icc 0 S, Continuous (v t))
      (hval : ∀ t ∈ Set.Icc 0 S, ∀ z, |v t z| ≤ C*weight W (σ+t) z)
      (t : ℝ) (ht : t ∈ Set.Icc 0 S) (x : Space) :
      |density v t x| ≤ A*C*bracket x ^ (-HFM.F05.densityExponent W.legacy) := by
    apply (hmajor .nonrelativistic (σ+t) ⟨add_nonneg hσ ht.1,add_le_add le_rfl ht.2⟩
      (v t) C (hvcont t ht).measurable hC _ x).2
    intro z
    exact (hval t ht z).trans_eq (by rw [weight_eq])
  have hα : 0 < HFM.F05.densityExponent W.legacy := by
    unfold HFM.F05.densityExponent
    have hh := lt_min W.a_gt (show (1:ℝ)<3 by norm_num)
    change 0 < (1+min W.a 3)/2
    linarith
  have htail : ∀ ε > 0, ∃ R : ℝ, ∀ n q,
      q.1 ∈ Set.Icc 0 S → R < ‖q.2‖ → |F n q| < ε := by
    intro ε hε
    have hlim := (tendsto_rpow_neg_atTop hα).const_mul (2*A*C)
    have he := (Metric.tendsto_nhds.mp hlim) ε hε
    obtain ⟨R,hR⟩ := eventually_atTop.mp he
    refine ⟨max 1 R,?_⟩
    intro n q hq hr
    have hb : ‖q.2‖ ≤ bracket q.2 := by
      unfold bracket
      rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
      nlinarith
    have ht := hR (bracket q.2) ((le_max_right 1 R).trans (hr.le.trans hb))
    have hp : 0 ≤ (2*A*C)*bracket q.2 ^ (-HFM.F05.densityExponent W.legacy) := mul_nonneg (by positivity) (Real.rpow_nonneg (by unfold bracket; positivity) _)
    rw [Real.dist_eq,mul_zero,sub_zero,abs_of_nonneg hp] at ht
    have h1 := henv (f n) (hc n) (hv n) q.1 hq q.2
    have h2 := henv g hgc hgv q.1 hq q.2
    dsimp [F]
    have hh := abs_sub (density (f n) q.1 q.2) (density g q.1 q.2)
    nlinarith
  have hh := uniform_of_bounded_and_tail S F hlocal htail
  rw [Metric.tendstoUniformlyOn_iff] at hh ⊢
  intro ε hε
  filter_upwards [hh ε hε] with n hn q hq
  simpa [Real.dist_eq,F,abs_sub_comm] using hn q hq

/-- The analogue of (2.7) in the second paragraph of page 44. The relative
time t lies in [0,S] and all weights are evaluated at σ+t. -/
theorem eq_2_7_nr {r : ℕ → ℝ} (η : ∀ n, Blob (r n))
    (hr : Tendsto r atTop (𝓝 0))
    (W : Exponents) (σ : ℝ) (hσ : 0 ≤ σ) (S C : ℝ) (hS : 0 ≤ S) (hC : 0 ≤ C)
    (f : ℕ → Distribution) (g : Distribution)
    (hc : ∀ n t, t ∈ Icc 0 S → ContDiff ℝ 1 (f n t))
    (hv : ∀ n t, t ∈ Icc 0 S → ∀ z, |f n t z| ≤ C * weight W (σ+t) z)
    (hd : ∀ n t, t ∈ Icc 0 S → ∀ z, ‖fderiv ℝ (f n t) z‖ ≤ C)
    (hu : CompactLimit S f g) :
    let ρ := fun n => density (f n)
    (∀ n t, t ∈ Icc 0 S → ∀ x, Integrable (fun p : Space => f n t (x,p))) ∧
    (∀ t ∈ Icc 0 S, ∀ x, Integrable (fun p : Space => g t (x,p)) ∧
        Integrable (fun y => density g t y • coulomb (x-y))) ∧
    TendstoUniformlyOn (fun n (q : ℝ × Space) => ρ n q.1 q.2)
      (fun q => density g q.1 q.2) atTop (slab S) ∧
    (∀ n t, t ∈ Icc 0 S → ∀ x, Integrable (fun y => ρ n t y • Mollified.K (η n) (x-y)) ∧
      Mollified.E (η n) (ρ n t) x = F03Field.field (avg (η n) (ρ n t)) x) ∧
    (∃ H : ℝ, 0 ≤ H ∧ ∀ n t, t ∈ Icc 0 S →
      F03Field.HolderControl (1-3/W.b) H (ρ n t) ∧
      F03Field.HolderControl (1-3/W.b) H (avg (η n) (ρ n t)) ∧
      ∀ x, |avg (η n) (ρ n t) x - ρ n t x| ≤ H * (r n)^(1-3/W.b)) ∧
    TendstoUniformlyOn (fun n (q : ℝ × Space) => avg (η n) (ρ n q.1) q.2)
      (fun q => density g q.1 q.2) atTop (slab S) ∧
    Converges S (fun n t => Mollified.E (η n) (ρ n t)) (electricField g) := by
  let ρ := fun n => density (f n)
  let β := 1-3/W.b
  have hb : 0 < W.b := by linarith [W.b_gt]
  have hβ : 0 < β := by unfold β; rw [sub_pos,div_lt_one hb]; exact W.b_gt
  have hb' : β < 1 := by unfold β; linarith [div_pos (show (0:ℝ) < 3 by norm_num) hb]
  have hcn (n t) (ht : t ∈ Icc 0 S) := (hc n t ht).continuous
  obtain ⟨hcg,hvg⟩ := Page44.inherited W σ S C f g hcn hv hu
  obtain ⟨hin,hig,hρ⟩ := Page44.density_limit_global W σ hσ S C hS hC f g hcn hcg hv hvg hu
  obtain ⟨M,hM,hm⟩ := majorant W (σ+S) C (add_nonneg hσ hS) hC
  have hbnd (v : Distribution) (t : ℝ) (ht : t ∈ Icc 0 S) (hc : Continuous (v t))
      (hv : ∀ z, |v t z| ≤ C * weight W (σ+t) z) (x : Space) :=
    (hm (σ+t) ⟨add_nonneg hσ ht.1, by linarith [ht.2]⟩ (v t) hc.measurable hv x).2
  obtain ⟨H,hH,hhold⟩ := momentum_regular W C C hC hC
  have hh (n t) (ht : t ∈ Icc 0 S) : F03Field.HolderControl β H (ρ n t) := by
    refine ⟨hH,?_⟩
    intro x y
    have h := hhold (f n t) 1 le_rfl (hc n t ht)
      (fun z => (hv n t ht z).trans (mul_le_mul_of_nonneg_left (weight_le W _ _) hC))
      (by simpa using hd n t ht) x y
    simpa only [Real.one_rpow,mul_one,ρ,β,density] using h
  have hs (t) (ht : t ∈ Icc 0 S) : Measurable (density g t) := by
    have h : F03Field.HolderControl β H (density g t) := by
      refine ⟨hH,?_⟩
      intro x y
      exact le_of_tendsto ((hρ.tendsto_at (x := (t,x)) ht).sub
        (hρ.tendsto_at (x := (t,y)) ht)).abs
          (Eventually.of_forall fun n => (hh n t ht).2 x y)
    exact (continuous_holder hβ h).measurable
  have hi (t) (ht : t ∈ Icc 0 S) (x : Space) :
      Integrable (fun y => density g t y • coulomb (x-y)) := by
    have hm : Measurable coulomb := by unfold coulomb; fun_prop
    refine ((spatial_majorant (major W).legacy x).1.const_mul M).mono'
      ((hs t ht).smul (hm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable ?_
    filter_upwards [] with y
    rw [norm_smul,Real.norm_eq_abs,F03Kernel.norm_coulomb,Mollified.wt]
    exact (mul_le_mul_of_nonneg_right (hbnd g t ht (hcg t ht) (hvg t ht) y) (by positivity)).trans_eq (by ring)
  obtain ⟨he,herr,havg,hfields⟩ := uniform_fields η hr (major W) S M β H hS hM hβ hb' hH ρ
    (density g) hs (fun n t ht => hbnd (f n) t ht (hcn n t ht) (hv n t ht))
      (fun t ht => hbnd g t ht (hcg t ht) (hvg t ht)) hh hρ
  exact ⟨hin,fun t ht x => ⟨hig t ht x,hi t ht x⟩,hρ,he,
    ⟨H,hH,fun n t ht => ⟨hh n t ht,holder (η n) β H _
      (continuous_holder hβ (hh n t ht)) (hh n t ht),herr n t ht⟩⟩,havg,hfields⟩

#print axioms eq_2_7_nr
end ArXivV3.Details.Page44

end

/-! ## 4. Uniform approximation of inverse characteristic labels and their derivatives. -/

noncomputable section
open Set hiding unit
open MeasureTheory Filter HFM HFM.Evolution HFM.Evolution.Remaining
open scoped ENNReal Topology NNReal
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

/- The following argument specializes the variational estimates of
HFM/Framework/LocalConstructionSupport.lean (F05, lines 5947–6227). The
uniform velocity bound is removed. Compactness of the limit trajectories
and uniform convergence of trajectories suffice for the coefficient step. -/
namespace HFM.F05
structure FlowValueApproximation44 (H : ℝ) (Fₙ : ℕ → F04Flow.GlobalField Phase)
    (F : F04Flow.GlobalField Phase) (K : NNReal) : Prop where
  horizon_nonneg : 0 ≤ H
  sequence_lipschitz : ∀ n t, LipschitzWith K ((Fₙ n).toFun t)
  limit_lipschitz : ∀ t, LipschitzWith K (F.toFun t)
  value_convergence :
    TendstoUniformlyOn (fun n (q : ℝ × Phase) => (Fₙ n).toFun q.1 q.2)
      (fun q : ℝ × Phase => F.toFun q.1 q.2) atTop
      {q : ℝ × Phase | q.1 ∈ Set.Icc 0 H}

/-- Actual spatial C1 fields and compact-cylinder convergence of their actual derivatives.
No time derivative or common global modulus of the spatial derivative is assumed. -/
structure FlowDerivativeApproximation44 (H : ℝ) (Fₙ : ℕ → F04Flow.GlobalField Phase)
    (F : F04Flow.GlobalField Phase) (K : NNReal) : Prop
    extends FlowValueApproximation44 H Fₙ F K where
  sequence_c1 : ∀ n t, ContDiff ℝ 1 ((Fₙ n).toFun t)
  limit_c1 : ∀ t, ContDiff ℝ 1 (F.toFun t)
  sequence_derivative_continuous : ∀ n,
    Continuous (fun q : ℝ × Phase => fderiv ℝ ((Fₙ n).toFun q.1) q.2)
  limit_derivative_continuous :
    Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2)
  sequence_derivative_bound : ∀ n t z,
    ‖fderiv ℝ ((Fₙ n).toFun t) z‖ ≤ (K : ℝ)
  limit_derivative_bound : ∀ t z, ‖fderiv ℝ (F.toFun t) z‖ ≤ (K : ℝ)
  derivative_convergence : ∀ S : Set Phase, IsCompact S →
    TendstoUniformlyOn
      (fun n (q : ℝ × Phase) => fderiv ℝ ((Fₙ n).toFun q.1) q.2)
      (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2)
      atTop (flowCylinder H S)

/-- Genuine initial-state derivatives exist, and these derivatives converge
uniformly on every compact closed time/label cylinder. -/
theorem backward_label_derivative_tendsto_uniformly44
    (H : ℝ) (Fₙ : ℕ → F04Flow.GlobalField Phase) (F : F04Flow.GlobalField Phase)
    (K : NNReal) (h : FlowDerivativeApproximation44 H Fₙ F K) :
    (∀ (n : ℕ) (t : ℝ) (z : Phase),
      HasFDerivAt (fun y : Phase => F04Flow.flow (Fₙ n) 0 t y)
        (fderiv ℝ (fun y : Phase => F04Flow.flow (Fₙ n) 0 t y) z) z) ∧
    (∀ (t : ℝ) (z : Phase),
      HasFDerivAt (fun y : Phase => F04Flow.flow F 0 t y)
        (fderiv ℝ (fun y : Phase => F04Flow.flow F 0 t y) z) z) ∧
    ∀ S : Set Phase, IsCompact S →
      TendstoUniformlyOn
        (fun n (q : ℝ × Phase) =>
          fderiv ℝ (fun y : Phase => F04Flow.flow (Fₙ n) 0 q.1 y) q.2)
        (fun q : ℝ × Phase =>
          fderiv ℝ (fun y : Phase => F04Flow.flow F 0 q.1 y) q.2)
        atTop (flowCylinder H S) := by
  have hdseq (n : ℕ) (t : ℝ) (z : Phase) : HasFDerivAt
      (fun y : Phase => F04Flow.flow (Fₙ n) 0 t y)
      (fderiv ℝ (fun y : Phase => F04Flow.flow (Fₙ n) 0 t y) z) z := by
    obtain ⟨hA, hh⟩ := F04InitialDerivative.hasFDerivAt_flow_initial (Fₙ n)
      (fun r => (h.sequence_c1 n r).differentiable (by norm_num))
      (h.sequence_derivative_continuous n) K (h.sequence_derivative_bound n) t
    exact (hh 0 z).differentiableAt.hasFDerivAt
  have hdlim (t : ℝ) (z : Phase) : HasFDerivAt
      (fun y : Phase => F04Flow.flow F 0 t y)
      (fderiv ℝ (fun y : Phase => F04Flow.flow F 0 t y) z) z := by
    obtain ⟨hA, hh⟩ := F04InitialDerivative.hasFDerivAt_flow_initial F
      (fun r => (h.limit_c1 r).differentiable (by norm_num))
      h.limit_derivative_continuous K h.limit_derivative_bound t
    exact (hh 0 z).differentiableAt.hasFDerivAt
  have hlinear (A D : ℝ → Phase →L[ℝ] Phase)
      (U V : ℝ → Phase →L[ℝ] Phase) (t η : ℝ)
      (ht : t ∈ Set.Icc 0 H) (hη : 0 ≤ η)
      (hU : ∀ r, HasDerivAt U ((A r).comp (U r)) r)
      (hV : ∀ r, HasDerivAt V ((D r).comp (V r)) r)
      (hinit : U t = V t)
      (hA : ∀ r ∈ Set.Icc 0 t, ‖A r‖ ≤ (K : ℝ))
      (hVbound : ∀ r ∈ Set.Icc 0 t, ‖V r‖ ≤ Real.exp ((K : ℝ)*H))
      (hcoeff : ∀ r ∈ Set.Icc 0 t, ‖A r-D r‖ ≤ η) :
      ‖U 0-V 0‖ ≤ η * (Real.exp ((K : ℝ)*H) / ((K : ℝ)+1) *
        (Real.exp (((K : ℝ)+1)*H)-1)) := by
    let C := Real.exp ((K : ℝ)*H)
    let M : ℝ := (K : ℝ)+1
    have hC : 0 < C := Real.exp_pos _
    have hM : 0 < M := by dsimp [M]; positivity
    let R (r : ℝ) := U r-V r
    let E (r : ℝ) := (A r).comp (U r)-(D r).comp (V r)
    have hder (r : ℝ) : HasDerivAt R (E r) r := (hU r).sub (hV r)
    have hzero : R t = 0 := by simp [R,hinit]
    have hcont : Continuous R := continuous_iff_continuousAt.mpr (fun r => (hder r).continuousAt)
    have hforce (r : ℝ) (hr : r ∈ Set.Icc 0 t) : ‖E r‖ ≤ M*‖R r‖+η*C := by
      have hid : E r = (A r).comp (R r)+(A r-D r).comp (V r) := by
        simp only [E,R,ContinuousLinearMap.comp_sub,ContinuousLinearMap.sub_comp]
        abel
      rw [hid]
      calc
        ‖_ + _‖ ≤ ‖(A r).comp (R r)‖ + ‖(A r-D r).comp (V r)‖ := norm_add_le _ _
        _ ≤ (K : ℝ)*‖R r‖+η*C := add_le_add
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (hA r hr) (norm_nonneg _)))
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul (hcoeff r hr) (hVbound r hr) (norm_nonneg _) hη))
        _ ≤ M*‖R r‖+η*C := by dsimp [M]; nlinarith [norm_nonneg (R r)]
    have hdneg (r : ℝ) : HasDerivAt (fun r => R (-r)) (-E (-r)) r := by
      simpa only [Function.comp_def,neg_one_smul] using
        (hder (-r)).scomp r (hasDerivAt_neg r)
    have hg := norm_le_gronwallBound_of_norm_deriv_right_le
      (K := M) (ε := η*C) (δ := 0)
      ((hcont.comp continuous_neg).continuousOn : ContinuousOn (fun r => R (-r)) (Set.Icc (-t) 0))
      (fun r _ => (hdneg r).hasDerivWithinAt)
      (by simpa using (show ‖R t‖ ≤ 0 by rw [hzero]; simp))
      (fun r hr => by
        rw [norm_neg]
        exact hforce (-r) ⟨by linarith [hr.2],by linarith [hr.1]⟩)
      0 (show (0 : ℝ) ∈ Set.Icc (-t) 0 from ⟨by linarith [ht.1],le_rfl⟩)
    simp only [Function.comp_def, neg_zero,zero_sub,neg_neg] at hg
    calc
      ‖U 0-V 0‖ ≤ gronwallBound 0 M (η*C) t := by simpa only [R] using hg
      _ ≤ gronwallBound 0 M (η*C) H :=
        (gronwallBound_mono (δ := 0) (K := M) (ε := η*C)
          (by norm_num) (mul_nonneg hη hC.le) hM.le) ht.2
      _ = _ := by rw [gronwallBound_of_K_ne_0 (ne_of_gt hM)]; dsimp [C,M]; ring
  have hactual (n : ℕ) (t : ℝ) (z : Phase) (η : ℝ)
      (ht : t ∈ Set.Icc 0 H) (hη : 0 ≤ η)
      (hcoeff : ∀ r ∈ Set.Icc 0 t,
        ‖fderiv ℝ ((Fₙ n).toFun r) (F04Flow.flow (Fₙ n) r t z) -
          fderiv ℝ (F.toFun r) (F04Flow.flow F r t z)‖ ≤ η) :
      ‖fderiv ℝ (fun y : Phase => F04Flow.flow (Fₙ n) 0 t y) z -
        fderiv ℝ (fun y : Phase => F04Flow.flow F 0 t y) z‖ ≤
      η * (Real.exp ((K : ℝ)*H) / ((K : ℝ)+1) *
        (Real.exp (((K : ℝ)+1)*H)-1)) := by
    obtain ⟨hAn, hdn⟩ := F04InitialDerivative.hasFDerivAt_flow_initial (Fₙ n)
      (fun r => (h.sequence_c1 n r).differentiable (by norm_num))
      (h.sequence_derivative_continuous n) K (h.sequence_derivative_bound n) t
    obtain ⟨hA, hd⟩ := F04InitialDerivative.hasFDerivAt_flow_initial F
      (fun r => (h.limit_c1 r).differentiable (by norm_num))
      h.limit_derivative_continuous K h.limit_derivative_bound t
    let U := F04InitialDerivative.variational (Fₙ n) t K hAn (h.sequence_derivative_bound n)
    let V := F04InitialDerivative.variational F t K hA h.limit_derivative_bound
    have hUn := Classical.choose_spec (F04Variation.linear_variational_IVP
      (F04InitialDerivative.coefficient (Fₙ n) t z) (hAn z) K
      (fun r => h.sequence_derivative_bound n r (F04Flow.flow (Fₙ n) r t z)) t)
    have hVl := Classical.choose_spec (F04Variation.linear_variational_IVP
      (F04InitialDerivative.coefficient F t z) (hA z) K
      (fun r => h.limit_derivative_bound r (F04Flow.flow F r t z)) t)
    rw [(hdn 0 z).fderiv, (hd 0 z).fderiv]
    refine hlinear (F04InitialDerivative.coefficient (Fₙ n) t z)
      (F04InitialDerivative.coefficient F t z) (fun r => U r z) (fun r => V r z) t η ht hη ?_ ?_ ?_ ?_ ?_ ?_
    · exact hUn.2.2.1
    · exact hVl.2.2.1
    · exact hUn.2.1.trans hVl.2.1.symm
    · intro r hr
      exact h.sequence_derivative_bound n r _
    · intro r hr
      have hh : |r-t| ≤ H := abs_le.mpr ⟨by linarith [ht.2,hr.1],by linarith [hr.2,h.horizon_nonneg]⟩
      exact (hVl.2.2.2.1 r).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh K.coe_nonneg))
    · exact hcoeff
  refine ⟨hdseq, hdlim, ?_⟩
  intro S hS
  have hcoeff_limit : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ t ∈ Set.Icc 0 H, ∀ z ∈ S, ∀ r ∈ Set.Icc 0 t,
        ‖fderiv ℝ ((Fₙ n).toFun r) (F04Flow.flow (Fₙ n) r t z) -
          fderiv ℝ (F.toFun r) (F04Flow.flow F r t z)‖ ≤ ε := by
    have hflow_limit : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
        ∀ t ∈ Set.Icc 0 H, ∀ z : Phase, ∀ r ∈ Set.Icc 0 t,
          ‖F04Flow.flow (Fₙ n) r t z-F04Flow.flow F r t z‖ ≤ δ := by
      intro δ hδ
      let M : ℝ := (K : ℝ)+1
      let D := (Real.exp (M*H)-1)/M
      have hM : 0 < M := by dsimp [M]; positivity
      have hD : 0 ≤ D := div_nonneg
        (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hM.le h.horizon_nonneg))) hM.le
      let μ := δ/(D+1)
      have hμ : 0 < μ := div_pos hδ (by linarith)
      have he := (Metric.tendstoUniformlyOn_iff.1 h.value_convergence) μ hμ
      filter_upwards [he] with n hn
      intro t ht z r hr
      let R (u : ℝ) := F04Flow.flow (Fₙ n) u t z-F04Flow.flow F u t z
      let E (u : ℝ) := (Fₙ n).toFun u (F04Flow.flow (Fₙ n) u t z)-F.toFun u (F04Flow.flow F u t z)
      have hd (u : ℝ) : HasDerivAt R (E u) u :=
        ((F04Flow.flow_trajectory (Fₙ n) t z).2 u).sub ((F04Flow.flow_trajectory F t z).2 u)
      have hzero : R t = 0 := by simp [R,F04Flow.flow_initial]
      have hcont : Continuous R := continuous_iff_continuousAt.mpr (fun u => (hd u).continuousAt)
      have hforce (u : ℝ) (hu : u ∈ Set.Icc 0 t) : ‖E u‖ ≤ M*‖R u‖+μ := by
        have huH : u ∈ Set.Icc 0 H := ⟨hu.1,hu.2.trans ht.2⟩
        have herr : ‖(Fₙ n).toFun u (F04Flow.flow F u t z)-F.toFun u (F04Flow.flow F u t z)‖ ≤ μ := by
          simpa only [dist_eq_norm,norm_sub_rev] using (hn (u,F04Flow.flow F u t z) huH).le
        have hl := (h.sequence_lipschitz n u).norm_sub_le
          (F04Flow.flow (Fₙ n) u t z) (F04Flow.flow F u t z)
        have hb := norm_sub_le_norm_sub_add_norm_sub
          ((Fₙ n).toFun u (F04Flow.flow (Fₙ n) u t z))
          ((Fₙ n).toFun u (F04Flow.flow F u t z)) (F.toFun u (F04Flow.flow F u t z))
        change ‖E u‖ ≤ _ at hb
        dsimp [R,E,M] at *
        nlinarith [norm_nonneg (F04Flow.flow (Fₙ n) u t z-F04Flow.flow F u t z)]
      have hdneg (u : ℝ) : HasDerivAt (fun u => R (-u)) (-E (-u)) u := by
        simpa only [Function.comp_def,neg_one_smul] using (hd (-u)).scomp u (hasDerivAt_neg u)
      have hg := norm_le_gronwallBound_of_norm_deriv_right_le
        (K := M) (ε := μ) (δ := 0)
        ((hcont.comp continuous_neg).continuousOn : ContinuousOn (fun u => R (-u)) (Set.Icc (-t) (-r)))
        (fun u _ => (hdneg u).hasDerivWithinAt)
        (by simpa using (show ‖R t‖ ≤ 0 by rw [hzero]; simp))
        (fun u hu => by rw [norm_neg]; exact hforce (-u) ⟨by linarith [hu.2,hr.1],by linarith [hu.1]⟩)
        (-r) (show -r ∈ Set.Icc (-t) (-r) from ⟨by linarith [hr.2],le_rfl⟩)
      simp only [Function.comp_def,neg_neg] at hg
      have hh : t-r ≤ H := by linarith [ht.2,hr.1]
      calc
        ‖F04Flow.flow (Fₙ n) r t z-F04Flow.flow F r t z‖ ≤ gronwallBound 0 M μ (t-r) := by
          simpa only [R,sub_neg_eq_add,neg_add_eq_sub] using hg
        _ ≤ gronwallBound 0 M μ H := (gronwallBound_mono (δ := 0) (K := M) (ε := μ)
          (by norm_num) hμ.le hM.le) hh
        _ = μ*D := by rw [gronwallBound_of_K_ne_0 hM.ne']; dsimp [D]; ring
        _ ≤ δ := by
          have he : μ*(D+1)=δ := by dsimp [μ]; field_simp
          nlinarith
    let J := Icc (0 : ℝ) H
    let v := fun q : ℝ × ℝ × Phase => F04Flow.flow F q.1 q.2.1 q.2.2
    have hv : Continuous v := by
      have hl := F04BackwardFlow.contDiff_backward_label F
        (fun r => (h.limit_c1 r).differentiable one_ne_zero)
        h.limit_derivative_continuous K h.limit_derivative_bound
      have he := (F04Flow.flow_joint_continuous F 0).comp
        (continuous_fst.prodMk (hl.continuous.comp
          (continuous_snd : Continuous (fun q : ℝ × ℝ × Phase => q.2))))
      simp only [Function.comp_def,F04Flow.flow_evolution] at he
      exact he
    have hJ : IsCompact J := isCompact_Icc
    obtain ⟨R,hR⟩ := ((hJ.prod (hJ.prod hS)).image hv).isBounded.exists_norm_le
    let T := Metric.closedBall (0 : Phase) (1+R)
    have hTc : IsCompact T := isCompact_closedBall _ _
    intro ε hε
    have hcpt : IsCompact (Set.Icc 0 H ×ˢ T) := isCompact_Icc.prod hTc
    obtain ⟨δ,hδ,huc⟩ := Metric.uniformContinuousOn_iff.mp
      (hcpt.uniformContinuousOn_of_continuous h.limit_derivative_continuous.continuousOn) (ε/2) (by positivity)
    have hd := Metric.tendstoUniformlyOn_iff.1 (h.derivative_convergence T hTc) (ε/2) (by positivity)
    filter_upwards [hflow_limit (δ/2) (by positivity),hd,hflow_limit 1 zero_lt_one] with n hn hdn h1
    intro t ht z hz r hr
    have hrH : r ∈ Set.Icc 0 H := ⟨hr.1,hr.2.trans ht.2⟩
    have hb : ‖F04Flow.flow F r t z‖ ≤ R := hR _ ⟨(r,t,z),⟨hrH,ht,hz⟩,rfl⟩
    have hx : F04Flow.flow F r t z ∈ T := by
      simp only [T,Metric.mem_closedBall,dist_zero_right]
      linarith
    have hxn : F04Flow.flow (Fₙ n) r t z ∈ T := by
      simp only [T,Metric.mem_closedBall,dist_zero_right]
      exact (norm_le_norm_sub_add _ (F04Flow.flow F r t z)).trans
        (add_le_add (h1 t ht z r hr) hb)
    have hdist : dist (r,F04Flow.flow (Fₙ n) r t z) (r,F04Flow.flow F r t z) < δ := by
      change max (dist r r) (dist (F04Flow.flow (Fₙ n) r t z) (F04Flow.flow F r t z)) < δ
      rw [dist_self, max_eq_right dist_nonneg]
      exact (show dist (F04Flow.flow (Fₙ n) r t z) (F04Flow.flow F r t z) ≤ δ/2 by
        simpa only [dist_eq_norm] using hn t ht z r hr).trans_lt (by linarith)
    have h1 := hdn (r,F04Flow.flow (Fₙ n) r t z) ⟨hrH,hxn⟩
    have h2 := huc (r,F04Flow.flow (Fₙ n) r t z) ⟨hrH,hxn⟩ (r,F04Flow.flow F r t z) ⟨hrH,hx⟩ hdist
    rw [dist_eq_norm,norm_sub_rev] at h1
    rw [dist_eq_norm] at h2
    exact (norm_sub_le_norm_sub_add_norm_sub
      (fderiv ℝ ((Fₙ n).toFun r) (F04Flow.flow (Fₙ n) r t z))
      (fderiv ℝ (F.toFun r) (F04Flow.flow (Fₙ n) r t z))
      (fderiv ℝ (F.toFun r) (F04Flow.flow F r t z))).trans (by linarith)
  let C := Real.exp ((K : ℝ)*H) / ((K : ℝ)+1) *
    (Real.exp (((K : ℝ)+1)*H)-1)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr
      (Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) h.horizon_nonneg)))
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  let η := ε/(C+1)
  have hη : 0 < η := div_pos hε (by linarith)
  filter_upwards [hcoeff_limit η hη] with n hn
  intro q hq
  have ht : q.1 ∈ Set.Icc 0 H := hq.1
  have hz : q.2 ∈ S := hq.2
  have hh := hactual n q.1 q.2 η ht hη.le (hn q.1 ht q.2 hz)
  rw [dist_eq_norm, norm_sub_rev]
  have he : η*(C+1)=ε := by dsimp [η]; field_simp
  change ‖fderiv ℝ (fun y : Phase => F04Flow.flow (Fₙ n) 0 q.1 y) q.2 -
      fderiv ℝ (fun y : Phase => F04Flow.flow F 0 q.1 y) q.2‖ < ε
  change _ ≤ η*C at hh
  nlinarith

end HFM.F05

namespace ArXivV3.Details.Regularization
open Mollified F04Flow
attribute [local instance] Measure.Subtype.measureSpace
open HFM.Revised F04PhaseClamp

abbrev driving44 {S : ℝ} {b : ℝ → Space → Space} {B : ℝ≥0}
    (h : PrescribedSlab S b B B) := prescribedPhaseField .nonrelativistic S B b h

theorem driving_slab44 {S : ℝ} {b : ℝ → Space → Space} {B : ℝ≥0}
    (h : PrescribedSlab S b B B) {t : ℝ} (ht : t ∈ Icc 0 S) :
    (driving44 h).toFun t = phaseField .nonrelativistic b t := by
  funext z
  exact Prod.ext rfl ((clampedField_properties S b B B h).2.2.2.2.2 t ht z.1)

theorem driving_control44 {S : ℝ} {b : ℝ → Space → Space} {B : ℝ≥0}
    (h : PrescribedSlab S b B B) (t : ℝ) :
    ContDiff ℝ 1 ((driving44 h).toFun t) := by
  have hr := prescribedPhaseField_regular .nonrelativistic S B b h
  exact contDiff_one_iff_fderiv.mpr ⟨hr.1 t,
    hr.2.1.comp (continuous_const.prodMk continuous_id)⟩

theorem driving_derivative44 {S : ℝ} {b e : ℝ → Space → Space} {B : ℝ≥0}
    (hb : PrescribedSlab S b B B) (he : PrescribedSlab S e B B)
    {t : ℝ} (ht : t ∈ Icc 0 S) (z : Phase) :
    ‖fderiv ℝ ((driving44 hb).toFun t) z - fderiv ℝ ((driving44 he).toFun t) z‖ ≤
      ‖fderiv ℝ (b t) z.1 - fderiv ℝ (e t) z.1‖ := by
  rw [driving_slab44 hb ht,driving_slab44 he ht,
    (phaseField_hasFDerivAt _ b t (hb.spatial_differentiable t ht) z).2,
    (phaseField_hasFDerivAt _ e t (he.spatial_differentiable t ht) z).2]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  simp only [sub_apply,phaseDerivative,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply,Prod.norm_def,Prod.fst_sub,
    Prod.snd_sub,sub_self,norm_zero]
  apply max_le (by positivity)
  exact ((fderiv ℝ (b t) z.1 - fderiv ℝ (e t) z.1).le_opNorm v.1).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _))

theorem phase_limits44 {S : ℝ} {b : ℕ → ℝ → Space → Space} {e : ℝ → Space → Space} {B : ℝ≥0}
    (hb : ∀ n, PrescribedSlab S (b n) B B) (he : PrescribedSlab S e B B)
    (hu : Converges S b e) :
    InverseLimits S (fun n => driving44 (hb n)) (driving44 he) := by
  let G := fun n => driving44 (hb n)
  let F := driving44 he
  let L := max (1:ℝ≥0) B
  have hf := prescribedPhaseField_convergence .nonrelativistic S B b e hb he hu.values
  have hfd (n : ℕ) := prescribedPhaseField_regular .nonrelativistic S B _ (hb n)
  have hed := prescribedPhaseField_regular .nonrelativistic S B e he
  have h0 : F05.FlowValueApproximation44 S G F L :=
    ⟨he.nonneg,fun n => (G n).lipschitz,F.lipschitz,hf⟩
  have hd : F05.FlowDerivativeApproximation44 S G F L := by
    refine ⟨h0,fun n => driving_control44 (hb n),driving_control44 he,
      fun n => (hfd n).2.1,hed.2.1,fun n => (hfd n).2.2,hed.2.2,?_⟩
    intro A _
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu.gradients ε hε] with n hn q hq
    have hi := hn (q.1,q.2.1) hq.1
    rw [dist_eq_norm] at hi ⊢
    exact (driving_derivative44 he (hb n) hq.1 q.2).trans_lt hi
  exact ⟨uniform_field_flow_value_limits S G F L he.nonneg h0.sequence_lipschitz hf,
    (F05.backward_label_derivative_tendsto_uniformly44 S G F L hd).2.2⟩

#print axioms phase_limits44
end ArXivV3.Details.Regularization

namespace ArXivV3.Details.Regularization
open Mollified F04Flow
attribute [local instance] Measure.Subtype.measureSpace
open HFM.Revised F04PhaseClamp

theorem same_flows44 {S : ℝ} {b : ℝ → Space → Space} {B : ℝ≥0}
    (hb : PrescribedSlab S b B B) {F : GlobalField Phase}
    (h : SmoothField44 b F) {t : ℝ} (ht : t ∈ Icc 0 S) :
    flow F t 0 = flow (driving44 hb) t 0 ∧ flow F 0 t = flow (driving44 hb) 0 t := by
  let G := driving44 hb
  have he (u : ℝ) (hu : u ∈ Icc 0 S) : F.toFun u = G.toFun u :=
    (show F.toFun u = phaseField .nonrelativistic b u from funext (h.actual u)).trans
      (driving_slab44 hb hu).symm
  have hv (u : ℝ) (_ : u ∈ Ico 0 S) : LipschitzOnWith G.K (G.toFun u) Set.univ :=
    (G.lipschitz u).lipschitzOnWith
  have hf (z : Phase) : flow F t 0 z = flow G t 0 z := by
    have heq := ODE_solution_unique_of_mem_Icc_right hv
      (flow_trajectory F 0 z).1.continuous.continuousOn
      (fun u hu => by
        rw [← he u ⟨hu.1,hu.2.le⟩]
        exact ((flow_trajectory F 0 z).2 u).hasDerivWithinAt)
      (fun _ _ => mem_univ _)
      (flow_trajectory G 0 z).1.continuous.continuousOn
      (fun u _ => ((flow_trajectory G 0 z).2 u).hasDerivWithinAt)
      (fun _ _ => mem_univ _) (by rw [flow_initial,flow_initial])
    exact heq ht
  refine ⟨funext hf,?_⟩
  funext z
  apply (flow_inverse G t 0).1.injective
  exact (hf (flow F 0 t z)).symm.trans
    (((flow_inverse F t 0).2 z).trans ((flow_inverse G t 0).2 z).symm)

theorem actual_limits44 {S : ℝ} {b : ℕ → ℝ → Space → Space} {e : ℝ → Space → Space} {B : ℝ≥0}
    (hb : ∀ n, PrescribedSlab S (b n) B B) (he : PrescribedSlab S e B B)
    (hu : Converges S b e) {F : ℕ → GlobalField Phase}
    (h : ∀ n, SmoothField44 (b n) (F n)) :
    InverseLimits S F (driving44 he) := by
  have hv := phase_limits44 hb he hu
  constructor
  · intro ε hε
    filter_upwards [hv.values ε hε] with n hn t ht z
    obtain ⟨h1,h2⟩ := same_flows44 (hb n) (h n) ht
    rw [h1,h2]
    exact hn t ht z
  · intro A hA
    apply (hv.derivatives A hA).congr
    filter_upwards [] with n q hq
    simp only [(same_flows44 (hb n) (h n) hq.1).2]

end ArXivV3.Details.Regularization

end

/-! ## 5. Identification of the classical solution and uniform shifted existence. -/

noncomputable section
open Set hiding unit
open MeasureTheory Filter HFM HFM.Evolution HFM.Evolution.Remaining
open scoped ENNReal Topology NNReal
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

namespace ArXivV3.Details.Regularization
open Mollified F04Flow
attribute [local instance] Measure.Subtype.measureSpace
open HFM.Revised F04PhaseClamp
variable {W : Exponents} {S C : ℝ} {r : ℕ → ℝ} {η : ∀ n, Blob (r n)}
  {a : ℕ → Phase → ℝ} {f : ℕ → Distribution} {g : Distribution}
  {F : ℕ → GlobalField Phase} {b : ℕ → ℝ → Space → Space}

theorem limit_field44 {σ : ℝ} (hσ : 0 ≤ σ) (hS : 0 ≤ S) (hC : 0 ≤ C) (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ n, Approximation44 (η n) (a n) (F n) (f n) (b n))
    (hu : ∀ n, Uniform44 W σ S C (f n) (b n)) (hc : CompactLimit S f g) :
    let B : ℝ≥0 := ⟨C,hC⟩
    (∀ t ∈ Icc 0 S, ∀ x, Integrable (fun p : Space => g t (x,p)) ∧
      Integrable (fun y => density g t y • coulomb (x-y))) ∧
    TendstoUniformlyOn (fun n (q : ℝ × Space) => density (f n) q.1 q.2)
      (fun q => density g q.1 q.2) atTop (slab S) ∧
    Converges S b (electricField g) ∧
    ∃ he : PrescribedSlab S (electricField g) B B, InverseLimits S F (driving44 he) := by
  intro B
  obtain ⟨_,hig,hρ,_,_,_,hl⟩ := Page44.eq_2_7_nr η hr W σ hσ S C hS hC f g
    (fun n => fun t _ => (h n).slice t) (fun n => (hu n).value) (fun n => (hu n).gradient) hc
  have heq : (fun n t => Mollified.E (η n) (density (f n) t)) = b :=
    funext fun n => funext fun t => funext fun x => ((h n).eulerian t x).2.symm
  rw [heq] at hl
  have hn (n : ℕ) : PrescribedSlab S (b n) B B := by
    have hs := (h n).regular
    exact ⟨hS,hs.value_cont.continuousOn,fun t _ => hs.differentiable t,
      hs.gradient_cont.continuousOn,fun t ht x => ((hu n).field t ht x).1,
      fun t ht x => ((hu n).field t ht x).2⟩
  have he : PrescribedSlab S (electricField g) B B := by
    refine ⟨hS,hl.values.continuousOn (Eventually.frequently
      (Eventually.of_forall fun n => (hn n).continuous)),
      fun t ht => (hl.limit_c1 t ht).differentiable one_ne_zero,
      hl.gradients.continuousOn (Eventually.frequently
        (Eventually.of_forall fun n => (hn n).derivative_continuous)),?_,?_⟩
    · intro t ht x
      exact le_of_tendsto (hl.values.tendsto_at (x := (t,x)) ht).norm
        (Eventually.of_forall fun n => (hn n).field_bound t ht x)
    · intro t ht x
      exact le_of_tendsto (hl.gradients.tendsto_at (x := (t,x)) ht).norm
        (Eventually.of_forall fun n => (hn n).derivative_bound t ht x)
  exact ⟨hig,hρ,hl,he,actual_limits44 hn he hl (fun n => (h n).regular)⟩
#print axioms limit_field44
end ArXivV3.Details.Regularization

namespace ArXivV3.Details.Page44
open HFM.Revised

/-- Shifted local solution. This is HFM.Revised.LocalClassicalOn for v=p
with physical time σ+t in (1.4). The Vlasov equation is autonomous. -/
structure ShiftedOn (W : Exponents) (σ : ℝ)
    (f₀ : Phase → ℝ) (S : ℝ) (f : Distribution) : Prop where
  c1 : ContDiffOn ℝ 1 (fun q : ℝ × Phase => f q.1 q.2) {q | q.1 ∈ Set.Icc 0 S}
  spatial_c1 : ∀ t, t ∈ Set.Icc 0 S → ContDiff ℝ 1 (f t)
  time_differentiable : ∀ t, t ∈ Set.Icc 0 S → ∀ x p,
    DifferentiableWithinAt ℝ (fun r : ℝ => f r (x, p)) (Set.Ici 0) t
  nonneg : ∀ t, t ∈ Set.Icc 0 S → ∀ z, 0 ≤ f t z
  initial : ∀ z, f 0 z = f₀ z
  density_integrable : ∀ t, t ∈ Set.Icc 0 S → ∀ x, Integrable (fun p : Space => f t (x, p))
  field_integrable : ∀ t, t ∈ Set.Icc 0 S → ∀ x,
    Integrable (fun y : Space => density f t y • coulomb (x - y))
  field_differentiable : ∀ t, t ∈ Set.Icc 0 S → Differentiable ℝ (electricField f t)
  vlasov : ∀ t, t ∈ Set.Icc 0 S → ∀ x p,
    derivWithin (fun s : ℝ => f s (x, p)) (Set.Ici 0) t +
      fderiv ℝ (f t) (x, p) (velocity .nonrelativistic p, electricField f t x) = 0
  weighted_bound : ∀ T : ℝ, T ∈ Set.Icc 0 S → ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ Set.Icc 0 T, ∀ z, |f t z| ≤ C * weight W (σ+t) z
  derivative_bound : ∀ T : ℝ, T ∈ Set.Icc 0 S → ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ Set.Icc 0 T, ∀ z, ‖fderiv ℝ (f t) z‖ ≤ C
  field_continuous : ∀ T : ℝ, T ∈ Set.Icc 0 S →
    ContinuousOn (fun q : ℝ × Space => electricField f q.1 q.2) (slab T)
  field_derivative_continuous : ∀ T : ℝ, T ∈ Set.Icc 0 S →
    ContinuousOn (fun q : ℝ × Space => spatialFieldDerivative f q.1 q.2) (slab T)
  field_bounded : ∀ T : ℝ, T ∈ Set.Icc 0 S → ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x,
    ‖electricField f t x‖ ≤ C ∧ ‖spatialFieldDerivative f t x‖ ≤ C


theorem zero_iff {W : Exponents} {a : Phase → ℝ} {S : ℝ} {u : Distribution} :
    ShiftedOn W 0 a S u ↔ LocalClassicalOn W .nonrelativistic a S u := by
  have hw (t : ℝ) (z : Phase) : weight W (0+t) z = solutionWeight W .nonrelativistic t z := by
    rw [zero_add]
    rfl
  constructor
  · intro h
    refine ⟨h.c1,h.spatial_c1,h.time_differentiable,h.nonneg,h.initial,
      h.density_integrable,h.field_integrable,h.field_differentiable,h.vlasov,?_,
      h.derivative_bound,h.field_continuous,h.field_derivative_continuous,h.field_bounded⟩
    simpa only [hw] using h.weighted_bound
  · intro h
    refine ⟨h.c1,h.spatial_c1,h.time_differentiable,h.nonneg,h.initial,
      h.density_integrable,h.field_integrable,h.field_differentiable,h.vlasov,?_,
      h.derivative_bound,h.field_continuous,h.field_derivative_continuous,h.field_bounded⟩
    simpa only [hw] using h.weighted_bound
end ArXivV3.Details.Page44

namespace ArXivV3.Details.Regularization
open Mollified F04Flow
attribute [local instance] Measure.Subtype.measureSpace
open HFM.Revised Page44

/-- The solution on [0,S] uses the pullback as its extension outside the
time slab. The equations and bounds are asserted only on the slab. -/
structure Limit44 (W : Exponents) (σ S : ℝ) (a : Phase → ℝ)
    (A : ℕ → GlobalField Phase) (f : ℕ → Distribution) (b : ℕ → ℝ → Space → Space)
    (G : GlobalField Phase) (u : Distribution) : Prop where
  solution : ShiftedOn W σ a S u
  c1 : ContDiff ℝ 1 (fun q : ℝ × Phase => u q.1 q.2)
  phase : CompactLimit S f u
  densities : TendstoUniformlyOn (fun n (q : ℝ × Space) => density (f n) q.1 q.2)
    (fun q => density u q.1 q.2) atTop (slab S)
  velocities : ∀ t ∈ Icc 0 S, ∀ z, G.toFun t z = (velocity .nonrelativistic z.2,electricField u t z.1)
  pullback : ∀ t ∈ Icc 0 S, ∀ z, u t z = a (flow G 0 t z)
  fields : Converges S b (electricField u)
  labels : InverseLimits S A G

variable {W : Exponents} {S C : ℝ} {r : ℕ → ℝ} {η : ∀ n, Blob (r n)}
  {a : ℕ → Phase → ℝ} {f : ℕ → Distribution} {g : Distribution}
  {F : ℕ → GlobalField Phase} {b : ℕ → ℝ → Space → Space}

theorem identify44 {σ D J : ℝ} (hσ : 0 ≤ σ) (hS : 0 ≤ S) (hC : 0 ≤ C) (hr : Tendsto r atTop (𝓝 0))
    (a₀ : Phase → ℝ) (ha₀ : Datum W σ D J a₀)
    (ha : ∀ K : Set Phase, IsCompact K → ∃ N : ℕ, ∀ n, N ≤ n → ∀ z ∈ K, a n z = a₀ z)
    (h : ∀ n, Approximation44 (η n) (a n) (F n) (f n) (b n))
    (hu : ∀ n, Uniform44 W σ S C (f n) (b n)) (hc : CompactLimit S f g) :
    ∃ G u, Limit44 W σ S a₀ F f b G u := by
  obtain ⟨hi,hρ,hb,he,hy⟩ := limit_field44 hσ hS hC hr h hu hc
  let B : ℝ≥0 := ⟨C,hC⟩
  let G := driving44 he
  let u : Distribution := fun t z => a₀ (flow G 0 t z)
  have hR := prescribedPhaseField_regular .nonrelativistic S B (electricField g) he
  obtain ⟨hC1,hpde⟩ := flow_pullback_C1_vlasov G hR.1 hR.2.1 (max 1 B) hR.2.2 a₀ ha₀.c1
  have hpoint (t : ℝ) (ht : t ∈ Icc 0 S) (z : Phase) :
      Tendsto (fun n => f n t z) atTop (𝓝 (g t z)) :=
    (hc {(t,z)} isCompact_singleton (singleton_subset_iff.mpr ht)).tendsto_at
      (mem_singleton (t,z))
  have hlabels (t : ℝ) (ht : t ∈ Icc 0 S) (z : Phase) :
      Tendsto (fun n => flow (F n) 0 t z) atTop (𝓝 (flow G 0 t z)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hy.values (ε/2) (by positivity)] with n hn
    rw [dist_eq_norm]
    exact (hn t ht z).2.trans_lt (by linarith)
  have hrep := flow_transport_limit S a₀ ha₀.c1.continuous a f g
    (fun n t z => flow (F n) 0 t z) (fun t z => flow G 0 t z) ha
    (fun n t _ => (h n).pull t) hlabels hpoint
  have hslice (t : ℝ) (ht : t ∈ Icc 0 S) : u t = g t :=
    funext (fun z => (hrep t ht z).symm)
  have hEf (t : ℝ) (ht : t ∈ Icc 0 S) : electricField u t = electricField g t := by
    unfold electricField density
    rw [hslice t ht]
  have hvel (t : ℝ) (ht : t ∈ Icc 0 S) (z : Phase) :
      G.toFun t z = (velocity .nonrelativistic z.2,electricField u t z.1) := by
    rw [hEf t ht]
    exact congrFun (driving_slab44 he ht) z
  have hgl := gradient_bound_of_pointwise_limit f g S C hC
    (fun n t _ => ((h n).slice t).differentiable one_ne_zero)
      (fun n => (hu n).gradient) hpoint
  have htime (t : ℝ) (z : Phase) : DifferentiableAt ℝ (fun s => u s z) t :=
    (hC1.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero t
  have hsub {T t : ℝ} (hT : T ∈ Icc 0 S) (ht : t ∈ Icc 0 T) :
      t ∈ Icc 0 S := ⟨ht.1,ht.2.trans hT.2⟩
  refine ⟨G,u,?_,hC1,?_,?_,hvel,fun _ _ _ => rfl,change_target hb hEf,hy⟩
  · refine ⟨hC1.contDiffOn,fun _ _ => hC1.comp (contDiff_const.prodMk contDiff_id),
      fun t _ x p => (htime t (x,p)).differentiableWithinAt,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro t _ z
      exact ha₀.pos _
    · intro z
      exact congrArg a₀ (flow_initial G 0 z)
    · intro t ht x
      rw [hslice t ht]
      exact (hi t ht x).1
    · intro t ht x
      unfold density
      rw [hslice t ht]
      exact (hi t ht x).2
    · intro t ht
      rw [hEf t ht]
      exact he.spatial_differentiable t ht
    · intro t ht x p
      rw [(htime t (x,p)).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht.1)]
      have hp := hpde t (x,p)
      rw [hvel t ht] at hp
      exact hp
    · intro T hT
      refine ⟨C,hC,?_⟩
      intro t ht z
      rw [hslice t (hsub hT ht)]
      exact le_of_tendsto (hpoint t (hsub hT ht) z).abs
        (Eventually.of_forall fun n => (hu n).value t (hsub hT ht) z)
    · intro T hT
      refine ⟨C,hC,?_⟩
      intro t ht z
      rw [hslice t (hsub hT ht)]
      exact (hgl t (hsub hT ht)).2 z
    · intro T hT
      exact (he.continuous.mono (fun q hq => hsub hT hq)).congr
        (fun q hq => congrFun (hEf q.1 (hsub hT hq)) q.2)
    · intro T hT
      exact (he.derivative_continuous.mono (fun q hq => hsub hT hq)).congr
        (fun q hq => by
          change fderiv ℝ (electricField u q.1) q.2 = fderiv ℝ (electricField g q.1) q.2
          rw [hEf q.1 (hsub hT hq)])
    · intro T hT
      refine ⟨C,?_⟩
      intro t ht x
      unfold spatialFieldDerivative
      rw [hEf t (hsub hT ht)]
      exact ⟨he.field_bound t (hsub hT ht) x,he.derivative_bound t (hsub hT ht) x⟩
  · intro A hA h
    exact (hc A hA h).congr_right fun q hq => (congrFun (hslice q.1 (h hq)) q.2).symm
  · apply hρ.congr_right
    intro q hq
    simp only [density,hslice q.1 hq]

#print axioms identify44
end ArXivV3.Details.Regularization

namespace ArXivV3.Details.Regularization
open Mollified F04Flow
attribute [local instance] Measure.Subtype.measureSpace
open HFM.Revised HFM.Revised.V3Local Growth Page44

/-- Proposition 6.2, pp. 43–44, Step 2. Uniform local existence and compactness
for genuine regularization K * η_n and a(x,p)χ(|x|/(n+1))χ(|p|/(n+1)).
The bound C, hence S, is independent of the restart time, datum and kernels. -/
theorem page_44_limit (W : Exponents) (χ : Cutoff) (B G T : ℝ)
    (hB : 0 ≤ B) (hG : 0 ≤ G) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Icc 0 T, ∀ a, Datum W σ B G a →
      ∀ η : ∀ n, Blob (scale n),
      let S := (1+C)⁻¹
      let f₀ := cutoffData χ a
      (∀ A : Set Phase, IsCompact A → ∃ N : ℕ, ∀ n, N ≤ n → ∀ z ∈ A,
        f₀ n z = a z ∧ fderiv ℝ (f₀ n) z = fderiv ℝ a z) ∧
      ∃ (F : ℕ → GlobalField Phase) (f : ℕ → Distribution) (b : ℕ → ℝ → Space → Space),
        (∀ n, Approximation44 (η n) (f₀ n) (F n) (f n) (b n) ∧ Uniform44 W σ S C (f n) (b n)) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Y u, Limit44 W σ S a (F ∘ φ) (f ∘ φ) (b ∘ φ) Y u := by
  obtain ⟨C,hC,hh⟩ := page_44_family W χ B G T hB hG hT
  refine ⟨C,hC,?_⟩
  intro σ hσ a ha η S f₀
  obtain ⟨he,hf⟩ := hh σ hσ a ha
  choose F f b h using fun n => hf n (η n)
  have hS : 0 ≤ S := by unfold S; positivity
  refine ⟨compact_derivatives _ _ he,F,f,b,h,?_⟩
  obtain ⟨φ,hφ,g,_,hc⟩ := extract44 S C hS hC
    (fun n => (h n).1) (fun n => (h n).2)
  refine ⟨φ,hφ,?_⟩
  have he' (A : Set Phase) (hA : IsCompact A) :
      ∃ N : ℕ, ∀ n, N ≤ n → ∀ z ∈ A, f₀ (φ n) z = a z := by
    obtain ⟨N,hN⟩ := he A hA
    exact ⟨N,fun n hn => hN _ (hn.trans (hφ.id_le n))⟩
  exact identify44 (a := fun n => f₀ (φ n)) (η := fun n => η (φ n)) hσ.1 hS hC
    (scale_tends_zero.comp hφ.tendsto_atTop) a ha he' (fun n => (h (φ n)).1)
      (fun n => (h (φ n)).2) hc

theorem local_time44 (W : Exponents) (B G T : ℝ)
    (hB : 0 ≤ B) (hG : 0 ≤ G) (hT : 0 ≤ T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ σ ∈ Icc 0 T, ∀ a, Datum W σ B G a →
      ∃ u, ShiftedOn W σ a δ u ∧ ContDiff ℝ 1 (fun q : ℝ × Phase => u q.1 q.2) := by
  obtain ⟨χ⟩ := MainChain.cutoff_exists
  obtain ⟨C,hC,h⟩ := page_44_limit W χ B G T hB hG hT
  refine ⟨(1+C)⁻¹,by positivity,?_⟩
  intro σ hσ a ha
  obtain ⟨_,_,_,_,_,_,_,Y,u,hl⟩ := h σ hσ a ha standard
  exact ⟨u,hl.solution,hl.c1⟩

#print axioms page_44_limit
#print axioms local_time44
end ArXivV3.Details.Regularization

end

/-! ## 6. Step 1 on the original system. Estimates for the flow and inverse differentials. -/

noncomputable section
open Set hiding unit
open MeasureTheory Filter HFM HFM.Evolution HFM.Evolution.Remaining
open scoped ENNReal Topology NNReal
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

namespace ArXivV3.Details.Page44
open HFM.Revised Growth HFM.Evolution.CrossingScalar
/- Proposition 6.2, Step 1. As in section 2, bound the actual forward and
backward derivatives by the exponential of the integrated field gradient.
The same argument uses the 1-Lipschitz map p ↦ p. -/
variable {T : ℝ} {f₀ : Phase → ℝ} {f : Distribution} {W : Exponents}
    {Z : Characteristics .nonrelativistic T f₀ f} {S : ℝ}

/-- Bounds on the gradient supremum include its measurability in time. -/
theorem field_profile (hf : LocalClassicalOpen W .nonrelativistic f₀ T f)
    (hS : S ∈ times T) :
    IntegrableOn (fieldSize f) (Icc 0 S) ∧
    (∀ t ∈ Icc 0 S, 0 ≤ fieldSize f t) ∧
    (∀ t ∈ Icc 0 S, ∀ x, ‖spatialFieldDerivative f t x‖ ≤ fieldSize f t) := by
  obtain ⟨C,hC⟩ := hf.field_bounded S hS
  have hbd (t : ℝ) (ht : t ∈ Icc 0 S) :
      BddAbove (Set.range (fun x => ‖spatialFieldDerivative f t x‖)) :=
    ⟨C,fun _ ⟨x,hx⟩ => hx ▸ (hC t ht x).2⟩
  have hle (t : ℝ) (ht : t ∈ Icc 0 S) (x : Space) :
      ‖spatialFieldDerivative f t x‖ ≤ fieldSize f t := le_ciSup (hbd t ht) x
  have hn (t : ℝ) (ht : t ∈ Icc 0 S) : 0 ≤ fieldSize f t :=
    (norm_nonneg _).trans (hle t ht 0)
  have hs : LowerSemicontinuous (fun t : Icc (0:ℝ) S => fieldSize f t) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro r
    have he : (fun t : Icc (0:ℝ) S => fieldSize f t) ⁻¹' Iic r =
        ⋂ x, {t : Icc (0:ℝ) S | ‖spatialFieldDerivative f t x‖ ≤ r} := by
      ext t
      simp only [mem_preimage,mem_Iic,mem_iInter,mem_ofPred_eq]
      exact ⟨fun h x => (hle _ t.2 x).trans h,fun h => ciSup_le h⟩
    rw [he]
    apply isClosed_iInter
    intro x
    have hc : Continuous (fun t : Icc (0:ℝ) S => spatialFieldDerivative f t x) :=
      (hf.field_derivative_continuous S hS).comp_continuous
        (continuous_subtype_val.prodMk continuous_const) (fun t => t.2)
    exact isClosed_le hc.norm continuous_const
  refine ⟨?_,hn,hle⟩
  have hi : IntegrableOn (fun _ : ℝ => C) (Icc 0 S) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  apply hi.mono' (aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
    hs.measurable).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (hn t ht)]
  exact ciSup_le fun x => (hC t ht x).2

theorem flow_cont (Z : Characteristics .nonrelativistic T f₀ f) (hS : S ∈ times T) (z : Phase) :
    ContinuousOn (fun t => Z.flow t z) (Icc 0 S) := by
  intro t ht
  have h : t ∈ times T := ⟨ht.1,ht.2.trans_lt hS.2⟩
  exact ((Z.position t h z).prodMk (Z.momentum t h z)).continuousWithinAt.mono
    (fun _ (hu : _ ∈ Icc (0:ℝ) S) => hu.1)

theorem field_lip (hf : LocalClassicalOpen W .nonrelativistic f₀ T f)
    (hS : S ∈ times T) (x y : Space) :
    ‖electricField f S x-electricField f S y‖ ≤ fieldSize f S * ‖x-y‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hf.field_differentiable S hS x)
    (fun x _ => (field_profile hf hS).2.2 S ⟨hS.1,le_rfl⟩ x)
    (convex_univ : Convex ℝ (univ : Set Space)) (mem_univ _) (mem_univ _)

end ArXivV3.Details.Page44

namespace ArXivV3.Details.Page44
open HFM.Revised Growth HFM.Evolution.CrossingScalar
variable {T : ℝ} {f₀ : Phase → ℝ} {f : Distribution} {W : Exponents} {S : ℝ}

theorem separation (hf : LocalClassicalOpen W .nonrelativistic f₀ T f)
    (Z : Characteristics .nonrelativistic T f₀ f) (hS : S ∈ times T)
    (z y : Phase) (hzy : z ≠ y) :
    |Real.log (d2 (Z.flow S z) (Z.flow S y)) - Real.log (d2 z y)| ≤
      S + ∫ r in (0:ℝ)..S, fieldSize f r := by
  let I := Icc (0:ℝ) S
  let x := fun t => (Z.flow t z).1-(Z.flow t y).1
  let p := fun t => (Z.flow t z).2-(Z.flow t y).2
  let u := fun t => velocity .nonrelativistic (Z.flow t z).2 - velocity .nonrelativistic (Z.flow t y).2
  let E := fun t => electricField f t (Z.flow t z).1 - electricField f t (Z.flow t y).1
  let d := fun t => d2 (Z.flow t z) (Z.flow t y)
  let q := fun t => (2*inner ℝ (x t) (u t) + 2*inner ℝ (p t) (E t)) / d t
  have htime (t : ℝ) (ht : t ∈ I) : t ∈ times T := ⟨ht.1,ht.2.trans_lt hS.2⟩
  have hpos (t : ℝ) : 0 < d t := d2_pos ((Z.flow t).injective.ne hzy)
  have hx : ContinuousOn x I := (flow_cont Z hS z).fst.sub (flow_cont Z hS y).fst
  have hp : ContinuousOn p I := (flow_cont Z hS z).snd.sub (flow_cont Z hS y).snd
  have hu : ContinuousOn u I :=
    hp
  have hh (l : Phase) : ContinuousOn (fun t => electricField f t (Z.flow t l).1) I :=
    (hf.field_continuous S hS).comp (continuousOn_id.prodMk (flow_cont Z hS l).fst) (fun _ h => h)
  have hE : ContinuousOn E I := (hh z).sub (hh y)
  have hd : ContinuousOn d I := (hx.norm.pow 2).add (hp.norm.pow 2)
  have hq : ContinuousOn q I :=
    ((continuousOn_const.mul (hx.inner hu)).add (continuousOn_const.mul (hp.inner hE))).div hd
      (fun t _ => (hpos t).ne')
  have hder (t : ℝ) (ht : t ∈ Ioo 0 S) :
      HasDerivAt (fun s => Real.log (d s)) (q t) t := by
    have h := htime t ⟨ht.1.le,ht.2.le⟩
    have h1 : HasDerivAt x (u t) t :=
      ((Z.position t h z).sub (Z.position t h y)).hasDerivAt (Ici_mem_nhds ht.1)
    have h2 : HasDerivAt p (E t) t :=
      ((Z.momentum t h z).sub (Z.momentum t h y)).hasDerivAt (Ici_mem_nhds ht.1)
    exact (h1.norm_sq.add h2.norm_sq).log (hpos t).ne'
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hS.1
    (hd.log (fun t _ => (hpos t).ne')) hder (hq.intervalIntegrable_of_Icc hS.1)
  have h0 : d 0 = d2 z y := by simp [d,Z.initial]
  rw [h0] at hft
  change |Real.log (d S) - Real.log (d2 z y)| ≤ _
  rw [← hft, ← Real.norm_eq_abs]
  obtain ⟨hfi,hfn,_⟩ := field_profile hf hS
  have hbi := (intervalIntegrable_iff_integrableOn_Icc_of_le hS.1).mpr hfi
  have heq : (∫ r in (0:ℝ)..S, 1 + fieldSize f r) =
      S + ∫ r in (0:ℝ)..S, fieldSize f r := by
    rw [intervalIntegral.integral_add intervalIntegrable_const hbi]; simp
  rw [← heq]
  apply intervalIntegral.norm_integral_le_of_norm_le hS.1 _ (intervalIntegrable_const.add hbi)
  filter_upwards [] with t ht
  have hh' : t ∈ I := ⟨ht.1.le,ht.2⟩
  have huv : ‖u t‖ ≤ ‖p t‖ := by
    simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using
      (F04Velocity.lipschitzWith_velocity .nonrelativistic).dist_le_mul (Z.flow t z).2 (Z.flow t y).2
  have hEv : ‖E t‖ ≤ fieldSize f t * ‖x t‖ :=
    field_lip hf (htime _ hh') (Z.flow t z).1 (Z.flow t y).1
  unfold q; rw [Real.norm_eq_abs,abs_div,abs_of_pos (hpos t),div_le_iff₀ (hpos t)]
  exact pair_rate _ _ _ _ _ (hfn t hh') huv hEv

theorem J_nonneg (hf : LocalClassicalOpen W .nonrelativistic f₀ T f) (hS : S ∈ times T) :
    0 ≤ J f S := add_nonneg hS.1 (intervalIntegral.integral_nonneg hS.1 (field_profile hf hS).2.1)

theorem two_lipschitz (hf : LocalClassicalOpen W .nonrelativistic f₀ T f)
    (Z : Characteristics .nonrelativistic T f₀ f) (hS : S ∈ times T) :
    let A := 2*Real.exp (J f S)
    (∀ z y, ‖Z.flow S z - Z.flow S y‖ ≤ A * ‖z-y‖) ∧
    (∀ z y, ‖(Z.flow S).symm z - (Z.flow S).symm y‖ ≤ A * ‖z-y‖) := by
  intro A
  have h (z y : Phase) (hne : z ≠ y) := abs_le.mp (separation hf Z hS z y hne)
  have hj := J_nonneg hf hS
  constructor
  · intro z y
    by_cases he : z = y
    · simp [he]
    exact log_to_lip ((Z.flow S).injective.ne he) he hj (h z y he).2
  intro z y
  by_cases he : z = y
  · simp [he]
  have he' := (Z.flow S).symm.injective.ne he
  have hlow := (h _ _ he').1
  rw [MeasurableEquiv.apply_symm_apply,MeasurableEquiv.apply_symm_apply] at hlow
  apply log_to_lip he' he hj
  unfold J
  linarith

theorem both_bounds (hf : LocalClassicalOpen W .nonrelativistic f₀ T f)
    (Z : Characteristics .nonrelativistic T f₀ f) (hS : S ∈ times T) :
    1 ≤ size (Z.flow S) ∧ size (Z.flow S) ≤ 5*Real.exp (J f S) ∧
      ∀ z, ‖fderiv ℝ (Z.flow S).symm z‖ ≤ size (Z.flow S) := by
  obtain ⟨ha,hb⟩ := two_lipschitz hf Z hS
  obtain ⟨ha0,ha1,_⟩ := lip_info (by positivity) (show lip (Z.flow S) _ from ha)
  obtain ⟨hb0,hb1,hb2⟩ := lip_info (by positivity) (show lip (Z.flow S).symm _ from hb)
  have hj := Real.one_le_exp_iff.mpr (J_nonneg hf hS)
  unfold size
  exact ⟨by linarith,by linarith,fun z => (hb2 z).trans (by linarith)⟩

theorem meas_size (hf : LocalClassicalOpen W .nonrelativistic f₀ T f)
    (Z : Characteristics .nonrelativistic T f₀ f) (hS : S ∈ times T)
    (hsm : ∀ t ∈ Icc 0 S, smoothAt (Z.flow t)) :
    AEMeasurable (fun t => size (Z.flow t)) (volume.restrict (Icc 0 S)) := by
  let U := Icc (0:ℝ) S
  let Φ := fun t : U => Z.flow t
  have htime (t : U) : t.val ∈ times T := ⟨t.2.1,t.2.2.trans_lt hS.2⟩
  have hx (z : Phase) : Continuous (fun t : U => Φ t z) :=
    continuousOn_iff_continuous_domRestrict.mp (flow_cont Z hS z)
  have h1 : LowerSemicontinuous (fun t : U => differential (Φ t)) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro K
    have he : (fun t : U => differential (Φ t)) ⁻¹' Iic K =
        {_t : U | 0 ≤ K} ∩ ⋂ z, ⋂ y, {t : U | ‖Φ t z-Φ t y‖ ≤ K*‖z-y‖} := by
      ext t
      simp only [mem_preimage,mem_Iic,mem_inter_iff,mem_iInter,mem_ofPred_eq]
      have h := (two_lipschitz hf Z (htime t)).1
      exact differential_iff (hsm _ t.2).1 (by positivity) (show lip (Φ t) _ from h) K
    rw [he]
    exact (isClosed_le continuous_const continuous_const).inter
      (isClosed_iInter fun z => isClosed_iInter fun y =>
        isClosed_le ((hx z).sub (hx y)).norm continuous_const)
  have h2 : LowerSemicontinuous (fun t : U => differential (Φ t).symm) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro K
    have he : (fun t : U => differential (Φ t).symm) ⁻¹' Iic K =
        {_t : U | 0 ≤ K} ∩ ⋂ z, ⋂ y, {t : U | ‖z-y‖ ≤ K*‖Φ t z-Φ t y‖} := by
      ext t
      simp only [mem_preimage,mem_Iic,mem_inter_iff,mem_iInter,mem_ofPred_eq]
      have h := (two_lipschitz hf Z (htime t)).2
      rw [differential_iff (hsm _ t.2).2 (by positivity) (show lip (Φ t).symm _ from h) K]
      apply and_congr_right
      intro _
      constructor
      · intro hp z y
        simpa only [Φ,MeasurableEquiv.symm_apply_apply] using hp (Φ t z) (Φ t y)
      intro hp z y
      simpa only [Φ,MeasurableEquiv.apply_symm_apply] using hp ((Φ t).symm z) ((Φ t).symm y)
    rw [he]
    exact (isClosed_le continuous_const continuous_const).inter
      (isClosed_iInter fun z => isClosed_iInter fun y =>
        isClosed_le continuous_const (continuous_const.mul ((hx z).sub (hx y)).norm))
  exact aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
    ((measurable_const.add h1.measurable).add h2.measurable)

end ArXivV3.Details.Page44

namespace ArXivV3.Details.Page44
open HFM.Revised Growth HFM.Evolution.CrossingScalar

/-- Control of W_t transported along an actual solution when Q is controlled.
The estimate below is the argument of V3Local.LocalNR.envelope applied
directly to v3 solutions, with no initial derivative decay. -/
theorem envelope (W : Exponents) (S B Q : ℝ) (hS : 0 ≤ S) (hB : 0 ≤ B) (hQ0 : 0 ≤ Q) :
 ∃ M : ℝ, 0 ≤ M ∧ ∀ S₀ ∈ Icc 0 S, ∀ (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution),
 S₀ < T →
 (∀ z, |f₀ z| ≤ B * taper W z) →
 LocalClassicalOpen W .nonrelativistic f₀ T f →
 ∀ Z : Characteristics .nonrelativistic T f₀ f, momentumIncrement Z S₀ ≤ ENNReal.ofReal Q →
 ∀ t ∈ Set.Icc 0 S₀, ∀ z, |f t z| ≤ M*weight W t z := by
  obtain ⟨K,hK,hweight⟩ := F05WeightLogDisplacement.phaseWeight_displacement W.legacy
  let D : ℝ := 2*S*Q+Q
  let M : ℝ := B*Real.exp (K*D)
  refine ⟨M, by dsimp [M]; positivity, ?_⟩
  intro S₀ hS₀ f₀ T f hST hb hf Z hincQ t ht z
  have htime (r : ℝ) (hr : r ∈ Set.Icc 0 S₀) : r ∈ times T := ⟨hr.1,hr.2.trans_lt hST⟩
  have hinc (r : ℝ) (hr : r ∈ Set.Icc 0 S₀) (a : Phase) : ‖(Z.flow r a).2-a.2‖ ≤ Q := by
    apply (ENNReal.ofReal_le_ofReal_iff hQ0).mp
    have hh : ENNReal.ofReal ‖(Z.flow r a).2-a.2‖ ≤ Remaining.momentumIncrement Z S₀ := by
      unfold Remaining.momentumIncrement
      exact le_iSup_of_le a (le_iSup_of_le (⟨r,hr⟩ : Set.Icc (0:ℝ) S₀) le_rfl)
    exact hh.trans hincQ
  have hdisp (r : ℝ) (hr : r ∈ Set.Icc 0 S₀) (a : Phase) :
      ‖(Z.flow r a).1-r • (Z.flow r a).2-a.1‖ ≤ 2*S*Q := by
    let X : ℝ → Space := fun u => (Z.flow u a).1-u • (Z.flow r a).2
    have hxc : ContinuousOn X (Set.Icc 0 r) := by
      apply ContinuousOn.sub
      · intro u hu
        exact (Z.position u (htime u ⟨hu.1,hu.2.trans hr.2⟩) a).continuousWithinAt.mono (fun v hv => hv.1)
      · exact continuousOn_id.smul continuousOn_const
    have hxd (u : ℝ) (hu : u ∈ Set.Ico 0 r) :
        HasDerivWithinAt X ((Z.flow u a).2-(Z.flow r a).2) (Set.Ici u) u := by
      have hd := Z.position u (htime u ⟨hu.1,hu.2.le.trans hr.2⟩) a
      simpa only [X,velocity,Pi.sub_apply,id_eq,one_smul] using!
        (hd.sub ((hasDerivAt_id u).smul_const (Z.flow r a).2).hasDerivWithinAt).mono
          (Set.Ici_subset_Ici.mpr hu.1)
    have hxb (u : ℝ) (hu : u ∈ Set.Ico 0 r) : ‖(Z.flow u a).2-(Z.flow r a).2‖ ≤ 2*Q := by
      have htri := norm_sub_le_norm_sub_add_norm_sub (Z.flow u a).2 a.2 (Z.flow r a).2
      have hp : ‖a.2-(Z.flow r a).2‖ ≤ Q := by rw [norm_sub_rev]; exact hinc r hr a
      linarith [hinc u ⟨hu.1,hu.2.le.trans hr.2⟩ a]
    have hh := norm_image_sub_le_of_norm_deriv_right_le_segment hxc hxd hxb r ⟨hr.1,le_rfl⟩
    have hb : ‖(Z.flow r a).1-r • (Z.flow r a).2-a.1‖ ≤ 2*Q*r := by
      simpa only [X,Z.initial,zero_smul,sub_zero] using hh
    exact hb.trans (by nlinarith [hr.2.trans hS₀.2])
  let a : Phase := (Z.flow t).symm z
  have hend : Z.flow t a = z := (Z.flow t).apply_symm_apply z
  let b : Phase := (z.1-t • z.2,z.2)
  have hab : ‖a-b‖ ≤ D := by
    rw [Prod.norm_def]
    apply max_le
    · have hx := hdisp t ht a
      rw [hend,norm_sub_rev] at hx
      exact hx.trans (by dsimp [D]; linarith)
    · have hp := hinc t ht a
      rw [hend,norm_sub_rev] at hp
      exact hp.trans (by dsimp [D]; nlinarith [mul_nonneg hS hQ0])
  have hw : F05WeightLogDisplacement.phaseWeight W.legacy a ≤ Real.exp (K*D)*F05WeightLogDisplacement.phaseWeight W.legacy b :=
    (hweight b a).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hK)) ((F05WeightLogDisplacement.phaseWeight_positive_contDiff W.legacy).2 b).le)
  have hval : f t z = f₀ a := by
    simpa only [hend] using Z.transport t (htime t ht) a
  rw [hval]
  calc
    _ ≤ B*F05WeightLogDisplacement.phaseWeight W.legacy a := by
      simpa [taper,wZero,F05WeightLogDisplacement.phaseWeight,HFM.spatialWeight,
        HFM.momentumWeight,Exponents.legacy] using hb a
    _ ≤ B*(Real.exp (K*D)*F05WeightLogDisplacement.phaseWeight W.legacy b) := mul_le_mul_of_nonneg_left hw hB
    _ = M*weight W t z := by
      rw [weight_eq]
      dsimp [M,b,F05WeightLogDisplacement.phaseWeight,transportedWeight,velocity]
      ring

theorem density_and_potential (W : Exponents) (T K : ℝ) (hT : 0 ≤ T) (hK : 0 ≤ K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (f : Distribution) (t : ℝ), t ∈ Icc 0 T → Continuous (f t) →
      (∀ z, |f t z| ≤ K*weight W t z) →
      (∀ x, Integrable (fun y => density f t y • coulomb (x-y))) →
      ∀ x, |density f t x| ≤ R ∧ ∫ y, ‖density f t y • coulomb (x-y)‖ ≤ R := by
  obtain ⟨M,hM,hh⟩ := majorant W T K hT hK
  let L := |4*Real.pi*∫ r in Ici (0:ℝ), spatialProfile (major W).legacy r|
  have hL : 0 ≤ L := abs_nonneg _
  refine ⟨M*(1+L),by positivity,?_⟩
  intro g t ht hc hv hi x
  have hd (y : Space) : |density g t y| ≤ M*wZero (major W).a y :=
    (hh t ⟨ht.1,by linarith [ht.2]⟩ (g t) hc.measurable hv y).2
  constructor
  · exact (hd x).trans (mul_le_mul_of_nonneg_left
      ((weight_unit (major W) x).trans (le_add_of_nonneg_right hL)) (by positivity))
  have ha := spatial_majorant (major W).legacy x
  have hb (y : Space) : ‖density g t y • coulomb (x-y)‖ ≤
      M*(HFM.spatialWeight (major W).legacy y / ‖x-y‖^2) := by
    rw [norm_smul,Real.norm_eq_abs,F03Kernel.norm_coulomb]
    apply (mul_le_mul_of_nonneg_right (hd y) (by positivity)).trans_eq
    simp only [wZero,HFM.spatialWeight,Exponents.legacy,neg_zero,Real.rpow_zero,mul_one]
    ring
  apply (integral_mono (hi x).norm (ha.1.const_mul _) hb).trans
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (ha.2.trans (le_abs_self _)).trans (le_add_of_nonneg_left zero_le_one)

theorem log_bound (W : Exponents) (T K G : ℝ) (hT : 0 ≤ T) (hK : 0 ≤ K) (hG : 0 ≤ G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Distribution) (t D : ℝ), t ∈ Icc 0 T → 1 ≤ D →
      ContDiff ℝ 1 (f t) → (∀ z, |f t z| ≤ K*weight W t z) →
      (∀ z, ‖fderiv ℝ (f t) z‖ ≤ G*D) →
      (∀ x, Integrable (fun y => density f t y • coulomb (x-y))) →
      Differentiable ℝ (electricField f t) →
      ∀ x, ‖spatialFieldDerivative f t x‖ ≤ C*(1+Real.log D) := by
  have hb : 0 < W.b := by linarith [W.b_gt]
  have hβ : 0 < 1-3/W.b := sub_pos.mpr ((div_lt_one hb).mpr W.b_gt)
  obtain ⟨R,hR,hr⟩ := Page44.density_and_potential W T K hT hK
  obtain ⟨L,hL,hl⟩ := momentum_regular W K G hK hG
  obtain ⟨C,hC,h⟩ := epsilon_inverse _ R L hβ hR hL
  refine ⟨C,hC,?_⟩
  intro f t D ht hd hc hv hg hi hdiff x
  have he := hr f t ht hc.continuous hv hi
  exact h (density f t) D hd (fun y => (he y).1) (fun y => (he y).2)
    (hl (f t) D hd hc (fun z => (hv z).trans
      (mul_le_mul_of_nonneg_left (weight_le W t z) hK)) hg) hi hdiff x

variable {T : ℝ} {f₀ : Phase → ℝ} {f : Distribution} {W : Exponents} {S : ℝ}

theorem transport_derivative (hf : LocalClassicalOpen W .nonrelativistic f₀ T f)
    (Z : Characteristics .nonrelativistic T f₀ f) (ht : S ∈ times T)
    (hs : smoothAt (Z.flow S)) (h₀ : ContDiff ℝ 1 f₀) (G : ℝ) (hG : 0 ≤ G)
    (hg : ∀ z, ‖fderiv ℝ f₀ z‖ ≤ G) (z : Phase) :
    ‖fderiv ℝ (f S) z‖ ≤ G*size (Z.flow S) := by
  have he : f S = f₀ ∘ (Z.flow S).symm := by
    funext w; simpa only [MeasurableEquiv.apply_symm_apply, Function.comp_apply] using Z.transport S ht ((Z.flow S).symm w)
  rw [he, fderiv_comp _ (h₀.differentiable (by norm_num) _) (hs.2 z)]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hg _) ((both_bounds hf Z ht).2.2 z) (norm_nonneg _) hG)

theorem basic_log (hf : LocalClassicalOpen W .nonrelativistic f₀ T f)
    (Z : Characteristics .nonrelativistic T f₀ f) (hS : S ∈ times T) :
    Real.log (size (Z.flow S)) ≤ Real.log 5 + J f S := by
  obtain ⟨hh,ha,_⟩ := both_bounds hf Z hS
  apply (Real.log_le_log (by linarith) ha).trans_eq
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp]

theorem log_integrable (hf : LocalClassicalOpen W .nonrelativistic f₀ T f)
    (Z : Characteristics .nonrelativistic T f₀ f) (hS : S ∈ times T)
    (hsm : ∀ t ∈ Icc 0 S, smoothAt (Z.flow t)) :
    IntegrableOn (fun t => Real.log (size (Z.flow t))) (Icc 0 S) := by
  obtain ⟨hi,hn,_⟩ := field_profile hf hS
  have hI := (intervalIntegrable_iff_integrableOn_Icc_of_le hS.1).mpr hi
  have hp : 0 ≤ᵐ[volume.restrict (Ioc 0 S)] fieldSize f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hn t ⟨ht.1.le,ht.2⟩
  have hb : IntegrableOn (fun _ : ℝ => Real.log 5+J f S) (Icc 0 S) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have hm := meas_size hf Z hS hsm
  apply hb.mono' ((Real.measurable_log.comp_aemeasurable hm).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have ht' : t ∈ times T := ⟨ht.1,ht.2.trans_lt hS.2⟩
  change ‖Real.log (size (Z.flow t))‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (both_bounds hf Z ht').1)]
  exact (basic_log hf Z ht').trans (add_le_add le_rfl
    (add_le_add ht.2 (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 hp hI)))

theorem close_log (hf : LocalClassicalOpen W .nonrelativistic f₀ T f)
    (Z : Characteristics .nonrelativistic T f₀ f) (hS : S ∈ times T)
    (hsm : ∀ t ∈ Icc 0 S, smoothAt (Z.flow t))
    (K : ℝ) (hK : 0 ≤ K)
    (hk : ∀ t ∈ Icc 0 S, fieldSize f t ≤ K*(1+Real.log (size (Z.flow t))))
    (t : ℝ) (ht : t ∈ Icc 0 S) :
    Real.log (size (Z.flow t)) ≤
      Real.log 5+(∫ r in (0:ℝ)..t, 1+fieldSize f r) ∧
    Real.log 5+(∫ r in (0:ℝ)..t, 1+fieldSize f r) ≤
      (Real.log 5+(1+K)*S+K)*(1+∫ r in (0:ℝ)..t, Real.log (size (Z.flow r))) := by
  have ht' : t ∈ times T := ⟨ht.1,ht.2.trans_lt hS.2⟩
  have hb := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (field_profile hf ht').1
  have hl := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (log_integrable hf Z ht' (fun r hr => hsm r ⟨hr.1,hr.2.trans ht.2⟩))
  have hu := intervalIntegral.integral_mono_on ht.1 hb
    (((intervalIntegrable_const (c := (1:ℝ))).add hl).const_mul K)
    (fun r hr => hk r ⟨hr.1,hr.2.trans ht.2⟩)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add intervalIntegrable_const hl,
    intervalIntegral.integral_const] at hu
  rw [intervalIntegral.integral_add intervalIntegrable_const hb,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]
  refine ⟨basic_log hf Z ht',?_⟩
  simp only [sub_zero,smul_eq_mul,mul_one] at hu
  have hp : 0 ≤ ∫ r in (0:ℝ)..t, Real.log (size (Z.flow r)) := by
    apply intervalIntegral.integral_nonneg ht.1
    exact fun r hr => Real.log_nonneg
      (both_bounds hf Z (show r ∈ times T from ⟨hr.1,hr.2.trans_lt ht'.2⟩)).1
  have h0 := Real.log_nonneg (show (1:ℝ) ≤ 5 by norm_num)
  have h1 : 0 ≤ Real.log 5 + (1+K)*S := add_nonneg h0 (mul_nonneg (by positivity) hS.1)
  linarith [mul_nonneg h1 hp,mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ 1+K)]

/-- Equation (2.6) for v(p) = p, using Q for the increment. No a priori
assumption is made at R. The constants are uniform up to R. -/
theorem eq_2_6_nr (W : Exponents) (R B G M : ℝ) (hR : 0 ≤ R)
    (hB : 0 ≤ B) (hG : 0 ≤ G) (hM : 0 ≤ M) :
    ∃ C K U : ℝ, 0 < C ∧ 0 ≤ K ∧ 0 < U ∧
      ∀ S ∈ Icc 0 R, ∀ (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution), S < T →
      Revised.InitialData W f₀ → (∀ z, |f₀ z| ≤ B*taper W z) →
      (∀ z, ‖fderiv ℝ f₀ z‖ ≤ G) →
      LocalClassicalOpen W .nonrelativistic f₀ T f →
      ∀ Z : Characteristics .nonrelativistic T f₀ f, momentumIncrement Z S ≤ ENNReal.ofReal M →
      let D := fun t => size (Z.flow t)
      IntegrableOn (fieldSize f) (Icc 0 S) ∧ IntegrableOn (fun t => Real.log (D t)) (Icc 0 S) ∧
      ∀ t ∈ Icc 0 S,
        (1 ≤ D t ∧ D t ≤ U) ∧ (∀ z, ‖fderiv ℝ (f t) z‖ ≤ G*D t) ∧
        fieldSize f t ≤ K*(1+Real.log (D t)) ∧
        (Real.log (D t) ≤ Real.log 5 + ∫ r in (0:ℝ)..t, 1+fieldSize f r) ∧
        (Real.log 5+(∫ r in (0:ℝ)..t, 1+fieldSize f r) ≤
          C*(1+∫ r in (0:ℝ)..t, Real.log (D r))) ∧
        (∀ z, let L := fderiv ℝ (Z.flow t) z
              let H := fderiv ℝ (Z.flow t).symm (Z.flow t z)
              H.comp L = ContinuousLinearMap.id ℝ Phase ∧ L.comp H = ContinuousLinearMap.id ℝ Phase) := by
  obtain ⟨A,hA,ha⟩ := envelope W R B M hR hB hM
  obtain ⟨K,hK,hk⟩ := Page44.log_bound W R A G hR hA hG
  let U := Real.exp ((1+Real.log 5)*Real.exp (1*(1+K)*R)-1)
  have h0 := Real.log_pos (show (1:ℝ)<5 by norm_num)
  refine ⟨Real.log 5+(1+K)*R+K,K,U,by positivity,hK,Real.exp_pos _,?_⟩
  rintro S ⟨hS,hSR⟩ a T f hST h₀ hv hg hf Z hinc D
  have hs : S ∈ times T := ⟨hS,hST⟩
  have ht' (r : ℝ) (hr : r ∈ Icc 0 S) : r ∈ times T := ⟨hr.1,hr.2.trans_lt hST⟩
  have hsm (r : ℝ) (hr : r ∈ Icc 0 S) : smoothAt (Z.flow r) := by
    obtain ⟨h1,h2⟩ := OpenFlow.supplied_characteristics_smooth W _ a T f hf Z r (ht' r hr)
    exact ⟨h1.differentiable (by norm_num),h2.differentiable (by norm_num)⟩
  obtain ⟨hi,hn,_⟩ := field_profile hf hs
  have hgrad (r : ℝ) (hr : r ∈ Icc 0 S) :=
    transport_derivative hf Z (ht' r hr) (hsm r hr) h₀.1 G hG hg
  have hlog (r : ℝ) (hr : r ∈ Icc 0 S) :
      fieldSize f r ≤ K*(1+Real.log (D r)) := by
    have hc : ContDiff ℝ 1 (f r) :=
      hf.c1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ht' r hr)
    exact ciSup_le (hk f r _ ⟨hr.1,hr.2.trans hSR⟩ (both_bounds hf Z (ht' r hr)).1 hc
      (ha S ⟨hS,hSR⟩ a T f hST hv hf Z hinc r hr) (hgrad r hr)
      (hf.field_integrable r (ht' r hr)) (hf.field_differentiable r (ht' r hr)))
  have hu (r : ℝ) (hr : r ∈ Icc 0 S) :
      fieldSize f r ≤ K*(1+Real.log (5*Real.exp (1*J f r))) := by
    obtain ⟨hl,hg',_⟩ := both_bounds hf Z (ht' r hr)
    rw [one_mul]
    exact (hlog r hr).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (Real.log_le_log (zero_lt_one.trans_le hl) hg')) hK)
  have hub := integral_exp_endpoint_bound S 5 1 K hS (by norm_num) zero_le_one hK
    (fieldSize f) hi hn hu
  refine ⟨hi,log_integrable hf Z hs hsm,?_⟩
  intro t ht
  obtain ⟨h1,h2,_⟩ := both_bounds hf Z (ht' t ht)
  obtain ⟨h3,h4⟩ := close_log hf Z hs hsm K hK hlog t ht
  have h5 := hub t ht
  rw [one_mul] at h5
  refine ⟨⟨h1,h2.trans (h5.trans ?_)⟩,hgrad t ht,hlog t ht,h3,h4.trans ?_,
    smooth_inverse _ (hsm t ht)⟩
  · unfold U
    gcongr
  · have hp : 0 ≤ ∫ r in (0:ℝ)..t, Real.log (D r) := by
      apply intervalIntegral.integral_nonneg ht.1
      exact fun r hr => Real.log_nonneg
        (both_bounds hf Z (ht' r ⟨hr.1,hr.2.trans ht.2⟩)).1
    exact mul_le_mul_of_nonneg_right
      (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hSR (by positivity))) le_rfl)
      (add_nonneg zero_le_one hp)

#print axioms eq_2_6_nr

end ArXivV3.Details.Page44

end

/-! ## 7. The four bounds in (6.6) under a conditional bound on Q. -/

noncomputable section
open Set hiding unit
open MeasureTheory Filter HFM HFM.Evolution HFM.Evolution.Remaining
open scoped ENNReal Topology NNReal
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

namespace ArXivV3.Details.Page44
open HFM.Revised Growth

/-- Uniform form of (6.6), with outer horizon R. The bound is chosen before
the actual horizon S, initial datum, solution, and characteristic system. -/
theorem bounds (W : Exponents) (B D R M : ℝ)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hR : 0 ≤ R) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S ∈ Icc 0 R, ∀ a, Revised.InitialData W a →
      (∀ z, |a z| ≤ B * Revised.spatialWeight W z.1 * Revised.momentumWeight W z.2) →
      (∀ z, ‖fderiv ℝ a z‖ ≤ D) → ∀ T, S < T → ∀ u,
      LocalClassicalOpen W .nonrelativistic a T u →
      ∀ Z : Characteristics .nonrelativistic T a u, momentumIncrement Z S ≤ ENNReal.ofReal M →
      (∀ t ∈ Icc 0 S, ∀ z, |u t z| ≤ C * solutionWeight W .nonrelativistic t z ∧
        ‖fderiv ℝ (u t) z‖ ≤ C) ∧
      (∀ t ∈ Icc 0 S, ∀ x, ‖electricField u t x‖ ≤ C ∧ ‖spatialFieldDerivative u t x‖ ≤ C) := by
  obtain ⟨A,hA,hv⟩ := envelope W R B M hR hB hM
  obtain ⟨L,hL,hρ⟩ := Page44.density_and_potential W R A hR hA
  obtain ⟨_,K,U,_,hK,hU,hd⟩ := eq_2_6_nr W R B D M hR hB hD hM
  let G := K*(1+Real.log U)
  let C := max (max A (D*U)) (max L G)
  have h1 : A ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : D*U ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have h3 : L ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h4 : G ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,hA.trans h1,?_⟩
  intro S hS a ha hb hg T hT u hu Z hq
  have he (z : Phase) : |a z| ≤ B*taper W z := (hb z).trans_eq (mul_assoc _ _ _)
  have hw := hv S hS a T u hT he hu Z hq
  have hs := (hd S hS a T u hT ha he hg hu Z hq).2.2
  constructor
  · intro t ht z
    have h := hs t ht
    exact ⟨(hw t ht z).trans (mul_le_mul_of_nonneg_right h1 (positive_weight W t z)),
      (h.2.1 z).trans ((mul_le_mul_of_nonneg_left h.1.2 hD).trans h2)⟩
  intro t ht x
  have h := hs t ht
  have htime : t ∈ times T := ⟨ht.1,ht.2.trans_lt hT⟩
  have hc : Continuous (u t) := (hu.c1.comp_contDiff (contDiff_const.prodMk contDiff_id)
    (fun _ => htime)).continuous
  have hnorm := (hρ u t ⟨ht.1,ht.2.trans hS.2⟩ hc (hw t ht) (hu.field_integrable t htime) x).2
  refine ⟨(norm_integral_le_integral_norm _).trans (hnorm.trans h3),?_⟩
  apply ((field_profile hu ⟨hS.1,hT⟩).2.2 t ht x).trans
  exact h.2.2.1.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (Real.log_le_log (zero_lt_one.trans_le h.1.1) h.1.2)) hK).trans h4)

/-- Conditional version of (6.6). All constants precede the datum, solution
and characteristic family. -/
theorem conditional_bounds (W : Exponents) (B D S M : ℝ)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hS : 0 < S) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, Revised.InitialData W a →
      (∀ z, |a z| ≤ B * Revised.spatialWeight W z.1 * Revised.momentumWeight W z.2) →
      (∀ z, ‖fderiv ℝ a z‖ ≤ D) → ∀ T, S < T → ∀ u,
      LocalClassicalOpen W .nonrelativistic a T u →
      ∀ Z : Characteristics .nonrelativistic T a u, momentumIncrement Z S ≤ ENNReal.ofReal M →
      (∀ t ∈ Icc 0 S, ∀ z, |u t z| ≤ C * solutionWeight W .nonrelativistic t z ∧
        ‖fderiv ℝ (u t) z‖ ≤ C) ∧
      (∀ t ∈ Icc 0 S, ∀ x, ‖electricField u t x‖ ≤ C ∧ ‖spatialFieldDerivative u t x‖ ≤ C) := by
  obtain ⟨C,hC,h⟩ := bounds W B D S M hB hD hS.le hM
  exact ⟨C,hC,h S ⟨hS.le,le_rfl⟩⟩

/-- Equation (6.6) in its four-norm form. -/
theorem eq_6_6 (W : Exponents) (B D S M : ℝ)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hS : 0 < S) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ f₀, Revised.InitialData W f₀ →
      (∀ z, |f₀ z| ≤ B * Revised.spatialWeight W z.1 * Revised.momentumWeight W z.2) →
      (∀ z, ‖fderiv ℝ f₀ z‖ ≤ D) →
      ∀ T, S < T → ∀ u, LocalClassicalOpen W .nonrelativistic f₀ T u →
        ∀ Z : Characteristics .nonrelativistic T f₀ u, momentumIncrement Z S ≤ ENNReal.ofReal M →
        (⨆ t ∈ Set.Icc (0:ℝ) S,
          (⨆ z, ENNReal.ofReal (|u t z| / solutionWeight W .nonrelativistic t z)) +
          (⨆ z, ENNReal.ofReal ‖fderiv ℝ (u t) z‖) +
          (⨆ x, ENNReal.ofReal ‖electricField u t x‖) +
          (⨆ x, ENNReal.ofReal ‖spatialFieldDerivative u t x‖)) ≤ ENNReal.ofReal C := by
  obtain ⟨K,hK,h⟩ := conditional_bounds W B D S M hB hD hS hM
  refine ⟨K+K+K+K+1, by positivity, ?_⟩
  intro f₀ h₀ hv hd T hT u hu Z hq
  obtain ⟨hf,he⟩ := h f₀ h₀ hv hd T hT u hu Z hq
  apply le_trans _ (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
  rw [ENNReal.ofReal_add (by positivity) hK, ENNReal.ofReal_add (by positivity) hK,
    ENNReal.ofReal_add hK hK]
  refine iSup₂_le fun t ht => add_le_add (add_le_add (add_le_add (iSup_le fun z => ?_)
    (iSup_le fun z => ENNReal.ofReal_le_ofReal (hf t ht z).2))
    (iSup_le fun x => ENNReal.ofReal_le_ofReal (he t ht x).1))
    (iSup_le fun x => ENNReal.ofReal_le_ofReal (he t ht x).2)
  have hw : 0 < solutionWeight W .nonrelativistic t z := by
    simp only [solutionWeight, Revised.spatialWeight, Revised.momentumWeight, gamma, bracket]
    positivity
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hw).mpr (hf t ht z).1)


#print axioms bounds
#print axioms eq_6_6
end ArXivV3.Details.Page44

end

/-! ## 8. Matching first derivatives at the restart time and pasting the two slabs. -/

noncomputable section
open Set hiding unit
open MeasureTheory Filter HFM HFM.Evolution HFM.Evolution.Remaining
open scoped ENNReal Topology NNReal
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

namespace ArXivV3.Details.Page44
open HFM.Revised
open scoped ContDiff

/-- Continuity for a pasting across the restart time, including equality
at the junction. The left and right functions can be slab-restricted. -/
theorem join_cont {X V : Type*} [TopologicalSpace X] [TopologicalSpace V]
    {P Q : ℝ × X → V} (s : ℝ) (A : Set (ℝ × X))
    (h : ∀ x, P (s,x) = Q (s,x))
    (hp : ContinuousOn P (A ∩ {q | q.1 ≤ s}))
    (hq : ContinuousOn Q (A ∩ {q | s ≤ q.1})) :
    ContinuousOn (fun q => if q.1 ≤ s then P q else Q q) A := by
  apply ContinuousOn.if
  · rintro ⟨t,x⟩ ht
    have he : t = s := frontier_le_subset_eq continuous_fst continuous_const ht.2
    exact he.symm ▸ h x
  · rw [(isClosed_le continuous_fst continuous_const).closure_eq]
    exact hp
  · apply hq.mono
    exact inter_subset_inter_right A (closure_minimal
      (fun q hq => (lt_of_not_ge hq).le) (isClosed_le continuous_const continuous_fst))

def joined (s : ℝ) (F G : ℝ × Phase → ℝ) (q : ℝ × Phase) :=
  if q.1 ≤ s then F q else G q

theorem jet (s : ℝ) (F G : ℝ × Phase → ℝ)
    (hf : ∀ z, DifferentiableAt ℝ F (s,z))
    (hg : ∀ z, DifferentiableAt ℝ G (s,z))
    (hv : ∀ z, F (s,z) = G (s,z))
    (ht : ∀ z, deriv (fun r => F (r,z)) s = deriv (fun r => G (r,z)) s)
    (z : Phase) : fderiv ℝ F (s,z) = fderiv ℝ G (s,z) := by
  have he : (fun y => F (s,y)) = (fun y => G (s,y)) := funext hv
  have hx (J : ℝ × Phase → ℝ) (hJ : DifferentiableAt ℝ J (s,z)) (y : Phase) :
      fderiv ℝ J (s,z) (0,y) = fderiv ℝ (fun x => J (s,x)) z y := by
    have hh := hJ.hasFDerivAt.comp z (hasFDerivAt_prodMk_right s z)
    exact (congrArg (fun A : Phase →L[ℝ] ℝ => A y) hh.fderiv).symm
  have hu (J : ℝ × Phase → ℝ) (hJ : DifferentiableAt ℝ J (s,z)) :
      fderiv ℝ J (s,z) (1,0) = deriv (fun r => J (r,z)) s := by
    have hh := hJ.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s z))
    exact hh.deriv.symm
  apply ContinuousLinearMap.ext
  rintro ⟨r,y⟩
  have hde : (r,y) = r • ((1,0) : ℝ × Phase) + (0,y) := by simp
  rw [hde,map_add,map_add,map_smul,map_smul,hx F (hf z),hx G (hg z),he,
    hu F (hf z),hu G (hg z),ht]

theorem jet_join {s : ℝ} {F G : ℝ × Phase → ℝ}
    (hv : ∀ z, F (s,z) = G (s,z))
    (hd : ∀ z, fderiv ℝ F (s,z) = fderiv ℝ G (s,z))
    (q : ℝ × Phase) (hf : DifferentiableAt ℝ F q) (hg : DifferentiableAt ℝ G q) :
    HasFDerivAt (joined s F G)
      (if q.1 ≤ s then fderiv ℝ F q else fderiv ℝ G q) q := by
  rcases lt_trichotomy q.1 s with ha|ha|ha
  · rw [if_pos ha.le]
    apply hf.hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually_lt_const ha] with p hp
    exact if_pos hp.le
  · rcases q with ⟨t,x⟩
    change t = s at ha
    subst t
    rw [if_pos (le_refl s)]
    have hl : HasFDerivWithinAt (joined s F G) (fderiv ℝ F (s,x)) {p | p.1 ≤ s} (s,x) :=
      hf.hasFDerivAt.hasFDerivWithinAt.congr (fun p hp => if_pos hp) (if_pos le_rfl)
    have hr : HasFDerivWithinAt (joined s F G) (fderiv ℝ F (s,x)) {p | s ≤ p.1} (s,x) := by
      rw [hd x]
      apply hg.hasFDerivAt.hasFDerivWithinAt.congr
      · rintro ⟨u,y⟩ hu
        change s ≤ u at hu
        rcases hu.eq_or_lt with h|h
        · subst u
          exact (if_pos (le_refl s)).trans (hv y)
        · exact if_neg (not_le.mpr h)
      · exact (if_pos (le_refl s)).trans (hv x)
    exact (hl.union hr).hasFDerivAt (Eventually.of_forall fun p => le_total p.1 s)
  · rw [if_neg (not_le.mpr ha)]
    apply hg.hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually_const_lt ha] with p hp
    exact if_neg (not_le.mpr hp)

theorem joined_c1 {s T U : ℝ} {F G : ℝ × Phase → ℝ} (hs : 0 < s) (hsT : s < T)
    (hf : ContDiffOn ℝ 1 F {q | q.1 ∈ Ico 0 T}) (hg : ContDiff ℝ 1 G)
    (hv : ∀ z, F (s,z) = G (s,z))
    (hd : ∀ z, fderiv ℝ F (s,z) = fderiv ℝ G (s,z)) :
    ContDiffOn ℝ 1 (joined s F G) {q | q.1 ∈ Ico 0 U} := by
  let A := {q : ℝ × Phase | q.1 ∈ Ioo 0 T}
  have ho : IsOpen A := isOpen_Ioo.preimage continuous_fst
  have hc : ContDiffOn ℝ 1 F A := hf.mono (fun _ h => ⟨h.1.le,h.2⟩)
  have ha (q) (hq : q ∈ A) := jet_join hv hd q
    ((hc.contDiffAt (ho.mem_nhds hq)).differentiableAt one_ne_zero)
    (hg.differentiable one_ne_zero q)
  have hloc : ContDiffOn ℝ 1 (joined s F G) A := by
    rw [show (1 : ℕ∞ω) = 0+1 by rfl,contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨fun q hq => (ha q hq).differentiableAt.differentiableWithinAt,by simp,?_⟩
    apply contDiffOn_zero.mpr
    exact (join_cont s A hd
      ((hc.continuousOn_fderiv_of_isOpen ho le_rfl).mono inter_subset_left)
      ((hg.continuous_fderiv one_ne_zero).continuousOn)).congr fun q hq => (ha q hq).fderiv
  intro q hq
  rcases lt_trichotomy q.1 s with ha|ha|ha
  · have hqT : q.1 ∈ Ico 0 T := ⟨hq.1,ha.trans hsT⟩
    have he : joined s F G =ᶠ[𝓝 q] F := by
      filter_upwards [continuousAt_fst.eventually_lt_const ha] with p hp
      exact if_pos hp.le
    exact ((hf q hqT).mono_of_mem_nhdsWithin
      (show {r : ℝ × Phase | r.1 ∈ Ico 0 T} ∈ 𝓝[{r : ℝ × Phase | r.1 ∈ Ico 0 U}] q from by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (continuousAt_fst.eventually_lt_const hqT.2)] with r hr hrT
        exact ⟨hr.1,hrT⟩)).congr_of_eventuallyEq (he.filter_mono nhdsWithin_le_nhds) he.eq_of_nhds
  · exact (hloc.contDiffAt (ho.mem_nhds
      (show q.1 ∈ Ioo 0 T by rw [ha]; exact ⟨hs,hsT⟩))).contDiffWithinAt
  · apply ContDiffAt.contDiffWithinAt
    apply hg.contDiffAt.congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually_const_lt ha] with p hp
    exact if_neg (not_le.mpr hp)

end ArXivV3.Details.Page44

namespace ArXivV3.Details.Page44
open HFM.Revised

theorem join_slab {V : Type*} [TopologicalSpace V] (s U : ℝ)
    (P Q F : ℝ → Space → V)
    (h : P s = Q 0) (hp : ContinuousOn (fun q : ℝ × Space => P q.1 q.2) (slab s))
    (hq : ContinuousOn (fun q : ℝ × Space => Q q.1 q.2) (slab U))
    (hl : ∀ t, t ≤ s → F t = P t) (hr : ∀ t, s < t → F t = Q (t-s))
    (R : ℝ) (hR : R < s+U) :
    ContinuousOn (fun q : ℝ × Space => F q.1 q.2) (slab R) := by
  let G := fun q : ℝ × Space => (q.1-s,q.2)
  have hc : Continuous G := (continuous_fst.sub continuous_const).prodMk continuous_snd
  have hL : ContinuousOn (fun q : ℝ × Space => P q.1 q.2) (slab R ∩ {q | q.1 ≤ s}) := hp.mono
    (fun q h => ⟨h.1.1,h.2⟩)
  have hR' : ContinuousOn ((fun q : ℝ × Space => Q q.1 q.2) ∘ G) (slab R ∩ {q | s ≤ q.1}) :=
    hq.comp hc.continuousOn
      (fun q h => show q.1-s ∈ Icc 0 U from ⟨sub_nonneg.mpr h.2,by linarith [h.1.2]⟩)
  refine (join_cont s (slab R) ?_ hL hR').congr ?_
  · intro x
    simp only [Function.comp_def,G,sub_self,h]
  intro q _
  by_cases ht : q.1 ≤ s
  · exact (congrFun (hl q.1 ht) q.2).trans (if_pos ht).symm
  exact (congrFun (hr q.1 (lt_of_not_ge ht)) q.2).trans (if_neg ht).symm

/-- Paste a new solution with weight W_(a+t) at the absolute time a>0.
The value agrees there. So does the full first derivative, because the
tangential derivative agrees and the same autonomous PDE gives both time
derivatives. No unshifted estimate on the new initial data is used. -/
theorem paste (W : Exponents) (f₀ : Phase → ℝ) (T a U : ℝ) (f h : Distribution)
    (hf : LocalClassicalOpen W .nonrelativistic f₀ T f)
    (hh : ShiftedOn W a (f a) U h)
    (hh' : ContDiff ℝ 1 (fun q : ℝ × Phase => h q.1 q.2))
    (ha : 0 < a) (haT : a < T) (hu : 0 < U) :
    LocalClassicalOpen W .nonrelativistic f₀ (a+U)
      (fun t z => if t ≤ a then f t z else h (t-a) z) := by
  let F : Distribution := fun t z => if t ≤ a then f t z else h (t-a) z
  let L := fun q : ℝ × Phase => f q.1 q.2
  let R := fun q : ℝ × Phase => h (q.1-a) q.2
  have hR : ContDiff ℝ 1 R :=
    hh'.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
  have hL (z : Phase) : DifferentiableAt ℝ L (a,z) := by
    apply ContDiffAt.differentiableAt _ one_ne_zero
    exact hf.c1.contDiffAt (continuous_fst.continuousAt.preimage_mem_nhds (Ico_mem_nhds ha haT))
  have h0 : h 0 = f a := funext hh.initial
  have hi (z : Phase) : L (a,z) = R (a,z) := by simp [L,R,h0]
  have hE : electricField f a = electricField h 0 := by
    unfold electricField density
    rw [h0]
  have tshift (t : ℝ) (ht : a ≤ t) (z : Phase) :
      deriv (fun r => h (r-a) z) t = derivWithin (fun r => h r z) (Ici 0) (t-a) := by
    have hc : ContDiff ℝ 1 (fun r => h r z) := hh'.comp (contDiff_id.prodMk contDiff_const)
    have hd := (hc.differentiable one_ne_zero (t-a)).hasDerivAt
    have hcomp := hd.comp t ((hasDerivAt_id t).sub_const a)
    simpa [Function.comp_def] using hcomp.deriv.trans
      (by simpa using (hd.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici 0 (t-a) (sub_nonneg.mpr ht))).symm)
  have htime (z : Phase) :
      deriv (fun r => L (r,z)) a = deriv (fun r => R (r,z)) a := by
    have hd0 := (hL z).hasFDerivAt.comp_hasDerivAt a ((hasDerivAt_id a).prodMk (hasDerivAt_const a z))
    have hd : DifferentiableAt ℝ (fun t => f t z) a := hd0.differentiableAt
    change deriv (fun r => f r z) a = deriv (fun r => h (r-a) z) a
    rw [← hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 a ha.le),
      tshift a le_rfl,sub_self]
    have hp := hh.vlasov 0 ⟨le_rfl,hu.le⟩ z.1 z.2
    rw [← hE,h0] at hp
    exact (eq_neg_of_add_eq_zero_left (hf.vlasov a ⟨ha.le,haT⟩ z.1 z.2)).trans
      (eq_neg_of_add_eq_zero_left hp).symm
  have hd := jet a L R hL (fun z => hR.differentiable one_ne_zero (a,z)) hi htime
  have hjoin : ContDiffOn ℝ 1 (fun q : ℝ × Phase => F q.1 q.2) {q | q.1 ∈ Ico 0 (a+U)} :=
    joined_c1 ha haT hf.c1 hR hi hd
  have feq (t : ℝ) (ht : t ≤ a) : F t = f t := funext fun _ => if_pos ht
  have heq (t : ℝ) (ht : a < t) : F t = h (t-a) := funext fun _ => if_neg (not_le.mpr ht)
  have eold (t : ℝ) (ht : t ≤ a) : electricField F t = electricField f t := by
    unfold electricField density
    rw [feq t ht]
  have enew (t : ℝ) (ht : a < t) : electricField F t = electricField h (t-a) := by
    unfold electricField density
    rw [heq t ht]
  have hleft (t : ℝ) (ht : 0 ≤ t) (htc : t ≤ a) (z : Phase) :
      derivWithin (fun r => F r z) (Ici 0) t = derivWithin (fun r => f r z) (Ici 0) t := by
    rcases htc.eq_or_lt with rfl|hl
    · have hx := jet_join hi hd (t,z) (hL z) (hR.differentiable one_ne_zero _)
      rw [if_pos (le_refl t)] at hx
      have hv := (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
      have hy := hx.comp_hasDerivAt t hv
      have hw := (hL z).hasFDerivAt.comp_hasDerivAt t hv
      exact (hy.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)).trans
        (hw.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)).symm
    have he : (fun r => F r z) =ᶠ[𝓝 t] (fun r => f r z) := by
      filter_upwards [Iio_mem_nhds hl] with r hr
      exact congrFun (feq r (le_of_lt hr)) z
    exact (he.filter_mono nhdsWithin_le_nhds).derivWithin_eq (he.eq_of_nhds)
  have hright (t : ℝ) (ht : a < t) (z : Phase) :
      derivWithin (fun r => F r z) (Ici 0) t =
        derivWithin (fun r => h r z) (Ici 0) (t-a) := by
    have he : (fun r => F r z) =ᶠ[𝓝 t] (fun r => h (r-a) z) := by
      filter_upwards [Ioi_mem_nhds ht] with r hr
      exact congrFun (heq r hr) z
    have hc : ContDiff ℝ 1 (fun r => h (r-a) z) := hR.comp (contDiff_id.prodMk contDiff_const)
    exact ((he.filter_mono nhdsWithin_le_nhds).derivWithin_eq he.eq_of_nhds).trans
      (((hc.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici 0 t (ha.trans ht).le)).trans (tshift t ht.le z))
  have insideold (t : ℝ) (ht : 0 ≤ t) (htc : t ≤ a) : t ∈ Set.Ico 0 T := ⟨ht,htc.trans_lt haT⟩
  have insidenew (t : ℝ) (htc : a < t) (htu : t < a+U) : t-a ∈ Set.Icc 0 U := by
    constructor <;> linarith
  change LocalClassicalOpen W .nonrelativistic f₀ (a+U) F
  refine ⟨add_pos ha hu,hjoin,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht z
    by_cases htc : t ≤ a
    · rw [feq t htc]; exact hf.nonneg t (insideold t ht.1 htc) z
    · rw [heq t (lt_of_not_ge htc)]; exact hh.nonneg (t-a) (insidenew t (lt_of_not_ge htc) ht.2) z
  · intro z
    rw [feq 0 ha.le]
    exact hf.initial z
  · intro t ht x
    by_cases htc : t ≤ a
    · change Integrable (fun p => F t (x,p))
      rw [feq t htc]; exact hf.density_integrable t (insideold t ht.1 htc) x
    · change Integrable (fun p => F t (x,p))
      rw [heq t (lt_of_not_ge htc)]; exact hh.density_integrable (t-a) (insidenew t (lt_of_not_ge htc) ht.2) x
  · intro t ht x
    by_cases htc : t ≤ a
    · simpa only [density,feq t htc] using hf.field_integrable t (insideold t ht.1 htc) x
    · simpa only [density,heq t (lt_of_not_ge htc)] using hh.field_integrable (t-a) (insidenew t (lt_of_not_ge htc) ht.2) x
  · intro t ht
    by_cases htc : t ≤ a
    · rw [eold t htc]; exact hf.field_differentiable t (insideold t ht.1 htc)
    · rw [enew t (lt_of_not_ge htc)]; exact hh.field_differentiable (t-a) (insidenew t (lt_of_not_ge htc) ht.2)
  · intro t ht x p
    by_cases htc : t ≤ a
    · rw [hleft t ht.1 htc]
      simpa only [electricField,density,feq t htc] using hf.vlasov t (insideold t ht.1 htc) x p
    · have htc' := lt_of_not_ge htc
      rw [hright t htc']
      simpa only [electricField,density,heq t htc'] using hh.vlasov (t-a) (insidenew t htc' ht.2) x p
  · intro R hR
    obtain ⟨B,hB,hbf⟩ := hf.weighted_bound a ⟨ha.le,haT⟩
    have hm : max 0 (R-a) ∈ Set.Icc 0 U := ⟨le_max_left _ _, max_le hu.le (by linarith [hR.2])⟩
    obtain ⟨D,hD,hbh⟩ := hh.weighted_bound (max 0 (R-a)) hm
    refine ⟨max B D, le_trans hB (le_max_left _ _), ?_⟩
    intro t ht z
    have hw := positive_weight W t z
    by_cases htc : t ≤ a
    · rw [feq t htc]
      exact (hbf t ⟨ht.1,htc⟩ z).trans (mul_le_mul_of_nonneg_right (le_max_left B D) hw)
    · rw [heq t (lt_of_not_ge htc)]
      have hta : t-a ∈ Set.Icc 0 (max 0 (R-a)) := ⟨by linarith, (by linarith [ht.2] : t-a ≤ R-a).trans (le_max_right _ _)⟩
      have he := hbh (t-a) hta z
      rw [add_sub_cancel] at he
      exact he.trans (mul_le_mul_of_nonneg_right (le_max_right B D) hw)
  · intro R hR
    obtain ⟨B,hB,hbf⟩ := hf.derivative_bound a ⟨ha.le,haT⟩
    have hm : max 0 (R-a) ∈ Set.Icc 0 U := ⟨le_max_left _ _, max_le hu.le (by linarith [hR.2])⟩
    obtain ⟨D,hD,hbh⟩ := hh.derivative_bound (max 0 (R-a)) hm
    refine ⟨max B D, le_trans hB (le_max_left _ _), ?_⟩
    intro t ht z
    by_cases htc : t ≤ a
    · rw [feq t htc]; exact (hbf t ⟨ht.1,htc⟩ z).trans (le_max_left _ _)
    · rw [heq t (lt_of_not_ge htc)]
      exact (hbh (t-a) ⟨by linarith, (by linarith [ht.2] : t-a ≤ R-a).trans (le_max_right _ _)⟩ z).trans (le_max_right _ _)
  · intro R hR
    exact join_slab a U (electricField f) (electricField h) (electricField F) hE
      (hf.field_continuous a ⟨ha.le,haT⟩) (hh.field_continuous U ⟨hu.le,le_rfl⟩)
      eold enew R hR.2
  · intro R hR
    exact join_slab a U (spatialFieldDerivative f) (spatialFieldDerivative h)
      (spatialFieldDerivative F) (by unfold spatialFieldDerivative; rw [hE])
      (hf.field_derivative_continuous a ⟨ha.le,haT⟩) (hh.field_derivative_continuous U ⟨hu.le,le_rfl⟩)
      (fun t ht => by unfold spatialFieldDerivative; rw [eold t ht])
      (fun t ht => by unfold spatialFieldDerivative; rw [enew t ht]) R hR.2
  · intro R hR
    obtain ⟨B,hbf⟩ := hf.field_bounded a ⟨ha.le,haT⟩
    have hm : max 0 (R-a) ∈ Set.Icc 0 U := ⟨le_max_left _ _, max_le hu.le (by linarith [hR.2])⟩
    obtain ⟨D,hbh⟩ := hh.field_bounded (max 0 (R-a)) hm
    refine ⟨max B D,?_⟩
    intro t ht x
    by_cases htc : t ≤ a
    · have hb := hbf t ⟨ht.1,htc⟩ x
      change ‖electricField F t x‖ ≤ _ ∧ ‖fderiv ℝ (electricField F t) x‖ ≤ _
      rw [eold t htc]
      exact ⟨hb.1.trans (le_max_left _ _),hb.2.trans (le_max_left _ _)⟩
    · have hb := hbh (t-a) ⟨by linarith, (by linarith [ht.2] : t-a ≤ R-a).trans (le_max_right _ _)⟩ x
      change ‖electricField F t x‖ ≤ _ ∧ ‖fderiv ℝ (electricField F t) x‖ ≤ _
      rw [enew t (lt_of_not_ge htc)]
      exact ⟨hb.1.trans (le_max_right _ _),hb.2.trans (le_max_right _ _)⟩

#print axioms paste
end ArXivV3.Details.Page44

end

/-! ## 9. The continuation criterion and both global conclusions of Theorem 1.1. -/

noncomputable section
open Set hiding unit
open MeasureTheory Filter HFM HFM.Evolution HFM.Evolution.Remaining
open scoped ENNReal Topology NNReal
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

namespace HFM.Revised.V3Page44
open ArXivV3.Details.Page44 ArXivV3.Details.Regularization

/-- The datum enters the local horizon only through the indicated bounds. -/
theorem open_nonempty (W : Exponents) (a : Phase → ℝ) (ha : InitialData W a) :
    (openLifespans W .nonrelativistic a).Nonempty := by
  obtain ⟨B,hB,hv⟩ := ha.2.2.1
  obtain ⟨D,hD,hd⟩ := ha.2.2.2
  obtain ⟨δ,hδ,hh⟩ := local_time44 W B D 0 hB hD le_rfl
  have hI : Datum W 0 B D a := by
    refine ⟨ha.1,ha.2.1,?_,hd⟩
    intro z
    unfold weight
    rw [zero_smul,sub_zero]
    exact (hv z).trans_eq (mul_assoc _ _ _)
  obtain ⟨g,hg,_⟩ := hh 0 ⟨le_rfl,le_rfl⟩ a hI
  exact ⟨δ,g,closed_to_open W _ a δ hδ g (zero_iff.mp hg)⟩

/-- Local continuation follows directly from control of the given flow. -/
theorem extend (W : Exponents) (a : Phase → ℝ) (ha : InitialData W a) (T : ℝ)
    (u : Distribution) (hu : LocalClassicalOpen W .nonrelativistic a T u)
    (Z : Characteristics .nonrelativistic T a u) (M : ℝ) (hM : 0 ≤ M)
    (hq : ∀ t ∈ times T, momentumIncrement Z t ≤ ENNReal.ofReal M) :
    ∃ S : ℝ, T < S ∧ ∃ g : Distribution, LocalClassicalOpen W .nonrelativistic a S g ∧
      ∀ t ∈ times T, ∀ z, g t z = u t z := by
  obtain ⟨B,hB,hv⟩ := ha.2.2.1
  obtain ⟨D,hD,hd⟩ := ha.2.2.2
  obtain ⟨C,hC,h⟩ := bounds W B D T M hB hD hu.positive_time.le hM
  obtain ⟨δ,hδ,hδu⟩ := local_time44 W C C T hC hC hu.positive_time.le
  let s := max (T/2) (T-δ/2)
  have hs : 0 < s := lt_of_lt_of_le (half_pos hu.positive_time) (le_max_left _ _)
  have ht : s < T := max_lt (by linarith [hu.positive_time]) (by linarith)
  have hδt : T < s+δ := by unfold s; linarith [le_max_right (T/2) (T-δ/2)]
  have hst : s ∈ Icc 0 T := ⟨hs.le,ht.le⟩
  have hsg := (h s hst a ha hv hd T ht u hu Z (hq s ⟨hs.le,ht⟩)).1 s ⟨hs.le,le_rfl⟩
  have hi : Datum W s C C (u s) :=
    ⟨hu.c1.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun _ => show s ∈ Ico 0 T from ⟨hs.le,ht⟩),
      hu.nonneg s ⟨hs.le,ht⟩,fun z => (hsg z).1,fun z => (hsg z).2⟩
  obtain ⟨f,hf,hf'⟩ := hδu s hst (u s) hi
  have hp := paste W a T s δ u f hu hf hf' hs ht hδ
  refine ⟨s+δ,hδt,_,hp,fun t ht => ?_⟩
  exact local_open_unique W _ a ha _ T _ u hp hu t (by rw [min_eq_right hδt.le]; exact ht)

private theorem mono_Q {T f₀ f} (Z : Characteristics .nonrelativistic T f₀ f) :
    Monotone (momentumIncrement Z) := by
  intro s r h
  refine iSup_le fun z => iSup_le fun t => ?_
  exact le_iSup_of_le z (le_iSup_of_le (⟨t,t.2.1,t.2.2.trans h⟩ : Icc (0:ℝ) r) le_rfl)

/-- The blowup criterion follows by actual restart on a uniform interval. -/
theorem momentum_blowup (W : Exponents) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀) (hf : LocalClassicalOpen W .nonrelativistic f₀ T f)
    (hmax : Numbered.MaximalAt W .nonrelativistic f₀ T f)
    (Z : Characteristics .nonrelativistic T f₀ f) :
    Tendsto (momentumIncrement Z) (𝓝[<] T) (𝓝 ⊤) := by
  refine tendsto_order.mpr ⟨?_, fun b hb => (not_top_lt hb).elim⟩
  intro b hb
  have hu : ∃ t ∈ times T, b < momentumIncrement Z t := by
    by_contra! h
    apply hmax
    exact extend W f₀ h₀ T f hf Z b.toReal ENNReal.toReal_nonneg
      (fun t ht => by rw [ENNReal.ofReal_toReal hb.ne]; exact h t ht)
  obtain ⟨t,ht,hb'⟩ := hu
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.2)] with r hr
  exact hb'.trans_le (mono_Q Z (le_of_lt hr))

/-- Maximal-lifespan alternative of Proposition 6.2. -/
theorem proposition_6_2 (W : Exponents) (f₀ : Phase → ℝ) (h₀ : InitialData W f₀) :
    (∃ f : Distribution, GlobalClassical W .nonrelativistic f₀ f ∧
      ∀ T g, LocalClassicalOpen W .nonrelativistic f₀ T g →
        ∀ t ∈ times T, ∀ z, g t z = f t z) ∨
    (∃ T f, LocalClassicalOpen W .nonrelativistic f₀ T f ∧ Numbered.MaximalAt W .nonrelativistic f₀ T f ∧
      (∀ U g, LocalClassicalOpen W .nonrelativistic f₀ U g →
        ∀ t ∈ times U, ∀ z, g t z = f t z) ∧
      ∀ Z : Characteristics .nonrelativistic T f₀ f,
        Tendsto (momentumIncrement Z) (𝓝[<] T) (𝓝 ⊤)) := by
  have hne := open_nonempty W f₀ h₀
  by_cases hb : BddAbove (openLifespans W .nonrelativistic f₀)
  · right
    obtain ⟨f,hf,hu⟩ := finite_maximal_solution W .nonrelativistic f₀ h₀ hne hb
      (local_open_unique W .nonrelativistic f₀ h₀)
    have hm : Numbered.MaximalAt W .nonrelativistic f₀ (sSup (openLifespans W .nonrelativistic f₀)) f := by
      rintro ⟨U,hU,g,hg,_⟩
      exact hU.not_ge (le_csSup hb ⟨g,hg⟩)
    exact ⟨_,f,hf,hm,fun U g hg t ht z => (hu U ⟨g,hg⟩ g hg t ht z).symm,
      momentum_blowup W f₀ _ f h₀ hf hm⟩
  · left
    obtain ⟨f,hf,_⟩ := global_of_open_solutions W .nonrelativistic f₀ h₀
      (fun S _ => by
        obtain ⟨U,hU,hSU⟩ := not_bddAbove_iff.mp hb S
        exact ⟨U,hSU,hU⟩)
    exact ⟨f,hf,fun T g hg => same_open_unique W _ f₀ T f g (global_open_restrict hf T hg.positive_time) hg⟩

end HFM.Revised.V3Page44

namespace HFM.Revised.V3Page44
open ArXivV3.Details.Page44
/- Reuse the original finite-mass estimate on a single spatial cutoff.
Both the local continuation theorem and the uniform bounds for the limit
below come from the mollified local construction and the NR estimate above. -/
/-- Finite mass is used only for an individual approximation. -/
theorem finite_mass_global (W : Exponents) (a : Phase → ℝ) (ha : InitialData W a)
    (hm : (∫⁻ z : Phase, ENNReal.ofReal (a z)) < ⊤) :
    ∃ u, GlobalClassical W .nonrelativistic a u := by
  rcases V3Page44.proposition_6_2 W a ha with ⟨u,hu,_⟩ | ⟨T,u,hu,hmax,_⟩
  · exact ⟨u,hu⟩
  · obtain ⟨Z,_⟩ := OpenFlow.classical_characteristics W _ a T u hu
    obtain ⟨L,hL,hq⟩ := V3Chain.bounded_Q_of_finite_mass W a ha hm T u hu Z
    exact (hmax (V3Page44.extend W a ha T u hu Z L hL hq)).elim

theorem conditional_6_32 (W : Exponents) (χ : Cutoff) (a : Phase → ℝ) (ha : InitialData W a)
    (R : ℝ) (hR : 0 < R) (r : ℕ → ℝ) (hr : ∀ n, 1 ≤ r n)
    (f : ℕ → Distribution)
    (hf : ∀ n, GlobalClassical W .nonrelativistic (truncatedData χ a (r n)) (f n))
    (hq : V3Chain.QBound R (fun n => truncatedData χ a (r n)) f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (∀ t ∈ Icc 0 R, ∀ z, |f n t z| ≤ C * solutionWeight W .nonrelativistic t z ∧
        ‖fderiv ℝ (f n t) z‖ ≤ C) ∧
      (∀ t ∈ Icc 0 R, ∀ x, ‖electricField (f n) t x‖ ≤ C ∧
        ‖spatialFieldDerivative (f n) t x‖ ≤ C) := by
  obtain ⟨B,D,hB,hD,hbd⟩ := V3Single.cutoff_data_bounds W χ a ha
  obtain ⟨M,hM,hq'⟩ := hq
  obtain ⟨C,hC,h⟩ := ArXivV3.Details.Page44.conditional_bounds W B D R M hB hD hR hM
  refine ⟨C,hC,?_⟩
  intro n
  obtain ⟨Z,hZ⟩ := hq' n
  exact h _ (spatial_cutoff_initial W χ a ha (r n) (hr n))
    (hbd _ (hr n)).1 (hbd _ (hr n)).2 (R+1) (by linarith) (f n)
    (global_open_restrict (hf n) (R+1) (by linarith)) Z hZ

/-- Condition (6.31) implies the stated compactness, field and derivative
convergence and representation for the same single-cutoff sequence. -/
theorem lemma_6_6 (W : Exponents) (χ : Cutoff) (a : Phase → ℝ) (ha : InitialData W a)
    (R : ℝ) (hR : 0 < R) (r : ℕ → ℝ) (hr : ∀ n, 1 ≤ r n)
    (hrTop : Tendsto r atTop atTop) (f : ℕ → Distribution)
    (hf : ∀ n, GlobalClassical W .nonrelativistic (truncatedData χ a (r n)) (f n))
    (hq : V3Chain.QBound R (fun n => truncatedData χ a (r n)) f) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Distribution,
      LocalClassicalOn W .nonrelativistic a R g ∧
      V3Single.Limits R (fun n => truncatedData χ a (r (φ n))) (fun n => f (φ n)) a g := by
  obtain ⟨C,hC,hc⟩ := conditional_6_32 W χ a ha R hR r hr f hf hq
  obtain ⟨φ,hφ,g,hg,limits,_⟩ := V3Single.compact_limit W a ha R hR
    (fun n => truncatedData χ a (r n)) (V3Single.spatial_agreement χ a r hr hrTop)
    f hf C hC (fun n t ht z => ((hc n).1 t ht z).1)
    (fun n t ht z => ((hc n).1 t ht z).2) (fun n => (hc n).2)
  exact ⟨φ,hφ,g,hg,limits⟩

theorem approximants (W : Exponents) (χ : Cutoff) (a : Phase → ℝ) (ha : InitialData W a)
    (R : ℝ) (hR : 0 < R) (r : ℕ → ℝ) (hr : ∀ n, 1 ≤ r n) :
    ∃ f : ℕ → Distribution,
      (∀ n, GlobalClassical W .nonrelativistic (truncatedData χ a (r n)) (f n)) ∧
      V3Chain.QBound R (fun n => truncatedData χ a (r n)) f := by
  obtain ⟨B,hB,hv⟩ := ha.2.2.1
  obtain ⟨C,hC,h⟩ := V3Local.Submission.eq_6_31 W χ B R hB hR
  choose f hf using fun n => finite_mass_global W _
    (spatial_cutoff_initial W χ a ha (r n) (hr n)) (V3Chain.spatial_finite_mass W χ a ha (r n) (hr n))
  refine ⟨f,hf,C,hC.le,?_⟩
  intro n
  obtain ⟨Z,_⟩ := OpenFlow.classical_characteristics W _ _ (R+1) (f n)
    (global_open_restrict (hf n) _ (by linarith))
  exact ⟨Z,h a ha hv _ (hr n) _ (by linarith : R < R+1) (f n)
    (global_open_restrict (hf n) _ (by linarith)) Z⟩

/-- On each finite horizon, the solution is a subsequential limit of
solutions with the actual single spatial cutoff χ(|x|/(n+1)). -/
theorem spatial_limit (W : Exponents) (χ : Cutoff) (a : Phase → ℝ) (ha : InitialData W a)
    (R : ℝ) (hR : 0 < R) :
    ∃ f : ℕ → Distribution,
      (∀ n : ℕ, GlobalClassical W .nonrelativistic (truncatedData χ a ((n:ℝ)+1)) (f n)) ∧
      V3Chain.QBound R (fun n => truncatedData χ a ((n:ℝ)+1)) f ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Distribution,
        LocalClassicalOn W .nonrelativistic a R g ∧
        V3Single.Limits R (fun n => truncatedData χ a ((φ n:ℝ)+1)) (fun n => f (φ n)) a g := by
  have hN (n : ℕ) : 1 ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have htop : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  obtain ⟨f,hf,hq⟩ := approximants W χ a ha R hR _ hN
  exact ⟨f,hf,hq,V3Page44.lemma_6_6 W χ a ha R hR _ hN htop f hf hq⟩

/-- The complete nonrelativistic conclusion through the spatial sequence. -/
theorem nr_global (W : Exponents) (a : Phase → ℝ) (ha : InitialData W a) :
    ∃ f : Distribution, GlobalClassical W .nonrelativistic a f ∧
      ∀ g : Distribution, GlobalClassical W .nonrelativistic a g →
        ∀ t, 0 ≤ t → ∀ z, g t z = f t z := by
  obtain ⟨χ⟩ := MainChain.cutoff_exists
  apply global_of_open_solutions W .nonrelativistic a ha
  intro S hS
  obtain ⟨_,_,_,_,_,g,hg,_⟩ := spatial_limit W χ a ha (S+1) (by linarith)
  exact ⟨S+1,by linarith,g,closed_to_open W _ a _ (by linarith) g hg⟩


theorem both : GlobalWellPosedness := by
  intro W d a ha
  cases d with
  | relativistic => exact ArXivV3.Details.Regularization.rvp_global W a ha
  | nonrelativistic => exact nr_global W a ha

/-- This targets the independent formulation in V3.Statement. -/
theorem paper : ArXivV3.Paper.BothSystems :=
  ArXivV3.Paper.statement_iff.mpr both


#print axioms extend
#print axioms proposition_6_2
#print axioms lemma_6_6
#print axioms nr_global
end HFM.Revised.V3Page44

namespace ArXivV3.Paper

/-- The exact same Theorem 1.1 signature as in Theorem11.lean. This proof
uses the mollified construction for both dynamics. -/
theorem theorem_1_1_both_mollified :
    ∀ a b : ℝ, 1 < a → 3 < b → ∀ u : Z → ℝ, Data a b u →
      ∀ rel : Bool, ∃! f : ℝ≥0 → Z → ℝ, ∀ T : ℝ, 0 < T → Slab a b rel u T (futureValues f) :=
  future_iff.mpr HFM.Revised.V3Page44.paper

#print axioms theorem_1_1_both_mollified
end ArXivV3.Paper

end
