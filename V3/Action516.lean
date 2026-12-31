import V3.ActionDerivative
import HFM.Framework.Estimates

/-!
# The four terms of (5.16), p. 41 of arXiv:2611.01004v3

We use the original middle population and action. Its local momentum
support and the slab field bound give an integrable majorant. We also
record integrability of each of the three scalar integrals and of B.
-/
noncomputable section
open MeasureTheory Set Filter HFM HFM.Evolution HFM.Evolution.Remaining
open scoped ENNReal Topology
namespace ArXivV3.Action
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000

variable {T : ℝ} {f₀ : Phase → ℝ} {f : Distribution} {W : Revised.Exponents}

theorem middle_band (h₀ : Revised.InitialData W f₀)
    (hf : Revised.LocalClassicalOpen W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (S P : ℝ) (hS : S ∈ times T) (hP : 0 ≤ P) :
    Nonempty (Band Z (middlePopulation Z P) S) := by
  obtain ⟨B,hB,hb⟩ := h₀.2.2.1
  obtain ⟨C,hc⟩ := hf.field_bounded S hS
  have hC := (norm_nonneg _).trans (hc 0 ⟨le_rfl,hS.1⟩ 0).1
  let L := selectedLabels Z ∩ {z | ENNReal.ofReal (P^(1/4 : ℝ)) < maximalEnergy Z z}
    ∩ {z | gamma z.2 ≤ P}
  have hL : MeasurableSet L :=
    (Complete54.tail_set_measurable Z _).inter
      (measurableSet_le (gamma_cont.measurable.comp measurable_snd) measurable_const)
  have h1 (x : Space) : 1 ≤ bracket x := by
    unfold bracket
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg ‖x‖]
  have hbound (z : Phase) : |f₀ z| ≤ B := by
    have hx : Revised.spatialWeight W z.1 ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (h1 _) (by linarith [W.a_gt])
    have hp : Revised.momentumWeight W z.2 ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (h1 _) (by linarith [W.b_gt])
    exact (hb z).trans ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hB hx)
      (Real.rpow_nonneg (gamma_nonneg _) _)).trans (mul_le_of_le_one_right hB hp))
  have htT (r : ℝ) (hr : r ∈ Icc 0 S) : r ∈ times T := ⟨hr.1,hr.2.trans_lt hS.2⟩
  refine ⟨⟨P+C*S,B,C,add_nonneg hP (mul_nonneg hC hS.1),hB,hC,hS,?_,?_,?_,?_,?_,?_⟩⟩
  · intro t _
    exact (h₀.1.continuous.measurable.indicator hL).comp (Z.flow t).symm.measurable
  · intro t ht
    exact (hf.field_differentiable t (htT t ht)).continuous
  · exact fun t ht x => (hc t ht x).1
  · intro t _ y
    change |L.indicator f₀ ((Z.flow t).symm y)| ≤ B
    by_cases h : (Z.flow t).symm y ∈ L
    · rw [indicator_of_mem h]; exact hbound _
    · rw [indicator_of_notMem h,abs_zero]; exact hB
  · intro t ht y hne
    let q := (Z.flow t).symm y
    have hq : q ∈ L := by
      by_contra hn
      exact hne (indicator_of_notMem hn _)
    have hp (r : ℝ) (hr : r ∈ Icc 0 S) :=
      (Z.momentum r (htT r hr) q).mono (fun _ (h : _ ∈ Icc (0:ℝ) S) => h.1)
    have hv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hp
      (fun r hr => (hc r hr _).1) (convex_Icc 0 S) (left_mem_Icc.mpr hS.1) ht
    have hdiff : ‖y.2-q.2‖ ≤ C*t := by
      simpa only [q,Z.initial,MeasurableEquiv.apply_symm_apply,sub_zero,Real.norm_eq_abs,
        abs_of_nonneg ht.1] using hv
    have hγ : gamma q.2 ≤ P := hq.2
    linarith [(abs_le.mp ((gamma_lip y.2 q.2).trans hdiff)).2, mul_le_mul_of_nonneg_left ht.2 hC]
  · intro r _ t _ y
    simp only [middlePopulation,population,MeasurableEquiv.symm_apply_apply]

def bI (χ : Cutoff) (g : Distribution) (t : ℝ) (x : Space) (q : Phase) : Space :=
  (gamma q.2*g t q) • gradDistance χ (q.1-x)

def rI (χ : Cutoff) (g f : Distribution) (t : ℝ) (x : Space) (q : Phase) : ℝ :=
  g t q * inner ℝ (gradDistance χ (q.1-x)) (electricField f t q.1)

def jI (χ : Cutoff) (g f : Distribution) (t : ℝ) (x u : Space) (q : Phase) : ℝ :=
  inner ℝ u (gradDistance χ (q.1-x)) * (g t q * inner ℝ (v q.2) (electricField f t q.1))

def kI (χ : Cutoff) (g : Distribution) (t : ℝ) (x u : Space) (q : Phase) : ℝ :=
  gamma q.2 * g t q * contract (outer (v q.2-u) (v q.2-u)) (hessDistance χ (x-q.1))

def rhoSource (χ : Cutoff) (g f : Distribution) (t : ℝ) (x y : Space) : ℝ :=
  density g t y * inner ℝ (gradDistance χ (y-x)) (electricField f t y)

def jSource (χ : Cutoff) (g f : Distribution) (t : ℝ) (x u y : Space) : ℝ :=
  inner ℝ u (gradDistance χ (y-x)) * inner ℝ (current g t y) (electricField f t y)

variable (χ : Cutoff) (g : Distribution)

theorem split (t : ℝ) (x u w : Space) (q : Phase) (hq : q.1 ≠ x) :
    dInt χ g f t x u w q = kI χ g t x u q - inner ℝ w (bI χ g t x q) +
      rI χ g f t x q - jI χ g f t x u q := by
  have he : hessDistance χ (x-q.1) =
      fun i j => (fderiv ℝ (gradDistance χ) (q.1-x) (basis j)) i := by
    unfold hessDistance
    rw [← neg_sub q.1 x,even_derivative χ _ (sub_ne_zero.mpr hq)]
  unfold dInt kI bI rI jI coeff v
  rw [he,tensor_apply,Complete54.momentum_velocity_identity]
  simp only [inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm (electricField f t q.1) (gradDistance χ (q.1-x))]
  ring

variable {Z : Characteristics .relativistic T f₀ f} {S : ℝ} (H : Band Z g S)
    (t : ℝ) (ht : t ∈ Icc 0 S)

private theorem bounded_on_compact {Y E : Type*} [TopologicalSpace Y]
    [MeasureSpace Y] [BorelSpace Y] [T2Space Y]
    [IsFiniteMeasureOnCompacts (volume : Measure Y)] [NormedAddCommGroup E]
    {K : Set Y} (hk : IsCompact K) {F : Y → E} (hm : AEStronglyMeasurable F volume)
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ q, F q ≠ 0 → q ∈ K ∧ ‖F q‖ ≤ B) :
    Integrable F := by
  have hi : Integrable (K.indicator (fun _ => B)) :=
    (integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hk.measure_lt_top.ne)
  apply hi.mono' hm
  filter_upwards with q
  by_cases he : F q = 0
  · rw [he,norm_zero]; exact indicator_nonneg (fun _ _ => hb) _
  rw [indicator_of_mem (h q he).1]; exact (h q he).2

include H ht

private theorem local_integrable {E : Type*} [NormedAddCommGroup E]
    (x : Space) (F : Phase → E) (hm : AEStronglyMeasurable F volume)
    {B : ℝ} (hb : 0 ≤ B)
    (hz : ∀ q, (g t q = 0 ∨ gradDistance χ (q.1-x) = 0) → F q = 0)
    (h : ∀ q : Phase, gamma q.2 ≤ H.A → ‖F q‖ ≤ B) :
    Integrable F := by
  apply bounded_on_compact ((isCompact_closedBall x 8).prod (isCompact_closedBall (0:Space) H.A)) hm hb
  intro q hq
  have hg := H.energy t ht q (fun he => hq (hz q (.inl he)))
  refine ⟨⟨?_,?_⟩,h q hg⟩
  · rw [Metric.mem_closedBall,dist_eq_norm]
    exact le_of_not_gt (fun ha => hq (hz q (.inr (radial_gradient_support χ _ ha.le))))
  · rw [Metric.mem_closedBall,dist_zero_right]
    exact (norm_le_gamma q.2).trans hg

private theorem fiber_integrable {E : Type*} [NormedAddCommGroup E]
    (y : Space) (F : Space → E) (hm : AEStronglyMeasurable F volume)
    {B : ℝ} (hb : 0 ≤ B)
    (hz : ∀ p, g t (y,p) = 0 → F p = 0)
    (h : ∀ p : Space, gamma p ≤ H.A → ‖F p‖ ≤ B) :
    Integrable F := by
  apply bounded_on_compact (isCompact_closedBall (0:Space) H.A) hm hb
  intro p hp
  have hg := H.energy t ht (y,p) (fun he => hp (hz p he))
  refine ⟨?_,h p hg⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (norm_le_gamma p).trans hg

private theorem phase_integrable (x u : Space) (hu : ‖u‖ ≤ 1) :
    Integrable (aInt χ g t x u) ∧ Integrable (bI χ g t x) ∧
    Integrable (rI χ g f t x) ∧ Integrable (jI χ g f t x u) := by
  have ha := H.hA
  have hb := H.hB
  have hc := H.hC
  have hm := H.measurable t ht
  have hv := v_cont.measurable.comp (show Measurable (fun q : Phase => q.2) from measurable_snd)
  have hE := (H.E t ht).measurable.comp (show Measurable (fun q : Phase => q.1) from measurable_fst)
  have hG : Measurable (fun q : Phase => gradDistance χ (q.1-x)) :=
    (radial_gradient_measurable χ).comp (measurable_fst.sub measurable_const)
  have hγ := gamma_cont.measurable.comp (show Measurable (fun q : Phase => q.2) from measurable_snd)
  have hV (a b : Space) (h : ‖a‖ ≤ 1) : |inner ℝ a b| ≤ ‖b‖ :=
    (abs_real_inner_le_norm a b).trans (mul_le_of_le_one_left (norm_nonneg _) h)
  have hM {F G : Phase → Space} (h : Measurable F)
      (k : Measurable G) : Measurable (fun a => inner ℝ (F a) (G a)) :=
    (continuous_fst.inner continuous_snd).measurable.comp (h.prodMk k)
  refine ⟨?_,?_,?_,?_⟩
  · apply local_integrable χ g H t ht x (aInt χ g t x u) (aMeas χ g t x u hm).aestronglyMeasurable
      (B := H.B*(2*H.A)) (by positivity)
    · intro q h; rcases h with h|h <;> simp [aInt,h]
    intro q h
    rw [aInt,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (H.bounded t ht q)
      ((abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (radial_gradient_norm χ _)).trans ((coeff_le q.2 u hu).trans (by gcongr))))
      (abs_nonneg _) hb
  · apply local_integrable χ g H t ht x (bI χ g t x) (((hγ.mul hm).smul hG).aestronglyMeasurable)
      (B := H.A*H.B) (by positivity)
    · intro q h; rcases h with h|h <;> simp [bI,h]
    intro q h
    change ‖(gamma q.2 * g t q) • gradDistance χ (q.1-x)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (gamma_nonneg _)]
    exact (mul_le_of_le_one_right (mul_nonneg (gamma_nonneg q.2) (abs_nonneg (g t q))) (radial_gradient_norm χ _)).trans
      (mul_le_mul h (H.bounded t ht q) (abs_nonneg _) ha)
  · apply local_integrable χ g H t ht x (rI χ g f t x) (hm.mul (hM hG hE)).aestronglyMeasurable
      (B := H.B*H.C) (by positivity)
    · intro q h; rcases h with h|h <;> simp [rI,h]
    intro q _
    change ‖g t q * inner ℝ (gradDistance χ (q.1-x)) (electricField f t q.1)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (H.bounded t ht q)
      ((hV _ _ (radial_gradient_norm χ _)).trans (H.field t ht _)) (abs_nonneg _) hb
  · apply local_integrable χ g H t ht x (jI χ g f t x u)
      (((hM (F := fun _ => u) measurable_const hG).mul (hm.mul (hM hv hE))).aestronglyMeasurable)
      (B := H.B*H.C) (by positivity)
    · intro q h; rcases h with h|h <;> simp [jI,h]
    intro q _
    change ‖inner ℝ u (gradDistance χ (q.1-x)) *
      (g t q * inner ℝ (v q.2) (electricField f t q.1))‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_mul]
    exact (mul_le_of_le_one_left (by positivity)
      ((hV _ _ hu).trans (radial_gradient_norm χ _))).trans
       (mul_le_mul (H.bounded t ht q) ((hV _ _ (v_bound q.2)).trans (H.field t ht _))
         (abs_nonneg _) hb)

private theorem momentum_slices (y : Space) :
    Integrable (fun p : Space => g t (y,p) • p) ∧
    Integrable (fun p : Space => gamma p * g t (y,p)) ∧
    Integrable (fun p : Space => g t (y,p) • v p) := by
  have ha := H.hA
  have hb := H.hB
  have hm : Measurable (fun p : Space => g t (y,p)) :=
    (H.measurable t ht).comp (measurable_const.prodMk measurable_id)
  refine ⟨?_,?_,?_⟩
  · apply fiber_integrable g H t ht y _ (hm.smul measurable_id).aestronglyMeasurable
      (B := H.B*H.A) (by positivity)
    · intro p hp; simp [hp]
    intro p hp
    change ‖g t (y,p) • p‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (H.bounded t ht _) ((norm_le_gamma p).trans hp) (norm_nonneg _) hb
  · apply fiber_integrable g H t ht y _ (gamma_cont.measurable.mul hm).aestronglyMeasurable
      (B := H.A*H.B) (by positivity)
    · intro p hp; simp [hp]
    intro p hp
    change ‖gamma p * g t (y,p)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (gamma_nonneg p)]
    exact mul_le_mul hp (H.bounded t ht _) (abs_nonneg _) ha
  · apply fiber_integrable g H t ht y _ (hm.smul v_cont.measurable).aestronglyMeasurable
      (B := H.B) hb
    · intro p hp; simp [hp]
    intro p _
    change ‖g t (y,p) • v p‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (v_bound p)).trans (H.bounded t ht _)

private theorem a_fiber (x u y : Space) :
    (∫ p : Space, aInt χ g t x u (y,p)) =
      inner ℝ (momentum g t y - (∫ p : Space, gamma p*g t (y,p)) • u)
        (gradDistance χ (y-x)) := by
  obtain ⟨hp,hγ,_⟩ := momentum_slices g H t ht y
  have h : Integrable (fun p : Space => g t (y,p) • p - (gamma p * g t (y,p)) • u) :=
    hp.sub (hγ.smul_const u)
  rw [real_inner_comm,momentum,← integral_smul_const,← integral_sub hp (hγ.smul_const u),
    ← integral_inner h]
  apply integral_congr_ae
  filter_upwards with p
  simp only [aInt,coeff,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm (gradDistance χ (y-x)) p,
    real_inner_comm (gradDistance χ (y-x)) u]
  ring

private theorem j_fiber (x u y : Space) :
    (∫ p : Space, jI χ g f t x u (y,p)) = jSource χ g f t x u y := by
  have hv := (momentum_slices g H t ht y).2.2
  unfold jSource
  change _ = _ * inner ℝ (∫ p : Space, g t (y,p) • v p) (electricField f t y)
  rw [real_inner_comm (electricField f t y) _,← integral_inner hv,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [jI,real_inner_smul_right,real_inner_comm (electricField f t y) (v p)]

private theorem a_formula (x u : Space) (hu : ‖u‖ ≤ 1) :
    (∫ q, aInt χ g t x u q) = Complete54.kineticA χ g t x u := by
  exact (integral_prod _ (phase_integrable χ g H t ht x u hu).1).trans
    (integral_congr_ae (Eventually.of_forall (a_fiber χ g H t ht x u)))

omit H ht in
private theorem r_fiber (x y : Space) :
    (∫ p : Space, rI χ g f t x (y,p)) = rhoSource χ g f t x y := by
  exact integral_mul_const (inner ℝ (gradDistance χ (y-x)) (electricField f t y))
    (fun p : Space => g t (y,p))

omit H ht in
private theorem b_fiber (x y : Space) :
    (∫ p : Space, bI χ g t x (y,p)) =
      (∫ p : Space, gamma p*g t (y,p)) • gradDistance χ (y-x) := by
  exact integral_smul_const (fun p : Space => gamma p * g t (y,p)) (gradDistance χ (y-x))

private theorem d_formula (x u w : Space) (hu : ‖u‖ ≤ 1)
    (hd : Integrable (dInt χ g f t x u w)) :
    Integrable (kI χ g t x u) ∧
    Integrable (fun y : Space => (∫ p : Space, gamma p*g t (y,p)) • gradDistance χ (y-x)) ∧
    Integrable (rhoSource χ g f t x) ∧ Integrable (jSource χ g f t x u) ∧
    (∫ q, dInt χ g f t x u w q) =
      kineticActionTerm χ g t x u - inner ℝ w (Complete54.kineticB χ g t x) +
      (∫ y, rhoSource χ g f t x y) - (∫ y, jSource χ g f t x u y) := by
  obtain ⟨_,hb,hr,hj⟩ := phase_integrable χ g H t ht x u hu
  have hb' : Integrable (fun q => inner ℝ w (bI χ g t x q)) := hb.const_inner w
  have hae : ∀ᵐ q : Phase, q.1 ≠ x :=
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Space))
      (ν := (volume : Measure Space))).ae (Measure.ae_ne _ _)
  have hk : Integrable (kI χ g t x u) := by
    apply (((hd.add hb').sub hr).add hj).congr
    filter_upwards [hae] with q hq
    simp only [Pi.add_apply,Pi.sub_apply,split χ g t x u w q hq]
    ring
  have heB : (fun y : Space => ∫ p : Space, bI χ g t x (y,p)) =
      fun y : Space => (∫ p : Space, gamma p*g t (y,p)) • gradDistance χ (y-x) :=
    funext (b_fiber χ g t x)
  have heR : (fun y : Space => ∫ p : Space, rI χ g f t x (y,p)) = rhoSource χ g f t x :=
    funext (r_fiber χ g (f := f) t x)
  have heJ : (fun y : Space => ∫ p : Space, jI χ g f t x u (y,p)) = jSource χ g f t x u :=
    funext (j_fiber χ g H t ht x u)
  refine ⟨hk,by rw [← heB]; exact hb.integral_prod_left,
    by rw [← heR]; exact hr.integral_prod_left, by rw [← heJ]; exact hj.integral_prod_left,?_⟩
  have he : (∫ q, dInt χ g f t x u w q) =
      ∫ q, kI χ g t x u q - inner ℝ w (bI χ g t x q) +
        rI χ g f t x q - jI χ g f t x u q :=
    integral_congr_ae (hae.mono fun q hq => split χ g t x u w q hq)
  have h1 : Integrable (fun q => kI χ g t x u q - inner ℝ w (bI χ g t x q)) :=
    hk.sub hb'
  have h2 : Integrable (fun q => kI χ g t x u q - inner ℝ w (bI χ g t x q) +
      rI χ g f t x q) := h1.add hr
  have heB' : (∫ q, bI χ g t x q) = Complete54.kineticB χ g t x :=
    (integral_prod _ hb).trans (congrArg (fun F : Space → Space => ∫ y, F y) heB)
  have heR' : (∫ q, rI χ g f t x q) = (∫ y, rhoSource χ g f t x y) :=
    (integral_prod _ hr).trans (congrArg (fun F : Space → ℝ => ∫ y, F y) heR)
  have heJ' : (∫ q, jI χ g f t x u q) = (∫ y, jSource χ g f t x u y) :=
    (integral_prod _ hj).trans (congrArg (fun F : Space → ℝ => ∫ y, F y) heJ)
  rw [he,integral_sub h2 hj,integral_add h1 hr,integral_sub hk hb',
    integral_inner hb w,heB',heR',heJ']
  rfl

omit H ht

/-- All integrands in (5.16) and in the definition of A are integrable.
This rules out a spurious identity of default integral values. -/
structure IdentityAt (χ : Cutoff) (Z : Characteristics .relativistic T f₀ f)
    (g : Distribution) (z : Phase) (t : ℝ) : Prop where
  A : Integrable (fun y : Space =>
    inner ℝ (momentum g t y - (∫ p : Space, gamma p*g t (y,p)) • U Z z t)
      (gradDistance χ (y-X Z z t)))
  K : Integrable (kI χ g t (X Z z t) (U Z z t))
  B : Integrable (fun y : Space => (∫ p : Space, gamma p*g t (y,p)) • gradDistance χ (y-X Z z t))
  rho : Integrable (rhoSource χ g f t (X Z z t))
  j : Integrable (jSource χ g f t (X Z z t) (U Z z t))
  velocity_derivative : HasDerivWithinAt (U Z z) (dU Z z t) (Ici 0) t
  action_derivative :
    HasDerivWithinAt (fun s => Complete54.kineticA χ g s (X Z z s) (U Z z s))
      (kineticActionTerm χ g t (X Z z t) (U Z z t) -
        inner ℝ (dU Z z t) (Complete54.kineticB χ g t (X Z z t)) +
        (∫ y, density g t y * inner ℝ (gradDistance χ (y-X Z z t)) (electricField f t y)) -
        (∫ y, inner ℝ (U Z z t) (gradDistance χ (y-X Z z t)) *
          inner ℝ (current g t y) (electricField f t y))) (Ici 0) t

theorem band_identity (Z : Characteristics .relativistic T f₀ f) (H : Band Z g S)
    (z : Phase) (t : ℝ) (ht : t ∈ Ico 0 S) : IdentityAt χ Z g z t := by
  have ht' : t ∈ Icc 0 S := ⟨ht.1,ht.2.le⟩
  have hu : ‖U Z z t‖ ≤ 1 := v_bound _
  have hi := (phase_integrable χ g H t ht' (X Z z t) (U Z z t) hu).1
  obtain ⟨hd,hder⟩ := fixed_derivative Z χ g H z t ht hi
  obtain ⟨hk,hb,hr,hj,he⟩ := d_formula χ g H t ht' (X Z z t) (U Z z t) (dU Z z t) hu hd
  refine ⟨?_,hk,hb,hr,hj,particle_velocity_derivative Z z t ⟨ht.1,ht.2.trans H.hS.2⟩,?_⟩
  · exact hi.integral_prod_left.congr (Eventually.of_forall
      (a_fiber χ g H t ht' (X Z z t) (U Z z t)))
  · rw [he] at hder
    refine hder.congr_of_eventuallyEq_of_mem ?_ ht.1
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)]
      with s hs hs'
    exact (a_formula χ g H s ⟨hs,le_of_lt hs'⟩ (X Z z s) (U Z z s) (v_bound _)).symm

/-- The manuscript's unregularized (5.16) for its actual middle band g_P.
The result applies to every target and every time in [0,T). -/
theorem eq_5_16 (h₀ : Revised.InitialData W f₀)
    (hf : Revised.LocalClassicalOpen W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (P : ℝ) (hP : 0 ≤ P)
    (z : Phase) (t : ℝ) (ht : t ∈ times T) :
    IdentityAt χ Z (middlePopulation Z P) z t := by
  obtain ⟨S,h1,h2⟩ := exists_between ht.2
  obtain ⟨H⟩ := middle_band h₀ hf Z S P ⟨ht.1.trans h1.le,h2⟩ hP
  exact band_identity χ _ Z H z t ⟨ht.1,h1⟩

#print axioms ArXivV3.Action.eq_5_16
end ArXivV3.Action
