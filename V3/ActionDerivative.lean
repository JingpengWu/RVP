import V3.ActionTools

/-!
# Equation (5.16). Differentiation of the nonsmoothed kinetic action

Fix a time t in [0,T). Use phase coordinates at time t as the source
labels. The moving center contributes a singularity bounded by 1/|y-X_t|
in the anchored difference quotient. It is locally integrable in ℝ³.
The middle band has bounded momenta on the slab. This yields a dominating
function and a pointwise time derivative, taken from the right at time zero.
The particle differentiation uses the chain rules from Complete54.
-/
noncomputable section
open MeasureTheory Set Filter HFM HFM.Evolution HFM.Evolution.Remaining
open scoped ENNReal Topology
namespace ArXivV3.Action
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

abbrev v := velocity .relativistic

variable {T : ℝ} {f₀ : Phase → ℝ} {f : Distribution}

structure Band (Z : Characteristics .relativistic T f₀ f) (g : Distribution) (S : ℝ) where
  A : ℝ
  B : ℝ
  C : ℝ
  hA : 0 ≤ A
  hB : 0 ≤ B
  hC : 0 ≤ C
  hS : S ∈ times T
  measurable : ∀ t ∈ Icc 0 S, Measurable (g t)
  E : ∀ t ∈ Icc 0 S, Continuous (electricField f t)
  field : ∀ t ∈ Icc 0 S, ∀ x, ‖electricField f t x‖ ≤ C
  bounded : ∀ t ∈ Icc 0 S, ∀ y, |g t y| ≤ B
  energy : ∀ t ∈ Icc 0 S, ∀ y : Phase, g t y ≠ 0 → gamma y.2 ≤ A
  transport : ∀ r ∈ Icc 0 S, ∀ t ∈ Icc 0 S, ∀ y : Phase,
    g r (Z.flow r ((Z.flow t).symm y)) = g t y

def coeff (p u : Space) := p - gamma p • u

def aInt (χ : Cutoff) (g : Distribution) (t : ℝ) (X u : Space) (q : Phase) :=
  g t q * inner ℝ (coeff q.2 u) (gradDistance χ (q.1-X))

def dInt (χ : Cutoff) (g f : Distribution) (t : ℝ) (X u u' : Space) (q : Phase) :=
  let E := electricField f t q.1
  g t q * (inner ℝ (E-((inner ℝ (v q.2) E) • u+gamma q.2 • u')) (gradDistance χ (q.1-X)) +
    inner ℝ (coeff q.2 u) (fderiv ℝ (gradDistance χ) (q.1-X) (v q.2-u)))

theorem v_bound (p : Space) : ‖v p‖ ≤ 1 := F04Velocity.norm_velocity_relativistic_le_one p

theorem norm_le_gamma (p : Space) : ‖p‖ ≤ gamma p :=
  (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by linarith)

theorem gamma_nonneg (p : Space) : 0 ≤ gamma p := Real.sqrt_nonneg _

theorem coeff_le (p u : Space) (hu : ‖u‖ ≤ 1) : ‖coeff p u‖ ≤ 2*gamma p := by
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (gamma_nonneg _)]
  linarith [norm_le_gamma p,mul_le_of_le_one_right (gamma_nonneg p) hu]

theorem v_cont : Continuous v := (F04Velocity.contDiff_velocity _).continuous

theorem gamma_cont : Continuous gamma := by unfold gamma bracket; fun_prop

theorem gamma_lip (p q : Space) : |gamma p-gamma q| ≤ ‖p-q‖ := by
  have hb (p q : Space) : gamma p ≤ gamma q + ‖p-q‖ := by
    have hh : ‖p‖ ≤ ‖q‖+‖p-q‖ := by linarith [norm_le_norm_sub_add p q]
    have h0 := gamma_nonneg q
    have he : gamma q ^ 2 = 1+‖q‖^2 := Real.sq_sqrt (by positivity)
    apply (Real.sqrt_le_iff).mpr
    have h1 := (sq_le_sq₀ (norm_nonneg p) (by positivity : 0 ≤ ‖q‖+‖p-q‖)).mpr hh
    refine ⟨by positivity,?_⟩
    nlinarith [mul_le_mul_of_nonneg_right (norm_le_gamma q) (norm_nonneg (p-q))]
  have hh := hb q p
  rw [norm_sub_rev q p] at hh
  exact abs_le.mpr ⟨by linarith,by linarith [hb p q]⟩

private theorem coeff_lip {p q u w : Space} {A D : ℝ}
    (hA : gamma q ≤ A) (hu : ‖u‖ ≤ 1) (hp : ‖p-q‖ ≤ D) (hw : ‖u-w‖ ≤ D) :
    ‖coeff p u - coeff q w‖ ≤ (2+A)*D := by
  have he : coeff p u - coeff q w =
      (p-q) - ((gamma p - gamma q) • u + gamma q • (u-w)) := by
    unfold coeff
    rw [sub_smul,smul_sub]; abel
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add hp (norm_add_le _ _)).trans ?_)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (gamma_nonneg _)]
  have h1 := (mul_le_of_le_one_right (abs_nonneg _) hu).trans ((gamma_lip p q).trans hp)
  have h2 := mul_le_mul hA hw (norm_nonneg _) ((gamma_nonneg _).trans hA)
  linarith

def X (Z : Characteristics .relativistic T f₀ f) (z : Phase) (s : ℝ) := (Z.flow s z).1
def U (Z : Characteristics .relativistic T f₀ f) (z : Phase) (s : ℝ) := v (Z.flow s z).2
def dU (Z : Characteristics .relativistic T f₀ f) (z : Phase) (s : ℝ) :=
  F04Velocity.velocityDerivative .relativistic (Z.flow s z).2 (electricField f s (X Z z s))

variable (Z : Characteristics .relativistic T f₀ f)
  (χ : Cutoff) (g : Distribution) {S : ℝ} (H : Band Z g S)

def anchored (z : Phase) (t s : ℝ) (y : Phase) :=
  let q := Z.flow s ((Z.flow t).symm y)
  g t y * inner ℝ (coeff q.2 (U Z z s)) (gradDistance χ (q.1-X Z z s))

private theorem particle_gamma_derivative (q : Phase) (t : ℝ) (ht : t ∈ times T) :
    HasDerivWithinAt (fun r => gamma (Z.flow r q).2)
      (inner ℝ (velocity .relativistic (Z.flow t q).2)
        (electricField f t (Z.flow t q).1)) (Set.Ici 0) t := by
  have hd := (((Z.momentum t ht q).norm_sq).const_add 1).sqrt
    (show 1+‖(Z.flow t q).2‖^2 ≠ 0 by positivity)
  convert hd using 1 <;> simp [velocity, gamma, bracket, inner_smul_left]
  ring

/-- The derivative of the target velocity is an explicit continuous linear map. -/
theorem particle_velocity_derivative (q : Phase) (t : ℝ) (ht : t ∈ times T) :
    HasDerivWithinAt (fun r => velocity .relativistic (Z.flow r q).2)
      (F04Velocity.velocityDerivative .relativistic (Z.flow t q).2
        (electricField f t (Z.flow t q).1)) (Set.Ici 0) t := by
  exact (F04Velocity.hasFDerivAt_velocity .relativistic _).comp_hasDerivWithinAt
    t (Z.momentum t ht q)

set_option maxHeartbeats 2500000 in
/-- Single-label identity behind (5.20), valid for every genuinely differentiable
regularized gradient G. Its eventual specialization must supply hG by calculus. -/
private theorem particle_action_derivative (q z : Phase) (t : ℝ) (ht : t ∈ times T)
    (G : Space → Space) (K : Space →L[ℝ] Space)
    (hG : HasFDerivAt G K ((Z.flow t q).1-(Z.flow t z).1)) :
    let p := (Z.flow t q).2
    let u := velocity .relativistic (Z.flow t z).2
    let E := electricField f t (Z.flow t q).1
    let u' := F04Velocity.velocityDerivative .relativistic (Z.flow t z).2
      (electricField f t (Z.flow t z).1)
    let r := (Z.flow t q).1-(Z.flow t z).1
    HasDerivWithinAt
      (fun s => inner ℝ ((Z.flow s q).2-
          gamma (Z.flow s q).2 • velocity .relativistic (Z.flow s z).2)
        (G ((Z.flow s q).1-(Z.flow s z).1)))
      (inner ℝ (E-((inner ℝ (velocity .relativistic p) E) • u+gamma p • u')) (G r) +
        inner ℝ (p-gamma p • u) (K (velocity .relativistic p-u))) (Set.Ici 0) t := by
  dsimp only
  have hsource := Z.momentum t ht q
  have henergy := particle_gamma_derivative Z q t ht
  have htarget := particle_velocity_derivative Z z t ht
  have hcoefficient := hsource.sub (henergy.smul htarget)
  have hrelative := (Z.position t ht q).sub (Z.position t ht z)
  have hgradient := hG.comp_hasDerivWithinAt t hrelative
  simpa only [Pi.smul_apply, Pi.smul_apply', Pi.sub_apply, Function.comp_apply, add_comm] using hcoefficient.inner ℝ hgradient

theorem U_deriv (z : Phase) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (U Z z) (dU Z z t) t :=
  (particle_velocity_derivative Z z t ⟨ht.1.le,ht.2⟩).hasDerivAt (Ici_mem_nhds ht.1)

private theorem anchored_derivative (t : ℝ) (ht : t ∈ times T) (z : Phase) (y : Phase)
    (hy : y.1 ≠ X Z z t) :
    HasDerivWithinAt (fun s => anchored Z χ g z t s y)
      (dInt χ g f t (X Z z t) (U Z z t) (dU Z z t) y) (Ici 0) t := by
  have hr : (Z.flow t ((Z.flow t).symm y)).1 - (Z.flow t z).1 ≠ 0 := by
    rw [MeasurableEquiv.apply_symm_apply]
    exact sub_ne_zero.mpr hy
  have h := particle_action_derivative Z ((Z.flow t).symm y) z t ht
    (gradDistance χ) _ (smooth_gradient χ _ hr).hasFDerivAt
  simpa only [MeasurableEquiv.apply_symm_apply,anchored,dInt,coeff,X,U,dU,v]
    using h.const_mul (g t y)

theorem aMeas (t : ℝ) (X u : Space) (hm : Measurable (g t)) :
    Measurable (aInt χ g t X u) := by
  have hg := (radial_gradient_measurable χ).comp
    (show Measurable (fun z : Phase => z.1-X) by fun_prop)
  have hh : Measurable (fun q : Phase => coeff q.2 u) :=
    measurable_snd.sub ((gamma_cont.measurable.comp measurable_snd).smul measurable_const)
  exact hm.mul (continuous_fst.inner continuous_snd |>.measurable.comp (hh.prodMk hg))

private theorem dMeas (t : ℝ) (X u w : Space) (hm : Measurable (g t))
    (he : Continuous (electricField f t)) :
    Measurable (dInt χ g f t X u w) := by
  have hr : Measurable (fun z : Phase => z.1-X) := by fun_prop
  have hg := (radial_gradient_measurable χ).comp hr
  have hv : Continuous (fun q : Phase => v q.2) := v_cont.comp continuous_snd
  have hE : Continuous (fun q : Phase => electricField f t q.1) := he.comp continuous_fst
  have hγ : Continuous (fun q : Phase => gamma q.2) := gamma_cont.comp continuous_snd
  have h1 : Continuous (fun q : Phase => electricField f t q.1 -
      (inner ℝ (v q.2) (electricField f t q.1) • u + gamma q.2 • w)) :=
    hE.sub ((((hv.inner hE) : Continuous (fun q : Phase => inner ℝ (v q.2) (electricField f t q.1))).smul (continuous_const (y:=u))).add (hγ.smul (continuous_const (y:=w))))
  have hk := (measurable_fderiv ℝ (gradDistance χ)).comp hr
  have hvec : Measurable (fun q : Phase =>
      fderiv ℝ (gradDistance χ) (q.1-X) (v q.2-u)) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp
      (hk.prodMk (hv.sub (continuous_const (y:=u))).measurable)
  have hh : Measurable (fun q : Phase => coeff q.2 u) :=
    measurable_snd.sub (hγ.measurable.smul measurable_const)
  exact hm.mul (((continuous_fst.inner continuous_snd).measurable.comp
    (h1.measurable.prodMk hg)).add
    ((continuous_fst.inner continuous_snd).measurable.comp (hh.prodMk hvec)))

private theorem secant_inner {p q u w x y : Space} {A C L d : ℝ}
    (hA : gamma q ≤ A) (hL : 0 ≤ L)
    (hχ : ∀ a b : Space, b ≠ 0 → ‖gradDistance χ a - gradDistance χ b‖ ≤ (L+2/‖b‖)*‖a-b‖)
    (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hp : ‖p-q‖ ≤ C*d)
    (hv : ‖u-w‖ ≤ C*d) (hr : ‖x-y‖ ≤ 2*d) (hy : y ≠ 0) :
    |inner ℝ (coeff p u) (gradDistance χ x) - inner ℝ (coeff q w) (gradDistance χ y)| ≤
      ((2+A)*C + 4*A*(L+2/‖y‖))*d := by
  have hA0 := (gamma_nonneg q).trans hA
  have he : inner ℝ (coeff p u) (gradDistance χ x) - inner ℝ (coeff q w) (gradDistance χ y) =
      inner ℝ (coeff p u-coeff q w) (gradDistance χ x) +
      inner ℝ (coeff q w) (gradDistance χ x-gradDistance χ y) := by
    rw [inner_sub_left,inner_sub_right]; ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  have h1 := (abs_real_inner_le_norm (coeff p u-coeff q w) (gradDistance χ x)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (radial_gradient_norm χ _)).trans
      (coeff_lip hA hu hp hv))
  have h2 := (abs_real_inner_le_norm (coeff q w) (gradDistance χ x-gradDistance χ y)).trans
    (mul_le_mul ((coeff_le q w hw).trans (by gcongr))
      ((hχ x y hy).trans (mul_le_mul_of_nonneg_left hr (by positivity)))
      (norm_nonneg _) (by positivity) :
      _ ≤ (2*A)*((L+2/‖y‖)*(2*d)))
  exact (add_le_add h1 h2).trans_eq (by ring)

private def majorant (X : Space) (S A B C L : ℝ) (y : Phase) :=
  (Metric.ball X (9+2*S)).indicator
    (fun x => B*((2+A)*C + 4*A*(L+2/‖x-X‖))) y.1 *
    (Metric.ball (0:Space) (A+1)).indicator (fun _ => (1:ℝ)) y.2

private theorem int_majorant (X : Space) (S A B C L : ℝ) :
    Integrable (majorant X S A B C L) := by
  let R := 9+2*S
  have hi : IntegrableOn (fun x : Space => ‖x-X‖⁻¹) (Metric.ball X R) :=
    singular_integrable X R
  have hc (K : ℝ) : IntegrableOn (fun _ => K) (Metric.ball X R) :=
    (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall X R)).mono_set
      Metric.ball_subset_closedBall
  have hx : Integrable ((Metric.ball X R).indicator
      (fun x => B*((2+A)*C + 4*A*(L+2/‖x-X‖)))) := by
    apply (integrable_indicator_iff measurableSet_ball).mpr
    simp only [div_eq_mul_inv]
    exact ((hc ((2+A)*C)).integrable.add
      (((hc L).integrable.add (hi.integrable.const_mul 2)).const_mul (4*A))).const_mul B
  have hp : Integrable ((Metric.ball (0:Space) (A+1)).indicator (fun _ => (1:ℝ))) := by
    apply (integrable_indicator_iff measurableSet_ball).mpr
    exact (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall 0 (A+1))).mono_set
      Metric.ball_subset_closedBall
  exact hx.mul_prod hp

include H

theorem displacement (s t : ℝ) (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S) (a : Phase) :
    ‖(Z.flow s a).1-(Z.flow t a).1‖ ≤ ‖s-t‖ ∧
    ‖(Z.flow s a).2-(Z.flow t a).2‖ ≤ H.C * ‖s-t‖ ∧
    ‖U Z a s - U Z a t‖ ≤ H.C * ‖s-t‖ := by
  have hsub (r : ℝ) (hr : r ∈ Icc 0 S) : r ∈ times T := ⟨hr.1,hr.2.trans_lt H.hS.2⟩
  have hx (r : ℝ) (hr : r ∈ Icc 0 S) :=
    (Z.position r (hsub r hr) a).mono (fun _ (h : _ ∈ Icc (0:ℝ) S) => h.1)
  have hp (r : ℝ) (hr : r ∈ Icc 0 S) :=
    (Z.momentum r (hsub r hr) a).mono (fun _ (h : _ ∈ Icc (0:ℝ) S) => h.1)
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hx
    (fun _ _ => v_bound _) (convex_Icc 0 S) ht hs
  have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hp
    (fun r hr => H.field r hr _) (convex_Icc 0 S) ht hs
  refine ⟨by simpa using h1,h2,?_⟩
  have h3 := (F04Velocity.lipschitzWith_velocity .relativistic).dist_le_mul
    (Z.flow s a).2 (Z.flow t a).2
  simp only [dist_eq_norm,NNReal.coe_one,one_mul] at h3
  exact h3.trans h2

theorem anchored_eq (s t : ℝ) (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S) (z : Phase) :
    anchored Z χ g z t s = aInt χ g s (X Z z s) (U Z z s) ∘ (Z.flow s) ∘ (Z.flow t).symm := by
  funext y
  simp only [anchored,aInt,Function.comp_apply,H.transport s hs t ht y]

theorem integral_eq (s t : ℝ) (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S) (z : Phase) :
    (∫ y, anchored Z χ g z t s y) = ∫ y, aInt χ g s (X Z z s) (U Z z s) y := by
  rw [anchored_eq Z χ g H s t hs ht z]
  have h1 := (Z.preserve s ⟨hs.1,hs.2.trans_lt H.hS.2⟩)
  have h2 := (Z.preserve t ⟨ht.1,ht.2.trans_lt H.hS.2⟩).symm (Z.flow t)
  exact (h2.integral_comp' (aInt χ g s (X Z z s) (U Z z s) ∘ Z.flow s)).trans
    (h1.integral_comp' _)

private theorem secants (z : Phase) (t : ℝ) (ht : t ∈ Icc 0 S)
    (L : ℝ) (hL : 0 ≤ L)
    (hχ : ∀ a b : Space, b ≠ 0 → ‖gradDistance χ a - gradDistance χ b‖ ≤ (L+2/‖b‖)*‖a-b‖)
    (y : Phase) (hy : y.1 ≠ X Z z t) (s : ℝ) (hs : s ∈ Icc 0 S) :
    ‖anchored Z χ g z t s y-anchored Z χ g z t t y‖ ≤
      majorant (X Z z t) S H.A H.B H.C L y * ‖s-t‖ := by
  let q := Z.flow s ((Z.flow t).symm y)
  let X₀ := X Z z t
  have hA := H.hA
  have hB := H.hB
  have hC := H.hC
  have hn : 0 ≤ majorant X₀ S H.A H.B H.C L y := by
    unfold majorant
    exact mul_nonneg (indicator_nonneg (fun _ _ => by positivity) _)
      (indicator_nonneg (fun _ _ => by norm_num) _)
  simp only [anchored, MeasurableEquiv.apply_symm_apply,← mul_sub, Real.norm_eq_abs,abs_mul]
  by_cases hzero : g t y = 0
  · rw [hzero,abs_zero,zero_mul]; exact mul_nonneg hn (abs_nonneg _)
  have hg := H.energy t ht y hzero
  have hyp : y.2 ∈ Metric.ball (0:Space) (H.A+1) := by
    rw [Metric.mem_ball,dist_zero_right]
    linarith [norm_le_gamma y.2]
  have hstep : ‖q.1-y.1‖ ≤ ‖s-t‖ ∧ ‖q.2-y.2‖ ≤ H.C*‖s-t‖ := by
    obtain ⟨hx,hp,_⟩ := displacement Z g H s t hs ht ((Z.flow t).symm y)
    simpa only [q,MeasurableEquiv.apply_symm_apply] using And.intro hx hp
  have htar := displacement Z g H s t hs ht z
  have hr : ‖(q.1-X Z z s)-(y.1-X₀)‖ ≤ 2*‖s-t‖ := by
    rw [show q.1-X Z z s-(y.1-X₀) = (q.1-y.1) - (X Z z s-X₀) by abel]
    apply (norm_sub_le _ _).trans
    exact (add_le_add hstep.1 htar.1).trans_eq (by rw [two_mul])
  by_cases hyx : y.1 ∈ Metric.ball X₀ (9+2*S)
  · unfold majorant
    rw [indicator_of_mem hyx,indicator_of_mem hyp,mul_one]
    have hb := secant_inner χ hg hL hχ
      (v_bound (Z.flow s z).2) (v_bound (Z.flow t z).2)
      hstep.2 htar.2.2 hr (sub_ne_zero.mpr hy)
    rw [mul_assoc H.B]
    simpa only [q,U,X₀,Real.norm_eq_abs] using
      mul_le_mul (H.bounded t ht y) hb (abs_nonneg _) hB
  · have hfar : 9+2*S ≤ ‖y.1-X₀‖ := by
      simpa only [Metric.mem_ball,dist_eq_norm,not_lt] using hyx
    have hd : ‖s-t‖ ≤ S := by
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> linarith [hs.1,hs.2,ht.1,ht.2]
    have hdist : 8 ≤ ‖q.1-X Z z s‖ := by
      have hu := abs_norm_sub_norm_le (q.1-X Z z s) (y.1-X₀)
      linarith [(abs_le.mp (hu.trans hr)).1]
    have hnow : 8 ≤ ‖y.1-X₀‖ := by linarith [ht.1,ht.2]
    rw [radial_gradient_support χ _ hdist,radial_gradient_support χ _ hnow,
      inner_zero_right,inner_zero_right,sub_zero,abs_zero,mul_zero]
    exact mul_nonneg hn (abs_nonneg _)

theorem fixed_derivative (z : Phase) (t : ℝ) (ht : t ∈ Ico 0 S)
    (hi : Integrable (aInt χ g t (X Z z t) (U Z z t))) :
    Integrable (dInt χ g f t (X Z z t) (U Z z t) (dU Z z t)) ∧
    HasDerivWithinAt (fun s => ∫ y, aInt χ g s (X Z z s) (U Z z s) y)
      (∫ y, dInt χ g f t (X Z z t) (U Z z t) (dU Z z t) y) (Ici 0) t := by
  have ht' : t ∈ Icc 0 S := ⟨ht.1,ht.2.le⟩
  have htT : t ∈ times T := ⟨ht.1,ht.2.trans H.hS.2⟩
  have hs : Icc (0:ℝ) S ∈ 𝓝[Ici 0] t := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)]
      with r hr hr'
    exact ⟨hr,le_of_lt hr'⟩
  have hae : ∀ᵐ y : Phase, y.1 ≠ X Z z t :=
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Space))
      (ν := (volume : Measure Space))).ae (Measure.ae_ne _ _)
  obtain ⟨L,hL,hχ⟩ := gradient_difference χ
  have hf (s : ℝ) (hs : s ∈ Icc 0 S) : AEStronglyMeasurable (anchored Z χ g z t s) volume := by
    rw [anchored_eq Z χ g H _ _ hs ht' z]
    exact ((aMeas χ g s _ _ (H.measurable s hs)).comp
      ((Z.flow s).measurable.comp (Z.flow t).symm.measurable)).aestronglyMeasurable
  have hi' : Integrable (anchored Z χ g z t t) := by
    have he : anchored Z χ g z t t = aInt χ g t (X Z z t) (U Z z t) := by
      funext y; simp only [anchored,aInt,MeasurableEquiv.apply_symm_apply]
    rwa [he]
  obtain ⟨hd,hder⟩ := anchored_integral_on (anchored Z χ g z t)
    (dInt χ g f t (X Z z t) (U Z z t) (dU Z z t)) _ _ _ ht hf hi'
    (dMeas χ g _ _ _ _ (H.measurable t ht') (H.E t ht')).aestronglyMeasurable
    (hae.mono fun y hy => secants Z χ g H z t ht' L hL hχ y hy)
    (int_majorant (X Z z t) S H.A H.B H.C L)
    (hae.mono fun y hy => anchored_derivative Z χ g t htT z y hy)
  refine ⟨hd,hder.congr_of_eventuallyEq_of_mem ?_ ht.1⟩
  filter_upwards [hs] with s hs'
  exact (integral_eq Z χ g H s t hs' ht' z).symm

end ArXivV3.Action

