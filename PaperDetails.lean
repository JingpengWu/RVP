import V3Local.All

/-!
# Theorem 1.1 for arXiv:2611.01004v3, with the mollified local construction

The final theorem is ArXivV3.Paper.v3_mollified. The independent statement
ArXivV3.Paper.BothSystems is defined in V3/Statement.lean. For the equivalent
closed-slab and manuscript signatures see the last lines of this file.

ArXivV3.Details.Regularization.page_9_limit constructs the cutoffs and
mollified fields from pages 8–9. The proof uses the ODE in C(supp f₀,n; ℝ⁶),
volume preservation, the two convolution expressions, estimates independent
of n, compactness, and convergence of fields and inverse labels with their
spatial derivatives. The restart bound uses (2.6), with constants uniform
up to the maximal time. The nonrelativistic branch uses the single spatial
cutoff limit and the exterior estimates of V3Local.Submission.

Additional formula checks are named ArXivV3.Details.eq_i_j. In particular,
eq_2_7 proves the convergence step, page_9_limit supplies its hypotheses.
Separate checks of intermediate formulas in sections 4–6 can be inspected
individually. Those checks do not all enter the main proof. The source PDF
is arXiv:2611.01004v3, SHA-256
b8251e1c8648c3597bb3c14aac1eb35e350824450ca94fdea75436f3965a1357.

Prepared with AI assistance. The proofs use and adapt results of the HFM
authors, especially Framework.Static, Framework.Estimates, Revised.Extension,
Revised.LimitIdentification and the estimates for density and flow derivatives,
and parts of the accompanying V3 and V3Local supplements.
-/

noncomputable section
open Set hiding unit
open MeasureTheory Filter HFM HFM.Evolution HFM.Evolution.Remaining
open scoped ENNReal Topology NNReal
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

/-! ## Equation (2.6): forward and inverse flow differentials, on the actual solution. -/

namespace ArXivV3.Details.Growth
open HFM.Revised

/-! Equation (2.6) uses the suprema of the derivatives of the actual
flow and its inverse. To estimate both at once we integrate the logarithm
of the squared distance between two different particles. -/

def fieldSize (f : Distribution) (t : ℝ) :=
  ⨆ x : Space, ‖spatialFieldDerivative f t x‖

def differential (Y : Phase → Phase) := ⨆ z : Phase, ‖fderiv ℝ Y z‖

def size (Y : Phase ≃ᵐ Phase) := 1 + differential Y + differential Y.symm

def d2 (z y : Phase) := ‖z.1-y.1‖^2 + ‖z.2-y.2‖^2

theorem d2_lo (z y : Phase) : ‖z-y‖^2 ≤ d2 z y := by
  change max ‖z.1-y.1‖ ‖z.2-y.2‖ ^ 2 ≤ _
  rw [d2]
  rcases le_total ‖z.1-y.1‖ ‖z.2-y.2‖ with h|h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
  rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)

theorem d2_hi (z y : Phase) : d2 z y ≤ 2*‖z-y‖^2 := by
  rw [d2,two_mul]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2)

theorem d2_pos {z y : Phase} (h : z ≠ y) : 0 < d2 z y :=
  (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))).trans_le (d2_lo z y)

theorem log_to_lip {z y u w : Phase} (hu : u ≠ w) (hz : z ≠ y)
    {J : ℝ} (hj : 0 ≤ J) (h : Real.log (d2 u w) - Real.log (d2 z y) ≤ J) :
    ‖u-w‖ ≤ 2*Real.exp J*‖z-y‖ := by
  have h1 : d2 u w ≤ Real.exp J * d2 z y := by
    rw [← Real.exp_log (d2_pos hu),← Real.exp_log (d2_pos hz),
      ← Real.exp_add,Real.exp_le_exp]
    linarith
  have h2 := Real.one_le_exp_iff.mpr hj
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply ((d2_lo u w).trans h1).trans
  apply (mul_le_mul_of_nonneg_left (d2_hi z y) (Real.exp_pos _).le).trans
  rw [← mul_assoc,mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

theorem pair_rate (x p u E : Space) (b : ℝ) (hb : 0 ≤ b)
    (hv : ‖u‖ ≤ ‖p‖) (hE : ‖E‖ ≤ b*‖x‖) :
    |2*inner ℝ x u + 2*inner ℝ p E| ≤ (1+b)*(‖x‖^2+‖p‖^2) := by
  have h1 := (abs_real_inner_le_norm x u).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  have h2 := (abs_real_inner_le_norm p E).trans (mul_le_mul_of_nonneg_left hE (norm_nonneg _))
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  nlinarith [sq_nonneg (‖x‖-‖p‖),mul_nonneg hb (sq_nonneg (‖x‖-‖p‖))]

variable {T : ℝ} {f₀ : Phase → ℝ} {f : Distribution} {W : Exponents}
    {Z : Characteristics .relativistic T f₀ f} {S : ℝ}

/-- Bounds on the gradient supremum include its measurability in time. -/
theorem field_profile (hf : LocalClassicalOpen W .relativistic f₀ T f)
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

theorem flow_cont (Z : Characteristics .relativistic T f₀ f) (hS : S ∈ times T) (z : Phase) :
    ContinuousOn (fun t => Z.flow t z) (Icc 0 S) := by
  intro t ht
  have h : t ∈ times T := ⟨ht.1,ht.2.trans_lt hS.2⟩
  exact ((Z.position t h z).prodMk (Z.momentum t h z)).continuousWithinAt.mono
    (fun _ (hu : _ ∈ Icc (0:ℝ) S) => hu.1)

theorem field_lip (hf : LocalClassicalOpen W .relativistic f₀ T f)
    (hS : S ∈ times T) (x y : Space) :
    ‖electricField f S x-electricField f S y‖ ≤ fieldSize f S * ‖x-y‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hf.field_differentiable S hS x)
    (fun x _ => (field_profile hf hS).2.2 S ⟨hS.1,le_rfl⟩ x)
    (convex_univ : Convex ℝ (univ : Set Space)) (mem_univ _) (mem_univ _)

end ArXivV3.Details.Growth

namespace ArXivV3.Details.Growth
open HFM.Revised
variable {T : ℝ} {f₀ : Phase → ℝ} {f : Distribution} {W : Exponents} {S : ℝ}

theorem separation (hf : LocalClassicalOpen W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (hS : S ∈ times T)
    (z y : Phase) (hzy : z ≠ y) :
    |Real.log (d2 (Z.flow S z) (Z.flow S y)) - Real.log (d2 z y)| ≤
      S + ∫ r in (0:ℝ)..S, fieldSize f r := by
  let I := Icc (0:ℝ) S
  let x := fun t => (Z.flow t z).1-(Z.flow t y).1
  let p := fun t => (Z.flow t z).2-(Z.flow t y).2
  let u := fun t => velocity .relativistic (Z.flow t z).2 - velocity .relativistic (Z.flow t y).2
  let E := fun t => electricField f t (Z.flow t z).1 - electricField f t (Z.flow t y).1
  let d := fun t => d2 (Z.flow t z) (Z.flow t y)
  let q := fun t => (2*inner ℝ (x t) (u t) + 2*inner ℝ (p t) (E t)) / d t
  have htime (t : ℝ) (ht : t ∈ I) : t ∈ times T := ⟨ht.1,ht.2.trans_lt hS.2⟩
  have hpos (t : ℝ) : 0 < d t := d2_pos ((Z.flow t).injective.ne hzy)
  have hx : ContinuousOn x I := (flow_cont Z hS z).fst.sub (flow_cont Z hS y).fst
  have hp : ContinuousOn p I := (flow_cont Z hS z).snd.sub (flow_cont Z hS y).snd
  have hu : ContinuousOn u I :=
    (ArXivV3.Action.v_cont.comp_continuousOn (flow_cont Z hS z).snd).sub
      (ArXivV3.Action.v_cont.comp_continuousOn (flow_cont Z hS y).snd)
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
      (F04Velocity.lipschitzWith_velocity .relativistic).dist_le_mul (Z.flow t z).2 (Z.flow t y).2
  have hEv : ‖E t‖ ≤ fieldSize f t * ‖x t‖ :=
    field_lip hf (htime _ hh') (Z.flow t z).1 (Z.flow t y).1
  unfold q; rw [Real.norm_eq_abs,abs_div,abs_of_pos (hpos t),div_le_iff₀ (hpos t)]
  exact pair_rate _ _ _ _ _ (hfn t hh') huv hEv

def J (f : Distribution) (t : ℝ) := t + ∫ r in (0:ℝ)..t, fieldSize f r

theorem J_nonneg (hf : LocalClassicalOpen W .relativistic f₀ T f) (hS : S ∈ times T) :
    0 ≤ J f S := add_nonneg hS.1 (intervalIntegral.integral_nonneg hS.1 (field_profile hf hS).2.1)

theorem two_lipschitz (hf : LocalClassicalOpen W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (hS : S ∈ times T) :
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

end ArXivV3.Details.Growth

namespace ArXivV3.Details.Growth
open HFM.Revised
variable {T : ℝ} {f₀ : Phase → ℝ} {f : Distribution} {W : Exponents} {S : ℝ}

def smoothAt (e : Phase ≃ᵐ Phase) :=
  Differentiable ℝ e ∧ Differentiable ℝ e.symm

def lip (Y : Phase → Phase) (A : ℝ) :=
  ∀ z y, ‖Y z-Y y‖ ≤ A*‖z-y‖

theorem lip_info {Y : Phase → Phase} {A : ℝ} (ha : 0 ≤ A) (h : lip Y A) :
    0 ≤ differential Y ∧ differential Y ≤ A ∧
      ∀ x, ‖fderiv ℝ Y x‖ ≤ differential Y := by
  have hd (x : Phase) : ‖fderiv ℝ Y x‖ ≤ A :=
    norm_fderiv_le_of_lip' ℝ ha (Eventually.of_forall (fun z => h z x))
  have hb : BddAbove (Set.range (fun z => ‖fderiv ℝ Y z‖)) := ⟨A,by rintro _ ⟨x,rfl⟩; exact hd _⟩
  have hD (x : Phase) : ‖fderiv ℝ Y x‖ ≤ differential Y := le_ciSup hb x
  exact ⟨(norm_nonneg _).trans (hD 0),ciSup_le hd,hD⟩

theorem differential_iff {Y : Phase → Phase} (hy : Differentiable ℝ Y)
    {A : ℝ} (ha : 0 ≤ A) (h : lip Y A) (K : ℝ) :
    differential Y ≤ K ↔ 0 ≤ K ∧ lip Y K := by
  obtain ⟨hn,_,hs⟩ := lip_info ha h
  constructor
  · intro hk
    refine ⟨hn.trans hk,fun z y => ?_⟩
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hy x)
      (fun x _ => (hs x).trans hk) (convex_univ : Convex ℝ (univ : Set Phase))
      (mem_univ _) (mem_univ _)
  exact fun hk => (lip_info hk.1 hk.2).2.1

theorem smooth_inverse (Y : Phase ≃ᵐ Phase) (h : smoothAt Y) (z : Phase) :
    (fderiv ℝ Y.symm (Y z)).comp (fderiv ℝ Y z) = ContinuousLinearMap.id ℝ Phase ∧
      (fderiv ℝ Y z).comp (fderiv ℝ Y.symm (Y z)) = ContinuousLinearMap.id ℝ Phase := by
  have h1 := ((h.2 (Y z)).hasFDerivAt.comp z (h.1 z).hasFDerivAt)
  have h2 := ((h.1 (Y.symm (Y z))).hasFDerivAt.comp (Y z) (h.2 (Y z)).hasFDerivAt)
  have hY : Y.symm ∘ Y = id := funext fun _ => Y.symm_apply_apply _
  have hX : Y ∘ Y.symm = id := funext fun _ => Y.apply_symm_apply _
  rw [hY] at h1
  rw [hX,MeasurableEquiv.symm_apply_apply] at h2
  exact ⟨h1.unique (hasFDerivAt_id z), h2.unique (hasFDerivAt_id (Y z))⟩

theorem both_bounds (hf : LocalClassicalOpen W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (hS : S ∈ times T) :
    1 ≤ size (Z.flow S) ∧ size (Z.flow S) ≤ 5*Real.exp (J f S) ∧
      ∀ z, ‖fderiv ℝ (Z.flow S).symm z‖ ≤ size (Z.flow S) := by
  obtain ⟨ha,hb⟩ := two_lipschitz hf Z hS
  obtain ⟨ha0,ha1,_⟩ := lip_info (by positivity) (show lip (Z.flow S) _ from ha)
  obtain ⟨hb0,hb1,hb2⟩ := lip_info (by positivity) (show lip (Z.flow S).symm _ from hb)
  have hj := Real.one_le_exp_iff.mpr (J_nonneg hf hS)
  unfold size
  exact ⟨by linarith,by linarith,fun z => (hb2 z).trans (by linarith)⟩

theorem meas_size (hf : LocalClassicalOpen W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (hS : S ∈ times T)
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

end ArXivV3.Details.Growth

namespace ArXivV3.Details.Growth
open HFM.Revised
variable {T : ℝ} {f₀ : Phase → ℝ} {f : Distribution} {W : Exponents} {S : ℝ}

def taper (W : Exponents) (z : Phase) := wZero W.a z.1 * gamma z.2 ^ (-W.b)

theorem weight_unit (W : Exponents) (x : Space) : wZero W.a x ≤ 1 := by
  apply Real.rpow_le_one_of_one_le_of_nonpos
  · unfold bracket
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])
  · linarith [W.a_gt]

theorem displacement_weight (W : Exponents) (x y : Space) (S : ℝ) (h : ‖y-x‖ ≤ S) :
    wZero W.a y ≤ (S+2)^W.a*wZero W.a x := by
  simpa only [wZero,omega,sub_zero] using Complete52.omega_displacement_bound W.a S
    (by linarith [W.a_gt]) ((norm_nonneg _).trans h) 0 x y h

theorem momentum_shift (W : Exponents) (p q : Space) (M : ℝ) (hM : 0 ≤ M)
    (h : gamma p-gamma q ≤ M) :
    gamma q ^ (-W.b) ≤ (1+M)^W.b * gamma p ^ (-W.b) := by
  have hq : 1 ≤ gamma q := by
    unfold gamma bracket; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖q‖])
  have hp : 0 < gamma p := Real.sqrt_pos.mpr (by positivity)
  have h1 : gamma p ≤ (1+M)*gamma q := by nlinarith
  have h2 := Real.rpow_le_rpow_of_nonpos hp h1 (by linarith [W.b_gt] : -W.b ≤ 0)
  rw [Real.mul_rpow (by positivity) (by linarith : 0 ≤ gamma q),
    Real.rpow_neg (by positivity : 0 ≤ 1+M)] at h2
  exact (inv_mul_le_iff₀ (show 0 < (1+M)^W.b by positivity)).mp h2

theorem initial_control (W : Exponents) (R B M : ℝ) (hR : 0 ≤ R) (hB : 0 ≤ B) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : ℝ), S ≤ R → ∀ (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution),
      S < T → (∀ z, |f₀ z| ≤ B*taper W z) →
      ∀ Z : Characteristics .relativistic T f₀ f,
        energyIncrement Z S ≤ ENNReal.ofReal M →
        ∀ t ∈ Icc 0 S, ∀ z, |f t z| ≤ K*taper W z := by
  refine ⟨B*((R+2)^W.a*(1+M)^W.b),by positivity,?_⟩
  intro S hSR a H u hH ha Z hinc t ht z
  let q := (Z.flow t).symm z
  have he : Z.flow t q = z := (Z.flow t).apply_symm_apply _
  have htH : t ∈ times H := ⟨ht.1,ht.2.trans_lt hH⟩
  have hg := Z.transport t htH q
  rw [he] at hg
  have hx := (Complete52.middle_finite_speed Z t htH q).trans ht.2
  rw [he,norm_sub_rev] at hx
  have hp : ENNReal.ofReal (gamma (Z.flow t q).2 - gamma q.2) ≤ ENNReal.ofReal M :=
    le_trans (le_iSup_of_le q (le_iSup_of_le (⟨t,ht⟩ : Icc (0:ℝ) S) le_rfl) :
      _ ≤ energyIncrement Z S) hinc
  rw [he] at hp
  have h1 := displacement_weight W z.1 q.1 R (hx.trans hSR)
  have h2 := momentum_shift W z.2 q.2 M hM ((ENNReal.ofReal_le_ofReal_iff hM).mp hp)
  rw [hg]
  apply (ha q).trans
  unfold taper
  exact (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2
    (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (by unfold wZero bracket; positivity)) hB).trans_eq
    (by ring)

theorem density_and_potential (W : Exponents) (K : ℝ) (hK : 0 ≤ K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (f : Distribution) (t : ℝ),
      (∀ z, |f t z| ≤ K*taper W z) →
      (∀ x, Integrable (fun y => density f t y • coulomb (x-y))) →
      ∀ x, |density f t x| ≤ R ∧ ∫ y, ‖density f t y • coulomb (x-y)‖ ≤ R := by
  let I := ∫ p : Space, HFM.momentumWeight W.legacy p
  have hI : 0 ≤ I := integral_nonneg (fun _ => by unfold HFM.momentumWeight gamma bracket; positivity)
  let L := |4*Real.pi*∫ r in Ici (0:ℝ), spatialProfile W.legacy r|
  have hL : 0 ≤ L := abs_nonneg _
  refine ⟨K*I*(1+L),by positivity,?_⟩
  intro g t hv hi x
  have hd (y : Space) : |density g t y| ≤ K*I*wZero W.a y := by
    have hm := (HFM.momentumWeight_integrable W.legacy).const_mul (K*wZero W.a y)
    rw [density,← Real.norm_eq_abs]
    have he : (∫ p : Space, K*wZero W.a y * HFM.momentumWeight W.legacy p) =
        K*I*wZero W.a y := by rw [integral_const_mul]; unfold I; ring
    rw [← he]
    apply norm_integral_le_of_norm_le hm
    filter_upwards [] with p
    rw [Real.norm_eq_abs,mul_assoc]
    exact hv (y,p)
  constructor
  · exact (hd x).trans (mul_le_mul_of_nonneg_left
      ((weight_unit W x).trans (le_add_of_nonneg_right hL)) (by positivity))
  have ha := spatial_majorant W.legacy x
  have hb (y : Space) : ‖density g t y • coulomb (x-y)‖ ≤
      K*I*(HFM.spatialWeight W.legacy y / ‖x-y‖^2) := by
    rw [norm_smul,Real.norm_eq_abs,F03Kernel.norm_coulomb]
    apply (mul_le_mul_of_nonneg_right (hd y) (by positivity)).trans_eq
    simp only [wZero,HFM.spatialWeight,Exponents.legacy,neg_zero,Real.rpow_zero,mul_one]
    ring
  apply (integral_mono (hi x).norm (ha.1.const_mul _) hb).trans
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (ha.2.trans (le_abs_self _)).trans (le_add_of_nonneg_left zero_le_one)
end ArXivV3.Details.Growth

namespace ArXivV3.Details.Growth
open HFM.Revised ArXivV3.Coulomb
/-! The optimization in (2.3) at ε = 1/D, and the density Hölder
estimate with exponent β = 1-3/b. No derivative decay is used. -/
theorem epsilon_inverse (β R L : ℝ) (hβ : 0 < β) (hR : 0 ≤ R) (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ρ : Space → ℝ) (D : ℝ), 1 ≤ D →
      (∀ y, |ρ y| ≤ R) → (∀ x, potential ρ x ≤ R) →
      (∀ x y, |ρ x-ρ y| ≤ L*D^β*‖x-y‖^β) →
      (∀ x, Integrable (fun y => ρ y • coulomb (x-y))) →
      Differentiable ℝ (F03Field.field ρ) →
      ∀ x, ‖fderiv ℝ (F03Field.field ρ) x‖ ≤ K*(1+Real.log D) := by
  let K := (48*Real.pi+256*Real.pi/β)*L + (8*Real.pi + 512*Real.pi + 64)*R
  refine ⟨K,by unfold K; positivity,?_⟩
  intro ρ D hD hr hp hh hi hdiff x
  have hd : 0 < D := by linarith
  have hlog := Real.log_nonneg hD
  have h := gradient_epsilon ρ β (L*D^β) R hβ (by positivity) hr hh hi hdiff
    D⁻¹ (by positivity) (inv_le_one_of_one_le₀ hD) x
  rw [Real.log_inv,abs_neg,abs_of_nonneg hlog,Real.inv_rpow hd.le, mul_assoc L,
    mul_inv_cancel₀ (ne_of_gt (by positivity : 0 < D^β)),mul_one] at h
  apply h.trans
  have hmain : 0 ≤ ((48*Real.pi+256*Real.pi/β)*L+(8*Real.pi+64)*R)*Real.log D :=
    mul_nonneg (by positivity) hlog
  unfold K
  linarith [hp x,mul_nonneg (by positivity : 0 ≤ 512*Real.pi) hR]

theorem density_regular (W : Exponents) (K G : ℝ) (hK : 0 ≤ K) (hG : 0 ≤ G) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (g : Phase → ℝ) (D : ℝ), 1 ≤ D →
      ContDiff ℝ 1 g → (∀ z, |g z| ≤ K*taper W z) →
      (∀ z, ‖fderiv ℝ g z‖ ≤ G*D) →
      ∀ x y : Space, |(∫ p : Space, g (x,p))-(∫ p : Space, g (y,p))| ≤
        A*D^(1-3/W.b)*‖x-y‖^(1-3/W.b) := by
  obtain ⟨A,hA,hh⟩ := density_holder_estimate W.b W.b_gt
  refine ⟨A*K^(3/W.b)*G^(1-3/W.b),by positivity,?_⟩
  intro g D hd hc hv hg x y
  have hD : 0 ≤ D := by linarith
  have hh1 (a p : Space) : |g (a,p)| ≤ K*gamma p^(-W.b) := by
    apply (hv _).trans
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (weight_unit W a)) hK
  have hh2 (a c p : Space) : |g (a,p)-g (c,p)| ≤ G*D*‖a-c‖ := by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hc.differentiable (by norm_num) z) (fun z _ => hg z)
      (convex_univ : Convex ℝ (univ : Set Phase)) (mem_univ (c,p)) (mem_univ (a,p))
    simpa [Real.norm_eq_abs,Prod.norm_def] using h
  apply ((hh g K (G*D) hK (by positivity) hc.continuous hh1 hh2).2 x y).trans_eq
  rw [Real.mul_rpow (by positivity : 0 ≤ G*D) (norm_nonneg _), Real.mul_rpow hG hD]
  ring

theorem log_bound (W : Exponents) (K G : ℝ) (hK : 0 ≤ K) (hG : 0 ≤ G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Distribution) (t D : ℝ), 1 ≤ D →
      ContDiff ℝ 1 (f t) → (∀ z, |f t z| ≤ K*taper W z) →
      (∀ z, ‖fderiv ℝ (f t) z‖ ≤ G*D) →
      (∀ x, Integrable (fun y => density f t y • coulomb (x-y))) →
      Differentiable ℝ (electricField f t) →
      ∀ x, ‖spatialFieldDerivative f t x‖ ≤ C*(1+Real.log D) := by
  have hb : 0 < W.b := by linarith [W.b_gt]
  have hβ : 0 < 1-3/W.b := sub_pos.mpr ((div_lt_one hb).mpr W.b_gt)
  obtain ⟨R,hR,hr⟩ := density_and_potential W K hK
  obtain ⟨L,hL,hl⟩ := density_regular W K G hK hG
  obtain ⟨C,hC,h⟩ := epsilon_inverse _ R L hβ hR hL
  refine ⟨C,hC,?_⟩
  intro f t D hd hc hv hg hi hdiff x
  have he := hr f t hv hi
  exact h (density f t) D hd (fun y => (he y).1) (fun y => (he y).2)
    (hl (f t) D hd hc hv hg) hi hdiff x

end ArXivV3.Details.Growth

namespace ArXivV3.Details.Growth
open HFM.Revised
variable {T : ℝ} {f₀ : Phase → ℝ} {f : Distribution} {W : Exponents} {S : ℝ}

theorem transport_derivative (hf : LocalClassicalOpen W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (ht : S ∈ times T)
    (hs : smoothAt (Z.flow S)) (h₀ : ContDiff ℝ 1 f₀) (G : ℝ) (hG : 0 ≤ G)
    (hg : ∀ z, ‖fderiv ℝ f₀ z‖ ≤ G) (z : Phase) :
    ‖fderiv ℝ (f S) z‖ ≤ G*size (Z.flow S) := by
  have he : f S = f₀ ∘ (Z.flow S).symm := by
    funext w; simpa only [MeasurableEquiv.apply_symm_apply, Function.comp_apply] using Z.transport S ht ((Z.flow S).symm w)
  rw [he, fderiv_comp _ (h₀.differentiable (by norm_num) _) (hs.2 z)]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hg _) ((both_bounds hf Z ht).2.2 z) (norm_nonneg _) hG)

theorem basic_log (hf : LocalClassicalOpen W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (hS : S ∈ times T) :
    Real.log (size (Z.flow S)) ≤ Real.log 5 + J f S := by
  obtain ⟨hh,ha,_⟩ := both_bounds hf Z hS
  apply (Real.log_le_log (by linarith) ha).trans_eq
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp]

theorem log_integrable (hf : LocalClassicalOpen W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (hS : S ∈ times T)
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

theorem close_log (hf : LocalClassicalOpen W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (hS : S ∈ times T)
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

end ArXivV3.Details.Growth

namespace ArXivV3.Details
open Growth HFM.Revised

/-- Page 8, equation (2.6), for the original revised data class on any
compact subinterval [0,S] of the lifespan with S ≤ R. Constants are fixed
before S, even when R is the maximal time. The product norm on phase space
is the maximum of the two three-dimensional Euclidean norms. The derivative
of the inverse flow is the two-sided inverse at the corresponding point.
The logarithms use the actual flow quantity D. -/
theorem eq_2_6 (W : Exponents) (R B G M : ℝ) (hR : 0 ≤ R)
    (hB : 0 ≤ B) (hG : 0 ≤ G) (hM : 0 ≤ M) :
    ∃ C K U : ℝ, 0 < C ∧ 0 ≤ K ∧ 0 < U ∧
      ∀ S ∈ Icc 0 R, ∀ (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution), S < T →
      Revised.InitialData W f₀ → (∀ z, |f₀ z| ≤ B*taper W z) →
      (∀ z, ‖fderiv ℝ f₀ z‖ ≤ G) →
      LocalClassicalOpen W .relativistic f₀ T f →
      ∀ Z : Characteristics .relativistic T f₀ f, energyIncrement Z S ≤ ENNReal.ofReal M →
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
  obtain ⟨A,hA,ha⟩ := initial_control W R B M hR hB hM
  obtain ⟨K,hK,hk⟩ := log_bound W A G hA hG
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
    exact ciSup_le (hk f r _ (both_bounds hf Z (ht' r hr)).1 hc
      (ha S hSR a T f hST hv Z hinc r hr) (hgrad r hr)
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

#print axioms eq_2_6
end ArXivV3.Details

/-! ## Equation (2.7): spatial convolution and uniform C¹ convergence. -/

namespace ArXivV3.Details.Mollified
open HFM.Revised

/-- Any normalized compactly supported mollifier. C¹ suffices here. -/
structure Blob (r : ℝ) where
  fn : Space → ℝ
  radius : r ∈ Ioc (0:ℝ) 1
  pos : ∀ z, 0 ≤ fn z
  mass : (∫ z, fn z) = 1
  supp : ∀ z, fn z ≠ 0 → ‖z‖ ≤ r
  smooth : ContDiff ℝ 1 fn

variable {r : ℝ} (η : Blob r)

theorem compact : HasCompactSupport η.fn := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0:Space) r) ?_
  intro z hz
  simpa [Metric.mem_closedBall] using η.supp z hz

theorem finite : Integrable η.fn := η.smooth.continuous.integrable_of_hasCompactSupport (compact η)

def avg (ρ : Space → ℝ) (x : Space) := ∫ z, η.fn z * ρ (x-z)

theorem smooth_avg (ρ : Space → ℝ) (hc : Continuous ρ) :
    ContDiff ℝ 1 (avg η ρ) :=
  (compact η).contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
    η.smooth (hc.locallyIntegrable (μ := volume))

theorem integral_bound (g : Space → ℝ) (A : ℝ)
    (h : ∀ z, ‖z‖ ≤ r → |g z| ≤ A) :
    |∫ z, η.fn z * g z| ≤ A := by
  rw [← Real.norm_eq_abs]
  have hi := (finite η).mul_const A
  have hEq : (∫ z, η.fn z * A) = A := by rw [integral_mul_const,η.mass,one_mul]
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq hEq
  filter_upwards [] with z
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (η.pos _)]
  by_cases hz : η.fn z = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_left (h z (η.supp z hz)) (η.pos z)

theorem integrable_avg (ρ : Space → ℝ) (hc : Continuous ρ) (x : Space) :
    Integrable (fun z => η.fn z * ρ (x-z)) :=
  (compact η).convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ)
    η.smooth.continuous hc.locallyIntegrable x

theorem envelope (W : Exponents) (M : ℝ) (hM : 0 ≤ M) (ρ : Space → ℝ)
    (hv : ∀ x, |ρ x| ≤ M * wZero W.a x) (x : Space) :
    |avg η ρ x| ≤ M * (1+2:ℝ)^W.a * wZero W.a x := by
  apply integral_bound η (fun z => ρ (x-z))
  intro z hz
  have h := Growth.displacement_weight W x (x-z) 1 (by
    simpa using hz.trans η.radius.2)
  exact (hv _).trans ((mul_le_mul_of_nonneg_left h hM).trans_eq (mul_assoc _ _ _).symm)

theorem holder (β H : ℝ) (ρ : Space → ℝ) (hc : Continuous ρ)
    (hh : F03Field.HolderControl β H ρ) :
    F03Field.HolderControl β H (avg η ρ) := by
  refine ⟨hh.1,?_⟩
  intro x y
  unfold avg
  rw [← integral_sub (integrable_avg η ρ hc x) (integrable_avg η ρ hc y)]
  simp_rw [← mul_sub]
  apply integral_bound η (fun z => ρ (x-z) - ρ (y-z))
  intro z _
  simpa only [sub_sub_sub_cancel_right] using hh.2 (x-z) (y-z)

theorem error (β H : ℝ) (hβ : 0 ≤ β) (ρ : Space → ℝ) (hc : Continuous ρ)
    (hh : F03Field.HolderControl β H ρ) (x : Space) :
    |avg η ρ x - ρ x| ≤ H * r ^ β := by
  have he : (∫ z, η.fn z * ρ x) = ρ x := by rw [integral_mul_const,η.mass,one_mul]
  unfold avg
  nth_rw 1 [← he]
  rw [← integral_sub (integrable_avg η ρ hc x) ((finite η).mul_const _)]
  simp_rw [← mul_sub]
  apply integral_bound η (fun z => ρ (x-z)-ρ x)
  intro z hz
  apply (hh.2 (x-z) x).trans
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (by simpa using hz) hβ) hh.1
end ArXivV3.Details.Mollified

namespace ArXivV3.Details.Mollified
open HFM.Revised

variable {r : ℝ} (η : Blob r)

theorem wt (W : Exponents) (x : Space) : HFM.spatialWeight W.legacy x = wZero W.a x := by
  simp [HFM.spatialWeight,Exponents.legacy,wZero]

theorem gradient_bound (ρ : Space → ℝ) (hc : Continuous ρ)
    (M : ℝ) (hm : ∀ x, |ρ x| ≤ M) :
    BddAbove (range (fun x => ‖fderiv ℝ (avg η ρ) x‖)) := by
  let L := (ContinuousLinearMap.mul ℝ ℝ).precompL Space
  have hi := (η.smooth.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport
    (μ := volume) ((compact η).fderiv ℝ)
  refine ⟨∫ z, M * ‖fderiv ℝ η.fn z‖,?_⟩
  rintro _ ⟨x,rfl⟩
  have hd : HasFDerivAt (avg η ρ)
      (∫ z, L (fderiv ℝ η.fn z) (ρ (x-z))) x :=
    (compact η).hasFDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ) η.smooth
      (hc.locallyIntegrable (μ := volume)) x
  simp only [hd.fderiv]
  apply norm_integral_le_of_norm_le (hi.norm.const_mul _)
  filter_upwards [] with z
  have he : L (fderiv ℝ η.fn z) (ρ (x-z)) = ρ (x-z) • fderiv ℝ η.fn z := by
    ext v
    exact mul_comm _ _
  rw [he,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hm _) (norm_nonneg _)

theorem control (W : Exponents) (M : ℝ) (hM : 0 ≤ M)
    (ρ : Space → ℝ) (hc : Continuous ρ) (hv : ∀ x, |ρ x| ≤ M*wZero W.a x) :
    F03Field.DensityControl W.legacy (M * (1+2:ℝ)^W.a) (avg η ρ) := by
  refine ⟨by positivity,smooth_avg η ρ hc,fun x => ?_,gradient_bound η ρ hc M (fun x => ?_)⟩
  · rw [wt]; exact envelope η W M hM ρ hv x
  · exact (hv x).trans (mul_le_of_le_one_right hM (Growth.weight_unit W x))

end ArXivV3.Details.Mollified

namespace ArXivV3.Details.Mollified
open HFM.Revised
variable {r : ℝ} (η : Blob r)

def K (x : Space) := ∫ z, η.fn z • coulomb (x-z)
def E (ρ : Space → ℝ) (x : Space) := ∫ y, ρ y • K η (x-y)

theorem K_local : LocallyIntegrable coulomb := by
  apply locallyIntegrable_iff.mpr
  intro k hk
  obtain ⟨R, _, hbound⟩ := hk.isBounded.exists_pos_norm_lt
  have hi : IntegrableOn coulomb (Metric.ball (0 : Space) R) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2)
      (by simp [Space]) (by norm_num [Space]) ?_ ?_
    · filter_upwards [] with z
      rw [F03Kernel.norm_coulomb, Real.rpow_neg (norm_nonneg z), Real.rpow_two]
      simp
    · have hm : Measurable coulomb := by unfold coulomb; fun_prop
      exact hm.aestronglyMeasurable
  exact hi.mono_set (fun z hz => by simpa using hbound z hz)

theorem K_finite (x : Space) : Integrable (fun z => η.fn z • coulomb (x-z)) :=
  (compact η).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
    η.smooth.continuous K_local x

theorem K_c1 : ContDiff ℝ 1 (K η) :=
  (compact η).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) η.smooth K_local

/-- The two convolutions on page 8, with absolute convergence even when the
spatial envelope has nonintegrable total mass. -/
theorem kernel_swap (W : Exponents) (M : ℝ) (hM : 0 ≤ M)
    (ρ : Space → ℝ) (hc : Continuous ρ) (hv : ∀ x, |ρ x| ≤ M*wZero W.a x) (x : Space) :
    Integrable (fun y => ρ y • K η (x-y)) ∧
    E η ρ x = F03Field.field (avg η ρ) x := by
  let F := fun z y : Space => (η.fn z * ρ (y-z)) • coulomb (x-y)
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hb := (finite η).mul_prod
      ((spatial_majorant W.legacy x).1.const_mul (M * (1+2:ℝ)^W.a))
    apply hb.mono'
    · have hk : Measurable coulomb := by unfold coulomb; fun_prop
      have he := η.smooth.continuous
      unfold Function.uncurry F
      exact (Measurable.smul ((he.measurable.comp measurable_fst).mul
        (hc.measurable.comp (measurable_snd.sub measurable_fst)))
          (hk.comp (measurable_const.sub measurable_snd))).aestronglyMeasurable
    filter_upwards [] with q
    rcases q with ⟨z,y⟩
    simp only [Function.uncurry,F,norm_smul,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (η.pos z),F03Kernel.norm_coulomb,mul_assoc]
    by_cases hz : η.fn z = 0
    · simp [hz]
    apply mul_le_mul_of_nonneg_left _ (η.pos z)
    have hw := Growth.displacement_weight W y (y-z) 1 (by
      simpa using (η.supp z hz).trans η.radius.2)
    apply (mul_le_mul_of_nonneg_right
      ((hv (y-z)).trans (mul_le_mul_of_nonneg_left hw hM)) (by positivity)).trans_eq
    simp only [HFM.spatialWeight,Exponents.legacy,neg_zero,Real.rpow_zero,mul_one,wZero]
    ring
  let G := fun z y : Space => F z (y+z)
  have hj : Integrable (Function.uncurry G) (volume.prod volume) :=
    ((measurePreserving_prod_add_right _ _).integrable_comp hi.aestronglyMeasurable).mpr hi
  have hg (y : Space) : (∫ z, G z y) = ρ y • K η (x-y) := by
    have he (z : Space) : G z y = ρ y • η.fn z • coulomb (x-y-z) := by
      simp only [G,F,add_sub_cancel_right,sub_add_eq_sub_sub,smul_smul,mul_comm]
    simp_rw [he,integral_smul]
    rfl
  constructor
  · simp_rw [← hg]
    exact hj.integral_prod_right
  unfold E F03Field.field
  simp_rw [← hg]
  rw [← integral_integral_swap hj]
  have hFG (z : Space) : (∫ y, G z y) = ∫ y, F z y :=
    integral_add_right_eq_self (F z) z
  simp_rw [hFG]
  rw [integral_integral_swap hi]
  exact integral_congr_ae (ae_of_all _ (fun y => integral_smul_const
    (fun z => η.fn z * ρ (y-z)) (coulomb (x-y))))

#print axioms kernel_swap
end ArXivV3.Details.Mollified

namespace ArXivV3.Details.Mollified
open HFM.Revised

/-- Variant of HFM.Revised.field_C1_limit for spatial derivatives. Time is
only a parameter. No joint continuity hypothesis on the derivative is used. -/
theorem uniform_grad (S : ℝ) (E : ℕ → ℝ → Space → Space) (e : ℝ → Space → Space)
    (hc : ∀ n t, t ∈ Icc 0 S → ContDiff ℝ 1 (E n t))
    (hvalue : TendstoUniformlyOn (fun n (q : ℝ × Space) => E n q.1 q.2)
      (fun q => e q.1 q.2) atTop (slab S))
    (hcauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n →
      ∀ q ∈ slab S, ‖fderiv ℝ (E m q.1) q.2 - fderiv ℝ (E n q.1) q.2‖ < ε) :
    (∀ t ∈ Icc 0 S, ContDiff ℝ 1 (e t)) ∧
    TendstoUniformlyOn (fun n (q : ℝ × Space) => fderiv ℝ (E n q.1) q.2)
      (fun q => fderiv ℝ (e q.1) q.2) atTop (slab S) := by
  classical
  let Dn (n : ℕ) (q : ℝ × Space) := fderiv ℝ (E n q.1) q.2
  have huc : UniformCauchySeqOn Dn atTop (slab S) := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hcauchy ε hε
    exact ⟨N,fun n hn m hm q hq => by rw [dist_eq_norm]; exact hN n m hn hm q hq⟩
  have hex (q : slab S) : ∃ v : Space →L[ℝ] Space, Tendsto (fun n => Dn n q) atTop (𝓝 v) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hcauchy ε hε
    exact ⟨N,fun n hn m hm => by rw [dist_eq_norm]; exact hN n m hn hm q.1 q.2⟩
  choose K hK using hex
  let J (q : ℝ × Space) : Space →L[ℝ] Space := if hq : q ∈ slab S then K ⟨q,hq⟩ else 0
  have hJ (q : ℝ × Space) (hq : q ∈ slab S) : Tendsto (fun n => Dn n q) atTop (𝓝 (J q)) := by
    simpa only [J,dif_pos hq] using hK ⟨q,hq⟩
  have hdu : TendstoUniformlyOn Dn J atTop (slab S) := huc.tendstoUniformlyOn_of_tendsto hJ
  have htime (t : ℝ) (ht : t ∈ Icc 0 S) :
      TendstoUniformly (fun n y => Dn n (t,y)) (fun y => J (t,y)) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hdu ε hε] with n hn x
    exact hn (t,x) ht
  have hder (t : ℝ) (ht : t ∈ Icc 0 S) (x : Space) : HasFDerivAt (e t) (J (t,x)) x :=
    hasFDerivAt_of_tendstoUniformly (htime t ht)
      (fun n y => ((hc n t ht).differentiable one_ne_zero y).hasFDerivAt)
      (fun y => hvalue.tendsto_at (x := (t,y)) ht) x
  have hdf (t : ℝ) (ht : t ∈ Icc 0 S) :
      fderiv ℝ (e t) = fun y => J (t,y) :=
    funext fun x => (hder t ht x).fderiv
  refine ⟨?_,hdu.congr_right (fun q hq => (hder q.1 hq q.2).fderiv.symm)⟩
  intro t ht
  apply contDiff_one_iff_fderiv.mpr
  refine ⟨fun x => (hder t ht x).differentiableAt,?_⟩
  rw [hdf _ ht]
  exact (htime t ht).continuous (Eventually.frequently
    (Eventually.of_forall fun n => (hc n t ht).continuous_fderiv one_ne_zero))

end ArXivV3.Details.Mollified

namespace ArXivV3.Details.Mollified
open HFM.Revised

theorem uniform_avg {r : ℕ → ℝ} (η : ∀ n, Blob (r n))
    (hr : Tendsto r atTop (𝓝 0))
    (S β H : ℝ) (hβ : 0 < β)
    (ρ : ℕ → ℝ → Space → ℝ) (σ : ℝ → Space → ℝ)
    (hc : ∀ n t, t ∈ Icc 0 S → Continuous (ρ n t))
    (hh : ∀ n t, t ∈ Icc 0 S → F03Field.HolderControl β H (ρ n t))
    (hu : TendstoUniformlyOn (fun n (q : ℝ × Space) => ρ n q.1 q.2)
      (fun q => σ q.1 q.2) atTop (slab S)) :
    TendstoUniformlyOn (fun n (q : ℝ × Space) => avg (η n) (ρ n q.1) q.2)
      (fun q => σ q.1 q.2) atTop (slab S) := by
  have ht : Tendsto (fun n => H * (r n)^β) atTop (𝓝 0) := by
    simpa [Real.zero_rpow hβ.ne'] using
      (hr.rpow_const (Or.inr hβ.le)).const_mul H
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hε' : 0 < ε/2 := half_pos hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ hε', ht.eventually (gt_mem_nhds hε')]
    with n hn hrn q hq
  refine (dist_triangle _ (ρ n q.1 q.2) _).trans_lt ?_
  have ha := error (η n) β H hβ.le (ρ n q.1) (hc n q.1 hq) (hh n q.1 hq) q.2
  rw [dist_comm (ρ n q.1 q.2), Real.dist_eq (avg _ _ _)]
  exact (add_lt_add (hn q hq) (ha.trans_lt hrn)).trans_eq (add_halves _)

theorem field_bound (W : Exponents) (β M H : ℝ) (hβ : 0 < β) (hb : β < 1)
    (hM : 0 ≤ M) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : Space → ℝ,
      F03Field.DensityControl W.legacy M ρ → F03Field.HolderControl β H ρ →
      ∀ x, ‖F03Field.field ρ x‖ ≤ C ∧ ‖fderiv ℝ (F03Field.field ρ) x‖ ≤ C := by
  obtain ⟨B,hB,hg⟩ := F03Field.field_gradient_holder_epsilon_bound W.legacy β hβ hb
  let A := 4*Real.pi*∫ r in Ici (0:ℝ), spatialProfile W.legacy r
  refine ⟨M*|A| + (B*H+B*M),by positivity,?_⟩
  intro ρ hc hh x
  constructor
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    obtain ⟨hi,hu⟩ := spatial_majorant W.legacy x
    apply (norm_integral_le_of_norm_le (hi.const_mul M) ?_).trans
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hu.trans (le_abs_self A)) hM
    filter_upwards [] with y
    rw [norm_smul,Real.norm_eq_abs,F03Kernel.norm_coulomb]
    exact (mul_le_mul_of_nonneg_right (hc.envelope y) (by positivity)).trans_eq (by ring)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    simpa using hg M H ρ hc hh 1 zero_lt_one le_rfl x

end ArXivV3.Details.Mollified

namespace ArXivV3.Details.Mollified
open HFM.Revised

def jointError (S : ℝ) (F G : ℝ → Space → Space) : ℝ :=
  ⨆ q : slab S, ‖F q.1.1 q.1.2 - G q.1.1 q.1.2‖ +
    ‖fderiv ℝ (F q.1.1) q.1.2 - fderiv ℝ (G q.1.1) q.1.2‖

/-- Time-uniform convergence in the bounded spatial C¹ norm. Includes the
bounds, the identifications of the derivatives, and both uniform limits. -/
structure Converges (S : ℝ) (F : ℕ → ℝ → Space → Space) (G : ℝ → Space → Space) : Prop where
  c1 : ∀ n t, t ∈ Icc 0 S → ContDiff ℝ 1 (F n t)
  limit_c1 : ∀ t ∈ Icc 0 S, ContDiff ℝ 1 (G t)
  bound : ∃ C : ℝ, 0 ≤ C ∧
    (∀ n t, t ∈ Icc 0 S → ∀ x, ‖F n t x‖ ≤ C ∧ ‖fderiv ℝ (F n t) x‖ ≤ C) ∧
    (∀ t ∈ Icc 0 S, ∀ x, ‖G t x‖ ≤ C ∧ ‖fderiv ℝ (G t) x‖ ≤ C)
  values : TendstoUniformlyOn (fun n (q : ℝ × Space) => F n q.1 q.2)
    (fun q => G q.1 q.2) atTop (slab S)
  gradients : TendstoUniformlyOn (fun n (q : ℝ × Space) => fderiv ℝ (F n q.1) q.2)
    (fun q => fderiv ℝ (G q.1) q.2) atTop (slab S)
  sup_norm : Tendsto (fun n => jointError S (F n) G) atTop (𝓝 0)

theorem complete (S : ℝ) (hS : 0 ≤ S) (F : ℕ → ℝ → Space → Space) (G : ℝ → Space → Space)
    (hc : ∀ n t, t ∈ Icc 0 S → ContDiff ℝ 1 (F n t))
    (hb : ∃ C : ℝ, 0 ≤ C ∧
      ∀ n t, t ∈ Icc 0 S → ∀ x, ‖F n t x‖ ≤ C ∧ ‖fderiv ℝ (F n t) x‖ ≤ C)
    (hv : TendstoUniformlyOn (fun n (q : ℝ × Space) => F n q.1 q.2)
      (fun q => G q.1 q.2) atTop (slab S))
    (hD : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n →
      ∀ q ∈ slab S, ‖fderiv ℝ (F m q.1) q.2 - fderiv ℝ (F n q.1) q.2‖ < ε) :
    Converges S F G := by
  obtain ⟨hcl,hg⟩ := uniform_grad S F G hc hv hD
  obtain ⟨C,hC,hbn⟩ := hb
  have hbg (t : ℝ) (ht : t ∈ Icc 0 S) (x : Space) :
      ‖G t x‖ ≤ C ∧ ‖fderiv ℝ (G t) x‖ ≤ C :=
    ⟨le_of_tendsto (hv.tendsto_at (x := (t,x)) ht).norm
       (Eventually.of_forall (fun n => (hbn n t ht x).1)),
     le_of_tendsto (hg.tendsto_at (x := (t,x)) ht).norm
       (Eventually.of_forall (fun n => (hbn n t ht x).2))⟩
  refine ⟨hc,hcl,⟨C,hC,hbn,hbg⟩,hv,hg,?_⟩
  have : Nonempty (slab S) := ⟨⟨(0,0),⟨le_rfl,hS⟩⟩⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/3 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hv (ε/3) he,
    Metric.tendstoUniformlyOn_iff.mp hg (ε/3) he] with n hn hdn
  have hp : 0 ≤ jointError S (F n) G := by
    apply Real.iSup_nonneg
    intro q
    positivity
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hp]
  refine lt_of_le_of_lt (b := ε/3+ε/3) (ciSup_le ?_) (by linarith)
  intro q
  have h1 := hn q q.2
  have h2 := hdn q q.2
  rw [dist_comm,dist_eq_norm] at h1 h2
  exact add_le_add h1.le h2.le
end ArXivV3.Details.Mollified

namespace ArXivV3.Details.Mollified
open HFM.Revised

theorem continuous_holder {β H : ℝ} {ρ : Space → ℝ} (hb : 0 < β)
    (ha : F03Field.HolderControl β H ρ) : Continuous ρ := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have h₀ : Tendsto (fun y => H * ‖y-x‖^β) (𝓝 x) (𝓝 0) := by
    have h : Tendsto (fun y => ‖y-x‖) (𝓝 x) (𝓝 0) := by
      have ht : Tendsto (fun y : Space => y) (𝓝 x) (𝓝 x) := tendsto_id
      simpa using (ht.sub (tendsto_const_nhds (x := x))).norm
    simpa [Real.zero_rpow hb.ne'] using (h.rpow_const (Or.inr hb.le)).const_mul H
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) (fun y => by rw [Real.dist_eq]; exact ha.2 y x) h₀

/-- The gradient is identified by uniform convergence of derivatives, after
bounding the mollified densities and their Hölder constants uniformly. -/
theorem uniform_fields {r : ℕ → ℝ} (η : ∀ n, Blob (r n))
    (hr : Tendsto r atTop (𝓝 0)) (W : Exponents) (S M β H : ℝ) (hS : 0 ≤ S)
    (hM : 0 ≤ M) (hβ : 0 < β) (hb : β < 1) (hH : 0 ≤ H)
    (ρ : ℕ → ℝ → Space → ℝ) (σ : ℝ → Space → ℝ)
    (hc : ∀ t ∈ Icc 0 S, Measurable (σ t))
    (hv : ∀ n t, t ∈ Icc 0 S → ∀ x, |ρ n t x| ≤ M*wZero W.a x)
    (hs : ∀ t ∈ Icc 0 S, ∀ x, |σ t x| ≤ M*wZero W.a x)
    (hh : ∀ n t, t ∈ Icc 0 S → F03Field.HolderControl β H (ρ n t))
    (hu : TendstoUniformlyOn (fun n (q : ℝ × Space) => ρ n q.1 q.2)
      (fun q => σ q.1 q.2) atTop (slab S)) :
    (∀ n t, t ∈ Icc 0 S → ∀ x, Integrable (fun y => ρ n t y • K (η n) (x-y)) ∧
      E (η n) (ρ n t) x = F03Field.field (avg (η n) (ρ n t)) x) ∧
    (∀ n t, t ∈ Icc 0 S → ∀ x, |avg (η n) (ρ n t) x - ρ n t x| ≤ H * (r n) ^ β) ∧
    TendstoUniformlyOn (fun n (q : ℝ × Space) => avg (η n) (ρ n q.1) q.2)
      (fun q => σ q.1 q.2) atTop (slab S) ∧
    Converges S (fun n t => E (η n) (ρ n t)) (fun t => F03Field.field (σ t)) := by
  have hct (n t) (ht : t ∈ Icc 0 S) := continuous_holder hβ (hh n t ht)
  have he (n t) (ht : t ∈ Icc 0 S) :=
    kernel_swap (η n) W M hM (ρ n t) (hct n t ht) (hv n t ht)
  have hu' := uniform_avg η hr S β H hβ ρ σ hct hh hu
  refine ⟨he,fun n t ht => error (η n) β H hβ.le _ (hct n t ht) (hh n t ht),hu',?_⟩
  let A := M*(1+2:ℝ)^W.a
  have hMA : M ≤ A := le_mul_of_one_le_right hM (Real.one_le_rpow
    (by norm_num) (by linarith [W.a_gt]))
  have hA := hM.trans hMA
  let u := fun n t => avg (η n) (ρ n t)
  have hdc (n t) (ht : t ∈ Icc 0 S) : F03Field.DensityControl W.legacy A (u n t) :=
    control (η n) W M hM _ (hct n t ht) (hv n t ht)
  have hhd (n t) (ht : t ∈ Icc 0 S) :=
    holder (η n) β H _ (hct n t ht) (hh n t ht)
  have hhσ (t) (ht : t ∈ Icc 0 S) (x : Space) : |σ t x| ≤ A*HFM.spatialWeight W.legacy x := by
    rw [wt]
    exact (hs t ht x).trans (mul_le_mul_of_nonneg_right hMA (by unfold wZero bracket; positivity))
  have hv' := uniform_coulomb_convergence W A S hA u σ
    (fun n t ht => (hdc n t ht).c1.continuous.measurable) hc
    (fun n t ht => (hdc n t ht).envelope) hhσ hu'
  have hg := density_convergence_field_gradient_cauchy W β A H S hβ hb hA hH u σ hdc hhd hu'
  have heq (n t) (ht : t ∈ Icc 0 S) : E (η n) (ρ n t) = F03Field.field (u n t) :=
    funext (fun x => (he n t ht x).2)
  apply complete S hS
  · intro n t ht
    rw [heq n t ht]
    exact (F03Field.field_principal_value W.legacy A _ (hdc n t ht)).1
  · obtain ⟨C,hC,hb'⟩ := field_bound W β A H hβ hb hA hH
    refine ⟨C,hC,?_⟩
    intro n t ht
    rw [heq n t ht]
    exact hb' _ (hdc n t ht) (hhd n t ht)
  · apply hv'.congr
    filter_upwards [] with n q hq
    exact congrFun (heq n q.1 hq).symm q.2
  · intro ε hε
    obtain ⟨N,hN⟩ := hg ε hε
    refine ⟨N,?_⟩
    intro m n hm hn q hq
    rw [heq m q.1 hq,heq n q.1 hq]
    exact hN m n hm hn q hq

#print axioms uniform_fields
end ArXivV3.Details.Mollified

namespace ArXivV3.Details.Mollified
open HFM.Revised

/-- The n-th positive integer is indexed by n-1 in Lean. -/
def scale (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem scale_tends_zero : Tendsto scale atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def standard (n : ℕ) : Blob (scale n) := by
  have h : 0 < scale n := by unfold scale; positivity
  let φ : ContDiffBump (0 : Space) := ⟨scale n/2,scale n,by linarith,by linarith⟩
  refine ⟨φ.normed volume, ⟨h,?_⟩,φ.nonneg_normed,φ.integral_normed,?_,φ.contDiff_normed⟩
  · unfold scale; rw [div_le_iff₀ (by positivity),one_mul]; simp
  · intro z hz
    have hmem : z ∈ Function.support (φ.normed volume) := hz
    rw [φ.support_normed_eq,Metric.mem_ball,dist_zero_right] at hmem
    exact hmem.le

theorem position_envelope (W : Exponents) (C : ℝ) (hC : 0 ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (f : Distribution) (t : ℝ),
      (∀ z, |f t z| ≤ C * solutionWeight W .relativistic t z) →
      ∀ x, |density f t x| ≤ M*wZero W.a x := by
  let I := ∫ p : Space, HFM.momentumWeight W.legacy p
  have hI : 0 ≤ I := integral_nonneg (fun _ => by unfold HFM.momentumWeight gamma bracket; positivity)
  refine ⟨C*I,by positivity,?_⟩
  intro f t hv x
  have hm := (HFM.momentumWeight_integrable W.legacy).const_mul (C*wZero W.a x)
  rw [density,← Real.norm_eq_abs]
  have he : (∫ p : Space, C*wZero W.a x * HFM.momentumWeight W.legacy p) =
      C*I*wZero W.a x := by rw [integral_const_mul]; unfold I; ring
  rw [← he]
  apply norm_integral_le_of_norm_le hm
  filter_upwards [] with p
  rw [Real.norm_eq_abs,mul_assoc]
  exact hv (x,p)

/-- The local phase-space convergence used on page 9. -/
def CompactLimit (S : ℝ) (f : ℕ → Distribution) (g : Distribution) : Prop :=
  ∀ A : Set (ℝ × Phase), IsCompact A → A ⊆ {q | q.1 ∈ Icc 0 S} →
    TendstoUniformlyOn (fun n (q : ℝ × Phase) => f n q.1 q.2)
      (fun q => g q.1 q.2) atTop A

theorem inherited (W : Exponents) (S C : ℝ) (f : ℕ → Distribution) (g : Distribution)
    (hc : ∀ n t, t ∈ Icc 0 S → Continuous (f n t))
    (hv : ∀ n t, t ∈ Icc 0 S → ∀ z, |f n t z| ≤ C * solutionWeight W .relativistic t z)
    (hu : CompactLimit S f g) :
    (∀ t ∈ Icc 0 S, Continuous (g t)) ∧
    (∀ t ∈ Icc 0 S, ∀ z, |g t z| ≤ C * solutionWeight W .relativistic t z) := by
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
end ArXivV3.Details.Mollified

namespace ArXivV3.Details
open HFM.Revised Mollified

/-- Equation (2.7) for the actual K_n = K * η_n. The inputs are precisely
the uniform weighted value and unweighted derivative estimates and the
compact convergence used on page 9, after subsequence extraction. No
assumption of convergence of densities or fields, differentiability of
the original densities, or finite mass is needed. The radii can be
1/(n+1), or 1/(φ(n)+1) after a strictly increasing extraction. -/
theorem eq_2_7 {r : ℕ → ℝ} (η : ∀ n, Blob (r n))
    (hr : Tendsto r atTop (𝓝 0))
    (W : Exponents) (S C : ℝ) (hS : 0 ≤ S) (hC : 0 ≤ C)
    (f : ℕ → Distribution) (g : Distribution)
    (hc : ∀ n t, t ∈ Icc 0 S → ContDiff ℝ 1 (f n t))
    (hv : ∀ n t, t ∈ Icc 0 S → ∀ z, |f n t z| ≤ C * solutionWeight W .relativistic t z)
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
  obtain ⟨hcg,hvg⟩ := inherited W S C f g hcn hv hu
  obtain ⟨hin,hig,hρ⟩ := density_limit_global W .relativistic S C hS hC f g hcn hcg hv hvg hu
  obtain ⟨M,hM,hbnd⟩ := position_envelope W C hC
  obtain ⟨H,hH,hhold⟩ := Growth.density_regular W C C hC hC
  have hh (n t) (ht : t ∈ Icc 0 S) : F03Field.HolderControl β H (ρ n t) := by
    refine ⟨hH,?_⟩
    intro x y
    have h := hhold (f n t) 1 le_rfl (hc n t ht) (hv n t ht)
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
    refine ((spatial_majorant W.legacy x).1.const_mul M).mono'
      ((hs t ht).smul (hm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable ?_
    filter_upwards [] with y
    rw [norm_smul,Real.norm_eq_abs,F03Kernel.norm_coulomb,Mollified.wt]
    exact (mul_le_mul_of_nonneg_right (hbnd g t (hvg t ht) y) (by positivity)).trans_eq (by ring)
  obtain ⟨he,herr,havg,hfields⟩ := uniform_fields η hr W S M β H hS hM hβ hb' hH ρ
    (density g) hs (fun n t ht => hbnd (f n) t (hv n t ht))
      (fun t ht => hbnd g t (hvg t ht)) hh hρ
  exact ⟨hin,fun t ht x => ⟨hig t ht x,hi t ht x⟩,hρ,he,
    ⟨H,hH,fun n t ht => ⟨hh n t ht,holder (η n) β H _
      (continuous_holder hβ (hh n t ht)) (hh n t ht),herr n t ht⟩⟩,havg,hfields⟩

#print axioms eq_2_7
end ArXivV3.Details

/-! ## Page 8. Constructing the regularized flows. -/

namespace ArXivV3.Details.Regularization
open Mollified F04Flow
open HFM.Revised

/-- A kernel K * η is bounded C¹. Its constants in this lemma may depend
on η. These constants are used only in constructing the approximate flow. -/
theorem fixed_kernel {r : ℝ} (η : Blob r) :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ x, ‖Mollified.K η x‖ ≤ L ∧ ‖fderiv ℝ (Mollified.K η) x‖ ≤ L) ∧
      ∀ x y, ‖Mollified.K η x - Mollified.K η y‖ ≤ L*‖x-y‖ := by
  let W : Exponents := ⟨2,4,by norm_num,by norm_num⟩
  obtain ⟨B,hB⟩ := (compact η).exists_bound_of_continuous η.smooth.continuous
  have hB0 := (norm_nonneg _).trans (hB 0)
  have henv (x : Space) : |η.fn x| ≤ (2*B) * HFM.spatialWeight W.legacy x := by
    rw [Mollified.wt]
    by_cases hz : η.fn x = 0
    · rw [hz,abs_zero]
      unfold wZero bracket
      positivity
    have hx : ‖x‖ ≤ 1 := (η.supp x hz).trans η.radius.2
    have he : wZero W.a x = (1+‖x‖^2)⁻¹ := by
      change (Real.sqrt (1+‖x‖^2))^(-(2:ℝ))=_
      rw [Real.rpow_neg (by positivity), Real.rpow_two,Real.sq_sqrt (by positivity)]
    rw [he,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    have hv := hB x
    rw [Real.norm_eq_abs] at hv
    have hp : 1+‖x‖^2 ≤ (2:ℝ) := by nlinarith [norm_nonneg x]
    exact (mul_le_mul hv hp (by positivity) hB0).trans_eq (mul_comm _ _)
  have hgrad : BddAbove (range (fun x => ‖fderiv ℝ η.fn x‖)) := by
    obtain ⟨M,hM⟩ := ((compact η).fderiv ℝ).exists_bound_of_continuous
      (η.smooth.continuous_fderiv one_ne_zero)
    exact ⟨M,by rintro _ ⟨x,rfl⟩; exact hM _⟩
  have hρ : F03Field.DensityControl W.legacy (2*B) η.fn :=
    ⟨by positivity,η.smooth,henv,hgrad⟩
  obtain ⟨C,_,hg⟩ := F03Field.field_gradient_log_bound W.legacy (2*B) (by positivity)
  let J := 4*Real.pi*∫ s in Ici (0:ℝ), spatialProfile W.legacy s
  let L := max (2*B*|J|) (C * (1+Real.log (1+F03Field.gradientNorm η.fn)))
  have hd (x : Space) : ‖fderiv ℝ (Mollified.K η) x‖ ≤ L := (hg η.fn hρ x).trans (le_max_right _ _)
  refine ⟨L,le_trans (by positivity) (le_max_left _ _),fun x => ⟨?_,hd x⟩,?_⟩
  · obtain ⟨hi,hj⟩ := spatial_majorant W.legacy x
    apply le_trans _ (le_max_left _ _)
    unfold Mollified.K
    apply (norm_integral_le_of_norm_le (hi.const_mul (2*B)) ?_).trans
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hj.trans (le_abs_self J)) (by positivity)
    filter_upwards [] with z
    rw [norm_smul,Real.norm_eq_abs,F03Kernel.norm_coulomb]
    exact (mul_le_mul_of_nonneg_right (henv z) (by positivity)).trans_eq (by ring)
  intro x y
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (K_c1 η).differentiable one_ne_zero z) (fun z _ => hd z)
    convex_univ (mem_univ y) (mem_univ x)
end ArXivV3.Details.Regularization

namespace ArXivV3.Details.Regularization
open Mollified F04Flow
attribute [local instance] Measure.Subtype.measureSpace

/-- A label space with the restricted volume measure. Its compactness is
used for the Banach space of continuous maps in the ODE on page 8. -/
structure Cloud (S : Set Phase) {r : ℝ} (η : Blob r) where
  a : S → ℝ
  hi : Integrable a
  L : ℝ
  hL : 0 ≤ L
  hK : ∀ x, ‖Mollified.K η x‖ ≤ L ∧ ‖fderiv ℝ (Mollified.K η) x‖ ≤ L
  lip : ∀ x y, ‖Mollified.K η x-Mollified.K η y‖ ≤ L*‖x-y‖

namespace Cloud
variable {r : ℝ} {η : Blob r} {S : Set Phase} [CompactSpace S] (c : Cloud S η)

def count : ℝ := ∫ z, ‖c.a z‖ * c.L

omit [CompactSpace S] in
theorem nonnegative : 0 ≤ c.count :=
  integral_nonneg (fun _ => mul_nonneg (norm_nonneg _) c.hL)

def sample {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (k : Space → Y)
    (X : C(S,Phase)) (x : Space) := ∫ z, c.a z • k (x - (X z).1)

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (k : Space → Y)

omit [CompactSpace S] in
theorem finite_sample (hk : Continuous k) (hb : ∀ y, ‖k y‖ ≤ c.L) (X : C(S,Phase)) (x : Space) :
    Integrable (fun z => c.a z • k (x - (X z).1)) := by
  apply (c.hi.norm.mul_const c.L).mono'
    (c.hi.aestronglyMeasurable.smul
      (hk.comp (continuous_const.sub X.continuous.fst)).aestronglyMeasurable)
  filter_upwards [] with z
  change ‖c.a z • k (x-(X z).1)‖ ≤ ‖c.a z‖ * c.L
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

omit [CompactSpace S] in
theorem sample_bound (hb : ∀ y, ‖k y‖ ≤ c.L) (X : C(S,Phase)) (x : Space) :
    ‖c.sample k X x‖ ≤ c.count := by
  apply norm_integral_le_of_norm_le (c.hi.norm.mul_const c.L)
  filter_upwards [] with z
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

theorem sample_cont (hk : Continuous k) (hb : ∀ y, ‖k y‖ ≤ c.L) :
    Continuous (fun p : C(S,Phase) × Space => c.sample k p.1 p.2) := by
  unfold sample
  refine continuous_of_dominated
    (fun p => (c.finite_sample k hk hb p.1 p.2).aestronglyMeasurable) ?_
    (c.hi.norm.mul_const c.L) ?_
  · intro p
    filter_upwards [] with z
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  filter_upwards [] with z
  have hc : Continuous (fun X : C(S,Phase) => X z) :=
    (ContinuousMap.evalCLM ℝ z (M := Phase)).continuous
  exact continuous_const.smul (hk.comp (continuous_snd.sub (hc.comp continuous_fst).fst))

def force (X : C(S,Phase)) (x : Space) := c.sample (Mollified.K η) X x

theorem force_cont :
    Continuous (fun p : C(S,Phase) × Space => c.force p.1 p.2) :=
  c.sample_cont _ (K_c1 η).continuous (fun x => (c.hK x).1)

omit [CompactSpace S] in
theorem derivative (X : C(S,Phase)) (x : Space) :
    HasFDerivAt (c.force X) (c.sample (fderiv ℝ (Mollified.K η)) X x) x := by
  have hk := K_c1 η
  have hh := c.finite_sample _ hk.continuous (fun x => (c.hK x).1) X
  have hd := c.finite_sample _ (hk.continuous_fderiv one_ne_zero) (fun x => (c.hK x).2) X
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x z => c.a z • Mollified.K η (x-(X z).1))
    (F' := fun x z => c.a z • fderiv ℝ (Mollified.K η) (x-(X z).1))
    univ_mem (Eventually.of_forall fun y => (hh y).aestronglyMeasurable) (hh x)
    (hd x).aestronglyMeasurable ?_ (c.hi.norm.mul_const c.L) ?_
  · filter_upwards [] with z y _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (c.hK _).2 (norm_nonneg _)
  filter_upwards [] with z y _
  have h := (hk.differentiable one_ne_zero (y-(X z).1)).hasFDerivAt
  simpa [Pi.smul_def,Function.comp_def] using ((h.comp y ((hasFDerivAt_id y).sub_const (X z).1)).const_smul (c.a z))

theorem force_Dcont :
    Continuous (fun p : C(S,Phase) × Space => fderiv ℝ (c.force p.1) p.2) := by
  simp_rw [(c.derivative _ _).fderiv]
  exact c.sample_cont _ ((K_c1 η).continuous_fderiv one_ne_zero) (fun x => (c.hK x).2)
end Cloud
end ArXivV3.Details.Regularization

namespace ArXivV3.Details.Regularization
open Mollified F04Flow
attribute [local instance] Measure.Subtype.measureSpace
namespace Cloud
variable {r : ℝ} {η : Blob r} {S : Set Phase} [CompactSpace S] (c : Cloud S η)

/-- This is the autonomous vector field on C(supp f₀,n; ℝ⁶). -/
def drive (X : C(S,Phase)) : C(S,Phase) :=
  ⟨fun z => (velocity .relativistic (X z).2, c.force X (X z).1),by
    have h₁ : Continuous (fun z : S => velocity .relativistic (X z).2) :=
      (F04Velocity.contDiff_velocity .relativistic).continuous.comp X.continuous.snd
    have hfix : Continuous (c.force X) :=
      continuous_iff_continuousAt.mpr fun y => (c.derivative X y).continuousAt
    have h₂ : Continuous (fun z : S => c.force X (X z).1) := hfix.comp X.continuous.fst
    exact h₁.prodMk h₂⟩

theorem force_lip (X Y : C(S,Phase)) (v : S) :
    ‖c.force X (X v).1 - c.force Y (Y v).1‖ ≤ 2*c.count*‖X-Y‖ := by
  have hi (U : C(S,Phase)) := c.finite_sample _ (K_c1 η).continuous
    (fun y => (c.hK y).1) U (U v).1
  unfold force sample
  rw [← integral_sub (hi X) (hi Y)]
  have he : (∫ z, ‖c.a z‖ * c.L * (2*‖X-Y‖)) = 2*c.count*‖X-Y‖ := by
    rw [integral_mul_const]; unfold count; ring
  apply (norm_integral_le_of_norm_le ((c.hi.norm.mul_const c.L).mul_const _) ?_).trans_eq he
  filter_upwards [] with z
  rw [← smul_sub,norm_smul,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((c.lip _ _).trans ?_) (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ c.hL
  have hs (w : S) : ‖(X w).1 - (Y w).1‖ ≤ ‖X-Y‖ :=
    (norm_fst_le (X w-Y w)).trans ((X-Y).norm_coe_le_norm w)
  rw [sub_sub_sub_comm,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hs v) (hs z))

theorem drive_lip : ∃ L : ℝ≥0, LipschitzWith L c.drive := by
  let L := max 1 (2*c.count)
  have hL : 0 ≤ L := zero_le_one.trans (le_max_left _ _)
  refine ⟨⟨L,hL⟩,LipschitzWith.of_dist_le_mul fun X Y => ?_⟩
  simp only [dist_eq_norm]
  apply (ContinuousMap.norm_le (c.drive X - c.drive Y) (mul_nonneg hL (norm_nonneg (X-Y)))).2
  intro v
  change ‖(velocity .relativistic (X v).2, c.force X (X v).1) -
    (velocity .relativistic (Y v).2, c.force Y (Y v).1)‖ ≤ _
  rw [Prod.norm_def]
  apply max_le
  · have hh := (F04Velocity.lipschitzWith_velocity .relativistic).dist_le_mul (X v).2 (Y v).2
    rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul] at hh
    exact (hh.trans ((norm_snd_le (X v-Y v)).trans ((X-Y).norm_coe_le_norm v))).trans
      (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
  · exact (c.force_lip X Y v).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

def labels (S : Set Phase) : C(S,Phase) := ⟨Subtype.val,continuous_subtype_val⟩

theorem ensemble : ∃ X : ℝ → C(S,Phase), ContDiff ℝ 1 X ∧ X 0 = labels S ∧
    (∀ t, HasDerivAt X (c.drive (X t)) t) ∧
    (∀ Y : ℝ → C(S,Phase), Y 0 = labels S → (∀ t, HasDerivAt Y (c.drive (Y t)) t) → Y = X) := by
  obtain ⟨L,hL⟩ := c.drive_lip
  exact F04Generic.prescribed_global_IVP (fun _ => c.drive)
    (hL.continuous.comp continuous_snd) L (fun _ => hL) 0 (labels S)
end Cloud
end ArXivV3.Details.Regularization

namespace ArXivV3.Details.Regularization
open Mollified F04Flow
attribute [local instance] Measure.Subtype.measureSpace
open F04PhaseClamp

/-- A regular force and its global phase-space field. -/
structure SmoothField (b : ℝ → Space → Space) (F : GlobalField Phase) : Prop where
  actual : ∀ t z, F.toFun t z = (velocity .relativistic z.2, b t z.1)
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
theorem regular_field (X : ℝ → C(S,Phase)) (hX : Continuous X) :
    ∃ F : GlobalField Phase, SmoothField (fun t => c.force (X t)) F := by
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
  have hp := phaseField_joint_continuity .relativistic b hv hd
  have hl := phaseField_lipschitz .relativistic b B hdiff hb
  let F : GlobalField Phase := ⟨phaseField .relativistic b,hp.1,max 1 B,hl.2⟩
  have hdF (t : ℝ) : Differentiable ℝ (F.toFun t) := fun z =>
    (phaseField_hasFDerivAt .relativistic b t (hdiff t) z).1.differentiableAt
  have hDF : Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) := by
    have he : (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) =
        (fun q : ℝ × Phase => phaseDerivative .relativistic b q.1 q.2) :=
      funext fun q => (phaseField_hasFDerivAt .relativistic b q.1 (hdiff q.1) q.2).2
    rw [he]
    exact hp.2
  have hbound (t : ℝ) (z : Phase) : ‖fderiv ℝ (F.toFun t) z‖ ≤ F.K := by
    rw [(phaseField_hasFDerivAt .relativistic b t (hdiff t) z).2]
    exact hl.1 t z
  have htrace (t : ℝ) (z : Phase) :
      LinearMap.trace ℝ Phase (fderiv ℝ (F.toFun t) z).toLinearMap = 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℝ phaseBasis]
    exact phaseField_fderiv_trace_zero .relativistic b t (hdiff t) z
  refine ⟨F,fun _ _ => rfl,hv,hd,hdiff,⟨B,?_⟩,hdF,hDF,hbound,fun t s =>
    (F04JacobianVolume.flow_measurePreserving F hdF hDF F.K hbound htrace t s).1⟩
  exact fun t x => ⟨c.sample_bound _ (fun y => (c.hK y).1) (X t) x,hb t x⟩

theorem lifted : ∃ X : ℝ → C(S,Phase), X 0 = labels S ∧
    (∀ t, HasDerivAt X (c.drive (X t)) t) ∧
    (∀ Y : ℝ → C(S,Phase), Y 0 = labels S → (∀ t, HasDerivAt Y (c.drive (Y t)) t) → Y = X) ∧
    ∃ F : GlobalField Phase, SmoothField (fun t => c.force (X t)) F ∧
      ∀ t (z : S), flow F t 0 z = X t z := by
  obtain ⟨X,hX,h0,hx,hunique⟩ := c.ensemble
  obtain ⟨F,hF⟩ := c.regular_field X hX.continuous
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
variable {r : ℝ} (η : Blob r)

theorem finite_labels {a : Phase → ℝ} (hi : Integrable a) :
    Integrable (fun z : tsupport a => a z) := by
  have hs : MeasurableSet (tsupport a) := (isClosed_tsupport a).measurableSet
  have hh : Integrable a (volume.restrict (tsupport a)) := hi.restrict
  rw [← map_comap_subtype_coe hs,(MeasurableEmbedding.subtype_coe hs).integrable_map_iff] at hh
  exact hh

theorem labels_integral {a : Phase → ℝ} (v : Phase → Space) :
    (∫ z : tsupport a, a z • v z) = (∫ z : Phase, a z • v z) := by
  rw [integral_subtype (isClosed_tsupport a).measurableSet (fun z => a z • v z)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have h : a x = 0 := by by_contra h; exact hx (subset_tsupport a h)
  rw [h,zero_smul]

theorem kinetic_integrable {a : Phase → ℝ} (hi : Integrable a)
    (X : Phase → Space) (hc : Continuous X) (x : Space) :
    Integrable (fun z => a z • Mollified.K η (x-X z)) := by
  obtain ⟨L,_,hb,_⟩ := fixed_kernel η
  apply (hi.norm.mul_const L).mono'
    (hi.aestronglyMeasurable.smul
      ((K_c1 η).continuous.comp (continuous_const.sub hc)).aestronglyMeasurable)
  filter_upwards [] with z
  change ‖a z • Mollified.K η (x-X z)‖ ≤ ‖a z‖ * L
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hb _).1 (norm_nonneg _)

theorem push (a : Phase → ℝ) (f : Distribution) (t : ℝ) (X : Phase ≃ᵐ Phase)
    (hp : MeasurePreserving X volume volume) (hi : Integrable a)
    (ht : ∀ z, f t (X z) = a z) (x : Space) :
    Integrable (fun y => density f t y • Mollified.K η (x-y)) ∧
    (∫ z : Phase, a z • Mollified.K η (x - (X z).1)) = Mollified.E η (density f t) x := by
  have hf : Integrable (f t) := by
    rw [← hp.map_eq, X.measurableEmbedding.integrable_map_iff]
    rwa [show f t ∘ X = a from funext ht]
  have hg : Integrable (fun z : Phase => f t z • Mollified.K η (x-z.1))
      (volume.prod volume) := kinetic_integrable η hf Prod.fst continuous_fst x
  have he (y : Space) : (∫ p : Space, f t (y,p) • Mollified.K η (x-y)) = density f t y • Mollified.K η (x-y) :=
    integral_smul_const (fun p => f t (y,p)) _
  refine ⟨?_,?_⟩
  · simp_rw [← he]
    exact hg.integral_prod_left
  · have h := hp.integral_comp X.measurableEmbedding (fun z : Phase => f t z • Mollified.K η (x-z.1))
    simp_rw [ht] at h
    exact h.trans ((integral_prod _ hg).trans
      (integral_congr_ae (ae_of_all _ he)))
end ArXivV3.Details.Regularization

namespace ArXivV3.Details.Regularization
open Mollified F04Flow
attribute [local instance] Measure.Subtype.measureSpace
open HFM.Revised
variable {r : ℝ}

/-- Exact regularized system on all of phase space. The characteristic
description, Eulerian description, and their integrability are all recorded. -/
structure Approximation (η : Blob r) (a : Phase → ℝ)
    (F : GlobalField Phase) (f : Distribution) (b : ℝ → Space → Space) : Prop where
  regular : SmoothField b F
  c1 : ContDiff ℝ 1 (fun q : ℝ × Phase => f q.1 q.2)
  initial : ∀ z, f 0 z = a z
  pos : ∀ t z, 0 ≤ f t z
  compact : ∀ t, HasCompactSupport (f t)
  trans : ∀ t z, f t (flow F t 0 z) = a z
  pull : ∀ t z, f t z = a (flow F 0 t z)
  differential : ∀ t z, deriv (fun s => f s z) t +
    fderiv ℝ (f t) z (velocity .relativistic z.2,b t z.1) = 0
  lagrangian : ∀ t x,
    Integrable (fun z : Phase => a z • Mollified.K η (x-(flow F t 0 z).1)) ∧
    b t x = ∫ z : Phase, a z • Mollified.K η (x-(flow F t 0 z).1)
  eulerian : ∀ t x, Integrable (fun y => density f t y • Mollified.K η (x-y)) ∧
    b t x = Mollified.E η (density f t) x

/-- Solve the regularized system for arbitrary compactly supported C¹ data
by the global C(supp a; ℝ⁶) ODE and lift to all labels. -/
theorem regularized (η : Blob r) (a : Phase → ℝ) (ha : ContDiff ℝ 1 a)
    (hs : HasCompactSupport a) (hn : ∀ z, 0 ≤ a z) :
    ∃ F f b, Approximation η a F f b := by
  have : CompactSpace (tsupport a) := isCompact_iff_compactSpace.mp hs.isCompact
  obtain ⟨L,hL,hK,hLip⟩ := fixed_kernel η
  have hi : Integrable a := ha.continuous.integrable_of_hasCompactSupport hs
  let c : Cloud (tsupport a) η := ⟨fun z => a z,finite_labels hi,L,hL,hK,hLip⟩
  obtain ⟨X,_,_,_,F,hF,hX⟩ := c.lifted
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

#print axioms regularized
end ArXivV3.Details.Regularization

/-! ## Pages 8–9. Uniform control before the choice of a mollifier. -/

namespace ArXivV3.Details.Regularization
open Mollified F04Flow
attribute [local instance] Measure.Subtype.measureSpace

def amplitude (b : ℝ → Space → Space) (t : ℝ) := ⨆ x : Space, ‖b t x‖
def slope (b : ℝ → Space → Space) (t : ℝ) := ⨆ x : Space, ‖fderiv ℝ (b t) x‖
def budget (b : ℝ → Space → Space) (S : ℝ) := ∫ t in (0:ℝ)..S, amplitude b t
def growth (b : ℝ → Space → Space) (S : ℝ) := S + ∫ t in (0:ℝ)..S, slope b t

theorem sup_profile {Y : Type} [NormedAddCommGroup Y] (g : ℝ → Space → Y)
    (hc : Continuous (fun q : ℝ × Space => g q.1 q.2))
    (B : ℝ) (hb : ∀ t x, ‖g t x‖ ≤ B) :
    let m : ℝ → ℝ := fun t => ⨆ x, ‖g t x‖
    (∀ t, 0 ≤ m t) ∧ (∀ t x, ‖g t x‖ ≤ m t) ∧
    (∀ a b : ℝ, IntervalIntegrable m volume a b) := by
  intro m
  have hle (t : ℝ) (x : Space) : ‖g t x‖ ≤ m t :=
    le_ciSup (f := fun y => ‖g t y‖) ⟨B,by rintro _ ⟨y,rfl⟩;exact hb t y⟩ x
  have hn (t : ℝ) : 0 ≤ m t := (norm_nonneg _).trans (hle t 0)
  have hs : LowerSemicontinuous m := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro r
    have he : m ⁻¹' Iic r = ⋂ x, {t : ℝ | ‖g t x‖ ≤ r} := by
      ext t
      simp only [mem_preimage,mem_Iic,mem_iInter,mem_ofPred_eq]
      exact ⟨fun h x => (hle _ x).trans h,fun h => ciSup_le h⟩
    rw [he]
    refine isClosed_iInter (fun x => ?_)
    have hh : Continuous (fun t => g t x) := hc.comp (continuous_id.prodMk continuous_const)
    exact isClosed_le hh.norm continuous_const
  refine ⟨hn,hle,?_⟩
  intro a b
  rw [intervalIntegrable_iff]
  have hi : IntegrableOn (fun _ : ℝ => B) (uIcc a b) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_uIcc
  apply (hi.mono_set uIoc_subset_uIcc).mono' hs.measurable.aestronglyMeasurable
  filter_upwards [] with t
  rw [Real.norm_eq_abs,abs_of_nonneg (hn t)]
  exact ciSup_le (hb t)

variable {r : ℝ} {η : Blob r} {a : Phase → ℝ} {f : Distribution}
  {F : GlobalField Phase} {b : ℝ → Space → Space}

namespace Approximation
theorem values (h : Approximation η a F f b) :
    (∀ t, 0 ≤ amplitude b t) ∧ (∀ t x, ‖b t x‖ ≤ amplitude b t) ∧
    (∀ u v : ℝ, IntervalIntegrable (amplitude b) volume u v) := by
  obtain ⟨B,hB⟩ := h.regular.uniform
  exact sup_profile b h.regular.value_cont B (fun t x => (hB t x).1)

theorem slopes (h : Approximation η a F f b) :
    (∀ t, 0 ≤ slope b t) ∧ (∀ t x, ‖fderiv ℝ (b t) x‖ ≤ slope b t) ∧
    (∀ u v : ℝ, IntervalIntegrable (slope b) volume u v) := by
  obtain ⟨B,hB⟩ := h.regular.uniform
  exact sup_profile (fun t => fderiv ℝ (b t)) h.regular.gradient_cont B
    (fun t x => (hB t x).2)

theorem force_lip (h : Approximation η a F f b) (t : ℝ) (x y : Space) :
    ‖b t x - b t y‖ ≤ slope b t * ‖x-y‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => h.regular.differentiable t z) (fun z _ => h.slopes.2.1 t z)
    (convex_univ : Convex ℝ (univ : Set Space)) (mem_univ y) (mem_univ x)

theorem trajectory (h : Approximation η a F f b) (t : ℝ) (z : Phase) :
    HasDerivAt (fun u => flow F u 0 z)
      (velocity .relativistic (flow F t 0 z).2,b t (flow F t 0 z).1) t := by
  have hd := (flow_trajectory F 0 z).2 t
  rw [h.regular.actual] at hd
  exact hd

theorem growth_nonneg (h : Approximation η a F f b) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ growth b s :=
  add_nonneg hs (intervalIntegral.integral_nonneg hs (fun t _ => h.slopes.1 t))

theorem budget_mono (h : Approximation η a F f b) {s t : ℝ} (_hs : 0 ≤ s) (ht : s ≤ t) :
    budget b s ≤ budget b t := by
  unfold budget
  have ha := intervalIntegral.integral_add_adjacent_intervals (h.values.2.2 0 s) (h.values.2.2 s t)
  rw [← ha]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht (fun t _ => h.values.1 t))
end Approximation
end ArXivV3.Details.Regularization

namespace ArXivV3.Details.Regularization
open Mollified F04Flow
attribute [local instance] Measure.Subtype.measureSpace
open HFM.Revised
variable {r : ℝ} {η : Blob r} {a : Phase → ℝ} {f : Distribution}
  {F : GlobalField Phase} {b : ℝ → Space → Space}
namespace Approximation
open Growth

theorem inverse_lip (h : Approximation η a F f b) (S : ℝ) (hS : 0 ≤ S) (z y : Phase) :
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
  let u := fun t => velocity .relativistic (Z t a₁).2 - velocity .relativistic (Z t a₂).2
  let w := fun t => b t (Z t a₁).1 - b t (Z t a₂).1
  let d := fun t => d2 (Z t a₁) (Z t a₂)
  let q := fun t => (2*inner ℝ (x t) (u t) + 2*inner ℝ (p t) (w t)) / d t
  have hpos (t : ℝ) : 0 < d t := d2_pos ((flow_inverse F t 0).1.injective.ne hne)
  have hz (v : Phase) : Continuous (fun t => Z t v) := (flow_trajectory F 0 v).1.continuous
  have hx : Continuous x := (hz a₁).fst.sub (hz a₂).fst
  have hp : Continuous p := (hz a₁).snd.sub (hz a₂).snd
  have hv := (F04Velocity.contDiff_velocity .relativistic).continuous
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
      (F04Velocity.lipschitzWith_velocity .relativistic).dist_le_mul (Z t a₁).2 (Z t a₂).2
  have hwv : ‖w t‖ ≤ slope b t * ‖x t‖ := h.force_lip t _ _
  unfold q
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (hpos t),div_le_iff₀ (hpos t)]
  exact pair_rate _ _ _ _ _ (h.slopes.1 t) huv hwv
end Approximation
end ArXivV3.Details.Regularization

namespace ArXivV3.Details.Regularization
open Mollified F04Flow
attribute [local instance] Measure.Subtype.measureSpace
open HFM.Revised
variable {r : ℝ} {η : Blob r} {a : Phase → ℝ} {f : Distribution}
  {F : GlobalField Phase} {b : ℝ → Space → Space}
namespace Approximation
open Growth

theorem displacement (h : Approximation η a F f b) (s : ℝ) (hs : 0 ≤ s) (z : Phase) :
    ‖(flow F s 0 z).1-z.1‖ ≤ s ∧ ‖(flow F s 0 z).2-z.2‖ ≤ budget b s := by
  let Z := fun t => flow F t 0 z
  have hz : Continuous Z := (flow_trajectory F 0 z).1.continuous
  have hv : Continuous (fun t => velocity .relativistic (Z t).2) :=
    (F04Velocity.contDiff_velocity .relativistic).continuous.comp hz.snd
  have he : Continuous (fun t => b t (Z t).1) :=
    h.regular.value_cont.comp (continuous_id.prodMk hz.fst)
  have h0 : Z 0 = z := flow_initial F _ z
  constructor
  · have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hz.fst.continuousOn
      (fun t _ => hasFDerivAt_fst.comp_hasDerivAt t (h.trajectory t z)) (hv.intervalIntegrable _ _)
    rw [h0] at hf
    change ‖(Z s).1-z.1‖ ≤ _
    rw [← hf]
    refine le_trans (b := ∫ _ in (0:ℝ)..s, (1:ℝ)) ?_ (by simp)
    apply intervalIntegral.norm_integral_le_of_norm_le hs _ intervalIntegrable_const
    filter_upwards [] with t _
    exact F04Velocity.norm_velocity_relativistic_le_one _
  · have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hz.snd.continuousOn
      (fun t _ => hasFDerivAt_snd.comp_hasDerivAt t (h.trajectory t z)) (he.intervalIntegrable _ _)
    rw [h0] at hf
    change ‖(Z s).2-z.2‖ ≤ _
    rw [← hf]
    apply intervalIntegral.norm_integral_le_of_norm_le hs _ (h.values.2.2 0 s)
    filter_upwards [] with t _
    exact h.values.2.1 t _

def weightedCap (W : Exponents) (B : ℝ) := B*((1+2:ℝ)^W.a * (1+1:ℝ)^W.b)

theorem value (h : Approximation η a F f b)
    (W : Exponents) (B : ℝ) (hB : 0 ≤ B) (hv : ∀ z, |a z| ≤ B*taper W z)
    (s : ℝ) (hs : s ∈ Icc 0 1) (he : budget b s ≤ 1) (z : Phase) :
    |f s z| ≤ weightedCap W B*taper W z := by
  let y := flow F 0 s z
  have hy : flow F s 0 y = z := (flow_inverse F s 0).2 z
  obtain ⟨hx,hp⟩ := h.displacement s hs.1 y
  rw [hy,norm_sub_rev] at hx
  rw [hy] at hp
  have hw := displacement_weight W z.1 y.1 1 (hx.trans hs.2)
  have hm := momentum_shift W z.2 y.2 1 zero_le_one
    ((le_abs_self _).trans ((Action.gamma_lip _ _).trans (hp.trans he)))
  rw [h.pull]
  apply (hv y).trans
  unfold weightedCap taper
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hw hm
    (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (by unfold wZero bracket; positivity)) hB).trans_eq
    (by ring)

theorem grad (h : Approximation η a F f b)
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

theorem slice (h : Approximation η a F f b) (t : ℝ) : ContDiff ℝ 1 (f t) :=
  h.c1.comp (contDiff_const.prodMk contDiff_id)

end Approximation
end ArXivV3.Details.Regularization

namespace ArXivV3.Details.Regularization
open Mollified F04Flow
attribute [local instance] Measure.Subtype.measureSpace
open HFM.Revised
variable {r : ℝ} {η : Blob r} {a : Phase → ℝ} {f : Distribution}
  {F : GlobalField Phase} {b : ℝ → Space → Space}
namespace Approximation
open Growth
/-- The dependence on a fixed regularization radius disappears here.
The constants are chosen before the mollifier, datum and flow. -/
theorem logarithmic (W : Exponents) (B G : ℝ) (hB : 0 ≤ B) (hG : 0 ≤ G) :
    ∃ A V C : ℝ, 1 ≤ A ∧ 0 ≤ V ∧ 0 ≤ C ∧
    ∀ {r : ℝ} {η : Blob r} {a : Phase → ℝ} {f : Distribution}
      {F : GlobalField Phase} {b : ℝ → Space → Space}, Approximation η a F f b →
      ContDiff ℝ 1 a → (∀ z, |a z| ≤ B*taper W z) → (∀ z, ‖fderiv ℝ a z‖ ≤ G) →
      ∀ s ∈ Icc (0:ℝ) 1, budget b s ≤ 1 →
      amplitude b s ≤ V ∧ slope b s ≤ C*(1+Real.log (A*Real.exp (growth b s))) := by
  let β := 1 - 3/W.b
  have hb : 0 < W.b := by linarith [W.b_gt]
  have hβ : 0 < β := by unfold β; rw [sub_pos,div_lt_one hb]; exact W.b_gt
  have hb' : β < 1 := by unfold β; linarith [div_pos (show (0:ℝ) < 3 by norm_num) hb]
  let U := weightedCap W B
  have hU : 0 ≤ U := by unfold U weightedCap;positivity
  obtain ⟨M,hM,hρ⟩ := position_envelope W U hU
  let N := M*(1+2:ℝ)^W.a
  have hN : 0 ≤ N := by unfold N;positivity
  let J := 4*Real.pi*∫ r in Ici (0:ℝ), spatialProfile W.legacy r
  obtain ⟨H,hH,hh⟩ := density_regular W U (2*G) hU (by positivity)
  obtain ⟨C,hC,hg⟩ := F03Field.field_gradient_holder_log_bound W.legacy β N hβ hb' hN
  refine ⟨1+H,N*|J|,C,le_add_of_nonneg_right hH,by positivity,hC.le,?_⟩
  intro r η a f F b h ha hv hd s hs he
  let D := Real.exp (growth b s)
  have hD : 1 ≤ D := Real.one_le_exp_iff.mpr (h.growth_nonneg hs.1)
  have hD0 := zero_le_one.trans hD
  have hu := h.value W B hB hv s hs he
  have hρs := hρ f s hu
  have hh' : F03Field.HolderControl β (H * D^β) (density f s) :=
    ⟨by positivity,hh _ D hD (h.slice s) hu (h.grad ha G hG hd s hs.1)⟩
  have hc := continuous_holder hβ hh'
  let q := avg η (density f s)
  have hq : F03Field.DensityControl W.legacy N q := control η W M hM _ hc hρs
  have heq : b s = F03Field.field q := funext fun x =>
    (h.eulerian s x).2.trans (kernel_swap η W M hM _ hc hρs x).2
  constructor
  · unfold amplitude
    rw [heq]
    apply ciSup_le
    intro x
    obtain ⟨hi,hj⟩ := spatial_majorant W.legacy x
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
end Approximation
end ArXivV3.Details.Regularization

namespace ArXivV3.Details.Regularization
open Mollified F04Flow
attribute [local instance] Measure.Subtype.measureSpace
open HFM.Revised
variable {r : ℝ} {η : Blob r} {a : Phase → ℝ} {f : Distribution}
  {F : GlobalField Phase} {b : ℝ → Space → Space}
namespace Approximation
open Growth

/-- A uniform C¹ bound under the bootstrap assumptions on page 9.
The constants are fixed before the choice of r, η, and data. -/
theorem conditional (W : Exponents) (B G : ℝ) (hB : 0 ≤ B) (hG : 0 ≤ G) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ {r : ℝ} {η : Blob r} {a : Phase → ℝ} {f : Distribution}
      {F : GlobalField Phase} {b : ℝ → Space → Space}, Approximation η a F f b →
      ContDiff ℝ 1 a → (∀ z, |a z| ≤ B*taper W z) → (∀ z, ‖fderiv ℝ a z‖ ≤ G) →
      ∀ s ∈ Icc (0:ℝ) 1, budget b s ≤ 1 →
        (∀ z, |f s z| ≤ U*taper W z ∧ ‖fderiv ℝ (f s) z‖ ≤ U) ∧
        amplitude b s ≤ U ∧ slope b s ≤ U := by
  obtain ⟨A,V,C,hA,hV,hC,hh⟩ := logarithmic W B G hB hG
  let R := Real.exp ((1+Real.log A)*Real.exp (1*(1+C)*1)-1)
  let Y := C*(1+Real.log R)
  let U := max (max (weightedCap W B) ((2*G)*R)) (max V Y)
  have hR : 0 < R := Real.exp_pos _
  have hV' : V ≤ U := (le_max_left _ _).trans (le_max_right _ _)
  have hY : Y ≤ U := (le_max_right _ _).trans (le_max_right _ _)
  have huWeight : weightedCap W B ≤ U := (le_max_left _ _).trans (le_max_left _ _)
  have huGrad : (2*G)*R ≤ U := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨U,hV.trans hV',?_⟩
  intro r η a f F b h ha hv hd s hs he
  have hloc (t : ℝ) (ht : t ∈ Icc 0 s) :=
    hh h ha hv hd t ⟨ht.1,ht.2.trans hs.2⟩ ((h.budget_mono ht.1 ht.2).trans he)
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
  · exact (h.value W B hB hv s hs he z).trans (mul_le_mul_of_nonneg_right huWeight
      (by unfold taper wZero gamma bracket; positivity))
  · exact (h.grad ha G hG hd s hs.1 z).trans
      ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans huGrad)
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (Real.log_le_log (mul_pos (zero_lt_one.trans_le hA) (Real.exp_pos _)) h1)) hC).trans hY

#print axioms conditional
end Approximation
end ArXivV3.Details.Regularization

namespace ArXivV3.Details.Regularization
open Mollified F04Flow
attribute [local instance] Measure.Subtype.measureSpace
open HFM.Revised
variable {r : ℝ} {η : Blob r} {a : Phase → ℝ} {f : Distribution}
  {F : GlobalField Phase} {b : ℝ → Space → Space}
namespace Approximation

/-- The true time derivative is controlled by the regularized Vlasov law. -/
theorem dt (h : Approximation η a F f b)
    (U t : ℝ) (hU : 0 ≤ U) (hv : amplitude b t ≤ U)
    (hg : ∀ z, ‖fderiv ℝ (f t) z‖ ≤ U) (z : Phase) :
    ‖deriv (fun s => f s z) t‖ ≤ U*(1+U) := by
  rw [eq_neg_of_add_eq_zero_left (h.differential t z), norm_neg]
  apply ((fderiv ℝ (f t) z).le_opNorm _).trans
  apply mul_le_mul (hg z) _ (norm_nonneg _) hU
  rw [Prod.norm_def]
  exact max_le ((F04Velocity.norm_velocity_relativistic_le_one _).trans
    (le_add_of_nonneg_right hU)) (((h.values.2.1 _ _).trans hv).trans
      (le_add_of_nonneg_left zero_le_one))

theorem small_budget (h : Approximation η a F f b)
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

end Approximation

structure Uniform (W : Exponents) (S C : ℝ) (f : Distribution)
    (b : ℝ → Space → Space) : Prop where
  value : ∀ t ∈ Icc 0 S, ∀ z, |f t z| ≤ C * Growth.taper W z
  gradient : ∀ t ∈ Icc 0 S, ∀ z, ‖fderiv ℝ (f t) z‖ ≤ C
  time : ∀ t ∈ Icc 0 S, ∀ z, ‖deriv (fun r => f r z) t‖ ≤ C
  field : ∀ t ∈ Icc 0 S, ∀ x, ‖b t x‖ ≤ C ∧ ‖fderiv ℝ (b t) x‖ ≤ C
  restriction : ∀ t ∈ Icc 0 S, budget b t < 1

end ArXivV3.Details.Regularization

namespace ArXivV3.Details.Regularization
open Mollified F04Flow
attribute [local instance] Measure.Subtype.measureSpace
open HFM.Revised
variable {r : ℝ} {η : Blob r} {a : Phase → ℝ} {f : Distribution}
  {F : GlobalField Phase} {b : ℝ → Space → Space}
namespace Approximation
open Growth
/-- Uniform existence time δ = (1+C)⁻¹ in the proof on page 9. -/
theorem uniform_interval (W : Exponents) (B G : ℝ) (hB : 0 ≤ B) (hG : 0 ≤ G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ} {η : Blob r} {a : Phase → ℝ} {f : Distribution}
      {F : GlobalField Phase} {b : ℝ → Space → Space}, Approximation η a F f b →
      ContDiff ℝ 1 a → (∀ z, |a z| ≤ B*taper W z) → (∀ z, ‖fderiv ℝ a z‖ ≤ G) →
      Uniform W (1+C)⁻¹ C f b := by
  obtain ⟨U,hU,hu⟩ := conditional W B G hB hG
  let C := U*(1+U)+4*U
  have hle : U ≤ C := by unfold C; nlinarith
  have hC := hU.trans hle
  have hs : (1+C)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity : 0 < 1+C)).mpr (by linarith)
  refine ⟨C,hC,?_⟩
  intro r η a f F b h ha hv hd
  have hm := hu h ha hv hd
  have hh := h.small_budget C hC (fun t ht he => (hm t ht he).2.1.trans hle)
  have hb (t : ℝ) (ht : t ∈ Icc 0 (1+C)⁻¹) :=
    hm t ⟨ht.1,ht.2.trans hs⟩ (hh t ht).le
  refine ⟨fun t ht z => ?_,fun t ht z => ((hb t ht).1 z).2.trans hle,?_,?_,hh⟩
  · exact ((hb t ht).1 z).1.trans (mul_le_mul_of_nonneg_right hle
      (by unfold taper wZero gamma bracket; positivity))
  · intro t ht z
    exact (h.dt U t hU (hb t ht).2.1 (fun z => ((hb t ht).1 z).2) z).trans
      (le_add_of_nonneg_right (by positivity))
  · intro t ht x
    exact ⟨((h.values.2.1 t x).trans (hb t ht).2.1).trans hle,
      ((h.slopes.2.1 t x).trans (hb t ht).2.2).trans hle⟩
end Approximation

open Growth
open HFM.Revised.V3Local

/-- Smooth compact initial cutoffs and mollified kernels, with one time
and one bound for the entire family. A prescribed family of mollifiers
can be used at any radii in (0,1]. -/
theorem page_8_family (W : Exponents) (χ : Cutoff) (B G : ℝ)
    (hB : 0 ≤ B) (hG : 0 ≤ G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, Revised.InitialData W a →
      (∀ z, |a z| ≤ B*taper W z) → (∀ z, ‖fderiv ℝ a z‖ ≤ G) →
      (∀ K : Set Phase, IsCompact K → ∃ N : ℕ, ∀ n, N ≤ n → ∀ z ∈ K, cutoffData χ a n z = a z) ∧
      ∀ (n : ℕ) {r : ℝ} (η : Blob r), ∃ F f b, Approximation η (cutoffData χ a n) F f b ∧
        Uniform W (1+C)⁻¹ C f b := by
  obtain ⟨G',hG',hd⟩ := exact_initial_cutoffs W χ B G hB hG
  obtain ⟨C,hC,hu⟩ := Approximation.uniform_interval W B G' hB hG'
  refine ⟨C,hC,?_⟩
  intro a ha hv hg
  obtain ⟨hI,hh,he,hc⟩ := hd a ha
    (fun z => (hv z).trans_eq (mul_assoc B _ _).symm) hg
  refine ⟨he,?_⟩
  intro n r η
  obtain ⟨F,f,b,h⟩ := regularized η _ (hI n).1 (hc n) (hI n).2.1
  exact ⟨F,f,b,h,hu h (hI n).1
    (fun z => (hh n z).1.trans_eq (mul_assoc B _ _)) (fun z => (hh n z).2)⟩

#print axioms page_8_family
end ArXivV3.Details.Regularization

/-! ## Page 9. Compactness, inverse labels and identification of the limit. -/

namespace ArXivV3.Details.Regularization
open Mollified F04Flow
attribute [local instance] Measure.Subtype.measureSpace
open HFM.Revised Growth
variable {W : Exponents} {S C : ℝ} {r : ℕ → ℝ} {η : ∀ n, Blob (r n)}
  {a : ℕ → Phase → ℝ} {f : ℕ → Distribution}
  {F : ℕ → GlobalField Phase} {b : ℕ → ℝ → Space → Space}

theorem extract {W : Exponents} (S C : ℝ) (hS : 0 ≤ S) (hC : 0 ≤ C)
    (h : ∀ n, Approximation (η n) (a n) (F n) (f n) (b n))
    (hu : ∀ n, Uniform W S C (f n) (b n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Distribution,
      ContinuousOn (fun q : ℝ × Phase => g q.1 q.2) {q | q.1 ∈ Icc 0 S} ∧
      CompactLimit S (fun n => f (φ n)) g := by
  refine phase_subsequence_extraction S C hS hC f
    (fun n => (h n).c1.continuous.continuousOn) ?_ ?_
  · intro n t ht z
    have hv : taper W z ≤ 1 := by
      have h1 : 1 ≤ gamma z.2 := by
        unfold gamma bracket;exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖z.2‖])
      have h2 := Real.rpow_le_one_of_one_le_of_nonpos h1 (show -W.b ≤ 0 by linarith [W.b_gt])
      exact mul_le_one₀ (weight_unit W _) (Real.rpow_nonneg (by linarith) _) h2
    exact ((hu n).value t ht z).trans (mul_le_of_le_one_right hC hv)
  intro _ _
  refine ⟨C,hC,?_⟩
  intro n t u ht hu' z w _ _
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
  exact add_le_add (by simpa only [Real.norm_eq_abs] using hv)
    (by simpa only [Real.norm_eq_abs] using hw)
end ArXivV3.Details.Regularization

namespace ArXivV3.Details.Regularization
open Mollified F04Flow
attribute [local instance] Measure.Subtype.measureSpace
open HFM.Revised F04PhaseClamp

abbrev driving {S : ℝ} {b : ℝ → Space → Space} {B : ℝ≥0}
    (h : PrescribedSlab S b B B) := prescribedPhaseField .relativistic S B b h

theorem driving_slab {S : ℝ} {b : ℝ → Space → Space} {B : ℝ≥0}
    (h : PrescribedSlab S b B B) {t : ℝ} (ht : t ∈ Icc 0 S) :
    (driving h).toFun t = phaseField .relativistic b t := by
  funext z
  exact Prod.ext rfl ((clampedField_properties S b B B h).2.2.2.2.2 t ht z.1)

theorem driving_control {S : ℝ} {b : ℝ → Space → Space} {B : ℝ≥0}
    (h : PrescribedSlab S b B B) :
    (∀ t z, ‖(driving h).toFun t z‖ ≤ (max (1:ℝ≥0) B : ℝ)) ∧
    (∀ t, ContDiff ℝ 1 ((driving h).toFun t)) := by
  have hr := prescribedPhaseField_regular .relativistic S B b h
  constructor
  · intro t z
    change ‖(velocity .relativistic z.2,clampedField b S t z.1)‖ ≤ _
    rw [Prod.norm_def]
    apply max_le_max
    · exact F04Velocity.norm_velocity_relativistic_le_one _
    exact (clampedField_properties S b B B h).2.2.2.1 t z.1
  intro t
  exact contDiff_one_iff_fderiv.mpr ⟨hr.1 t,
    hr.2.1.comp (continuous_const.prodMk continuous_id)⟩

theorem driving_derivative {S : ℝ} {b e : ℝ → Space → Space} {B : ℝ≥0}
    (hb : PrescribedSlab S b B B) (he : PrescribedSlab S e B B)
    {t : ℝ} (ht : t ∈ Icc 0 S) (z : Phase) :
    ‖fderiv ℝ ((driving hb).toFun t) z - fderiv ℝ ((driving he).toFun t) z‖ ≤
      ‖fderiv ℝ (b t) z.1 - fderiv ℝ (e t) z.1‖ := by
  rw [driving_slab hb ht,driving_slab he ht,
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

structure InverseLimits (S : ℝ) (G : ℕ → GlobalField Phase) (F : GlobalField Phase) : Prop where
  values : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc 0 S, ∀ z,
    ‖flow (G n) t 0 z - flow F t 0 z‖ ≤ ε ∧ ‖flow (G n) 0 t z - flow F 0 t z‖ ≤ ε
  derivatives : ∀ A : Set Phase, IsCompact A →
    TendstoUniformlyOn (fun n (q : ℝ × Phase) => fderiv ℝ (flow (G n) 0 q.1) q.2)
      (fun q => fderiv ℝ (flow F 0 q.1) q.2) atTop (F05.flowCylinder S A)

theorem phase_limits {S : ℝ} {b : ℕ → ℝ → Space → Space} {e : ℝ → Space → Space} {B : ℝ≥0}
    (hb : ∀ n, PrescribedSlab S (b n) B B) (he : PrescribedSlab S e B B)
    (hu : Converges S b e) :
    InverseLimits S (fun n => driving (hb n)) (driving he) := by
  let G := fun n => driving (hb n)
  let F := driving he
  let L := max (1:ℝ≥0) B
  have hf := prescribedPhaseField_convergence .relativistic S B b e hb he hu.values
  have hfd (n : ℕ) := prescribedPhaseField_regular .relativistic S B _ (hb n)
  have hed := prescribedPhaseField_regular .relativistic S B e he
  have h0 : F05.FlowValueApproximation S G F L L :=
    ⟨he.nonneg,fun n => (driving_control (hb n)).1,(driving_control he).1,
      fun n => (G n).lipschitz,F.lipschitz,hf⟩
  have hd : F05.FlowDerivativeApproximation S G F L L := by
    refine ⟨h0,fun n => (driving_control (hb n)).2,(driving_control he).2,
      fun n => (hfd n).2.1,hed.2.1,fun n => (hfd n).2.2,hed.2.2,?_⟩
    intro A _
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu.gradients ε hε] with n hn q hq
    have hi := hn (q.1,q.2.1) hq.1
    rw [dist_eq_norm] at hi ⊢
    exact (driving_derivative he (hb n) hq.1 q.2).trans_lt hi
  exact ⟨uniform_field_flow_value_limits S G F L he.nonneg h0.sequence_lipschitz hf,
    (F05.backward_label_derivative_tendsto_uniformly S G F L L hd).2.2⟩

#print axioms phase_limits
end ArXivV3.Details.Regularization

namespace ArXivV3.Details.Regularization
open Mollified F04Flow
attribute [local instance] Measure.Subtype.measureSpace
open HFM.Revised F04PhaseClamp

theorem same_flows {S : ℝ} {b : ℝ → Space → Space} {B : ℝ≥0}
    (hb : PrescribedSlab S b B B) {F : GlobalField Phase}
    (h : SmoothField b F) {t : ℝ} (ht : t ∈ Icc 0 S) :
    flow F t 0 = flow (driving hb) t 0 ∧ flow F 0 t = flow (driving hb) 0 t := by
  let G := driving hb
  have he (u : ℝ) (hu : u ∈ Icc 0 S) : F.toFun u = G.toFun u :=
    (show F.toFun u = phaseField .relativistic b u from funext (h.actual u)).trans
      (driving_slab hb hu).symm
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

theorem actual_limits {S : ℝ} {b : ℕ → ℝ → Space → Space} {e : ℝ → Space → Space} {B : ℝ≥0}
    (hb : ∀ n, PrescribedSlab S (b n) B B) (he : PrescribedSlab S e B B)
    (hu : Converges S b e) {F : ℕ → GlobalField Phase}
    (h : ∀ n, SmoothField (b n) (F n)) :
    InverseLimits S F (driving he) := by
  have hv := phase_limits hb he hu
  constructor
  · intro ε hε
    filter_upwards [hv.values ε hε] with n hn t ht z
    obtain ⟨h1,h2⟩ := same_flows (hb n) (h n) ht
    rw [h1,h2]
    exact hn t ht z
  · intro A hA
    apply (hv.derivatives A hA).congr
    filter_upwards [] with n q hq
    simp only [(same_flows (hb n) (h n) hq.1).2]

variable {W : Exponents} {S C : ℝ} {r : ℕ → ℝ} {η : ∀ n, Blob (r n)}
  {a : ℕ → Phase → ℝ} {f : ℕ → Distribution} {g : Distribution}
  {F : ℕ → GlobalField Phase} {b : ℕ → ℝ → Space → Space}

theorem limit_field (hS : 0 ≤ S) (hC : 0 ≤ C) (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ n, Approximation (η n) (a n) (F n) (f n) (b n))
    (hu : ∀ n, Uniform W S C (f n) (b n)) (hc : CompactLimit S f g) :
    let B : ℝ≥0 := ⟨C,hC⟩
    (∀ t ∈ Icc 0 S, ∀ x, Integrable (fun p : Space => g t (x,p)) ∧
      Integrable (fun y => density g t y • coulomb (x-y))) ∧
    TendstoUniformlyOn (fun n (q : ℝ × Space) => density (f n) q.1 q.2)
      (fun q => density g q.1 q.2) atTop (slab S) ∧
    Converges S b (electricField g) ∧
    ∃ he : PrescribedSlab S (electricField g) B B, InverseLimits S F (driving he) := by
  intro B
  obtain ⟨_,hig,hρ,_,_,_,hl⟩ := eq_2_7 η hr W S C hS hC f g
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
  exact ⟨hig,hρ,hl,he,actual_limits hn he hl (fun n => (h n).regular)⟩
#print axioms limit_field
end ArXivV3.Details.Regularization

namespace ArXivV3.Details.Regularization
open Mollified F04Flow
attribute [local instance] Measure.Subtype.measureSpace
open HFM.Revised

/-- The solution on [0,S] uses the pullback as its extension outside the
time slab. The equations and bounds are asserted only on the slab. -/
structure Limit (W : Exponents) (S : ℝ) (a : Phase → ℝ)
    (A : ℕ → GlobalField Phase) (f : ℕ → Distribution) (b : ℕ → ℝ → Space → Space)
    (G : GlobalField Phase) (u : Distribution) : Prop where
  solution : LocalClassicalOn W .relativistic a S u
  phase : CompactLimit S f u
  densities : TendstoUniformlyOn (fun n (q : ℝ × Space) => density (f n) q.1 q.2)
    (fun q => density u q.1 q.2) atTop (slab S)
  velocities : ∀ t ∈ Icc 0 S, ∀ z, G.toFun t z = (velocity .relativistic z.2,electricField u t z.1)
  pullback : ∀ t ∈ Icc 0 S, ∀ z, u t z = a (flow G 0 t z)
  fields : Converges S b (electricField u)
  labels : InverseLimits S A G

theorem change_target {S : ℝ} {b : ℕ → ℝ → Space → Space} {g e : ℝ → Space → Space}
    (h : Converges S b g) (he : ∀ t ∈ Icc 0 S, e t = g t) :
    Converges S b e := by
  obtain ⟨C,hC,hb,hg⟩ := h.bound
  refine ⟨h.c1,fun t ht => (he _ ht).symm ▸ h.limit_c1 t ht,⟨C,hC,hb,?_⟩,
    h.values.congr_right ?_,h.gradients.congr_right ?_,?_⟩
  · intro t ht
    rw [he t ht]; exact hg t ht
  · exact fun q hq => congrFun (he q.1 hq).symm q.2
  · intro q hq
    simp only [he q.1 hq]
  · apply h.sup_norm.congr'
    filter_upwards [] with n
    unfold jointError
    exact congrArg (fun g : slab S → ℝ => ⨆ q, g q) (funext fun q => by
      simp only [he q.1.1 q.2])

variable {W : Exponents} {S C : ℝ} {r : ℕ → ℝ} {η : ∀ n, Blob (r n)}
  {a : ℕ → Phase → ℝ} {f : ℕ → Distribution} {g : Distribution}
  {F : ℕ → GlobalField Phase} {b : ℕ → ℝ → Space → Space}

theorem identify (hS : 0 ≤ S) (hC : 0 ≤ C) (hr : Tendsto r atTop (𝓝 0))
    (a₀ : Phase → ℝ) (ha₀ : Revised.InitialData W a₀)
    (ha : ∀ K : Set Phase, IsCompact K → ∃ N : ℕ, ∀ n, N ≤ n → ∀ z ∈ K, a n z = a₀ z)
    (h : ∀ n, Approximation (η n) (a n) (F n) (f n) (b n))
    (hu : ∀ n, Uniform W S C (f n) (b n)) (hc : CompactLimit S f g) :
    ∃ G u, Limit W S a₀ F f b G u := by
  obtain ⟨hi,hρ,hb,he,hy⟩ := limit_field hS hC hr h hu hc
  let B : ℝ≥0 := ⟨C,hC⟩
  let G := driving he
  let u : Distribution := fun t z => a₀ (flow G 0 t z)
  have hR := prescribedPhaseField_regular .relativistic S B (electricField g) he
  obtain ⟨hC1,hpde⟩ := flow_pullback_C1_vlasov G hR.1 hR.2.1 (max 1 B) hR.2.2 a₀ ha₀.1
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
  have hrep := flow_transport_limit S a₀ ha₀.1.continuous a f g
    (fun n t z => flow (F n) 0 t z) (fun t z => flow G 0 t z) ha
    (fun n t _ => (h n).pull t) hlabels hpoint
  have hslice (t : ℝ) (ht : t ∈ Icc 0 S) : u t = g t :=
    funext (fun z => (hrep t ht z).symm)
  have hEf (t : ℝ) (ht : t ∈ Icc 0 S) : electricField u t = electricField g t := by
    unfold electricField density
    rw [hslice t ht]
  have hvel (t : ℝ) (ht : t ∈ Icc 0 S) (z : Phase) :
      G.toFun t z = (velocity .relativistic z.2,electricField u t z.1) := by
    rw [hEf t ht]
    exact congrFun (driving_slab he ht) z
  have hgl := gradient_bound_of_pointwise_limit f g S C hC
    (fun n t _ => ((h n).slice t).differentiable one_ne_zero)
      (fun n => (hu n).gradient) hpoint
  have htime (t : ℝ) (z : Phase) : DifferentiableAt ℝ (fun s => u s z) t :=
    (hC1.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero t
  have hsub {T t : ℝ} (hT : T ∈ Icc 0 S) (ht : t ∈ Icc 0 T) :
      t ∈ Icc 0 S := ⟨ht.1,ht.2.trans hT.2⟩
  refine ⟨G,u,?_,?_,?_,hvel,fun _ _ _ => rfl,change_target hb hEf,hy⟩
  · refine ⟨hC1.contDiffOn,fun _ _ => hC1.comp (contDiff_const.prodMk contDiff_id),
      fun t _ x p => (htime t (x,p)).differentiableWithinAt,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro t _ z
      exact ha₀.2.1 _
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

#print axioms identify
end ArXivV3.Details.Regularization

namespace ArXivV3.Details.Regularization
open Mollified F04Flow
attribute [local instance] Measure.Subtype.measureSpace
open HFM.Revised HFM.Revised.V3Local Growth

theorem compact_derivatives (a : Phase → ℝ) (g : ℕ → Phase → ℝ)
    (hh : ∀ A : Set Phase, IsCompact A → ∃ N : ℕ, ∀ n, N ≤ n → ∀ z ∈ A, g n z = a z) :
    ∀ A : Set Phase, IsCompact A → ∃ N : ℕ, ∀ n, N ≤ n → ∀ z ∈ A,
      g n z = a z ∧ fderiv ℝ (g n) z = fderiv ℝ a z := by
  intro A hA
  obtain ⟨R,hR,h⟩ := hA.isBounded.exists_pos_norm_lt
  obtain ⟨N,hN⟩ := hh _ (isCompact_closedBall (0:Phase) R)
  refine ⟨N,?_⟩
  intro n hn z hz
  have he : g n =ᶠ[𝓝 z] a := by
    filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds (h z hz))] with w hw
    exact hN n hn w (by simpa using hw.le)
  exact ⟨he.eq_of_nhds,he.fderiv_eq⟩

/-- Local existence, Step 2 of Proposition 2.2. This statement keeps the
sequence from page 8, the common interval from page 9, the C¹ limit (2.7),
the convergence of the inverse flows with their derivatives, and the
identification of the limit as a classical solution. -/
theorem page_9_limit (W : Exponents) (χ : Cutoff) (B G : ℝ)
    (hB : 0 ≤ B) (hG : 0 ≤ G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, Revised.InitialData W a →
      (∀ z, |a z| ≤ B*taper W z) → (∀ z, ‖fderiv ℝ a z‖ ≤ G) →
      ∀ η : ∀ n, Blob (scale n),
      let S := (1+C)⁻¹
      let f₀ := cutoffData χ a
      (∀ A : Set Phase, IsCompact A → ∃ N : ℕ, ∀ n, N ≤ n → ∀ z ∈ A,
        f₀ n z = a z ∧ fderiv ℝ (f₀ n) z = fderiv ℝ a z) ∧
      ∃ (F : ℕ → GlobalField Phase) (f : ℕ → Distribution) (b : ℕ → ℝ → Space → Space),
        (∀ n, Approximation (η n) (f₀ n) (F n) (f n) (b n) ∧ Uniform W S C (f n) (b n)) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Y u, Limit W S a (F ∘ φ) (f ∘ φ) (b ∘ φ) Y u := by
  obtain ⟨C,hC,hh⟩ := page_8_family W χ B G hB hG
  refine ⟨C,hC,?_⟩
  intro a ha hv hg η S f₀
  obtain ⟨he,hf⟩ := hh a ha hv hg
  choose F f b h using fun n => hf n (η n)
  have hS : 0 ≤ S := by unfold S; positivity
  refine ⟨compact_derivatives _ _ he,F,f,b,h,?_⟩
  obtain ⟨φ,hφ,g,_,hc⟩ := extract S C hS hC
    (fun n => (h n).1) (fun n => (h n).2)
  refine ⟨φ,hφ,?_⟩
  have he' (A : Set Phase) (hA : IsCompact A) :
      ∃ N : ℕ, ∀ n, N ≤ n → ∀ z ∈ A, f₀ (φ n) z = a z := by
    obtain ⟨N,hN⟩ := he A hA
    exact ⟨N,fun n hn => hN _ (hn.trans (hφ.id_le n))⟩
  exact identify (a := fun n => f₀ (φ n)) (η := fun n => η (φ n)) hS hC
    (scale_tends_zero.comp hφ.tendsto_atTop) a ha he' (fun n => (h (φ n)).1)
      (fun n => (h (φ n)).2) hc

theorem local_time (W : Exponents) (B G : ℝ) (hB : 0 ≤ B) (hG : 0 ≤ G) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a, Revised.InitialData W a →
      (∀ z, |a z| ≤ B*Revised.spatialWeight W z.1*Revised.momentumWeight W z.2) →
      (∀ z, ‖fderiv ℝ a z‖ ≤ G) →
      ∃ f, LocalClassicalOpen W .relativistic a (2*δ) f := by
  obtain ⟨χ⟩ := MainChain.cutoff_exists
  obtain ⟨C,hC,h⟩ := page_9_limit W χ B G hB hG
  let S := (1+C)⁻¹
  have hS : 0 < S := by unfold S; positivity
  refine ⟨S/2,by positivity,?_⟩
  intro a ha hv hg
  obtain ⟨_,_,_,_,_,_,_,_,u,hu⟩ := h a ha
    (fun z => (hv z).trans_eq (mul_assoc _ _ _)) hg standard
  rw [show 2*(S/2) = S by ring]
  exact ⟨u,closed_to_open W _ a S hS u hu.solution⟩

#print axioms page_9_limit
#print axioms local_time
end ArXivV3.Details.Regularization

/-! ## Equations (4.7), (4.18) and (4.20): local kernel and annular estimates. -/

namespace ArXivV3.Details

/-! The finite-range potential of (4.7), p. 24. -/

private theorem potInt (χ : Cutoff) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => χ.chi (a*x)/x^2) (Ioi b) := by
  have hi : IntegrableOn (fun x : ℝ => x^(-2:ℝ)) (Ioi b) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hb
  apply hi.mono'
  · exact ((χ.smooth.continuous.measurable.comp
      (measurable_const.mul measurable_id)).div (measurable_id.pow_const 2)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hp : 0 < x := hb.trans hx
  have hv := mul_pos ha hp
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (χ.nonneg _ hv.le) (sq_nonneg x))]
  exact (div_le_div_of_nonneg_right (χ.le_one _ hv.le) (sq_nonneg x)).trans_eq (by
    rw [Real.rpow_neg hp.le]; norm_num)

private theorem V_integral (χ : Cutoff) {r : ℝ} (hr : 0 < r) :
    potentialKernel χ r ≠ ⊤ ∧
    (potentialKernel χ r).toReal = ∫ u in Ioi r, χ.chi u/u^2 := by
  have hi : IntegrableOn (fun u => χ.chi u/u^2) (Ioi r) := by
    simpa only [one_mul] using potInt χ zero_lt_one hr
  have hn : ∀ᵐ u ∂(volume.restrict (Ioi r)), 0 ≤ χ.chi u/u^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact div_nonneg (χ.nonneg u (hr.le.trans hu.le)) (sq_nonneg u)
  unfold potentialKernel
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
  exact ⟨ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (integral_nonneg_of_ae hn)⟩

private theorem scaled_V (χ : Cutoff) {r : ℝ} (hr : 0 < r) :
    r * (potentialKernel χ r).toReal = ∫ x in Ioi (1:ℝ), χ.chi (r*x)/x^2 := by
  have h := integral_comp_mul_left_Ioi' (fun u => χ.chi u/u^2) (1:ℝ) hr
  rw [mul_one, smul_eq_mul] at h
  rw [(V_integral χ hr).2, ← h, ← mul_assoc, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hp : 0 < x := zero_lt_one.trans hx
  field_simp

theorem V_one_positive (χ : Cutoff) : 0 < (potentialKernel χ 1).toReal := by
  have h : 0 < χ.chi 1 := by rw [χ.one 1 ⟨zero_le_one,le_rfl⟩]; norm_num
  have he : {x : ℝ | 0 < χ.chi x} ∈ 𝓝 (1:ℝ) :=
    (isOpen_lt continuous_const χ.smooth.continuous).mem_nhds h
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp he
  have hi : IntegrableOn (fun u => χ.chi u/u^2) (Ioi (1:ℝ)) := by
    simpa only [one_mul] using potInt χ zero_lt_one zero_lt_one
  have hn : ∀ᵐ u ∂(volume.restrict (Ioi (1:ℝ))), 0 ≤ χ.chi u/u^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact div_nonneg (χ.nonneg u (zero_le_one.trans hu.le)) (sq_nonneg u)
  rw [(V_integral χ zero_lt_one).2]
  apply (integral_pos_iff_support_of_nonneg_ae hn hi).mpr
  have hp : 0 < volume (Ioo (1:ℝ) (1+ε)) :=
    isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr (by linarith))
  rw [Measure.restrict_apply' measurableSet_Ioi]
  refine hp.trans_le (measure_mono ?_)
  intro x hx
  have hh : 0 < χ.chi x := hb (by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hx.1,hx.2])
  have hp' : 0 < x := zero_lt_one.trans hx.1
  exact ⟨(div_pos hh (sq_pos_of_pos hp')).ne',hx.1⟩

/-- Both sides of (4.7) for every positive radius. -/
theorem eq_4_7 (χ : Cutoff) (r : ℝ) (hr : 0 < r) :
    potentialKernel χ r < ⊤ ∧ 0 < (potentialKernel χ 1).toReal ∧
    (if r ≤ 1 then (potentialKernel χ 1).toReal else 0) ≤ r * (potentialKernel χ r).toReal ∧
    r * (potentialKernel χ r).toReal ≤ (if r < 2 then (1:ℝ) else 0) := by
  refine ⟨lt_top_iff_ne_top.mpr (V_integral χ hr).1,V_one_positive χ,?_,?_⟩
  · split_ifs with h
    · rw [scaled_V χ hr, (V_integral χ zero_lt_one).2]
      refine setIntegral_mono_on (by simpa only [one_mul] using potInt χ zero_lt_one zero_lt_one)
        (potInt χ hr zero_lt_one) measurableSet_Ioi ?_
      intro x hx
      have hp : 0 < x := zero_lt_one.trans hx
      exact div_le_div_of_nonneg_right
        (χ.decreasing (mul_pos hr hp).le hp.le (mul_le_of_le_one_left hp.le h)) (sq_nonneg x)
    · exact mul_nonneg hr.le ENNReal.toReal_nonneg
  rw [scaled_V χ hr]
  split_ifs with h
  · have hi : IntegrableOn (fun u : ℝ => u^(-2:ℝ)) (Ioi (1:ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    have hv : (∫ u in Ioi (1:ℝ),u^(-2:ℝ)) = 1 := by
      rw [integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) zero_lt_one]; norm_num
    refine le_trans ?_ hv.le
    refine setIntegral_mono_on (potInt χ hr zero_lt_one) hi measurableSet_Ioi ?_
    intro x hx
    have hp : 0 < x := zero_lt_one.trans hx
    exact (div_le_div_of_nonneg_right (χ.le_one _ (mul_pos hr hp).le) (sq_nonneg x)).trans_eq
      (by rw [Real.rpow_neg hp.le]; norm_num)
  · apply le_of_eq
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [χ.zero _ ((not_lt.mp h).trans (le_mul_of_one_le_right hr.le hx.le)),zero_div,Pi.zero_apply]

#print axioms eq_4_7
end ArXivV3.Details

namespace ArXivV3.Details.Mass
open HFM.Evolution.Remaining.First62ForAssembly

/-! Formula (6.14) on p. 45. The proof fixes the phase coordinates at
the differentiation time and uses a locally integrable singular bound
for the anchored secants. In particular this works without differentiating
under a formal integral at a collision. -/

theorem direction_le (x : Space) : ‖unit x‖ ≤ 1 := by
  by_cases hx : x = 0
  · subst x; simp [unit,HFM.Static.unit]
  · simp [unit,HFM.Static.unit,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private theorem norm_unit (x : Space) : ‖x‖ • unit x = x := by
  by_cases hx : x = 0
  · simp [hx]
  simp [unit,Static.unit,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem unit_difference (x y : Space) (hy : y ≠ 0) :
    ‖unit x - unit y‖ ≤ (2/‖y‖)*‖x-y‖ := by
  have h : ‖y‖ • (unit x-unit y) = (‖y‖-‖x‖) • unit x + (x-y) := by
    rw [smul_sub,sub_smul,norm_unit,norm_unit]
    abel
  have hs := norm_add_le ((‖y‖-‖x‖) • unit x) (x-y)
  rw [← h,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg y),
    norm_smul,Real.norm_eq_abs] at hs
  have h1 := (mul_le_of_le_one_right (abs_nonneg _) (direction_le x)).trans
    (abs_norm_sub_norm_le y x)
  rw [norm_sub_rev y x] at h1
  rw [div_mul_eq_mul_div,le_div_iff₀ (norm_pos_iff.mpr hy)]
  nlinarith

theorem particle {r w : ℝ → Space} {d : Space} {t : ℝ}
    (hr : HasDerivAt r (w t) t) (hw : HasDerivAt w d t) (h : r t ≠ 0) :
    HasDerivAt (fun s => inner ℝ (w s) (unit (r s)))
      (‖transverse (r t) (w t)‖^2/‖r t‖ + inner ℝ d (unit (r t))) t := by
  have hn := norm_ne_zero_iff.mpr h
  have hd := hr.norm_sq.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hd
  have ha : HasDerivAt (fun s => ‖r s‖) (inner ℝ (r t) (w t)/‖r t‖) t := by
    convert hd using 1
    field_simp
  have hb := (hr.inner ℝ hw).div ha hn
  have hh (x y : Space) : inner ℝ y (unit x) = inner ℝ x y / ‖x‖ := by
    rw [unit,Static.unit,inner_smul_right,real_inner_comm,div_eq_inv_mul]
  simp_rw [hh]
  rw [real_inner_self_eq_norm_sq] at hb
  convert! hb using 1
  have hu := transverse_norm_identity (r t) (w t) h
  field_simp
  nlinarith

structure Slice (h : Phase → ℝ) (F M P : ℝ) : Prop where
  nonneg : ∀ y, 0 ≤ h y
  bounded : ∀ y, h y ≤ F
  supported : ∀ y, h y ≠ 0 → ‖y.2‖ ≤ 2*P
  int : Integrable h
  bound : (∫ y, h y) ≤ M

def force (f : Distribution) (t : ℝ) (X y : Space) :=
  inner ℝ (unit (y-X)) (electricField f t y - electricField f t X)

def traceD (g : Distribution) (t : ℝ) (X V : Space) (y : Phase) :=
  g t y * ‖transverse (X-y.1) (V-y.2)‖^2 / ‖X-y.1‖

def act (g : Distribution) (t : ℝ) (X V : Space) (y : Phase) :=
  g t y * inner ℝ (V-y.2) (unit (X-y.1))

theorem force_eq (f : Distribution) (t : ℝ) (X y : Space) :
    force f t X y = inner ℝ (electricField f t X - electricField f t y) (unit (X-y)) := by
  unfold force
  have he : unit (y-X) = -unit (X-y) := by
    rw [show y-X = -(X-y) by abel]
    simp only [unit,HFM.Static.unit,norm_neg,smul_neg]
  rw [he,show electricField f t y - electricField f t X =
    -(electricField f t X - electricField f t y) by abel,
    inner_neg_left,inner_neg_right,neg_neg,real_inner_comm]

variable {F P M R C : ℝ} {g f : Distribution} {X V : Space} {t : ℝ}

theorem inverse_int (H : Slice (g t) F M P) (X : Space) (hF : 0 ≤ F) :
    Integrable (fun y : Phase => g t y * ‖X-y.1‖⁻¹) := by
  let L := (Metric.ball X 1).indicator (fun y : Space => ‖y-X‖⁻¹)
  let K := (Metric.closedBall (0:Space) (2*P)).indicator (fun _ : Space => F)
  have hL : Integrable L := (integrable_indicator_iff measurableSet_ball).mpr
    (ArXivV3.Action.singular_integrable X 1)
  have hK : Integrable K := by
    apply (integrable_indicator_iff measurableSet_closedBall).mpr
    exact continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  apply (H.int.add (hL.mul_prod hK)).mono' (H.int.aestronglyMeasurable.mul
    (show Measurable (fun y : Phase => ‖X-y.1‖⁻¹) by fun_prop).aestronglyMeasurable)
  filter_upwards [] with y
  change ‖g t y * ‖X-y.1‖⁻¹‖ ≤ g t y + L y.1 * K y.2
  have hn : 0 ≤ L y.1 * K y.2 :=
    mul_nonneg (indicator_nonneg (fun _ _ => by positivity) _)
      (indicator_nonneg (fun _ _ => hF) _)
  have hg := H.nonneg y
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),norm_sub_rev]
  by_cases hy : y.1 ∈ Metric.ball X 1
  · by_cases hz : g t y = 0
    · rw [hz,zero_mul,zero_add]; exact hn
    have h : y.2 ∈ Metric.closedBall (0:Space) (2*P) := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using H.supported y hz
    unfold L K
    rw [indicator_of_mem h,indicator_of_mem hy,mul_comm _ F]
    exact le_add_of_nonneg_of_le hg (mul_le_mul_of_nonneg_right (H.bounded y) (by positivity))
  have hd : 1 ≤ ‖y.1-X‖ := by simpa [Metric.mem_ball,dist_eq_norm] using hy
  exact le_add_of_le_of_nonneg (mul_le_of_le_one_right hg (inv_le_one_of_one_le₀ hd)) hn

theorem action_bound (H : Slice (g t) F M P) (hV : ‖V‖ ≤ R)
    (hR : P ≤ R) (X : Space) :
    Integrable (act g t X V) ∧ |massAction g t X V| ≤ 3*R*M := by
  have h0 := (norm_nonneg V).trans hV
  have hb (y : Phase) : ‖act g t X V y‖ ≤ 3*R*g t y := by
    rw [act,Real.norm_eq_abs,abs_mul,abs_of_nonneg (H.nonneg _),mul_comm]
    by_cases hz : g t y = 0
    · rw [hz,mul_zero,mul_zero]
    apply mul_le_mul_of_nonneg_right _ (H.nonneg _)
    apply (abs_real_inner_le_norm _ _).trans
    apply (mul_le_of_le_one_right (norm_nonneg _) (direction_le _)).trans
    linarith [norm_sub_le V y.2,H.supported y hz]
  have hi := H.int.const_mul (3*R)
  have hm : Measurable (fun y : Phase => inner ℝ (V-y.2) (unit (X-y.1))) := by
    unfold unit Static.unit
    fun_prop
  have ha : Integrable (act g t X V) := hi.mono'
    (H.int.aestronglyMeasurable.mul hm.aestronglyMeasurable) (Eventually.of_forall hb)
  refine ⟨ha,?_⟩
  change ‖∫ y, act g t X V y‖ ≤ _
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono ha.norm hi hb).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left H.bound (by positivity)

end ArXivV3.Details.Mass

namespace ArXivV3.Details
open ArXivV3.Action
/-! Equations (4.18) and (4.20), pp. 28–29. -/

theorem radial_core (χ : Cutoff) (r w : Space) (hr : r ≠ 0) (h4 : ‖r‖ < 4) :
    inner ℝ w (fderiv ℝ (gradDistance χ) r w) = ‖transverse r w‖^2/‖r‖ := by
  let x := fun t : ℝ => r + t • w
  have h0 : x 0 = r := by simp [x]
  have hx : HasDerivAt x w 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add r)
  have hw := hasDerivAt_const (0:ℝ) w
  have hp := Mass.particle (w := fun _ => w) hx hw (h0 ▸ hr)
  have hg := (smooth_gradient χ (x 0) (h0 ▸ hr)).hasFDerivAt.comp_hasDerivAt 0 hx
  have h1 := hw.inner ℝ hg
  have h2 : (fun s => inner ℝ w ((gradDistance χ ∘ x) s)) =ᶠ[𝓝 (0:ℝ)]
      fun s => inner ℝ w (unit (x s)) := by
    have he : ∀ᶠ s in 𝓝 (0:ℝ), ‖x s‖ < 4 :=
      hx.continuousAt.norm.eventually (gt_mem_nhds (by simpa only [h0] using h4))
    filter_upwards [he] with s hs
    rw [Function.comp_apply,radial_gradient_formula,χ.one _ ⟨by positivity,by linarith⟩,one_smul]
  simpa only [h0,inner_zero_left,add_zero] using (h1.unique (hp.congr_of_eventuallyEq h2))

theorem radial_outside (χ : Cutoff) (r : Space) (h8 : 8 < ‖r‖) :
    fderiv ℝ (gradDistance χ) r = 0 := by
  have he : gradDistance χ =ᶠ[𝓝 r] fun _ => (0:Space) := by
    filter_upwards [continuousAt_id.norm.eventually (lt_mem_nhds h8)] with z hz
    exact radial_gradient_support χ z (le_of_lt hz)
  rw [he.fderiv_eq, fderiv_const_apply]

/-- Operator-norm and quadratic-form bounds, where the classical Hessian exists. -/
theorem eq_4_18 (χ : Cutoff) :
    ∃ C : ℝ, 0 < C ∧ (∀ x, ‖gradDistance χ x‖ ≤ 1) ∧
      (∀ x : Space, 1 ≤ ‖x‖ → ‖fderiv ℝ (gradDistance χ) x‖ ≤ C) ∧
      (∀ x w : Space, x ≠ 0 →
        -(C*‖w‖^2) ≤ inner ℝ w (fderiv ℝ (gradDistance χ) x w)) := by
  obtain ⟨L,hL,h⟩ := gradient_difference χ
  have hc : 0 < L+2 := by linarith
  have hsup (x : Space) (hx : 1 ≤ ‖x‖) : ‖fderiv ℝ (gradDistance χ) x‖ ≤ L+2 := by
    have h0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
    apply norm_fderiv_le_of_lip' ℝ hc.le
    apply Eventually.of_forall
    intro y
    have hi : 2/‖x‖ ≤ 2 := div_le_self (by norm_num) hx
    exact (h y x h0).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  refine ⟨L+2,hc,radial_gradient_norm χ,hsup,?_⟩
  intro x w hx
  by_cases h4 : ‖x‖ < 4
  · rw [radial_core χ x w hx h4]
    exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
  apply neg_le_of_abs_le
  apply (abs_real_inner_le_norm _ _).trans
  have h1 := (ContinuousLinearMap.le_opNorm (fderiv ℝ (gradDistance χ) x) w).trans
    (mul_le_mul_of_nonneg_right (hsup x (by linarith)) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (by ring)

theorem hessian_core (χ : Cutoff) (g : Distribution) (t : ℝ) (X u : Space)
    (q : Phase) (hne : q.1 ≠ X) (h : ‖q.1-X‖ < 4) :
    kI χ g t X u q =
      ‖transverse (q.1-X) (v q.2-u)‖^2/‖q.1-X‖ * gamma q.2 * g t q := by
  have hx : q.1-X ≠ 0 := sub_ne_zero.mpr hne
  unfold kI hessDistance
  rw [tensor_apply,show X-q.1 = -(q.1-X) by abel,even_derivative χ _ hx,
    radial_core χ _ _ hx h]
  ring

theorem hessian_edge (χ : Cutoff) (g : Distribution) (t : ℝ) (X u : Space)
    (hu : ‖u‖ ≤ 1) (hn : ∀ q, 0 ≤ g t q) (C : ℝ)
    (hc : ∀ x : Space, 1 ≤ ‖x‖ → ‖fderiv ℝ (gradDistance χ) x‖ ≤ C)
    (q : Phase) (h : 4 ≤ ‖q.1-X‖) :
    |kI χ g t X u q| ≤ 4*C*gamma q.2*g t q := by
  have h1 : 1 ≤ ‖X-q.1‖ := by rw [norm_sub_rev]; linarith
  have hv : ‖v q.2-u‖ ≤ 2 := by linarith [norm_sub_le (v q.2) u,v_bound q.2]
  have h2 := hc (X-q.1) h1
  have hC := (norm_nonneg _).trans h2
  have h3 : ‖fderiv ℝ (gradDistance χ) (X-q.1) (v q.2-u)‖ ≤ C*2 :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul h2 hv (norm_nonneg _) hC)
  unfold kI hessDistance
  rw [tensor_apply,abs_mul,abs_of_nonneg (mul_nonneg (gamma_nonneg _) (hn q))]
  have h4 := (abs_real_inner_le_norm _ _).trans (mul_le_mul hv h3 (norm_nonneg _) (by norm_num))
  exact (mul_le_mul_of_nonneg_left h4
    (mul_nonneg (gamma_nonneg _) (hn q))).trans_eq (by ring)

#print axioms eq_4_18
end ArXivV3.Details

namespace ArXivV3.Details
open ArXivV3.Action

def ring48 (x : Space) : Set Space := {y | 4 ≤ ‖y-x‖ ∧ ‖y-x‖ ≤ 8}

theorem measurable_ring (x : Space) : MeasurableSet (ring48 x) :=
  (measurableSet_le measurable_const (show Measurable (fun y : Space => ‖y-x‖) by fun_prop)).inter
    (measurableSet_le (show Measurable (fun y : Space => ‖y-x‖) by fun_prop) measurable_const)

theorem ring_integral (g : Distribution) (t : ℝ) (x : Space) (hm : AEMeasurable (g t) volume) :
    (∫⁻ q : Phase, (ring48 x).indicator (fun y => ENNReal.ofReal (gamma q.2*g t (y,q.2))) q.1) =
      ∫⁻ y in ring48 x, kineticEN g t y := by
  have hmeas : AEMeasurable (fun q : Phase =>
      (ring48 x).indicator (fun y => ENNReal.ofReal (gamma q.2*g t (y,q.2))) q.1) (volume.prod volume) := by
    let S := {q : Phase | q.1 ∈ ring48 x}
    have he : (fun q : Phase =>
        (ring48 x).indicator (fun y => ENNReal.ofReal (gamma q.2*g t (y,q.2))) q.1) =
        S.indicator (fun q => ENNReal.ofReal (gamma q.2*g t q)) := by
      funext q
      by_cases hy : q.1 ∈ ring48 x
      · rw [indicator_of_mem hy,indicator_of_mem (show q ∈ S from hy)]
      rw [indicator_of_notMem hy,indicator_of_notMem (show q ∉ S from hy)]
    rw [he]
    have hγ : Measurable (fun q : Phase => gamma q.2) := gamma_cont.measurable.comp measurable_snd
    exact (hγ.aemeasurable.mul hm).ennreal_ofReal.indicator ((measurable_ring x).preimage measurable_fst)
  refine (lintegral_prod _ hmeas).trans ?_
  rw [← lintegral_indicator (measurable_ring x)]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ ring48 x
  · simp only [indicator_of_mem hy]
    rfl
  simp [hy]

theorem kinetic_core_eq (χ : Cutoff) (g : Distribution) (t : ℝ) (x u : Space)
    (hn : ∀ q, 0 ≤ g t q) (hK : Integrable (kI χ g t x u)) :
    localizedInteraction g 4 t x u < ⊤ ∧
      (localizedInteraction g 4 t x u).toReal =
        ∫ q : Phase, {w : Phase | ‖w.1-x‖ < 4}.indicator (kI χ g t x u) q := by
  let A := {q : Phase | ‖q.1-x‖ < 4}
  have hA : MeasurableSet A := measurableSet_lt (by fun_prop) measurable_const
  have hae : ∀ᵐ q : Phase, q.1 ≠ x :=
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Space))
      (ν := (volume : Measure Space))).ae (Measure.ae_ne _ _)
  have hp : 0 ≤ᵐ[volume.restrict A] kI χ g t x u := by
    filter_upwards [ae_restrict_mem hA,ae_restrict_of_ae hae] with q hq h
    change 0 ≤ kI χ g t x u q
    rw [hessian_core χ g t x u q h hq]
    exact mul_nonneg (mul_nonneg (by positivity) (gamma_nonneg _)) (hn _)
  have he : localizedInteraction g 4 t x u =
      ENNReal.ofReal (∫ q in A, kI χ g t x u q) := by
    rw [ofReal_integral_eq_lintegral_ofReal hK.integrableOn hp]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hA,ae_restrict_of_ae hae] with q hq h
    exact congrArg ENNReal.ofReal (hessian_core χ g t x u q h hq).symm
  rw [he,ENNReal.toReal_ofReal (integral_nonneg_of_ae hp),integral_indicator hA]
  exact ⟨ENNReal.ofReal_lt_top,rfl⟩

/-- Exact absolute difference with the closed annulus 4 ≤ |y-x| ≤ 8.
The bound is meaningful also when the energy on the right is infinite.
Absolute convergence of the signed term implies finiteness of D_{g,4}. -/
theorem eq_4_20 (χ : Cutoff) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Distribution) (t : ℝ) (x u : Space),
      AEMeasurable (g t) volume → (∀ q, 0 ≤ g t q) → ‖u‖ ≤ 1 →
      Integrable (kI χ g t x u) →
      localizedInteraction g 4 t x u < ⊤ ∧
      ENNReal.ofReal |kineticActionTerm χ g t x u - (localizedInteraction g 4 t x u).toReal| ≤
        ENNReal.ofReal C * ∫⁻ y in ring48 x, kineticEN g t y := by
  obtain ⟨L,hL,_,hc,_⟩ := eq_4_18 χ
  refine ⟨4*L,by positivity,?_⟩
  intro g t x u hm hn hu hK
  obtain ⟨hfin,he⟩ := kinetic_core_eq χ g t x u hn hK
  refine ⟨hfin,?_⟩
  let A := {q : Phase | ‖q.1-x‖ < 4}
  have hA : MeasurableSet A := measurableSet_lt (by fun_prop) measurable_const
  rw [he,← ring_integral g t x hm,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  change ENNReal.ofReal |(∫ q, kI χ g t x u q) - ∫ q, A.indicator (kI χ g t x u) q| ≤ _
  rw [← integral_sub hK (hK.indicator hA), ← Real.enorm_eq_ofReal_abs]
  apply (enorm_integral_le_lintegral_enorm _).trans
  apply lintegral_mono
  intro q
  change ‖kI χ g t x u q - A.indicator (kI χ g t x u) q‖ₑ ≤
    ENNReal.ofReal (4*L) * (ring48 x).indicator (fun y => ENNReal.ofReal (gamma q.2*g t (y,q.2))) q.1
  by_cases ha : q ∈ A
  · simp [ha]
  rw [indicator_of_notMem ha,sub_zero,Real.enorm_eq_ofReal_abs]
  have h4 : 4 ≤ ‖q.1-x‖ := le_of_not_gt ha
  by_cases h8 : ‖q.1-x‖ ≤ 8
  · rw [indicator_of_mem (show q.1 ∈ ring48 x from ⟨h4,h8⟩),← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    exact (hessian_edge χ g t x u hu hn L hc q h4).trans_eq (by rw [mul_assoc (4*L)])
  have hout : 8 < ‖x-q.1‖ := by rw [norm_sub_rev];exact lt_of_not_ge h8
  unfold kI hessDistance
  rw [tensor_apply,radial_outside χ _ hout]
  simp

#print axioms eq_4_20
end ArXivV3.Details

/-! ## Equations (4.32) and (5.4): common constants on lattice cells. -/

namespace ArXivV3.Details.Grid
/-! The actual cells on p. 31, Q_i and Q_i^*. Basic cube geometry is
taken from Lemma51GeometryReplay in HFM.Framework.Estimates. -/
abbrev Lattice := Fin 3 → ℤ
def center (i : Lattice) : Space := WithLp.toLp 2 (fun k => (i k : ℝ))
def cell (i : Lattice) : Set Space :=
  {x | ∀ k, (i k:ℝ)-1/2≤x k ∧ x k<(i k:ℝ)+1/2}
def expandedCell (i : Lattice) : Set Space :=
  {x | ∀ k, |x k-(i k:ℝ)|≤4}
theorem cell_measurable (i : Lattice) : MeasurableSet (cell i) := by
  simp only [cell, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro k
  exact ((isClosed_le continuous_const (show Continuous (fun x : Space => x k) by fun_prop)).measurableSet).inter
    ((isOpen_lt (show Continuous (fun x : Space => x k) by fun_prop) continuous_const).measurableSet)
theorem expandedCell_measurable (i : Lattice) : MeasurableSet (expandedCell i) := by
  simp only [expandedCell, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro k
  exact (isClosed_le (by fun_prop) continuous_const).measurableSet
theorem close_pair_in_expanded (i : Lattice) (x y : Space)
    (hx : x∈cell i) (hxy : ‖x-y‖<1) : x∈expandedCell i ∧ y∈expandedCell i := by
  have hxcoord (k : Fin 3) : |x k-(i k:ℝ)|≤1/2 := by
    rw [abs_le]
    constructor <;> linarith [(hx k).1,(hx k).2]
  constructor
  · intro k
    exact (hxcoord k).trans (by norm_num)
  · intro k
    have hd : |x k-y k|<1 := by
      have hh := PiLp.norm_apply_le (x-y) k
      exact (show |x k-y k|≤‖x-y‖ by simpa [Real.norm_eq_abs] using hh).trans_lt hxy
    rw [abs_lt] at hd
    rw [abs_le]
    have hxc := hxcoord k
    rw [abs_le] at hxc
    constructor <;> linarith
theorem expanded_norm_bound (i : Lattice) (x : Space)
    (hx : x∈expandedCell i) : ‖x-center i‖≤8 := by
  have hsq : ‖x-center i‖^2≤48 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ k : Fin 3, (16:ℝ) := by
        apply Finset.sum_le_sum
        intro k _
        have hh := hx k
        have he : (x-center i) k=x k-(i k:ℝ) := rfl
        rw [he]
        have hh0 := abs_nonneg (x k-(i k:ℝ))
        nlinarith [sq_abs (x k-(i k:ℝ))]
      _ = 48 := by norm_num
  nlinarith [norm_nonneg (x-center i)]

def expanded (g : Distribution) (i : Lattice) (t : ℝ) : Static.Density :=
  fun x p => (expandedCell i).indicator (fun y => g t (y,p)) x

def nearKernel (h : Static.Density) (x y : Space) : ℝ≥0∞ :=
  (Static.nn ‖x-y‖⁻¹)^2 * Static.ρ (h x) * Static.ρ (h y)

def nearCost (h : Static.Density) :=
  ∫⁻ z : Space × Space in {z | ‖z.1-z.2‖ < 1},
    nearKernel h z.1 z.2 ∂((volume : Measure Space).prod volume)

def cost (g f : Distribution) (i : Lattice) (t : ℝ) :=
  ∫⁻ x in cell i, ENNReal.ofReal ‖electricField f t x‖ * densityEN g t x

theorem rho_meas {g : Distribution} {t : ℝ} (hm : Measurable (g t)) :
    Measurable (densityEN g t) := by
  unfold densityEN Static.ρ Static.mom Static.nn
  simpa using hm.ennreal_ofReal.lintegral_prod_right

theorem expand_meas {g : Distribution} {t : ℝ} (hm : Measurable (g t)) (i : Lattice) :
    Measurable (Function.uncurry (expanded g i t)) := by
  let S := {q : Phase | q.1 ∈ expandedCell i}
  have he : Function.uncurry (expanded g i t) = S.indicator (g t) := by
    funext q
    by_cases hq : q.1 ∈ expandedCell i
    · simp [Function.uncurry,S,expanded,hq]
    simp [Function.uncurry,S,expanded,hq]
  rw [he]
  exact hm.indicator ((expandedCell_measurable i).preimage measurable_fst)

theorem expanded_density {g : Distribution} {i : Lattice} {t : ℝ} (x : Space) :
    Static.ρ (expanded g i t x) = (expandedCell i).indicator (densityEN g t) x := by
  by_cases h : x ∈ expandedCell i
  · unfold expanded; simp only [indicator_of_mem h]; rfl
  simp [expanded,h,Static.ρ,Static.mom,Static.nn]

theorem near_meas {g : Distribution} {t : ℝ} (hm : Measurable (g t)) (i : Lattice) :
    Measurable (Function.uncurry (nearKernel (expanded g i t))) := by
  have hρ : Measurable (fun x => Static.ρ (expanded g i t x)) := by
    simp_rw [expanded_density]
    exact (rho_meas hm).indicator (expandedCell_measurable i)
  exact (((((measurable_fst.sub measurable_snd).norm.inv.ennreal_ofReal).pow_const 2).mul
    (hρ.comp measurable_fst)).mul (hρ.comp measurable_snd))

theorem near_identity {g : Distribution} {t : ℝ} (hm : Measurable (g t)) (i : Lattice) :
    nearCost (expanded g i t) =
      ∫⁻ x, ∫⁻ y in {y : Space | ‖x-y‖ < 1}, nearKernel (expanded g i t) x y := by
  let S := {z : Space × Space | ‖z.1-z.2‖ < 1}
  have hS : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
  unfold nearCost
  rw [← lintegral_indicator hS]
  refine (lintegral_prod _ ((near_meas hm i).indicator hS).aemeasurable).trans ?_
  apply lintegral_congr
  intro x
  have hA : MeasurableSet {y : Space | ‖x-y‖ < 1} :=
    measurableSet_lt (by fun_prop) measurable_const
  rw [← lintegral_indicator hA]
  apply lintegral_congr
  intro y
  by_cases hy : ‖x-y‖ < 1 <;> simp [S,hy]

theorem kernel_exact (r : Space) :
    ENNReal.ofReal ‖coulomb r‖ = (Static.nn ‖r‖⁻¹)^2 := by
  by_cases h : r = 0
  · simp [h,coulomb,Static.nn]
  have hr := norm_pos_iff.mpr h
  rw [coulomb,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),Static.nn,
    ← ENNReal.ofReal_pow (by positivity)]
  congr 1
  field_simp

theorem rho_upper (g : Distribution) (t : ℝ) (hn : ∀ q, 0 ≤ g t q) (x : Space) :
    ENNReal.ofReal ‖density g t x‖ ≤ densityEN g t x := by
  rw [ofReal_norm,density]
  apply (enorm_integral_le_lintegral_enorm _).trans
  apply lintegral_mono
  intro p
  change ‖g t (x,p)‖ₑ ≤ ENNReal.ofReal (1*g t (x,p))
  rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg (hn _),one_mul]

theorem field_upper (g : Distribution) (t : ℝ) (hn : ∀ q, 0 ≤ g t q) (x : Space) :
    ENNReal.ofReal ‖electricField g t x‖ ≤
      ∫⁻ y, (Static.nn ‖x-y‖⁻¹)^2 * densityEN g t y := by
  rw [ofReal_norm,electricField]
  apply (enorm_integral_le_lintegral_enorm _).trans
  apply lintegral_mono
  intro y
  change ‖density g t y • coulomb (x-y)‖ₑ ≤ (Static.nn ‖x-y‖⁻¹)^2 * densityEN g t y
  rw [← ofReal_norm,norm_smul,ENNReal.ofReal_mul (norm_nonneg _),kernel_exact,mul_comm]
  exact mul_le_mul_right (rho_upper g t hn y) _

theorem far_upper (g f : Distribution) (t : ℝ) (hle : ∀ q, g t q ≤ f t q) (x : Space) :
    (∫⁻ y in {y : Space | 1 ≤ ‖x-y‖}, (Static.nn ‖x-y‖⁻¹)^2 * densityEN g t y) ≤
      ∫⁻ y in {y : Space | 1 ≤ ‖x-y‖}, densityEN f t y / ENNReal.ofReal (‖x-y‖^2) := by
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet {y : Space | 1 ≤ ‖x-y‖} from
      measurableSet_le measurable_const (measurable_const.sub measurable_id).norm)] with y hy
  have h : 0 < ‖x-y‖ := zero_lt_one.trans_le hy
  have hd : densityEN g t y ≤ densityEN f t y := by
    apply lintegral_mono
    intro p
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hle (y,p)) zero_le_one)
  change (Static.nn ‖x-y‖⁻¹)^2 * densityEN g t y ≤ densityEN f t y / ENNReal.ofReal (‖x-y‖^2)
  rw [Static.nn,← ENNReal.ofReal_pow (by positivity),inv_pow,ENNReal.ofReal_inv_of_pos
    (by positivity),mul_comm,div_eq_mul_inv]
  gcongr
end ArXivV3.Details.Grid

namespace ArXivV3.Details.Grid
open HFM.Static.EnergyShell

theorem close_cost (g f : Distribution) (i : Lattice) (t : ℝ)
    (hm : Measurable (g t)) (hn : ∀ q, 0 ≤ g t q) (hle : ∀ q, g t q ≤ f t q)
    (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hb : ∀ x, ‖electricField f t x-electricField g t x‖ ≤ B)
    (hd : ∀ x, (∫⁻ y in {y : Space | 1 ≤ ‖x-y‖},
      densityEN f t y/ENNReal.ofReal (‖x-y‖^2)) ≤ ENNReal.ofReal D) :
    cost g f i t ≤ nearCost (expanded g i t) +
      ENNReal.ofReal (B+D)*(∫⁻ x in cell i, densityEN g t x) := by
  let A := fun x : Space => {y : Space | ‖x-y‖ < 1}
  let M := fun x y : Space => (Static.nn ‖x-y‖⁻¹)^2 * densityEN g t y
  let k := fun x => ∫⁻ y in A x, nearKernel (expanded g i t) x y
  have hnear (x : Space) : MeasurableSet (A x) := measurableSet_lt
    (measurable_const.sub measurable_id).norm measurable_const
  have hE (x : Space) : ENNReal.ofReal ‖electricField f t x‖ ≤
      (∫⁻ y in A x, M x y) + ENNReal.ofReal (B+D) := by
    have h1 := norm_le_norm_sub_add (electricField f t x) (electricField g t x)
    have h2 : ‖electricField f t x‖ ≤ B+‖electricField g t x‖ :=
      h1.trans (add_le_add_left (hb x) _)
    have hfar : (∫⁻ y in (A x)ᶜ, M x y) ≤ ENNReal.ofReal D := by
      have he : (A x)ᶜ = {y : Space | 1 ≤ ‖x-y‖} := by ext y; simp [A]
      rw [he]; exact (far_upper g f t hle x).trans (hd x)
    have hg : ENNReal.ofReal ‖electricField g t x‖ ≤ ∫⁻ y, M x y := field_upper g t hn x
    rw [← lintegral_add_compl (M x) (hnear x)] at hg
    apply (ENNReal.ofReal_le_ofReal h2).trans
    rw [ENNReal.ofReal_add hB (norm_nonneg _),ENNReal.ofReal_add hB hD]
    exact (add_le_add le_rfl (hg.trans (add_le_add le_rfl hfar))).trans_eq (by ac_rfl)
  have hpt (x : Space) (hx : x ∈ cell i) :
      ENNReal.ofReal ‖electricField f t x‖ * densityEN g t x ≤
        k x + ENNReal.ofReal (B+D) * densityEN g t x := by
    apply (mul_le_mul_left (hE x) (densityEN g t x)).trans
    rw [add_mul]
    apply add_le_add _ le_rfl
    have hM : Measurable (M x) :=
      (((measurable_const.sub measurable_id).norm.inv.ennreal_ofReal).pow_const 2).mul (rho_meas hm)
    rw [← lintegral_mul_const _ hM]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (hnear x)] with y hy
    obtain ⟨ha,hb'⟩ := close_pair_in_expanded i x y hx hy
    rw [nearKernel,expanded_density,expanded_density,indicator_of_mem ha,indicator_of_mem hb']
    unfold M
    exact le_of_eq (by ac_rfl)
  unfold cost
  have hm' : Measurable (fun x => ENNReal.ofReal (B+D) * densityEN g t x) := measurable_const.mul (rho_meas hm)
  have hmain : (∫⁻ x in cell i, ENNReal.ofReal ‖electricField f t x‖ * densityEN g t x) ≤
      ∫⁻ x in cell i, k x + ENNReal.ofReal (B+D) * densityEN g t x := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (cell_measurable i)] with x hx
    exact hpt x hx
  rw [lintegral_add_right _ hm',lintegral_const_mul _ (rho_meas hm)] at hmain
  rw [near_identity hm i]
  exact hmain.trans (add_le_add (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)) le_rfl)

theorem energy_finite (g f : Distribution) (t : ℝ) (i : Lattice)
    (hn : ∀ q, 0 ≤ g t q) (hle : ∀ q, g t q ≤ f t q)
    (R : ℝ) (hR : 0 ≤ R) (hbound : ∀ x p, g t (x,p) ≠ 0 → gamma p ≤ R)
    (hM : (∫⁻ x in Metric.ball (center i) 9, densityEN f t x) < ⊤) :
    Static.H (expanded g i t) < ⊤ := by
  have hball : MeasurableSet (Metric.ball (center i) 9) := measurableSet_ball
  have hmass : ENNReal.ofReal R * ∫⁻ x in Metric.ball (center i) 9, densityEN f t x < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM
  rw [← lintegral_indicator hball,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hmass
  apply lt_of_le_of_lt _ hmass
  unfold Static.H
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ expandedCell i
  · have hb : x ∈ Metric.ball (center i) 9 := by
      rw [Metric.mem_ball,dist_eq_norm]
      linarith [expanded_norm_bound i x hx]
    change Static.e (expanded g i t x) ≤
      ENNReal.ofReal R*(Metric.ball (center i) 9).indicator (densityEN f t) x
    rw [indicator_of_mem hb]
    unfold densityEN Static.ρ Static.mom
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro p
    change ENNReal.ofReal (gamma p * expanded g i t x p) ≤
      ENNReal.ofReal R * ENNReal.ofReal (1*f t (x,p))
    rw [expanded,indicator_of_mem hx,one_mul,← ENNReal.ofReal_mul hR]
    apply ENNReal.ofReal_le_ofReal
    by_cases h : g t (x,p) = 0
    · rw [h,mul_zero]; exact mul_nonneg hR ((hn _).trans (hle _))
    exact mul_le_mul (hbound x p h) (hle _) (hn _) hR
  simp [Static.e,Static.mom,Static.nn,expanded,hx]

end ArXivV3.Details.Grid

namespace ArXivV3.Details.Grid
open HFM.Static HFM.Static.EnergyShell

def root (w : ℝ) (h : Density) : ℝ≥0∞ :=
  (nn w * Y h 2 * nearInteraction h) ^ (1/2 : ℝ)

def localRhs (C w : ℝ) (h : Density) := nn C * root w h + nn (C*w)*H h

def localSum (h : Density) :=
  nearCost h + phasePairCost (strictNear workPairKernel) h +
    (phasePairCost (strictNear phiPairKernel) h + phasePairCost (strictNear logPairKernel) h)

theorem near_mono (C F : ℝ) (g : Density) (hg : ∀ x p, 0 ≤ g x p) :
    nearRHS C F g 1 ≤ nearRHS C F g 2 := by
  have hY : Y g 1 ≤ Y g 2 := by
    apply lintegral_mono
    intro x
    apply lintegral_mono
    intro p
    apply ENNReal.ofReal_le_ofReal
    dsimp
    simp only [pow_one]
    have hγ : 1 ≤ γ p := by
      unfold γ HFM.gamma HFM.bracket
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖p‖])
    have hL : 1 ≤ L (γ p) := le_add_of_nonneg_right (Real.log_nonneg hγ)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)) (hg x p)
  unfold nearRHS
  exact add_le_add (mul_le_mul' le_rfl
    (ENNReal.rpow_le_rpow (mul_le_mul' (mul_le_mul' le_rfl hY) le_rfl) (by norm_num))) le_rfl

theorem near_scale (C K w : ℝ) (h : Density)
    (hC : 0 < C) (hK : 0 < K) (hw : 0 ≤ w) :
    let A := C*K^(1/2:ℝ)+C*K
    nearRHS C (K*w) h 2 ≤ localRhs A w h := by
  intro A
  have he : (nn (K*w) * Y h 2 * nearInteraction h)^(1/2:ℝ) =
      nn (K^(1/2:ℝ)) * root w h := by
    unfold root nn
    rw [ENNReal.ofReal_mul hK.le, mul_assoc, mul_assoc,← mul_assoc (ENNReal.ofReal w),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2),
      ENNReal.ofReal_rpow_of_nonneg hK.le (by norm_num)]
  have h1 : C*K^(1/2:ℝ) ≤ A := le_add_of_nonneg_right (by positivity)
  have h2 : C*K ≤ A := le_add_of_nonneg_left (by positivity)
  unfold nearRHS localRhs
  rw [he,← mul_assoc]
  unfold nn
  rw [← ENNReal.ofReal_mul hC.le, ← mul_assoc C K w]
  exact add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal h1) _)
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h2 hw)) _)

theorem local_mono {A C w : ℝ} (h : Density) (hw : 0 ≤ w) (hac : A ≤ C) :
    localRhs A w h ≤ localRhs C w h :=
  add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal hac) _)
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hac hw)) _)

/-- Both near terms needed for (4.32) and (5.4), with a common constant. -/
theorem local_budget (K : ℝ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, 0 ≤ w → ∀ h : Density,
      BoundedPhase h (K*w) → H h < ⊤ →
      localSum h ≤ localRhs C w h ∧ nearCost h ≤ localRhs C w h := by
  obtain ⟨B,hB,ha⟩ := HFM.Static.EnergyShell.lemma_3_7
  let A := B*K^(1/2:ℝ)+B*K
  have hA : 0 < A := by unfold A; positivity
  refine ⟨3*A,by positivity,?_⟩
  intro w hw h hh hH
  obtain ⟨h1,h2,h3⟩ := ha h (K*w) hh hH
  have hs := near_scale B K w h hB hK hw
  have h1' : nearCost h ≤ localRhs A w h :=
    (h1.trans (near_mono _ _ h hh.nonneg)).trans hs
  refine ⟨(add_le_add (add_le_add h1' (h2.trans hs)) (h3.trans hs)).trans ?_,
    h1'.trans (local_mono _ hw (by linarith))⟩
  have he : localRhs (3*A) w h = 3 * localRhs A w h := by
    unfold localRhs nn
    rw [mul_assoc 3 A w,ENNReal.ofReal_mul (by norm_num : 0 ≤ (3:ℝ)),
      ENNReal.ofReal_mul (by norm_num : 0 ≤ (3:ℝ))]
    norm_num [mul_add,mul_assoc]
  rw [he]
  exact le_of_eq (by ring)

theorem phase_bound (g f : Distribution) (t a L : ℝ)
    (ha : 0 ≤ a) (hL : 0 < L) (hm : Measurable (g t)) (hn : ∀ q, 0 ≤ g t q)
    (hle : ∀ q, g t q ≤ f t q) (hf : ∀ x p, f t (x,p) ≤ L*wZero a x) (i : Lattice) :
    BoundedPhase (expanded g i t) ((L*(8+2)^a)*wZero a (center i)) := by
  refine ⟨(expand_meas hm i).aemeasurable, fun x p => indicator_nonneg (fun y _ => hn (y,p)) _,?_⟩
  intro x p
  by_cases hx : x ∈ expandedCell i
  · rw [expanded,indicator_of_mem hx,mul_assoc]
    apply ((hle _).trans (hf _ _)).trans
    refine mul_le_mul_of_nonneg_left ?_ hL.le
    simpa only [wZero,omega,sub_zero] using
      Complete52.omega_displacement_bound a 8 ha (by norm_num) (0:Space) (center i) x
        (expanded_norm_bound i x hx)
  rw [expanded,indicator_of_notMem hx]
  unfold wZero bracket
  positivity
end ArXivV3.Details.Grid

namespace ArXivV3.Details.Grid
open HFM.Revised.Numbered

private theorem truncated_slice {W : Revised.Exponents} {T B : ℝ}
    (d : Family.Sample W T B) (N t : ℝ) (ht : t ∈ times T) :
    Measurable (truncated d.flow N t) ∧ (∀ z, 0 ≤ truncated d.flow N t z) ∧
      ∀ z, truncated d.flow N t z ≤ d.solution t z := by
  let L := selectedLabels d.flow ∩ {z : Phase | gamma z.2 ≤ N}
  have hm : Measurable gamma := by unfold gamma bracket; fun_prop
  refine ⟨(d.data.1.continuous.measurable.indicator
    ((Complete51.selected_labels_measurable d.flow).inter
      (measurableSet_le (hm.comp measurable_snd) measurable_const))).comp
      (d.flow.flow t).symm.measurable,fun z => indicator_nonneg (fun q _ => d.data.2.1 q) _,?_⟩
  intro z
  let q := (d.flow.flow t).symm z
  have he := d.flow.transport t ht ((d.flow.flow t).symm z)
  rw [MeasurableEquiv.apply_symm_apply] at he
  rw [he]
  change L.indicator d.initial q ≤ d.initial q
  by_cases h : q ∈ L
  · rw [indicator_of_mem h]
  rw [indicator_of_notMem h]
  exact d.data.2.1 q

/-- Same C before the sample, time, energy cutoff and lattice index.
The last mass is on Q_i, not the larger Q_i^*. -/
theorem local_and_force (W : Revised.Exponents) (T B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Family.Sample W T B, ∀ S ∈ times T,
      ∀ N : ℝ, 1 ≤ N → energyIncrement d.flow S ≤ ENNReal.ofReal N →
      ∀ t ∈ Icc 0 S, ∀ i : Lattice,
        let g := truncated d.flow N
        let h := expanded g i t
        let w := wZero W.a (center i)
        localSum h ≤ localRhs C w h ∧
          cost g d.solution i t ≤ localRhs C w h +
            ENNReal.ofReal C*(∫⁻ x in cell i, densityEN g t x) := by
  obtain ⟨⟨L,hL,hf⟩,hball,⟨D,hD,hfar⟩,_⟩ := Family.lemma_4_1 W T B
  obtain ⟨M,_,hM⟩ := hball 9 (by norm_num)
  obtain ⟨G,hG,htr⟩ := Family.lemma_4_3 W T B
  obtain ⟨A,hA,hA'⟩ := local_budget (L*(8+2)^W.a) (by positivity)
  let C := A+(G+D)
  have hac : A ≤ C := le_add_of_nonneg_right (by positivity)
  have hbc : G+D ≤ C := le_add_of_nonneg_left hA.le
  refine ⟨C,hA.trans_le hac,?_⟩
  intro d S hS N hN hinc t ht i g h w
  have htime : t ∈ times T := ⟨ht.1,ht.2.trans_lt hS.2⟩
  obtain ⟨hm,hn,hle⟩ := truncated_slice d N t htime
  obtain ⟨hs,hfield⟩ := (htr d).2.2 S hS N hN hinc
  have hN0 : 0 ≤ N := by linarith
  have hmom (x p : Space) (hx : g t (x,p) ≠ 0) : gamma p ≤ N+N := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_add hN0 hN0]
    exact (hs t ht x p hx).trans (add_le_add le_rfl hinc)
  have hbd := phase_bound g d.solution t W.a L (by linarith [W.a_gt]) hL hm hn hle
    (hf d t htime) i
  have hH := energy_finite g d.solution t i hn hle (N+N) (by positivity) hmom
    ((hM d t htime (center i)).trans_lt ENNReal.ofReal_lt_top)
  have hw : 0 ≤ w := by unfold w wZero bracket; positivity
  obtain ⟨ha,hb⟩ := hA' w hw h hbd hH
  have hi := local_mono h hw hac
  have hc := close_cost g d.solution i t hm hn hle G D hG.le hD.le
    (hfield t ht) (hfar d t htime)
  exact ⟨ha.trans hi,hc.trans (add_le_add (hb.trans hi)
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal hbc) _))⟩
end ArXivV3.Details.Grid

namespace ArXivV3.Details
open Grid HFM.Revised.Numbered HFM.Static.EnergyShell

/-- Equation (4.32). The local interaction is the strict near-interaction
of equation (3.21), with logarithm on the target. -/
theorem eq_4_32 (W : Revised.Exponents) (T B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Family.Sample W T B, ∀ S ∈ times T,
      ∀ N : ℝ, 1 ≤ N → energyIncrement d.flow S ≤ ENNReal.ofReal N →
      ∀ t ∈ Icc 0 S, ∀ i : Grid.Lattice,
        let h := expanded (truncated d.flow N) i t
        let w := wZero W.a (center i)
        localSum h ≤ ENNReal.ofReal C *
          (ENNReal.ofReal w * Static.Y h 2 * nearInteraction h)^(1/2:ℝ) +
          ENNReal.ofReal (C*w)*Static.H h := by
  obtain ⟨C,hC,ha⟩ := local_and_force W T B
  exact ⟨C,hC,fun d S hS N hN hQ t ht i => (ha d S hS N hN hQ t ht i).1⟩

/-- Equation (5.4). No mass-square error and no long-range interaction
remainder are needed after applying the strict near part of Lemma 3.7. -/
theorem eq_5_4 (W : Revised.Exponents) (T B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Family.Sample W T B, ∀ S ∈ times T,
      ∀ N : ℝ, 1 ≤ N → energyIncrement d.flow S ≤ ENNReal.ofReal N →
      ∀ t ∈ Icc 0 S, ∀ i : Grid.Lattice,
        let g := truncated d.flow N
        let h := expanded g i t
        let w := wZero W.a (center i)
        (∫⁻ x in cell i, ENNReal.ofReal ‖electricField d.solution t x‖ * densityEN g t x) ≤
          ENNReal.ofReal C * (ENNReal.ofReal w * Static.Y h 2 * nearInteraction h)^(1/2:ℝ) +
          ENNReal.ofReal (C*w)*Static.H h +
          ENNReal.ofReal C*(∫⁻ x in cell i, densityEN g t x) := by
  obtain ⟨C,hC,ha⟩ := local_and_force W T B
  exact ⟨C,hC,fun d S hS N hN hQ t ht i => (ha d S hS N hN hQ t ht i).2⟩

#print axioms eq_4_32
#print axioms eq_5_4
end ArXivV3.Details

/-! ## Equation (5.15): both endpoint quantities for the unregularized action. -/

namespace ArXivV3.Details
open ArXivV3.Action HFM.Evolution.Complete54

/-! The unregularized A and B in (5.15). The norm bound is proved in
extended nonnegative reals before using the finite estimate (5.8). -/

theorem slices_le (g : Distribution) (t : ℝ) (h : ∀ q, 0 ≤ g t q) (y : Space) :
    ENNReal.ofReal ‖momentum g t y‖ ≤ kineticEN g t y ∧
    ENNReal.ofReal ‖kinetic g t y‖ ≤ kineticEN g t y := by
  constructor
  · rw [ofReal_norm,momentum]
    apply (enorm_integral_le_lintegral_enorm _).trans
    apply lintegral_mono
    intro p
    change ‖g t (y,p) • p‖ₑ ≤ ENNReal.ofReal (gamma p * g t (y,p))
    rw [← ofReal_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg (h _),mul_comm]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (norm_le_gamma p) (h _))
  rw [ofReal_norm,kinetic]
  apply (enorm_integral_le_lintegral_enorm _).trans
  apply lintegral_mono
  intro p
  change ‖gamma p * g t (y,p)‖ₑ ≤ ENNReal.ofReal (gamma p * g t (y,p))
  rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg (mul_nonneg (gamma_nonneg _) (h _))]

theorem weighted_local (s T : ℝ) (hs : 0 ≤ s) (hT : 0 ≤ T) (x c y : Space)
    (hx : ‖x-c‖ ≤ T) (hy : ‖y-x‖ ≤ 8) :
    1 ≤ ENNReal.ofReal (localWeightCost s (8+T)) * ENNReal.ofReal (omega s c y) := by
  have h : ‖y-c‖ ≤ 8+T := by
    rw [show y-c = (y-x)+(x-c) by abel]
    exact (norm_add_le _ _).trans (add_le_add hy hx)
  rw [← ENNReal.ofReal_mul (local_weight_cost_nonneg _ _),← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (local_weight_cost_bound s _ hs (by positivity) _ _ h)

theorem weighted_actions (χ : Cutoff) (g : Distribution) (t : ℝ) (h : ∀ q, 0 ≤ g t q)
    (s T : ℝ) (hs : 0 ≤ s) (hT : 0 ≤ T) (x c u : Space) (hx : ‖x-c‖ ≤ T) (hu : ‖u‖ ≤ 1) :
    ENNReal.ofReal (|kineticA χ g t x u|+‖kineticB χ g t x‖) ≤
      ENNReal.ofReal (3 * localWeightCost s (8+T)) *
        ∫⁻ y, ENNReal.ofReal (omega s c y) * kineticEN g t y := by
  let a := fun y => inner ℝ (momentum g t y - kinetic g t y • u) (gradDistance χ (y-x))
  let b := fun y => kinetic g t y • gradDistance χ (y-x)
  let L := ENNReal.ofReal (localWeightCost s (8+T))
  let G := fun y => L * (ENNReal.ofReal (omega s c y) * kineticEN g t y)
  have hcomp (y : Space) (hy : ‖y-x‖ ≤ 8) : kineticEN g t y ≤ G y := by
    unfold G L
    rw [← mul_assoc]
    exact le_mul_of_one_le_left' (weighted_local s T hs hT x c y hx hy)
  have ha : ‖∫ y, a y‖ₑ ≤ ∫⁻ y, (2:ℝ≥0∞)*G y := by
    apply (enorm_integral_le_lintegral_enorm _).trans
    apply lintegral_mono
    intro y
    rcases le_total 8 ‖y-x‖ with hfar|hnear
    · simp [a,radial_gradient_support χ _ hfar]
    have ha : |a y| ≤ ‖momentum g t y‖ + ‖kinetic g t y‖ := by
      apply (abs_real_inner_le_norm _ _).trans
      apply (mul_le_of_le_one_right (norm_nonneg _) (radial_gradient_norm χ _)).trans
      apply (norm_sub_le _ _).trans
      rw [norm_smul]
      exact add_le_add le_rfl (mul_le_of_le_one_right (norm_nonneg _) hu)
    change ‖a y‖ₑ ≤ 2 * G y; rw [Real.enorm_eq_ofReal_abs,two_mul]
    apply (ENNReal.ofReal_le_ofReal ha).trans
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact add_le_add ((slices_le g t h y).1.trans (hcomp y hnear))
      ((slices_le g t h y).2.trans (hcomp y hnear))
  have hb : ‖∫ y, b y‖ₑ ≤ ∫⁻ y, G y := by
    apply (enorm_integral_le_lintegral_enorm _).trans
    apply lintegral_mono
    intro y
    rcases le_total 8 ‖y-x‖ with hfar|hnear
    · simp [b,radial_gradient_support χ _ hfar]
    change ‖b y‖ₑ ≤ G y; rw [← ofReal_norm]
    apply le_trans _ ((slices_le g t h y).2.trans (hcomp y hnear))
    apply ENNReal.ofReal_le_ofReal
    unfold b; rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (radial_gradient_norm χ _)
  change ENNReal.ofReal (|∫ y, a y|+‖∫ y, b y‖) ≤ _
  rw [ENNReal.ofReal_add (abs_nonneg _) (norm_nonneg _),← Real.enorm_eq_ofReal_abs,ofReal_norm]
  apply (add_le_add ha hb).trans
  rw [lintegral_const_mul' _ _ (by simp), ← add_one_mul]
  unfold G L
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul (by norm_num)]
  norm_num [mul_assoc]

end ArXivV3.Details

namespace ArXivV3.Details
open HFM.Revised.Numbered ArXivV3.Action HFM.Evolution.Complete54

/-- Equation (5.15) for the unregularized A, B of the paper, together with
finiteness of h_Q. The constant precedes the sample, cutoff and target.
In particular it does not require a bound on derivatives of the data. -/
theorem eq_5_15 (W : Revised.Exponents) (T B s : ℝ) (hs : 3 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Family.Sample W T B, ∀ P : ℝ, 4 ≤ P →
      ∀ χ : Cutoff, ∀ z : Phase, ∀ t ∈ times T,
        let g := middlePopulation d.flow P
        let x := X d.flow z t
        let u := U d.flow z t
        let h := energyTail d.flow s (P^(1/4 : ℝ)) z.1
        h < ⊤ ∧ |kineticA χ g t x u| + ‖kineticB χ g t x‖ ≤ C*h.toReal ∧
          IdentityAt χ d.flow g z t := by
  obtain ⟨C,hC,hh⟩ := Family.lemma_5_3 W T B s hs
  let K := 3*localWeightCost s (8+T)
  have hK : 0 < K := by unfold K localWeightCost; positivity
  refine ⟨K*C,mul_pos hK hC,?_⟩
  intro d P hP χ z t ht g x u h
  have h0 : 0 ≤ T := ht.1.trans ht.2.le
  have hQ : 1 < P^(1/4 : ℝ) := Real.one_lt_rpow (by linarith) (by norm_num)
  obtain ⟨D,_,hD⟩ := (Family.lemma_5_2 W T B s hs).1
  have hfin : h < ⊤ := (hD d _ hQ z.1).trans_lt ENNReal.ofReal_lt_top
  have hn (q : Phase) : 0 ≤ g t q := indicator_nonneg (fun y _ => d.data.2.1 y) _
  have hx : ‖x-z.1‖ ≤ T := (Complete52.middle_finite_speed d.flow t ht z).trans ht.2.le
  have ha := weighted_actions χ g t hn s T (by linarith) h0 x z.1 u hx (v_bound _)
  have hb : ENNReal.ofReal (|kineticA χ g t x u| + ‖kineticB χ g t x‖) ≤
      ENNReal.ofReal (K*C)*h := by
    rw [ENNReal.ofReal_mul hK.le,mul_assoc]
    exact ha.trans (mul_le_mul_right ((hh d P hP).1 z.1 t ht) _)
  refine ⟨hfin,?_,eq_5_16 χ d.bounded d.classical d.flow P (by linarith) z t ht⟩
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) hb
  rwa [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at he

#print axioms eq_5_15
end ArXivV3.Details

/-! ## Equations (6.14)–(6.18): the angular integral and the differentiated action. -/

namespace ArXivV3.Details
open HFM.Evolution.Remaining.Packing62

/-- The rational angular weight on p. 46. -/
def beta (P : ℝ) (V n : Space) : ℝ :=
  P^2 / (P+‖transverse n V‖)

/-- The code in HFM uses a piecewise weight. The comparison is one-sided. -/
theorem beta_comparison (P : ℝ) (hP : 0 < P) (V n : Space) :
    rawBeta P V n ≤ 5 * beta P V n := by
  unfold rawBeta beta
  set u := ‖transverse n V‖
  have hu : 0 ≤ u := norm_nonneg _
  have hp : 0 < P + u := by linarith
  rw [← mul_div_assoc]
  split_ifs with h
  · rw [le_div_iff₀ hp]
    nlinarith
  have hu' : 0 < u := by linarith
  rw [div_le_div_iff₀ (sq_pos_of_pos hu') hp]
  calc
    P^3*(P+u) = P^2*(P*(P+u)) := by ring
    _ ≤ P^2*(5*u^2) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith
    _ = 5*P^2*u^2 := by ring

/-- Slices satisfying (6.11) automatically have finite mass and projected second moment. -/
theorem slice_finite (h : Space → ℝ) (F P : ℝ) (hm : AEMeasurable h volume)
    (hh : ∀ p, 0 ≤ h p) (hf : ∀ p, h p ≤ F)
    (hs : ∀ p, h p ≠ 0 → ‖p‖ ≤ 2*P) (n V : Space) (hn : ‖n‖ = 1) :
    Integrable h ∧ Integrable (fun p => h p*‖transverse n (p-V)‖^2) := by
  have hb : Integrable h := by
    have hball : Integrable ((Metric.closedBall (0:Space) (2*P)).indicator
        (fun _ : Space => F)) := by
      rw [integrable_indicator_iff measurableSet_closedBall]
      exact (integrableOn_const (measure_closedBall_lt_top.ne))
    refine hball.mono' hm.aestronglyMeasurable (.of_forall fun p => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (hh p)]
    by_cases h0 : h p = 0
    · rw [h0]
      exact indicator_nonneg (fun _ _ => (hh 0).trans (hf 0)) p
    · rw [indicator_of_mem (show p ∈ Metric.closedBall (0:Space) (2*P) by
        simpa [Metric.mem_closedBall,dist_zero_right] using hs p h0)]
      exact hf p
  refine ⟨hb,?_⟩
  have hmeas : Measurable (fun p : Space => ‖transverse n (p-V)‖^2) := by
    simp only [transverse_unit_sq n _ hn]
    fun_prop
  refine (hb.mul_const ((2*P+‖V‖)^2)).mono' (hm.mul hmeas.aemeasurable).aestronglyMeasurable
    (.of_forall fun p => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hh p) (sq_nonneg _))]
  by_cases h0 : h p = 0
  · simp [h0]
  apply mul_le_mul_of_nonneg_left _ (hh p)
  rw [transverse_unit_sq n _ hn]
  exact (sub_le_self _ (sq_nonneg _)).trans (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le p V).trans (add_le_add_left (hs p h0) _)) 2)

/-- The two packing estimates (6.16). The threshold 4P is included. -/
theorem eq_6_16 (h : Space → ℝ) (F P : ℝ) (hF : 0 ≤ F) (hP : 0 < P)
    (hm : AEMeasurable h volume) (hh : ∀ p, 0 ≤ h p) (hf : ∀ p, h p ≤ F)
    (hs : ∀ p, h p ≠ 0 → ‖p‖ ≤ 2*P) (n V : Space) (hn : ‖n‖ = 1) :
    let D := ∫ p, h p * ‖transverse n (p-V)‖^2
    (∫ p,h p)^2 ≤ 64*F*P*D ∧
    (4*P ≤ ‖transverse n V‖ → (∫ p,h p)^2 ≤ 1024*F*(P^3/‖transverse n V‖^2)*D) := by
  intro D
  obtain ⟨hi,him⟩ := slice_finite h F P hm hh hf hs n V hn
  have hd : 0 ≤ D := integral_nonneg fun p => mul_nonneg (hh p) (sq_nonneg _)
  have hsmall : (∫ p,h p)^2 ≤ 64*F*P*D := by
    rcases hF.eq_or_lt with h0|hpos
    · have hz : h = (fun _ => 0) := funext fun p => le_antisymm ((hf p).trans_eq h0.symm) (hh p)
      simp [hz,← h0]
    exact raw_small_packing h hi hh F P hpos hP hf hs n V hn him
  refine ⟨hsmall, fun hlarge => ?_⟩
  rcases hlarge.eq_or_lt with he|hlt
  · rw [← he, show 1024*F*(P^3/(4*P)^2) = 64*F*P by field_simp; ring]
    exact hsmall
  refine (raw_large_packing h hi hh F P hF hP hf hs n V hn him hlt).trans ?_
  gcongr
  norm_num

/-- The manuscript's rational weight in (6.17), including zero density. -/
theorem eq_6_17 (h : Space → ℝ) (F P : ℝ) (hF : 0 ≤ F) (hP : 0 < P)
    (hm : AEMeasurable h volume) (hh : ∀ p, 0 ≤ h p) (hf : ∀ p, h p ≤ F)
    (hs : ∀ p, h p ≠ 0 → ‖p‖ ≤ 2*P) (n V : Space) (hn : ‖n‖ = 1) :
    (∫ p,h p)^2 ≤ 1280*F*beta P V n*(∫ p,h p*‖transverse n (p-V)‖^2) := by
  obtain ⟨hi,him⟩ := slice_finite h F P hm hh hf hs n V hn
  have hd : 0 ≤ ∫ p, h p * ‖transverse n (p-V)‖^2 :=
    integral_nonneg fun p => mul_nonneg (hh p) (sq_nonneg _)
  apply (raw_projected_packing h hi hh F P hF hP hf hs n V hn him).trans
  refine mul_le_mul_of_nonneg_right ?_ hd
  exact (mul_le_mul_of_nonneg_left (beta_comparison P hP V n)
    (show 0 ≤ 256*F by positivity)).trans_eq (by ring)

#print axioms eq_6_16
#print axioms eq_6_17
end ArXivV3.Details

namespace HFM.Static
open WithLp
/-- Specialization of the sphere chart in HFM.Framework.Static, retaining
the equality before enlarging the interval. The disintegration proof is
adapted from Lemma36_P04_sphere_latitude_pushforward in that file. -/
theorem v3_latitude_eq (ω : E) (hω : ‖ω‖ = 1)
    (f : ℝ → ℝ) (hf : Measurable f) :
    (∫⁻ u : Metric.sphere (0:E) 1, nn (f (dot ω (u:E))) ∂(volume : Measure E).toSphere) =
      nn (2*Real.pi) * ∫⁻ t : ℝ in Set.Ioo (-1) 1, nn (f t) := by
  classical
  have hchart := P04_orthonormal_sphere_chart_pushforward
  have hv : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (fun _ : Fin 3 => ω)) := by
    rw [orthonormal_subsingleton_iff]
    intro i
    exact hω
  obtain ⟨B, hB⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp :
    Module.finrank ℝ E = Fintype.card (Fin 3))
  have hB0 : B 0 = ω := hB 0 (by simp)
  let Φ : ℝ × ℝ → E := fun q => B.repr.symm
    (toLp 2 ![q.1, Real.sqrt (1-q.1^2)*Real.cos q.2,
      Real.sqrt (1-q.1^2)*Real.sin q.2])
  have hΦ : Continuous Φ := by
    apply B.repr.symm.continuous.comp
    apply (PiLp.continuous_toLp 2 _).comp
    fun_prop
  have hdot (q : ℝ × ℝ) : dot ω (Φ q) = q.1 := by
    rw [dot, ← hB0, ← B.repr_apply_apply]
    simp [Φ]
  have hmeas : Measurable (fun z : E => nn (f (dot ω z))) := by
    apply Measurable.ennreal_ofReal
    exact hf.comp (by unfold dot; fun_prop)
  have hpush : (∫⁻ u : Metric.sphere (0:E) 1, nn (f (dot ω (u:E)))
      ∂(volume : Measure E).toSphere) =
      ∫⁻ q : ℝ × ℝ in (Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi),
        nn (f q.1) ∂(volume : Measure ℝ).prod (volume : Measure ℝ) := by
    rw [← lintegral_map hmeas measurable_subtype_coe, ← hchart B,
      lintegral_map hmeas hΦ.measurable]
    apply lintegral_congr_ae
    filter_upwards with q
    rw [hdot]
  rw [hpush, setLIntegral_prod (fun q : ℝ × ℝ => nn (f q.1))
    ((hf.comp measurable_fst).ennreal_ofReal.aemeasurable)]
  simp only [lintegral_const, Measure.restrict_apply_univ]
  have hlen : (volume : Measure ℝ) (Set.Ioo (-Real.pi) Real.pi) = nn (2*Real.pi) := by
    rw [Real.volume_Ioo]
    congr 1
    ring
  rw [hlen]
  calc
    _ = nn (2*Real.pi) * ∫⁻ t : ℝ in Set.Ioo (-1) 1, nn (f t) := by
      rw [lintegral_mul_const' (nn (2*Real.pi)) (fun t : ℝ => nn (f t)) ENNReal.ofReal_ne_top]
      exact mul_comm _ _
end HFM.Static
namespace ArXivV3.Details
open Real HFM.Evolution.Remaining.Packing62

private def lat (P v t : ℝ) := P^2/(P+v*Real.sqrt (1-t^2))
private def arc (P v θ : ℝ) := Real.sin θ/(P+v*Real.sin θ)
private theorem lat_cont (P v : ℝ) (hP : 0 < P) (hv : 0 ≤ v) : Continuous (lat P v) := by
  exact continuous_const.div (continuous_const.add
    (continuous_const.mul (continuous_const.sub (continuous_id.pow 2)).sqrt))
    (fun t => ne_of_gt (add_pos_of_pos_of_nonneg hP (mul_nonneg hv (Real.sqrt_nonneg _))))

private theorem arc_bound (P v : ℝ) (hP : 0 < P) (hv : 0 ≤ v) :
    IntervalIntegrable (arc P v) volume 0 π ∧
      (∫ θ in (0:ℝ)..π, arc P v θ) ≤ π/(P+v) := by
  have hs : ∀ θ ∈ Icc (0:ℝ) π, 0 ≤ Real.sin θ :=
    fun _ h => sin_nonneg_of_nonneg_of_le_pi h.1 h.2
  have hden : ∀ θ ∈ Icc (0:ℝ) π, 0 < P+v*Real.sin θ :=
    fun θ h => add_pos_of_pos_of_nonneg hP (mul_nonneg hv (hs θ h))
  have hc : ContinuousOn (arc P v) (Icc (0:ℝ) π) :=
    continuous_sin.continuousOn.div (continuous_const.add
      (continuous_const.mul continuous_sin)).continuousOn (fun θ h => (hden θ h).ne')
  have hi : IntervalIntegrable (arc P v) volume 0 π :=
    hc.intervalIntegrable_of_Icc pi_pos.le
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ _θ in (0:ℝ)..π, (1/(P+v)) := by
      refine intervalIntegral.integral_mono_on pi_pos.le hi intervalIntegrable_const ?_
      intro θ hθ
      unfold arc
      rw [div_le_div_iff₀ (hden θ hθ) (by positivity : 0 < P+v)]
      nlinarith [mul_le_mul_of_nonneg_left (sin_le_one θ) hP.le]
    _ = π/(P+v) := by simp [div_eq_mul_inv]

private theorem lat_to_arc (P v : ℝ) (hP : 0 < P) (hv : 0 ≤ v) :
    (∫⁻ t in Ioo (-1:ℝ) 1, ENNReal.ofReal (lat P v t)) =
      ENNReal.ofReal (P^2 * ∫ θ in (0:ℝ)..π, arc P v θ) := by
  have hcont := lat_cont P v hP hv
  have hi : IntegrableOn (lat P v) (Ioo (-1:ℝ) 1) :=
    (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioo (-1:ℝ) 1)] (lat P v) :=
    Eventually.of_forall (fun t => div_nonneg (sq_nonneg _) (add_nonneg hP.le (mul_nonneg hv (sqrt_nonneg _))))
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
  congr 1
  have hder (x : ℝ) (_ : x ∈ uIcc (0:ℝ) π) :
      HasDerivAt (fun t => -Real.cos t) (Real.sin x) x := by
    simpa only [neg_neg] using! (Real.hasDerivAt_cos x).neg
  have h := intervalIntegral.integral_comp_mul_deriv hder continuous_sin.continuousOn hcont
  simp only [Real.cos_zero,Real.cos_pi,neg_neg] at h
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a:=(-1:ℝ)) (b:=1))]
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1), ← h,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ hθ
  rw [uIcc_of_le pi_pos.le] at hθ
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  simp only [Function.comp_apply,lat,arc,neg_sq, ← sin_sq,Real.sqrt_sq hs]
  ring

private theorem axis (V : Space) : ∃ ω : Space, ‖ω‖ = 1 ∧ V = ‖V‖ • ω := by
  by_cases h : V = 0
  · exact ⟨basis 0,by simp [basis],by simp [h]⟩
  have hp := norm_pos_iff.mpr h
  exact ⟨‖V‖⁻¹ • V, by simp [norm_smul,hp.ne'],
    (smul_inv_smul₀ hp.ne' V).symm⟩

private theorem latitude_formula (P : ℝ) (V : Space) (hP : 0 < P) :
    (∫⁻ n : Metric.sphere (0:Space) 1, ENNReal.ofReal (beta P V n)
      ∂(volume : Measure Space).toSphere) =
    ENNReal.ofReal (2*π*P^2 * ∫ θ in (0:ℝ)..π, Real.sin θ/(P+‖V‖*Real.sin θ)) := by
  obtain ⟨ω,hω,he⟩ := axis V
  have hs (n : Metric.sphere (0:Space) 1) :
      ‖transverse (n:Space) V‖ = ‖V‖ * Real.sqrt (1-(inner ℝ ω (n:Space))^2) := by
    have hn : ‖(n:Space)‖ = 1 := by simp
    have hh := transverse_unit_sq (n:Space) V hn
    have hd : inner ℝ (n:Space) V = ‖V‖*inner ℝ ω (n:Space) := by
      calc
        _ = inner ℝ (n:Space) (‖V‖ • ω) := congrArg (fun w => inner ℝ (n:Space) w) he
        _ = _ := by rw [real_inner_smul_right,real_inner_comm]
    rw [hd] at hh
    rw [← Real.sqrt_sq (norm_nonneg (transverse (n:Space) V)),hh,
      show ‖V‖^2-(‖V‖*inner ℝ ω (n:Space))^2 =
        ‖V‖^2*(1-(inner ℝ ω (n:Space))^2) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  calc
    _ = (∫⁻ n : Metric.sphere (0:Space) 1,
        HFM.Static.nn (lat P ‖V‖ (HFM.Static.dot ω (n:Space))) ∂(volume : Measure Space).toSphere) := by
      apply lintegral_congr
      intro n
      simp only [beta,lat,HFM.Static.nn,HFM.Static.dot,hs n]
    _ = _ := by
      rw [HFM.Static.v3_latitude_eq ω hω _ (lat_cont P ‖V‖ hP (norm_nonneg _)).measurable]
      unfold HFM.Static.nn
      rw [lat_to_arc P _ hP (norm_nonneg V), ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*π),
        ← mul_assoc]
      rfl

/-- The precise rational kernel, polar integral, first constant 2π²,
and bound in terms of the initial speed, all in (6.18). -/
theorem eq_6_18 (P : ℝ) (V v₀ : Space) (hP : 0 < P) (hi : ‖V-v₀‖ ≤ P) :
    let I := ∫⁻ n : Metric.sphere (0:Space) 1, ENNReal.ofReal (beta P V n)
      ∂(volume : Measure Space).toSphere
    I = ENNReal.ofReal (2*π*P^2 * ∫ θ in (0:ℝ)..π, Real.sin θ/(P+‖V‖*Real.sin θ)) ∧
    I ≤ ENNReal.ofReal (2*π^2*P^2/(P+‖V‖)) ∧
    ENNReal.ofReal (2*π^2*P^2/(P+‖V‖)) ≤ ENNReal.ofReal (4*π^2*P^2/(P+‖v₀‖)) ∧
    I < ⊤ := by
  intro I
  have hx := latitude_formula P V hP
  refine ⟨hx,?_,?_,lt_of_eq_of_lt hx ENNReal.ofReal_lt_top⟩
  · rw [show I = _ from hx]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_left (arc_bound P ‖V‖ hP (norm_nonneg _)).2
      (show 0 ≤ 2*π*P^2 by positivity)).trans_eq ?_
    ring
  · apply ENNReal.ofReal_le_ofReal
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hh : P+‖v₀‖ ≤ 2*(P+‖V‖) := by
      have h := norm_le_norm_sub_add v₀ V
      rw [norm_sub_rev] at h
      linarith [norm_nonneg V]
    exact (mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*π^2*P^2 by positivity)).trans_eq (by ring)

#print axioms eq_6_18
end ArXivV3.Details

namespace ArXivV3.Details
open HFM.Evolution.Remaining.First62ForAssembly
/-! The favorable sign in (6.15), p. 45. Adapted from the unit-vector
monotonicity and double-integral symmetry arguments of HFM.Framework.Estimates.
Here the vector is the gradient of the actual distance. -/

private theorem unit_norm_le (x : Space) : ‖unit x‖ ≤ 1 := by
  by_cases hx : x = 0
  · subst x; simp [unit,HFM.Static.unit]
  · simp [unit,HFM.Static.unit,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private theorem inner_self_unit (x : Space) : inner ℝ x (unit x) = ‖x‖ := by
  by_cases hx : x = 0
  · subst x; simp
  · simp only [unit,HFM.Static.unit,inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr hx]

private theorem unit_monotone (x y : Space) :
    0 ≤ inner ℝ (x-y) (unit x-unit y) := by
  have hxy : inner ℝ x (unit y) ≤ ‖x‖ :=
    (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (unit_norm_le y))
  have hyx : inner ℝ y (unit x) ≤ ‖y‖ :=
    (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (unit_norm_le x))
  rw [inner_sub_left,inner_sub_right,inner_sub_right,inner_self_unit,inner_self_unit]
  linarith

private theorem signed_pair (X y z : Space) :
    inner ℝ (coulomb (y-z)) (unit (X-y) - unit (X-z)) ≤ 0 := by
  have h := unit_monotone (X-y) (X-z)
  have heq : (X-y)-(X-z) = -(y-z) := by abel
  rw [heq,inner_neg_left] at h
  unfold coulomb
  simp only [inner_smul_left, RCLike.conj_to_real]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)) (by linarith)

private theorem reversed_sign (ρ : Space → ℝ)
    (hρ : Measurable ρ) (hiρ : Integrable ρ) (hρ0 : ∀ x, 0 ≤ ρ x)
    (D : ℝ) (hD : 0 ≤ D) (hbd : ∀ x, ρ x ≤ D) (X : Space) :
    Integrable (fun y : Space => ρ y * inner ℝ (∫ z : Space, ρ z • coulomb (y-z))
      (unit (X-y))) ∧
    (∫ y : Space, ρ y * inner ℝ (∫ z : Space, ρ z • coulomb (y-z)) (unit (X-y))) ≤ 0 := by
  let U : Space → Space := fun y => unit (X-y)
  have hU : ∀ y, ‖U y‖ ≤ 1 := fun _ => unit_norm_le _
  have hUi : Measurable U := by dsimp [U,unit,HFM.Static.unit]; fun_prop
  let K : Space → Space → ℝ := fun y z => ρ y*ρ z*inner ℝ (coulomb (y-z)) (U y)
  have hm : Measurable (Function.uncurry K) := by
    dsimp [K,coulomb]
    fun_prop
  have hpair := bounded_density_coulomb_pair_integrable ρ hρ hiρ hρ0 D hD hbd
  have hK : Integrable (Function.uncurry K) (volume.prod volume) := by
    apply hpair.mono' hm.aestronglyMeasurable
    filter_upwards [] with q
    dsimp [Function.uncurry,K]
    rw [abs_mul,abs_of_nonneg (mul_nonneg (hρ0 q.1) (hρ0 q.2))]
    have hb : ‖inner ℝ (coulomb (q.1-q.2)) (U q.1)‖ ≤ (‖q.1-q.2‖^2)⁻¹ := by
      calc
        _ ≤ ‖coulomb (q.1-q.2)‖*‖U q.1‖ := norm_inner_le_norm _ _
        _ ≤ ‖coulomb (q.1-q.2)‖ := mul_le_of_le_one_right (norm_nonneg _) (hU _)
        _ = _ := F03Kernel.norm_coulomb _
    exact mul_le_mul_of_nonneg_left hb (mul_nonneg (hρ0 _) (hρ0 _))
  have hsign : ∀ y z, K y z+K z y ≤ 0 := by
    intro y z
    have hod : coulomb (z-y) = -coulomb (y-z) := by
      have hz : z-y = -(y-z) := by abel
      unfold coulomb
      rw [hz,norm_neg,smul_neg]
    have hp := signed_pair X y z
    change inner ℝ (coulomb (y-z)) (U y-U z) ≤ 0 at hp
    rw [inner_sub_right] at hp
    dsimp [K]
    rw [hod,inner_neg_left]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hρ0 y) (hρ0 z)) hp]
  have hint := antisymmetric_pair_integral_nonpos K hK hsign
  have hvec : Integrable (fun q : Space × Space => (ρ q.1*ρ q.2) • coulomb (q.1-q.2))
      (volume.prod volume) := by
    apply hpair.mono' (by apply Measurable.aestronglyMeasurable; dsimp [coulomb]; fun_prop)
    filter_upwards [] with q
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hρ0 _) (hρ0 _)),F03Kernel.norm_coulomb]
  have hae : ∀ᵐ y : Space, (∫ z : Space, K y z) =
      ρ y * inner ℝ (∫ z : Space, ρ z • coulomb (y-z)) (U y) := by
    filter_upwards [hvec.prod_right_ae] with y hy
    change Integrable (fun z => (ρ y*ρ z) • coulomb (y-z)) at hy
    by_cases hy0 : ρ y = 0
    · simp [K,hy0]
    have hyi : Integrable (fun z => ρ z • coulomb (y-z)) := by
      apply (hy.smul (ρ y)⁻¹).congr
      exact Eventually.of_forall (fun z => by
        change (ρ y)⁻¹ • ((ρ y*ρ z) • coulomb (y-z)) = ρ z • coulomb (y-z)
        simp [smul_smul,hy0])
    dsimp [K]
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    congr 1
    calc
      (∫ z : Space, ρ z * inner ℝ (coulomb (y-z)) (U y)) =
          ∫ z : Space, inner ℝ (U y) (ρ z • coulomb (y-z)) := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun z => by
          change ρ z * inner ℝ (coulomb (y-z)) (U y) = inner ℝ (U y) (ρ z • coulomb (y-z))
          rw [inner_smul_right (U y) (coulomb (y-z)), real_inner_comm (U y) (coulomb (y-z))])
      _ = inner ℝ (U y) (∫ z : Space, ρ z • coulomb (y-z)) :=
        (innerSL ℝ (U y)).integral_comp_comm hyi
      _ = _ := real_inner_comm _ _
  rw [integral_congr_ae hae] at hint
  exact ⟨hK.integral_prod_left.congr hae,hint⟩

/-- Formula (6.15) for any nonnegative bounded, integrable, measurable
density. The field is the repulsive field of the same population. -/
theorem eq_6_15 (ρ : Space → ℝ)
    (hρ : Measurable ρ) (hiρ : Integrable ρ) (hρ0 : ∀ x, 0 ≤ ρ x)
    (D : ℝ) (hD : 0 ≤ D) (hbd : ∀ x, ρ x ≤ D) (X : Space) :
    Integrable (fun y : Space => ρ y * inner ℝ (unit (y-X)) (∫ z : Space, ρ z • coulomb (y-z))) ∧
    0 ≤ ∫ y : Space, ρ y * inner ℝ (unit (y-X)) (∫ z : Space, ρ z • coulomb (y-z)) := by
  have hh := reversed_sign ρ hρ hiρ hρ0 D hD hbd X
  have he : (fun y => ρ y * inner ℝ (unit (y-X)) (∫ z : Space, ρ z • coulomb (y-z))) =
      fun y => -(ρ y * inner ℝ (∫ z : Space, ρ z • coulomb (y-z)) (unit (X-y))) := by
    funext y
    have hodd : unit (y-X) = - unit (X-y) := by
      rw [show y-X = -(X-y) by abel]
      simp only [unit,HFM.Static.unit,norm_neg,smul_neg]
    rw [hodd,inner_neg_left,real_inner_comm,mul_neg]
  rw [he,integral_neg]
  exact ⟨hh.1.neg,neg_nonneg.mpr hh.2⟩

#print axioms eq_6_15
end ArXivV3.Details

namespace ArXivV3.Details.Mass
open HFM.Evolution.Remaining.First62ForAssembly
variable {T : ℝ} {f₀ : Phase → ℝ} {f g : Distribution} {F M C P R a b : ℝ}
    {Z : Characteristics .nonrelativistic T f₀ f} {z : Phase}

structure Window (Z : Characteristics .nonrelativistic T f₀ f)
    (g : Distribution) (z : Phase) (F M C P R a b : ℝ) : Prop where
  hF : 0 ≤ F
  hP : 0 ≤ P
  hR : P ≤ R
  hC : 0 ≤ C
  time : ∀ t ∈ Ioo a b, t ∈ Ioo 0 T
  E : ∀ t ∈ Ioo a b, Continuous (electricField f t)
  field : ∀ t ∈ Ioo a b, ∀ x, ‖electricField f t x‖ ≤ C
  slice : ∀ t ∈ Ioo a b, Slice (g t) F M P
  target : ∀ t ∈ Ioo a b, ‖(Z.flow t z).2‖ ≤ R
  transport : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, ∀ y,
    g s (Z.flow s ((Z.flow t).symm y)) = g t y

def moving (Z : Characteristics .nonrelativistic T f₀ f) (g : Distribution)
    (z : Phase) (t s : ℝ) (y : Phase) :=
  let u := Z.flow s ((Z.flow t).symm y)
  g t y * inner ℝ ((Z.flow s z).2-u.2) (unit ((Z.flow s z).1-u.1))

def Dfull (g f : Distribution) (t : ℝ) (X V : Space) (y : Phase) :=
  traceD g t X V y + g t y * force f t X y.1

def majorant (g : Distribution) (t : ℝ) (X : Space) (R C : ℝ) (y : Phase) :=
  2*C*g t y + (2*(3*R)^2)*(g t y * ‖X-y.1‖⁻¹)

theorem act_ae {t : ℝ} (h : Integrable (g t)) (X V : Space) :
    AEMeasurable (act g t X V) volume := by
  have hm : Measurable (fun y : Phase => inner ℝ (V-y.2) (unit (X-y.1))) := by
    unfold unit Static.unit
    fun_prop
  exact h.aemeasurable.mul hm.aemeasurable

theorem full_meas {t : ℝ} (h : Integrable (g t)) (X V : Space)
    (hE : Continuous (electricField f t)) : AEStronglyMeasurable (Dfull g f t X V) volume := by
  have hm : Measurable (fun y : Phase => force f t X y.1) := by
    unfold force unit Static.unit
    exact Measurable.inner (by fun_prop) ((hE.measurable.comp measurable_fst).sub measurable_const)
  have hp : Measurable (fun y : Phase => transverse (X-y.1) (V-y.2)) := by
    unfold transverse
    apply Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) measurable_const
    fun_prop
  exact (((h.aemeasurable.mul ((hp.norm.pow_const 2).aemeasurable)).div
    (show Measurable (fun y : Phase => ‖X-y.1‖) by fun_prop).aemeasurable).add
    (h.aemeasurable.mul hm.aemeasurable)).aestronglyMeasurable

theorem force_int {t : ℝ} (H : Slice (g t) F M P) (X : Space)
    (hE : Continuous (electricField f t)) (hB : ∀ x, ‖electricField f t x‖ ≤ C) :
    Integrable (fun y : Phase => g t y * force f t X y.1) := by
  have hm : Measurable (fun y : Phase => force f t X y.1) := by
    unfold force unit Static.unit
    exact Measurable.inner (by fun_prop) ((hE.measurable.comp measurable_fst).sub measurable_const)
  apply (H.int.mul_const (C+C)).mono' (H.int.aestronglyMeasurable.mul hm.aestronglyMeasurable)
  filter_upwards [] with y
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg (H.nonneg y),force_eq]
  apply mul_le_mul_of_nonneg_left _ (H.nonneg y)
  apply (abs_real_inner_le_norm _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) (direction_le _)).trans
  exact (norm_sub_le _ _).trans (add_le_add (hB _) (hB _))

theorem secant {u v x y : Space} {d : ℝ} (hy : y ≠ 0) (hv : ‖v‖ ≤ 3*R)
    (hw : ‖u-v‖ ≤ 2*C*d) (hr : ‖x-y‖ ≤ 3*R*d) :
    |inner ℝ u (unit x)-inner ℝ v (unit y)| ≤
    (2*C + 2*(3*R)^2*‖y‖⁻¹)*d := by
  have he : inner ℝ u (unit x)-inner ℝ v (unit y) =
      inner ℝ (u-v) (unit x) + inner ℝ v (unit x-unit y) := by
    rw [inner_sub_left,inner_sub_right]; ring
  rw [he]
  apply (abs_add_le _ _).trans
  have h1 := (abs_real_inner_le_norm (u-v) (unit x)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (direction_le _)).trans hw)
  have h2 := (abs_real_inner_le_norm v (unit x-unit y)).trans
    (mul_le_mul hv ((unit_difference x y hy).trans (mul_le_mul_of_nonneg_left hr (by positivity)))
      (norm_nonneg _) ((norm_nonneg v).trans hv))
  exact (add_le_add h1 h2).trans_eq (by rw [div_eq_mul_inv]; ring)

variable (H : Window Z g z F M C P R a b)
include H

theorem interior {r : ℝ} (hr : r ∈ Ioo a b) : r ∈ times T :=
  ⟨(H.time r hr).1.le,(H.time r hr).2⟩

theorem relative {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (l : Phase)
    (hl : ∀ r ∈ Ioo a b, ‖(Z.flow r l).2‖ ≤ 2*P) :
    ‖((Z.flow s z).1-(Z.flow s l).1)-((Z.flow t z).1-(Z.flow t l).1)‖ ≤ 3*R*‖s-t‖ ∧
    ‖((Z.flow s z).2-(Z.flow s l).2)-((Z.flow t z).2-(Z.flow t l).2)‖ ≤ 2*C*‖s-t‖ := by
  have hpos (r : ℝ) (hr : r ∈ Ioo a b) :
      HasDerivWithinAt (fun q => (Z.flow q z).1-(Z.flow q l).1)
      ((Z.flow r z).2-(Z.flow r l).2) (Ioo a b) r :=
    (((Z.position r (interior H hr) z).sub (Z.position r (interior H hr) l)).hasDerivAt
      (Ici_mem_nhds (H.time r hr).1)).hasDerivWithinAt
  have hmom (r : ℝ) (hr : r ∈ Ioo a b) :=
    (((Z.momentum r (interior H hr) z).sub (Z.momentum r (interior H hr) l)).hasDerivAt
      (Ici_mem_nhds (H.time r hr).1)).hasDerivWithinAt (s := Ioo a b)
  constructor
  · apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hpos _ (convex_Ioo a b) ht hs
    intro r hr
    apply (norm_sub_le _ _).trans
    linarith [H.target r hr,hl r hr,H.hR]
  · apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hmom _ (convex_Ioo a b) ht hs
    intro r hr
    apply (norm_sub_le _ _).trans
    rw [two_mul]
    exact add_le_add (H.field r hr _) (H.field r hr _)

theorem secant_bound {t : ℝ} (ht : t ∈ Ioo a b) (y : Phase) (hy : y.1 ≠ (Z.flow t z).1)
    (s : ℝ) (hs : s ∈ Ioo a b) :
    ‖moving Z g z t s y - moving Z g z t t y‖ ≤
      majorant g t (Z.flow t z).1 R C y * ‖s-t‖ := by
  have hg := (H.slice t ht).nonneg y
  simp only [moving,MeasurableEquiv.apply_symm_apply,← mul_sub,
    Real.norm_eq_abs,abs_mul,abs_of_nonneg hg,majorant]
  by_cases hz : g t y = 0
  · simp [hz]
  let l := (Z.flow t).symm y
  have hl (r : ℝ) (hr : r ∈ Ioo a b) : ‖(Z.flow r l).2‖ ≤ 2*P :=
    (H.slice r hr).supported _ (by rw [show g r (Z.flow r l) = g t y from H.transport r hr t ht y]; exact hz)
  obtain ⟨h1,h2⟩ := relative H hs ht l hl
  simp only [l,MeasurableEquiv.apply_symm_apply] at h1 h2
  have hv : ‖(Z.flow t z).2-y.2‖ ≤ 3*R := by
    apply (norm_sub_le _ _).trans
    linarith [H.target t ht,(H.slice t ht).supported y hz,H.hR]
  have h := secant (sub_ne_zero.mpr (Ne.symm hy)) hv h2 h1
  rw [Real.norm_eq_abs] at h
  exact (mul_le_mul_of_nonneg_left h hg).trans_eq (by ring)

theorem derivative {t : ℝ} (ht : t ∈ Ioo a b) (y : Phase) (hy : y.1 ≠ (Z.flow t z).1) :
    HasDerivAt (fun s => moving Z g z t s y)
      (Dfull g f t (Z.flow t z).1 (Z.flow t z).2 y) t := by
  let l := (Z.flow t).symm y
  let u := fun s => (Z.flow s z).2-(Z.flow s l).2
  let x := fun s => (Z.flow s z).1-(Z.flow s l).1
  have h1 : HasDerivAt x (u t) t :=
    ((Z.position t (interior H ht) z).sub (Z.position t (interior H ht) l)).hasDerivAt
      (Ici_mem_nhds (H.time t ht).1)
  have h2 : HasDerivAt u (electricField f t (Z.flow t z).1 - electricField f t (Z.flow t l).1) t :=
    ((Z.momentum t (interior H ht) z).sub (Z.momentum t (interior H ht) l)).hasDerivAt
      (Ici_mem_nhds (H.time t ht).1)
  have h3 : x t ≠ 0 := by
    simp only [x,l,MeasurableEquiv.apply_symm_apply]
    exact sub_ne_zero.mpr (Ne.symm hy)
  have hd := (particle h1 h2 h3).const_mul (g t y)
  simp only [u,x,l,MeasurableEquiv.apply_symm_apply,mul_add,← mul_div_assoc] at hd
  rw [Dfull,traceD,force_eq]
  exact hd
end ArXivV3.Details.Mass

namespace ArXivV3.Details.Mass
open HFM.Evolution.Remaining.First62ForAssembly
variable {T : ℝ} {f₀ : Phase → ℝ} {f g : Distribution} {F M C P R a b : ℝ}
    {Z : Characteristics .nonrelativistic T f₀ f} {z : Phase}

def actionTrace (Z : Characteristics .nonrelativistic T f₀ f) (g : Distribution)
    (z : Phase) (t : ℝ) := massAction g t (Z.flow t z).1 (Z.flow t z).2

/-- Includes absolute convergence of the integrals on the right of (6.14). -/
def MassLaw (Z : Characteristics .nonrelativistic T f₀ f) (g : Distribution)
    (z : Phase) (t : ℝ) : Prop :=
  let X := (Z.flow t z).1
  let V := (Z.flow t z).2
  let D := massTransverse g t X V
  D < ⊤ ∧ Integrable (fun y => density g t y * force f t X y) ∧
    HasDerivAt (actionTrace Z g z)
      (D.toReal + ∫ y, density g t y * force f t X y) t

variable (H : Window Z g z F M C P R a b)
include H

theorem move_eq {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    moving Z g z t s =
    act g s (Z.flow s z).1 (Z.flow s z).2 ∘ Z.flow s ∘ (Z.flow t).symm := by
  funext y
  simp only [moving,Function.comp_apply,act,H.transport s hs t ht y]

theorem move_integral {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    (∫ y, moving Z g z t s y) = actionTrace Z g z s := by
  rw [move_eq H hs ht]
  have hm := (Z.preserve t (interior H ht)).symm (Z.flow t)
  exact (hm.integral_comp' (act g s (Z.flow s z).1 (Z.flow s z).2 ∘ Z.flow s)).trans
    ((Z.preserve s (interior H hs)).integral_comp' _)

theorem move_deriv {t : ℝ} (ht : t ∈ Ioo a b) :
    Integrable (Dfull g f t (Z.flow t z).1 (Z.flow t z).2) ∧
    HasDerivAt (actionTrace Z g z)
      (∫ y, Dfull g f t (Z.flow t z).1 (Z.flow t z).2 y) t := by
  let X := (Z.flow t z).1
  let V := (Z.flow t z).2
  have hm (s : ℝ) (hs : s ∈ Ioo a b) :
      AEStronglyMeasurable (moving Z g z t s) volume := by
    rw [move_eq H hs ht]
    exact ((act_ae (H.slice s hs).int _ _).comp_quasiMeasurePreserving
      ((Z.preserve s (interior H hs)).comp
        ((Z.preserve t (interior H ht)).symm (Z.flow t))).quasiMeasurePreserving).aestronglyMeasurable
  have hi : Integrable (moving Z g z t t) := by
    have heq : moving Z g z t t = act g t X V := by
      funext y; simp only [moving,act,X,V,MeasurableEquiv.apply_symm_apply]
    rw [heq]
    exact (action_bound (H.slice t ht) (H.target t ht) H.hR _).1
  have hae : ∀ᵐ y : Phase, y.1 ≠ (Z.flow t z).1 :=
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Space))
      (ν := (volume : Measure Space))).ae (Measure.ae_ne _ _)
  have hb : Integrable (majorant g t X R C) :=
    ((H.slice t ht).int.const_mul (2*C)).add
      ((inverse_int (H.slice t ht) X H.hF).const_mul (2*(3*R)^2))
  have hj := Ioo_mem_nhds ht.1 ht.2
  obtain ⟨h1,h2⟩ := ArXivV3.Action.anchored_integral (moving Z g z t)
    (Dfull g f t X V) _ _ t hj hm hi (full_meas (H.slice t ht).int X V (H.E t ht))
    (hae.mono fun y hy => secant_bound H ht y hy) hb
    (hae.mono fun y hy => derivative H ht y hy)
  exact ⟨h1,h2.congr_of_eventuallyEq (Filter.mem_of_superset hj fun s hs => (move_integral H hs ht).symm)⟩

theorem interior_mass_law {t : ℝ} (ht : t ∈ Ioo a b) : MassLaw Z g z t := by
  let X := (Z.flow t z).1
  let V := (Z.flow t z).2
  let k := fun y : Phase => g t y * force f t X y.1
  obtain ⟨hi,hd⟩ := move_deriv H ht
  have hk : Integrable k := force_int (H.slice t ht) X (H.E t ht) (H.field t ht)
  have htr : Integrable (traceD g t X V) := by
    convert hi.sub hk using 1
    funext y; simp only [Dfull,k,X,V,Pi.sub_apply,add_sub_cancel_right]
  have hn : 0 ≤ᵐ[volume] traceD g t X V := by
    apply Eventually.of_forall
    intro y
    change 0 ≤ g t y * ‖transverse (X-y.1) (V-y.2)‖^2 / ‖X-y.1‖
    have := (H.slice t ht).nonneg y
    positivity
  have hf' : massTransverse g t X V < ⊤ :=
    (hasFiniteIntegral_iff_ofReal hn).mp htr.hasFiniteIntegral
  have hdens : Integrable (fun y => density g t y * force f t X y) := by
    have hu := (show Integrable k (volume.prod volume) from hk).integral_prod_left
    convert hu using 1
    funext x
    change density g t x * force f t X x = ∫ p : Space, g t (x,p) * force f t X x
    rw [integral_mul_const]; rfl
  refine ⟨hf',hdens,?_⟩
  have hd' : (∫ y, Dfull g f t X V y) = (massTransverse g t X V).toReal +
      ∫ y, density g t y * force f t X y := by
    change (∫ y, traceD g t X V y + k y) = _
    rw [integral_add htr hk,integral_eq_lintegral_of_nonneg_ae hn htr.aestronglyMeasurable,
      ← density_test_integral _ _ _ hk]
    rfl
  rw [← hd']
  exact hd
#print axioms interior_mass_law
end ArXivV3.Details.Mass

namespace ArXivV3.Details
open HFM.Revised.Numbered ArXivV3.Scope Mass
variable {T : ℝ} {f₀ : Phase → ℝ} {f : Distribution} {b C₀ F M B₀ : ℝ}

theorem low_slice (Z : ClosedFlow T f₀ f) (h₀ : Datum f₀)
    (hF : 0 ≤ F) (hM : 0 ≤ M) (A : Active67 Z b C₀ F M B₀) (P t : ℝ)
    (hP : 0 ≤ P) (ht : t ∈ Icc 0 T) (hQ : momentumIncrement Z.toOpen t ≤ ENNReal.ofReal P) :
    Slice (low Z A.labels P t) F M P := by
  let L := A.labels ∩ {q : Phase | ‖q.2‖ ≤ P}
  let u := low Z A.labels P t
  have hm : NullMeasurableSet L volume := A.measurable.inter
    (isClosed_le continuous_snd.norm continuous_const).measurableSet.nullMeasurableSet
  have ha : AEMeasurable u volume :=
    (h₀.1.continuous.measurable.aemeasurable.indicator₀ hm).comp_quasiMeasurePreserving
      ((Z.preserve t ht).symm (Z.toOpen.flow t)).quasiMeasurePreserving
  have hn (y : Phase) : 0 ≤ u y := indicator_nonneg (fun x _ => h₀.2 x) _
  have hp (q : Phase) : f₀ q ≤ F :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using pointwise_norm hF h₀.1.continuous A.initial_bound q)
  have hmass : (∫⁻ y, ENNReal.ofReal (u y)) ≤ ENNReal.ofReal M := by
    rw [← (Z.preserve t ht).lintegral_comp_emb (Z.toOpen.flow t).measurableEmbedding]
    apply le_trans _ A.mass_bound
    apply lintegral_mono
    intro y
    simp only [u,low,population,MeasurableEquiv.symm_apply_apply]
    apply ENNReal.ofReal_le_ofReal
    by_cases h : y ∈ L
    · rw [indicator_of_mem h,indicator_of_mem h.1]
    rw [indicator_of_notMem h]
    exact indicator_nonneg (fun x _ => h₀.2 x) _
  have hi : Integrable u := ⟨ha.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hn)).mpr
      (hmass.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hn,?_,?_,hi,?_⟩
  · intro y
    let q := (Z.toOpen.flow t).symm y
    change L.indicator f₀ q ≤ F
    by_cases h : q ∈ L
    · rw [indicator_of_mem h]; exact hp _
    rw [indicator_of_notMem h]; exact hF
  · intro y hy
    let q := (Z.toOpen.flow t).symm y
    have h : q ∈ L := by
      by_contra h
      apply hy
      exact indicator_of_notMem h f₀
    have hq : ‖q.2‖ ≤ P := h.2
    have h1 := Terminal.target_momentum_increment_bound Z P t hP ht hQ q
    have h2 := norm_le_norm_sub_add (Z.toOpen.flow t q).2 q.2
    rw [(Z.toOpen.flow t).apply_symm_apply y] at h1 h2
    linarith
  · change (∫ y, u y) ≤ M
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hi.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass).trans_eq (ENNReal.toReal_ofReal hM)

theorem velocity_bound (Z : ClosedFlow T f₀ f) (P t : ℝ)
    (hP : 0 ≤ P) (ht : t ∈ Icc 0 T) (hQ : momentumIncrement Z.toOpen t ≤ ENNReal.ofReal P)
    (z : Phase) : ‖(Z.toOpen.flow t z).2‖ ≤ P+‖z.2‖ :=
  (norm_le_norm_sub_add _ z.2).trans
    (add_le_add_left (Terminal.target_momentum_increment_bound Z P t hP ht hQ z) _)

/-- Equation (6.14) for exactly the transported low population. Includes the
3RM bound at every included endpoint and the derivative at every interior
time. The null-measurable set of active labels can be used directly. -/
theorem eq_6_14 (h₀ : Datum f₀) (hf : Bounds T f)
    (Z : ClosedFlow T f₀ f) (hF : 0 ≤ F) (hM : 0 ≤ M) (A : Active67 Z b C₀ F M B₀)
    (P : ℝ) (hP : 2 ≤ P) (s t : ℝ) (hs : 0 ≤ s) (ht : t ≤ T)
    (I : Set ℝ) (hi : Ioo s t ⊆ I) (hI : I ⊆ Icc s t)
    (hQ : ∀ τ ∈ I, momentumIncrement Z.toOpen τ ≤ ENNReal.ofReal P) (z : Phase) :
    let R := P+‖z.2‖
    let g := low Z A.labels P
    (∀ τ ∈ I, Integrable (act g τ (Z.toOpen.flow τ z).1 (Z.toOpen.flow τ z).2) ∧
      |actionTrace Z.toOpen g z τ| ≤ 3*R*M) ∧
    (∀ τ ∈ Ioo s t, MassLaw Z.toOpen g z τ) ∧
    (∀ᵐ τ ∂volume.restrict I, MassLaw Z.toOpen g z τ) := by
  intro R g
  have hp : 0 ≤ P := by linarith
  have hr : P ≤ R := le_add_of_nonneg_right (norm_nonneg _)
  have htime (τ : ℝ) (h : τ ∈ I) : τ ∈ Icc 0 T :=
    ⟨hs.trans (hI h).1,(hI h).2.trans ht⟩
  have hsl (τ : ℝ) (h : τ ∈ I) : Slice (g τ) F M P :=
    low_slice Z h₀ hF hM A P τ hp (htime τ h) (hQ τ h)
  have hv (τ : ℝ) (h : τ ∈ I) : ‖(Z.toOpen.flow τ z).2‖ ≤ R :=
    velocity_bound Z P τ hp (htime τ h) (hQ τ h) z
  have hd (τ : ℝ) (h : τ ∈ Ioo s t) : MassLaw Z.toOpen g z τ := by
    obtain ⟨C,hC⟩ := hf.field_bounded
    have hC0 := (norm_nonneg _).trans (hC τ (htime τ (hi h)) 0).1
    have H : Window Z.toOpen g z F M C P R s t := by
      refine ⟨hF,hp,hr,hC0,fun r h => ⟨hs.trans_lt h.1,h.2.trans_le ht⟩,
        fun r h => field_at_time hf r (htime r (hi h)),
        fun r h x => (hC r (htime r (hi h)) x).1,fun r h => hsl r (hi h),
        fun r h => hv r (hi h),?_⟩
      intro v _ u _ y
      simp only [g,low,population,MeasurableEquiv.symm_apply_apply]
    exact interior_mass_law H h
  refine ⟨fun τ h => action_bound (hsl τ h) (hv τ h) hr _,hd,?_⟩
  apply ae_restrict_of_ae_restrict_of_subset hI
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) s,Measure.ae_ne volume t] with r hr hr' h
  exact hd r ⟨lt_of_le_of_ne h.1 (Ne.symm hr),lt_of_le_of_ne h.2 hr'⟩

#print axioms eq_6_14
end ArXivV3.Details

/-! ## Pages 8–10 and Theorem 1.1. Continuation, the maximal alternative and global existence. -/

namespace ArXivV3.Details.Regularization
open Mollified F04Flow
attribute [local instance] Measure.Subtype.measureSpace
open HFM.Revised Growth HFM.Evolution.CrossingScalar

/-- Uniform restart bounds on the whole half-open interval of page 10.
Equation (2.6) is used with the same constants up to the endpoint. -/
theorem uniform_restart (W : Exponents) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : Revised.InitialData W f₀) (hf : LocalClassicalOpen W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) (A : ℝ) (hA : 0 ≤ A)
    (hinc : ∀ S ∈ times T, energyIncrement Z S ≤ ENNReal.ofReal A) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ s ∈ times T, ∀ z, ‖fderiv ℝ (f s) z‖ ≤ G := by
  obtain ⟨B,hB,hb⟩ := h₀.2.2.1
  obtain ⟨D,hD,hd⟩ := h₀.2.2.2
  obtain ⟨_,_,M,_,_,hM,h⟩ := eq_2_6 W T B D A hf.positive_time.le hB hD hA
  refine ⟨D*M,by positivity,?_⟩
  intro s hs z
  have h1 := (h s ⟨hs.1,hs.2.le⟩ f₀ T f hs.2 h₀
    (fun z => (hb z).trans_eq (mul_assoc _ _ _)) hd hf Z (hinc s hs)).2.2 s ⟨hs.1,le_rfl⟩
  exact (h1.2.1 z).trans (mul_le_mul_of_nonneg_left h1.1.2 hD)

/-- Continuation by restarting the equation, with a common time justified
by both the value bound and the gradient bound. Adapted from
HFM.Revised.Extension. The initial local existence proof uses K * η. -/
theorem extend (W : Exponents)
    (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution) (h₀ : Revised.InitialData W f₀)
    (hf : LocalClassicalOpen W .relativistic f₀ T f)
    (Z : HFM.Evolution.Characteristics .relativistic T f₀ f)
    (A : ℝ) (hA : 0 ≤ A)
    (hinc : ∀ S ∈ HFM.Evolution.times T,
      HFM.Evolution.energyIncrement Z S ≤ ENNReal.ofReal A) :
    ∃ T' : ℝ, T < T' ∧ ∃ g : Distribution,
      LocalClassicalOpen W .relativistic f₀ T' g ∧
      ∀ t ∈ HFM.Evolution.times T, ∀ z, g t z = f t z := by
  obtain ⟨B,hB,hrestart⟩ := restart_value_bound_of_increment W f₀ T f h₀ hf Z A hA hinc
  obtain ⟨G,hG,hg⟩ := uniform_restart W f₀ T f h₀ hf Z A hA hinc
  obtain ⟨δ,hδ,hlocal⟩ := local_time W B G hB hG
  let a : ℝ := max 0 (T-δ/2)
  have ha : 0 ≤ a := le_max_left _ _
  have haT : a < T := max_lt hf.positive_time (by linarith)
  have hgap : T-a ≤ δ/2 := by dsimp [a]; linarith [le_max_right 0 (T-δ/2)]
  have ha2 : T < a+2*δ := by linarith
  have ht : a ∈ HFM.Evolution.times T := ⟨ha,haT⟩
  obtain ⟨hinit,hvalue⟩ := hrestart a ht
  obtain ⟨h,hh⟩ := hlocal (f a) hinit hvalue (hg a ht)
  have hshift := rel_time_shift W f₀ T a ha haT f hf
  have he := local_open_unique W .relativistic (f a) hinit (T-a) (2*δ) (fun t z => f (a+t) z) h hshift hh
  let c : ℝ := (a+T)/2
  have hac : a < c := by dsimp [c]; linarith
  have hcT : c < T := by dsimp [c]; linarith
  have hca : c < a+2*δ := hcT.trans ha2
  have hag : ∀ t, a ≤ t → t < min T (a+2*δ) → ∀ z, f t z = h (t-a) z := by
    intro t hta htm z
    have hrel : t-a ∈ Set.Ico 0 (min (T-a) (2*δ)) := by
      constructor
      · linarith
      · exact lt_min (by linarith [lt_of_lt_of_le htm (min_le_left _ _)])
          (by linarith [lt_of_lt_of_le htm (min_le_right _ _)])
    simpa only [add_sub_cancel] using he (t-a) hrel z
  refine ⟨a+2*δ,ha2,(fun t z => if t ≤ c then f t z else h (t-a) z),
    rel_paste_open W f₀ T a (2*δ) c f h hf hh ha hac hcT hca hag,?_⟩
  intro t htime z
  by_cases htc : t ≤ c
  · exact if_pos htc
  · dsimp only
    rw [if_neg htc]
    exact (hag t (by linarith [lt_of_not_ge htc])
      (lt_min htime.2 (htime.2.trans ha2)) z).symm

/-- The continuation criterion of Proposition 2.2. -/
theorem energy_blowup (W : Exponents) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : Revised.InitialData W f₀) (hf : LocalClassicalOpen W .relativistic f₀ T f)
    (hmax : Numbered.MaximalAt W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) :
    Tendsto (energyIncrement Z) (𝓝[<] T) (𝓝 ⊤) := by
  refine tendsto_order.mpr ⟨?_, fun b hb => (not_top_lt hb).elim⟩
  intro b hb
  have hu : ∃ t ∈ times T, b < energyIncrement Z t := by
    by_contra! h
    apply hmax
    exact extend W f₀ T f h₀ hf Z b.toReal ENNReal.toReal_nonneg
      (fun t ht => by rw [ENNReal.ofReal_toReal hb.ne]; exact h t ht)
  obtain ⟨t,ht,hb'⟩ := hu
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.2)] with r hr
  exact hb'.trans_le (Prop48Scratch.energyIncrement_mono_endpoint Z (le_of_lt hr))

/-- Maximal-lifespan alternative of Proposition 2.2. -/
theorem proposition_2_2 (W : Exponents) (f₀ : Phase → ℝ) (h₀ : Revised.InitialData W f₀) :
    (∃ f : Distribution, Revised.GlobalClassical W .relativistic f₀ f ∧
      ∀ T g, LocalClassicalOpen W .relativistic f₀ T g →
        ∀ t ∈ times T, ∀ z, g t z = f t z) ∨
    (∃ T f, LocalClassicalOpen W .relativistic f₀ T f ∧ Numbered.MaximalAt W .relativistic f₀ T f ∧
      (∀ U g, LocalClassicalOpen W .relativistic f₀ U g →
        ∀ t ∈ times U, ∀ z, g t z = f t z) ∧
      ∀ Z : Characteristics .relativistic T f₀ f,
        Tendsto (energyIncrement Z) (𝓝[<] T) (𝓝 ⊤)) := by
  obtain ⟨B,hB,hbound⟩ := h₀.2.2.1
  obtain ⟨D,hD,hd⟩ := h₀.2.2.2
  obtain ⟨δ,_,hlocal⟩ := local_time W B D hB hD
  have hne : (openLifespans W .relativistic f₀).Nonempty := ⟨2*δ,hlocal f₀ h₀ hbound hd⟩
  by_cases hb : BddAbove (openLifespans W .relativistic f₀)
  · right
    obtain ⟨f,hf,hu⟩ := finite_maximal_solution W .relativistic f₀ h₀ hne hb
      (local_open_unique W .relativistic f₀ h₀)
    have hm : Numbered.MaximalAt W .relativistic f₀ (sSup (openLifespans W .relativistic f₀)) f := by
      rintro ⟨U,hU,g,hg,_⟩
      exact hU.not_ge (le_csSup hb ⟨g,hg⟩)
    exact ⟨_,f,hf,hm,fun U g hg t ht z => (hu U ⟨g,hg⟩ g hg t ht z).symm,
      energy_blowup W f₀ _ f h₀ hf hm⟩
  · left
    obtain ⟨f,hf,_⟩ := global_of_open_solutions W .relativistic f₀ h₀
      (fun S _ => by
        obtain ⟨U,hU,hSU⟩ := not_bddAbove_iff.mp hb S
        exact ⟨U,hSU,hU⟩)
    exact ⟨f,hf,fun T g hg => same_open_unique W _ f₀ T f g (global_open_restrict hf T hg.positive_time) hg⟩

/-- Resolve the maximal alternative by Proposition 5.5. -/
theorem rvp_global (W : Exponents) (a : Phase → ℝ) (ha : Revised.InitialData W a) :
    ∃ f : Distribution, Revised.GlobalClassical W .relativistic a f ∧
      ∀ g : Distribution, Revised.GlobalClassical W .relativistic a g →
        ∀ t, 0 ≤ t → ∀ z, g t z = f t z := by
  rcases proposition_2_2 W a ha with ⟨f,hf,he⟩ | ⟨T,u,hu,_,_,hblow⟩
  · refine ⟨f,hf,?_⟩
    intro g hg t ht z
    exact he (t+1) g (global_open_restrict hg _ (by linarith)) t ⟨ht,by linarith⟩ z
  · obtain ⟨Z,_⟩ := OpenFlow.classical_characteristics W .relativistic a T u hu
    have h := V3Local.from_5_5 W a ha T u hu Z
    have hlt := (hblow Z).eventually (Ioi_mem_nhds h)
    have hpos : ∀ᶠ t in 𝓝[<] T, 0 < t :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu.positive_time)
    obtain ⟨t,ht,ht0,htT⟩ := (hlt.and (hpos.and self_mem_nhdsWithin)).exists
    exact ((not_lt_of_ge (le_iSup (fun s : times T => energyIncrement Z s) ⟨t,ht0.le,htT⟩)) ht).elim

/-- This uses the regularized relativistic construction and the sharp
nonrelativistic exterior estimate in the submission project. -/
theorem both : Revised.GlobalWellPosedness := by
  intro W d a ha
  cases d with
  | relativistic => exact rvp_global W a ha
  | nonrelativistic => exact V3Local.Submission.nr_global W a ha

#print axioms uniform_restart
#print axioms proposition_2_2
end ArXivV3.Details.Regularization

namespace ArXivV3.Paper

/-- Theorem 1.1, with the regularized local existence proof of pages 8–10. -/
theorem v3_mollified : BothSystems :=
  statement_iff.mpr ArXivV3.Details.Regularization.both

theorem v3_mollified_slabs : SlabTarget := slab_target_iff.mpr v3_mollified
theorem v3_mollified_manuscript : ManuscriptTarget := manuscript_target_iff.mpr v3_mollified

#print axioms v3_mollified
#print axioms v3_mollified_slabs
#print axioms v3_mollified_manuscript
end ArXivV3.Paper
