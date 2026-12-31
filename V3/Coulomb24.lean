import HFM.Revised.Coupling

/-!
# The three contributions to (2.4), arXiv:2611.01004v3, p. 7

Bound a spatial difference at a fixed center. Subtract the same translated
kernel on the unit ball at each center. Its integral is unchanged, and the
difference of the two indicator functions is supported in a thin annulus.
The argument retains the potential of |ρ| itself in the far field. Only
the coefficient of the Hölder term depends on β. A separate specialization
gives continuity at bounded measurable densities, as needed for (6.7).
-/
noncomputable section
open MeasureTheory Filter Set HFM HFM.Revised
open scoped ENNReal Topology
namespace ArXivV3.Coulomb
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

def powWeight (β ε : ℝ) (z : Space) :=
  (Icc 0 ε).indicator (fun r => r ^ (β-1)) ‖z‖ / ‖z‖^2

/-- Exact radial integral as in the proof of field_gradient_holder_epsilon_bound. -/
theorem pow_integral (β ε : ℝ) (hβ : 0 < β) (he : 0 < ε) :
    Integrable (powWeight β ε) ∧ (∫ z, powWeight β ε z) = 4 * Real.pi * (ε^β/β) := by
  let F : ℝ → ℝ := (Icc 0 ε).indicator (fun r => r ^ (β-1))
  have hi0 : IntervalIntegrable (fun r : ℝ => r ^ (β-1)) volume 0 ε :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hi : Integrable F := (integrable_indicator_iff measurableSet_Icc).2
    ((intervalIntegrable_iff_integrableOn_Icc_of_le he.le).mp hi0)
  refine ⟨radial_kernel_integrable F hi.integrableOn, ?_⟩
  unfold powWeight
  rw [radial_kernel_integral F, setIntegral_indicator measurableSet_Icc]
  have hs : Ici (0:ℝ) ∩ Icc 0 ε = Icc 0 ε := inter_eq_right.mpr (fun _ h => h.1)
  rw [hs,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le he.le,
    integral_rpow (Or.inl (by linarith))]
  simp [sub_add_cancel, Real.zero_rpow (ne_of_gt hβ)]

def cBall (c : ℝ) (z : Space) := if ‖z‖ ≤ 1 then c else 0
def localConst (c : ℝ) (z : Space) := cBall c z • coulomb z

theorem localConst_integrable (c : ℝ) : Integrable (localConst c) := by
  have hm : Measurable (localConst c) := by
    have hi : Measurable (cBall c) :=
      Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_const measurable_const
    exact hi.smul (by unfold coulomb; fun_prop)
  have hn : Integrable (nearWeight 1) := (coulomb_near_radial_integral 1 one_pos).1
  apply (hn.const_mul |c|).mono' hm.aestronglyMeasurable
  filter_upwards with z
  rw [localConst,norm_smul,Real.norm_eq_abs,F03Kernel.norm_coulomb]
  by_cases h : ‖z‖ ≤ 1
  · rw [cBall,if_pos h,nearWeight,indicator_of_mem (show ‖z‖ ∈ Icc (0:ℝ) 1 from
      ⟨norm_nonneg _,h⟩),one_div]
  rw [cBall,if_neg h,abs_zero,zero_mul]
  exact mul_nonneg (abs_nonneg _) (nearWeight_nonneg _ _)

private theorem near_eq {z : Space} {r : ℝ} (h : ‖z‖ ≤ r) :
    nearWeight r z = ‖coulomb z‖ := by
  rw [nearWeight,indicator_of_mem (show ‖z‖ ∈ Icc 0 r from ⟨norm_nonneg _,h⟩),
    one_div,F03Kernel.norm_coulomb]

private theorem near_zero {z : Space} {r : ℝ} (h : r < ‖z‖) :
    nearWeight r z = 0 := by
  rw [nearWeight,indicator_of_notMem (show ‖z‖ ∉ Icc 0 r from fun h' => h.not_ge h'.2),zero_div]

private theorem near_mono (z : Space) {r s : ℝ} (h : r ≤ s) :
    nearWeight r z ≤ nearWeight s z := by
  by_cases hh : ‖z‖ ≤ r
  · rw [near_eq hh,near_eq (hh.trans h)]
  rw [near_zero (not_le.mp hh)]; exact nearWeight_nonneg _ _

private theorem ring_term (z w : Space) (c d M : ℝ) (hd : 0 < d) (h : ‖w-z‖ ≤ d)
    (hc : |c| ≤ M) :
    ‖(cBall c z - cBall c w) • coulomb w‖ ≤ M * (nearWeight (1+d) w - nearWeight (1-d) w) := by
  have hm := (abs_nonneg _).trans hc
  have hh := abs_le.mp ((abs_norm_sub_norm_le w z).trans h)
  have hp := mul_nonneg hm (sub_nonneg.mpr (near_mono w (by linarith : 1-d ≤ 1+d)))
  by_cases hz : ‖z‖ ≤ 1 <;> by_cases hw : ‖w‖ ≤ 1
  · simpa only [cBall,if_pos hz,if_pos hw,sub_self,zero_smul,norm_zero] using hp
  · rw [cBall,cBall,if_pos hz,if_neg hw,sub_zero,norm_smul,Real.norm_eq_abs,
      near_eq (by linarith : ‖w‖ ≤ 1+d),near_zero (by linarith : 1-d < ‖w‖),sub_zero]
    exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  · rw [cBall,cBall,if_neg hz,if_pos hw,zero_sub,norm_smul,norm_neg,Real.norm_eq_abs,
      near_eq (by linarith : ‖w‖ ≤ 1+d),near_zero (by linarith : 1-d < ‖w‖),sub_zero]
    exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  · simpa only [cBall,if_neg hz,if_neg hw,sub_self,zero_smul,norm_zero] using hp

def upper (β ε H M d : ℝ) (a : ℝ) (z w : Space) : ℝ :=
  H*ε^β * (nearWeight (6*d) z + nearWeight (6*d) w) +
    64*d*H * powWeight β ε z + 128*d*M * middleWeight ε z +
    64*d * ‖a • coulomb z‖ + M * (nearWeight (1+d) w - nearWeight (1-d) w)

private theorem cancel (β ε H M d a c : ℝ) (z w : Space)
    (hd : 0 < d) (he : 0 < ε) (_he1 : ε ≤ 1) (_hβ : 0 < β) (hH : 0 ≤ H)
    (h : ‖w-z‖ ≤ d) (ha : |a| ≤ M) (hc : |c| ≤ M)
    (hn : ‖z‖ ≤ 4*d → |a-cBall c z| ≤ H * ε^β)
    (hi : 4*d < ‖z‖ → ‖z‖ ≤ ε → |a-cBall c z| ≤ H * ‖z‖^β) :
    ‖(a • coulomb w - localConst c w) - (a • coulomb z - localConst c z)‖ ≤
      upper β ε H M d a z w := by
  have hM := (abs_nonneg _).trans ha
  have hx : (a • coulomb w - localConst c w) - (a • coulomb z - localConst c z) =
      (a-cBall c z) • (coulomb w - coulomb z) + (cBall c z-cBall c w) • coulomb w := by
    simp only [localConst,sub_smul,smul_sub]; abel
  have hn0 := mul_nonneg (by positivity : 0 ≤ H*ε^β)
    (add_nonneg (nearWeight_nonneg (6*d) z) (nearWeight_nonneg (6*d) w))
  have hp : 0 ≤ powWeight β ε z := div_nonneg
    (indicator_nonneg (fun r hr => Real.rpow_nonneg hr.1 _) _) (sq_nonneg _)
  have hp0 := mul_nonneg (by positivity : 0 ≤ 64*d*H) hp
  have hm0 := mul_nonneg (by positivity : 0 ≤ 128*d*M) (middleWeight_nonneg ε he.le z)
  have hf0 := mul_nonneg (by positivity : 0 ≤ 64*d) (norm_nonneg (a • coulomb z))
  rw [hx,upper]
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ (ring_term z w c d M hd h hc)
  rw [norm_smul,Real.norm_eq_abs]
  by_cases hz : ‖z‖ ≤ 4*d
  · have hw : ‖w‖ ≤ 6*d := by linarith [norm_le_norm_sub_add w z]
    have hk : ‖coulomb w-coulomb z‖ ≤ nearWeight (6*d) z + nearWeight (6*d) w := by
      rw [near_eq (by linarith : ‖z‖ ≤ 6*d),near_eq hw,add_comm]; exact norm_sub_le _ _
    exact (mul_le_mul (hn hz) hk (norm_nonneg _) (by positivity)).trans
      (((le_add_of_nonneg_right hp0).trans (le_add_of_nonneg_right hm0)).trans
        (le_add_of_nonneg_right hf0))
  have hpos : 0 < ‖z‖ := by linarith
  have hfar := coulomb_far_difference z w d hd (not_le.mp hz) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hfar (abs_nonneg (a-cBall c z))
  by_cases hzε : ‖z‖ ≤ ε
  · refine hmul.trans ?_
    apply le_trans (mul_le_mul_of_nonneg_right (hi (not_le.mp hz) hzε) (by positivity))
    have hp' : H*‖z‖^β * (64*d*(‖z‖^3)⁻¹) = 64*d*H * powWeight β ε z := by
      rw [powWeight,indicator_of_mem (show ‖z‖ ∈ Icc 0 ε from ⟨hpos.le,hzε⟩),
        Real.rpow_sub_one hpos.ne']
      field_simp
    rw [hp']
    exact (((le_add_of_nonneg_left hn0).trans (le_add_of_nonneg_right hm0)).trans
      (le_add_of_nonneg_right hf0))
  by_cases hz1 : ‖z‖ ≤ 1
  · have hm : |a-cBall c z| ≤ 2*M := by
      rw [cBall,if_pos hz1]; linarith [abs_sub a c]
    refine hmul.trans ((mul_le_mul_of_nonneg_right hm (by positivity)).trans ?_)
    have heq : 2*M*(64*d*(‖z‖^3)⁻¹) = 128*d*M * middleWeight ε z := by
      rw [middleWeight,indicator_of_mem (show ‖z‖ ∈ Icc ε 1 from ⟨(not_le.mp hzε).le,hz1⟩)]
      field_simp
      ring
    rw [heq]
    exact (le_add_of_nonneg_left (add_nonneg hn0 hp0)).trans (le_add_of_nonneg_right hf0)
  have hpp : (‖z‖^3)⁻¹ ≤ (‖z‖^2)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).2 (by nlinarith [sq_nonneg ‖z‖])
  rw [cBall,if_neg hz1,sub_zero] at hmul ⊢
  apply hmul.trans
  apply le_trans _ (le_add_of_nonneg_left (add_nonneg (add_nonneg hn0 hp0) hm0))
  rw [norm_smul,Real.norm_eq_abs,F03Kernel.norm_coulomb,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpp (abs_nonneg _)) (by positivity)

abbrev HasValue (F : Space → ℝ) (s : ℝ) : Prop := Integrable F ∧ (∫ y, F y) = s

private theorem plus {F G : Space → ℝ} {a b : ℝ} (hf : HasValue F a) (hg : HasValue G b) :
    HasValue (fun y => F y + G y) (a+b) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1,hf.2,hg.2]⟩

private theorem minus {F G : Space → ℝ} {a b : ℝ} (hf : HasValue F a) (hg : HasValue G b) :
    HasValue (fun y => F y - G y) (a-b) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1,hf.2,hg.2]⟩

private theorem scale (c : ℝ) {F : Space → ℝ} {s : ℝ} (hf : HasValue F s) :
    HasValue (fun y => c * F y) (c*s) :=
  ⟨hf.1.const_mul c, by rw [integral_const_mul,hf.2]⟩

private theorem move (x : Space) {F : Space → ℝ} {s : ℝ} (hf : HasValue F s) :
    HasValue (fun y => F (x-y)) s :=
  ⟨hf.1.comp_sub_left x, by rw [integral_sub_left_eq_self F volume x,hf.2]⟩

def potential (ρ : Space → ℝ) (x : Space) := ∫ y, ‖ρ y • coulomb (x-y)‖

def coeff (β ε H M A : ℝ) :=
  (48*Real.pi + 256*Real.pi/β) * (H*ε^β) +
    (8*Real.pi + 512*Real.pi*|Real.log ε|) * M + 64*A

private theorem upper_integral {β ε d : ℝ} (H M : ℝ) (hβ : 0 < β)
    (he : 0 < ε) (he1 : ε ≤ 1) (hd : 0 < d) (hd' : d < 1)
    (ρ : Space → ℝ) (x w : Space) (hi : Integrable (fun y => ρ y • coulomb (x-y))) :
    HasValue (fun y => upper β ε H M d (ρ y) (x-y) (w-y))
      (coeff β ε H M (potential ρ x)*d) := by
  have hn (r : ℝ) (hr : 0 < r) : HasValue (nearWeight r) (4*Real.pi*r) :=
    coulomb_near_radial_integral r hr
  have hm : HasValue (middleWeight ε) (4*Real.pi*|Real.log ε|) :=
    coulomb_middle_radial_integral _ he he1
  have hp : HasValue (fun y => ‖ρ y • coulomb (x-y)‖) (potential ρ x) := ⟨hi.norm,rfl⟩
  have h1 := scale (H*ε^β) (plus (move x (hn (6*d) (by positivity))) (move w (hn (6*d) (by positivity))))
  have h2 := scale (64*d*H) (move x (pow_integral β ε hβ he))
  have h3 := scale (128*d*M) (move x hm)
  have h4 := scale (64*d) hp
  have h5 := scale M (minus (move w (hn (1+d) (by positivity))) (move w (hn (1-d) (by linarith))))
  have h := plus (plus (plus (plus h1 h2) h3) h4) h5
  refine ⟨h.1,h.2.trans ?_⟩
  unfold coeff
  ring

open HFM.F03Field

theorem field_difference {β ε H M d : ℝ} (hβ : 0 < β) (he : 0 < ε) (he1 : ε ≤ 1) (hH : 0 ≤ H)
    (hd : 0 < d) (hd' : d < 1) (ρ : Space → ℝ) (c : ℝ)
    (hρ : ∀ y, |ρ y| ≤ M) (hc : |c| ≤ M) (x w : Space) (hw : ‖w-x‖ ≤ d)
    (hi : ∀ a, Integrable (fun y => ρ y • coulomb (a-y)))
    (hn : ∀ y, ‖x-y‖ ≤ 4*d → |ρ y-cBall c (x-y)| ≤ H * ε^β)
    (hm : ∀ y, 4*d < ‖x-y‖ → ‖x-y‖ ≤ ε → |ρ y-cBall c (x-y)| ≤ H * ‖x-y‖^β) :
    ‖field ρ w - field ρ x‖ ≤ coeff β ε H M (potential ρ x)*d := by
  let F (a y : Space) := ρ y • coulomb (a-y) - localConst c (a-y)
  have hI (a : Space) : Integrable (F a) :=
    (hi a).sub ((localConst_integrable c).comp_sub_left a)
  have hE (a : Space) : (∫ y, F a y) = field ρ a - ∫ y, localConst c y := by
    unfold F field
    rw [integral_sub (hi a) ((localConst_integrable c).comp_sub_left a),
      integral_sub_left_eq_self (localConst c) volume a]
  have heq : field ρ w - field ρ x = ∫ y, F w y-F x y := by
    rw [integral_sub (hI w) (hI x),hE,hE]; abel
  rw [heq]
  have hu := upper_integral H M hβ he he1 hd hd' ρ x w (hi x)
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_ hu.2.le)
  apply integral_mono ((hI w).sub (hI x)).norm hu.1
  intro y
  exact cancel β ε H M d (ρ y) c (x-y) (w-y) hd he he1 hβ hH
    (by rwa [sub_sub_sub_cancel_right]) (hρ _) hc (hn y) (hm y)

theorem potential_nonneg (ρ : Space → ℝ) (x : Space) : 0 ≤ potential ρ x :=
  integral_nonneg (fun _ => norm_nonneg _)

/-- Explicit constants in (2.4). The differentiability premise is furnished
for the paper's class by the Hölder regularity theorem, as shown in Conventions. -/
theorem gradient_epsilon (ρ : Space → ℝ) (β H M : ℝ) (hβ : 0 < β)
    (hH : 0 ≤ H) (hρ : ∀ y, |ρ y| ≤ M)
    (hh : ∀ x y, |ρ x-ρ y| ≤ H * ‖x-y‖^β)
    (hi : ∀ x, Integrable (fun y => ρ y • coulomb (x-y)))
    (_hdiff : Differentiable ℝ (field ρ)) (ε : ℝ) (he : 0 < ε) (he1 : ε ≤ 1)
    (x : Space) :
    ‖fderiv ℝ (field ρ) x‖ ≤ (48*Real.pi + 256*Real.pi/β) * (H*ε^β) +
      (8*Real.pi + 512*Real.pi*|Real.log ε|) * M + 64*potential ρ x := by
  have hM := (abs_nonneg _).trans (hρ x)
  have hp := potential_nonneg ρ x
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  filter_upwards [Metric.ball_mem_nhds x (by positivity : 0 < ε/4)] with w hw
  rw [Metric.mem_ball,dist_eq_norm] at hw
  by_cases h : w = x
  · simp [h]
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have ha (y : Space) (hy : ‖x-y‖ ≤ ε) : |ρ y-cBall (ρ x) (x-y)| ≤ H*‖x-y‖^β := by
    rw [cBall,if_pos (hy.trans he1),abs_sub_comm]
    exact hh _ _
  refine field_difference hβ he he1 hH hd (by linarith) ρ (ρ x) hρ (hρ x) x w le_rfl hi ?_ ?_
  · intro y hy
    have h' : ‖x-y‖ ≤ ε := by linarith
    exact (ha y h').trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) h' hβ.le) hH)
  exact fun y _ hy => ha y hy

private theorem sqrt_modulus (ρ : Space → ℝ) (M : ℝ) (hρ : ∀ y, |ρ y| ≤ M)
    (hi : ∀ a, Integrable (fun y => ρ y • coulomb (a-y))) (x w : Space)
    (h : ‖w-x‖ < 1) :
    ‖field ρ w - field ρ x‖ ≤
      (48*Real.pi + 256*Real.pi/(1/2:ℝ))*M*Real.sqrt ‖w-x‖ +
        (8*Real.pi*M + 64*potential ρ x)*‖w-x‖ := by
  by_cases hx : w = x
  · simp [hx]
  let d := ‖w-x‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hp := Real.sqrt_pos.mpr hd
  have hM := (abs_nonneg _).trans (hρ x)
  have h1 : Real.sqrt d ≤ 1 := Real.sqrt_le_one.mpr h.le
  have heq : M / Real.sqrt d * d = M * Real.sqrt d := by
    rw [div_mul_eq_mul_div,div_eq_iff hp.ne',mul_assoc,← sq,Real.sq_sqrt hd.le]
  have ha (y : Space) : |ρ y - cBall 0 (x-y)| ≤ M := by simpa [cBall] using hρ y
  have hr := field_difference (by norm_num : (0:ℝ) < 1/2) one_pos le_rfl
    (show 0 ≤ M / Real.sqrt d by positivity) hd h ρ 0 hρ (by simpa using hM) x w le_rfl hi
  have he : coeff (1/2) 1 (M/Real.sqrt d) M (potential ρ x)*d =
      (48*Real.pi + 256*Real.pi/(1/2:ℝ))*M*Real.sqrt d +
        (8*Real.pi*M + 64*potential ρ x)*d := by
    simp only [coeff,Real.one_rpow,Real.log_one,abs_zero,mul_zero,add_zero,mul_one]
    rw [add_mul,add_mul,mul_assoc _ (M/Real.sqrt d) d,heq]; ring
  refine (hr ?_ ?_).trans_eq he
  · intro y _
    rw [Real.one_rpow,mul_one]
    exact (ha y).trans ((le_div_iff₀ hp).mpr (mul_le_of_le_one_right hM h1))
  intro y hy _
  rw [← Real.sqrt_eq_rpow]
  exact (ha y).trans ((div_mul_cancel₀ M hp.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith : d ≤ ‖x-y‖)) (by positivity)))

/-- Bounded densities with absolute convergence at every x need not be continuous. -/
theorem field_continuous (ρ : Space → ℝ) (M : ℝ) (hρ : ∀ y, |ρ y| ≤ M)
    (hi : ∀ a, Integrable (fun y => ρ y • coulomb (a-y))) :
    Continuous (field ρ) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have hd : Tendsto (fun w : Space => ‖w-x‖) (𝓝 x) (𝓝 0) := by
    simpa using (continuous_id.sub (continuous_const (y:=x))).norm.tendsto x
  have hk := (hd.sqrt.const_mul ((48*Real.pi + 256*Real.pi/(1/2:ℝ))*M)).add
    (hd.const_mul (8*Real.pi*M + 64*potential ρ x))
  simp only [Real.sqrt_zero,mul_zero,add_zero] at hk
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hk
  exact (hd.eventually (gt_mem_nhds one_pos)).mono fun w hw => sqrt_modulus ρ M hρ hi x w hw

end ArXivV3.Coulomb
