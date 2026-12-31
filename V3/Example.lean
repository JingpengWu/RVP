import HFM.Revised.Manuscript
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Strict separation of (1.5) and the original hypothesis

The same explicit initial datum also witnesses the infinite mass and
relativistic kinetic density allowed in the mathematical part of Remark 1.2.
-/

noncomputable section
open MeasureTheory Filter Set HFM
open scoped ENNReal Topology
namespace ArXivV3.Example
set_option maxHeartbeats 1200000

def W : Revised.Exponents := ⟨2,4,by norm_num,by norm_num⟩
private def X (r : ℝ) := (2 + Real.sin r)/(1+r)
private def P (s : ℝ) := 1/(1+s)^2
def datum (z : Phase) : ℝ := X (‖z.1‖^2) * P (‖z.2‖^2)

theorem formula (x p : Space) :
    datum (x,p) = (2 + Real.sin (‖x‖^2))/(1+‖x‖^2) * (1/(1+‖p‖^2)^2) := rfl

private def DX (r : ℝ) := (Real.cos r*(1+r) - (2 + Real.sin r))/(1+r)^2
private def DP (s : ℝ) := -2 / (1+s)^3

private theorem X_pos {r : ℝ} (h : 0 ≤ r) : 0 < X r := by
  exact div_pos (by linarith [Real.neg_one_le_sin r]) (by linarith)

private theorem X_le {r : ℝ} (h : 0 ≤ r) : |X r| ≤ 3 := by
  rw [abs_of_pos (X_pos h)]
  exact (div_le_iff₀ (by linarith : 0 < 1+r)).mpr (by linarith [Real.sin_le_one r])

private theorem P_pos {r : ℝ} (h : 0 ≤ r) : 0 < P r := by unfold P; positivity

private theorem P_le {r : ℝ} (h : 0 ≤ r) : |P r| ≤ 1 := by
  rw [abs_of_pos (P_pos h)]
  exact (div_le_iff₀ (by positivity : 0 < (1+r)^2)).mpr (by nlinarith)

private theorem X_deriv {r : ℝ} (h : 0 ≤ r) : HasDerivAt X (DX r) r := by
  have hh := (((hasDerivAt_id' r).sin).const_add 2).div ((hasDerivAt_id' r).const_add 1)
    (by dsimp; positivity)
  simpa only [DX,mul_one] using! hh

private theorem P_deriv {s : ℝ} (h : 0 ≤ s) : HasDerivAt P (DP s) s := by
  have hh := (hasDerivAt_const s (1:ℝ)).div (((hasDerivAt_id' s).const_add 1).pow 2)
    (by simp only [Pi.pow_apply]; positivity)
  have he : DP s = (0*(1+s)^2 - 1*((2:ℝ)*(1+s)*1))/((1+s)^2)^2 := by
    unfold DP
    have hn : 0 < 1+s := by positivity
    field_simp
    ring
  rw [he]
  simpa only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] using! hh

private theorem DX_bound {r : ℝ} (h : 0 ≤ r) : |DX r| ≤ 4/(1+r) := by
  unfold DX
  rw [abs_div,abs_of_pos (by positivity : 0 < (1+r)^2),div_le_div_iff₀ (by positivity) (by positivity)]
  have hm : |Real.cos r*(1+r) - (2+Real.sin r)| ≤ 4*(1+r) := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos (by positivity : 0 < 1+r),
      abs_of_nonneg (by linarith [Real.neg_one_le_sin r] : 0 ≤ 2+Real.sin r)]
    nlinarith [Real.abs_cos_le_one r,Real.sin_le_one r]
  exact (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 1+r)).trans_eq (by ring)

private theorem DP_bound {r : ℝ} (h : 0 ≤ r) : |DP r| ≤ 2/(1+r) := by
  unfold DP
  rw [abs_div,abs_of_pos (by positivity : 0 < (1+r)^3),abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  exact le_self_pow₀ (by linarith) (by norm_num)

private theorem c1 : ContDiff ℝ 1 datum := by
  unfold datum X P
  have hx : ContDiff ℝ 1 (fun z : Phase => ‖z.1‖^2) := (contDiff_norm_sq ℝ).comp contDiff_fst
  have hp : ContDiff ℝ 1 (fun z : Phase => ‖z.2‖^2) := (contDiff_norm_sq ℝ).comp contDiff_snd
  exact ((contDiff_const.add (Real.contDiff_sin.comp hx)).div
    (contDiff_const.add hx) (fun z => by positivity)).mul
    (contDiff_const.div ((contDiff_const.add hp).pow 2) (fun z => by positivity))

private theorem directional (x p v w : Space) :
    fderiv ℝ datum (x,p) (v,w) =
      DX (‖x‖^2) * (2*inner ℝ x v) * P (‖p‖^2) +
      X (‖x‖^2) * (DP (‖p‖^2) * (2*inner ℝ p w)) := by
  let a := fun t : ℝ => x+t • v
  let b := fun t : ℝ => p+t • w
  have ha : HasDerivAt a v 0 := by
    simpa [a] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hb : HasDerivAt b w 0 := by
    simpa [b] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add p
  have hc := ((c1.differentiable (by norm_num) (a 0,b 0)).hasFDerivAt).comp_hasDerivAt
    (0:ℝ) (ha.prodMk hb)
  have hax := (X_deriv (sq_nonneg ‖a 0‖)).comp 0 ha.norm_sq
  have hbp := (P_deriv (sq_nonneg ‖b 0‖)).comp 0 hb.norm_sq
  simpa [a,b] using hc.unique (hax.mul hbp)

private theorem dbound (x v : Space) (K D : ℝ) (hK : 0 ≤ K)
    (h : |D| ≤ K/(1+‖x‖^2)) :
    |D * (2*inner ℝ x v)| ≤ 2*K*‖v‖ := by
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul h (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x v)
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hh : ‖x‖ ≤ 1+‖x‖^2 := by nlinarith [sq_nonneg (‖x‖-1)]
  nlinarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*K*‖v‖)]

theorem unweighted (z : Phase) : ‖fderiv ℝ datum z‖ ≤ 20 := by
  rcases z with ⟨x,p⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  rintro ⟨v,w⟩
  rw [Real.norm_eq_abs,directional]
  have hx := dbound x v 4 _ (by norm_num) (DX_bound (sq_nonneg ‖x‖))
  have hp := dbound p w 2 _ (by norm_num) (DP_bound (sq_nonneg ‖p‖))
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul (X _)]
  refine (add_le_add (mul_le_mul hx (P_le (sq_nonneg ‖p‖)) (abs_nonneg _) (by positivity))
    (mul_le_mul (X_le (sq_nonneg ‖x‖)) hp (abs_nonneg _) (by norm_num))).trans ?_
  nlinarith [norm_fst_le ((v,w) : Phase),norm_snd_le ((v,w) : Phase)]

theorem positive (z : Phase) : 0 < datum z :=
  mul_pos (X_pos (sq_nonneg _)) (P_pos (sq_nonneg _))

theorem revised_data : Revised.InitialData W datum := by
  refine ⟨c1,fun z => (positive z).le,⟨3,by norm_num,?_⟩,⟨20,by norm_num,unweighted⟩⟩
  rintro ⟨x,p⟩
  have hx : (bracket x)^(-(2:ℝ)) = 1/(1+‖x‖^2) := by
    unfold bracket
    rw [Real.rpow_neg (Real.sqrt_nonneg _),Real.rpow_ofNat]
    simp [Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1+‖x‖^2)]
  have hp : (bracket p)^(-(4:ℝ)) = P (‖p‖^2) := by
    unfold bracket
    rw [Real.rpow_neg (Real.sqrt_nonneg _),Real.rpow_ofNat,show (4:ℕ)=2*2 by rfl,pow_mul]
    simp [P,Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1+‖p‖^2)]
  rw [abs_of_pos (positive _)]
  change X (‖x‖^2)*P (‖p‖^2) ≤ 3*bracket x^(-(2:ℝ))*bracket p^(-(4:ℝ))
  rw [hx,hp]
  apply mul_le_mul_of_nonneg_right _ (P_pos (sq_nonneg _)).le
  unfold X
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (by linarith [Real.sin_le_one (‖x‖^2)]) (by positivity)

theorem manuscript_data : Revised.ManuscriptData W datum :=
  (Revised.initialData_iff_manuscriptData W datum).mp revised_data

/-- The x₁ derivative is at least 1/(2t) at infinitely many radii t. -/
private theorem derivative_lower (t : ℝ) (ht : 0 < t) (hh : 5 ≤ t^2) (hc : Real.cos (t^2)=1) :
    1 ≤ 2*t * |fderiv ℝ datum (t • basis 0,0) (basis 0,0)| := by
  have he : ‖basis 0‖=1 := by simp [basis]
  rw [directional,norm_smul,Real.norm_eq_abs,abs_of_pos ht,he,mul_one,real_inner_smul_left,
    real_inner_self_eq_norm_sq,he]
  have hn : 0 < 1+t^2 := by positivity
  have h : 1 ≤ 2*t * (DX (t^2) * (2*t)) := by
    unfold DX
    rw [hc]
    field_simp
    have hx := mul_le_mul_of_nonneg_left (Real.sin_le_one (t^2)) (sq_nonneg t)
    nlinarith [sq_nonneg (t^2-5)]
  simpa [P] using h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity : 0 ≤ 2*t))

private theorem spatial_decay (A : Weights) (t : ℝ) (ht : 0 < t) :
    spatialWeight A (t • basis 0) ≤ (t^A.a)⁻¹ := by
  have hx : 1 ≤ bracket (t • basis 0) := by
    unfold bracket
    exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith [sq_nonneg ‖t • basis 0‖])
  have hb : t ≤ bracket (t • basis 0) := by
    unfold bracket
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,show ‖basis 0‖=1 by simp [basis],mul_one]
    exact (Real.le_sqrt ht.le (by positivity)).mpr (by linarith)
  have hl : 1 ≤ logWeight (bracket (t • basis 0)) := by
    unfold logWeight
    linarith [Real.log_nonneg hx]
  unfold spatialWeight
  rw [Real.rpow_neg (by linarith : 0 ≤ bracket (t • basis 0))]
  exact (mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr A.sigma_nonneg))).trans
    (by
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < t^A.a)
        (Real.rpow_le_rpow ht.le hb (by linarith [A.a_gt])))

/-- Strict separation even if the earlier theorem is allowed *any* of
its admissible exponents and any permitted logarithmic factor. -/
theorem outside_original (A : Weights) : ¬ HFM.InitialData A datum := by
  rintro ⟨_,_,C,hC,hv⟩
  have ha : 0 < A.a-1 := by linarith [A.a_gt]
  let R := (2*C+1)^((A.a-1)⁻¹)
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (max 5 (R^2)/(2*Real.pi))
  have hh := (div_lt_iff₀ (by positivity : 0 < 2*Real.pi)).mp hn
  let t := Real.sqrt ((n:ℝ)*(2*Real.pi))
  have ht2 : t^2 = (n:ℝ)*(2*Real.pi) := Real.sq_sqrt (by positivity)
  have ht5 : 5 < t^2 := by rw [ht2]; exact (le_max_left _ _).trans_lt hh
  have htR : R^2 < t^2 := by rw [ht2]; exact (le_max_right _ _).trans_lt hh
  have ht : 0 < t := by nlinarith [show 0 ≤ t from Real.sqrt_nonneg _]
  have hRt : R < t := by nlinarith
  have hlarge : 2*C+1 ≤ t^(A.a-1) := by
    have h := Real.rpow_le_rpow hR.le hRt.le ha.le
    unfold R at h
    rwa [Real.rpow_inv_rpow (by positivity) ha.ne'] at h
  let z : Phase := (t • basis 0,0)
  have hder : |fderiv ℝ datum z (basis 0,0)| ≤ firstOrderSize datum z := by
    have hx := Finset.single_le_sum (s:=Finset.univ)
      (f:=fun i : Fin 3 => |fderiv ℝ datum z (basis i,0)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (0 : Fin 3))
    have hp : 0 ≤ ∑ i : Fin 3, |fderiv ℝ datum z (0,basis i)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    unfold firstOrderSize
    linarith [abs_nonneg (datum z)]
  have he : |fderiv ℝ datum z (basis 0,0)| ≤ C*(t^A.a)⁻¹ := by
    refine (hder.trans (hv z)).trans ?_
    have h0 : momentumWeight A 0 = 1 := by simp [momentumWeight,gamma,bracket]
    change C * spatialWeight A (t • basis 0) * momentumWeight A 0 ≤ _
    rw [h0,mul_one]
    exact mul_le_mul_of_nonneg_left (spatial_decay A t ht) hC
  have hlo := derivative_lower t ht ht5.le (by rw [ht2,Real.cos_nat_mul_two_pi])
  have heq := hlo.trans (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 2*t))
  rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul] at heq
  rw [Real.rpow_sub_one ht.ne', le_div_iff₀ ht] at hlarge
  nlinarith

private def H (r : ℝ) := Real.sqrt (1+r^2)/(1+r^2)^2

/-- In dimension three this radial tail has a logarithmically divergent integral. -/
private theorem tail : ¬ Integrable (fun z : Space => H ‖z‖) := by
  intro hi
  have hr := (integrable_fun_norm_addHaar (f := H) (volume : Measure Space)).mp hi
  have hd : Module.finrank ℝ Space - 1 = 2 := by simp [Space]
  simp only [hd,smul_eq_mul] at hr
  have hi' : IntegrableOn (fun r : ℝ => r^(-1:ℝ)) (Ioi 1) := by
    apply ((hr.mono_set (Ioi_subset_Ioi zero_le_one)).integrable.const_mul 4).mono'
      (by simp only [Real.rpow_neg_one]; exact (measurable_id.inv).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr'
    have h1 : 1 < r := hr'
    have hp : 0 < r := by linarith
    rw [Real.rpow_neg_one,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < r⁻¹)]
    unfold H
    have he : r ≤ Real.sqrt (1+r^2) := (Real.le_sqrt hp.le (by positivity)).mpr (by linarith)
    have hh : 1+r^2 ≤ 2*r^2 := by nlinarith
    have ht : (1+r^2)^2 ≤ (2*r^2)^2 := by gcongr
    have hs := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*r^3)
    field_simp
    nlinarith
  exact (lt_irrefl (-1:ℝ)) ((integrableOn_Ioi_rpow_iff zero_lt_one).mp hi')

private theorem infinite_of_not_integrable {E : Type*} [MeasureSpace E]
    (v : E → ℝ) (hv : AEStronglyMeasurable v) (hn : ∀ z, 0 ≤ v z) (hi : ¬ Integrable v) :
    (∫⁻ z, ENNReal.ofReal (v z)) = ⊤ := by
  by_contra h
  exact hi ⟨hv,(hasFiniteIntegral_iff_ofReal (Eventually.of_forall hn)).mpr
    (lt_top_iff_ne_top.mpr h)⟩

theorem infinite_mass : (∫⁻ z : Phase, ENNReal.ofReal (datum z)) = ⊤ := by
  apply infinite_of_not_integrable _ c1.continuous.aestronglyMeasurable (fun z => (positive z).le)
  intro hi
  have hi' : Integrable datum ((volume : Measure Space).prod (volume : Measure Space)) := hi
  obtain ⟨p,hp⟩ := hi'.prod_left_ae.exists
  have hk := P_pos (sq_nonneg ‖p‖)
  apply tail
  refine (hp.mul_const (P (‖p‖^2))⁻¹).mono' (by unfold H; exact (by fun_prop : Measurable (fun z : Space => Real.sqrt (1+‖z‖^2)/(1+‖z‖^2)^2)).aestronglyMeasurable) ?_
  filter_upwards [] with x
  change ‖H ‖x‖‖ ≤ X (‖x‖^2)*P (‖p‖^2)*(P (‖p‖^2))⁻¹
  rw [mul_assoc,mul_inv_cancel₀ hk.ne',mul_one,Real.norm_eq_abs,
    abs_of_nonneg (by unfold H; positivity : 0 ≤ H ‖x‖)]
  have hx : Real.sqrt (1+‖x‖^2) ≤ 1+‖x‖^2 := by
    rw [Real.sqrt_le_iff]
    constructor <;> nlinarith [sq_nonneg ‖x‖,sq_nonneg (‖x‖^2)]
  unfold H X
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (Real.neg_one_le_sin (‖x‖^2))
    (by positivity : 0 ≤ 1+‖x‖^2)]

theorem infinite_kinetic_density (x : Space) :
    (∫⁻ p : Space, ENNReal.ofReal (gamma p * datum (x,p))) = ⊤ := by
  have hc : Continuous (fun p : Space => gamma p * datum (x,p)) :=
    (by unfold gamma bracket; fun_prop : Continuous gamma).mul
      (c1.continuous.comp (continuous_const.prodMk continuous_id))
  apply infinite_of_not_integrable _ hc.aestronglyMeasurable
    (fun p => mul_nonneg (Real.sqrt_nonneg _) (positive _).le)
  intro hi
  apply tail
  have hx := X_pos (sq_nonneg ‖x‖)
  have he : (fun z : Space => H ‖z‖) =
      fun p : Space => (gamma p * datum (x,p)) * (X (‖x‖^2))⁻¹ := by
    funext p
    change H ‖p‖ = (gamma p * (X (‖x‖^2) * P (‖p‖^2))) * (X (‖x‖^2))⁻¹
    rw [mul_comm (X _), ← mul_assoc, mul_assoc _ (X _),mul_inv_cancel₀ hx.ne',mul_one]
    simp [gamma,bracket,H,P,div_eq_mul_inv]
  rw [he]
  exact hi.mul_const _

/-- This assertion is about a specific datum, not just a syntactic scan
of the hypotheses of the current and legacy theorems. -/
theorem witness :
    Revised.ManuscriptData W datum ∧
    (∀ A, ¬ HFM.InitialData A datum) ∧
    (∫⁻ z : Phase, ENNReal.ofReal (datum z)) = ⊤ ∧
    ∀ x : Space, (∫⁻ p : Space, ENNReal.ofReal (gamma p * datum (x,p))) = ⊤ :=
  ⟨manuscript_data,outside_original,infinite_mass,infinite_kinetic_density⟩

open Lean in
run_cmd do
  let axs ← collectAxioms ``witness
  for ax in axs do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"{ ``witness } depends on {axs}"

end ArXivV3.Example
