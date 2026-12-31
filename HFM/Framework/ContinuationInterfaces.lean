import HFM.Framework.LocalConstructionSupport
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Measure.Haar.Unique
import HFM.Framework.DerivativeMajorantInterfaces
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic
import HFM.Framework.Remaining
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Tactic
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped ENNReal BigOperators Topology
namespace HFM.Evolution.LocalConstruction
open HFM.Evolution.Remaining

def shiftedTimes (a T : ℝ) : Set ℝ := Set.Ico a T

def shiftedSpaceSlab (a S : ℝ) : Set (ℝ × Space) :=
  {q | q.1 ∈ Set.Icc a S}

/-- Full canonical classical contract at absolute initial time a. The physical
field and weight use absolute t; the right derivative uses Ici a. -/
structure ShiftedClassical (W : Weights) (d : Dynamics) (h : Phase → ℝ)
    (a T : ℝ) (f : Distribution) : Prop where
  start_nonneg : 0 ≤ a
  positive_duration : a < T
  c1 : ContDiffOn ℝ 1 (fun q : ℝ × Phase => f q.1 q.2)
    {q | q.1 ∈ shiftedTimes a T}
  nonneg : ∀ t ∈ shiftedTimes a T, ∀ z, 0 ≤ f t z
  initial : ∀ z, f a z = h z
  density_integrable : ∀ t ∈ shiftedTimes a T, ∀ x,
    Integrable (fun p : Space => f t (x,p))
  field_integrable : ∀ t ∈ shiftedTimes a T, ∀ x,
    Integrable (fun y : Space => HFM.density f t y • coulomb (x-y))
  field_differentiable : ∀ t ∈ shiftedTimes a T,
    Differentiable ℝ (electricField f t)
  vlasov : ∀ t ∈ shiftedTimes a T, ∀ x p,
    derivWithin (fun r : ℝ => f r (x,p)) (Set.Ici a) t +
      fderiv ℝ (f t) (x,p) (velocity d p, electricField f t x) = 0
  weighted : ∀ S ∈ shiftedTimes a T, ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ Set.Icc a S, ∀ z,
      firstOrderSize (f t) z ≤ C * transportedWeight W d t z
  field_continuous : ∀ S ∈ shiftedTimes a T,
    ContinuousOn (fun q : ℝ × Space => electricField f q.1 q.2) (shiftedSpaceSlab a S)
  derivative_continuous : ∀ S ∈ shiftedTimes a T,
    ContinuousOn (fun q : ℝ × Space => spatialFieldDerivative f q.1 q.2) (shiftedSpaceSlab a S)
  field_bounded : ∀ S ∈ shiftedTimes a T, ∃ C : ℝ,
    ∀ t ∈ Set.Icc a S, ∀ x,
      ‖electricField f t x‖ ≤ C ∧ ‖spatialFieldDerivative f t x‖ ≤ C

theorem relativistic_increment_envelope (W : Weights) (f₀ : Phase → ℝ)
    (T : ℝ) (f : Distribution) (h₀ : InitialData W f₀)
    (hf : LocalClassical W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f)
    (hA : (⨆ S : times T, energyIncrement Z S) < ⊤) :
    ∃ A M : ℝ, 0 ≤ A ∧ 0 ≤ M ∧
      (∀ t ∈ times T, ∀ z, gamma (Z.flow t z).2 - gamma z.2 ≤ A) ∧
      ∀ t ∈ times T, ∀ z, 0 ≤ f t z ∧
        f t z ≤ M * spatialWeight W z.1 * momentumWeight W z.2 ∧
        f t z ≤ M * transportedWeight W .relativistic t z := by
  let U : ℝ≥0∞ := ⨆ S : times T, energyIncrement Z S
  let A : ℝ := U.toReal
  have hAfin : U ≠ ⊤ := ne_of_lt hA
  have hAnonneg : 0 ≤ A := ENNReal.toReal_nonneg
  have hinc : ∀ t ∈ times T, ∀ z, gamma (Z.flow t z).2 - gamma z.2 ≤ A := by
    intro t ht z
    have hu : ENNReal.ofReal (gamma (Z.flow t z).2 - gamma z.2) ≤ U := by
      apply le_trans (b := energyIncrement Z t)
      · unfold energyIncrement
        exact le_iSup_of_le z (le_iSup_of_le (⟨t, ht.1, le_rfl⟩ : Set.Icc (0 : ℝ) t) le_rfl)
      · exact le_iSup_of_le (⟨t, ht⟩ : times T) le_rfl
    exact (ENNReal.ofReal_le_iff_le_toReal hAfin).mp hu
  have hb (x : Space) : 1 ≤ bracket x := by
    dsimp [bracket]
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg ‖x‖]
  have hbp (x : Space) : 0 < bracket x := lt_of_lt_of_le zero_lt_one (hb x)
  have hn (x : Space) : ‖x‖ ≤ bracket x := by
    dsimp [bracket]
    rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
    nlinarith
  have hbu (x : Space) : bracket x ≤ 1 + ‖x‖ := by
    dsimp [bracket]
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [norm_nonneg x]
  have hv (p : Space) : ‖velocity .relativistic p‖ ≤ 1 := by
    dsimp [velocity, gamma]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hbp p).le)]
    exact (inv_mul_le_one₀ (hbp p)).mpr (hn p)
  let C : ℝ := T+2
  have hC : 1 ≤ C := by dsimp [C]; linarith [hf.positive_time]
  have hCp : 0 < C := lt_of_lt_of_le zero_lt_one hC
  let D : ℝ := 1 + Real.log C
  have hD : 1 ≤ D := by dsimp [D]; linarith [Real.log_nonneg hC]
  have hDp : 0 < D := lt_of_lt_of_le zero_lt_one hD
  let E : ℝ := C ^ W.a * D ^ W.sigma
  have hE : 0 < E := mul_pos (Real.rpow_pos_of_pos hCp _) (Real.rpow_pos_of_pos hDp _)
  have hE1 : 1 ≤ E := by
    dsimp [E]
    exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow hC (by linarith [W.a_gt])) (Real.one_le_rpow hD W.sigma_nonneg)
  have hsp (x y : Space) (hxy : ‖y-x‖ ≤ T) :
      spatialWeight W y ≤ E * spatialWeight W x := by
    have hnorm : ‖x‖ ≤ ‖y‖ + T := by
      calc
        ‖x‖ ≤ ‖y‖ + ‖x-y‖ := norm_le_insert' _ _
        _ ≤ ‖y‖ + T := by rw [norm_sub_rev]; linarith
    have hr : bracket x / C ≤ bracket y := by
      apply (div_le_iff₀ hCp).mpr
      have := hn y
      have := hb y
      have := hbu x
      dsimp [C]
      nlinarith [hf.positive_time, norm_nonneg y]
    have hlogy : 1 ≤ logWeight (bracket y) := by
      dsimp [logWeight]; linarith [Real.log_nonneg (hb y)]
    have hlogx : 0 < logWeight (bracket x) := by
      dsimp [logWeight]; linarith [Real.log_nonneg (hb x)]
    have hl : logWeight (bracket x) / D ≤ logWeight (bracket y) := by
      apply (div_le_iff₀ hDp).mpr
      have hbc : bracket x ≤ C * bracket y := by simpa only [mul_comm] using (div_le_iff₀ hCp).mp hr
      have hh := Real.log_le_log (hbp x) hbc
      rw [Real.log_mul hCp.ne' (hbp y).ne'] at hh
      dsimp [logWeight, D] at *
      nlinarith [Real.log_nonneg hC, Real.log_nonneg (hb y)]
    have hp := Real.rpow_le_rpow_of_nonpos (div_pos (hbp x) hCp) hr
      (show -W.a ≤ 0 by linarith [W.a_gt])
    rw [Real.div_rpow (hbp x).le hCp.le, Real.rpow_neg hCp.le, div_inv_eq_mul] at hp
    have hlp := Real.rpow_le_rpow_of_nonpos (div_pos hlogx hDp) hl (neg_nonpos.mpr W.sigma_nonneg)
    rw [Real.div_rpow hlogx.le hDp.le, Real.rpow_neg hDp.le, div_inv_eq_mul] at hlp
    dsimp [spatialWeight]
    calc
      _ ≤ (bracket x ^ (-W.a) * C ^ W.a) *
          (logWeight (bracket x) ^ (-W.sigma) * D ^ W.sigma) :=
        mul_le_mul hp hlp (Real.rpow_nonneg (by linarith) _)
          (mul_nonneg (Real.rpow_nonneg (hbp x).le _) (Real.rpow_nonneg hCp.le _))
      _ = _ := by dsimp [E, spatialWeight]; ring
  obtain ⟨M₀, hM₀, hinit⟩ := h₀.2.2
  let C₀ := M₀ * E * (1+A)^W.b
  let M := C₀ * E
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  refine ⟨A, M, hAnonneg, mul_nonneg hC₀ hE.le, hinc, ?_⟩
  intro t ht z
  let q : Phase := (Z.flow t).symm z
  have hreach : Z.flow t q = z := (Z.flow t).apply_symm_apply z
  have hval : f t z = f₀ q := by simpa only [hreach] using Z.transport t ht q
  have hode (r : ℝ) (hr : r ∈ Set.Icc 0 t) :
      HasDerivWithinAt (fun r => (Z.flow r q).1)
        (velocity .relativistic (Z.flow r q).2) (Set.Icc 0 t) r :=
    (Z.position r ⟨hr.1, hr.2.trans_lt ht.2⟩ q).mono (fun _ h => h.1)
  have hx := norm_image_sub_le_of_norm_deriv_le_segment' hode
    (fun r _ => hv (Z.flow r q).2) t ⟨ht.1,le_rfl⟩
  have hxq : ‖q.1-z.1‖ ≤ T := by
    rw [hreach, Z.initial q] at hx
    have hh : ‖z.1-q.1‖ ≤ t := by simpa only [one_mul,sub_zero] using hx
    simpa only [norm_sub_rev] using hh.trans ht.2.le
  have hA1 : 0 < 1+A := by linarith
  have hmom : momentumWeight W q.2 ≤ (1+A)^W.b * momentumWeight W z.2 := by
    have hh := hinc t ht q
    rw [hreach] at hh
    have hr : gamma z.2 / (1+A) ≤ gamma q.2 := by
      apply (div_le_iff₀ hA1).mpr
      dsimp [gamma] at *
      nlinarith [hb q.2]
    have hh' := Real.rpow_le_rpow_of_nonpos (div_pos (hbp z.2) hA1) hr
      (show -W.b ≤ 0 by linarith [W.b_gt])
    rw [Real.div_rpow (hbp z.2).le hA1.le,Real.rpow_neg hA1.le,div_inv_eq_mul] at hh'
    simpa only [momentumWeight,gamma,mul_comm] using hh'
  have hsw (x : Space) : 0 < spatialWeight W x := by
    dsimp [spatialWeight]
    apply mul_pos (Real.rpow_pos_of_pos (hbp x) _)
    apply Real.rpow_pos_of_pos
    dsimp [logWeight]; linarith [Real.log_nonneg (hb x)]
  have hmw (p : Space) : 0 < momentumWeight W p := Real.rpow_pos_of_pos (hbp p) _
  have hsize : |f₀ q| ≤ firstOrderSize f₀ q := by
    dsimp [firstOrderSize]
    have h1 : 0 ≤ ∑ i : Fin 3, |fderiv ℝ f₀ q (basis i,0)| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    have h2 : 0 ≤ ∑ i : Fin 3, |fderiv ℝ f₀ q (0,basis i)| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    linarith
  have hfixed : f t z ≤ C₀ * spatialWeight W z.1 * momentumWeight W z.2 := by
    rw [hval]
    calc
      f₀ q ≤ |f₀ q| := le_abs_self _
      _ ≤ M₀ * spatialWeight W q.1 * momentumWeight W q.2 := hsize.trans (hinit q)
      _ ≤ M₀ * (E * spatialWeight W z.1) * ((1+A)^W.b * momentumWeight W z.2) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hsp z.1 q.1 hxq) hM₀) hmom
          (hmw q.2).le (mul_nonneg hM₀ (mul_nonneg hE.le (hsw z.1).le))
      _ = _ := by dsimp [C₀]; ring
  have hsn : 0 ≤ spatialWeight W z.1 := (hsw _).le
  have hmn : 0 ≤ momentumWeight W z.2 := (hmw _).le
  have hCge : C₀ ≤ M := by dsimp [M]; nlinarith
  refine ⟨hf.nonneg t ht z,hfixed.trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCge hsn) hmn
  · have hd : ‖z.1-(z.1-t • velocity .relativistic z.2)‖ ≤ T := by
      rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      nlinarith [hv z.2, ht.1, ht.2]
    have hw := hsp (z.1-t • velocity .relativistic z.2) z.1 hd
    calc
      f t z ≤ C₀ * spatialWeight W z.1 * momentumWeight W z.2 := hfixed
      _ ≤ C₀ * (E*spatialWeight W (z.1-t • velocity .relativistic z.2)) * momentumWeight W z.2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hC₀) hmn
      _ = M * transportedWeight W .relativistic t z := by dsimp [M,transportedWeight]; ring

theorem nonrelativistic_increment_envelope (W : Weights) (f₀ : Phase → ℝ)
    (T : ℝ) (f : Distribution) (h₀ : InitialData W f₀)
    (hf : LocalClassical W .nonrelativistic f₀ T f)
    (Z : Characteristics .nonrelativistic T f₀ f)
    (hQ : (⨆ S : times T, momentumIncrement Z S) < ⊤) :
    ∃ Q M : ℝ, 0 ≤ Q ∧ 0 ≤ M ∧
      (∀ t ∈ times T, ∀ z, ‖(Z.flow t z).2 - z.2‖ ≤ Q) ∧
      (∀ t ∈ times T, ∀ z,
        ‖(Z.flow t z).1 - t • (Z.flow t z).2 - z.1‖ ≤ 2*T*Q) ∧
      ∀ t ∈ times T, ∀ z, 0 ≤ f t z ∧
        f t z ≤ M * transportedWeight W .nonrelativistic t z := by
  let w : Phase → ℝ := fun z => spatialWeight W z.1 * momentumWeight W z.2
  have hp : ContDiff ℝ 1 w ∧ ∀ z : Phase, 0 < w z := by
    have hb : ∀ x : Space, 0 < bracket x := by
      intro x
      exact Real.sqrt_pos.2 (by positivity)
    have hb1 : ∀ x : Space, 1 ≤ bracket x := by
      intro x
      exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith [sq_nonneg ‖x‖])
    have hl : ∀ x : Space, 0 < logWeight (bracket x) := by
      intro x
      dsimp [logWeight]
      have := Real.log_nonneg (hb1 x)
      linarith
    have hbc : ContDiff ℝ 1 bracket := by
      unfold bracket
      exact (show ContDiff ℝ 1 (fun x : Space => 1 + ‖x‖ ^ 2) from
        contDiff_const.add (contDiff_norm_sq ℝ)).sqrt (fun x => ne_of_gt (by positivity))
    have hlc : ContDiff ℝ 1 (fun x : Space => logWeight (bracket x)) := by
      unfold logWeight
      exact contDiff_const.add (hbc.log (fun x => ne_of_gt (hb x)))
    constructor
    · unfold w spatialWeight momentumWeight gamma
      exact (((hbc.comp contDiff_fst).rpow_const_of_ne (fun z => ne_of_gt (hb z.1))).mul
        ((hlc.comp contDiff_fst).rpow_const_of_ne (fun z => ne_of_gt (hl z.1)))).mul
          ((hbc.comp contDiff_snd).rpow_const_of_ne (fun z => ne_of_gt (hb z.2)))
    · intro z
      unfold w spatialWeight momentumWeight gamma
      exact mul_pos (mul_pos (Real.rpow_pos_of_pos (hb z.1) _)
        (Real.rpow_pos_of_pos (hl z.1) _)) (Real.rpow_pos_of_pos (hb z.2) _)
  have hlog : ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Phase, ‖fderiv ℝ (fun q : Phase => Real.log (w q)) z‖ ≤ K := by
    let L : Space → Space →L[ℝ] ℝ := fun x => (1 + ‖x‖^2)⁻¹ • innerSL ℝ x
    have hb : ∀ x : Space, 0 < bracket x := fun x => Real.sqrt_pos.2 (by positivity)
    have hb1 : ∀ x : Space, 1 ≤ bracket x := by
      intro x
      exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith [sq_nonneg ‖x‖])
    have hl1 : ∀ x : Space, 1 ≤ logWeight (bracket x) := by
      intro x
      simpa [logWeight] using Real.log_nonneg (hb1 x)
    have hl : ∀ x : Space, 0 < logWeight (bracket x) := fun x => lt_of_lt_of_le zero_lt_one (hl1 x)
    have hd : ∀ x : Space, HasFDerivAt (fun y : Space => Real.log (bracket y)) (L x) x := by
      intro x
      have h := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1).log
        (by positivity : (1:ℝ) + ‖x‖^2 ≠ 0)).const_mul (1/2 : ℝ)
      have hfun : (fun y : Space => Real.log (bracket y)) =
          (fun y : Space => (1/2:ℝ) * Real.log (1+‖y‖^2)) := by
        funext y
        dsimp [bracket]
        rw [Real.log_sqrt (by positivity)]
        ring
      have hmap : L x = (1/2:ℝ) • ((1+‖x‖^2)⁻¹ • (2 • innerSL ℝ x)) := by
        ext y
        simp [L, smul_smul]
        ring
      rw [hfun, hmap]
      exact h
    have hLn : ∀ x : Space, ‖L x‖ ≤ 1 := by
      intro x
      apply (L x).opNorm_le_bound (by norm_num)
      intro y
      have hx : 0 < 1 + ‖x‖^2 := by positivity
      have hc : (1+‖x‖^2)⁻¹ * ‖x‖ ≤ 1 := by
        rw [inv_mul_le_iff₀ hx]
        nlinarith [sq_nonneg (‖x‖-1)]
      calc
        ‖L x y‖ = (1+‖x‖^2)⁻¹ * ‖inner ℝ x y‖ := by
          simp [L, abs_of_pos hx]
        _ ≤ (1+‖x‖^2)⁻¹ * (‖x‖*‖y‖) := mul_le_mul_of_nonneg_left (norm_inner_le_norm x y) (by positivity)
        _ ≤ 1 * ‖y‖ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc (norm_nonneg y)
    have hld : ∀ x : Space, HasFDerivAt (fun y : Space => Real.log (logWeight (bracket y)))
        ((logWeight (bracket x))⁻¹ • L x) x := by
      intro x
      exact ((hd x).const_add 1).log (ne_of_gt (hl x))
    have hlln : ∀ x : Space, ‖(logWeight (bracket x))⁻¹ • L x‖ ≤ 1 := by
      intro x
      have hx := hl x
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hl x))]
      calc
        _ ≤ (logWeight (bracket x))⁻¹ * 1 := mul_le_mul_of_nonneg_left (hLn x) (by positivity)
        _ ≤ 1 := by simpa using (inv_le_one₀ (hl x)).2 (hl1 x)
    have heq : (fun q : Phase => Real.log (w q)) =
        (fun q : Phase => (-W.a) * Real.log (bracket q.1) +
          (-W.sigma) * Real.log (logWeight (bracket q.1)) + (-W.b) * Real.log (bracket q.2)) := by
      funext q
      have hx := hb q.1
      have hp := hb q.2
      have hh := hl q.1
      unfold w spatialWeight momentumWeight gamma
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_rpow (hb q.1), Real.log_rpow (hl q.1), Real.log_rpow (hb q.2)]
    refine ⟨|W.a| + |W.sigma| + |W.b|, by positivity, ?_⟩
    intro z
    let P : Phase →L[ℝ] Space := ContinuousLinearMap.fst ℝ Space Space
    let Q : Phase →L[ℝ] Space := ContinuousLinearMap.snd ℝ Space Space
    have hder := (((hd z.1).comp z P.hasFDerivAt).const_mul (-W.a)).add
      (((hld z.1).comp z P.hasFDerivAt).const_mul (-W.sigma))
    have hder2 := hder.add (((hd z.2).comp z Q.hasFDerivAt).const_mul (-W.b))
    rw [heq]
    have hf : fderiv ℝ (fun q : Phase => (-W.a) * Real.log (bracket q.1) +
        (-W.sigma) * Real.log (logWeight (bracket q.1)) + (-W.b) * Real.log (bracket q.2)) z =
        ((-W.a) • L z.1).comp P +
        ((-W.sigma) • ((logWeight (bracket z.1))⁻¹ • L z.1)).comp P +
        ((-W.b) • L z.2).comp Q := hder2.fderiv
    rw [hf]
    simp only [ContinuousLinearMap.smul_comp]
    have hP : ‖P‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ Space Space
    have hQ : ‖Q‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ Space Space
    calc
      _ ≤ ‖(-W.a) • (L z.1).comp P‖ +
          ‖(-W.sigma) • ((logWeight (bracket z.1))⁻¹ • L z.1).comp P‖ +
          ‖(-W.b) • (L z.2).comp Q‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ |W.a| * (1*1) + |W.sigma| * (1*1) + |W.b| * (1*1) := by
        simp only [norm_smul, Real.norm_eq_abs, abs_neg]
        gcongr
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hLn z.1) hP (norm_nonneg _) (by norm_num))
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hlln z.1) hP (norm_nonneg _) (by norm_num))
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hLn z.2) hQ (norm_nonneg _) (by norm_num))
      _ = _ := by ring
  have hw : ∃ K : ℝ, 0 ≤ K ∧ ∀ z z' : Phase, w z' ≤ Real.exp (K * ‖z' - z‖) * w z := by
    have hd : Differentiable ℝ (fun q : Phase => Real.log (w q)) :=
      (hp.1.differentiable (by norm_num)).log (fun q => ne_of_gt (hp.2 q))
    obtain ⟨K,hK,hbound⟩ := hlog
    refine ⟨K,hK,?_⟩
    intro z z'
    have hh := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ)
      (fun q _ => hd q) (fun q _ => hbound q) convex_univ (Set.mem_univ z) (Set.mem_univ z')
    have hlog : Real.log (w z') ≤ K * ‖z' - z‖ + Real.log (w z) := by
      have hle := (le_abs_self (Real.log (w z') - Real.log (w z))).trans hh
      linarith
    have he := Real.exp_le_exp.mpr hlog
    simpa only [Real.exp_add, Real.exp_log (hp.2 z'), Real.exp_log (hp.2 z)] using he
  let q : ℝ≥0∞ := ⨆ S : times T, momentumIncrement Z S
  let Q : ℝ := q.toReal
  have hQne : q ≠ ⊤ := ne_of_lt hQ
  have hQ0 : 0 ≤ Q := ENNReal.toReal_nonneg
  have hinc (t : ℝ) (ht : t ∈ times T) (a : Phase) :
      ‖(Z.flow t a).2 - a.2‖ ≤ Q := by
    apply (ENNReal.ofReal_le_iff_le_toReal hQne).mp
    exact le_iSup_of_le ⟨t, ht⟩ (le_iSup_of_le a
      (le_iSup_of_le (⟨t, ht.1, le_rfl⟩ : Set.Icc (0 : ℝ) t) le_rfl))
  have hdisp (t : ℝ) (ht : t ∈ times T) (a : Phase) :
      ‖(Z.flow t a).1 - t • (Z.flow t a).2 - a.1‖ ≤ 2*T*Q := by
    let X : ℝ → Space := fun r => (Z.flow r a).1 - r • (Z.flow t a).2
    have htime (r : ℝ) (hr : r ∈ Set.Icc 0 t) : r ∈ times T :=
      ⟨hr.1, hr.2.trans_lt ht.2⟩
    have hxc : ContinuousOn X (Set.Icc 0 t) := by
      apply ContinuousOn.sub
      · intro r hr
        exact (Z.position r (htime r hr) a).continuousWithinAt.mono
          (fun s hs => hs.1)
      · exact continuousOn_id.smul continuousOn_const
    have hxd (r : ℝ) (hr : r ∈ Set.Ico 0 t) :
        HasDerivWithinAt X ((Z.flow r a).2 - (Z.flow t a).2) (Set.Ici r) r := by
      have hd := Z.position r (htime r ⟨hr.1, hr.2.le⟩) a
      simpa only [X, velocity, Pi.sub_apply, id_eq, one_smul] using!
        (hd.sub ((hasDerivAt_id r).smul_const (Z.flow t a).2).hasDerivWithinAt).mono
          (Set.Ici_subset_Ici.mpr hr.1)
    have hxb (r : ℝ) (hr : r ∈ Set.Ico 0 t) :
        ‖(Z.flow r a).2 - (Z.flow t a).2‖ ≤ 2*Q := by
      have htri := norm_sub_le_norm_sub_add_norm_sub (Z.flow r a).2 a.2 (Z.flow t a).2
      have hp' : ‖a.2 - (Z.flow t a).2‖ ≤ Q := by
        rw [norm_sub_rev]
        exact hinc t ht a
      linarith [hinc r (htime r ⟨hr.1, hr.2.le⟩) a]
    have hh := norm_image_sub_le_of_norm_deriv_right_le_segment hxc hxd hxb t ⟨ht.1, le_rfl⟩
    have hb : ‖(Z.flow t a).1 - t • (Z.flow t a).2 - a.1‖ ≤ 2*Q*t := by
      simpa only [X, Z.initial, zero_smul, sub_zero] using hh
    exact hb.trans (by nlinarith [ht.2.le])
  obtain ⟨K,hK,hweight⟩ := hw
  obtain ⟨M₀,hM₀,hinit⟩ := h₀.2.2
  let D : ℝ := 2*T*Q+Q
  let M : ℝ := M₀ * Real.exp (K*D)
  refine ⟨Q,M,hQ0,mul_nonneg hM₀ (Real.exp_pos _).le,hinc,hdisp,?_⟩
  intro t ht z
  let a : Phase := (Z.flow t).symm z
  have hend : Z.flow t a = z := (Z.flow t).apply_symm_apply z
  let b : Phase := (z.1-t • z.2,z.2)
  have hab : ‖a-b‖ ≤ D := by
    rw [Prod.norm_def]
    apply max_le
    · have hx := hdisp t ht a
      rw [hend, norm_sub_rev] at hx
      exact hx.trans (by dsimp [D]; linarith)
    · have hp' := hinc t ht a
      rw [hend, norm_sub_rev] at hp'
      exact hp'.trans (by dsimp [D]; nlinarith [mul_nonneg hf.positive_time.le hQ0])
  have hphase : w a ≤ Real.exp (K*D) * w b :=
    (hweight b a).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hK)) (hp.2 b).le)
  have hval : f t z = f₀ a := by
    simpa only [hend] using Z.transport t ht a
  have hsize : f₀ a ≤ firstOrderSize f₀ a := by
    unfold firstOrderSize
    have hs1 : 0 ≤ ∑ i : Fin 3, |fderiv ℝ f₀ a (basis i,0)| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have hs2 : 0 ≤ ∑ i : Fin 3, |fderiv ℝ f₀ a (0,basis i)| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith [le_abs_self (f₀ a)]
  refine ⟨hf.nonneg t ht z, ?_⟩
  rw [hval]
  have hb : w b = transportedWeight W .nonrelativistic t z := rfl
  calc
    f₀ a ≤ M₀ * w a := by simpa only [w, mul_assoc] using hsize.trans (hinit a)
    _ ≤ M₀ * (Real.exp (K*D) * w b) := mul_le_mul_of_nonneg_left hphase hM₀
    _ = M * transportedWeight W .nonrelativistic t z := by rw [hb]; dsimp [M]; ring

theorem local_to_shifted (W : Weights) (d : Dynamics) (f₀ : Phase → ℝ)
    (T : ℝ) (f : Distribution) (hf : LocalClassical W d f₀ T f)
    (a : ℝ) (ha : a ∈ times T) :
    ShiftedClassical W d (f a) a T f := by
  have hsub : shiftedTimes a T ⊆ times T := fun t ht => ⟨le_trans ha.1 ht.1, ht.2⟩
  refine {
    start_nonneg := ha.1
    positive_duration := ha.2
    c1 := hf.c1.mono (fun q hq => hsub hq)
    nonneg := fun t ht => hf.nonneg t (hsub ht)
    initial := fun z => rfl
    density_integrable := fun t ht => hf.density_integrable t (hsub ht)
    field_integrable := fun t ht => hf.field_integrable t (hsub ht)
    field_differentiable := fun t ht => hf.field_differentiable t (hsub ht)
    vlasov := ?_
    weighted := ?_
    field_continuous := ?_
    derivative_continuous := ?_
    field_bounded := ?_ }
  · intro t ht x p
    have hd : DifferentiableWithinAt ℝ (fun r : ℝ => f r (x,p)) (times T) t := by
      exact (hf.c1.differentiableOn_one (t,(x,p)) (hsub ht)).comp (f := fun r : ℝ => (r,(x,p))) t
        (differentiableAt_id.prodMk (differentiableAt_const (x,p))).differentiableWithinAt
        (fun r hr => hr)
    have hd' : DifferentiableWithinAt ℝ (fun r : ℝ => f r (x,p)) (Set.Ici 0) t := by
      apply hd.mono_of_mem_nhdsWithin
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2), self_mem_nhdsWithin] with r hr hs
      exact ⟨hs, hr⟩
    rw [derivWithin_subset (s := Set.Ici a) (t := Set.Ici 0) (fun r hr => le_trans ha.1 hr) (uniqueDiffOn_Ici a t ht.1) hd']
    exact hf.vlasov t (hsub ht) x p
  · intro S hS
    obtain ⟨C, hC, hb⟩ := hf.weighted S (hsub hS)
    exact ⟨C, hC, fun t ht => hb t ⟨le_trans ha.1 ht.1, ht.2⟩⟩
  · intro S hS
    exact (hf.field_continuous S (hsub hS)).mono (fun q hq => ⟨le_trans ha.1 hq.1, hq.2⟩)
  · intro S hS
    exact (hf.derivative_continuous S (hsub hS)).mono (fun q hq => ⟨le_trans ha.1 hq.1, hq.2⟩)
  · intro S hS
    obtain ⟨C, hb⟩ := hf.field_bounded S (hsub hS)
    exact ⟨C, fun t ht => hb t ⟨le_trans ha.1 ht.1, ht.2⟩⟩

def restartJoin (a : ℝ) (f g : Distribution) : Distribution :=
  fun t z => if t < a then f t z else g t z

theorem restart_glue (W : Weights) (d : Dynamics) (f₀ : Phase → ℝ)
    (T S a : ℝ) (f g : Distribution) (hf : LocalClassical W d f₀ T f)
    (ha : 0 < a) (haT : a < T) (hTS : T < S)
    (hg : ShiftedClassical W d (f a) a S g)
    (hagree : ∀ t ∈ shiftedTimes a T, ∀ z, g t z = f t z) :
    LocalClassical W d f₀ S (restartJoin a f g) ∧
      ∀ t ∈ times T, ∀ z, restartJoin a f g t z = f t z := by
  let j := restartJoin a f g
  have hleft : ∀ t ∈ times T, j t = f t := by
    intro t ht
    funext z
    dsimp [j, restartJoin]
    split_ifs with h
    · rfl
    · exact hagree t ⟨le_of_not_gt h, ht.2⟩ z
  have hright : ∀ t ∈ shiftedTimes a S, j t = g t := by
    intro t ht
    funext z
    simp [j, restartJoin, not_lt.mpr ht.1]
  have field_eq : ∀ (k : Distribution) t, j t = k t → electricField j t = electricField k t := by
    intro k t he
    have hd : density j t = density k t := by unfold density; rw [he]
    unfold electricField
    rw [hd]
  have deriv_eq : ∀ (k : Distribution) t, j t = k t → spatialFieldDerivative j t = spatialFieldDerivative k t := by
    intro k t he
    unfold spatialFieldDerivative
    rw [field_eq k t he]
  let U := (a+T)/2
  have haU : a < U := by dsimp [U]; linarith
  have hUT : U < T := by dsimp [U]; linarith
  have hU0 : 0 ≤ U := le_trans (le_of_lt ha) (le_of_lt haU)
  have hC1 : ContDiffOn ℝ 1 (fun q : ℝ × Phase => j q.1 q.2) {q | q.1 ∈ times S} := by
    intro q hq
    by_cases hqT : q.1 < T
    · have heq : (fun r : ℝ × Phase => j r.1 r.2) =ᶠ[𝓝[{r | r.1 ∈ times S}] q]
          (fun r => f r.1 r.2) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_fst continuous_const).mem_nhds hqT), self_mem_nhdsWithin] with r hr hs
        exact congrFun (hleft r.1 ⟨hs.1, hr⟩) r.2
      apply ((hf.c1 q ⟨hq.1, hqT⟩).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq heq
        (congrFun (hleft q.1 ⟨hq.1, hqT⟩) q.2)
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_fst continuous_const).mem_nhds hqT), self_mem_nhdsWithin] with r hr hs
      exact ⟨hs.1, hr⟩
    · have hqa : a < q.1 := lt_of_lt_of_le haT (le_of_not_gt hqT)
      have heq : (fun r : ℝ × Phase => j r.1 r.2) =ᶠ[𝓝[{r | r.1 ∈ times S}] q]
          (fun r => g r.1 r.2) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const continuous_fst).mem_nhds hqa), self_mem_nhdsWithin] with r hr hs
        exact congrFun (hright r.1 ⟨le_of_lt hr, hs.2⟩) r.2
      apply ((hg.c1 q ⟨le_of_lt hqa, hq.2⟩).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq heq
        (congrFun (hright q.1 ⟨le_of_lt hqa, hq.2⟩) q.2)
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const continuous_fst).mem_nhds hqa), self_mem_nhdsWithin] with r hr hs
      exact ⟨le_of_lt hr, hs.2⟩
  have patch_cont : ∀ {E : Type} [TopologicalSpace E] (F G H : ℝ × Space → E)
      (R : ℝ) (hR : R ∈ times S),
      ContinuousOn F (slab U) → ContinuousOn G (shiftedSpaceSlab a (max R U)) →
      (∀ q, q.1 ∈ times T → H q = F q) →
      (∀ q, q.1 ∈ shiftedTimes a S → H q = G q) →
      ContinuousOn H (slab R) := by
    intro E inst F G H R hR hF hG heF heG q hq
    by_cases hqU : q.1 < U
    · have hn : slab U ∈ 𝓝[slab R] q := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_fst continuous_const).mem_nhds hqU), self_mem_nhdsWithin] with r hr hs
        exact ⟨hs.1, le_of_lt hr⟩
      apply ((hF q ⟨hq.1, le_of_lt hqU⟩).mono_of_mem_nhdsWithin hn).congr_of_eventuallyEq _ (heF q ⟨hq.1, lt_trans hqU hUT⟩)
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_fst continuous_const).mem_nhds hqU), self_mem_nhdsWithin] with r hr hs
      exact heF r ⟨hs.1, lt_trans hr hUT⟩
    · have hqa : a < q.1 := lt_of_lt_of_le haU (le_of_not_gt hqU)
      have hn : shiftedSpaceSlab a (max R U) ∈ 𝓝[slab R] q := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const continuous_fst).mem_nhds hqa), self_mem_nhdsWithin] with r hr hs
        exact ⟨le_of_lt hr, le_trans hs.2 (le_max_left _ _)⟩
      apply ((hG q ⟨le_of_lt hqa, le_trans hq.2 (le_max_left _ _)⟩).mono_of_mem_nhdsWithin hn).congr_of_eventuallyEq _ (heG q ⟨le_of_lt hqa, lt_of_le_of_lt hq.2 hR.2⟩)
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const continuous_fst).mem_nhds hqa), self_mem_nhdsWithin] with r hr hs
      exact heG r ⟨le_of_lt hr, lt_of_le_of_lt hs.2 hR.2⟩
  have hw : ∀ t z, 0 ≤ transportedWeight W d t z := by
    intro t z
    have hb : ∀ x : Space, 1 ≤ bracket x := by
      intro x
      apply Real.le_sqrt_of_sq_le
      nlinarith [sq_nonneg ‖x‖]
    have hl : ∀ x : Space, 0 ≤ logWeight (bracket x) := by
      intro x
      unfold logWeight
      linarith [Real.log_nonneg (hb x)]
    unfold transportedWeight spatialWeight momentumWeight gamma
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_trans (by norm_num) (hb _)) _) (Real.rpow_nonneg (hl _) _)) (Real.rpow_nonneg (le_trans (by norm_num) (hb _)) _)
  refine ⟨{
    positive_time := lt_trans (lt_trans ha haT) hTS
    c1 := hC1
    nonneg := ?_
    initial := ?_
    density_integrable := ?_
    field_integrable := ?_
    field_differentiable := ?_
    vlasov := ?_
    weighted := ?_
    field_continuous := ?_
    derivative_continuous := ?_
    field_bounded := ?_ }, ?_⟩
  · intro t ht z
    by_cases htT : t < T
    · rw [show restartJoin a f g t = f t from hleft t ⟨ht.1, htT⟩]
      exact hf.nonneg t ⟨ht.1, htT⟩ z
    · have hat : a ≤ t := le_trans (le_of_lt haT) (le_of_not_gt htT)
      rw [show restartJoin a f g t = g t from hright t ⟨hat, ht.2⟩]
      exact hg.nonneg t ⟨hat, ht.2⟩ z
  · intro z
    exact (congrFun (hleft 0 ⟨le_refl _, lt_trans ha haT⟩) z).trans (hf.initial z)
  · intro t ht x
    by_cases htT : t < T
    · change Integrable (fun p : Space => j t (x,p))
      rw [hleft t ⟨ht.1, htT⟩]
      exact hf.density_integrable t ⟨ht.1, htT⟩ x
    · change Integrable (fun p : Space => j t (x,p))
      have hat : a ≤ t := le_trans (le_of_lt haT) (le_of_not_gt htT)
      rw [hright t ⟨hat, ht.2⟩]
      exact hg.density_integrable t ⟨hat, ht.2⟩ x
  · intro t ht x
    change Integrable (fun y : Space => density j t y • coulomb (x-y))
    by_cases htT : t < T
    · have he : density j t = density f t := by unfold density; rw [hleft t ⟨ht.1, htT⟩]
      rw [he]
      exact hf.field_integrable t ⟨ht.1, htT⟩ x
    · have hat : a ≤ t := le_trans (le_of_lt haT) (le_of_not_gt htT)
      have he : density j t = density g t := by unfold density; rw [hright t ⟨hat, ht.2⟩]
      rw [he]
      exact hg.field_integrable t ⟨hat, ht.2⟩ x
  · intro t ht
    change Differentiable ℝ (electricField j t)
    by_cases htT : t < T
    · rw [field_eq f t (hleft t ⟨ht.1, htT⟩)]
      exact hf.field_differentiable t ⟨ht.1, htT⟩
    · have hat : a ≤ t := le_trans (le_of_lt haT) (le_of_not_gt htT)
      rw [field_eq g t (hright t ⟨hat, ht.2⟩)]
      exact hg.field_differentiable t ⟨hat, ht.2⟩
  · intro t ht x p
    change derivWithin (fun r => j r (x,p)) (Set.Ici 0) t + fderiv ℝ (j t) (x,p) (velocity d p, electricField j t x) = 0
    by_cases htT : t < T
    · have he : (fun r => j r (x,p)) =ᶠ[𝓝[Set.Ici 0] t] (fun r => f r (x,p)) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htT), self_mem_nhdsWithin] with r hr hs
        exact congrFun (hleft r ⟨hs, hr⟩) (x,p)
      rw [he.derivWithin_eq (congrFun (hleft t ⟨ht.1, htT⟩) (x,p)), field_eq f t (hleft t ⟨ht.1, htT⟩), hleft t ⟨ht.1, htT⟩]
      exact hf.vlasov t ⟨ht.1, htT⟩ x p
    · have hat : a < t := lt_of_lt_of_le haT (le_of_not_gt htT)
      have he : (fun r => j r (x,p)) =ᶠ[𝓝 t] (fun r => g r (x,p)) := by
        filter_upwards [Ioi_mem_nhds hat, Iio_mem_nhds ht.2] with r hr hs
        exact congrFun (hright r ⟨le_of_lt hr, hs⟩) (x,p)
      rw [he.derivWithin_eq_of_nhds, field_eq g t (hright t ⟨le_of_lt hat, ht.2⟩), hright t ⟨le_of_lt hat, ht.2⟩]
      rw [derivWithin_of_mem_nhds (Ici_mem_nhds (lt_trans ha hat))]
      have hv := hg.vlasov t ⟨le_of_lt hat, ht.2⟩ x p
      rw [derivWithin_of_mem_nhds (Ici_mem_nhds hat)] at hv
      exact hv
  · intro R hR
    obtain ⟨C, hC, hb⟩ := hf.weighted U ⟨hU0, hUT⟩
    have hmax : max R U ∈ shiftedTimes a S := ⟨le_trans (le_of_lt haU) (le_max_right _ _), max_lt hR.2 (lt_trans hUT hTS)⟩
    obtain ⟨D, hD, hc⟩ := hg.weighted (max R U) hmax
    refine ⟨max C D, le_trans hC (le_max_left _ _), ?_⟩
    intro t ht z
    change firstOrderSize (j t) z ≤ max C D * transportedWeight W d t z
    by_cases htU : t < U
    · rw [hleft t ⟨ht.1, lt_trans htU hUT⟩]
      exact (hb t ⟨ht.1, le_of_lt htU⟩ z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw t z))
    · have hat : a ≤ t := le_trans (le_of_lt haU) (le_of_not_gt htU)
      rw [hright t ⟨hat, lt_of_le_of_lt ht.2 hR.2⟩]
      exact (hc t ⟨hat, le_trans ht.2 (le_max_left _ _)⟩ z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hw t z))
  · intro R hR
    exact patch_cont _ _ _ R hR (hf.field_continuous U ⟨hU0, hUT⟩)
      (hg.field_continuous (max R U) ⟨le_trans (le_of_lt haU) (le_max_right _ _), max_lt hR.2 (lt_trans hUT hTS)⟩)
      (fun q hq => congrFun (field_eq f q.1 (hleft q.1 hq)) q.2)
      (fun q hq => congrFun (field_eq g q.1 (hright q.1 hq)) q.2)
  · intro R hR
    exact patch_cont _ _ _ R hR (hf.derivative_continuous U ⟨hU0, hUT⟩)
      (hg.derivative_continuous (max R U) ⟨le_trans (le_of_lt haU) (le_max_right _ _), max_lt hR.2 (lt_trans hUT hTS)⟩)
      (fun q hq => congrFun (deriv_eq f q.1 (hleft q.1 hq)) q.2)
      (fun q hq => congrFun (deriv_eq g q.1 (hright q.1 hq)) q.2)
  · intro R hR
    obtain ⟨C, hb⟩ := hf.field_bounded U ⟨hU0, hUT⟩
    obtain ⟨D, hc⟩ := hg.field_bounded (max R U) ⟨le_trans (le_of_lt haU) (le_max_right _ _), max_lt hR.2 (lt_trans hUT hTS)⟩
    refine ⟨max C D, ?_⟩
    intro t ht x
    change ‖electricField j t x‖ ≤ max C D ∧ ‖spatialFieldDerivative j t x‖ ≤ max C D
    by_cases htU : t < U
    · rw [field_eq f t (hleft t ⟨ht.1, lt_trans htU hUT⟩), deriv_eq f t (hleft t ⟨ht.1, lt_trans htU hUT⟩)]
      exact ⟨(hb t ⟨ht.1, le_of_lt htU⟩ x).1.trans (le_max_left _ _), (hb t ⟨ht.1, le_of_lt htU⟩ x).2.trans (le_max_left _ _)⟩
    · have hat : a ≤ t := le_trans (le_of_lt haU) (le_of_not_gt htU)
      rw [field_eq g t (hright t ⟨hat, lt_of_le_of_lt ht.2 hR.2⟩), deriv_eq g t (hright t ⟨hat, lt_of_le_of_lt ht.2 hR.2⟩)]
      exact ⟨(hc t ⟨hat, le_trans ht.2 (le_max_left _ _)⟩ x).1.trans (le_max_right _ _), (hc t ⟨hat, le_trans ht.2 (le_max_left _ _)⟩ x).2.trans (le_max_right _ _)⟩
  · intro t ht z
    exact congrFun (hleft t ht) z
end HFM.Evolution.LocalConstruction

section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace HFM.Evolution.LocalConstruction
open HFM.Evolution.ContinuationAux
theorem derivative_growth_majorant (W : Weights) (d : Dynamics)
    (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution) (h₀ : InitialData W f₀)
    (hf : LocalClassical W d f₀ T f) (M : ℝ) (hM : 0 ≤ M)
    (henv : ∀ t ∈ times T, ∀ z,
      f t z ≤ M * transportedWeight W d t z) :
    ∃ C D₀ : ℝ, 0 ≤ C ∧ 1 ≤ D₀ ∧ ∃ D : ℝ → ℝ,
      (∀ t ∈ times T, 1 ≤ D t) ∧ D 0 ≤ D₀ ∧
      (∀ S ∈ times T, AbsolutelyContinuousOnInterval D 0 S) ∧
      (∀ t ∈ times T, ∀ z,
        firstOrderSize (f t) z ≤ C * D t * transportedWeight W d t z) ∧
      (∀ᵐ t ∂(volume.restrict (times T)),
        deriv D t ≤ C * D t * (1 + Real.log (D t))) := by
  classical
  obtain ⟨A, L, hA, hL, htransport⟩ := weighted_derivative_integral_coefficient W d f₀ T f h₀ hf M hM henv
  obtain ⟨K, hK, hfield⟩ := instantaneous_field_log_gradient W d f₀ T f hf M hM henv
  obtain ⟨hbm, hbn, hbdom, hbi⟩ := fieldGradientSup_measurable_locally_integrable W d f₀ T f hf
  let b := fieldGradientSup T f
  let I : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, b u
  let D : ℝ → ℝ := fun t => A * Real.exp (L * (t + I t))
  have hint (S : ℝ) (hS : S ∈ times T) : IntervalIntegrable b volume 0 S :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS.1).mpr (hbi S hS)
  have hIn (t : ℝ) (ht : t ∈ times T) : 0 ≤ I t := by
    exact intervalIntegral.integral_nonneg ht.1 (fun u hu => hbn u ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩)
  have hDone (t : ℝ) (ht : t ∈ times T) : 1 ≤ D t := by
    have he : 1 ≤ Real.exp (L * (t + I t)) := Real.one_le_exp_iff.mpr (by nlinarith [ht.1, hIn t ht])
    dsimp [D]
    nlinarith
  have hbound (t : ℝ) (ht : t ∈ times T) (z : Phase) :
      firstOrderSize (f t) z ≤ D t * transportedWeight W d t z :=
    htransport b hbm hbn hbi hbdom t ht z
  have hbupper (t : ℝ) (ht : t ∈ times T) : b t ≤ K * (1 + Real.log (D t)) := by
    change fieldGradientSup T f t ≤ _
    rw [fieldGradientSup, if_pos ht]
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x, rfl⟩
    exact (hfield t ht (D t) (hDone t ht) (hbound t ht)).2 x
  have expAC {a c : ℝ} {Y : ℝ → ℝ} (hY : AbsolutelyContinuousOnInterval Y a c) :
      AbsolutelyContinuousOnInterval (fun x => Real.exp (Y x)) a c := by
    obtain ⟨B, hB⟩ := hY.exists_bound
    let k : NNReal := ⟨Real.exp B, (Real.exp_pos B).le⟩
    have hk : 0 < (k : ℝ) := Real.exp_pos B
    have hlip : LipschitzOnWith k Real.exp (Set.Iic B) := by
      apply Convex.lipschitzOnWith_of_nnnorm_deriv_le (fun x _ => Real.differentiableAt_exp)
        (fun x hx => ?_) (convex_Iic B)
      change |deriv Real.exp x| ≤ Real.exp B
      rw [Real.deriv_exp, abs_of_pos (Real.exp_pos x)]
      exact Real.exp_le_exp.mpr hx
    have hmem (x : ℝ) (hx : x ∈ Set.uIcc a c) : Y x ∈ Set.Iic B :=
      le_trans (le_abs_self _) (by simpa only [Real.norm_eq_abs] using hB x hx)
    rw [absolutelyContinuousOnInterval_iff] at hY ⊢
    intro ε hε
    obtain ⟨δ,hδ,hh⟩ := hY (ε / k) (div_pos hε hk)
    refine ⟨δ,hδ,fun E hE hlen => ?_⟩
    calc
      _ ≤ ∑ i ∈ Finset.range E.1, (k : ℝ) * dist (Y (E.2 i).1) (Y (E.2 i).2) := by
        apply Finset.sum_le_sum
        intro i hi
        exact hlip.dist_le_mul _ (hmem _ (hE.1 i hi).1) _ (hmem _ (hE.1 i hi).2)
      _ = (k : ℝ) * ∑ i ∈ Finset.range E.1, dist (Y (E.2 i).1) (Y (E.2 i).2) := by
        rw [Finset.mul_sum]
      _ < (k : ℝ) * (ε / k) := mul_lt_mul_of_pos_left (hh E hE hlen) hk
      _ = ε := by field_simp
  have hDAC : ∀ S ∈ times T, AbsolutelyContinuousOnInterval D 0 S := by
    intro S hS
    have hI := (hint S hS).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp [Set.uIcc_of_le hS.1, hS.1])
    have hid : AbsolutelyContinuousOnInterval (fun x : ℝ => x) 0 S :=
      contDiff_id.contDiffOn.absolutelyContinuousOnInterval
    exact (expAC ((hid.add hI).const_mul L)).const_mul A
  have hIder : ∀ᵐ t ∂volume, t ∈ times T → HasDerivAt I (b t) t := by
    have hq : ∀ q : ℚ, ∀ᵐ t ∂volume, (q : ℝ) ∈ times T →
        t ∈ Set.Icc (0 : ℝ) (q : ℝ) → HasDerivAt I (b t) t := by
      intro q
      by_cases hqt : (q : ℝ) ∈ times T
      · filter_upwards [(hint q hqt).ae_hasDerivAt_integral] with t ht _ htu
        exact ht (by simpa [Set.uIcc_of_le hqt.1] using htu) 0
          (show (0 : ℝ) ∈ Set.uIcc 0 (q : ℝ) from by rw [Set.uIcc_of_le hqt.1]; exact ⟨le_rfl, hqt.1⟩)
      · exact Filter.Eventually.of_forall (by simp [hqt])
    filter_upwards [ae_all_iff.mpr hq] with t ht htT
    obtain ⟨q, htq, hqT⟩ := exists_rat_btwn htT.2
    exact ht q ⟨by linarith [htT.1], hqT⟩ ⟨htT.1, htq.le⟩
  let C := L * (1 + K)
  have hC : 1 ≤ C := by dsimp [C]; nlinarith
  refine ⟨C, A, by linarith, hA, D, hDone, ?_, hDAC, ?_, ?_⟩
  · simp [D, I]
  · intro t ht z
    apply (hbound t ht z).trans
    have hsize : 0 ≤ firstOrderSize (f t) z := by unfold firstOrderSize; positivity
    have hp : 0 ≤ D t * transportedWeight W d t z := hsize.trans (hbound t ht z)
    calc
      _ ≤ C * (D t * transportedWeight W d t z) := le_mul_of_one_le_left hp hC
      _ = _ := by ring
  · filter_upwards [ae_restrict_of_ae hIder, self_mem_ae_restrict (show MeasurableSet (times T) from measurableSet_Ico)] with t ht htT
    have hd := ((((hasDerivAt_id t).add (ht htT)).const_mul L).exp).const_mul A
    have heq : deriv D t = L * (1 + b t) * D t := by
      rw [show deriv D t = _ from hd.deriv]
      dsimp [D]
      ring
    rw [heq]
    have hlog : 0 ≤ Real.log (D t) := Real.log_nonneg (hDone t htT)
    have hDpos : 0 ≤ D t := by linarith [hDone t htT]
    have hh := mul_le_mul_of_nonneg_left (hbupper t htT) (mul_nonneg (by linarith : 0 ≤ L) hDpos)
    dsimp [C]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ L) hDpos) hlog]
end HFM.Evolution.LocalConstruction
end
#print axioms HFM.Evolution.LocalConstruction.derivative_growth_majorant

noncomputable section

section reviewed_replay_0
-- REVIEWED MODULE HFM.F06AbsoluteIterationData

open HFM.Evolution.LocalConstruction

namespace HFM.F06

/-- Elapsed-indexed distribution recovered at absolute time a+s. -/
def absolutePull (d : Dynamics) (a : ℝ) (U : Distribution)
    (s : ℝ) (z : Phase) : ℝ :=
  match d with
  | .relativistic => U s z
  | .nonrelativistic => U s (z.1 - (a+s) • z.2, z.2)

/-- E is elapsed-indexed. Clamp elapsed time first, then add the absolute origin.
Both NR occurrences of absolute time use the same b=a+clampTime δ s. -/
def absoluteClampedFixedField (d : Dynamics) (a : ℝ) (E : ℝ → Space → Space)
    (δ s : ℝ) (z : Phase) : Phase :=
  let τ := F04PhaseClamp.clampTime δ s
  let b := a + τ
  match d with
  | .relativistic => (velocity .relativistic z.2, E τ z.1)
  | .nonrelativistic =>
      (-b • E τ (z.1 + b • z.2), E τ (z.1 + b • z.2))

end HFM.F06

end reviewed_replay_0

section reviewed_replay_1
-- REVIEWED MODULE F06AbsoluteIteration

open HFM.Evolution.LocalConstruction

namespace HFM.F06
open HFM.F05 HFM.F04Flow HFM.F03Field HFM.F04PhaseClamp Filter MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- Parameterized L09 only: the common time and all bounds precede origin and datum.
This does not assert the later convergence or shifted classical assembly. -/
theorem uniform_absolute_characteristic_iterates (W : Weights) (d : Dynamics)
    (H M₀ : ℝ) (hH : 0 ≤ H) (hM₀ : 0 ≤ M₀) :
    ∃ (δ M : ℝ) (B L : NNReal), 0 < δ ∧ δ ≤ 1 ∧ 0 ≤ M ∧
      ∀ a ∈ Set.Icc 0 H, ∀ f₀ : Phase → ℝ,
        ContDiff ℝ 1 f₀ → (∀ z, 0 ≤ f₀ z) →
        (∀ z : Phase, |f₀ z| + ‖fderiv ℝ f₀ z‖ ≤
          M₀ * F05WeightLogDisplacement.phaseWeight W z) →
        ∃ (U : ℕ → Distribution) (G : ℕ → F04Flow.GlobalField Phase),
          (∀ (s : ℝ) (z : Phase), U 0 s z = f₀ z) ∧
          ∀ n : ℕ,
            FixedDensityControl W δ M (U n) ∧
            ContDiffOn ℝ 1 (fun q : ℝ × Phase => U n q.1 q.2) (phaseSlab δ) ∧
            (∀ s ∈ Set.Icc 0 δ, ∀ z : Phase, 0 ≤ U n s z) ∧
            (∀ z : Phase, U n 0 z = f₀ z) ∧
            F04PhaseClamp.PrescribedSlab δ
              (electricField (absolutePull d a (U n))) B L ∧
            (∀ (s : ℝ) (z : Phase), (G n).toFun s z =
              absoluteClampedFixedField d a
                (electricField (absolutePull d a (U n))) δ s z) ∧
            (∀ s : ℝ, ContDiff ℝ 1 ((G n).toFun s)) ∧
            Continuous (fun q : ℝ × Phase => fderiv ℝ ((G n).toFun q.1) q.2) ∧
            (∀ (s : ℝ) (z : Phase),
              U (n + 1) s z = prescribedTransport (G n) f₀ s z) := by
  have clampTime_properties (S : ℝ) (hS : 0 ≤ S) :
      Continuous (clampTime S) ∧
      (∀ t : ℝ, clampTime S t ∈ Set.Icc 0 S) ∧
      (∀ t ∈ Set.Icc 0 S, clampTime S t = t) := by
    refine ⟨(continuous_id.max continuous_const).min continuous_const, ?_, ?_⟩
    · intro t
      exact ⟨le_min (le_max_right t 0) hS, min_le_right _ _⟩
    · intro t ht
      simp only [clampTime, max_eq_left ht.1, min_eq_left ht.2]
  let clampedField (E : ℝ → Space → Space) (S t : ℝ) (x : Space) := E (clampTime S t) x
  have clampedField_properties (S : ℝ) (E : ℝ → Space → Space)
      (B L : NNReal) (hE : PrescribedSlab S E B L) :
      Continuous (fun q : ℝ × Space => clampedField E S q.1 q.2) ∧
      (∀ t : ℝ, Differentiable ℝ (clampedField E S t)) ∧
      Continuous (fun q : ℝ × Space => fderiv ℝ (clampedField E S q.1) q.2) ∧
      (∀ t x, ‖clampedField E S t x‖ ≤ (B : ℝ)) ∧
      (∀ t x, ‖fderiv ℝ (clampedField E S t) x‖ ≤ (L : ℝ)) ∧
      (∀ t ∈ Set.Icc 0 S, ∀ x, clampedField E S t x = E t x) := by
    have hc := clampTime_properties S hE.nonneg
    have hmap : Continuous (fun q : ℝ × Space => (clampTime S q.1, q.2)) :=
      (hc.1.comp continuous_fst).prodMk continuous_snd
    have hrange : ∀ q : ℝ × Space, (clampTime S q.1, q.2) ∈ slab S := by
      intro q
      exact hc.2.1 q.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hE.continuous.comp_continuous hmap hrange
    · intro t
      exact hE.spatial_differentiable _ (hc.2.1 t)
    · exact hE.derivative_continuous.comp_continuous hmap hrange
    · intro t x
      exact hE.field_bound _ (hc.2.1 t) x
    · intro t x
      exact hE.derivative_bound _ (hc.2.1 t) x
    · intro t ht x
      unfold clampedField
      rw [hc.2.2 t ht]
  let DensityFamilyControl (W : Weights) (H M G : ℝ) (ρ : ℝ → Space → ℝ) : Prop :=
    (∀ t ∈ Set.Icc 0 H, F03Field.DensityControl W M (ρ t)) ∧
    ContinuousOn (fun q : ℝ × Space => ρ q.1 q.2) (slab H) ∧
    ContinuousOn (fun q : ℝ × Space => fderiv ℝ (ρ q.1) q.2) (slab H) ∧
    (∀ t ∈ Set.Icc 0 H, ∀ x : Space, ‖fderiv ℝ (ρ t) x‖ ≤ G)
  have field_parameter_regular (W : Weights) (H M G : ℝ)
      (hH : 0 ≤ H) (hM : 0 ≤ M) (hG : 0 ≤ G) :
      ∃ B L : NNReal, ∀ ρ : ℝ → Space → ℝ,
        DensityFamilyControl W H M G ρ →
        F04PhaseClamp.PrescribedSlab H (fun t => F03Field.field (ρ t)) B L ∧
        ∀ t ∈ Set.Icc 0 H,
          ContDiff ℝ 1 (F03Field.field (ρ t)) ∧
          ∀ x : Space, Integrable (fun y : Space => ρ t y • coulomb (x - y)) := by
    obtain ⟨A, hA, hlog⟩ := F03Field.field_gradient_log_bound W M hM
    let D : ℝ := 8 * Real.pi * ∫ r in Set.Ici (0 : ℝ), spatialProfile W r
    let B : NNReal := ⟨M * |D|, mul_nonneg hM (abs_nonneg D)⟩
    let L : NNReal := ⟨A * (1 + Real.log (1 + G)), by
      apply mul_nonneg hA.le
      linarith [Real.log_nonneg (show 1 ≤ 1 + G by linarith)]⟩
    refine ⟨B, L, ?_⟩
    intro ρ hρ
    have hspatial (t : ℝ) (ht : t ∈ Set.Icc 0 H) :
        ContDiff ℝ 1 (F03Field.field (ρ t)) :=
      (F03Field.field_principal_value W M (ρ t) (hρ.1 t ht)).1
    have hbr1 (x : Space) : 1 ≤ bracket x := by
      unfold bracket
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])
    have hbrpos (x : Space) : 0 < bracket x := lt_of_lt_of_le zero_lt_one (hbr1 x)
    have hbrnorm (x : Space) : ‖x‖ ≤ bracket x := by
      unfold bracket
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])
    have hwle (x : Space) : spatialWeight W x ≤ bracket x ^ (-W.a) := by
      have hl : 1 ≤ logWeight (bracket x) := by
        unfold logWeight
        linarith [Real.log_nonneg (hbr1 x)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (hbrpos x).le _)
        (Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr W.sigma_nonneg))
    have hw1 (x : Space) : spatialWeight W x ≤ 1 :=
      (hwle x).trans (Real.rpow_le_one_of_one_le_of_nonpos (hbr1 x) (by linarith [W.a_gt]))
    have hshift (R : ℝ) (hR : 0 ≤ R) (x : Space) (hx : ‖x‖ ≤ R) (z : Space) :
        spatialWeight W (x-z) ≤ (R+2)^W.a * bracket z ^ (-W.a) := by
      have hRp : 0 < R+2 := by linarith
      have hgeom : bracket z ≤ (R+2) * bracket (x-z) := by
        have hb := sqrt_one_add_norm_sq_le z
        have hn := norm_sub_le_norm_sub_add_norm_sub (0 : Space) x z
        simp only [zero_sub, norm_neg] at hn
        have h1 := hbr1 (x-z)
        have h2 := hbrnorm (x-z)
        change bracket z ≤ _ at hb
        nlinarith only [hb, hn, hx, h1, h2, mul_nonneg (show 0 ≤ R+1 by linarith) (show 0 ≤ bracket (x-z)-1 by linarith)]
      have hdiv : bracket z / (R+2) ≤ bracket (x-z) := by
        apply (div_le_iff₀ hRp).mpr
        nlinarith only [hgeom]
      calc
        _ ≤ bracket (x-z)^(-W.a) := hwle _
        _ ≤ (bracket z / (R+2))^(-W.a) :=
          Real.rpow_le_rpow_of_nonpos (div_pos (hbrpos z) hRp) hdiv (by linarith [W.a_gt])
        _ = _ := by
          rw [Real.div_rpow (hbrpos z).le hRp.le, Real.rpow_neg hRp.le, div_inv_eq_mul]
          ring
    have hkinv (z : Space) (hz : 1 ≤ ‖z‖) (k : ℕ) :
        (‖z‖ ^ k)⁻¹ ≤ (2 : ℝ)^k * (bracket z ^ k)⁻¹ := by
      have hn : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz
      have hb : bracket z ≤ 2 * ‖z‖ := by
        have hh := sqrt_one_add_norm_sq_le z
        change bracket z ≤ _ at hh
        linarith only [hh, hz]
      have hp := pow_le_pow_left₀ (hbrpos z).le hb k
      rw [mul_pow] at hp
      have hh : 1 / ‖z‖^k ≤ (2:ℝ)^k / bracket z^k := by
        apply (div_le_div_iff₀ (pow_pos hn k) (pow_pos (hbrpos z) k)).mpr
        simpa using hp
      simpa only [div_eq_mul_inv, one_mul] using hh
    have hKmeas : Measurable coulomb := by unfold coulomb; fun_prop
    have hrhoM (t : ℝ) (ht : t ∈ Set.Icc 0 H) (y : Space) : |ρ t y| ≤ M := by
      exact ((hρ.1 t ht).envelope y).trans (by nlinarith only [mul_le_mul_of_nonneg_left (hw1 y) hM])
    have hnearKernel : IntegrableOn (fun z : Space => (‖z‖ ^ 2)⁻¹) (Metric.ball 0 1) := by
      apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2)
        (by simp [Space]) (by norm_num [Space]) ?_ (by fun_prop)
      filter_upwards [] with z
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
        one_mul, Real.rpow_neg (norm_nonneg _), Real.rpow_two]
    have hparameter (z : Space) : ContinuousOn (fun q : ℝ × Space => ρ q.1 (q.2-z)) (slab H) := by
      have hc : Continuous (fun q : ℝ × Space => (q.1, q.2-z)) := by fun_prop
      exact hρ.2.1.comp hc.continuousOn (fun _ hq => hq)
    have hfieldcont : ContinuousOn (fun q : ℝ × Space => F03Field.field (ρ q.1) q.2) (slab H) := by
      let N : Set Space := Metric.ball 0 1
      let O : Set Space := {z | 1 ≤ ‖z‖}
      have hO : MeasurableSet O := (isClosed_le continuous_const continuous_norm).measurableSet
      have hn : ContinuousOn (fun q : ℝ × Space => ∫ z in N, ρ q.1 (q.2-z) • coulomb z) (slab H) := by
        apply continuousOn_of_dominated (bound := fun z : Space => M * (‖z‖^2)⁻¹)
        · intro q hq
          exact (((hρ.1 q.1 hq).c1.continuous.comp (continuous_const.sub continuous_id)).measurable.smul hKmeas).aestronglyMeasurable
        · intro q hq
          filter_upwards [] with z
          rw [norm_smul, Real.norm_eq_abs, F03Kernel.norm_coulomb]
          exact mul_le_mul_of_nonneg_right (hrhoM q.1 hq (q.2-z)) (inv_nonneg.mpr (sq_nonneg _))
        · exact hnearKernel.const_mul M
        · exact Filter.Eventually.of_forall (fun z => (hparameter z).smul continuousOn_const)
      have hrepr (q : ℝ × Space) (hq : q ∈ slab H) :
          F03Field.field (ρ q.1) q.2 = (∫ z in N, ρ q.1 (q.2-z) • coulomb z) +
            (∫ z in O, ρ q.1 (q.2-z) • coulomb z) := by
        have hi := (F03Field.field_absolute_convergence W M (ρ q.1) (hρ.1 q.1 hq) q.2).comp_sub_left q.2
        simp only [sub_sub_cancel] at hi
        have he : F03Field.field (ρ q.1) q.2 = ∫ z : Space, ρ q.1 (q.2-z) • coulomb z := by
          simpa only [F03Field.field, sub_sub_cancel] using
            (integral_sub_left_eq_self (fun y : Space => ρ q.1 y • coulomb (q.2-y)) volume q.2).symm
        have heO : O = Nᶜ := by
          ext z
          simp only [O, N, Set.mem_ofPred_eq, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
        rw [he, heO]
        exact (integral_add_compl (show MeasurableSet N from measurableSet_ball) hi).symm
      intro q₀ hq₀
      let R : ℝ := ‖q₀.2‖ + 1
      have hR : 0 ≤ R := by dsimp [R]; positivity
      let S : Set (ℝ × Space) := slab H ∩ {q | ‖q.2‖ < R}
      have hs : S ∈ 𝓝[slab H] q₀ := by
        have hh : {q : ℝ × Space | ‖q.2‖ < R} ∈ 𝓝 q₀ :=
          (isOpen_lt continuous_snd.norm continuous_const).mem_nhds (by dsimp [R]; linarith)
        exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hh)
      have hqS : q₀ ∈ S := ⟨hq₀, by dsimp [R]; linarith⟩
      have hpow : Integrable (fun z : Space => bracket z ^ (-(W.a+2))) := by
        have hd : (Module.finrank ℝ Space : ℝ) < W.a+2 := by simpa [Space] using (show 3 < W.a+2 by linarith [W.a_gt])
        convert integrable_rpow_neg_one_add_norm_sq (μ := volume) hd using 1
        funext z
        exact (Real.rpow_div_two_eq_sqrt (-(W.a+2)) (by positivity)).symm
      have ho : ContinuousOn (fun q : ℝ × Space => ∫ z in O, ρ q.1 (q.2-z) • coulomb z) S := by
        apply continuousOn_of_dominated (bound := fun z : Space => (4*M*(R+2)^W.a) * bracket z^(-(W.a+2)))
        · intro q hq
          exact (((hρ.1 q.1 hq.1).c1.continuous.comp (continuous_const.sub continuous_id)).measurable.smul hKmeas).aestronglyMeasurable
        · intro q hq
          filter_upwards [ae_restrict_mem hO] with z hz
          rw [norm_smul, Real.norm_eq_abs, F03Kernel.norm_coulomb]
          have henv := ((hρ.1 q.1 hq.1).envelope (q.2-z)).trans
            (mul_le_mul_of_nonneg_left (hshift R hR q.2 hq.2.le z) hM)
          calc
            _ ≤ (M*((R+2)^W.a * bracket z^(-W.a))) * (4*(bracket z^2)⁻¹) :=
              mul_le_mul henv (by simpa only [show (2:ℝ)^2 = 4 by norm_num] using hkinv z hz 2) (inv_nonneg.mpr (sq_nonneg _))
                (mul_nonneg hM (mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ R+2) _) (Real.rpow_nonneg (hbrpos z).le _)))
            _ = _ := by
              rw [show -(W.a+2) = -W.a + -(2:ℝ) by ring, Real.rpow_add (hbrpos z), Real.rpow_neg (hbrpos z).le (2:ℝ), Real.rpow_two]
              ring
        · exact (hpow.const_mul (4*M*(R+2)^W.a)).integrableOn
        · exact Filter.Eventually.of_forall (fun z => ((hparameter z).mono (Set.inter_subset_left)).smul continuousOn_const)
      have hc := (hn.mono Set.inter_subset_left).add ho
      have hcf : ContinuousOn (fun q : ℝ × Space => F03Field.field (ρ q.1) q.2) S := by
        apply hc.congr
        intro q hq
        exact hrepr q hq.1
      exact (hcf q₀ hqS).mono_of_mem_nhdsWithin hs
    have hDKmeas : Measurable F03Kernel.coulombDerivative := by
      have hk : Continuous (fun z : Space => InnerProductSpace.rankOne ℝ z z) := by
        simp_rw [InnerProductSpace.rankOne_def]
        exact (ContinuousLinearMap.smulRightL ℝ Space Space).continuous₂.comp₂
          (innerSL ℝ).continuous continuous_id
      unfold F03Kernel.coulombDerivative
      exact ((measurable_norm.pow_const 3).inv.smul measurable_const).sub
        ((measurable_const.mul (measurable_norm.pow_const 5).inv).smul hk.measurable)
    have hnearBound (t : ℝ) (ht : t ∈ Set.Icc 0 H) (x z : Space) :
        ‖(ρ t (x-z)-ρ t x) • F03Kernel.coulombDerivative z‖ ≤ (4*G) * (‖z‖^2)⁻¹ := by
      by_cases hz : z = 0
      · simp [hz]
        apply ContinuousLinearMap.ext
        intro v
        change (0 : ℝ) • (F03Kernel.coulombDerivative 0 v) = 0
        exact zero_smul ℝ _
      have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hdif : |ρ t (x-z)-ρ t x| ≤ G * ‖z‖ := by
        have h := (convex_univ : Convex ℝ (Set.univ : Set Space)).norm_image_sub_le_of_norm_fderiv_le
          (fun y _ => (hρ.1 t ht).c1.differentiable (by norm_num) y)
          (fun y _ => hρ.2.2.2 t ht y) (Set.mem_univ x) (Set.mem_univ (x-z))
        simpa only [Real.norm_eq_abs, sub_sub_cancel_left, norm_neg] using h
      rw [norm_smul, Real.norm_eq_abs]
      calc
        _ ≤ (G*‖z‖) * (4*(‖z‖^3)⁻¹) := mul_le_mul hdif
          (F03Kernel.norm_coulombDerivative_le z hz) (norm_nonneg _)
          (mul_nonneg hG (norm_nonneg _))
        _ = _ := by field_simp
    have hnearIntegrable (t : ℝ) (ht : t ∈ Set.Icc 0 H) (x : Space) :
        IntegrableOn (fun z : Space => (ρ t (x-z)-ρ t x) • F03Kernel.coulombDerivative z) {z | ‖z‖ < 1} := by
      have hN : {z : Space | ‖z‖ < 1} = Metric.ball 0 1 := by ext z; simp [Metric.mem_ball, dist_zero_right]
      rw [hN]
      apply (hnearKernel.const_mul (4*G)).mono'
      · exact ((((hρ.1 t ht).c1.continuous.comp (continuous_const.sub continuous_id)).measurable.sub measurable_const).smul hDKmeas).aestronglyMeasurable
      · exact Filter.Eventually.of_forall (hnearBound t ht x)
    have hgradrepr (t : ℝ) (ht : t ∈ Set.Icc 0 H) (x : Space) :
        fderiv ℝ (F03Field.field (ρ t)) x =
          (∫ z : Space in {z | ‖z‖ < 1}, (ρ t (x-z)-ρ t x) • F03Kernel.coulombDerivative z) +
          (∫ z : Space in {z | 1 ≤ ‖z‖}, ρ t (x-z) • F03Kernel.coulombDerivative z) +
          ((4*Real.pi/3)*ρ t x) • ContinuousLinearMap.id ℝ Space := by
      let τ : Space → ℝ := fun z => ρ t (x-z)
      let N : Set Space := {z | ‖z‖ < 1}
      let O : Set Space := {z | 1 ≤ ‖z‖}
      let T : ℝ → Set Space := fun δ => {z | δ < ‖z‖}
      let A : ℝ → Set Space := fun δ => {z : Space | δ < ‖z‖ ∧ ‖z‖ < 1}
      have hpv := F03Field.field_principal_value W M (ρ t) (hρ.1 t ht)
      have hn : IntegrableOn (renormalizedTestKernel τ) N := by
        change IntegrableOn (fun z => (ρ t (x-z)-ρ t (x-0)) • F03Kernel.coulombDerivative z) N
        simpa only [N, sub_zero] using hnearIntegrable t ht x
      have ho : IntegrableOn (fun z => τ z • F03Kernel.coulombDerivative z) O :=
        (hpv.2.1 x (1/2) (by norm_num)).mono_set (fun z hz => by change (1:ℝ)/2 < ‖z‖; exact lt_of_lt_of_le (by norm_num) hz)
      have hO : MeasurableSet O := (isClosed_le continuous_const continuous_norm).measurableSet
      have hT (δ : ℝ) : MeasurableSet (T δ) := (isOpen_lt continuous_const continuous_norm).measurableSet
      have hAi (δ : ℝ) : IntegrableOn (renormalizedTestKernel τ) (A δ) :=
        hn.mono_set (fun _ h => h.2)
      have hid (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
          truncatedGradient (ρ t) δ x =
            (∫ z in A δ, renormalizedTestKernel τ z) +
            (∫ z in O, τ z • F03Kernel.coulombDerivative z) := by
        have hcan := kernel_annulus_cancellation δ 1 hδ hδ1
        have ha : IntegrableOn (fun z => τ z • F03Kernel.coulombDerivative z) (A δ) := by
          apply ((hAi δ).add (hcan.1.smul (τ 0))).congr
          filter_upwards [] with z
          simp only [Pi.add_apply, Pi.smul_apply, renormalizedTestKernel]
          apply ContinuousLinearMap.ext
          intro v
          change (τ z - τ 0) • (F03Kernel.coulombDerivative z v) +
            τ 0 • (F03Kernel.coulombDerivative z v) = τ z • (F03Kernel.coulombDerivative z v)
          module
        have he : (∫ z in A δ, τ z • F03Kernel.coulombDerivative z) =
            ∫ z in A δ, renormalizedTestKernel τ z := by
          calc
            _ = ∫ z in A δ, renormalizedTestKernel τ z + τ 0 • F03Kernel.coulombDerivative z := by
              apply integral_congr_ae
              filter_upwards [] with z
              rw [renormalizedTestKernel]
              apply ContinuousLinearMap.ext
              intro v
              change τ z • (F03Kernel.coulombDerivative z v) =
                (τ z - τ 0) • (F03Kernel.coulombDerivative z v) + τ 0 • (F03Kernel.coulombDerivative z v)
              module
            _ = _ := by
              rw [integral_add (f := renormalizedTestKernel τ) (g := fun z => τ 0 • F03Kernel.coulombDerivative z) (hAi δ) (hcan.1.smul (τ 0)), integral_smul, hcan.2]
              simp
        have heT : T δ = A δ ∪ O := by
          ext z
          dsimp [T, A, O]
          constructor
          · intro hz
            by_cases hz1 : ‖z‖ < 1
            · exact Or.inl ⟨hz, hz1⟩
            · exact Or.inr (le_of_not_gt hz1)
          · rintro (h | h)
            · exact h.1
            · exact hδ1.trans_le h
        have hdis : Disjoint (A δ) O := by
          apply Set.disjoint_left.mpr
          intro z hz hzO
          exact (not_lt_of_ge hzO) hz.2
        change (∫ z in T δ, τ z • F03Kernel.coulombDerivative z) = _
        rw [heT, setIntegral_union hdis hO ha ho, he]
      have hnear : Tendsto (fun δ : ℝ => ∫ z in A δ, renormalizedTestKernel τ z)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (∫ z in N, renormalizedTestKernel τ z)) := by
        have hh := tendsto_integral_filter_of_dominated_convergence
          (l := nhdsWithin 0 (Set.Ioi 0)) (μ := volume.restrict N) (fun z => ‖renormalizedTestKernel τ z‖)
          (F := fun δ : ℝ => (T δ).indicator (renormalizedTestKernel τ))
          (f := renormalizedTestKernel τ)
          (Filter.Eventually.of_forall (fun δ => hn.aestronglyMeasurable.indicator (hT δ)))
          (Filter.Eventually.of_forall (fun δ => Filter.Eventually.of_forall (fun z =>
            norm_indicator_le_norm_self _ _))) hn.norm
          (by
            filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : Space))] with z hz
            have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
            apply tendsto_const_nhds.congr'
            filter_upwards [(eventually_lt_nhds hp).filter_mono nhdsWithin_le_nhds] with δ hδ
            rw [Set.indicator_of_mem (show z ∈ T δ from hδ)])
        have he (δ : ℝ) : N ∩ T δ = A δ := by
          ext z
          exact and_comm
        simp_rw [setIntegral_indicator (hT _), he] at hh
        exact hh
      have hlim : Tendsto (fun δ : ℝ => truncatedGradient (ρ t) δ x + localTerm (ρ t) x)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((∫ z in N, renormalizedTestKernel τ z) +
            (∫ z in O, τ z • F03Kernel.coulombDerivative z) +
            ((4*Real.pi/3)*ρ t x) • ContinuousLinearMap.id ℝ Space)) := by
        apply ((hnear.add_const (∫ z in O, τ z • F03Kernel.coulombDerivative z)).add_const
          (((4*Real.pi/3)*ρ t x) • ContinuousLinearMap.id ℝ Space)).congr'
        filter_upwards [self_mem_nhdsWithin,
          (eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with δ hδ hδ1
        rw [hid δ hδ hδ1]
        rfl
      simpa only [N, O, τ, renormalizedTestKernel, sub_zero] using tendsto_nhds_unique (hpv.2.2 x) hlim
    have hgradcont : ContinuousOn (fun q : ℝ × Space => fderiv ℝ (F03Field.field (ρ q.1)) q.2) (slab H) := by
      let N : Set Space := {z | ‖z‖ < 1}
      let O : Set Space := {z | 1 ≤ ‖z‖}
      have hO : MeasurableSet O := (isClosed_le continuous_const continuous_norm).measurableSet
      have hn : ContinuousOn (fun q : ℝ × Space => ∫ z in N,
          (ρ q.1 (q.2-z)-ρ q.1 q.2) • F03Kernel.coulombDerivative z) (slab H) := by
        apply continuousOn_of_dominated (bound := fun z : Space => (4*G) * (‖z‖^2)⁻¹)
        · intro q hq
          exact ((((hρ.1 q.1 hq).c1.continuous.comp (continuous_const.sub continuous_id)).measurable.sub measurable_const).smul hDKmeas).aestronglyMeasurable
        · intro q hq
          exact Filter.Eventually.of_forall (hnearBound q.1 hq q.2)
        · have hN : N = Metric.ball 0 1 := by ext z; simp [N, Metric.mem_ball, dist_zero_right]
          rw [hN]
          exact hnearKernel.const_mul (4*G)
        · exact Filter.Eventually.of_forall (fun z => ((hparameter z).sub hρ.2.1).smul continuousOn_const)
      have hl : ContinuousOn (fun q : ℝ × Space => ((4*Real.pi/3)*ρ q.1 q.2) •
          ContinuousLinearMap.id ℝ Space) (slab H) :=
        (continuousOn_const.mul hρ.2.1).smul continuousOn_const
      intro q₀ hq₀
      let R : ℝ := ‖q₀.2‖ + 1
      have hR : 0 ≤ R := by dsimp [R]; positivity
      let S : Set (ℝ × Space) := slab H ∩ {q | ‖q.2‖ < R}
      have hs : S ∈ 𝓝[slab H] q₀ := by
        have hh : {q : ℝ × Space | ‖q.2‖ < R} ∈ 𝓝 q₀ :=
          (isOpen_lt continuous_snd.norm continuous_const).mem_nhds (by dsimp [R]; linarith)
        exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hh)
      have hqS : q₀ ∈ S := ⟨hq₀, by dsimp [R]; linarith⟩
      have hpow : Integrable (fun z : Space => bracket z ^ (-(W.a+3))) := by
        have hd : (Module.finrank ℝ Space : ℝ) < W.a+3 := by simpa [Space] using (show 3 < W.a+3 by linarith [W.a_gt])
        convert integrable_rpow_neg_one_add_norm_sq (μ := volume) hd using 1
        funext z
        exact (Real.rpow_div_two_eq_sqrt (-(W.a+3)) (by positivity)).symm
      have ho : ContinuousOn (fun q : ℝ × Space => ∫ z in O, ρ q.1 (q.2-z) • F03Kernel.coulombDerivative z) S := by
        apply continuousOn_of_dominated (bound := fun z : Space => (32*M*(R+2)^W.a) * bracket z^(-(W.a+3)))
        · intro q hq
          exact (((hρ.1 q.1 hq.1).c1.continuous.comp (continuous_const.sub continuous_id)).measurable.smul hDKmeas).aestronglyMeasurable
        · intro q hq
          filter_upwards [ae_restrict_mem hO] with z hz
          have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hz)
          have hdk : ‖F03Kernel.coulombDerivative z‖ ≤ 32*(bracket z^3)⁻¹ := by
            calc
              _ ≤ 4*(‖z‖^3)⁻¹ := F03Kernel.norm_coulombDerivative_le z hz0
              _ ≤ 4*(8*(bracket z^3)⁻¹) := mul_le_mul_of_nonneg_left
                (by simpa only [show (2:ℝ)^3 = 8 by norm_num] using hkinv z hz 3) (by norm_num)
              _ = _ := by ring
          rw [norm_smul, Real.norm_eq_abs]
          have henv := ((hρ.1 q.1 hq.1).envelope (q.2-z)).trans
            (mul_le_mul_of_nonneg_left (hshift R hR q.2 hq.2.le z) hM)
          calc
            _ ≤ (M*((R+2)^W.a * bracket z^(-W.a))) * (32*(bracket z^3)⁻¹) :=
              mul_le_mul henv hdk (norm_nonneg _)
                (mul_nonneg hM (mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ R+2) _) (Real.rpow_nonneg (hbrpos z).le _)))
            _ = _ := by
              rw [show -(W.a+3) = -W.a + -(3:ℝ) by ring, Real.rpow_add (hbrpos z), Real.rpow_neg (hbrpos z).le (3:ℝ)]
              rw [Real.rpow_ofNat]
              ring
        · exact (hpow.const_mul (32*M*(R+2)^W.a)).integrableOn
        · exact Filter.Eventually.of_forall (fun z => ((hparameter z).mono (Set.inter_subset_left)).smul continuousOn_const)
      have hc := ((hn.mono Set.inter_subset_left).add ho).add (hl.mono Set.inter_subset_left)
      have hcf : ContinuousOn (fun q : ℝ × Space => fderiv ℝ (F03Field.field (ρ q.1)) q.2) S := by
        apply hc.congr
        intro q hq
        exact hgradrepr q.1 hq.1 q.2
      exact (hcf q₀ hqS).mono_of_mem_nhdsWithin hs
    have hfieldbound (t : ℝ) (ht : t ∈ Set.Icc 0 H) (x : Space) :
        ‖F03Field.field (ρ t) x‖ ≤ (B : ℝ) := by
      have hi := (spatialWeight_coulomb_majorant W x).1.const_mul M
      have hh := norm_integral_le_of_norm_le (f := fun y : Space => ρ t y • coulomb (x-y)) hi
        (Filter.Eventually.of_forall (fun y => by
          rw [norm_smul, Real.norm_eq_abs, F03Kernel.norm_coulomb]
          have hh := mul_le_mul_of_nonneg_right ((hρ.1 t ht).envelope y)
            (inv_nonneg.mpr (sq_nonneg ‖x-y‖))
          simpa only [div_eq_mul_inv, mul_assoc] using hh))
      change ‖∫ y : Space, ρ t y • coulomb (x-y)‖ ≤ _
      rw [integral_const_mul] at hh
      exact hh.trans ((mul_le_mul_of_nonneg_left (spatialWeight_coulomb_majorant W x).2 hM).trans
        (mul_le_mul_of_nonneg_left (le_abs_self D) hM))
    have hgradbound (t : ℝ) (ht : t ∈ Set.Icc 0 H) (x : Space) :
        ‖fderiv ℝ (F03Field.field (ρ t)) x‖ ≤ (L : ℝ) := by
      have hc := hρ.1 t ht
      have hgn : F03Field.gradientNorm (ρ t) ≤ G := csSup_le (Set.range_nonempty _)
        (by rintro _ ⟨y, rfl⟩; exact hρ.2.2.2 t ht y)
      have hgn0 : 0 ≤ F03Field.gradientNorm (ρ t) :=
        (norm_nonneg (fderiv ℝ (ρ t) 0)).trans (le_csSup hc.gradient_bounded ⟨0, rfl⟩)
      have hl := Real.log_le_log (show 0 < 1 + F03Field.gradientNorm (ρ t) by linarith)
        (show 1 + F03Field.gradientNorm (ρ t) ≤ 1 + G by linarith)
      exact (hlog (ρ t) hc x).trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) hl) hA.le)
    exact ⟨⟨hH, hfieldcont, fun t ht => (hspatial t ht).differentiable (by norm_num),
        hgradcont, hfieldbound, hgradbound⟩,
      fun t ht => ⟨hspatial t ht, F03Field.field_absolute_convergence W M (ρ t) (hρ.1 t ht)⟩⟩
  have density_spatial_regular (W : Weights) (H M : ℝ) (hH : 0 ≤ H)
      (d : Dynamics) (F : Distribution) (hF : FixedDensityControl W H M F) :
      ∀ t ∈ Set.Icc 0 H,
        ContDiff ℝ 1 (density (physicalPull d F) t) ∧
        ∀ x : Space,
          Integrable (fun p : Space => physicalPull d F t (x, p)) ∧
          Integrable (fun p : Space => physicalSpatialDerivative d F t x p) ∧
          HasFDerivAt (density (physicalPull d F) t)
            (∫ p : Space, physicalSpatialDerivative d F t x p) x ∧
          fderiv ℝ (density (physicalPull d F) t) x =
            ∫ p : Space, physicalSpatialDerivative d F t x p := by
    have hbr1 (x : Space) : 1 ≤ bracket x := by
      unfold bracket
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith [sq_nonneg ‖x‖]
    have hbrp (x : Space) : 0 < bracket x := lt_of_lt_of_le zero_lt_one (hbr1 x)
    have hsp (x : Space) : spatialWeight W x ≤ 1 := by
      have hlog : 1 ≤ logWeight (bracket x) := by
        dsimp [logWeight]
        linarith [Real.log_nonneg (hbr1 x)]
      have h1 := Real.rpow_le_one_of_one_le_of_nonpos (hbr1 x)
        (by linarith [W.a_gt] : -W.a ≤ 0)
      have h2 := Real.rpow_le_one_of_one_le_of_nonpos hlog (neg_nonpos.mpr W.sigma_nonneg)
      exact mul_le_one₀ h1 (by positivity) h2
    have hweight (z : Phase) : F05WeightLogDisplacement.phaseWeight W z ≤ bracket z.2^(-W.b) := by
      exact (mul_le_mul_of_nonneg_right (hsp z.1) (Real.rpow_nonneg (hbrp _).le _)).trans_eq (one_mul _)
    have hw : Integrable (fun p : Space => M * bracket p ^ (-W.b)) := by
      have hd : (Module.finrank ℝ Space : ℝ) < W.b := by simpa [Space] using W.b_gt
      have hi : Integrable (fun p : Space => bracket p ^ (-W.b)) := by
        convert integrable_rpow_neg_one_add_norm_sq (μ := volume) hd using 1
        funext p
        exact (Real.rpow_div_two_eq_sqrt (-W.b) (by positivity)).symm
      exact hi.const_mul M
    intro t ht
    let Q : Phase → Phase := fun z => match d with
      | .relativistic => z
      | .nonrelativistic => (z.1-t • z.2,z.2)
    have hQ : Continuous Q := by cases d <;> dsimp [Q] <;> fun_prop
    have hC : ContDiff ℝ 1 (F t) := hF.c1 t ht
    have hG : ContDiff ℝ 1 (physicalPull d F t) := by
      cases d
      · exact hC
      · exact hC.comp (by fun_prop)
    let i := ContinuousLinearMap.inl ℝ Space Space
    have hslice (x p : Space) : HasFDerivAt (fun y : Space => physicalPull d F t (y,p))
        ((fderiv ℝ (F t) (Q (x,p))).comp i) x := by
      have hd : HasFDerivAt (F t) (fderiv ℝ (F t) (Q (x,p))) (Q (x,p)) :=
        (hC.differentiable (by norm_num) _).hasFDerivAt
      have hinner : HasFDerivAt (fun y : Space => Q (y,p)) i x := by
        cases d <;> dsimp [Q]
        · exact (hasFDerivAt_id x).prodMk (hasFDerivAt_const p x)
        · convert ((hasFDerivAt_id x).sub_const (t • p)).prodMk (hasFDerivAt_const p x) using 1
          all_goals rfl
      convert hd.comp x hinner using 1
      all_goals first | rfl | (funext y; cases d <;> rfl)
    have hD (x p : Space) : physicalSpatialDerivative d F t x p =
        (fderiv ℝ (F t) (Q (x,p))).comp i := (hslice x p).fderiv
    have hDcont : Continuous (fun q : Phase => physicalSpatialDerivative d F t q.1 q.2) := by
      simp_rw [hD]
      exact ((contDiff_one_iff_fderiv.mp hC).2.comp hQ).clm_comp continuous_const
    have hval (x p : Space) : ‖physicalPull d F t (x,p)‖ ≤ M*bracket p^(-W.b) := by
      have hh := (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (F t) (Q (x,p))))).trans (hF.bound t ht (Q (x,p)))
      have hq : (Q (x,p)).2 = p := by cases d <;> rfl
      have hv : physicalPull d F t (x,p) = F t (Q (x,p)) := by cases d <;> rfl
      rw [Real.norm_eq_abs, hv]
      exact hh.trans ((mul_le_mul_of_nonneg_left (hweight _) hF.mass_nonneg).trans_eq (by rw [hq]))
    have hnorm (x p : Space) : ‖physicalSpatialDerivative d F t x p‖ ≤ M*bracket p^(-W.b) := by
      rw [hD]
      have hh := (le_add_of_nonneg_left (abs_nonneg (F t (Q (x,p))))).trans (hF.bound t ht (Q (x,p)))
      have hq : (Q (x,p)).2 = p := by cases d <;> rfl
      calc
        _ ≤ ‖fderiv ℝ (F t) (Q (x,p))‖ * ‖i‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ (F t) (Q (x,p))‖ := mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ Space Space)
        _ ≤ M*bracket p^(-W.b) := hh.trans ((mul_le_mul_of_nonneg_left (hweight _) hF.mass_nonneg).trans_eq (by rw [hq]))
    have hmeas (x : Space) : AEStronglyMeasurable (fun p : Space => physicalPull d F t (x,p)) :=
      (hG.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hdmeas (x : Space) : AEStronglyMeasurable (physicalSpatialDerivative d F t x) :=
      (hDcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hvi (x : Space) : Integrable (fun p : Space => physicalPull d F t (x,p)) :=
      hw.mono' (hmeas x) (Filter.Eventually.of_forall (hval x))
    have hdi (x : Space) : Integrable (physicalSpatialDerivative d F t x) :=
      hw.mono' (hdmeas x) (Filter.Eventually.of_forall (hnorm x))
    have hdensity (x : Space) : HasFDerivAt (density (physicalPull d F) t)
        (∫ p : Space, physicalSpatialDerivative d F t x p) x := by
      apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) (Filter.univ_mem)
        (Filter.Eventually.of_forall hmeas) (hvi x) (hdmeas x)
        (Filter.Eventually.of_forall (fun p y _ => hnorm y p)) hw
      filter_upwards [] with p y hy
      rw [hD]
      exact hslice y p
    have hci : Continuous (fun x : Space => ∫ p : Space, physicalSpatialDerivative d F t x p) := by
      apply continuous_of_dominated hdmeas
        (fun x => Filter.Eventually.of_forall (hnorm x)) hw
      filter_upwards [] with p
      exact hDcont.comp (continuous_id.prodMk continuous_const)
    constructor
    · apply contDiff_one_iff_fderiv.mpr
      refine ⟨fun x => (hdensity x).differentiableAt, ?_⟩
      have heq : fderiv ℝ (density (physicalPull d F) t) =
          (fun x : Space => ∫ p : Space, physicalSpatialDerivative d F t x p) :=
        funext (fun x => (hdensity x).fderiv)
      rw [heq]
      exact hci
    · intro x
      exact ⟨hvi x, hdi x, hdensity x, (hdensity x).fderiv⟩

  have density_parameter_continuity_bound (W : Weights) (H : ℝ) (hH : 0 ≤ H) :
      ∃ C : ℝ, 0 < C ∧ ∀ (d : Dynamics) (M : ℝ) (F : Distribution),
        FixedDensityControl W H M F →
        ContinuousOn (fun q : ℝ × Space => density (physicalPull d F) q.1 q.2) (slab H) ∧
        ContinuousOn
          (fun q : ℝ × Space => fderiv ℝ (density (physicalPull d F) q.1) q.2) (slab H) ∧
        ∀ t ∈ Set.Icc 0 H, ∀ x : Space,
          ‖fderiv ℝ (density (physicalPull d F) t) x‖ ≤ C * M ∧
          |density (physicalPull d F) t x| ≤ C * M * bracket x ^ (-densityExponent W) := by
    have hweight : ∀ z : Phase, F05WeightLogDisplacement.phaseWeight W z ≤ momentumWeight W z.2 := by
      intro z
      have hb : 1 ≤ bracket z.1 := by
        unfold bracket
        exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖z.1‖])
      have hl : 1 ≤ logWeight (bracket z.1) := by
        unfold logWeight
        linarith [Real.log_nonneg hb]
      have hsa := Real.rpow_le_one_of_one_le_of_nonpos hb (show -W.a ≤ 0 by linarith [W.a_gt])
      have hsl := Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr W.sigma_nonneg)
      have hsp : spatialWeight W z.1 ≤ 1 := by
        unfold spatialWeight
        nlinarith only [hsa, hsl, Real.rpow_nonneg (show 0 ≤ bracket z.1 by linarith) (-W.a), Real.rpow_nonneg (show 0 ≤ logWeight (bracket z.1) by linarith) (-W.sigma), mul_le_mul hsa hsl (Real.rpow_nonneg (show 0 ≤ logWeight (bracket z.1) by linarith) (-W.sigma)) zero_le_one]
      unfold F05WeightLogDisplacement.phaseWeight
      simpa using mul_le_mul_of_nonneg_right hsp (show 0 ≤ momentumWeight W z.2 by unfold momentumWeight gamma; exact Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    have hmom : Integrable (momentumWeight W) := by
      have hd : (Module.finrank ℝ Space : ℝ) < W.b := by simpa [Space] using W.b_gt
      convert integrable_rpow_neg_one_add_norm_sq (μ := volume) hd using 1
      funext p
      unfold momentumWeight gamma
      exact (Real.rpow_div_two_eq_sqrt (-W.b) (by positivity)).symm
    have hlocal : ∀ (d : Dynamics) (M : ℝ) (F : Distribution), FixedDensityControl W H M F →
        ContinuousOn (fun q : ℝ × Space => density (physicalPull d F) q.1 q.2) (slab H) := by
      intro d M F hF
      let Q : (ℝ × Space) → Space → Phase := fun q p => match d with
        | .relativistic => (q.2, p)
        | .nonrelativistic => (q.2 - q.1 • p, p)
      have hQ (p : Space) : Continuous (fun q : ℝ × Space => (q.1, Q q p)) := by
        cases d <;> dsimp [Q] <;> fun_prop
      have hpull (q : ℝ × Space) (p : Space) : physicalPull d F q.1 (q.2, p) = F q.1 (Q q p) := by
        cases d <;> rfl
      have hcp (p : Space) : ContinuousOn (fun q : ℝ × Space => physicalPull d F q.1 (q.2, p)) (slab H) := by
        simp_rw [hpull]
        exact hF.continuous.comp (hQ p).continuousOn (fun q hq => hq)
      have hbound (q : ℝ × Space) (hq : q ∈ slab H) (p : Space) :
          ‖physicalPull d F q.1 (q.2, p)‖ ≤ M * momentumWeight W p := by
        rw [hpull, Real.norm_eq_abs]
        have hh := hF.bound q.1 hq (Q q p)
        have hw : F05WeightLogDisplacement.phaseWeight W (Q q p) ≤ momentumWeight W p := by
          cases d <;> simpa only [Q] using hweight (Q q p)
        exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hh.trans (mul_le_mul_of_nonneg_left hw hF.mass_nonneg))
      change ContinuousOn (fun q : ℝ × Space => ∫ p : Space, physicalPull d F q.1 (q.2, p)) (slab H)
      apply continuousOn_of_dominated (bound := fun p : Space => M * momentumWeight W p)
      · intro q hq
        have hf := (hF.c1 q.1 hq).continuous
        have hcs : Continuous (fun p : Space => physicalPull d F q.1 (q.2, p)) := by
          cases d <;> dsimp [physicalPull] <;> fun_prop
        exact hcs.aestronglyMeasurable
      · intro q hq
        exact Filter.Eventually.of_forall (hbound q hq)
      · exact hmom.const_mul M
      · exact Filter.Eventually.of_forall hcp
    have hphysical : ∀ (d : Dynamics) (M : ℝ) (F : Distribution), FixedDensityControl W H M F →
        (ContinuousOn (fun q : ℝ × Phase => physicalSpatialDerivative d F q.1 q.2.1 q.2.2) (phaseSlab H)) ∧
        (∀ t ∈ Set.Icc 0 H, ∀ x p : Space, ‖physicalSpatialDerivative d F t x p‖ ≤ M * momentumWeight W p) := by
      intro d M F hF
      let Q : (ℝ × Space) → Space → Phase := fun q p => match d with
        | .relativistic => (q.2, p)
        | .nonrelativistic => (q.2 - q.1 • p, p)
      let j : Space →L[ℝ] Phase := ContinuousLinearMap.inl ℝ Space Space
      have hder (t : ℝ) (ht : t ∈ Set.Icc 0 H) (x p : Space) :
          physicalSpatialDerivative d F t x p = (fderiv ℝ (F t) (Q (t,x) p)).comp j := by
        have hd := ((hF.c1 t ht).differentiable (by norm_num) (Q (t,x) p)).hasFDerivAt
        have hmap : HasFDerivAt (fun y : Space => Q (t,y) p) j x := by
          cases d
          · simpa [Q, j, ContinuousLinearMap.inl] using (hasFDerivAt_id x).prodMk (hasFDerivAt_const p x)
          · simpa [Q, j, ContinuousLinearMap.inl] using ((hasFDerivAt_id x).sub_const (t • p)).prodMk (hasFDerivAt_const p x)
        have hh := (hd.comp x hmap).fderiv
        unfold physicalSpatialDerivative
        convert hh using 1; cases d <;> rfl
      constructor
      · have hQ : Continuous (fun q : ℝ × Phase => (q.1, Q (q.1, q.2.1) q.2.2)) := by
          cases d <;> dsimp [Q] <;> fun_prop
        have hc := hF.derivative_continuous.comp hQ.continuousOn (fun q hq => hq)
        have hccomp : ContinuousOn (fun q : ℝ × Phase => (fderiv ℝ (F q.1) (Q (q.1, q.2.1) q.2.2)).comp j) (phaseSlab H) := by
          exact hc.clm_comp continuousOn_const
        apply hccomp.congr
        intro q hq
        exact hder q.1 hq q.2.1 q.2.2
      · intro t ht x p
        rw [hder t ht x p]
        have hh := hF.bound t ht (Q (t,x) p)
        have hw : F05WeightLogDisplacement.phaseWeight W (Q (t,x) p) ≤ momentumWeight W p := by
          cases d <;> simpa only [Q] using hweight (Q (t,x) p)
        calc
          _ ≤ ‖fderiv ℝ (F t) (Q (t,x) p)‖ * ‖j‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖fderiv ℝ (F t) (Q (t,x) p)‖ := by
            apply mul_le_of_le_one_right (norm_nonneg _)
            exact ContinuousLinearMap.norm_inl_le_one ℝ Space Space
          _ ≤ M * F05WeightLogDisplacement.phaseWeight W (Q (t,x) p) :=
            (le_add_of_nonneg_left (abs_nonneg _)).trans hh
          _ ≤ M * momentumWeight W p := mul_le_mul_of_nonneg_left hw hF.mass_nonneg
    have hgradInt : ∀ (d : Dynamics) (M : ℝ) (F : Distribution), FixedDensityControl W H M F →
        ContinuousOn (fun q : ℝ × Space => ∫ p : Space, physicalSpatialDerivative d F q.1 q.2 p) (slab H) ∧
        ∀ t ∈ Set.Icc 0 H, ∀ x : Space,
          ‖∫ p : Space, physicalSpatialDerivative d F t x p‖ ≤ M * ∫ p : Space, momentumWeight W p := by
      intro d M F hF
      obtain ⟨hc, hb⟩ := hphysical d M F hF
      have hm (t : ℝ) (ht : t ∈ Set.Icc 0 H) (x : Space) :
          AEStronglyMeasurable (fun p : Space => physicalSpatialDerivative d F t x p) := by
        have hmap : Continuous (fun p : Space => (t, (x, p))) := by fun_prop
        have hc' := hc.comp hmap.continuousOn (show Set.MapsTo (fun p : Space => (t, (x, p))) Set.univ (phaseSlab H) from fun _ _ => ht)
        exact (continuousOn_univ.mp hc').aestronglyMeasurable
      constructor
      · apply continuousOn_of_dominated (bound := fun p : Space => M * momentumWeight W p)
        · intro q hq
          exact hm q.1 hq q.2
        · intro q hq
          exact Filter.Eventually.of_forall (hb q.1 hq q.2)
        · exact hmom.const_mul M
        · apply Filter.Eventually.of_forall
          intro p
          have hmap : Continuous (fun q : ℝ × Space => (q.1, (q.2, p))) := by fun_prop
          exact hc.comp hmap.continuousOn (fun _ hq => hq)
      · intro t ht x
        have hh := norm_integral_le_of_norm_le (f := fun p : Space => physicalSpatialDerivative d F t x p)
          (hmom.const_mul M) (Filter.Eventually.of_forall (hb t ht x))
        simpa only [integral_const_mul] using hh
    have hvaluebound : ∃ Cd : ℝ, 0 < Cd ∧ ∀ (d : Dynamics) (M : ℝ) (F : Distribution),
        FixedDensityControl W H M F → ∀ t ∈ Set.Icc 0 H, ∀ x : Space,
        |density (physicalPull d F) t x| ≤ Cd * M * bracket x ^ (-densityExponent W) := by
      obtain ⟨Cd, hCd, hmajorant⟩ := transported_density_majorant W H hH
      refine ⟨Cd, hCd, ?_⟩
      intro d M F hF t ht x
      let τ : ℝ := match d with
        | .relativistic => 0
        | .nonrelativistic => t
      have hτ : τ ∈ Set.Icc 0 H := by
        cases d <;> simp only [τ]
        · exact ⟨le_rfl, hH⟩
        · exact ht
      have hgm : Measurable (fun z : Phase => physicalPull d F t z) := by
        have hf := (hF.c1 t ht).continuous
        cases d <;> dsimp [physicalPull] <;> fun_prop
      have henv : ∀ z : Phase, |physicalPull d F t z| ≤ M * transportedWeight W d τ z := by
        intro z
        cases d with
        | relativistic =>
          simpa only [physicalPull, τ, transportedWeight, zero_smul, sub_zero,
            F05WeightLogDisplacement.phaseWeight] using
            (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (F t) z))).trans (hF.bound t ht z)
        | nonrelativistic =>
          simpa only [physicalPull, τ, transportedWeight, velocity,
            F05WeightLogDisplacement.phaseWeight] using
            (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (F t) (z.1 - t • z.2, z.2)))).trans
              (hF.bound t ht (z.1 - t • z.2, z.2))
      have hh := (hmajorant d τ hτ (fun z : Phase => physicalPull d F t z) M hgm hF.mass_nonneg henv x).2
      simpa only [density] using hh
    obtain ⟨Cd, hCd, hvalue⟩ := hvaluebound
    let I : ℝ := ∫ p : Space, momentumWeight W p
    let C : ℝ := Cd + |I| + 1
    have hC : 0 < C := by dsimp [C]; linarith [abs_nonneg I]
    have hCdC : Cd ≤ C := by dsimp [C]; linarith [abs_nonneg I]
    have hIC : I ≤ C := by dsimp [C]; linarith [le_abs_self I]
    refine ⟨C, hC, ?_⟩
    intro d M F hF
    have hs := density_spatial_regular W H M hH d F hF
    obtain ⟨hc, hb⟩ := hgradInt d M F hF
    refine ⟨hlocal d M F hF, ?_, ?_⟩
    · apply hc.congr
      intro q hq
      exact (hs q.1 hq).2 q.2 |>.2.2.2
    · intro t ht x
      constructor
      · rw [((hs t ht).2 x).2.2.2]
        calc
          _ ≤ M * I := hb t ht x
          _ ≤ M * C := mul_le_mul_of_nonneg_left hIC hF.mass_nonneg
          _ = C * M := mul_comm _ _
      · exact (hvalue d M F hF t ht x).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCdC hF.mass_nonneg)
            (Real.rpow_nonneg (show 0 ≤ bracket x by unfold bracket; exact Real.sqrt_nonneg _) _))

  have fixed_density_self_field_prescribed (W : Weights) (H M : ℝ)
      (hH : 0 ≤ H) (hM : 0 ≤ M) :
      ∃ B L : NNReal, ∀ (d : Dynamics) (F : Distribution),
        FixedDensityControl W H M F →
        F04PhaseClamp.PrescribedSlab H (electricField (physicalPull d F)) B L ∧
        ∀ t ∈ Set.Icc 0 H,
          ContDiff ℝ 1 (electricField (physicalPull d F) t) ∧
          ∀ x : Space, Integrable (fun y : Space =>
            density (physicalPull d F) t y • coulomb (x - y)) := by
    obtain ⟨C, hC, hbound⟩ := density_parameter_continuity_bound W H hH
    have hα : 1 < densityExponent W := by
      have hmin : 1 < min W.a 3 := lt_min W.a_gt (by norm_num)
      dsimp [densityExponent]
      linarith
    let A : Weights := ⟨densityExponent W, W.b, 0, hα, W.b_gt, le_rfl⟩
    have hCM : 0 ≤ C * M := mul_nonneg hC.le hM
    have hfamily (d : Dynamics) (F : Distribution) (hF : FixedDensityControl W H M F) :
        DensityFamilyControl A H (C*M) (C*M) (density (physicalPull d F)) := by
      have hb := hbound d M F hF
      refine ⟨?_, hb.1, hb.2.1, ?_⟩
      · intro t ht
        refine ⟨hCM, (density_spatial_regular W H M hH d F hF t ht).1, ?_, ?_⟩
        · intro x
          simpa [spatialWeight, A] using (hb.2.2 t ht x).2
        · refine ⟨C*M, ?_⟩
          rintro y ⟨x, rfl⟩
          exact (hb.2.2 t ht x).1
      · intro t ht x
        exact (hb.2.2 t ht x).1
    obtain ⟨B, L, hfield⟩ := field_parameter_regular A H (C*M) (C*M) hH hCM hCM
    refine ⟨B, L, ?_⟩
    intro d F hF
    exact hfield (density (physicalPull d F)) (hfamily d F hF)

  have hfields (M : ℝ) (hM : 0 ≤ M) : ∃ B L : NNReal,
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → ∀ a ∈ Set.Icc 0 H, ∀ U : Distribution,
        FixedDensityControl W δ M U →
        F04PhaseClamp.PrescribedSlab δ (electricField (absolutePull d a U)) B L := by
    obtain ⟨B,L,hfield⟩ := fixed_density_self_field_prescribed W (H+1) M (by linarith) hM
    refine ⟨B,L,?_⟩
    intro δ hδ hδ1 a ha U hU
    let τ := F04PhaseClamp.clampTime δ
    have hc := clampTime_properties δ hδ
    let V : Distribution := fun t z => U (τ (t-a)) z
    have hV : FixedDensityControl W (H+1) M V := by
      refine ⟨hM,?_,?_,?_,?_⟩
      · intro t _; exact hU.c1 _ (hc.2.1 _)
      · apply hU.continuous.comp
          ((hc.1.comp (continuous_id.sub continuous_const)).prodMap continuous_id).continuousOn
        intro q _; exact hc.2.1 _
      · apply hU.derivative_continuous.comp
          ((hc.1.comp (continuous_id.sub continuous_const)).prodMap continuous_id).continuousOn
        intro q _; exact hc.2.1 _
      · intro t _ z; exact hU.bound _ (hc.2.1 _) z
    have hE := (hfield d V hV).1
    have heq (s : ℝ) (hs : s ∈ Set.Icc 0 δ) :
        electricField (physicalPull d V) (a+s) = electricField (absolutePull d a U) s := by
      have hv : V (a+s) = U s := by
        funext z
        dsimp [V,τ]
        rw [add_sub_cancel_left,hc.2.2 s hs]
      funext x
      cases d <;> simp [electricField,density,physicalPull,absolutePull,hv]
    have hr (s : ℝ) (hs : s ∈ Set.Icc 0 δ) : a+s ∈ Set.Icc 0 (H+1) :=
      ⟨by linarith [ha.1,hs.1],by linarith [ha.2,hs.2]⟩
    have hmap : Continuous (fun q : ℝ × Space => (a+q.1,q.2)) :=
      (continuous_const.add continuous_fst).prodMk continuous_snd
    have hm : Set.MapsTo (fun q : ℝ × Space => (a+q.1,q.2)) (slab δ) (slab (H+1)) :=
      fun q hq => hr q.1 hq
    refine ⟨hδ,?_,?_,?_,?_,?_⟩
    · exact (hE.continuous.comp hmap.continuousOn hm).congr
        (fun q hq => (congrFun (heq q.1 hq) q.2).symm)
    · intro s hs; rw [← heq s hs]; exact hE.spatial_differentiable _ (hr s hs)
    · exact (hE.derivative_continuous.comp hmap.continuousOn hm).congr
        (fun q hq => by dsimp; rw [heq q.1 hq])
    · intro s hs x; rw [← heq s hs]; exact hE.field_bound _ (hr s hs) x
    · intro s hs x; rw [← heq s hs]; exact hE.derivative_bound _ (hr s hs) x
  have hpackage (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (a : ℝ) (ha : a ∈ Set.Icc 0 H) : ∃ C : ℝ, 0 < C ∧ C ≤ (H+2)^2 ∧ ∀ (d : Dynamics) (E : ℝ → Space → Space) (B L : NNReal),
    F04PhaseClamp.PrescribedSlab δ E B L →
    ∃ F : F04Flow.GlobalField Phase,
      (∀ (t : ℝ) (z : Phase), F.toFun t z = absoluteClampedFixedField d a E δ t z) ∧
      (∀ t ∈ Set.Icc 0 δ, ∀ z : Phase, F.toFun t z = absoluteClampedFixedField d a E δ t z) ∧
      (∀ t : ℝ, ContDiff ℝ 1 (F.toFun t)) ∧
      Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) ∧
      (∀ (t : ℝ) (z : Phase), ‖fderiv ℝ (F.toFun t) z‖ ≤ C * (1 + (L : ℝ))) ∧
      (F.K : ℝ) ≤ C * (1 + (L : ℝ)) ∧
      (∀ (t : ℝ) (z : Phase), ‖F.toFun t z‖ ≤ C * (1 + (B : ℝ))) := by
    let C : ℝ := (H+2)^2
    have hC : 1 ≤ C := by dsimp [C]; nlinarith
    refine ⟨C, by linarith, (by dsimp [C]; exact le_rfl), ?_⟩
    intro d E B L hE
    have hc := clampTime_properties δ hδ
    have he := clampedField_properties δ E B L hE
    let τ := fun t => a + F04PhaseClamp.clampTime δ t
    let e := clampedField E δ
    have ht (t : ℝ) : |τ t| ≤ H+1 := by
      have hh := hc.2.1 t
      rw [abs_of_nonneg (by dsimp [τ]; linarith [ha.1,hh.1])]
      dsimp [τ]; linarith [ha.2,hh.2]
    have hp (f : ℝ → Phase → Phase)
        (hf : Continuous (fun q : ℝ × Phase => f q.1 q.2))
        (hd : ∀ t, Differentiable ℝ (f t))
        (hD : Continuous (fun q : ℝ × Phase => fderiv ℝ (f q.1) q.2))
        (hn : ∀ t z, ‖fderiv ℝ (f t) z‖ ≤ C * (1 + (L : ℝ)))
        (hv : ∀ t z, ‖f t z‖ ≤ C * (1 + (B : ℝ)))
        (heq : ∀ t z, f t z = absoluteClampedFixedField d a E δ t z) :
        ∃ F : F04Flow.GlobalField Phase,
          (∀ t z, F.toFun t z = absoluteClampedFixedField d a E δ t z) ∧
          (∀ t ∈ Set.Icc 0 δ, ∀ z, F.toFun t z = absoluteClampedFixedField d a E δ t z) ∧
          (∀ t, ContDiff ℝ 1 (F.toFun t)) ∧
          Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) ∧
          (∀ t z, ‖fderiv ℝ (F.toFun t) z‖ ≤ C * (1 + (L : ℝ))) ∧
          (F.K : ℝ) ≤ C * (1 + (L : ℝ)) ∧
          (∀ t z, ‖F.toFun t z‖ ≤ C * (1 + (B : ℝ))) := by
      let K : NNReal := ⟨C * (1 + (L : ℝ)), by positivity⟩
      have hlip (t : ℝ) : LipschitzWith K (f t) := by
        apply lipschitzWith_of_nnnorm_fderiv_le (hd t)
        intro z
        exact_mod_cast hn t z
      refine ⟨⟨f, hf, K, hlip⟩, heq, ?_, ?_, hD, hn, le_rfl, hv⟩
      · intro t htt z
        change f t z = _
        exact heq t z
      · intro t
        exact contDiff_one_iff_fderiv.mpr ⟨hd t, hD.comp (continuous_const.prodMk continuous_id)⟩
    cases d with
    | relativistic =>
      let f := F04PhaseClamp.phaseField Dynamics.relativistic e
      have hd (t : ℝ) (z : Phase) := F04PhaseClamp.phaseField_hasFDerivAt Dynamics.relativistic e t (he.2.1 t) z
      have hj := F04PhaseClamp.phaseField_joint_continuity Dynamics.relativistic e he.1 he.2.2.1
      have hl := F04PhaseClamp.phaseField_lipschitz Dynamics.relativistic e L he.2.1 he.2.2.2.2.1
      apply hp f hj.1 (fun t z => (hd t z).1.differentiableAt)
      · convert hj.2 using 1
        funext q
        exact (hd q.1 q.2).2
      · intro t z
        rw [(hd t z).2]
        exact (hl.1 t z).trans (by
          change max (1 : ℝ) (L : ℝ) ≤ C * (1 + (L : ℝ))
          apply max_le <;> nlinarith [L.coe_nonneg])
      · intro t z
        apply max_le
        · exact (F04Velocity.norm_velocity_relativistic_le_one z.2).trans (by nlinarith [B.coe_nonneg])
        · exact (he.2.2.2.1 t z.1).trans (by nlinarith [B.coe_nonneg])
      · intro t z; rfl
    | nonrelativistic =>
      let S (t : ℝ) : Phase →L[ℝ] Space :=
        (ContinuousLinearMap.fst ℝ Space Space) + τ t • (ContinuousLinearMap.snd ℝ Space Space)
      let O (t : ℝ) : Space →L[ℝ] Phase :=
        ((-τ t) • ContinuousLinearMap.id ℝ Space).prod (ContinuousLinearMap.id ℝ Space)
      let f (t : ℝ) (z : Phase) : Phase := O t (e t (S t z))
      let D (t : ℝ) (z : Phase) : Phase →L[ℝ] Phase :=
        (O t).comp ((fderiv ℝ (e t) (S t z)).comp (S t))
      have hs : Continuous S := by
        exact continuous_const.add ((continuous_const.add hc.1).smul continuous_const)
      have ho : Continuous O := by
        exact (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := Space) (F := Space) (G := Space) ℝ).continuous.comp
          (((continuous_const.add hc.1).neg.smul continuous_const).prodMk continuous_const)
      have hmap : Continuous (fun q : ℝ × Phase => (q.1, S q.1 q.2)) :=
        continuous_fst.prodMk ((hs.comp continuous_fst).clm_apply continuous_snd)
      have hfc : Continuous (fun q : ℝ × Phase => f q.1 q.2) :=
        (ho.comp continuous_fst).clm_apply (he.1.comp hmap)
      have hfd (t : ℝ) (z : Phase) : HasFDerivAt (f t) (D t z) z :=
        (O t).hasFDerivAt.comp z (((he.2.1 t) (S t z)).hasFDerivAt.comp z (S t).hasFDerivAt)
      have hDc : Continuous (fun q : ℝ × Phase => D q.1 q.2) :=
        (ho.comp continuous_fst).clm_comp ((he.2.2.1.comp hmap).clm_comp (hs.comp continuous_fst))
      have hsn (t : ℝ) : ‖S t‖ ≤ 1 + (H+1) := by
        calc
          ‖S t‖ ≤ ‖ContinuousLinearMap.fst ℝ Space Space‖ +
              ‖τ t • ContinuousLinearMap.snd ℝ Space Space‖ := norm_add_le _ _
          _ ≤ 1 + |τ t| * 1 := add_le_add (ContinuousLinearMap.norm_fst_le ..)
            (by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ..) (abs_nonneg _))
          _ ≤ 1 + (H+1) := by simpa using ht t
      have hon (t : ℝ) : ‖O t‖ ≤ 1 + (H+1) := by
        rw [ContinuousLinearMap.opNorm_prod]
        apply max_le
        · calc
            _ ≤ ‖-τ t‖ * ‖ContinuousLinearMap.id ℝ Space‖ := norm_smul_le _ _
            _ ≤ (H+1) * 1 := mul_le_mul (by simpa using ht t) (ContinuousLinearMap.norm_id_le) (norm_nonneg _) (by linarith : 0 ≤ H+1)
            _ ≤ 1 + (H+1) := by linarith
        · exact (ContinuousLinearMap.norm_id_le).trans (by linarith)
      apply hp f hfc (fun t z => (hfd t z).differentiableAt)
      · convert hDc using 1
        funext q
        exact (hfd q.1 q.2).fderiv
      · intro t z
        rw [(hfd t z).fderiv]
        calc
          ‖D t z‖ ≤ ‖O t‖ * (‖fderiv ℝ (e t) (S t z)‖ * ‖S t‖) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
          _ ≤ (1 + (H+1)) * ((L : ℝ) * (1 + (H+1))) := mul_le_mul (hon t)
            (mul_le_mul (he.2.2.2.2.1 t (S t z)) (hsn t) (norm_nonneg _) L.coe_nonneg)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
          _ ≤ C * (1 + (L : ℝ)) := by dsimp [C]; nlinarith [sq_nonneg (1 + (H+1))]
      · intro t z
        calc
          ‖f t z‖ ≤ ‖O t‖ * ‖e t (S t z)‖ := (O t).le_opNorm _
          _ ≤ (1 + (H+1)) * (B : ℝ) := mul_le_mul (hon t) (he.2.2.2.1 t (S t z)) (norm_nonneg _) (by positivity)
          _ ≤ C * (1 + (B : ℝ)) := by dsimp [C]; nlinarith [B.coe_nonneg, mul_nonneg hH B.coe_nonneg]
      · intro t z
        rfl
  have hback (F : GlobalField Phase)
      (hdF : ∀ t : ℝ, Differentiable ℝ (F.toFun t))
      (hDF : Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2))
      (L : NNReal)
      (hL : ∀ t : ℝ, ∀ y : Phase, ‖fderiv ℝ (F.toFun t) y‖ ≤ (L : ℝ)) :
      ContDiff ℝ 1 (fun q : ℝ × Phase => flow F 0 q.1 q.2) := by
    have hforward (s : ℝ) : ContDiff ℝ 1 (fun q : ℝ × Phase => flow F q.1 s q.2) := by
      obtain ⟨hA, hspace⟩ := F04InitialDerivative.hasFDerivAt_flow_initial F hdF hDF L hL s
      have hsp (r : ℝ) (y : Phase) : HasFDerivAt (fun w => flow F r s w)
          (fderiv ℝ (fun w => flow F r s w) y) y :=
        (hspace r y).differentiableAt.hasFDerivAt
      have hcspace := F04InitialDerivative.fderiv_flow_joint_continuous F hdF hDF L hL s
      have htimecont : Continuous (fun q : ℝ × Phase => F.toFun q.1 (flow F q.1 s q.2)) :=
        F.continuous.comp (continuous_fst.prodMk (flow_joint_continuous F s))
      have hctime : Continuous (fun q : ℝ × Phase =>
          (1 : ℝ →L[ℝ] ℝ).smulRight (F.toFun q.1 (flow F q.1 s q.2))) :=
        (ContinuousLinearMap.smulRightL ℝ ℝ Phase 1).continuous.comp htimecont
      apply contDiff_one_iff_hasFDerivAt.2
      refine ⟨fun q => ((1 : ℝ →L[ℝ] ℝ).smulRight (F.toFun q.1 (flow F q.1 s q.2))).coprod
        (fderiv ℝ (fun w => flow F q.1 s w) q.2), hctime.continuousLinearMapCoprod hcspace, ?_⟩
      intro q
      exact (hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := q)
        (f := fun r y => flow F r s y)
        (f₁ := fun r y => (1 : ℝ →L[ℝ] ℝ).smulRight (F.toFun r (flow F r s y)))
        (f₂ := fun r y => fderiv ℝ (fun w => flow F r s w) y)
        (Filter.Eventually.of_forall (fun p => ((flow_trajectory F s p.2).2 p.1).hasFDerivAt))
        (Filter.Eventually.of_forall (fun p => hsp p.1 p.2))
        hctime.continuousAt hcspace.continuousAt).hasFDerivAt
    apply contDiff_iff_contDiffAt.2
    intro q
    rcases q with ⟨t,z⟩
    let A : (ℝ × Phase) ≃L[ℝ] (ℝ × Phase) :=
      (ContinuousLinearEquiv.refl ℝ ℝ).skewProd (ContinuousLinearEquiv.refl ℝ Phase)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (F.toFun t z))
    let G (q : ℝ × Phase) := (q.1, flow F q.1 t q.2)
    let B (q : ℝ × Phase) := (q.1, flow F t q.1 q.2)
    have hGc : ContDiff ℝ 1 G := contDiff_fst.prodMk (hforward t)
    have hspace_id : fderiv ℝ (fun w : Phase => flow F t t w) z = ContinuousLinearMap.id ℝ Phase := by
      have heq : (fun w : Phase => flow F t t w) = id := funext (flow_initial F t)
      rw [heq, fderiv_id]
    have hGder : HasFDerivAt G (A : (ℝ × Phase) →L[ℝ] (ℝ × Phase)) (t,z) := by
      obtain ⟨hA, hspace⟩ := F04InitialDerivative.hasFDerivAt_flow_initial F hdF hDF L hL t
      have hcspace := F04InitialDerivative.fderiv_flow_joint_continuous F hdF hDF L hL t
      have htc : Continuous (fun q : ℝ × Phase => F.toFun q.1 (flow F q.1 t q.2)) :=
        F.continuous.comp (continuous_fst.prodMk (flow_joint_continuous F t))
      have hh := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (t,z))
        (f := fun r y => flow F r t y)
        (f₁ := fun r y => (1 : ℝ →L[ℝ] ℝ).smulRight (F.toFun r (flow F r t y)))
        (f₂ := fun r y => fderiv ℝ (fun w => flow F r t w) y)
        (Filter.Eventually.of_forall (fun p => ((flow_trajectory F t p.2).2 p.1).hasFDerivAt))
        (Filter.Eventually.of_forall (fun p => (hspace p.1 p.2).differentiableAt.hasFDerivAt))
        ((ContinuousLinearMap.smulRightL ℝ ℝ Phase 1).continuous.comp htc).continuousAt
        hcspace.continuousAt
      have hh' : HasFDerivAt (fun q : ℝ × Phase => flow F q.1 t q.2)
          (((1 : ℝ →L[ℝ] ℝ).smulRight (F.toFun t z)).coprod
            (ContinuousLinearMap.id ℝ Phase)) (t,z) := by
        have hh0 : HasFDerivAt (fun q : ℝ × Phase => flow F q.1 t q.2)
            (((1 : ℝ →L[ℝ] ℝ).smulRight (F.toFun t (flow F t t z))).coprod
              (fderiv ℝ (fun w => flow F t t w) z)) (t,z) := hh.hasFDerivAt
        simpa only [flow_initial, hspace_id, fderiv_fun_id] using hh0
      have heq : (ContinuousLinearMap.fst ℝ ℝ Phase).prod
          (((1 : ℝ →L[ℝ] ℝ).smulRight (F.toFun t z)).coprod
            (ContinuousLinearMap.id ℝ Phase)) = (A : (ℝ × Phase) →L[ℝ] (ℝ × Phase)) := by
        ext p <;> simp [A, ContinuousLinearEquiv.skewProd_apply, add_comm]
      rw [← heq]
      exact (hasFDerivAt_fst (p := (t,z))).prodMk hh'
    have hleft : ∀ᶠ p in 𝓝 (t,z), B (G p) = p := by
      filter_upwards [] with p
      simp [G, B, flow_evolution, flow_initial]
    have hstrict := hGc.contDiffAt.hasStrictFDerivAt' hGder (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
    have hlocal := hGc.contDiffAt.to_localInverse hGder (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
    have heq := hstrict.localInverse_unique hleft
    have hBc : ContDiffAt ℝ 1 B (t,z) := by
      have hh := hlocal.congr_of_eventuallyEq heq
      simpa only [G, flow_initial] using hh
    have hslice : ContDiff ℝ 1 (fun y : Phase => flow F 0 t y) := by
      exact (hforward t).comp (contDiff_const.prodMk contDiff_id)
    have hh := hslice.contDiffAt.comp (t,z) hBc.snd
    have hevol : (fun q : ℝ × Phase => flow F 0 q.1 q.2) =
        (fun q => flow F 0 t ((B q).2)) := by
      funext q
      exact (flow_evolution F 0 t q.1 q.2).symm
    rw [hevol]
    exact hh
  obtain ⟨K, hK, hweight⟩ := F05WeightLogDisplacement.phaseWeight_displacement W
  let A : ℝ := (H+2)^2
  have hA : 0 < A := by dsimp [A]; positivity
  let C : ℝ := (K+1)*A+1
  have hC : 0 < C := by dsimp [C]; positivity
  have hestimate (δ : ℝ) (hδ0 : 0 ≤ δ) (B L : NNReal)
      (F : F04Flow.GlobalField Phase)
      (hdF : ∀ t, Differentiable ℝ (F.toFun t))
      (hDF : Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2))
      (hD : ∀ t z, ‖fderiv ℝ (F.toFun t) z‖ ≤ A*(1+(L : ℝ)))
      (hV : ∀ t z, ‖F.toFun t z‖ ≤ A*(1+(B : ℝ)))
      (f₀ : Phase → ℝ) (hf₀ : ContDiff ℝ 1 f₀)
      (hinit : ∀ z, |f₀ z| + ‖fderiv ℝ f₀ z‖ ≤ M₀*F05WeightLogDisplacement.phaseWeight W z) :
      ∀ t ∈ Set.Icc 0 δ, ∀ z : Phase,
        |prescribedTransport F f₀ t z| + ‖fderiv ℝ (prescribedTransport F f₀ t) z‖ ≤
          (M₀*F05WeightLogDisplacement.phaseWeight W z)*Real.exp (C*(1+(B : ℝ)+(L : ℝ))*δ) := by
    let V : ℝ := A*(1+(B : ℝ))
    let J : NNReal := ⟨A*(1+(L : ℝ)), by positivity⟩
    have hJ : ∀ t z, ‖fderiv ℝ (F.toFun t) z‖ ≤ (J : ℝ) := hD
    intro t ht z
    have ht0 : 0 ≤ t := ht.1
    have htδ : t ≤ δ := ht.2
    have hdisp : ‖F04Flow.flow F 0 t z-z‖ ≤ V*t := by
      have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := Set.univ) (f := fun u => F04Flow.flow F u t z)
        (f' := fun u => F.toFun u (F04Flow.flow F u t z))
        (fun u _ => ((F04Flow.flow_trajectory F t z).2 u).hasDerivWithinAt)
        (fun u _ => hV u _) convex_univ (Set.mem_univ t) (Set.mem_univ 0)
      simpa only [F04Flow.flow_initial, zero_sub, norm_neg, Real.norm_eq_abs,
        abs_of_nonneg ht0] using hh
    have hw := hweight z (F04Flow.flow F 0 t z)
    have hw' : F05WeightLogDisplacement.phaseWeight W (F04Flow.flow F 0 t z) ≤
        Real.exp (K*V*t) * F05WeightLogDisplacement.phaseWeight W z := by
      exact hw.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith))
        ((F05WeightLogDisplacement.phaseWeight_positive_contDiff W).2 z).le)
    obtain ⟨hcoeff,hflow⟩ := F04InitialDerivative.hasFDerivAt_flow_initial F hdF hDF J hJ t
    let D := F04InitialDerivative.variational F t J hcoeff hJ 0 z
    have hd : HasFDerivAt (fun y : Phase => F04Flow.flow F 0 t y) D z := hflow 0 z
    have hn : ‖D‖ ≤ Real.exp ((J : ℝ)*t) := by
      have hh := (Classical.choose_spec (F04Variation.linear_variational_IVP
        (F04InitialDerivative.coefficient F t z) (hcoeff z) J
        (fun u => hJ u (F04Flow.flow F u t z)) t)).2.2.2.1 0
      simpa only [D, F04InitialDerivative.variational, zero_sub, abs_neg, abs_of_nonneg ht0] using hh
    have hchain := ((hf₀.differentiable (by norm_num)) (F04Flow.flow F 0 t z)).hasFDerivAt.comp z hd
    have hchain' : fderiv ℝ (prescribedTransport F f₀ t) z =
        (fderiv ℝ f₀ (F04Flow.flow F 0 t z)).comp D := hchain.fderiv
    have he1 : 1 ≤ Real.exp ((J : ℝ)*t) := Real.one_le_exp_iff.mpr (by positivity)
    have hlocal : |prescribedTransport F f₀ t z| + ‖fderiv ℝ (prescribedTransport F f₀ t) z‖ ≤
        M₀ * F05WeightLogDisplacement.phaseWeight W (F04Flow.flow F 0 t z) *
          Real.exp ((J : ℝ)*t) := by
      rw [hchain']
      change |f₀ (F04Flow.flow F 0 t z)| + ‖_‖ ≤ _
      calc
        _ ≤ |f₀ (F04Flow.flow F 0 t z)| * Real.exp ((J : ℝ)*t) +
            ‖fderiv ℝ f₀ (F04Flow.flow F 0 t z)‖ * Real.exp ((J : ℝ)*t) :=
          add_le_add (le_mul_of_one_le_right (abs_nonneg _) he1)
            ((ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left hn (norm_nonneg _)))
        _ = (|f₀ (F04Flow.flow F 0 t z)| + ‖fderiv ℝ f₀ (F04Flow.flow F 0 t z)‖) *
            Real.exp ((J : ℝ)*t) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hinit _) (Real.exp_pos _).le
    have hrate : K*V+(J : ℝ) ≤ C*(1+(B : ℝ)+(L : ℝ)) := by
      change K*(A*(1+(B : ℝ)))+A*(1+(L : ℝ)) ≤ ((K+1)*A+1)*(1+(B : ℝ)+(L : ℝ))
      nlinarith [mul_nonneg (mul_nonneg hK hA.le) L.coe_nonneg,
        mul_nonneg hA.le B.coe_nonneg]
    have hexp : Real.exp (K*V*t) * Real.exp ((J : ℝ)*t) ≤
        Real.exp (C*(1+(B : ℝ)+(L : ℝ))*δ) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      calc
        _ = (K*V+(J : ℝ))*t := by ring
        _ ≤ (C*(1+(B : ℝ)+(L : ℝ)))*t := mul_le_mul_of_nonneg_right hrate ht0
        _ ≤ _ := mul_le_mul_of_nonneg_left htδ (by positivity)
    calc
      _ ≤ M₀ * (Real.exp (K*V*t) * F05WeightLogDisplacement.phaseWeight W z) *
          Real.exp ((J : ℝ)*t) := hlocal.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' hM₀) (Real.exp_pos _).le)
      _ = (M₀ * F05WeightLogDisplacement.phaseWeight W z) *
          (Real.exp (K*V*t)*Real.exp ((J : ℝ)*t)) := by ring
      _ ≤ (M₀ * F05WeightLogDisplacement.phaseWeight W z) *
          Real.exp (C*(1+(B : ℝ)+(L : ℝ))*δ) := mul_le_mul_of_nonneg_left hexp
        (mul_nonneg hM₀ ((F05WeightLogDisplacement.phaseWeight_positive_contDiff W).2 z).le)
  let M : ℝ := 2*M₀+1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hMinit : M₀ ≤ M := by dsimp [M]; linarith
  obtain ⟨B, L, hfieldsmall⟩ := hfields M hM
  let R : ℝ := C*(1+(B : ℝ)+(L : ℝ))
  have hR : 0 < R := by dsimp [R]; positivity
  let δ : ℝ := min 1 (Real.log 2 / R)
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos (Real.log_pos (by norm_num)) hR)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hexp : Real.exp (C*(1+(B : ℝ)+(L : ℝ))*δ) ≤ 2 := by
    have hx : R*δ ≤ Real.log 2 := by
      simpa only [mul_comm] using (le_div_iff₀ hR).mp (min_le_right 1 (Real.log 2 / R))
    exact (Real.exp_le_exp.mpr hx).trans_eq (Real.exp_log (by norm_num))
  refine ⟨δ, M, B, L, hδ, hδ1, hM, ?_⟩
  intro a₀ ha₀ f₀ hf₀ hn₀ hi₀
  let P (U : Distribution) : Prop :=
    ContDiff ℝ 1 (fun q : ℝ × Phase => U q.1 q.2) ∧
    (∀ t ∈ Set.Icc 0 δ, ∀ z : Phase, |U t z| + ‖fderiv ℝ (U t) z‖ ≤ M*F05WeightLogDisplacement.phaseWeight W z) ∧
    (∀ t ∈ Set.Icc 0 δ, ∀ z : Phase, 0 ≤ U t z) ∧
    (∀ z : Phase, U 0 z = f₀ z)
  have hcontrol (U : Distribution) (hU : P U) : FixedDensityControl W δ M U := by
    refine ⟨hM, ?_, hU.1.continuous.continuousOn, ?_, hU.2.1⟩
    · intro t _
      exact hU.1.comp (contDiff_const.prodMk contDiff_id)
    · let I : Phase →L[ℝ] (ℝ × Phase) := (0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase)
      have heq (q : ℝ × Phase) : fderiv ℝ (U q.1) q.2 =
          (fderiv ℝ (fun p : ℝ × Phase => U p.1 p.2) q).comp I := by
        have hd := (((hU.1.differentiable (by norm_num)) q).hasFDerivAt).comp q.2
          ((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) q.2))
        exact hd.fderiv
      have hc := (hU.1.continuous_fderiv (by norm_num)).clm_comp (continuous_const (y := I))
      simpa only [← heq] using hc.continuousOn
  have hbase : P (fun _ z => f₀ z) := by
    refine ⟨hf₀.comp contDiff_snd, ?_, fun _ _ z => hn₀ z, fun _ => rfl⟩
    intro t ht z
    exact (hi₀ z).trans (mul_le_mul_of_nonneg_right hMinit ((F05WeightLogDisplacement.phaseWeight_positive_contDiff W).2 z).le)
  have hstep (U : Distribution) (hU : P U) :
      ∃ F : F04Flow.GlobalField Phase,
        (∀ t z, F.toFun t z = absoluteClampedFixedField d a₀ (electricField (absolutePull d a₀ U)) δ t z) ∧
        (∀ t, ContDiff ℝ 1 (F.toFun t)) ∧
        Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) ∧
        P (prescribedTransport F f₀) := by
    have he := hfieldsmall δ hδ.le hδ1 a₀ ha₀ U (hcontrol U hU)
    obtain ⟨c, hc, ha4, hpackage⟩ := hpackage δ hδ.le hδ1 a₀ ha₀
    obtain ⟨F, hF, hFs, hFc, hFD, hDn, hFK, hVn⟩ := hpackage d (electricField (absolutePull d a₀ U)) B L he
    have hD (t : ℝ) (z : Phase) : ‖fderiv ℝ (F.toFun t) z‖ ≤ A*(1+(L : ℝ)) :=
      (hDn t z).trans (mul_le_mul_of_nonneg_right ha4 (by positivity))
    have hV (t : ℝ) (z : Phase) : ‖F.toFun t z‖ ≤ A*(1+(B : ℝ)) :=
      (hVn t z).trans (mul_le_mul_of_nonneg_right ha4 (by positivity))
    have hbackC := hback F (fun t => (hFc t).differentiable (by norm_num)) hFD
      ⟨A*(1+(L : ℝ)), by positivity⟩ hD
    have hreg : ContDiff ℝ 1 (fun q : ℝ × Phase => prescribedTransport F f₀ q.1 q.2) := hf₀.comp hbackC
    refine ⟨F, hF, hFc, hFD, hreg, ?_, fun _ _ z => hn₀ _, ?_⟩
    · intro t ht z
      have hb := hestimate δ hδ.le B L F (fun t => (hFc t).differentiable (by norm_num)) hFD hD hV f₀ hf₀ hi₀ t ht z
      have hw := ((F05WeightLogDisplacement.phaseWeight_positive_contDiff W).2 z).le
      calc
        _ ≤ (M₀*F05WeightLogDisplacement.phaseWeight W z)*Real.exp (C*(1+(B : ℝ)+(L : ℝ))*δ) := hb
        _ ≤ (M₀*F05WeightLogDisplacement.phaseWeight W z)*2 := mul_le_mul_of_nonneg_left hexp (mul_nonneg hM₀ hw)
        _ ≤ M*F05WeightLogDisplacement.phaseWeight W z := by dsimp [M]; nlinarith
    · intro z
      simp [prescribedTransport, F04Flow.flow_initial]
  let Q := {U : Distribution // P U}
  let chooseField (U : Q) := Classical.choose (hstep U.1 U.2)
  have hchoice (U : Q) := Classical.choose_spec (hstep U.1 U.2)
  let step (U : Q) : Q := ⟨prescribedTransport (chooseField U) f₀, (hchoice U).2.2.2⟩
  let seq : ℕ → Q := Nat.rec ⟨fun _ z => f₀ z, hbase⟩ (fun _ U => step U)
  refine ⟨fun n => (seq n).1, fun n => chooseField (seq n), fun _ _ => rfl, ?_⟩
  intro n
  have hUn := (seq n).2
  have hGn := hchoice (seq n)
  refine ⟨hcontrol _ hUn, hUn.1.contDiffOn, hUn.2.2.1, hUn.2.2.2,
    hfieldsmall δ hδ.le hδ1 a₀ ha₀ _ (hcontrol _ hUn), hGn.1, hGn.2.1, hGn.2.2.1, fun _ _ => rfl⟩

end HFM.F06

end reviewed_replay_1

section reviewed_replay_2
-- REVIEWED MODULE HFM.F06AbsoluteUniformIterationData

open HFM.Evolution.LocalConstruction

namespace HFM.F06
open HFM.F05

/-- Exactly the concrete recursion/common-bound conclusion of reviewed L09.
No contraction or limit property is a field of this data relation. -/
structure AbsoluteUniformIterationData (W : Weights) (d : Dynamics) (a δ M : ℝ)
    (B L : NNReal) (f₀ : Phase → ℝ) (U : ℕ → Distribution)
    (G : ℕ → F04Flow.GlobalField Phase) : Prop where
  zeroth : ∀ (t : ℝ) (z : Phase), U 0 t z = f₀ z
  control : ∀ n : ℕ, FixedDensityControl W δ M (U n)
  joint_c1 : ∀ n : ℕ,
    ContDiffOn ℝ 1 (fun q : ℝ × Phase => U n q.1 q.2) (phaseSlab δ)
  nonneg : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 δ, ∀ z : Phase, 0 ≤ U n t z
  initial : ∀ n : ℕ, ∀ z : Phase, U n 0 z = f₀ z
  field_control : ∀ n : ℕ,
    F04PhaseClamp.PrescribedSlab δ (electricField (absolutePull d a (U n))) B L
  field_eq : ∀ (n : ℕ) (t : ℝ) (z : Phase), (G n).toFun t z =
    absoluteClampedFixedField d a (electricField (absolutePull d a (U n))) δ t z
  field_c1 : ∀ (n : ℕ) (t : ℝ), ContDiff ℝ 1 ((G n).toFun t)
  field_derivative_continuous : ∀ n : ℕ,
    Continuous (fun q : ℝ × Phase => fderiv ℝ ((G n).toFun q.1) q.2)
  successor : ∀ (n : ℕ) (t : ℝ) (z : Phase),
    U (n + 1) t z = prescribedTransport (G n) f₀ t z


end HFM.F06

end reviewed_replay_2

section reviewed_replay_3
-- REVIEWED MODULE F06AbsoluteGeometric

open HFM.Evolution.LocalConstruction
namespace HFM.F06
open HFM.F05 HFM.F04Flow HFM.F03Field HFM.F04PhaseClamp Filter MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
theorem absolute_iterates_geometric (W : Weights) (d : Dynamics) (H δ M : ℝ)
    (B L : NNReal) (hH : 0 ≤ H) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hM : 0 ≤ M) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ δ ∧ ∀ a ∈ Set.Icc 0 H,
      ∀ (f₀ : Phase → ℝ) (U : ℕ → Distribution)
        (G : ℕ → F04Flow.GlobalField Phase),
        AbsoluteUniformIterationData W d a δ M B L f₀ U G →
        ∀ n : ℕ, Dist0 W τ (U (n + 1)) (U n) (2 * M * (1 / 2 : ℝ) ^ n) := by
  have clampTime_properties (S : ℝ) (hS : 0 ≤ S) :
      Continuous (clampTime S) ∧
      (∀ t : ℝ, clampTime S t ∈ Set.Icc 0 S) ∧
      (∀ t ∈ Set.Icc 0 S, clampTime S t = t) := by
    refine ⟨(continuous_id.max continuous_const).min continuous_const, ?_, ?_⟩
    · intro t
      exact ⟨le_min (le_max_right t 0) hS, min_le_right _ _⟩
    · intro t ht
      simp only [clampTime, max_eq_left ht.1, min_eq_left ht.2]
  let clampedField (E : ℝ → Space → Space) (S t : ℝ) (x : Space) := E (clampTime S t) x
  have clampedField_properties (S : ℝ) (E : ℝ → Space → Space)
      (B L : NNReal) (hE : PrescribedSlab S E B L) :
      Continuous (fun q : ℝ × Space => clampedField E S q.1 q.2) ∧
      (∀ t : ℝ, Differentiable ℝ (clampedField E S t)) ∧
      Continuous (fun q : ℝ × Space => fderiv ℝ (clampedField E S q.1) q.2) ∧
      (∀ t x, ‖clampedField E S t x‖ ≤ (B : ℝ)) ∧
      (∀ t x, ‖fderiv ℝ (clampedField E S t) x‖ ≤ (L : ℝ)) ∧
      (∀ t ∈ Set.Icc 0 S, ∀ x, clampedField E S t x = E t x) := by
    have hc := clampTime_properties S hE.nonneg
    have hmap : Continuous (fun q : ℝ × Space => (clampTime S q.1, q.2)) :=
      (hc.1.comp continuous_fst).prodMk continuous_snd
    have hrange : ∀ q : ℝ × Space, (clampTime S q.1, q.2) ∈ slab S := by
      intro q
      exact hc.2.1 q.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hE.continuous.comp_continuous hmap hrange
    · intro t
      exact hE.spatial_differentiable _ (hc.2.1 t)
    · exact hE.derivative_continuous.comp_continuous hmap hrange
    · intro t x
      exact hE.field_bound _ (hc.2.1 t) x
    · intro t x
      exact hE.derivative_bound _ (hc.2.1 t) x
    · intro t ht x
      unfold clampedField
      rw [hc.2.2 t ht]
  let DensityFamilyControl (W : Weights) (H M G : ℝ) (ρ : ℝ → Space → ℝ) : Prop :=
    (∀ t ∈ Set.Icc 0 H, F03Field.DensityControl W M (ρ t)) ∧
    ContinuousOn (fun q : ℝ × Space => ρ q.1 q.2) (slab H) ∧
    ContinuousOn (fun q : ℝ × Space => fderiv ℝ (ρ q.1) q.2) (slab H) ∧
    (∀ t ∈ Set.Icc 0 H, ∀ x : Space, ‖fderiv ℝ (ρ t) x‖ ≤ G)
  have hpackage (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (a : ℝ) (ha : a ∈ Set.Icc 0 H) : ∃ C : ℝ, 0 < C ∧ C ≤ (H+2)^2 ∧ ∀ (d : Dynamics) (E : ℝ → Space → Space) (B L : NNReal),
    F04PhaseClamp.PrescribedSlab δ E B L →
    ∃ F : F04Flow.GlobalField Phase,
      (∀ (t : ℝ) (z : Phase), F.toFun t z = absoluteClampedFixedField d a E δ t z) ∧
      (∀ t ∈ Set.Icc 0 δ, ∀ z : Phase, F.toFun t z = absoluteClampedFixedField d a E δ t z) ∧
      (∀ t : ℝ, ContDiff ℝ 1 (F.toFun t)) ∧
      Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) ∧
      (∀ (t : ℝ) (z : Phase), ‖fderiv ℝ (F.toFun t) z‖ ≤ C * (1 + (L : ℝ))) ∧
      (F.K : ℝ) ≤ C * (1 + (L : ℝ)) ∧
      (∀ (t : ℝ) (z : Phase), ‖F.toFun t z‖ ≤ C * (1 + (B : ℝ))) := by
    let C : ℝ := (H+2)^2
    have hC : 1 ≤ C := by dsimp [C]; nlinarith
    refine ⟨C, by linarith, (by dsimp [C]; exact le_rfl), ?_⟩
    intro d E B L hE
    have hc := clampTime_properties δ hδ
    have he := clampedField_properties δ E B L hE
    let τ := fun t => a + F04PhaseClamp.clampTime δ t
    let e := clampedField E δ
    have ht (t : ℝ) : |τ t| ≤ H+1 := by
      have hh := hc.2.1 t
      rw [abs_of_nonneg (by dsimp [τ]; linarith [ha.1,hh.1])]
      dsimp [τ]; linarith [ha.2,hh.2]
    have hp (f : ℝ → Phase → Phase)
        (hf : Continuous (fun q : ℝ × Phase => f q.1 q.2))
        (hd : ∀ t, Differentiable ℝ (f t))
        (hD : Continuous (fun q : ℝ × Phase => fderiv ℝ (f q.1) q.2))
        (hn : ∀ t z, ‖fderiv ℝ (f t) z‖ ≤ C * (1 + (L : ℝ)))
        (hv : ∀ t z, ‖f t z‖ ≤ C * (1 + (B : ℝ)))
        (heq : ∀ t z, f t z = absoluteClampedFixedField d a E δ t z) :
        ∃ F : F04Flow.GlobalField Phase,
          (∀ t z, F.toFun t z = absoluteClampedFixedField d a E δ t z) ∧
          (∀ t ∈ Set.Icc 0 δ, ∀ z, F.toFun t z = absoluteClampedFixedField d a E δ t z) ∧
          (∀ t, ContDiff ℝ 1 (F.toFun t)) ∧
          Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) ∧
          (∀ t z, ‖fderiv ℝ (F.toFun t) z‖ ≤ C * (1 + (L : ℝ))) ∧
          (F.K : ℝ) ≤ C * (1 + (L : ℝ)) ∧
          (∀ t z, ‖F.toFun t z‖ ≤ C * (1 + (B : ℝ))) := by
      let K : NNReal := ⟨C * (1 + (L : ℝ)), by positivity⟩
      have hlip (t : ℝ) : LipschitzWith K (f t) := by
        apply lipschitzWith_of_nnnorm_fderiv_le (hd t)
        intro z
        exact_mod_cast hn t z
      refine ⟨⟨f, hf, K, hlip⟩, heq, ?_, ?_, hD, hn, le_rfl, hv⟩
      · intro t htt z
        change f t z = _
        exact heq t z
      · intro t
        exact contDiff_one_iff_fderiv.mpr ⟨hd t, hD.comp (continuous_const.prodMk continuous_id)⟩
    cases d with
    | relativistic =>
      let f := F04PhaseClamp.phaseField Dynamics.relativistic e
      have hd (t : ℝ) (z : Phase) := F04PhaseClamp.phaseField_hasFDerivAt Dynamics.relativistic e t (he.2.1 t) z
      have hj := F04PhaseClamp.phaseField_joint_continuity Dynamics.relativistic e he.1 he.2.2.1
      have hl := F04PhaseClamp.phaseField_lipschitz Dynamics.relativistic e L he.2.1 he.2.2.2.2.1
      apply hp f hj.1 (fun t z => (hd t z).1.differentiableAt)
      · convert hj.2 using 1
        funext q
        exact (hd q.1 q.2).2
      · intro t z
        rw [(hd t z).2]
        exact (hl.1 t z).trans (by
          change max (1 : ℝ) (L : ℝ) ≤ C * (1 + (L : ℝ))
          apply max_le <;> nlinarith [L.coe_nonneg])
      · intro t z
        apply max_le
        · exact (F04Velocity.norm_velocity_relativistic_le_one z.2).trans (by nlinarith [B.coe_nonneg])
        · exact (he.2.2.2.1 t z.1).trans (by nlinarith [B.coe_nonneg])
      · intro t z; rfl
    | nonrelativistic =>
      let S (t : ℝ) : Phase →L[ℝ] Space :=
        (ContinuousLinearMap.fst ℝ Space Space) + τ t • (ContinuousLinearMap.snd ℝ Space Space)
      let O (t : ℝ) : Space →L[ℝ] Phase :=
        ((-τ t) • ContinuousLinearMap.id ℝ Space).prod (ContinuousLinearMap.id ℝ Space)
      let f (t : ℝ) (z : Phase) : Phase := O t (e t (S t z))
      let D (t : ℝ) (z : Phase) : Phase →L[ℝ] Phase :=
        (O t).comp ((fderiv ℝ (e t) (S t z)).comp (S t))
      have hs : Continuous S := by
        exact continuous_const.add ((continuous_const.add hc.1).smul continuous_const)
      have ho : Continuous O := by
        exact (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := Space) (F := Space) (G := Space) ℝ).continuous.comp
          (((continuous_const.add hc.1).neg.smul continuous_const).prodMk continuous_const)
      have hmap : Continuous (fun q : ℝ × Phase => (q.1, S q.1 q.2)) :=
        continuous_fst.prodMk ((hs.comp continuous_fst).clm_apply continuous_snd)
      have hfc : Continuous (fun q : ℝ × Phase => f q.1 q.2) :=
        (ho.comp continuous_fst).clm_apply (he.1.comp hmap)
      have hfd (t : ℝ) (z : Phase) : HasFDerivAt (f t) (D t z) z :=
        (O t).hasFDerivAt.comp z (((he.2.1 t) (S t z)).hasFDerivAt.comp z (S t).hasFDerivAt)
      have hDc : Continuous (fun q : ℝ × Phase => D q.1 q.2) :=
        (ho.comp continuous_fst).clm_comp ((he.2.2.1.comp hmap).clm_comp (hs.comp continuous_fst))
      have hsn (t : ℝ) : ‖S t‖ ≤ 1 + (H+1) := by
        calc
          ‖S t‖ ≤ ‖ContinuousLinearMap.fst ℝ Space Space‖ +
              ‖τ t • ContinuousLinearMap.snd ℝ Space Space‖ := norm_add_le _ _
          _ ≤ 1 + |τ t| * 1 := add_le_add (ContinuousLinearMap.norm_fst_le ..)
            (by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ..) (abs_nonneg _))
          _ ≤ 1 + (H+1) := by simpa using ht t
      have hon (t : ℝ) : ‖O t‖ ≤ 1 + (H+1) := by
        rw [ContinuousLinearMap.opNorm_prod]
        apply max_le
        · calc
            _ ≤ ‖-τ t‖ * ‖ContinuousLinearMap.id ℝ Space‖ := norm_smul_le _ _
            _ ≤ (H+1) * 1 := mul_le_mul (by simpa using ht t) (ContinuousLinearMap.norm_id_le) (norm_nonneg _) (by linarith : 0 ≤ H+1)
            _ ≤ 1 + (H+1) := by linarith
        · exact (ContinuousLinearMap.norm_id_le).trans (by linarith)
      apply hp f hfc (fun t z => (hfd t z).differentiableAt)
      · convert hDc using 1
        funext q
        exact (hfd q.1 q.2).fderiv
      · intro t z
        rw [(hfd t z).fderiv]
        calc
          ‖D t z‖ ≤ ‖O t‖ * (‖fderiv ℝ (e t) (S t z)‖ * ‖S t‖) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
          _ ≤ (1 + (H+1)) * ((L : ℝ) * (1 + (H+1))) := mul_le_mul (hon t)
            (mul_le_mul (he.2.2.2.2.1 t (S t z)) (hsn t) (norm_nonneg _) L.coe_nonneg)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
          _ ≤ C * (1 + (L : ℝ)) := by dsimp [C]; nlinarith [sq_nonneg (1 + (H+1))]
      · intro t z
        calc
          ‖f t z‖ ≤ ‖O t‖ * ‖e t (S t z)‖ := (O t).le_opNorm _
          _ ≤ (1 + (H+1)) * (B : ℝ) := mul_le_mul (hon t) (he.2.2.2.1 t (S t z)) (norm_nonneg _) (by positivity)
          _ ≤ C * (1 + (B : ℝ)) := by dsimp [C]; nlinarith [B.coe_nonneg, mul_nonneg hH B.coe_nonneg]
      · intro t z
        rfl
  have hfield (W : Weights) (H δ₀ : ℝ) (hH : 0 ≤ H) (hδ₀ : 0 ≤ δ₀) :
      ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Set.Icc 0 H, ∀ (d : Dynamics) (δ : ℝ), δ ∈ Set.Icc 0 δ₀ →
        ∀ (F G : Distribution) (M₁ M₂ : ℝ),
          (∀ t ∈ Set.Icc 0 δ, Measurable (F t)) →
          (∀ t ∈ Set.Icc 0 δ, Measurable (G t)) →
          Bound0 W δ F M₁ → Bound0 W δ G M₂ →
          ∀ D : ℝ, Dist0 W δ F G D → ∀ t ∈ Set.Icc 0 δ, ∀ x : Space,
            Integrable (fun p : Space => absolutePull d a F t (x, p)) ∧
            Integrable (fun p : Space => absolutePull d a G t (x, p)) ∧
            Integrable (fun y : Space => density (absolutePull d a F) t y • coulomb (x - y)) ∧
            Integrable (fun y : Space => density (absolutePull d a G) t y • coulomb (x - y)) ∧
            ‖electricField (absolutePull d a F) t x -
              electricField (absolutePull d a G) t x‖ ≤ C * D := by
    obtain ⟨C₀,hC₀,hmajor⟩ := transported_density_majorant W (H+δ₀) (add_nonneg hH hδ₀)
    have hα : 1 < densityExponent W := by
      have hm : 1 < min W.a 3 := lt_min W.a_gt (by norm_num)
      dsimp [densityExponent]
      linarith
    let A : Weights := ⟨densityExponent W,W.b,0,hα,W.b_gt,le_rfl⟩
    let K : ℝ := |8 * Real.pi * ∫ r in Set.Ici (0:ℝ), spatialProfile A r|
    have hK : 0 ≤ K := abs_nonneg _
    let C : ℝ := C₀*(K+1)+1
    have hC : 0 < C := by dsimp [C]; positivity
    refine ⟨C,hC,?_⟩
    intro a ha d δ hδ F G M₁ M₂ hFm hGm hF hG D hDist t ht x
    have htH : a+t ∈ Set.Icc 0 (H+δ₀) := ⟨add_nonneg ha.1 ht.1, add_le_add ha.2 (ht.2.trans hδ.2)⟩
    have hdata (U : Distribution) (m : ℝ) (hm : 0 ≤ m) (hUm : Measurable (U t))
        (hUb : ∀ z : Phase, |U t z| ≤ m * F05WeightLogDisplacement.phaseWeight W z) :
        (∀ x : Space, Integrable (fun p : Space => absolutePull d a U t (x,p))) ∧
        (∀ x : Space, Integrable (fun y : Space => density (absolutePull d a U) t y • coulomb (x-y))) ∧
        ∀ x : Space, ‖electricField (absolutePull d a U) t x‖ ≤ C₀*m*K := by
      have hpmeas : Measurable (absolutePull d a U t) := by
        cases d with
        | relativistic => exact hUm
        | nonrelativistic =>
          exact hUm.comp (show Continuous (fun z : Phase => (z.1-(a+t) • z.2,z.2)) by fun_prop).measurable
      let τ : ℝ := match d with
        | .relativistic => 0
        | .nonrelativistic => a+t
      have hτ : τ ∈ Set.Icc 0 (H+δ₀) := by cases d <;> simp only [τ]; exact ⟨le_rfl,add_nonneg hH hδ₀⟩; exact htH
      have henv (z : Phase) : |absolutePull d a U t z| ≤ m * transportedWeight W d τ z := by
        cases d with
        | relativistic => simpa [absolutePull,transportedWeight,τ,F05WeightLogDisplacement.phaseWeight] using hUb z
        | nonrelativistic =>
          simpa [absolutePull,transportedWeight,velocity,τ,F05WeightLogDisplacement.phaseWeight]
            using hUb (z.1-(a+t) • z.2,z.2)
      have hρ := hmajor d τ hτ (absolutePull d a U t) m hpmeas hm henv
      have hmom (x : Space) : Integrable (fun p : Space => absolutePull d a U t (x,p)) := (hρ x).1
      have hden (y : Space) : |density (absolutePull d a U) t y| ≤ C₀*m*spatialWeight A y := by
        simpa [density,spatialWeight,A] using (hρ y).2
      have hrmeas : Measurable (density (absolutePull d a U) t) :=
        hpmeas.stronglyMeasurable.integral_prod_right'.measurable
      have hkmeas : Measurable coulomb := by unfold coulomb; fun_prop
      have hrad (x : Space) := spatialWeight_coulomb_majorant A x
      have hcoul (x : Space) : Integrable (fun y : Space => density (absolutePull d a U) t y • coulomb (x-y)) := by
        apply ((hrad x).1.const_mul (C₀*m)).mono'
          (hrmeas.smul (hkmeas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
        apply ae_of_all
        intro y
        change ‖density (absolutePull d a U) t y • coulomb (x-y)‖ ≤
          (C₀*m)*(spatialWeight A y / ‖x-y‖^2)
        rw [norm_smul,Real.norm_eq_abs,F03Kernel.norm_coulomb]
        exact (mul_le_mul_of_nonneg_right (hden y) (by positivity)).trans_eq (by ring)
      refine ⟨hmom,hcoul,?_⟩
      intro x
      change ‖∫ y : Space, density (absolutePull d a U) t y • coulomb (x-y)‖ ≤ _
      calc
        _ ≤ ∫ y : Space, ‖density (absolutePull d a U) t y • coulomb (x-y)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y : Space, (C₀*m)*(spatialWeight A y / ‖x-y‖^2) := by
          apply integral_mono (hcoul x).norm ((hrad x).1.const_mul _)
          intro y
          change ‖density (absolutePull d a U) t y • coulomb (x-y)‖ ≤
            (C₀*m)*(spatialWeight A y / ‖x-y‖^2)
          rw [norm_smul,Real.norm_eq_abs,F03Kernel.norm_coulomb]
          exact (mul_le_mul_of_nonneg_right (hden y) (by positivity)).trans_eq (by ring)
        _ = (C₀*m)*∫ y : Space, spatialWeight A y / ‖x-y‖^2 := integral_const_mul _ _
        _ ≤ (C₀*m)*K := mul_le_mul_of_nonneg_left
          ((hrad x).2.trans (le_abs_self _)) (mul_nonneg hC₀.le hm)
    obtain ⟨hFm₁,hFc,hFn⟩ := hdata F M₁ hF.1 (hFm t ht) (hF.2 t ht)
    obtain ⟨hGm₂,hGc,hGn⟩ := hdata G M₂ hG.1 (hGm t ht) (hG.2 t ht)
    let U : Distribution := fun t z => F t z-G t z
    obtain ⟨hUm,hUc,hUn⟩ := hdata U D hDist.1 ((hFm t ht).sub (hGm t ht)) (hDist.2 t ht)
    have hpull (s : ℝ) (z : Phase) : absolutePull d a U s z = absolutePull d a F s z-absolutePull d a G s z := by
      cases d <;> rfl
    have hρsub (y : Space) : density (absolutePull d a U) t y =
        density (absolutePull d a F) t y-density (absolutePull d a G) t y := by
      simp only [density,hpull]
      exact integral_sub (hFm₁ y) (hGm₂ y)
    have hfieldsub : electricField (absolutePull d a U) t x =
        electricField (absolutePull d a F) t x-electricField (absolutePull d a G) t x := by
      simp only [electricField,hρsub,sub_smul]
      exact integral_sub (hFc x) (hGc x)
    refine ⟨hFm₁ x,hGm₂ x,hFc x,hGc x,?_⟩
    rw [← hfieldsub]
    have hcoef : C₀*K ≤ C := by dsimp [C]; nlinarith
    exact (hUn x).trans (by nlinarith [mul_le_mul_of_nonneg_right hcoef hDist.1])
  have htransport
      (W : Weights) (δ₀ M : ℝ) (B L : NNReal) (hδ₀ : 0 ≤ δ₀) (hδ₀1 : δ₀ ≤ 1) (hM : 0 ≤ M) :
      ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Set.Icc 0 H, ∀ (d : Dynamics) (δ : ℝ), δ ∈ Set.Icc 0 δ₀ →
        ∀ (E Ê : ℝ → Space → Space),
          F04PhaseClamp.PrescribedSlab δ₀ E B L →
          F04PhaseClamp.PrescribedSlab δ₀ Ê B L →
          ∀ (F Fhat : F04Flow.GlobalField Phase),
            (∀ (t : ℝ) (z : Phase), F.toFun t z = absoluteClampedFixedField d a E δ₀ t z) →
            (∀ (t : ℝ) (z : Phase), Fhat.toFun t z = absoluteClampedFixedField d a Ê δ₀ t z) →
            (∀ t : ℝ, Differentiable ℝ (F.toFun t)) →
            Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) →
            (∀ t : ℝ, Differentiable ℝ (Fhat.toFun t)) →
            Continuous (fun q : ℝ × Phase => fderiv ℝ (Fhat.toFun q.1) q.2) →
            ∀ f₀ : Phase → ℝ, ContDiff ℝ 1 f₀ →
              Bound1 W δ (prescribedTransport F f₀) M →
              Bound1 W δ (prescribedTransport Fhat f₀) M →
              ∀ D : ℝ, 0 ≤ D →
                (∀ t ∈ Set.Icc 0 δ, ∀ x : Space, ‖E t x - Ê t x‖ ≤ D) →
                Dist0 W δ (prescribedTransport F f₀) (prescribedTransport Fhat f₀)
                  (C * δ * D) := by
    obtain ⟨K,hK,hweight⟩ := F05WeightLogDisplacement.phaseWeight_displacement W
    let A : ℝ := (H+2)^2
    have hA : 0 < A := by dsimp [A]; positivity
    have hbounds (a : ℝ) (ha : a ∈ Set.Icc 0 H) (d : Dynamics)
        (E : ℝ → Space → Space) (B L : NNReal)
        (hE : PrescribedSlab δ₀ E B L) (F : GlobalField Phase)
        (hF : ∀ t z, F.toFun t z = absoluteClampedFixedField d a E δ₀ t z) :
        (∀ t z, ‖fderiv ℝ (F.toFun t) z‖ ≤ A*(1+(L:ℝ))) ∧
        (∀ t z, ‖F.toFun t z‖ ≤ A*(1+(B:ℝ))) := by
      obtain ⟨C,hC,hCA,hreg⟩ := hpackage δ₀ hδ₀ hδ₀1 a ha
      obtain ⟨F',heq,hslab,hc1,hjoint,hder,hK,hval⟩ := hreg d E B L hE
      have hequal : F.toFun = F'.toFun := by
        funext t z
        exact (hF t z).trans (heq t z).symm
      rw [hequal]
      exact ⟨fun t z => (hder t z).trans (mul_le_mul_of_nonneg_right hCA (by positivity)),
        fun t z => (hval t z).trans (mul_le_mul_of_nonneg_right hCA (by positivity))⟩
    let V : ℝ := A*(1+(B : ℝ))
    let J : NNReal := ⟨A*(1+(L : ℝ))+1, by positivity⟩
    let Q : ℝ := H+2
    let R : ℝ := V*δ₀
    let C : ℝ := 1 + M * Real.exp (K*R) * Q * Real.exp ((J:ℝ)*δ₀)
    have hV : 0 ≤ V := by dsimp [V]; positivity
    have hJ : 0 < (J:ℝ) := by change 0 < A*(1+(L:ℝ))+1; positivity
    have hQ : 0 < Q := by dsimp [Q]; linarith
    have hR : 0 ≤ R := mul_nonneg hV hδ₀
    have hC : 0 < C := by dsimp [C]; positivity
    refine ⟨C,hC,?_⟩
    intro a ha d δ hδ E Ê hE hÊ F Fhat hF hFhat hdF hDF hdFhat hDFhat f₀ hf₀ hU hVhat D hD herror
    obtain ⟨hder,hvel⟩ := hbounds a ha d E B L hE F hF
    obtain ⟨hderhat,hvelhat⟩ := hbounds a ha d Ê B L hÊ Fhat hFhat
    have hLip (u : ℝ) : LipschitzWith J (F.toFun u) := by
      apply lipschitzWith_of_nnnorm_fderiv_le (hdF u)
      intro z
      have hh : ‖fderiv ℝ (F.toFun u) z‖ ≤ (J:ℝ) := (hder u z).trans (by change A*(1+(L:ℝ)) ≤ A*(1+(L:ℝ))+1; linarith)
      exact_mod_cast hh
    have hfielddiff (u : ℝ) (hu : u ∈ Set.Icc 0 δ) (y : Phase) :
        ‖F.toFun u y - Fhat.toFun u y‖ ≤ Q*D := by
      have huH : u ∈ Set.Icc 0 δ₀ := ⟨hu.1, hu.2.trans hδ.2⟩
      simp only [hF, hFhat, absoluteClampedFixedField,
        (clampTime_properties δ₀ hδ₀).2.2 u huH]
      have hab : 0 ≤ a+u := add_nonneg ha.1 hu.1
      have habQ : a+u ≤ Q := by dsimp [Q]; linarith [ha.2,huH.2]
      cases d with
      | relativistic =>
        simpa using (herror u hu y.1).trans
          (show D ≤ Q*D by dsimp [Q]; nlinarith)
      | nonrelativistic =>
        change max ‖-(a+u) • E u (y.1+(a+u) • y.2) - -(a+u) • Ê u (y.1+(a+u) • y.2)‖
          ‖E u (y.1+(a+u) • y.2) - Ê u (y.1+(a+u) • y.2)‖ ≤ Q*D
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hab]
        apply max_le
        · exact (mul_le_mul_of_nonneg_left (herror u hu _) hab).trans
            (mul_le_mul_of_nonneg_right habQ hD)
        · exact (herror u hu _).trans (show D ≤ Q*D by dsimp [Q]; nlinarith)
    have hinit (y : Phase) : ‖fderiv ℝ f₀ y‖ ≤ M * F05WeightLogDisplacement.phaseWeight W y := by
      have hh := hU.2 0 ⟨le_rfl,hδ.1⟩ y
      have hi : prescribedTransport F f₀ 0 = f₀ := by
        funext y
        simp [prescribedTransport,F04Flow.flow_initial]
      rw [hi] at hh
      exact (le_add_of_nonneg_left (abs_nonneg (f₀ y))).trans hh
    refine ⟨mul_nonneg (mul_nonneg hC.le hδ.1) hD, ?_⟩
    intro t ht z
    have htH : t ≤ δ₀ := ht.2.trans hδ.2
    have hdisp (G : F04Flow.GlobalField Phase) (hv : ∀ u y, ‖G.toFun u y‖ ≤ V) :
        ‖F04Flow.flow G 0 t z-z‖ ≤ R := by
      have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := Set.univ) (f := fun u => F04Flow.flow G u t z)
        (f' := fun u => G.toFun u (F04Flow.flow G u t z))
        (fun u _ => ((F04Flow.flow_trajectory G t z).2 u).hasDerivWithinAt)
        (fun u _ => hv u _) convex_univ (Set.mem_univ t) (Set.mem_univ 0)
      have hh' : ‖F04Flow.flow G 0 t z-z‖ ≤ V*t := by
        simpa only [F04Flow.flow_initial, zero_sub, norm_neg, Real.norm_eq_abs,
          abs_of_nonneg ht.1] using hh
      exact hh'.trans (mul_le_mul_of_nonneg_left htH hV)
    have hx := hdisp F hvel
    have hy := hdisp Fhat hvelhat
    have hlabels : ‖F04Flow.flow Fhat 0 t z-F04Flow.flow F 0 t z‖ ≤
        Q*D*t*Real.exp ((J:ℝ)*δ₀) := by
      let X : ℝ → Phase := fun u => F04Flow.flow F (t-u) t z
      let Y : ℝ → Phase := fun u => F04Flow.flow Fhat (t-u) t z
      have hX (u : ℝ) : HasDerivAt X (-F.toFun (t-u) (X u)) u := by
        have hs : HasDerivAt (fun r : ℝ => t-r) (-1) u := by
          convert! (hasDerivAt_const u t).sub (hasDerivAt_id u) using 1
          all_goals simp
        convert! ((F04Flow.flow_trajectory F t z).2 (t-u)).scomp u hs using 1
        all_goals simp [X]
      have hY (u : ℝ) : HasDerivAt Y (-Fhat.toFun (t-u) (Y u)) u := by
        have hs : HasDerivAt (fun r : ℝ => t-r) (-1) u := by
          convert! (hasDerivAt_const u t).sub (hasDerivAt_id u) using 1
          all_goals simp
        convert! ((F04Flow.flow_trajectory Fhat t z).2 (t-u)).scomp u hs using 1
        all_goals simp [Y]
      have hg := dist_le_of_approx_trajectories_ODE
        (v := fun u y => -F.toFun (t-u) y) (K := J) (a := 0) (b := t)
        (f := X) (g := Y) (f' := fun u => -F.toFun (t-u) (X u))
        (g' := fun u => -Fhat.toFun (t-u) (Y u)) (εf := 0) (εg := Q*D) (δ := 0)
        (fun u => (hLip (t-u)).neg)
        (fun u _ => (hX u).continuousAt.continuousWithinAt)
        (fun u _ => (hX u).hasDerivWithinAt) (by intro u hu; simp)
        (fun u _ => (hY u).continuousAt.continuousWithinAt)
        (fun u _ => (hY u).hasDerivWithinAt) (by
          intro u hu
          rw [dist_neg_neg, dist_eq_norm, norm_sub_rev]
          exact hfielddiff (t-u) ⟨by linarith [hu.2], by linarith [hu.1,ht.2]⟩ _)
        (by simp [X,Y,F04Flow.flow_initial]) t ⟨ht.1,le_rfl⟩
      have hgb : gronwallBound 0 (J:ℝ) (Q*D) t ≤ Q*D*t*Real.exp ((J:ℝ)*δ₀) := by
        have he : Real.exp ((J:ℝ)*t)-1 ≤ ((J:ℝ)*t)*Real.exp ((J:ℝ)*t) := by
          have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-((J:ℝ)*t)))
            (Real.exp_pos ((J:ℝ)*t)).le
          rw [← Real.exp_add] at hh
          simp only [neg_add_cancel, Real.exp_zero] at hh
          nlinarith
        simp only [gronwallBound_of_K_ne_0 hJ.ne', zero_mul, zero_add]
        calc
          _ ≤ (Q*D)/(J:ℝ)*(((J:ℝ)*t)*Real.exp ((J:ℝ)*t)) :=
            mul_le_mul_of_nonneg_left he (by positivity)
          _ = Q*D*t*Real.exp ((J:ℝ)*t) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htH hJ.le))
            (mul_nonneg (mul_nonneg hQ.le hD) ht.1)
      have hg' : ‖F04Flow.flow Fhat 0 t z-F04Flow.flow F 0 t z‖ ≤
          gronwallBound 0 (J:ℝ) (Q*D) t := by
        simpa [X,Y,dist_eq_norm,norm_sub_rev] using hg
      exact hg'.trans hgb
    have hgrad (y : Phase) (hy : y ∈ Metric.closedBall z R) :
        ‖fderiv ℝ f₀ y‖ ≤ M * Real.exp (K*R) * F05WeightLogDisplacement.phaseWeight W z := by
      have hdist : ‖y-z‖ ≤ R := by simpa [Metric.mem_closedBall,dist_eq_norm] using hy
      exact (hinit y).trans (by
        calc
          _ ≤ M * (Real.exp (K*‖y-z‖) * F05WeightLogDisplacement.phaseWeight W z) :=
            mul_le_mul_of_nonneg_left (hweight z y) hM
          _ ≤ _ := by
            have hh := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdist hK))
                ((F05WeightLogDisplacement.phaseWeight_positive_contDiff W).2 z).le) hM
            simpa only [mul_assoc] using hh)
    have hm := Convex.norm_image_sub_le_of_norm_fderiv_le
      (s := Metric.closedBall z R) (fun y _ => (hf₀.differentiable (by norm_num)) y)
      hgrad (convex_closedBall z R)
      (show F04Flow.flow F 0 t z ∈ Metric.closedBall z R by simpa [Metric.mem_closedBall,dist_eq_norm] using hx)
      (show F04Flow.flow Fhat 0 t z ∈ Metric.closedBall z R by simpa [Metric.mem_closedBall,dist_eq_norm] using hy)
    change |f₀ (F04Flow.flow F 0 t z)-f₀ (F04Flow.flow Fhat 0 t z)| ≤ _
    have hcoef : M*Real.exp (K*R)*Q*Real.exp ((J:ℝ)*δ₀) ≤ C := by dsimp [C]; linarith
    calc
      _ = ‖f₀ (F04Flow.flow Fhat 0 t z)-f₀ (F04Flow.flow F 0 t z)‖ := by rw [Real.norm_eq_abs, abs_sub_comm]
      _ ≤ (M*Real.exp (K*R)*F05WeightLogDisplacement.phaseWeight W z) *
          ‖F04Flow.flow Fhat 0 t z-F04Flow.flow F 0 t z‖ := hm
      _ ≤ (M*Real.exp (K*R)*F05WeightLogDisplacement.phaseWeight W z) *
          (Q*D*t*Real.exp ((J:ℝ)*δ₀)) := mul_le_mul_of_nonneg_left hlabels
            (by positivity [(F05WeightLogDisplacement.phaseWeight_positive_contDiff W).2 z])
      _ = (M*Real.exp (K*R)*Q*Real.exp ((J:ℝ)*δ₀))*t*D*
          F05WeightLogDisplacement.phaseWeight W z := by ring
      _ ≤ C*δ*D*F05WeightLogDisplacement.phaseWeight W z := by
        apply mul_le_mul_of_nonneg_right _ ((F05WeightLogDisplacement.phaseWeight_positive_contDiff W).2 z).le
        apply mul_le_mul_of_nonneg_right _ hD
        exact mul_le_mul hcoef ht.2 ht.1 hC.le
  obtain ⟨Cₜ,hCₜ,htrans⟩ := htransport W δ M B L hδ.le hδ1 hM
  obtain ⟨Cₑ,hCₑ,hfield⟩ := hfield W H δ hH hδ.le
  let τ : ℝ := min δ ((2*Cₜ*Cₑ)⁻¹)
  have hprod : 0 < 2*Cₜ*Cₑ := by positivity
  have hτ : 0 < τ := lt_min hδ (inv_pos.mpr hprod)
  have hτδ : τ ≤ δ := min_le_left _ _
  have hsmall : Cₜ*τ*Cₑ ≤ (1/2:ℝ) := by
    have hh := mul_le_mul_of_nonneg_right (min_le_right δ ((2*Cₜ*Cₑ)⁻¹)) hprod.le
    rw [inv_mul_cancel₀ hprod.ne'] at hh
    change τ*(2*Cₜ*Cₑ) ≤ 1 at hh
    nlinarith
  refine ⟨τ,hτ,hτδ,?_⟩
  intro a ha f₀ U G hU
  have hf₀ : ContDiff ℝ 1 f₀ := by
    have hi : U 0 0 = f₀ := funext (hU.zeroth 0)
    rw [← hi]
    exact (hU.control 0).c1 0 ⟨le_rfl,hδ.le⟩
  have htδ (t : ℝ) (ht : t ∈ Set.Icc 0 τ) : t ∈ Set.Icc 0 δ := ⟨ht.1,ht.2.trans hτδ⟩
  have hb1 (n : ℕ) : Bound1 W τ (U n) M :=
    ⟨hM,fun t ht z => (hU.control n).bound t (htδ t ht) z⟩
  have hb0 (n : ℕ) : Bound0 W τ (U n) M := by
    refine ⟨hM,?_⟩
    intro t ht z
    exact (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (U n t) z))).trans ((hb1 n).2 t ht z)
  have hm (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc 0 τ) : Measurable (U n t) :=
    ((hU.control n).c1 t (htδ t ht)).continuous.measurable
  have hs (n : ℕ) : U (n+1) = prescribedTransport (G n) f₀ := by
    funext t z
    exact hU.successor n t z
  have hbt (n : ℕ) : Bound1 W τ (prescribedTransport (G n) f₀) M := by
    rw [← hs n]
    exact hb1 (n+1)
  intro n
  induction n with
  | zero =>
    simp only [pow_zero,mul_one]
    refine ⟨by positivity,?_⟩
    intro t ht z
    calc
      |U (0+1) t z-U 0 t z| ≤ |U (0+1) t z|+|U 0 t z| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (U (0+1) t z) (U 0 t z)
      _ ≤ M*F05WeightLogDisplacement.phaseWeight W z+M*F05WeightLogDisplacement.phaseWeight W z :=
        add_le_add ((hb0 1).2 t ht z) ((hb0 0).2 t ht z)
      _ = 2*M*F05WeightLogDisplacement.phaseWeight W z := by ring
  | succ n ih =>
    let D : ℝ := 2*M*(1/2:ℝ)^n
    have hD : 0 ≤ D := ih.1
    have herr (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (x : Space) :
        ‖electricField (absolutePull d a (U (n+1))) t x-
          electricField (absolutePull d a (U n)) t x‖ ≤ Cₑ*D :=
      (hfield a ha d τ ⟨hτ.le,hτδ⟩ (U (n+1)) (U n) M M
        (hm (n+1)) (hm n) (hb0 (n+1)) (hb0 n) D ih t ht x).2.2.2.2
    have hh := htrans a ha d τ ⟨hτ.le,hτδ⟩
      (electricField (absolutePull d a (U (n+1)))) (electricField (absolutePull d a (U n)))
      (hU.field_control (n+1)) (hU.field_control n) (G (n+1)) (G n)
      (hU.field_eq (n+1)) (hU.field_eq n)
      (fun t => (hU.field_c1 (n+1) t).differentiable (by norm_num))
      (hU.field_derivative_continuous (n+1))
      (fun t => (hU.field_c1 n t).differentiable (by norm_num))
      (hU.field_derivative_continuous n) f₀ hf₀ (hbt (n+1)) (hbt n)
      (Cₑ*D) (mul_nonneg hCₑ.le hD) herr
    rw [hs (n+1),hs n]
    refine ⟨by positivity,?_⟩
    intro t ht z
    apply (hh.2 t ht z).trans
    apply mul_le_mul_of_nonneg_right _ ((F05WeightLogDisplacement.phaseWeight_positive_contDiff W).2 z).le
    calc
      Cₜ*τ*(Cₑ*D) = (Cₜ*τ*Cₑ)*D := by ring
      _ ≤ (1/2:ℝ)*D := mul_le_mul_of_nonneg_right hsmall hD
      _ = 2*M*(1/2:ℝ)^(n+1) := by dsimp [D]; rw [pow_succ]; ring

end HFM.F06

end reviewed_replay_3

section reviewed_replay_4
-- REVIEWED MODULE HFM.F06AbsoluteActualLimitFieldData

open HFM.Evolution.LocalConstruction

open MeasureTheory
namespace HFM.F06
open HFM.F05

/-- Precisely the actual field output of reviewed L11; no regularity of F is assumed. -/
structure AbsoluteActualLimitFieldData (d : Dynamics) (a τ : ℝ) (B L : NNReal)
    (U : ℕ → Distribution) (F : Distribution) : Prop where
  field_control : F04PhaseClamp.PrescribedSlab τ (electricField (absolutePull d a F)) B L
  regular : ∀ t ∈ Set.Icc 0 τ,
    ContDiff ℝ 1 (electricField (absolutePull d a F) t) ∧
    ∀ x : Space,
      Integrable (fun p : Space => absolutePull d a F t (x, p)) ∧
      Integrable (fun y : Space => density (absolutePull d a F) t y • coulomb (x - y)) ∧
      HasFDerivAt (electricField (absolutePull d a F) t)
        (fderiv ℝ (electricField (absolutePull d a F) t) x) x
  convergence : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ t ∈ Set.Icc 0 τ, ∀ x : Space,
      ‖electricField (absolutePull d a (U n)) t x -
        electricField (absolutePull d a F) t x‖ ≤ ε ∧
      ‖fderiv ℝ (electricField (absolutePull d a (U n)) t) x -
        fderiv ℝ (electricField (absolutePull d a F) t) x‖ ≤ ε

end HFM.F06

end reviewed_replay_4

section reviewed_replay_5
-- REVIEWED MODULE F06AbsoluteFieldValueDifference

open HFM.Evolution.LocalConstruction
open MeasureTheory
namespace HFM.F06
open HFM.F05 HFM.F04Flow
set_option maxHeartbeats 1800000
theorem absolute_field_value_difference_bound (W : Weights) (a H : ℝ) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : Dynamics) (δ : ℝ), δ ∈ Set.Icc 0 H →
      ∀ (F G : Distribution) (M₁ M₂ : ℝ),
        (∀ t ∈ Set.Icc 0 δ, Measurable (F t)) →
        (∀ t ∈ Set.Icc 0 δ, Measurable (G t)) →
        Bound0 W δ F M₁ → Bound0 W δ G M₂ →
        ∀ D : ℝ, Dist0 W δ F G D → ∀ t ∈ Set.Icc 0 δ, ∀ x : Space,
          Integrable (fun p : Space => absolutePull d a F t (x, p)) ∧
          Integrable (fun p : Space => absolutePull d a G t (x, p)) ∧
          Integrable (fun y : Space => density (absolutePull d a F) t y • coulomb (x - y)) ∧
          Integrable (fun y : Space => density (absolutePull d a G) t y • coulomb (x - y)) ∧
          ‖electricField (absolutePull d a F) t x -
            electricField (absolutePull d a G) t x‖ ≤ C * D := by

  have hvalue (W : Weights) (H : ℝ) (hH : 0 ≤ H) :
      ∃ C : ℝ, 0 < C ∧ ∀ (d : Dynamics) (δ : ℝ), δ ∈ Set.Icc 0 H →
        ∀ (F G : Distribution) (M₁ M₂ : ℝ),
          (∀ t ∈ Set.Icc 0 δ, Measurable (F t)) →
          (∀ t ∈ Set.Icc 0 δ, Measurable (G t)) →
          Bound0 W δ F M₁ → Bound0 W δ G M₂ →
          ∀ D : ℝ, Dist0 W δ F G D → ∀ t ∈ Set.Icc 0 δ, ∀ x : Space,
            Integrable (fun p : Space => physicalPull d F t (x, p)) ∧
            Integrable (fun p : Space => physicalPull d G t (x, p)) ∧
            Integrable (fun y : Space => density (physicalPull d F) t y • coulomb (x - y)) ∧
            Integrable (fun y : Space => density (physicalPull d G) t y • coulomb (x - y)) ∧
            ‖electricField (physicalPull d F) t x -
              electricField (physicalPull d G) t x‖ ≤ C * D := by
    obtain ⟨A,hA,hmajor⟩ := transported_density_majorant W H hH
    have hexp : 1 < densityExponent W := by
      have hh : 1 < min W.a 3 := lt_min W.a_gt (by norm_num)
      dsimp [densityExponent]; linarith
    let Q : Weights := ⟨densityExponent W,W.b,0,hexp,W.b_gt,le_rfl⟩
    let K : ℝ := |8*Real.pi*∫ r in Set.Ici (0:ℝ), spatialProfile Q r|
    refine ⟨A*(K+1),mul_pos hA (by dsimp [K]; positivity),?_⟩
    intro d δ hδ F G m n hFm hGm hF hG D hD t ht x
    let s : ℝ := match d with | .relativistic => 0 | .nonrelativistic => t
    have hs : s ∈ Set.Icc 0 H := by
      cases d <;> simp only [s]
      · exact ⟨le_rfl,hH⟩
      · exact ⟨ht.1,ht.2.trans hδ.2⟩
    have hestimate (g : Phase → ℝ) (b : ℝ) (hb : 0 ≤ b) (hg : Measurable g)
        (hgb : ∀ z, |g z| ≤ b*transportedWeight W d s z) :
        (∀ y : Space, Integrable (fun p : Space => g (y,p))) ∧
        (∀ y : Space, Integrable (fun z : Space => (∫ p : Space, g (z,p)) • coulomb (y-z))) ∧
        ∀ y : Space, ‖∫ z : Space, (∫ p : Space, g (z,p)) • coulomb (y-z)‖ ≤ A*b*K := by
      have hρ := hmajor d s hs g b hg hb hgb
      have hm : Measurable (fun z : Space => ∫ p : Space, g (z,p)) :=
        hg.stronglyMeasurable.integral_prod_right'.measurable
      have henv (z : Space) : |∫ p : Space, g (z,p)| ≤ A*b*spatialWeight Q z := by
        simpa [density,spatialWeight,Q] using (hρ z).2
      have hnorm (y z : Space) : ‖(∫ p : Space, g (z,p)) • coulomb (y-z)‖ ≤
          (A*b)*(spatialWeight Q z/‖y-z‖^2) := by
        rw [norm_smul,Real.norm_eq_abs,F03Kernel.norm_coulomb]
        exact (mul_le_mul_of_nonneg_right (henv z) (show 0 ≤ (‖y-z‖^2)⁻¹ by positivity)).trans_eq (by ring)
      have hc (y : Space) : Integrable (fun z : Space => (∫ p : Space, g (z,p)) • coulomb (y-z)) := by
        apply ((spatialWeight_coulomb_majorant Q y).1.const_mul (A*b)).mono'
          (hm.smul ((show Measurable coulomb by unfold coulomb; fun_prop).comp
            (measurable_const.sub measurable_id))).aestronglyMeasurable
        exact ae_of_all _ (hnorm y)
      refine ⟨fun y => (hρ y).1,hc,?_⟩
      intro y
      have hn := norm_integral_le_of_norm_le (f := fun z : Space => (∫ p : Space, g (z,p)) • coulomb (y-z))
        ((spatialWeight_coulomb_majorant Q y).1.const_mul (A*b)) (ae_of_all _ (hnorm y))
      rw [integral_const_mul] at hn
      exact hn.trans (mul_le_mul_of_nonneg_left
        ((spatialWeight_coulomb_majorant Q y).2.trans (le_abs_self _)) (mul_nonneg hA.le hb))
    have hp (U : Distribution) (b : ℝ) (hu : Measurable (U t))
        (huB : ∀ z, |U t z| ≤ b*F05WeightLogDisplacement.phaseWeight W z) :
        Measurable (physicalPull d U t) ∧
          ∀ z, |physicalPull d U t z| ≤ b*transportedWeight W d s z := by
      cases d with
      | relativistic =>
        exact ⟨hu,by simpa [physicalPull,transportedWeight,s,F05WeightLogDisplacement.phaseWeight] using huB⟩
      | nonrelativistic =>
        refine ⟨hu.comp (show Continuous (fun z : Phase => (z.1-t • z.2,z.2)) by fun_prop).measurable,?_⟩
        intro z
        simpa [physicalPull,transportedWeight,s,velocity,F05WeightLogDisplacement.phaseWeight] using huB (z.1-t • z.2,z.2)
    obtain ⟨hfm,hfb⟩ := hp F m (hFm t ht) (hF.2 t ht)
    obtain ⟨hgm,hgb⟩ := hp G n (hGm t ht) (hG.2 t ht)
    obtain ⟨hfi,hfc,hfn⟩ := hestimate _ m hF.1 hfm hfb
    obtain ⟨hgi,hgc,hgn⟩ := hestimate _ n hG.1 hgm hgb
    let J : Distribution := fun r z => F r z-G r z
    obtain ⟨hjm,hjb⟩ := hp J D ((hFm t ht).sub (hGm t ht)) (hD.2 t ht)
    obtain ⟨hji,hjc,hjn⟩ := hestimate _ D hD.1 hjm hjb
    have hsub (z : Phase) : physicalPull d J t z = physicalPull d F t z-physicalPull d G t z := by
      cases d <;> rfl
    have hρ (y : Space) : density (physicalPull d J) t y =
        density (physicalPull d F) t y-density (physicalPull d G) t y := by
      simp only [density,hsub]; exact integral_sub (hfi y) (hgi y)
    have he : electricField (physicalPull d F) t x-electricField (physicalPull d G) t x =
        electricField (physicalPull d J) t x := by
      simp only [electricField,hρ,sub_smul]; exact (integral_sub (hfc x) (hgc x)).symm
    refine ⟨hfi x,hgi x,hfc x,hgc x,?_⟩
    rw [he]
    exact (hjn x).trans (by nlinarith [mul_nonneg hA.le hD.1])
  let S : ℝ := |a| + H
  have hS : 0 ≤ S := add_nonneg (abs_nonneg a) hH
  obtain ⟨C,hC,hv⟩ := hvalue W S hS
  refine ⟨C,hC,?_⟩
  intro d δ hδ F G M₁ M₂ hFm hGm hF hG D hDist t ht x
  let c := F04PhaseClamp.clampTime δ
  have hc (s : ℝ) : c s ∈ Set.Icc 0 δ := by
    exact ⟨le_min (le_max_right _ _) hδ.1,min_le_right _ _⟩
  have hct : c t = t := by
    simp only [c,F04PhaseClamp.clampTime,max_eq_left ht.1,min_eq_left ht.2]
  let V (U : Distribution) : Distribution := fun s z => U (c (s-a)) z
  let R (U : Distribution) : Distribution := fun s z => U (c (-s-a)) (z.1,-z.2)
  have hweight (z : Phase) : F05WeightLogDisplacement.phaseWeight W (z.1,-z.2) =
      F05WeightLogDisplacement.phaseWeight W z := by
    simp [F05WeightLogDisplacement.phaseWeight,spatialWeight,momentumWeight,bracket,gamma]
  have hvm (U : Distribution) (hm : ∀ s ∈ Set.Icc 0 δ, Measurable (U s)) :
      ∀ s ∈ Set.Icc 0 S, Measurable (V U s) := by
    intro s _; exact hm _ (hc _)
  have hrm (U : Distribution) (hm : ∀ s ∈ Set.Icc 0 δ, Measurable (U s)) :
      ∀ s ∈ Set.Icc 0 S, Measurable (R U s) := by
    intro s _
    exact (hm _ (hc _)).comp (show Continuous (fun z : Phase => (z.1,-z.2)) by fun_prop).measurable
  have hvb (U : Distribution) (m : ℝ) (hb : Bound0 W δ U m) : Bound0 W S (V U) m := by
    refine ⟨hb.1,?_⟩; intro s _ z; exact hb.2 _ (hc _) z
  have hrb (U : Distribution) (m : ℝ) (hb : Bound0 W δ U m) : Bound0 W S (R U) m := by
    refine ⟨hb.1,?_⟩; intro s _ z
    simpa only [hweight] using hb.2 _ (hc _) (z.1,-z.2)
  have hvd : Dist0 W S (V F) (V G) D := by
    refine ⟨hDist.1,?_⟩; intro s _ z; exact hDist.2 _ (hc _) z
  have hrd : Dist0 W S (R F) (R G) D := by
    refine ⟨hDist.1,?_⟩; intro s _ z
    simpa only [hweight] using hDist.2 _ (hc _) (z.1,-z.2)
  have hp (U : Distribution) : physicalPull d (V U) (a+t) = absolutePull d a U t := by
    have he : V U (a+t) = U t := by
      funext z; dsimp [V]; rw [add_sub_cancel_left,hct]
    funext z; cases d <;> simp [physicalPull,absolutePull,he]
  have hrp (U : Distribution) (y p : Space) :
      physicalPull d (R U) (-(a+t)) (y,-p) = absolutePull d a U t (y,p) := by
    have he : R U (-(a+t)) = fun z : Phase => U t (z.1,-z.2) := by
      funext z; dsimp [R]; rw [show -(-(a+t))-a=t by ring,hct]
    cases d <;> simp only [physicalPull,absolutePull,he]
    · simp only [neg_neg]
    · simp only [smul_neg,neg_smul,neg_neg]
  have hden (U : Distribution) : density (physicalPull d (R U)) (-(a+t)) =
      density (absolutePull d a U) t := by
    funext y
    change (∫ p : Space, physicalPull d (R U) (-(a+t)) (y,p)) = _
    rw [← integral_neg_eq_self (fun p : Space => physicalPull d (R U) (-(a+t)) (y,p)) volume]
    simp only [hrp,HFM.density]
  have her (U : Distribution) : electricField (physicalPull d (R U)) (-(a+t)) =
      electricField (absolutePull d a U) t := by
    funext y; simp only [HFM.electricField,hden]
  have hupper : a+t ≤ S ∧ -(a+t) ≤ S := by
    dsimp [S]; constructor <;> linarith [le_abs_self a,neg_le_abs a,ht.1,ht.2,hδ.2]
  by_cases hb : 0 ≤ a+t
  · have hh := hv d S ⟨hS,le_rfl⟩ (V F) (V G) M₁ M₂ (hvm F hFm) (hvm G hGm)
      (hvb F M₁ hF) (hvb G M₂ hG) D hvd (a+t) ⟨hb,hupper.1⟩ x
    simpa only [HFM.electricField,HFM.density,hp] using hh
  · have hh := hv d S ⟨hS,le_rfl⟩ (R F) (R G) M₁ M₂ (hrm F hFm) (hrm G hGm)
      (hrb F M₁ hF) (hrb G M₂ hG) D hrd (-(a+t)) ⟨by linarith,hupper.2⟩ x
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa only [hrp] using hh.1.comp_neg
    · simpa only [hrp] using hh.2.1.comp_neg
    · simpa only [hden] using hh.2.2.1
    · simpa only [hden] using hh.2.2.2.1
    · simpa only [her] using hh.2.2.2.2

end HFM.F06

end reviewed_replay_5

section reviewed_replay_6
-- REVIEWED MODULE F06AbsoluteGradientDifference

open HFM.Evolution.LocalConstruction

namespace HFM.F06
open HFM.F05 HFM.F04Flow HFM.F03Field HFM.F04PhaseClamp Filter MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
theorem absolute_field_gradient_difference_bound (W : Weights) (a H M : ℝ)
    (hH : 0 ≤ H) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : Dynamics) (δ : ℝ), δ ∈ Set.Icc 0 H →
      ∀ F G : Distribution, FixedDensityControl W δ M F →
        FixedDensityControl W δ M G →
        ∀ D : ℝ, Dist0 W δ F G D →
        (∀ t ∈ Set.Icc 0 δ,
          ContDiff ℝ 1 (electricField (absolutePull d a F) t) ∧
          ContDiff ℝ 1 (electricField (absolutePull d a G) t) ∧
          ∀ x : Space,
            Integrable (fun p : Space => absolutePull d a F t (x, p)) ∧
            Integrable (fun p : Space => absolutePull d a G t (x, p)) ∧
            Integrable (fun y : Space => density (absolutePull d a F) t y • coulomb (x - y)) ∧
            Integrable (fun y : Space => density (absolutePull d a G) t y • coulomb (x - y))) ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t ∈ Set.Icc 0 δ, ∀ x : Space,
          ‖fderiv ℝ (electricField (absolutePull d a F) t) x -
            fderiv ℝ (electricField (absolutePull d a G) t) x‖ ≤
              C * (ε + (1 + |Real.log ε|) * D) := by
  have clampTime_properties (S : ℝ) (hS : 0 ≤ S) :
      Continuous (clampTime S) ∧
      (∀ t : ℝ, clampTime S t ∈ Set.Icc 0 S) ∧
      (∀ t ∈ Set.Icc 0 S, clampTime S t = t) := by
    refine ⟨(continuous_id.max continuous_const).min continuous_const, ?_, ?_⟩
    · intro t
      exact ⟨le_min (le_max_right t 0) hS, min_le_right _ _⟩
    · intro t ht
      simp only [clampTime, max_eq_left ht.1, min_eq_left ht.2]
  let clampedField (E : ℝ → Space → Space) (S t : ℝ) (x : Space) := E (clampTime S t) x
  have clampedField_properties (S : ℝ) (E : ℝ → Space → Space)
      (B L : NNReal) (hE : PrescribedSlab S E B L) :
      Continuous (fun q : ℝ × Space => clampedField E S q.1 q.2) ∧
      (∀ t : ℝ, Differentiable ℝ (clampedField E S t)) ∧
      Continuous (fun q : ℝ × Space => fderiv ℝ (clampedField E S q.1) q.2) ∧
      (∀ t x, ‖clampedField E S t x‖ ≤ (B : ℝ)) ∧
      (∀ t x, ‖fderiv ℝ (clampedField E S t) x‖ ≤ (L : ℝ)) ∧
      (∀ t ∈ Set.Icc 0 S, ∀ x, clampedField E S t x = E t x) := by
    have hc := clampTime_properties S hE.nonneg
    have hmap : Continuous (fun q : ℝ × Space => (clampTime S q.1, q.2)) :=
      (hc.1.comp continuous_fst).prodMk continuous_snd
    have hrange : ∀ q : ℝ × Space, (clampTime S q.1, q.2) ∈ slab S := by
      intro q
      exact hc.2.1 q.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hE.continuous.comp_continuous hmap hrange
    · intro t
      exact hE.spatial_differentiable _ (hc.2.1 t)
    · exact hE.derivative_continuous.comp_continuous hmap hrange
    · intro t x
      exact hE.field_bound _ (hc.2.1 t) x
    · intro t x
      exact hE.derivative_bound _ (hc.2.1 t) x
    · intro t ht x
      unfold clampedField
      rw [hc.2.2 t ht]
  let DensityFamilyControl (W : Weights) (H M G : ℝ) (ρ : ℝ → Space → ℝ) : Prop :=
    (∀ t ∈ Set.Icc 0 H, F03Field.DensityControl W M (ρ t)) ∧
    ContinuousOn (fun q : ℝ × Space => ρ q.1 q.2) (slab H) ∧
    ContinuousOn (fun q : ℝ × Space => fderiv ℝ (ρ q.1) q.2) (slab H) ∧
    (∀ t ∈ Set.Icc 0 H, ∀ x : Space, ‖fderiv ℝ (ρ t) x‖ ≤ G)
  have field_parameter_regular (W : Weights) (H M G : ℝ)
      (hH : 0 ≤ H) (hM : 0 ≤ M) (hG : 0 ≤ G) :
      ∃ B L : NNReal, ∀ ρ : ℝ → Space → ℝ,
        DensityFamilyControl W H M G ρ →
        F04PhaseClamp.PrescribedSlab H (fun t => F03Field.field (ρ t)) B L ∧
        ∀ t ∈ Set.Icc 0 H,
          ContDiff ℝ 1 (F03Field.field (ρ t)) ∧
          ∀ x : Space, Integrable (fun y : Space => ρ t y • coulomb (x - y)) := by
    obtain ⟨A, hA, hlog⟩ := F03Field.field_gradient_log_bound W M hM
    let D : ℝ := 8 * Real.pi * ∫ r in Set.Ici (0 : ℝ), spatialProfile W r
    let B : NNReal := ⟨M * |D|, mul_nonneg hM (abs_nonneg D)⟩
    let L : NNReal := ⟨A * (1 + Real.log (1 + G)), by
      apply mul_nonneg hA.le
      linarith [Real.log_nonneg (show 1 ≤ 1 + G by linarith)]⟩
    refine ⟨B, L, ?_⟩
    intro ρ hρ
    have hspatial (t : ℝ) (ht : t ∈ Set.Icc 0 H) :
        ContDiff ℝ 1 (F03Field.field (ρ t)) :=
      (F03Field.field_principal_value W M (ρ t) (hρ.1 t ht)).1
    have hbr1 (x : Space) : 1 ≤ bracket x := by
      unfold bracket
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])
    have hbrpos (x : Space) : 0 < bracket x := lt_of_lt_of_le zero_lt_one (hbr1 x)
    have hbrnorm (x : Space) : ‖x‖ ≤ bracket x := by
      unfold bracket
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])
    have hwle (x : Space) : spatialWeight W x ≤ bracket x ^ (-W.a) := by
      have hl : 1 ≤ logWeight (bracket x) := by
        unfold logWeight
        linarith [Real.log_nonneg (hbr1 x)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (hbrpos x).le _)
        (Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr W.sigma_nonneg))
    have hw1 (x : Space) : spatialWeight W x ≤ 1 :=
      (hwle x).trans (Real.rpow_le_one_of_one_le_of_nonpos (hbr1 x) (by linarith [W.a_gt]))
    have hshift (R : ℝ) (hR : 0 ≤ R) (x : Space) (hx : ‖x‖ ≤ R) (z : Space) :
        spatialWeight W (x-z) ≤ (R+2)^W.a * bracket z ^ (-W.a) := by
      have hRp : 0 < R+2 := by linarith
      have hgeom : bracket z ≤ (R+2) * bracket (x-z) := by
        have hb := sqrt_one_add_norm_sq_le z
        have hn := norm_sub_le_norm_sub_add_norm_sub (0 : Space) x z
        simp only [zero_sub, norm_neg] at hn
        have h1 := hbr1 (x-z)
        have h2 := hbrnorm (x-z)
        change bracket z ≤ _ at hb
        nlinarith only [hb, hn, hx, h1, h2, mul_nonneg (show 0 ≤ R+1 by linarith) (show 0 ≤ bracket (x-z)-1 by linarith)]
      have hdiv : bracket z / (R+2) ≤ bracket (x-z) := by
        apply (div_le_iff₀ hRp).mpr
        nlinarith only [hgeom]
      calc
        _ ≤ bracket (x-z)^(-W.a) := hwle _
        _ ≤ (bracket z / (R+2))^(-W.a) :=
          Real.rpow_le_rpow_of_nonpos (div_pos (hbrpos z) hRp) hdiv (by linarith [W.a_gt])
        _ = _ := by
          rw [Real.div_rpow (hbrpos z).le hRp.le, Real.rpow_neg hRp.le, div_inv_eq_mul]
          ring
    have hkinv (z : Space) (hz : 1 ≤ ‖z‖) (k : ℕ) :
        (‖z‖ ^ k)⁻¹ ≤ (2 : ℝ)^k * (bracket z ^ k)⁻¹ := by
      have hn : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz
      have hb : bracket z ≤ 2 * ‖z‖ := by
        have hh := sqrt_one_add_norm_sq_le z
        change bracket z ≤ _ at hh
        linarith only [hh, hz]
      have hp := pow_le_pow_left₀ (hbrpos z).le hb k
      rw [mul_pow] at hp
      have hh : 1 / ‖z‖^k ≤ (2:ℝ)^k / bracket z^k := by
        apply (div_le_div_iff₀ (pow_pos hn k) (pow_pos (hbrpos z) k)).mpr
        simpa using hp
      simpa only [div_eq_mul_inv, one_mul] using hh
    have hKmeas : Measurable coulomb := by unfold coulomb; fun_prop
    have hrhoM (t : ℝ) (ht : t ∈ Set.Icc 0 H) (y : Space) : |ρ t y| ≤ M := by
      exact ((hρ.1 t ht).envelope y).trans (by nlinarith only [mul_le_mul_of_nonneg_left (hw1 y) hM])
    have hnearKernel : IntegrableOn (fun z : Space => (‖z‖ ^ 2)⁻¹) (Metric.ball 0 1) := by
      apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2)
        (by simp [Space]) (by norm_num [Space]) ?_ (by fun_prop)
      filter_upwards [] with z
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
        one_mul, Real.rpow_neg (norm_nonneg _), Real.rpow_two]
    have hparameter (z : Space) : ContinuousOn (fun q : ℝ × Space => ρ q.1 (q.2-z)) (slab H) := by
      have hc : Continuous (fun q : ℝ × Space => (q.1, q.2-z)) := by fun_prop
      exact hρ.2.1.comp hc.continuousOn (fun _ hq => hq)
    have hfieldcont : ContinuousOn (fun q : ℝ × Space => F03Field.field (ρ q.1) q.2) (slab H) := by
      let N : Set Space := Metric.ball 0 1
      let O : Set Space := {z | 1 ≤ ‖z‖}
      have hO : MeasurableSet O := (isClosed_le continuous_const continuous_norm).measurableSet
      have hn : ContinuousOn (fun q : ℝ × Space => ∫ z in N, ρ q.1 (q.2-z) • coulomb z) (slab H) := by
        apply continuousOn_of_dominated (bound := fun z : Space => M * (‖z‖^2)⁻¹)
        · intro q hq
          exact (((hρ.1 q.1 hq).c1.continuous.comp (continuous_const.sub continuous_id)).measurable.smul hKmeas).aestronglyMeasurable
        · intro q hq
          filter_upwards [] with z
          rw [norm_smul, Real.norm_eq_abs, F03Kernel.norm_coulomb]
          exact mul_le_mul_of_nonneg_right (hrhoM q.1 hq (q.2-z)) (inv_nonneg.mpr (sq_nonneg _))
        · exact hnearKernel.const_mul M
        · exact Filter.Eventually.of_forall (fun z => (hparameter z).smul continuousOn_const)
      have hrepr (q : ℝ × Space) (hq : q ∈ slab H) :
          F03Field.field (ρ q.1) q.2 = (∫ z in N, ρ q.1 (q.2-z) • coulomb z) +
            (∫ z in O, ρ q.1 (q.2-z) • coulomb z) := by
        have hi := (F03Field.field_absolute_convergence W M (ρ q.1) (hρ.1 q.1 hq) q.2).comp_sub_left q.2
        simp only [sub_sub_cancel] at hi
        have he : F03Field.field (ρ q.1) q.2 = ∫ z : Space, ρ q.1 (q.2-z) • coulomb z := by
          simpa only [F03Field.field, sub_sub_cancel] using
            (integral_sub_left_eq_self (fun y : Space => ρ q.1 y • coulomb (q.2-y)) volume q.2).symm
        have heO : O = Nᶜ := by
          ext z
          simp only [O, N, Set.mem_ofPred_eq, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
        rw [he, heO]
        exact (integral_add_compl (show MeasurableSet N from measurableSet_ball) hi).symm
      intro q₀ hq₀
      let R : ℝ := ‖q₀.2‖ + 1
      have hR : 0 ≤ R := by dsimp [R]; positivity
      let S : Set (ℝ × Space) := slab H ∩ {q | ‖q.2‖ < R}
      have hs : S ∈ 𝓝[slab H] q₀ := by
        have hh : {q : ℝ × Space | ‖q.2‖ < R} ∈ 𝓝 q₀ :=
          (isOpen_lt continuous_snd.norm continuous_const).mem_nhds (by dsimp [R]; linarith)
        exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hh)
      have hqS : q₀ ∈ S := ⟨hq₀, by dsimp [R]; linarith⟩
      have hpow : Integrable (fun z : Space => bracket z ^ (-(W.a+2))) := by
        have hd : (Module.finrank ℝ Space : ℝ) < W.a+2 := by simpa [Space] using (show 3 < W.a+2 by linarith [W.a_gt])
        convert integrable_rpow_neg_one_add_norm_sq (μ := volume) hd using 1
        funext z
        exact (Real.rpow_div_two_eq_sqrt (-(W.a+2)) (by positivity)).symm
      have ho : ContinuousOn (fun q : ℝ × Space => ∫ z in O, ρ q.1 (q.2-z) • coulomb z) S := by
        apply continuousOn_of_dominated (bound := fun z : Space => (4*M*(R+2)^W.a) * bracket z^(-(W.a+2)))
        · intro q hq
          exact (((hρ.1 q.1 hq.1).c1.continuous.comp (continuous_const.sub continuous_id)).measurable.smul hKmeas).aestronglyMeasurable
        · intro q hq
          filter_upwards [ae_restrict_mem hO] with z hz
          rw [norm_smul, Real.norm_eq_abs, F03Kernel.norm_coulomb]
          have henv := ((hρ.1 q.1 hq.1).envelope (q.2-z)).trans
            (mul_le_mul_of_nonneg_left (hshift R hR q.2 hq.2.le z) hM)
          calc
            _ ≤ (M*((R+2)^W.a * bracket z^(-W.a))) * (4*(bracket z^2)⁻¹) :=
              mul_le_mul henv (by simpa only [show (2:ℝ)^2 = 4 by norm_num] using hkinv z hz 2) (inv_nonneg.mpr (sq_nonneg _))
                (mul_nonneg hM (mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ R+2) _) (Real.rpow_nonneg (hbrpos z).le _)))
            _ = _ := by
              rw [show -(W.a+2) = -W.a + -(2:ℝ) by ring, Real.rpow_add (hbrpos z), Real.rpow_neg (hbrpos z).le (2:ℝ), Real.rpow_two]
              ring
        · exact (hpow.const_mul (4*M*(R+2)^W.a)).integrableOn
        · exact Filter.Eventually.of_forall (fun z => ((hparameter z).mono (Set.inter_subset_left)).smul continuousOn_const)
      have hc := (hn.mono Set.inter_subset_left).add ho
      have hcf : ContinuousOn (fun q : ℝ × Space => F03Field.field (ρ q.1) q.2) S := by
        apply hc.congr
        intro q hq
        exact hrepr q hq.1
      exact (hcf q₀ hqS).mono_of_mem_nhdsWithin hs
    have hDKmeas : Measurable F03Kernel.coulombDerivative := by
      have hk : Continuous (fun z : Space => InnerProductSpace.rankOne ℝ z z) := by
        simp_rw [InnerProductSpace.rankOne_def]
        exact (ContinuousLinearMap.smulRightL ℝ Space Space).continuous₂.comp₂
          (innerSL ℝ).continuous continuous_id
      unfold F03Kernel.coulombDerivative
      exact ((measurable_norm.pow_const 3).inv.smul measurable_const).sub
        ((measurable_const.mul (measurable_norm.pow_const 5).inv).smul hk.measurable)
    have hnearBound (t : ℝ) (ht : t ∈ Set.Icc 0 H) (x z : Space) :
        ‖(ρ t (x-z)-ρ t x) • F03Kernel.coulombDerivative z‖ ≤ (4*G) * (‖z‖^2)⁻¹ := by
      by_cases hz : z = 0
      · simp [hz]
        apply ContinuousLinearMap.ext
        intro v
        change (0 : ℝ) • (F03Kernel.coulombDerivative 0 v) = 0
        exact zero_smul ℝ _
      have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hdif : |ρ t (x-z)-ρ t x| ≤ G * ‖z‖ := by
        have h := (convex_univ : Convex ℝ (Set.univ : Set Space)).norm_image_sub_le_of_norm_fderiv_le
          (fun y _ => (hρ.1 t ht).c1.differentiable (by norm_num) y)
          (fun y _ => hρ.2.2.2 t ht y) (Set.mem_univ x) (Set.mem_univ (x-z))
        simpa only [Real.norm_eq_abs, sub_sub_cancel_left, norm_neg] using h
      rw [norm_smul, Real.norm_eq_abs]
      calc
        _ ≤ (G*‖z‖) * (4*(‖z‖^3)⁻¹) := mul_le_mul hdif
          (F03Kernel.norm_coulombDerivative_le z hz) (norm_nonneg _)
          (mul_nonneg hG (norm_nonneg _))
        _ = _ := by field_simp
    have hnearIntegrable (t : ℝ) (ht : t ∈ Set.Icc 0 H) (x : Space) :
        IntegrableOn (fun z : Space => (ρ t (x-z)-ρ t x) • F03Kernel.coulombDerivative z) {z | ‖z‖ < 1} := by
      have hN : {z : Space | ‖z‖ < 1} = Metric.ball 0 1 := by ext z; simp [Metric.mem_ball, dist_zero_right]
      rw [hN]
      apply (hnearKernel.const_mul (4*G)).mono'
      · exact ((((hρ.1 t ht).c1.continuous.comp (continuous_const.sub continuous_id)).measurable.sub measurable_const).smul hDKmeas).aestronglyMeasurable
      · exact Filter.Eventually.of_forall (hnearBound t ht x)
    have hgradrepr (t : ℝ) (ht : t ∈ Set.Icc 0 H) (x : Space) :
        fderiv ℝ (F03Field.field (ρ t)) x =
          (∫ z : Space in {z | ‖z‖ < 1}, (ρ t (x-z)-ρ t x) • F03Kernel.coulombDerivative z) +
          (∫ z : Space in {z | 1 ≤ ‖z‖}, ρ t (x-z) • F03Kernel.coulombDerivative z) +
          ((4*Real.pi/3)*ρ t x) • ContinuousLinearMap.id ℝ Space := by
      let τ : Space → ℝ := fun z => ρ t (x-z)
      let N : Set Space := {z | ‖z‖ < 1}
      let O : Set Space := {z | 1 ≤ ‖z‖}
      let T : ℝ → Set Space := fun δ => {z | δ < ‖z‖}
      let A : ℝ → Set Space := fun δ => {z : Space | δ < ‖z‖ ∧ ‖z‖ < 1}
      have hpv := F03Field.field_principal_value W M (ρ t) (hρ.1 t ht)
      have hn : IntegrableOn (renormalizedTestKernel τ) N := by
        change IntegrableOn (fun z => (ρ t (x-z)-ρ t (x-0)) • F03Kernel.coulombDerivative z) N
        simpa only [N, sub_zero] using hnearIntegrable t ht x
      have ho : IntegrableOn (fun z => τ z • F03Kernel.coulombDerivative z) O :=
        (hpv.2.1 x (1/2) (by norm_num)).mono_set (fun z hz => by change (1:ℝ)/2 < ‖z‖; exact lt_of_lt_of_le (by norm_num) hz)
      have hO : MeasurableSet O := (isClosed_le continuous_const continuous_norm).measurableSet
      have hT (δ : ℝ) : MeasurableSet (T δ) := (isOpen_lt continuous_const continuous_norm).measurableSet
      have hAi (δ : ℝ) : IntegrableOn (renormalizedTestKernel τ) (A δ) :=
        hn.mono_set (fun _ h => h.2)
      have hid (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
          truncatedGradient (ρ t) δ x =
            (∫ z in A δ, renormalizedTestKernel τ z) +
            (∫ z in O, τ z • F03Kernel.coulombDerivative z) := by
        have hcan := kernel_annulus_cancellation δ 1 hδ hδ1
        have ha : IntegrableOn (fun z => τ z • F03Kernel.coulombDerivative z) (A δ) := by
          apply ((hAi δ).add (hcan.1.smul (τ 0))).congr
          filter_upwards [] with z
          simp only [Pi.add_apply, Pi.smul_apply, renormalizedTestKernel]
          apply ContinuousLinearMap.ext
          intro v
          change (τ z - τ 0) • (F03Kernel.coulombDerivative z v) +
            τ 0 • (F03Kernel.coulombDerivative z v) = τ z • (F03Kernel.coulombDerivative z v)
          module
        have he : (∫ z in A δ, τ z • F03Kernel.coulombDerivative z) =
            ∫ z in A δ, renormalizedTestKernel τ z := by
          calc
            _ = ∫ z in A δ, renormalizedTestKernel τ z + τ 0 • F03Kernel.coulombDerivative z := by
              apply integral_congr_ae
              filter_upwards [] with z
              rw [renormalizedTestKernel]
              apply ContinuousLinearMap.ext
              intro v
              change τ z • (F03Kernel.coulombDerivative z v) =
                (τ z - τ 0) • (F03Kernel.coulombDerivative z v) + τ 0 • (F03Kernel.coulombDerivative z v)
              module
            _ = _ := by
              rw [integral_add (f := renormalizedTestKernel τ) (g := fun z => τ 0 • F03Kernel.coulombDerivative z) (hAi δ) (hcan.1.smul (τ 0)), integral_smul, hcan.2]
              simp
        have heT : T δ = A δ ∪ O := by
          ext z
          dsimp [T, A, O]
          constructor
          · intro hz
            by_cases hz1 : ‖z‖ < 1
            · exact Or.inl ⟨hz, hz1⟩
            · exact Or.inr (le_of_not_gt hz1)
          · rintro (h | h)
            · exact h.1
            · exact hδ1.trans_le h
        have hdis : Disjoint (A δ) O := by
          apply Set.disjoint_left.mpr
          intro z hz hzO
          exact (not_lt_of_ge hzO) hz.2
        change (∫ z in T δ, τ z • F03Kernel.coulombDerivative z) = _
        rw [heT, setIntegral_union hdis hO ha ho, he]
      have hnear : Tendsto (fun δ : ℝ => ∫ z in A δ, renormalizedTestKernel τ z)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (∫ z in N, renormalizedTestKernel τ z)) := by
        have hh := tendsto_integral_filter_of_dominated_convergence
          (l := nhdsWithin 0 (Set.Ioi 0)) (μ := volume.restrict N) (fun z => ‖renormalizedTestKernel τ z‖)
          (F := fun δ : ℝ => (T δ).indicator (renormalizedTestKernel τ))
          (f := renormalizedTestKernel τ)
          (Filter.Eventually.of_forall (fun δ => hn.aestronglyMeasurable.indicator (hT δ)))
          (Filter.Eventually.of_forall (fun δ => Filter.Eventually.of_forall (fun z =>
            norm_indicator_le_norm_self _ _))) hn.norm
          (by
            filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : Space))] with z hz
            have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
            apply tendsto_const_nhds.congr'
            filter_upwards [(eventually_lt_nhds hp).filter_mono nhdsWithin_le_nhds] with δ hδ
            rw [Set.indicator_of_mem (show z ∈ T δ from hδ)])
        have he (δ : ℝ) : N ∩ T δ = A δ := by
          ext z
          exact and_comm
        simp_rw [setIntegral_indicator (hT _), he] at hh
        exact hh
      have hlim : Tendsto (fun δ : ℝ => truncatedGradient (ρ t) δ x + localTerm (ρ t) x)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((∫ z in N, renormalizedTestKernel τ z) +
            (∫ z in O, τ z • F03Kernel.coulombDerivative z) +
            ((4*Real.pi/3)*ρ t x) • ContinuousLinearMap.id ℝ Space)) := by
        apply ((hnear.add_const (∫ z in O, τ z • F03Kernel.coulombDerivative z)).add_const
          (((4*Real.pi/3)*ρ t x) • ContinuousLinearMap.id ℝ Space)).congr'
        filter_upwards [self_mem_nhdsWithin,
          (eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with δ hδ hδ1
        rw [hid δ hδ hδ1]
        rfl
      simpa only [N, O, τ, renormalizedTestKernel, sub_zero] using tendsto_nhds_unique (hpv.2.2 x) hlim
    have hgradcont : ContinuousOn (fun q : ℝ × Space => fderiv ℝ (F03Field.field (ρ q.1)) q.2) (slab H) := by
      let N : Set Space := {z | ‖z‖ < 1}
      let O : Set Space := {z | 1 ≤ ‖z‖}
      have hO : MeasurableSet O := (isClosed_le continuous_const continuous_norm).measurableSet
      have hn : ContinuousOn (fun q : ℝ × Space => ∫ z in N,
          (ρ q.1 (q.2-z)-ρ q.1 q.2) • F03Kernel.coulombDerivative z) (slab H) := by
        apply continuousOn_of_dominated (bound := fun z : Space => (4*G) * (‖z‖^2)⁻¹)
        · intro q hq
          exact ((((hρ.1 q.1 hq).c1.continuous.comp (continuous_const.sub continuous_id)).measurable.sub measurable_const).smul hDKmeas).aestronglyMeasurable
        · intro q hq
          exact Filter.Eventually.of_forall (hnearBound q.1 hq q.2)
        · have hN : N = Metric.ball 0 1 := by ext z; simp [N, Metric.mem_ball, dist_zero_right]
          rw [hN]
          exact hnearKernel.const_mul (4*G)
        · exact Filter.Eventually.of_forall (fun z => ((hparameter z).sub hρ.2.1).smul continuousOn_const)
      have hl : ContinuousOn (fun q : ℝ × Space => ((4*Real.pi/3)*ρ q.1 q.2) •
          ContinuousLinearMap.id ℝ Space) (slab H) :=
        (continuousOn_const.mul hρ.2.1).smul continuousOn_const
      intro q₀ hq₀
      let R : ℝ := ‖q₀.2‖ + 1
      have hR : 0 ≤ R := by dsimp [R]; positivity
      let S : Set (ℝ × Space) := slab H ∩ {q | ‖q.2‖ < R}
      have hs : S ∈ 𝓝[slab H] q₀ := by
        have hh : {q : ℝ × Space | ‖q.2‖ < R} ∈ 𝓝 q₀ :=
          (isOpen_lt continuous_snd.norm continuous_const).mem_nhds (by dsimp [R]; linarith)
        exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hh)
      have hqS : q₀ ∈ S := ⟨hq₀, by dsimp [R]; linarith⟩
      have hpow : Integrable (fun z : Space => bracket z ^ (-(W.a+3))) := by
        have hd : (Module.finrank ℝ Space : ℝ) < W.a+3 := by simpa [Space] using (show 3 < W.a+3 by linarith [W.a_gt])
        convert integrable_rpow_neg_one_add_norm_sq (μ := volume) hd using 1
        funext z
        exact (Real.rpow_div_two_eq_sqrt (-(W.a+3)) (by positivity)).symm
      have ho : ContinuousOn (fun q : ℝ × Space => ∫ z in O, ρ q.1 (q.2-z) • F03Kernel.coulombDerivative z) S := by
        apply continuousOn_of_dominated (bound := fun z : Space => (32*M*(R+2)^W.a) * bracket z^(-(W.a+3)))
        · intro q hq
          exact (((hρ.1 q.1 hq.1).c1.continuous.comp (continuous_const.sub continuous_id)).measurable.smul hDKmeas).aestronglyMeasurable
        · intro q hq
          filter_upwards [ae_restrict_mem hO] with z hz
          have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hz)
          have hdk : ‖F03Kernel.coulombDerivative z‖ ≤ 32*(bracket z^3)⁻¹ := by
            calc
              _ ≤ 4*(‖z‖^3)⁻¹ := F03Kernel.norm_coulombDerivative_le z hz0
              _ ≤ 4*(8*(bracket z^3)⁻¹) := mul_le_mul_of_nonneg_left
                (by simpa only [show (2:ℝ)^3 = 8 by norm_num] using hkinv z hz 3) (by norm_num)
              _ = _ := by ring
          rw [norm_smul, Real.norm_eq_abs]
          have henv := ((hρ.1 q.1 hq.1).envelope (q.2-z)).trans
            (mul_le_mul_of_nonneg_left (hshift R hR q.2 hq.2.le z) hM)
          calc
            _ ≤ (M*((R+2)^W.a * bracket z^(-W.a))) * (32*(bracket z^3)⁻¹) :=
              mul_le_mul henv hdk (norm_nonneg _)
                (mul_nonneg hM (mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ R+2) _) (Real.rpow_nonneg (hbrpos z).le _)))
            _ = _ := by
              rw [show -(W.a+3) = -W.a + -(3:ℝ) by ring, Real.rpow_add (hbrpos z), Real.rpow_neg (hbrpos z).le (3:ℝ)]
              rw [Real.rpow_ofNat]
              ring
        · exact (hpow.const_mul (32*M*(R+2)^W.a)).integrableOn
        · exact Filter.Eventually.of_forall (fun z => ((hparameter z).mono (Set.inter_subset_left)).smul continuousOn_const)
      have hc := ((hn.mono Set.inter_subset_left).add ho).add (hl.mono Set.inter_subset_left)
      have hcf : ContinuousOn (fun q : ℝ × Space => fderiv ℝ (F03Field.field (ρ q.1)) q.2) S := by
        apply hc.congr
        intro q hq
        exact hgradrepr q.1 hq.1 q.2
      exact (hcf q₀ hqS).mono_of_mem_nhdsWithin hs
    have hfieldbound (t : ℝ) (ht : t ∈ Set.Icc 0 H) (x : Space) :
        ‖F03Field.field (ρ t) x‖ ≤ (B : ℝ) := by
      have hi := (spatialWeight_coulomb_majorant W x).1.const_mul M
      have hh := norm_integral_le_of_norm_le (f := fun y : Space => ρ t y • coulomb (x-y)) hi
        (Filter.Eventually.of_forall (fun y => by
          rw [norm_smul, Real.norm_eq_abs, F03Kernel.norm_coulomb]
          have hh := mul_le_mul_of_nonneg_right ((hρ.1 t ht).envelope y)
            (inv_nonneg.mpr (sq_nonneg ‖x-y‖))
          simpa only [div_eq_mul_inv, mul_assoc] using hh))
      change ‖∫ y : Space, ρ t y • coulomb (x-y)‖ ≤ _
      rw [integral_const_mul] at hh
      exact hh.trans ((mul_le_mul_of_nonneg_left (spatialWeight_coulomb_majorant W x).2 hM).trans
        (mul_le_mul_of_nonneg_left (le_abs_self D) hM))
    have hgradbound (t : ℝ) (ht : t ∈ Set.Icc 0 H) (x : Space) :
        ‖fderiv ℝ (F03Field.field (ρ t)) x‖ ≤ (L : ℝ) := by
      have hc := hρ.1 t ht
      have hgn : F03Field.gradientNorm (ρ t) ≤ G := csSup_le (Set.range_nonempty _)
        (by rintro _ ⟨y, rfl⟩; exact hρ.2.2.2 t ht y)
      have hgn0 : 0 ≤ F03Field.gradientNorm (ρ t) :=
        (norm_nonneg (fderiv ℝ (ρ t) 0)).trans (le_csSup hc.gradient_bounded ⟨0, rfl⟩)
      have hl := Real.log_le_log (show 0 < 1 + F03Field.gradientNorm (ρ t) by linarith)
        (show 1 + F03Field.gradientNorm (ρ t) ≤ 1 + G by linarith)
      exact (hlog (ρ t) hc x).trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) hl) hA.le)
    exact ⟨⟨hH, hfieldcont, fun t ht => (hspatial t ht).differentiable (by norm_num),
        hgradcont, hfieldbound, hgradbound⟩,
      fun t ht => ⟨hspatial t ht, F03Field.field_absolute_convergence W M (ρ t) (hρ.1 t ht)⟩⟩
  have density_spatial_regular (W : Weights) (H M : ℝ) (hH : 0 ≤ H)
      (d : Dynamics) (F : Distribution) (hF : FixedDensityControl W H M F) :
      ∀ t ∈ Set.Icc 0 H,
        ContDiff ℝ 1 (density (physicalPull d F) t) ∧
        ∀ x : Space,
          Integrable (fun p : Space => physicalPull d F t (x, p)) ∧
          Integrable (fun p : Space => physicalSpatialDerivative d F t x p) ∧
          HasFDerivAt (density (physicalPull d F) t)
            (∫ p : Space, physicalSpatialDerivative d F t x p) x ∧
          fderiv ℝ (density (physicalPull d F) t) x =
            ∫ p : Space, physicalSpatialDerivative d F t x p := by
    have hbr1 (x : Space) : 1 ≤ bracket x := by
      unfold bracket
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith [sq_nonneg ‖x‖]
    have hbrp (x : Space) : 0 < bracket x := lt_of_lt_of_le zero_lt_one (hbr1 x)
    have hsp (x : Space) : spatialWeight W x ≤ 1 := by
      have hlog : 1 ≤ logWeight (bracket x) := by
        dsimp [logWeight]
        linarith [Real.log_nonneg (hbr1 x)]
      have h1 := Real.rpow_le_one_of_one_le_of_nonpos (hbr1 x)
        (by linarith [W.a_gt] : -W.a ≤ 0)
      have h2 := Real.rpow_le_one_of_one_le_of_nonpos hlog (neg_nonpos.mpr W.sigma_nonneg)
      exact mul_le_one₀ h1 (by positivity) h2
    have hweight (z : Phase) : F05WeightLogDisplacement.phaseWeight W z ≤ bracket z.2^(-W.b) := by
      exact (mul_le_mul_of_nonneg_right (hsp z.1) (Real.rpow_nonneg (hbrp _).le _)).trans_eq (one_mul _)
    have hw : Integrable (fun p : Space => M * bracket p ^ (-W.b)) := by
      have hd : (Module.finrank ℝ Space : ℝ) < W.b := by simpa [Space] using W.b_gt
      have hi : Integrable (fun p : Space => bracket p ^ (-W.b)) := by
        convert integrable_rpow_neg_one_add_norm_sq (μ := volume) hd using 1
        funext p
        exact (Real.rpow_div_two_eq_sqrt (-W.b) (by positivity)).symm
      exact hi.const_mul M
    intro t ht
    let Q : Phase → Phase := fun z => match d with
      | .relativistic => z
      | .nonrelativistic => (z.1-t • z.2,z.2)
    have hQ : Continuous Q := by cases d <;> dsimp [Q] <;> fun_prop
    have hC : ContDiff ℝ 1 (F t) := hF.c1 t ht
    have hG : ContDiff ℝ 1 (physicalPull d F t) := by
      cases d
      · exact hC
      · exact hC.comp (by fun_prop)
    let i := ContinuousLinearMap.inl ℝ Space Space
    have hslice (x p : Space) : HasFDerivAt (fun y : Space => physicalPull d F t (y,p))
        ((fderiv ℝ (F t) (Q (x,p))).comp i) x := by
      have hd : HasFDerivAt (F t) (fderiv ℝ (F t) (Q (x,p))) (Q (x,p)) :=
        (hC.differentiable (by norm_num) _).hasFDerivAt
      have hinner : HasFDerivAt (fun y : Space => Q (y,p)) i x := by
        cases d <;> dsimp [Q]
        · exact (hasFDerivAt_id x).prodMk (hasFDerivAt_const p x)
        · convert ((hasFDerivAt_id x).sub_const (t • p)).prodMk (hasFDerivAt_const p x) using 1
          all_goals rfl
      convert hd.comp x hinner using 1
      all_goals first | rfl | (funext y; cases d <;> rfl)
    have hD (x p : Space) : physicalSpatialDerivative d F t x p =
        (fderiv ℝ (F t) (Q (x,p))).comp i := (hslice x p).fderiv
    have hDcont : Continuous (fun q : Phase => physicalSpatialDerivative d F t q.1 q.2) := by
      simp_rw [hD]
      exact ((contDiff_one_iff_fderiv.mp hC).2.comp hQ).clm_comp continuous_const
    have hval (x p : Space) : ‖physicalPull d F t (x,p)‖ ≤ M*bracket p^(-W.b) := by
      have hh := (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (F t) (Q (x,p))))).trans (hF.bound t ht (Q (x,p)))
      have hq : (Q (x,p)).2 = p := by cases d <;> rfl
      have hv : physicalPull d F t (x,p) = F t (Q (x,p)) := by cases d <;> rfl
      rw [Real.norm_eq_abs, hv]
      exact hh.trans ((mul_le_mul_of_nonneg_left (hweight _) hF.mass_nonneg).trans_eq (by rw [hq]))
    have hnorm (x p : Space) : ‖physicalSpatialDerivative d F t x p‖ ≤ M*bracket p^(-W.b) := by
      rw [hD]
      have hh := (le_add_of_nonneg_left (abs_nonneg (F t (Q (x,p))))).trans (hF.bound t ht (Q (x,p)))
      have hq : (Q (x,p)).2 = p := by cases d <;> rfl
      calc
        _ ≤ ‖fderiv ℝ (F t) (Q (x,p))‖ * ‖i‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ (F t) (Q (x,p))‖ := mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ Space Space)
        _ ≤ M*bracket p^(-W.b) := hh.trans ((mul_le_mul_of_nonneg_left (hweight _) hF.mass_nonneg).trans_eq (by rw [hq]))
    have hmeas (x : Space) : AEStronglyMeasurable (fun p : Space => physicalPull d F t (x,p)) :=
      (hG.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hdmeas (x : Space) : AEStronglyMeasurable (physicalSpatialDerivative d F t x) :=
      (hDcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hvi (x : Space) : Integrable (fun p : Space => physicalPull d F t (x,p)) :=
      hw.mono' (hmeas x) (Filter.Eventually.of_forall (hval x))
    have hdi (x : Space) : Integrable (physicalSpatialDerivative d F t x) :=
      hw.mono' (hdmeas x) (Filter.Eventually.of_forall (hnorm x))
    have hdensity (x : Space) : HasFDerivAt (density (physicalPull d F) t)
        (∫ p : Space, physicalSpatialDerivative d F t x p) x := by
      apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) (Filter.univ_mem)
        (Filter.Eventually.of_forall hmeas) (hvi x) (hdmeas x)
        (Filter.Eventually.of_forall (fun p y _ => hnorm y p)) hw
      filter_upwards [] with p y hy
      rw [hD]
      exact hslice y p
    have hci : Continuous (fun x : Space => ∫ p : Space, physicalSpatialDerivative d F t x p) := by
      apply continuous_of_dominated hdmeas
        (fun x => Filter.Eventually.of_forall (hnorm x)) hw
      filter_upwards [] with p
      exact hDcont.comp (continuous_id.prodMk continuous_const)
    constructor
    · apply contDiff_one_iff_fderiv.mpr
      refine ⟨fun x => (hdensity x).differentiableAt, ?_⟩
      have heq : fderiv ℝ (density (physicalPull d F) t) =
          (fun x : Space => ∫ p : Space, physicalSpatialDerivative d F t x p) :=
        funext (fun x => (hdensity x).fderiv)
      rw [heq]
      exact hci
    · intro x
      exact ⟨hvi x, hdi x, hdensity x, (hdensity x).fderiv⟩

  have density_parameter_continuity_bound (W : Weights) (H : ℝ) (hH : 0 ≤ H) :
      ∃ C : ℝ, 0 < C ∧ ∀ (d : Dynamics) (M : ℝ) (F : Distribution),
        FixedDensityControl W H M F →
        ContinuousOn (fun q : ℝ × Space => density (physicalPull d F) q.1 q.2) (slab H) ∧
        ContinuousOn
          (fun q : ℝ × Space => fderiv ℝ (density (physicalPull d F) q.1) q.2) (slab H) ∧
        ∀ t ∈ Set.Icc 0 H, ∀ x : Space,
          ‖fderiv ℝ (density (physicalPull d F) t) x‖ ≤ C * M ∧
          |density (physicalPull d F) t x| ≤ C * M * bracket x ^ (-densityExponent W) := by
    have hweight : ∀ z : Phase, F05WeightLogDisplacement.phaseWeight W z ≤ momentumWeight W z.2 := by
      intro z
      have hb : 1 ≤ bracket z.1 := by
        unfold bracket
        exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖z.1‖])
      have hl : 1 ≤ logWeight (bracket z.1) := by
        unfold logWeight
        linarith [Real.log_nonneg hb]
      have hsa := Real.rpow_le_one_of_one_le_of_nonpos hb (show -W.a ≤ 0 by linarith [W.a_gt])
      have hsl := Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr W.sigma_nonneg)
      have hsp : spatialWeight W z.1 ≤ 1 := by
        unfold spatialWeight
        nlinarith only [hsa, hsl, Real.rpow_nonneg (show 0 ≤ bracket z.1 by linarith) (-W.a), Real.rpow_nonneg (show 0 ≤ logWeight (bracket z.1) by linarith) (-W.sigma), mul_le_mul hsa hsl (Real.rpow_nonneg (show 0 ≤ logWeight (bracket z.1) by linarith) (-W.sigma)) zero_le_one]
      unfold F05WeightLogDisplacement.phaseWeight
      simpa using mul_le_mul_of_nonneg_right hsp (show 0 ≤ momentumWeight W z.2 by unfold momentumWeight gamma; exact Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    have hmom : Integrable (momentumWeight W) := by
      have hd : (Module.finrank ℝ Space : ℝ) < W.b := by simpa [Space] using W.b_gt
      convert integrable_rpow_neg_one_add_norm_sq (μ := volume) hd using 1
      funext p
      unfold momentumWeight gamma
      exact (Real.rpow_div_two_eq_sqrt (-W.b) (by positivity)).symm
    have hlocal : ∀ (d : Dynamics) (M : ℝ) (F : Distribution), FixedDensityControl W H M F →
        ContinuousOn (fun q : ℝ × Space => density (physicalPull d F) q.1 q.2) (slab H) := by
      intro d M F hF
      let Q : (ℝ × Space) → Space → Phase := fun q p => match d with
        | .relativistic => (q.2, p)
        | .nonrelativistic => (q.2 - q.1 • p, p)
      have hQ (p : Space) : Continuous (fun q : ℝ × Space => (q.1, Q q p)) := by
        cases d <;> dsimp [Q] <;> fun_prop
      have hpull (q : ℝ × Space) (p : Space) : physicalPull d F q.1 (q.2, p) = F q.1 (Q q p) := by
        cases d <;> rfl
      have hcp (p : Space) : ContinuousOn (fun q : ℝ × Space => physicalPull d F q.1 (q.2, p)) (slab H) := by
        simp_rw [hpull]
        exact hF.continuous.comp (hQ p).continuousOn (fun q hq => hq)
      have hbound (q : ℝ × Space) (hq : q ∈ slab H) (p : Space) :
          ‖physicalPull d F q.1 (q.2, p)‖ ≤ M * momentumWeight W p := by
        rw [hpull, Real.norm_eq_abs]
        have hh := hF.bound q.1 hq (Q q p)
        have hw : F05WeightLogDisplacement.phaseWeight W (Q q p) ≤ momentumWeight W p := by
          cases d <;> simpa only [Q] using hweight (Q q p)
        exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hh.trans (mul_le_mul_of_nonneg_left hw hF.mass_nonneg))
      change ContinuousOn (fun q : ℝ × Space => ∫ p : Space, physicalPull d F q.1 (q.2, p)) (slab H)
      apply continuousOn_of_dominated (bound := fun p : Space => M * momentumWeight W p)
      · intro q hq
        have hf := (hF.c1 q.1 hq).continuous
        have hcs : Continuous (fun p : Space => physicalPull d F q.1 (q.2, p)) := by
          cases d <;> dsimp [physicalPull] <;> fun_prop
        exact hcs.aestronglyMeasurable
      · intro q hq
        exact Filter.Eventually.of_forall (hbound q hq)
      · exact hmom.const_mul M
      · exact Filter.Eventually.of_forall hcp
    have hphysical : ∀ (d : Dynamics) (M : ℝ) (F : Distribution), FixedDensityControl W H M F →
        (ContinuousOn (fun q : ℝ × Phase => physicalSpatialDerivative d F q.1 q.2.1 q.2.2) (phaseSlab H)) ∧
        (∀ t ∈ Set.Icc 0 H, ∀ x p : Space, ‖physicalSpatialDerivative d F t x p‖ ≤ M * momentumWeight W p) := by
      intro d M F hF
      let Q : (ℝ × Space) → Space → Phase := fun q p => match d with
        | .relativistic => (q.2, p)
        | .nonrelativistic => (q.2 - q.1 • p, p)
      let j : Space →L[ℝ] Phase := ContinuousLinearMap.inl ℝ Space Space
      have hder (t : ℝ) (ht : t ∈ Set.Icc 0 H) (x p : Space) :
          physicalSpatialDerivative d F t x p = (fderiv ℝ (F t) (Q (t,x) p)).comp j := by
        have hd := ((hF.c1 t ht).differentiable (by norm_num) (Q (t,x) p)).hasFDerivAt
        have hmap : HasFDerivAt (fun y : Space => Q (t,y) p) j x := by
          cases d
          · simpa [Q, j, ContinuousLinearMap.inl] using (hasFDerivAt_id x).prodMk (hasFDerivAt_const p x)
          · simpa [Q, j, ContinuousLinearMap.inl] using ((hasFDerivAt_id x).sub_const (t • p)).prodMk (hasFDerivAt_const p x)
        have hh := (hd.comp x hmap).fderiv
        unfold physicalSpatialDerivative
        convert hh using 1; cases d <;> rfl
      constructor
      · have hQ : Continuous (fun q : ℝ × Phase => (q.1, Q (q.1, q.2.1) q.2.2)) := by
          cases d <;> dsimp [Q] <;> fun_prop
        have hc := hF.derivative_continuous.comp hQ.continuousOn (fun q hq => hq)
        have hccomp : ContinuousOn (fun q : ℝ × Phase => (fderiv ℝ (F q.1) (Q (q.1, q.2.1) q.2.2)).comp j) (phaseSlab H) := by
          exact hc.clm_comp continuousOn_const
        apply hccomp.congr
        intro q hq
        exact hder q.1 hq q.2.1 q.2.2
      · intro t ht x p
        rw [hder t ht x p]
        have hh := hF.bound t ht (Q (t,x) p)
        have hw : F05WeightLogDisplacement.phaseWeight W (Q (t,x) p) ≤ momentumWeight W p := by
          cases d <;> simpa only [Q] using hweight (Q (t,x) p)
        calc
          _ ≤ ‖fderiv ℝ (F t) (Q (t,x) p)‖ * ‖j‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖fderiv ℝ (F t) (Q (t,x) p)‖ := by
            apply mul_le_of_le_one_right (norm_nonneg _)
            exact ContinuousLinearMap.norm_inl_le_one ℝ Space Space
          _ ≤ M * F05WeightLogDisplacement.phaseWeight W (Q (t,x) p) :=
            (le_add_of_nonneg_left (abs_nonneg _)).trans hh
          _ ≤ M * momentumWeight W p := mul_le_mul_of_nonneg_left hw hF.mass_nonneg
    have hgradInt : ∀ (d : Dynamics) (M : ℝ) (F : Distribution), FixedDensityControl W H M F →
        ContinuousOn (fun q : ℝ × Space => ∫ p : Space, physicalSpatialDerivative d F q.1 q.2 p) (slab H) ∧
        ∀ t ∈ Set.Icc 0 H, ∀ x : Space,
          ‖∫ p : Space, physicalSpatialDerivative d F t x p‖ ≤ M * ∫ p : Space, momentumWeight W p := by
      intro d M F hF
      obtain ⟨hc, hb⟩ := hphysical d M F hF
      have hm (t : ℝ) (ht : t ∈ Set.Icc 0 H) (x : Space) :
          AEStronglyMeasurable (fun p : Space => physicalSpatialDerivative d F t x p) := by
        have hmap : Continuous (fun p : Space => (t, (x, p))) := by fun_prop
        have hc' := hc.comp hmap.continuousOn (show Set.MapsTo (fun p : Space => (t, (x, p))) Set.univ (phaseSlab H) from fun _ _ => ht)
        exact (continuousOn_univ.mp hc').aestronglyMeasurable
      constructor
      · apply continuousOn_of_dominated (bound := fun p : Space => M * momentumWeight W p)
        · intro q hq
          exact hm q.1 hq q.2
        · intro q hq
          exact Filter.Eventually.of_forall (hb q.1 hq q.2)
        · exact hmom.const_mul M
        · apply Filter.Eventually.of_forall
          intro p
          have hmap : Continuous (fun q : ℝ × Space => (q.1, (q.2, p))) := by fun_prop
          exact hc.comp hmap.continuousOn (fun _ hq => hq)
      · intro t ht x
        have hh := norm_integral_le_of_norm_le (f := fun p : Space => physicalSpatialDerivative d F t x p)
          (hmom.const_mul M) (Filter.Eventually.of_forall (hb t ht x))
        simpa only [integral_const_mul] using hh
    have hvaluebound : ∃ Cd : ℝ, 0 < Cd ∧ ∀ (d : Dynamics) (M : ℝ) (F : Distribution),
        FixedDensityControl W H M F → ∀ t ∈ Set.Icc 0 H, ∀ x : Space,
        |density (physicalPull d F) t x| ≤ Cd * M * bracket x ^ (-densityExponent W) := by
      obtain ⟨Cd, hCd, hmajorant⟩ := transported_density_majorant W H hH
      refine ⟨Cd, hCd, ?_⟩
      intro d M F hF t ht x
      let τ : ℝ := match d with
        | .relativistic => 0
        | .nonrelativistic => t
      have hτ : τ ∈ Set.Icc 0 H := by
        cases d <;> simp only [τ]
        · exact ⟨le_rfl, hH⟩
        · exact ht
      have hgm : Measurable (fun z : Phase => physicalPull d F t z) := by
        have hf := (hF.c1 t ht).continuous
        cases d <;> dsimp [physicalPull] <;> fun_prop
      have henv : ∀ z : Phase, |physicalPull d F t z| ≤ M * transportedWeight W d τ z := by
        intro z
        cases d with
        | relativistic =>
          simpa only [physicalPull, τ, transportedWeight, zero_smul, sub_zero,
            F05WeightLogDisplacement.phaseWeight] using
            (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (F t) z))).trans (hF.bound t ht z)
        | nonrelativistic =>
          simpa only [physicalPull, τ, transportedWeight, velocity,
            F05WeightLogDisplacement.phaseWeight] using
            (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (F t) (z.1 - t • z.2, z.2)))).trans
              (hF.bound t ht (z.1 - t • z.2, z.2))
      have hh := (hmajorant d τ hτ (fun z : Phase => physicalPull d F t z) M hgm hF.mass_nonneg henv x).2
      simpa only [density] using hh
    obtain ⟨Cd, hCd, hvalue⟩ := hvaluebound
    let I : ℝ := ∫ p : Space, momentumWeight W p
    let C : ℝ := Cd + |I| + 1
    have hC : 0 < C := by dsimp [C]; linarith [abs_nonneg I]
    have hCdC : Cd ≤ C := by dsimp [C]; linarith [abs_nonneg I]
    have hIC : I ≤ C := by dsimp [C]; linarith [le_abs_self I]
    refine ⟨C, hC, ?_⟩
    intro d M F hF
    have hs := density_spatial_regular W H M hH d F hF
    obtain ⟨hc, hb⟩ := hgradInt d M F hF
    refine ⟨hlocal d M F hF, ?_, ?_⟩
    · apply hc.congr
      intro q hq
      exact (hs q.1 hq).2 q.2 |>.2.2.2
    · intro t ht x
      constructor
      · rw [((hs t ht).2 x).2.2.2]
        calc
          _ ≤ M * I := hb t ht x
          _ ≤ M * C := mul_le_mul_of_nonneg_left hIC hF.mass_nonneg
          _ = C * M := mul_comm _ _
      · exact (hvalue d M F hF t ht x).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCdC hF.mass_nonneg)
            (Real.rpow_nonneg (show 0 ≤ bracket x by unfold bracket; exact Real.sqrt_nonneg _) _))

  have fixed_density_self_field_prescribed (W : Weights) (H M : ℝ)
      (hH : 0 ≤ H) (hM : 0 ≤ M) :
      ∃ B L : NNReal, ∀ (d : Dynamics) (F : Distribution),
        FixedDensityControl W H M F →
        F04PhaseClamp.PrescribedSlab H (electricField (physicalPull d F)) B L ∧
        ∀ t ∈ Set.Icc 0 H,
          ContDiff ℝ 1 (electricField (physicalPull d F) t) ∧
          ∀ x : Space, Integrable (fun y : Space =>
            density (physicalPull d F) t y • coulomb (x - y)) := by
    obtain ⟨C, hC, hbound⟩ := density_parameter_continuity_bound W H hH
    have hα : 1 < densityExponent W := by
      have hmin : 1 < min W.a 3 := lt_min W.a_gt (by norm_num)
      dsimp [densityExponent]
      linarith
    let A : Weights := ⟨densityExponent W, W.b, 0, hα, W.b_gt, le_rfl⟩
    have hCM : 0 ≤ C * M := mul_nonneg hC.le hM
    have hfamily (d : Dynamics) (F : Distribution) (hF : FixedDensityControl W H M F) :
        DensityFamilyControl A H (C*M) (C*M) (density (physicalPull d F)) := by
      have hb := hbound d M F hF
      refine ⟨?_, hb.1, hb.2.1, ?_⟩
      · intro t ht
        refine ⟨hCM, (density_spatial_regular W H M hH d F hF t ht).1, ?_, ?_⟩
        · intro x
          simpa [spatialWeight, A] using (hb.2.2 t ht x).2
        · refine ⟨C*M, ?_⟩
          rintro y ⟨x, rfl⟩
          exact (hb.2.2 t ht x).1
      · intro t ht x
        exact (hb.2.2 t ht x).1
    obtain ⟨B, L, hfield⟩ := field_parameter_regular A H (C*M) (C*M) hH hCM hCM
    refine ⟨B, L, ?_⟩
    intro d F hF
    exact hfield (density (physicalPull d F)) (hfamily d F hF)

  have actual_field_gradient_difference_bound (W : Weights) (H M : ℝ)
      (hH : 0 ≤ H) (hM : 0 ≤ M) :
      ∃ C : ℝ, 0 < C ∧ ∀ (d : Dynamics) (δ : ℝ), δ ∈ Set.Icc 0 H →
        ∀ F G : Distribution, FixedDensityControl W δ M F →
          FixedDensityControl W δ M G →
          ∀ D : ℝ, Dist0 W δ F G D →
          (∀ t ∈ Set.Icc 0 δ,
            ContDiff ℝ 1 (electricField (physicalPull d F) t) ∧
            ContDiff ℝ 1 (electricField (physicalPull d G) t) ∧
            ∀ x : Space,
              Integrable (fun p : Space => physicalPull d F t (x, p)) ∧
              Integrable (fun p : Space => physicalPull d G t (x, p)) ∧
              Integrable (fun y : Space => density (physicalPull d F) t y • coulomb (x - y)) ∧
              Integrable (fun y : Space => density (physicalPull d G) t y • coulomb (x - y))) ∧
          ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t ∈ Set.Icc 0 δ, ∀ x : Space,
            ‖fderiv ℝ (electricField (physicalPull d F) t) x -
              fderiv ℝ (electricField (physicalPull d G) t) x‖ ≤
                C * (ε + (1 + |Real.log ε|) * D) := by
    obtain ⟨Cs, hCs, hs⟩ := density_parameter_continuity_bound W H hH
    obtain ⟨Cd, hCd, hd⟩ := transported_density_majorant W H hH
    have hα : 1 < densityExponent W := by
      have := lt_min W.a_gt (show (1:ℝ) < 3 by norm_num)
      dsimp [densityExponent]; linarith
    let A : Weights := ⟨densityExponent W, W.b, 0, hα, W.b_gt, le_rfl⟩
    have hCM : 0 ≤ Cs*M := mul_nonneg hCs.le hM
    have hc (d : Dynamics) (δ : ℝ) (hδ : δ ∈ Set.Icc 0 H)
        (U : Distribution) (hU : FixedDensityControl W δ M U)
        (t : ℝ) (ht : t ∈ Set.Icc 0 δ) :
        F03Field.DensityControl A (Cs*M) (density (physicalPull d U) t) ∧
        F03Field.gradientNorm (density (physicalPull d U) t) ≤ Cs*M := by
      let τ := F04PhaseClamp.clampTime δ
      have hcl := clampTime_properties δ hδ.1
      let V : Distribution := fun t z => U (τ t) z
      have hV : FixedDensityControl W H M V := by
        refine ⟨hM, ?_, ?_, ?_, ?_⟩
        · intro s _; exact hU.c1 (τ s) (hcl.2.1 s)
        · apply hU.continuous.comp (hcl.1.prodMap continuous_id).continuousOn
          intro q _; exact hcl.2.1 q.1
        · apply hU.derivative_continuous.comp (hcl.1.prodMap continuous_id).continuousOn
          intro q _; exact hcl.2.1 q.1
        · intro s _ z; exact hU.bound (τ s) (hcl.2.1 s) z
      have heq : density (physicalPull d V) t = density (physicalPull d U) t := by
        have hv : V t = U t := by
          funext z; dsimp [V, τ]; rw [hcl.2.2 t ht]
        funext x
        cases d <;> simp [density, physicalPull, hv]
      have hb := (hs d M V hV).2.2 t ⟨ht.1, ht.2.trans hδ.2⟩
      rw [heq] at hb
      have hbound (x : Space) := (hb x).1
      refine ⟨⟨hCM, (density_spatial_regular W δ M hδ.1 d U hU t ht).1, ?_, ?_⟩, ?_⟩
      · intro x
        simpa [spatialWeight, A] using (hb x).2
      · exact ⟨Cs*M, by rintro _ ⟨x,rfl⟩; exact hbound x⟩
      · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨x,rfl⟩; exact hbound x)
    obtain ⟨J, hJ, hj⟩ := F03Field.field_gradient_difference_bound A (Cs*M) hCM
    refine ⟨J*(1+Cd), mul_pos hJ (by linarith), ?_⟩
    intro d δ hδ F G hF hG D hD
    have hsf := density_spatial_regular W δ M hδ.1 d F hF
    have hsg := density_spatial_regular W δ M hδ.1 d G hG
    obtain ⟨B,L,hself⟩ := fixed_density_self_field_prescribed W δ M hδ.1 hM
    have hf := (hself d F hF).2
    have hg := (hself d G hG).2
    refine ⟨?_, ?_⟩
    · intro t ht
      refine ⟨(hf t ht).1, (hg t ht).1, ?_⟩
      intro x
      exact ⟨(hsf t ht).2 x |>.1, (hsg t ht).2 x |>.1,
        (hf t ht).2 x, (hg t ht).2 x⟩
    · intro ε hε hε1 t ht x
      have hdiff (y : Space) :
          |density (physicalPull d F) t y - density (physicalPull d G) t y| ≤
            (Cd*D)*spatialWeight A y := by
        let τ : ℝ := match d with | .relativistic => 0 | .nonrelativistic => t
        have hτ : τ ∈ Set.Icc 0 H := by
          cases d <;> simp only [τ]
          · exact ⟨le_rfl,hH⟩
          · exact ⟨ht.1,ht.2.trans hδ.2⟩
        let g : Phase → ℝ := fun z => physicalPull d F t z - physicalPull d G t z
        have hgm : Measurable g := by
          have hfc := (hF.c1 t ht).continuous
          have hgc := (hG.c1 t ht).continuous
          apply Continuous.measurable
          cases d <;> dsimp [g,physicalPull]
          · exact hfc.sub hgc
          · exact (hfc.comp (by fun_prop)).sub (hgc.comp (by fun_prop))
        have henv (z : Phase) : |g z| ≤ D*transportedWeight W d τ z := by
          cases d
          · simpa [g, physicalPull, τ, transportedWeight, F05WeightLogDisplacement.phaseWeight]
              using hD.2 t ht z
          · simpa [g, physicalPull, τ, transportedWeight, velocity,
              F05WeightLogDisplacement.phaseWeight] using hD.2 t ht (z.1-t • z.2,z.2)
        have hb := (hd d τ hτ g D hgm hD.1 henv y).2
        have heq : density (fun _ => g) τ y =
            density (physicalPull d F) t y - density (physicalPull d G) t y := by
          exact integral_sub ((hsf t ht).2 y).1 ((hsg t ht).2 y).1
        rw [heq] at hb
        simpa [spatialWeight,A,mul_assoc] using hb
      have hfc := hc d δ hδ F hF t ht
      have hgc := hc d δ hδ G hG t ht
      have hb := hj (Cs*M) (Cs*M) _ _ hfc.1 hgc.1 hfc.2 hgc.2
        (Cd*D) (mul_nonneg hCd.le hD.1) hdiff ε hε hε1 x
      change ‖fderiv ℝ (electricField (physicalPull d F) t) x -
        fderiv ℝ (electricField (physicalPull d G) t) x‖ ≤ _ at hb
      apply hb.trans
      have hp : 0 ≤ 1+|Real.log ε| := by positivity
      have h1 : 0 ≤ J*Cd*ε := by positivity
      have h2 : 0 ≤ J*(1+|Real.log ε|)*D := mul_nonneg (mul_nonneg hJ.le hp) hD.1
      nlinarith
  have hreflect (W : Weights) (T M : ℝ) (F : Distribution) (hF : FixedDensityControl W T M F) :
      FixedDensityControl W T M (fun t z => F t (z.1,-z.2)) := by
    let R : Phase →L[ℝ] Phase := (ContinuousLinearMap.fst ℝ Space Space).prod
      (-ContinuousLinearMap.snd ℝ Space Space)
    have hR (z : Phase) : R z = (z.1,-z.2) := rfl
    have hn : ‖R‖ ≤ 1 := by
      apply R.opNorm_le_bound (by norm_num)
      intro z
      simp only [hR, Prod.norm_def, norm_neg, one_mul]
      exact le_rfl
    have hd (t : ℝ) (ht : t ∈ Set.Icc 0 T) (z : Phase) :
        fderiv ℝ (fun z : Phase => F t (z.1,-z.2)) z = (fderiv ℝ (F t) (R z)).comp R := by
      exact ((hF.c1 t ht).differentiable (by norm_num) (R z)).hasFDerivAt.comp z R.hasFDerivAt |>.fderiv
    refine ⟨hF.mass_nonneg, ?_, ?_, ?_, ?_⟩
    · intro t ht
      exact (hF.c1 t ht).comp R.contDiff
    · exact hF.continuous.comp (continuous_id.prodMap R.continuous).continuousOn (by intro q hq; exact hq)
    · have hh := hF.derivative_continuous.comp (continuous_id.prodMap R.continuous).continuousOn
        (by intro q hq; exact hq)
      have hh' : ContinuousOn (fun q : ℝ × Phase => (fderiv ℝ (F q.1) (R q.2)).comp R) (phaseSlab T) := hh.clm_comp continuousOn_const
      exact hh'.congr (by intro q hq; exact (hd q.1 hq q.2))
    · intro t ht z
      rw [hd t ht z]
      have hb := hF.bound t ht (R z)
      have hw : F05WeightLogDisplacement.phaseWeight W (R z) = F05WeightLogDisplacement.phaseWeight W z := by
        simp [F05WeightLogDisplacement.phaseWeight,spatialWeight,momentumWeight,bracket,gamma,hR]
      rw [hw] at hb
      have hc : ‖(fderiv ℝ (F t) (R z)).comp R‖ ≤ ‖fderiv ℝ (F t) (R z)‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (by nlinarith [norm_nonneg (fderiv ℝ (F t) (R z))])
      change |F t (R z)| + _ ≤ _
      linarith
  let T := |a| + H
  have hT : 0 ≤ T := add_nonneg (abs_nonneg a) hH
  obtain ⟨C,hC,hgrad⟩ := actual_field_gradient_difference_bound W T M hT hM
  refine ⟨C,hC,?_⟩
  intro d δ hδ F G hF hG D hD
  let c := F04PhaseClamp.clampTime δ
  have hcl := clampTime_properties δ hδ.1
  let V : Distribution → Distribution := fun U s z => U (c (s-a)) z
  let R : Distribution → Distribution := fun U s z => U (c (-s-a)) (z.1,-z.2)
  have hweight (z : Phase) : F05WeightLogDisplacement.phaseWeight W (z.1,-z.2) =
      F05WeightLogDisplacement.phaseWeight W z := by
    simp [F05WeightLogDisplacement.phaseWeight,spatialWeight,momentumWeight,bracket,gamma]
  have hctrl (U : Distribution) (hU : FixedDensityControl W δ M U)
      (k : ℝ → ℝ) (hk : Continuous k) (hkr : ∀ s, k s ∈ Set.Icc 0 δ) :
      FixedDensityControl W T M (fun s z => U (k s) z) := by
    refine ⟨hU.mass_nonneg, ?_, ?_, ?_, ?_⟩
    · intro s _; exact hU.c1 _ (hkr _)
    · apply hU.continuous.comp (hk.prodMap continuous_id).continuousOn
      intro q _; exact hkr _
    · apply hU.derivative_continuous.comp (hk.prodMap continuous_id).continuousOn
      intro q _; exact hkr _
    · intro s _ z; exact hU.bound _ (hkr _) z
  have hV (U : Distribution) (hU : FixedDensityControl W δ M U) :
      FixedDensityControl W T M (V U) :=
    hctrl U hU _ (hcl.1.comp (continuous_id.sub continuous_const)) (fun _ => hcl.2.1 _)
  have hR (U : Distribution) (hU : FixedDensityControl W δ M U) :
      FixedDensityControl W T M (R U) :=
    hreflect W T M _ (hctrl U hU _ (hcl.1.comp (continuous_id.neg.sub continuous_const)) (fun _ => hcl.2.1 _))
  have hDV : Dist0 W T (V F) (V G) D := by
    refine ⟨hD.1,?_⟩
    intro s _ z
    exact hD.2 _ (hcl.2.1 _) z
  have hDR : Dist0 W T (R F) (R G) D := by
    refine ⟨hD.1,?_⟩
    intro s _ z
    have hh := hD.2 _ (hcl.2.1 (-s-a)) (z.1,-z.2)
    simpa only [hweight] using hh
  have hp (U : Distribution) (t : ℝ) (ht : t ∈ Set.Icc 0 δ) :
      physicalPull d (V U) (a+t) = absolutePull d a U t := by
    have hv : V U (a+t) = U t := by
      funext z; dsimp [V,c]; rw [add_sub_cancel_left,hcl.2.2 t ht]
    funext z
    cases d <;> simp [physicalPull,absolutePull,hv]
  have hrp (U : Distribution) (t : ℝ) (ht : t ∈ Set.Icc 0 δ) (x p : Space) :
      physicalPull d (R U) (-(a+t)) (x,-p) = absolutePull d a U t (x,p) := by
    have hv : R U (-(a+t)) = fun z : Phase => U t (z.1,-z.2) := by
      funext z
      dsimp [R,c]
      rw [show -(-(a+t))-a=t by ring,hcl.2.2 t ht]
    cases d <;> simp only [physicalPull,absolutePull,hv]
    · simp only [neg_neg]
    · simp only [smul_neg,neg_smul,neg_neg]
  have he (U : Distribution) (t : ℝ) (ht : t ∈ Set.Icc 0 δ) :
      electricField (physicalPull d (V U)) (a+t) = electricField (absolutePull d a U) t := by
    funext x; simp only [HFM.electricField,HFM.density,hp U t ht]
  have hden (U : Distribution) (t : ℝ) (ht : t ∈ Set.Icc 0 δ) :
      density (physicalPull d (R U)) (-(a+t)) = density (absolutePull d a U) t := by
    funext x
    change (∫ p : Space, physicalPull d (R U) (-(a+t)) (x,p)) = _
    rw [← integral_neg_eq_self (fun p : Space => physicalPull d (R U) (-(a+t)) (x,p)) volume]
    simp only [hrp U t ht,HFM.density]
  have her (U : Distribution) (t : ℝ) (ht : t ∈ Set.Icc 0 δ) :
      electricField (physicalPull d (R U)) (-(a+t)) = electricField (absolutePull d a U) t := by
    funext x; simp only [HFM.electricField,hden U t ht]
  have htT (t : ℝ) (ht : t ∈ Set.Icc 0 δ) : a+t ≤ T ∧ -(a+t) ≤ T := by
    dsimp [T]; constructor <;> linarith [le_abs_self a,neg_le_abs a,ht.1,ht.2,hδ.2]
  have hv := hgrad d T ⟨hT,le_rfl⟩ (V F) (V G) (hV F hF) (hV G hG) D hDV
  have hr := hgrad d T ⟨hT,le_rfl⟩ (R F) (R G) (hR F hF) (hR G hG) D hDR
  refine ⟨?_,?_⟩
  · intro t ht
    by_cases hb : 0 ≤ a+t
    · have hh := hv.1 (a+t) ⟨hb,(htT t ht).1⟩
      rw [he F t ht,he G t ht] at hh
      refine ⟨hh.1,hh.2.1,?_⟩
      intro x
      simpa only [HFM.density,hp F t ht,hp G t ht] using hh.2.2 x
    · have hh := hr.1 (-(a+t)) ⟨by linarith,(htT t ht).2⟩
      rw [her F t ht,her G t ht] at hh
      refine ⟨hh.1,hh.2.1,?_⟩
      intro x
      have hfx := ((hh.2.2 x).1).comp_neg
      have hgx := ((hh.2.2 x).2.1).comp_neg
      refine ⟨?_,?_,?_,?_⟩
      · simpa only [hrp F t ht] using hfx
      · simpa only [hrp G t ht] using hgx
      · simpa only [hden F t ht] using (hh.2.2 x).2.2.1
      · simpa only [hden G t ht] using (hh.2.2 x).2.2.2
  · intro ε hε hε1 t ht x
    by_cases hb : 0 ≤ a+t
    · have hh := hv.2 ε hε hε1 (a+t) ⟨hb,(htT t ht).1⟩ x
      simpa only [he F t ht,he G t ht] using hh
    · have hh := hr.2 ε hε hε1 (-(a+t)) ⟨by linarith,(htT t ht).2⟩ x
      simpa only [her F t ht,her G t ht] using hh

end HFM.F06

end reviewed_replay_6

section reviewed_replay_7
-- REVIEWED MODULE F06AbsoluteFieldIdentification

open HFM.Evolution.LocalConstruction
open MeasureTheory Filter
open scoped Topology
namespace HFM.F06
open HFM.F05

theorem absolute_field_limit_identification (W : Weights) (d : Dynamics) (a δ τ M : ℝ)
    (B L : NNReal) (hτ : 0 ≤ τ) (hτδ : τ ≤ δ)
    (f₀ : Phase → ℝ) (U : ℕ → Distribution) (G : ℕ → F04Flow.GlobalField Phase)
    (hU : AbsoluteUniformIterationData W d a δ M B L f₀ U G)
    (F : Distribution)
    (hc : ContinuousOn (fun q : ℝ × Phase => F q.1 q.2) (phaseSlab τ))
    (hlim : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Dist0 W τ (U n) F ε) :
    F04PhaseClamp.PrescribedSlab τ (electricField (absolutePull d a F)) B L ∧
    (∀ t ∈ Set.Icc 0 τ,
      ContDiff ℝ 1 (electricField (absolutePull d a F) t) ∧
      ∀ x : Space,
        Integrable (fun p : Space => absolutePull d a F t (x, p)) ∧
        Integrable (fun y : Space => density (absolutePull d a F) t y • coulomb (x - y)) ∧
        HasFDerivAt (electricField (absolutePull d a F) t)
          (fderiv ℝ (electricField (absolutePull d a F) t) x) x) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ t ∈ Set.Icc 0 τ, ∀ x : Space,
        ‖electricField (absolutePull d a (U n)) t x -
          electricField (absolutePull d a F) t x‖ ≤ ε ∧
        ‖fderiv ℝ (electricField (absolutePull d a (U n)) t) x -
          fderiv ℝ (electricField (absolutePull d a F) t) x‖ ≤ ε := by
  classical
  have hvalue (W : Weights) (a H : ℝ) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : Dynamics) (δ : ℝ), δ ∈ Set.Icc 0 H →
      ∀ (F G : Distribution) (M₁ M₂ : ℝ),
        (∀ t ∈ Set.Icc 0 δ, Measurable (F t)) →
        (∀ t ∈ Set.Icc 0 δ, Measurable (G t)) →
        Bound0 W δ F M₁ → Bound0 W δ G M₂ →
        ∀ D : ℝ, Dist0 W δ F G D → ∀ t ∈ Set.Icc 0 δ, ∀ x : Space,
          Integrable (fun p : Space => absolutePull d a F t (x, p)) ∧
          Integrable (fun p : Space => absolutePull d a G t (x, p)) ∧
          Integrable (fun y : Space => density (absolutePull d a F) t y • coulomb (x - y)) ∧
          Integrable (fun y : Space => density (absolutePull d a G) t y • coulomb (x - y)) ∧
          ‖electricField (absolutePull d a F) t x -
            electricField (absolutePull d a G) t x‖ ≤ C * D := by
    exact absolute_field_value_difference_bound W a H hH
  have hgrad_absolute (W : Weights) (a H M : ℝ)
    (hH : 0 ≤ H) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : Dynamics) (δ : ℝ), δ ∈ Set.Icc 0 H →
      ∀ F G : Distribution, FixedDensityControl W δ M F →
        FixedDensityControl W δ M G →
        ∀ D : ℝ, Dist0 W δ F G D →
        (∀ t ∈ Set.Icc 0 δ,
          ContDiff ℝ 1 (electricField (absolutePull d a F) t) ∧
          ContDiff ℝ 1 (electricField (absolutePull d a G) t) ∧
          ∀ x : Space,
            Integrable (fun p : Space => absolutePull d a F t (x, p)) ∧
            Integrable (fun p : Space => absolutePull d a G t (x, p)) ∧
            Integrable (fun y : Space => density (absolutePull d a F) t y • coulomb (x - y)) ∧
            Integrable (fun y : Space => density (absolutePull d a G) t y • coulomb (x - y))) ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t ∈ Set.Icc 0 δ, ∀ x : Space,
          ‖fderiv ℝ (electricField (absolutePull d a F) t) x -
            fderiv ℝ (electricField (absolutePull d a G) t) x‖ ≤
              C * (ε + (1 + |Real.log ε|) * D) := by
    exact absolute_field_gradient_difference_bound W a H M hH hM
  have hM : 0 ≤ M := (hU.control 0).mass_nonneg
  have hsub : phaseSlab τ ⊆ phaseSlab δ := fun q hq => ⟨hq.1,hq.2.trans hτδ⟩
  have hcontrol (n : ℕ) : FixedDensityControl W τ M (U n) :=
    ⟨hM, fun t ht => (hU.control n).c1 t ⟨ht.1,ht.2.trans hτδ⟩,
      (hU.control n).continuous.mono hsub,
      (hU.control n).derivative_continuous.mono hsub,
      fun t ht z => (hU.control n).bound t ⟨ht.1,ht.2.trans hτδ⟩ z⟩
  have hbn (n : ℕ) : Bound0 W τ (U n) M := by
    refine ⟨hM, ?_⟩
    intro t ht z
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans ((hcontrol n).bound t ht z)
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (z : Phase) :
      Tendsto (fun n => U n t z) atTop (𝓝 (F t z)) := by
    apply Metric.tendsto_atTop.mpr
    intro e he
    obtain ⟨N,hN⟩ := hlim (e/(2*(|F05WeightLogDisplacement.phaseWeight W z|+1))) (by positivity)
    refine ⟨N,fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hh := (hN n hn).2 t ht z
    have hdv : e/(2*(|F05WeightLogDisplacement.phaseWeight W z|+1))*
        |F05WeightLogDisplacement.phaseWeight W z| < e := by
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ (by positivity : 0 < 2*(|F05WeightLogDisplacement.phaseWeight W z|+1))).2
      nlinarith [abs_nonneg (F05WeightLogDisplacement.phaseWeight W z)]
    exact (hh.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))).trans_lt hdv
  have hFb : Bound0 W τ F M := by
    refine ⟨hM,fun t ht z => ?_⟩
    exact le_of_tendsto ((hpoint t ht z).abs) (Filter.Eventually.of_forall (fun n => (hbn n).2 t ht z))
  have hFm (t : ℝ) (ht : t ∈ Set.Icc 0 τ) : Measurable (F t) := by
    apply Continuous.measurable
    exact hc.comp_continuous (continuous_const.prodMk continuous_id) (fun z => ht)
  obtain ⟨Cv,hCv,hv⟩ := hvalue W a τ hτ
  let E : ℝ → Space → Space := electricField (absolutePull d a F)
  let En (n : ℕ) : ℝ → Space → Space := electricField (absolutePull d a (U n))
  have hvalues : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ t ∈ Set.Icc 0 τ, ∀ x : Space, ‖En n t x-E t x‖ ≤ e := by
    intro e he
    obtain ⟨N,hN⟩ := hlim (e/Cv) (div_pos he hCv)
    refine ⟨N,fun n hn t ht x => ?_⟩
    have hb := hv d τ ⟨hτ,le_rfl⟩ (U n) F M M
      (fun s hs => (hcontrol n).c1 s hs |>.continuous.measurable) hFm
      (hbn n) hFb (e/Cv) (hN n hn) t ht x
    exact hb.2.2.2.2.trans_eq (by field_simp)
  have hIntegrable (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (x : Space) :
      Integrable (fun p : Space => absolutePull d a F t (x,p)) ∧
      Integrable (fun y : Space => density (absolutePull d a F) t y • coulomb (x-y)) := by
    obtain ⟨N,hN⟩ := hlim 1 (by norm_num)
    have hb := hv d τ ⟨hτ,le_rfl⟩ (U N) F M M
      (fun s hs => (hcontrol N).c1 s hs |>.continuous.measurable) hFm
      (hbn N) hFb 1 (hN N le_rfl) t ht x
    exact ⟨hb.2.1,hb.2.2.2.1⟩
  have hvc : TendstoUniformlyOn (fun n (q : ℝ × Space) => En n q.1 q.2)
      (fun q => E q.1 q.2) atTop (slab τ) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro e he
    obtain ⟨N,hN⟩ := hvalues (e/2) (by positivity)
    exact Filter.eventually_atTop.mpr ⟨N,fun n hn q hq => by
      rw [dist_comm,dist_eq_norm];exact (hN n hn q.1 hq q.2).trans_lt (by linarith)⟩
  obtain ⟨Cg,hCg,hgrad⟩ := hgrad_absolute W a τ M hτ hM
  have hphase (e : ℝ) (he : 0 < e) : ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m →
      Dist0 W τ (U n) (U m) e := by
    obtain ⟨N,hN⟩ := hlim (e/2) (by positivity)
    refine ⟨N,fun n m hn hm => ⟨he.le,?_⟩⟩
    intro t ht z
    calc
      |U n t z-U m t z| ≤ |U n t z-F t z|+|U m t z-F t z| := by
        simpa only [Real.norm_eq_abs,abs_sub_comm (F t z) (U m t z)] using norm_sub_le_norm_sub_add_norm_sub (U n t z) (F t z) (U m t z)
      _ ≤ (e/2)*F05WeightLogDisplacement.phaseWeight W z +
          (e/2)*F05WeightLogDisplacement.phaseWeight W z :=
        add_le_add ((hN n hn).2 t ht z) ((hN m hm).2 t ht z)
      _ = e*F05WeightLogDisplacement.phaseWeight W z := by ring
  have hdc : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m →
      ∀ t ∈ Set.Icc 0 τ, ∀ x : Space,
        ‖fderiv ℝ (En n t) x-fderiv ℝ (En m t) x‖ < e := by
    intro e he
    let η : ℝ := min 1 (e/(4*Cg))
    have hη : 0 < η := lt_min (by norm_num) (by positivity)
    have hη1 : η ≤ 1 := min_le_left _ _
    let a : ℝ := 1+|Real.log η|
    have ha : 0 < a := by dsimp [a]; positivity
    let b : ℝ := e/(4*Cg*a)
    have hb : 0 < b := by dsimp [b]; positivity
    obtain ⟨N,hN⟩ := hphase b hb
    refine ⟨N,fun n m hn hm t ht x => ?_⟩
    have hh := (hgrad d τ ⟨hτ,le_rfl⟩ (U n) (U m) (hcontrol n) (hcontrol m)
      b (hN n m hn hm)).2 η hη hη1 t ht x
    apply hh.trans_lt
    have h1 : Cg*η ≤ e/4 := by
      have := min_le_right (1:ℝ) (e/(4*Cg))
      dsimp [η]
      exact (mul_le_mul_of_nonneg_left this hCg.le).trans_eq (by field_simp)
    have h2 : Cg*a*b = e/4 := by dsimp [b]; field_simp
    calc
      Cg*(η+(1+|Real.log η|)*b) = Cg*η+Cg*a*b := by dsimp [a];ring
      _ ≤ e/4+e/4 := add_le_add h1 h2.le
      _ < e := by linarith
  let Dn (n : ℕ) (q : ℝ × Space) := fderiv ℝ (En n q.1) q.2
  have huc : UniformCauchySeqOn Dn atTop (slab τ) := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro e he
    obtain ⟨N,hN⟩ := hdc e he
    exact ⟨N,fun n hn m hm q hq => by
      rw [dist_eq_norm];exact hN n m hn hm q.1 hq q.2⟩
  have hex (q : slab τ) : ∃ v : Space →L[ℝ] Space, Tendsto (fun n => Dn n q) atTop (𝓝 v) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro e he
    obtain ⟨N,hN⟩ := hdc e he
    exact ⟨N,fun n hn m hm => by rw [dist_eq_norm];exact hN n m hn hm q.1.1 q.2 q.1.2⟩
  choose K hK using hex
  let J (q : ℝ × Space) : Space →L[ℝ] Space := if hq : q ∈ slab τ then K ⟨q,hq⟩ else 0
  have hJ (q : ℝ × Space) (hq : q ∈ slab τ) : Tendsto (fun n => Dn n q) atTop (𝓝 (J q)) := by
    simpa only [J,dif_pos hq] using hK ⟨q,hq⟩
  have hdu : TendstoUniformlyOn Dn J atTop (slab τ) := huc.tendstoUniformlyOn_of_tendsto hJ
  have hcontE : ContinuousOn (fun q : ℝ × Space => E q.1 q.2) (slab τ) :=
    hvc.continuousOn (Filter.Eventually.frequently (Filter.Eventually.of_forall
      (fun n => (hU.field_control n).continuous.mono (fun q hq => ⟨hq.1,hq.2.trans hτδ⟩))))
  have hcontJ : ContinuousOn J (slab τ) :=
    hdu.continuousOn (Filter.Eventually.frequently (Filter.Eventually.of_forall
      (fun n => (hU.field_control n).derivative_continuous.mono (fun q hq => ⟨hq.1,hq.2.trans hτδ⟩))))
  have hder (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (x : Space) : HasFDerivAt (E t) (J (t,x)) x := by
    refine hasFDerivAt_of_tendstoUniformly
      (f := fun n => En n t) (f' := fun n x => Dn n (t,x))
      (l := atTop) (g := E t) (g' := fun y => J (t,y)) ?_ ?_ ?_ x
    · apply Metric.tendstoUniformly_iff.mpr
      intro e he
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hdu e he] with n hn x
      exact hn (t,x) ht
    · intro n y
      exact ((hU.field_control n).spatial_differentiable t ⟨ht.1,ht.2.trans hτδ⟩ y).hasFDerivAt
    · intro y
      exact hvc.tendsto_at (x := (t,y)) ht
  have hdf (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (x : Space) : fderiv ℝ (E t) x = J (t,x) :=
    (hder t ht x).fderiv
  have hjoint : ContinuousOn (fun q : ℝ × Space => fderiv ℝ (E q.1) q.2) (slab τ) :=
    hcontJ.congr (fun q hq => hdf q.1 hq q.2)
  have hC1 (t : ℝ) (ht : t ∈ Set.Icc 0 τ) : ContDiff ℝ 1 (E t) := by
    apply contDiff_one_iff_fderiv.mpr
    refine ⟨fun x => (hder t ht x).differentiableAt, ?_⟩
    exact hjoint.comp_continuous (continuous_const.prodMk continuous_id) (fun x => ht)
  have hfinal : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ t ∈ Set.Icc 0 τ, ∀ x : Space,
        ‖En n t x-E t x‖ ≤ e ∧ ‖fderiv ℝ (En n t) x-fderiv ℝ (E t) x‖ ≤ e := by
    intro e he
    obtain ⟨N,hN⟩ := hvalues e he
    obtain ⟨N',hN'⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hdu e he)
    refine ⟨max N N', fun n hn t ht x => ⟨hN n ((le_max_left _ _).trans hn) t ht x,?_⟩⟩
    rw [hdf t ht x]
    have hh : ‖fderiv ℝ (En n t) x-J (t,x)‖ < e := by
      simpa only [dist_comm,dist_eq_norm] using hN' n ((le_max_right _ _).trans hn) (t,x) ht
    exact hh.le
  refine ⟨⟨hτ,hcontE,fun t ht x => (hder t ht x).differentiableAt,hjoint,?_,?_⟩,?_,hfinal⟩
  · intro t ht x
    exact le_of_tendsto (hvc.tendsto_at (x := (t,x)) ht |>.norm)
      (Filter.Eventually.of_forall (fun n => (hU.field_control n).field_bound t ⟨ht.1,ht.2.trans hτδ⟩ x))
  · intro t ht x
    rw [hdf t ht x]
    exact le_of_tendsto ((hJ (t,x) ht).norm)
      (Filter.Eventually.of_forall (fun n => (hU.field_control n).derivative_bound t ⟨ht.1,ht.2.trans hτδ⟩ x))
  · intro t ht
    refine ⟨hC1 t ht,fun x => ⟨(hIntegrable t ht x).1,(hIntegrable t ht x).2,?_⟩⟩
    rw [hdf t ht x]
    exact hder t ht x

end HFM.F06

end reviewed_replay_7

section reviewed_replay_8
-- REVIEWED MODULE F06AbsoluteLimitTransport

open HFM.Evolution.LocalConstruction

open MeasureTheory Filter
open scoped Topology
namespace HFM.F06
open HFM.F05 F04PhaseClamp
set_option maxHeartbeats 2400000

theorem absolute_iteration_limit_prescribed_transport_C1
    (W : Weights) (d : Dynamics) (a δ τ M : ℝ) (B L : NNReal)
    (hτ : 0 ≤ τ) (hτδ : τ ≤ δ)
    (f₀ : Phase → ℝ) (U : ℕ → Distribution) (G : ℕ → F04Flow.GlobalField Phase)
    (hU : AbsoluteUniformIterationData W d a δ M B L f₀ U G)
    (F : Distribution)
    (hc : ContinuousOn (fun q : ℝ × Phase => F q.1 q.2) (phaseSlab τ))
    (hlim : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Dist0 W τ (U n) F ε)
    (hfield : AbsoluteActualLimitFieldData d a τ B L U F) :
    ∃ Glim : F04Flow.GlobalField Phase,
      (∀ (t : ℝ) (z : Phase), Glim.toFun t z =
        absoluteClampedFixedField d a (electricField (absolutePull d a F)) τ t z) ∧
      (∀ t ∈ Set.Icc 0 τ, ∀ z : Phase, F t z = prescribedTransport Glim f₀ t z) ∧
      ContDiff ℝ 1 (fun q : ℝ × Phase => prescribedTransport Glim f₀ q.1 q.2) ∧
      ContDiffOn ℝ 1 (fun q : ℝ × Phase => F q.1 q.2) (phaseSlab τ) ∧
      FixedDensityControl W τ M F ∧ Bound1 W τ F M ∧
      (∀ t ∈ Set.Icc 0 τ, ∀ z : Phase, 0 ≤ F t z) ∧
      (∀ z : Phase, F 0 z = f₀ z) := by
  classical
  have happrox : ∃ (Glim : F04Flow.GlobalField Phase) (A K : NNReal),
      (∀ (t : ℝ) (z : Phase), Glim.toFun t z =
        absoluteClampedFixedField d a (electricField (absolutePull d a F)) τ t z) ∧
      FlowDerivativeApproximation τ G Glim A K := by
    have hclamp (S : ℝ) (hS : 0 ≤ S) :
        Continuous (clampTime S) ∧
        (∀ t : ℝ, clampTime S t ∈ Set.Icc 0 S) ∧
        (∀ t ∈ Set.Icc 0 S, clampTime S t = t) := by
      refine ⟨(continuous_id.max continuous_const).min continuous_const, ?_, ?_⟩
      · intro t
        exact ⟨le_min (le_max_right t 0) hS, min_le_right _ _⟩
      · intro t ht
        simp only [clampTime, max_eq_left ht.1, min_eq_left ht.2]
    let clampedE (E : ℝ → Space → Space) (S t : ℝ) (x : Space) := E (clampTime S t) x
    have hclamped (S : ℝ) (E : ℝ → Space → Space)
        (B L : NNReal) (hE : PrescribedSlab S E B L) :
        Continuous (fun q : ℝ × Space => clampedE E S q.1 q.2) ∧
        (∀ t : ℝ, Differentiable ℝ (clampedE E S t)) ∧
        Continuous (fun q : ℝ × Space => fderiv ℝ (clampedE E S q.1) q.2) ∧
        (∀ t x, ‖clampedE E S t x‖ ≤ (B : ℝ)) ∧
        (∀ t x, ‖fderiv ℝ (clampedE E S t) x‖ ≤ (L : ℝ)) ∧
        (∀ t ∈ Set.Icc 0 S, ∀ x, clampedE E S t x = E t x) := by
      have hc := hclamp S hE.nonneg
      have hmap : Continuous (fun q : ℝ × Space => (clampTime S q.1, q.2)) :=
        (hc.1.comp continuous_fst).prodMk continuous_snd
      have hrange : ∀ q : ℝ × Space, (clampTime S q.1, q.2) ∈ slab S := by
        intro q
        exact hc.2.1 q.1
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hE.continuous.comp_continuous hmap hrange
      · intro t
        exact hE.spatial_differentiable _ (hc.2.1 t)
      · exact hE.derivative_continuous.comp_continuous hmap hrange
      · intro t x
        exact hE.field_bound _ (hc.2.1 t) x
      · intro t x
        exact hE.derivative_bound _ (hc.2.1 t) x
      · intro t ht x
        dsimp only [clampedE]
        rw [hc.2.2 t ht]
    have hglobal (H : ℝ) (hH : 0 ≤ H) :
        ∃ C : ℝ, 0 < C ∧ ∀ (d : Dynamics) (E : ℝ → Space → Space) (B L : NNReal),
          F04PhaseClamp.PrescribedSlab H E B L →
          ∃ F : F04Flow.GlobalField Phase,
            (∀ (t : ℝ) (z : Phase), F.toFun t z = absoluteClampedFixedField d a E H t z) ∧
            (∀ t ∈ Set.Icc 0 H, ∀ z : Phase, F.toFun t z = absoluteClampedFixedField d a E H t z) ∧
            (∀ t : ℝ, ContDiff ℝ 1 (F.toFun t)) ∧
            Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) ∧
            (∀ (t : ℝ) (z : Phase), ‖fderiv ℝ (F.toFun t) z‖ ≤ C * (1 + (L : ℝ))) ∧
            (F.K : ℝ) ≤ C * (1 + (L : ℝ)) ∧
            (∀ (t : ℝ) (z : Phase), ‖F.toFun t z‖ ≤ C * (1 + (B : ℝ))) := by
      let C : ℝ := (1 + (|a| + H)) ^ 2
      have hC : 1 ≤ C := by dsimp [C]; nlinarith [abs_nonneg a]
      refine ⟨C, by linarith [abs_nonneg a], ?_⟩
      intro d E B L hE
      have hc := hclamp H hH
      have he := hclamped H E B L hE
      let τ := fun t => a + F04PhaseClamp.clampTime H t
      let e := clampedE E H
      have ht (t : ℝ) : |τ t| ≤ |a| + H := by
        exact (abs_add_le a (clampTime H t)).trans (by rw [abs_of_nonneg (hc.2.1 t).1]; linarith [(hc.2.1 t).2])
      have hp (f : ℝ → Phase → Phase)
          (hf : Continuous (fun q : ℝ × Phase => f q.1 q.2))
          (hd : ∀ t, Differentiable ℝ (f t))
          (hD : Continuous (fun q : ℝ × Phase => fderiv ℝ (f q.1) q.2))
          (hn : ∀ t z, ‖fderiv ℝ (f t) z‖ ≤ C * (1 + (L : ℝ)))
          (hv : ∀ t z, ‖f t z‖ ≤ C * (1 + (B : ℝ)))
          (heq : ∀ t z, f t z = absoluteClampedFixedField d a E H t z) :
          ∃ F : F04Flow.GlobalField Phase,
            (∀ t z, F.toFun t z = absoluteClampedFixedField d a E H t z) ∧
            (∀ t ∈ Set.Icc 0 H, ∀ z, F.toFun t z = absoluteClampedFixedField d a E H t z) ∧
            (∀ t, ContDiff ℝ 1 (F.toFun t)) ∧
            Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) ∧
            (∀ t z, ‖fderiv ℝ (F.toFun t) z‖ ≤ C * (1 + (L : ℝ))) ∧
            (F.K : ℝ) ≤ C * (1 + (L : ℝ)) ∧
            (∀ t z, ‖F.toFun t z‖ ≤ C * (1 + (B : ℝ))) := by
        let K : NNReal := ⟨C * (1 + (L : ℝ)), by positivity⟩
        have hlip (t : ℝ) : LipschitzWith K (f t) := by
          apply lipschitzWith_of_nnnorm_fderiv_le (hd t)
          intro z
          exact_mod_cast hn t z
        refine ⟨⟨f, hf, K, hlip⟩, heq, ?_, ?_, hD, hn, le_rfl, hv⟩
        · intro t htt z
          change f t z = _
          exact heq t z
        · intro t
          exact contDiff_one_iff_fderiv.mpr ⟨hd t, hD.comp (continuous_const.prodMk continuous_id)⟩
      cases d with
      | relativistic =>
        let f := F04PhaseClamp.phaseField Dynamics.relativistic e
        have hd (t : ℝ) (z : Phase) := F04PhaseClamp.phaseField_hasFDerivAt Dynamics.relativistic e t (he.2.1 t) z
        have hj := F04PhaseClamp.phaseField_joint_continuity Dynamics.relativistic e he.1 he.2.2.1
        have hl := F04PhaseClamp.phaseField_lipschitz Dynamics.relativistic e L he.2.1 he.2.2.2.2.1
        apply hp f hj.1 (fun t z => (hd t z).1.differentiableAt)
        · convert hj.2 using 1
          funext q
          exact (hd q.1 q.2).2
        · intro t z
          rw [(hd t z).2]
          exact (hl.1 t z).trans (by
            change max (1 : ℝ) (L : ℝ) ≤ C * (1 + (L : ℝ))
            apply max_le <;> nlinarith [L.coe_nonneg])
        · intro t z
          apply max_le
          · exact (F04Velocity.norm_velocity_relativistic_le_one z.2).trans (by nlinarith [B.coe_nonneg])
          · exact (he.2.2.2.1 t z.1).trans (by nlinarith [B.coe_nonneg])
        · intro t z; rfl
      | nonrelativistic =>
        let S (t : ℝ) : Phase →L[ℝ] Space :=
          (ContinuousLinearMap.fst ℝ Space Space) + τ t • (ContinuousLinearMap.snd ℝ Space Space)
        let O (t : ℝ) : Space →L[ℝ] Phase :=
          ((-τ t) • ContinuousLinearMap.id ℝ Space).prod (ContinuousLinearMap.id ℝ Space)
        let f (t : ℝ) (z : Phase) : Phase := O t (e t (S t z))
        let D (t : ℝ) (z : Phase) : Phase →L[ℝ] Phase :=
          (O t).comp ((fderiv ℝ (e t) (S t z)).comp (S t))
        have hs : Continuous S := by
          exact continuous_const.add ((continuous_const.add hc.1).smul continuous_const)
        have ho : Continuous O := by
          exact (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := Space) (F := Space) (G := Space) ℝ).continuous.comp
            (((continuous_const.add hc.1).neg.smul continuous_const).prodMk continuous_const)
        have hmap : Continuous (fun q : ℝ × Phase => (q.1, S q.1 q.2)) :=
          continuous_fst.prodMk ((hs.comp continuous_fst).clm_apply continuous_snd)
        have hfc : Continuous (fun q : ℝ × Phase => f q.1 q.2) :=
          (ho.comp continuous_fst).clm_apply (he.1.comp hmap)
        have hfd (t : ℝ) (z : Phase) : HasFDerivAt (f t) (D t z) z :=
          (O t).hasFDerivAt.comp z (((he.2.1 t) (S t z)).hasFDerivAt.comp z (S t).hasFDerivAt)
        have hDc : Continuous (fun q : ℝ × Phase => D q.1 q.2) :=
          (ho.comp continuous_fst).clm_comp ((he.2.2.1.comp hmap).clm_comp (hs.comp continuous_fst))
        have hsn (t : ℝ) : ‖S t‖ ≤ 1 + (|a| + H) := by
          calc
            ‖S t‖ ≤ ‖ContinuousLinearMap.fst ℝ Space Space‖ +
                ‖τ t • ContinuousLinearMap.snd ℝ Space Space‖ := norm_add_le _ _
            _ ≤ 1 + |τ t| * 1 := add_le_add (ContinuousLinearMap.norm_fst_le ..)
              (by
                rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ..) (abs_nonneg _))
            _ ≤ 1 + (|a| + H) := by simpa using ht t
        have hon (t : ℝ) : ‖O t‖ ≤ 1 + (|a| + H) := by
          rw [ContinuousLinearMap.opNorm_prod]
          apply max_le
          · calc
              _ ≤ ‖-τ t‖ * ‖ContinuousLinearMap.id ℝ Space‖ := norm_smul_le _ _
              _ ≤ (|a| + H) * 1 := mul_le_mul (by simpa using ht t) (ContinuousLinearMap.norm_id_le) (norm_nonneg _) (add_nonneg (abs_nonneg a) hH)
              _ ≤ 1 + (|a| + H) := by linarith [abs_nonneg a]
          · exact (ContinuousLinearMap.norm_id_le).trans (by linarith [abs_nonneg a])
        apply hp f hfc (fun t z => (hfd t z).differentiableAt)
        · convert hDc using 1
          funext q
          exact (hfd q.1 q.2).fderiv
        · intro t z
          rw [(hfd t z).fderiv]
          calc
            ‖D t z‖ ≤ ‖O t‖ * (‖fderiv ℝ (e t) (S t z)‖ * ‖S t‖) :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
            _ ≤ (1 + (|a| + H)) * ((L : ℝ) * (1 + (|a| + H))) := mul_le_mul (hon t)
              (mul_le_mul (he.2.2.2.2.1 t (S t z)) (hsn t) (norm_nonneg _) L.coe_nonneg)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
            _ ≤ C * (1 + (L : ℝ)) := by dsimp [C]; nlinarith [abs_nonneg a, sq_nonneg (1 + (|a| + H))]
        · intro t z
          calc
            ‖f t z‖ ≤ ‖O t‖ * ‖e t (S t z)‖ := (O t).le_opNorm _
            _ ≤ (1 + (|a| + H)) * (B : ℝ) := mul_le_mul (hon t) (he.2.2.2.1 t (S t z)) (norm_nonneg _) (by positivity)
            _ ≤ C * (1 + (B : ℝ)) := by dsimp [C]; nlinarith [abs_nonneg a, B.coe_nonneg, mul_nonneg (add_nonneg (abs_nonneg a) hH) B.coe_nonneg]
        · intro t z
          rfl
    have hδ : 0 ≤ δ := hτ.trans hτδ
    obtain ⟨Cδ, hCδ, hδreg⟩ := hglobal δ hδ
    obtain ⟨Cτ, hCτ, hτreg⟩ := hglobal τ hτ
    obtain ⟨Glim, heq, hslab, hc1, hDc, hDn, hK, hv⟩ :=
      hτreg d _ B L hfield.field_control
    have hseq : ∀ n, (∀ t z, ‖(G n).toFun t z‖ ≤ Cδ * (1 + (B : ℝ))) ∧
        (∀ t z, ‖fderiv ℝ ((G n).toFun t) z‖ ≤ Cδ * (1 + (L : ℝ))) := by
      intro n
      obtain ⟨Gn, heqn, _, _, _, hdn, _, hvn⟩ := hδreg d _ B L (hU.field_control n)
      have hh : (G n).toFun = Gn.toFun := by funext t z; rw [hU.field_eq, heqn]
      exact hh ▸ ⟨hvn, hdn⟩
    let A : NNReal := ⟨max Cδ Cτ * (1 + (B : ℝ)), by positivity⟩
    let K : NNReal := ⟨max Cδ Cτ * (1 + (L : ℝ)), by positivity⟩
    have hns : ∀ n t z, ‖fderiv ℝ ((G n).toFun t) z‖ ≤ (K : ℝ) := by
      intro n t z
      exact ((hseq n).2 t z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hnl : ∀ t z, ‖fderiv ℝ (Glim.toFun t) z‖ ≤ (K : ℝ) := by
      intro t z
      exact (hDn t z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hnsl : ∀ n t, LipschitzWith K ((G n).toFun t) := by
      intro n t
      apply lipschitzWith_of_nnnorm_fderiv_le ((hU.field_c1 n t).differentiable (by simp))
      intro z
      exact_mod_cast hns n t z
    have hnll : ∀ t, LipschitzWith K (Glim.toFun t) := by
      intro t
      apply lipschitzWith_of_nnnorm_fderiv_le ((hc1 t).differentiable (by simp))
      intro z
      exact_mod_cast hnl t z
    have hconv : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n →
        ∀ t ∈ Set.Icc 0 τ, ∀ z : Phase,
        ‖(G n).toFun t z - Glim.toFun t z‖ ≤ ε ∧
        ‖fderiv ℝ ((G n).toFun t) z - fderiv ℝ (Glim.toFun t) z‖ ≤ ε := by
      intro ε hε
      let Q : ℝ := (1 + (|a| + τ)) ^ 2
      have hQ : 1 ≤ Q := by dsimp [Q]; nlinarith [abs_nonneg a]
      obtain ⟨N, hN⟩ := hfield.convergence (ε / Q) (by positivity)
      refine ⟨N, ?_⟩
      intro n hn t ht z
      have hat : |a + t| ≤ |a| + τ := (abs_add_le a t).trans (by rw [abs_of_nonneg ht.1]; linarith [ht.2])
      let E₁ := electricField (absolutePull d a (U n))
      let E₂ := electricField (absolutePull d a F)
      let S : Phase →L[ℝ] Space := match d with
        | .relativistic => ContinuousLinearMap.fst ℝ Space Space
        | .nonrelativistic => ContinuousLinearMap.fst ℝ Space Space + (a + t) • ContinuousLinearMap.snd ℝ Space Space
      let O : Space →L[ℝ] Phase := match d with
        | .relativistic => (0 : Space →L[ℝ] Space).prod (ContinuousLinearMap.id ℝ Space)
        | .nonrelativistic => ((-(a + t)) • ContinuousLinearMap.id ℝ Space).prod (ContinuousLinearMap.id ℝ Space)
      have hsn : ‖S‖ ≤ 1 + (|a| + τ) := by
        cases d with
        | relativistic => exact (ContinuousLinearMap.norm_fst_le ..).trans (by linarith [abs_nonneg a])
        | nonrelativistic =>
          calc
            ‖S‖ ≤ ‖ContinuousLinearMap.fst ℝ Space Space‖ + ‖(a + t) • ContinuousLinearMap.snd ℝ Space Space‖ := norm_add_le _ _
            _ ≤ 1 + |a + t| * 1 := add_le_add (ContinuousLinearMap.norm_fst_le ..)
              (by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ..) (abs_nonneg _))
            _ ≤ 1 + (|a| + τ) := by linarith [hat]
      have hon : ‖O‖ ≤ 1 + (|a| + τ) := by
        cases d with
        | relativistic =>
          change ‖(0 : Space →L[ℝ] Space).prod (ContinuousLinearMap.id ℝ Space)‖ ≤ _
          rw [ContinuousLinearMap.opNorm_prod]
          exact max_le (by simp; positivity) (ContinuousLinearMap.norm_id_le.trans (by linarith [abs_nonneg a]))
        | nonrelativistic =>
          change ‖((-(a + t)) • ContinuousLinearMap.id ℝ Space).prod (ContinuousLinearMap.id ℝ Space)‖ ≤ _
          rw [ContinuousLinearMap.opNorm_prod]
          apply max_le
          · calc
              _ ≤ ‖-(a + t)‖ * ‖ContinuousLinearMap.id ℝ Space‖ := norm_smul_le _ _
              _ ≤ (|a| + τ) * 1 := mul_le_mul (by rw [norm_neg, Real.norm_eq_abs]; exact hat)
                ContinuousLinearMap.norm_id_le (norm_nonneg _) (add_nonneg (abs_nonneg a) hτ)
              _ ≤ 1 + (|a| + τ) := by linarith [abs_nonneg a]
          · exact ContinuousLinearMap.norm_id_le.trans (by linarith [abs_nonneg a])
      have hsub : (fun w => (G n).toFun t w - Glim.toFun t w) =
          fun w => O ((E₁ t - E₂ t) (S w)) := by
        funext w
        rw [hU.field_eq, heq]
        simp only [absoluteClampedFixedField, (hclamp δ hδ).2.2 t ⟨ht.1, ht.2.trans hτδ⟩,
          (hclamp τ hτ).2.2 t ht]
        cases d <;> simp [S, O, E₁, E₂, smul_sub]
      have hd₁ := (hU.field_control n).spatial_differentiable t ⟨ht.1, ht.2.trans hτδ⟩
      have hd₂ := hfield.field_control.spatial_differentiable t ht
      have hfd : HasFDerivAt (fun w => (G n).toFun t w - Glim.toFun t w)
          (O.comp (((fderiv ℝ (E₁ t) (S z)) - (fderiv ℝ (E₂ t) (S z))).comp S)) z := by
        rw [hsub]
        exact O.hasFDerivAt.comp z (((hd₁ (S z)).hasFDerivAt.sub (hd₂ (S z)).hasFDerivAt).comp z S.hasFDerivAt)
      have heD : fderiv ℝ ((G n).toFun t) z - fderiv ℝ (Glim.toFun t) z =
          O.comp (((fderiv ℝ (E₁ t) (S z)) - (fderiv ℝ (E₂ t) (S z))).comp S) := by
        rw [← hfd.fderiv]
        exact (fderiv_sub ((hU.field_c1 n t).differentiable (by simp) z)
          ((hc1 t).differentiable (by simp) z)).symm
      have hb := hN n hn t ht (S z)
      constructor
      · change ‖(fun w => (G n).toFun t w - Glim.toFun t w) z‖ ≤ _
        rw [hsub]
        calc
          _ ≤ ‖O‖ * ‖E₁ t (S z) - E₂ t (S z)‖ := O.le_opNorm _
          _ ≤ (1 + (|a| + τ)) * (ε / Q) := mul_le_mul hon hb.1 (norm_nonneg _) (by positivity)
          _ ≤ Q * (ε / Q) := mul_le_mul_of_nonneg_right (by dsimp [Q]; nlinarith [abs_nonneg a]) (by positivity)
          _ = ε := mul_div_cancel₀ _ (by positivity)
      · rw [heD]
        calc
          _ ≤ ‖O‖ * (‖fderiv ℝ (E₁ t) (S z) - fderiv ℝ (E₂ t) (S z)‖ * ‖S‖) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
          _ ≤ (1 + (|a| + τ)) * ((ε / Q) * (1 + (|a| + τ))) := mul_le_mul hon
            (mul_le_mul hb.2 hsn (norm_nonneg _) (by positivity))
            (by positivity) (by positivity)
          _ = ε := by field_simp [Q]; ring
    refine ⟨Glim, A, K, heq, ?_⟩
    refine {
      horizon_nonneg := hτ, sequence_value_bound := ?_, limit_value_bound := ?_,
      sequence_lipschitz := hnsl, limit_lipschitz := hnll, value_convergence := ?_,
      sequence_c1 := hU.field_c1, limit_c1 := hc1,
      sequence_derivative_continuous := hU.field_derivative_continuous,
      limit_derivative_continuous := hDc, sequence_derivative_bound := hns,
      limit_derivative_bound := hnl, derivative_convergence := ?_ }
    · intro n t z
      exact ((hseq n).1 t z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · intro t z
      exact (hv t z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hconv (ε / 2) (by positivity)
      filter_upwards [Filter.eventually_atTop.2 ⟨N, fun n hn => hn⟩] with n hn
      intro q hq
      rw [dist_comm, dist_eq_norm]
      exact ((hN n hn q.1 hq q.2).1).trans_lt (by linarith [abs_nonneg a])
    · intro S hS
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hconv (ε / 2) (by positivity)
      filter_upwards [Filter.eventually_atTop.2 ⟨N, fun n hn => hn⟩] with n hn
      intro q hq
      rw [dist_comm, dist_eq_norm]
      exact ((hN n hn q.1 hq.1 q.2).2).trans_lt (by linarith [abs_nonneg a])
  obtain ⟨Glim,A,K,hGlim,h⟩ := happrox
  have hflow_limit : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ∀ t ∈ Set.Icc 0 τ, ∀ z : Phase, ∀ r ∈ Set.Icc 0 t,
        ‖F04Flow.flow (G n) r t z-F04Flow.flow Glim r t z‖ ≤ δ := by
    intro δ hδ
    let M : ℝ := (K : ℝ)+1
    let D := (Real.exp (M*τ)-1)/M
    have hM : 0 < M := by dsimp [M]; positivity
    have hD : 0 ≤ D := div_nonneg
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hM.le h.horizon_nonneg))) hM.le
    let μ := δ/(D+1)
    have hμ : 0 < μ := div_pos hδ (by linarith [abs_nonneg a])
    have he := (Metric.tendstoUniformlyOn_iff.1 h.value_convergence) μ hμ
    filter_upwards [he] with n hn
    intro t ht z r hr
    let R (u : ℝ) := F04Flow.flow (G n) u t z-F04Flow.flow Glim u t z
    let E (u : ℝ) := (G n).toFun u (F04Flow.flow (G n) u t z)-Glim.toFun u (F04Flow.flow Glim u t z)
    have hd (u : ℝ) : HasDerivAt R (E u) u :=
      ((F04Flow.flow_trajectory (G n) t z).2 u).sub ((F04Flow.flow_trajectory Glim t z).2 u)
    have hzero : R t = 0 := by simp [R,F04Flow.flow_initial]
    have hcont : Continuous R := continuous_iff_continuousAt.mpr (fun u => (hd u).continuousAt)
    have hforce (u : ℝ) (hu : u ∈ Set.Icc 0 t) : ‖E u‖ ≤ M*‖R u‖+μ := by
      have huH : u ∈ Set.Icc 0 τ := ⟨hu.1,hu.2.trans ht.2⟩
      have herr : ‖(G n).toFun u (F04Flow.flow Glim u t z)-Glim.toFun u (F04Flow.flow Glim u t z)‖ ≤ μ := by
        simpa only [dist_eq_norm,norm_sub_rev] using (hn (u,F04Flow.flow Glim u t z) huH).le
      have hl := (h.sequence_lipschitz n u).norm_sub_le
        (F04Flow.flow (G n) u t z) (F04Flow.flow Glim u t z)
      have hb := norm_sub_le_norm_sub_add_norm_sub
        ((G n).toFun u (F04Flow.flow (G n) u t z))
        ((G n).toFun u (F04Flow.flow Glim u t z)) (Glim.toFun u (F04Flow.flow Glim u t z))
      change ‖E u‖ ≤ _ at hb
      dsimp [R,E,M] at *
      nlinarith [norm_nonneg (F04Flow.flow (G n) u t z-F04Flow.flow Glim u t z)]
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
    have hh : t-r ≤ τ := by linarith [ht.2,hr.1]
    calc
      ‖F04Flow.flow (G n) r t z-F04Flow.flow Glim r t z‖ ≤ gronwallBound 0 M μ (t-r) := by
        simpa only [R,sub_neg_eq_add,neg_add_eq_sub] using hg
      _ ≤ gronwallBound 0 M μ τ := (gronwallBound_mono (δ := 0) (K := M) (ε := μ)
        (by norm_num) hμ.le hM.le) hh
      _ = μ*D := by rw [gronwallBound_of_K_ne_0 hM.ne']; dsimp [D]; ring
      _ ≤ δ := by
        have he : μ*(D+1)=δ := by dsimp [μ]; field_simp
        nlinarith [abs_nonneg a]
  have hv (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (z : Phase) :
      Tendsto (fun n => F04Flow.flow (G n) 0 t z) atTop (𝓝 (F04Flow.flow Glim 0 t z)) := by
    apply Metric.tendsto_atTop.mpr
    intro e he
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hflow_limit (e/2) (by positivity))
    exact ⟨N,fun n hn => by rw [dist_eq_norm]; exact (hN n hn t ht z 0 ⟨le_rfl,ht.1⟩).trans_lt (by linarith [abs_nonneg a])⟩
  have hd := backward_label_derivative_tendsto_uniformly τ G Glim A K h
  have hdd (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (z : Phase) :
      Tendsto (fun n => fderiv ℝ (fun y => F04Flow.flow (G n) 0 t y) z) atTop
        (𝓝 (fderiv ℝ (fun y => F04Flow.flow Glim 0 t y) z)) := by
    exact (hd.2.2 {z} (isCompact_singleton)).tendsto_at (x := (t,z)) ⟨ht,Set.mem_singleton z⟩
  have hδ : 0 ≤ δ := hτ.trans hτδ
  have hzero : U 0 0 = f₀ := funext (fun z => hU.zeroth 0 z)
  have hf₀ : ContDiff ℝ 1 f₀ := by
    rw [← hzero]
    exact (hU.control 0).c1 0 ⟨le_rfl,hδ⟩
  have hb := F04BackwardFlow.contDiff_backward_label Glim
    (fun t => (h.limit_c1 t).differentiable (by norm_num))
    h.limit_derivative_continuous K h.limit_derivative_bound
  let V := prescribedTransport Glim f₀
  have hreg : ContDiff ℝ 1 (fun q : ℝ × Phase => V q.1 q.2) := hf₀.comp hb
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (z : Phase) :
      Tendsto (fun n => U n t z) atTop (𝓝 (F t z)) := by
    apply Metric.tendsto_atTop.mpr
    intro e he
    obtain ⟨N,hN⟩ := hlim (e/(2*(|F05WeightLogDisplacement.phaseWeight W z|+1))) (by positivity)
    refine ⟨N,fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hh := (hN n hn).2 t ht z
    have hdv : e/(2*(|F05WeightLogDisplacement.phaseWeight W z|+1))*
        |F05WeightLogDisplacement.phaseWeight W z| < e := by
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ (by positivity : 0 < 2*(|F05WeightLogDisplacement.phaseWeight W z|+1))).2
      nlinarith [abs_nonneg (F05WeightLogDisplacement.phaseWeight W z)]
    exact (hh.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))).trans_lt hdv
  have heq (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (z : Phase) : F t z = V t z := by
    have h1 := (hpoint t ht z).comp (tendsto_add_atTop_nat 1)
    have h2 := hf₀.continuous.continuousAt.tendsto.comp (hv t ht z)
    apply tendsto_nhds_unique h1
    simpa only [Function.comp_def,hU.successor,prescribedTransport,V] using h2
  have hslice (t : ℝ) (ht : t ∈ Set.Icc 0 τ) : F t = V t := funext (heq t ht)
  have hFd (t : ℝ) (ht : t ∈ Set.Icc 0 τ) : ContDiff ℝ 1 (F t) := by
    rw [hslice t ht]
    exact hreg.comp (contDiff_const.prodMk contDiff_id)
  have hdfn (n : ℕ) (t : ℝ) (z : Phase) :
      fderiv ℝ (U (n+1) t) z = (fderiv ℝ f₀ (F04Flow.flow (G n) 0 t z)).comp
        (fderiv ℝ (fun y => F04Flow.flow (G n) 0 t y) z) := by
    have hh := ((hf₀.differentiable (by norm_num) _).hasFDerivAt.comp z (hd.1 n t z)).fderiv
    have he : U (n+1) t = fun z => f₀ (F04Flow.flow (G n) 0 t z) := funext (hU.successor n t)
    rw [he];exact hh
  have hdfl (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (z : Phase) :
      fderiv ℝ (F t) z = (fderiv ℝ f₀ (F04Flow.flow Glim 0 t z)).comp
        (fderiv ℝ (fun y => F04Flow.flow Glim 0 t y) z) := by
    rw [hslice t ht]
    exact ((hf₀.differentiable (by norm_num) _).hasFDerivAt.comp z (hd.2.1 t z)).fderiv
  have hdft (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (z : Phase) :
      Tendsto (fun n => fderiv ℝ (U (n+1) t) z) atTop (𝓝 (fderiv ℝ (F t) z)) := by
    simp only [hdfn,hdfl t ht z]
    have hh : Continuous (fun q : (Phase →L[ℝ] ℝ) × (Phase →L[ℝ] Phase) => q.1.comp q.2) :=
      continuous_fst.clm_comp continuous_snd
    simpa only [Function.comp_def] using hh.continuousAt.tendsto.comp
      (((contDiff_one_iff_fderiv.mp hf₀).2.continuousAt.tendsto.comp (hv t ht z)).prodMk_nhds (hdd t ht z))
  have hbound (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (z : Phase) :
      |F t z|+‖fderiv ℝ (F t) z‖ ≤ M*F05WeightLogDisplacement.phaseWeight W z := by
    have hl := ((hpoint t ht z).comp (tendsto_add_atTop_nat 1)).abs.add (hdft t ht z).norm
    exact le_of_tendsto hl (Filter.Eventually.of_forall (fun n =>
      (hU.control (n+1)).bound t ⟨ht.1,ht.2.trans hτδ⟩ z))
  have hdiffV : Continuous (fun q : ℝ × Phase => fderiv ℝ (V q.1) q.2) := by
    have hc := (contDiff_one_iff_fderiv.mp hreg).2
    have he (q : ℝ × Phase) : fderiv ℝ (V q.1) q.2 =
        (fderiv ℝ (fun q : ℝ × Phase => V q.1 q.2) q).comp (ContinuousLinearMap.inr ℝ ℝ Phase) := by
      convert ((hreg.differentiable (by norm_num) q).hasFDerivAt.comp q.2
        ((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) q.2))).fderiv using 1 <;> rfl
    simp_rw [he]
    exact hc.clm_comp continuous_const
  have hcontF : ContinuousOn (fun q : ℝ × Phase => F q.1 q.2) (phaseSlab τ) := hc
  have hdcontF : ContinuousOn (fun q : ℝ × Phase => fderiv ℝ (F q.1) q.2) (phaseSlab τ) := by
    apply hdiffV.continuousOn.congr
    intro q hq
    dsimp only
    rw [hslice q.1 hq]
  refine ⟨Glim,hGlim,heq,hreg,?_,?_,?_,?_,?_⟩
  · apply hreg.contDiffOn.congr
    intro q hq
    exact heq q.1 hq q.2
  · exact ⟨(hU.control 0).mass_nonneg,hFd,hcontF,hdcontF,hbound⟩
  · exact ⟨(hU.control 0).mass_nonneg,hbound⟩
  · intro t ht z
    exact ge_of_tendsto (hpoint t ht z) (Filter.Eventually.of_forall (fun n => hU.nonneg n t ⟨ht.1,ht.2.trans hτδ⟩ z))
  · intro z
    exact tendsto_nhds_unique (hpoint 0 ⟨le_rfl,hτ⟩ z)
      (by simpa only [hU.initial] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => f₀ z) atTop (𝓝 (f₀ z))))

end HFM.F06

end reviewed_replay_8

section reviewed_replay_9
-- REVIEWED MODULE HFM.F06AbsolutePhysicalSolutionData

open HFM.Evolution.LocalConstruction

namespace HFM.F06
/-- Actual absolute-time physical solution from elapsed fixed-coordinate V. -/
def absolutePhysicalSolution (d : Dynamics) (a : ℝ) (V : Distribution) : Distribution :=
  fun t z => absolutePull d a V (t-a) z
/-- Actual physical initial datum at absolute origin a. -/
def absoluteInitialDatum (d : Dynamics) (a : ℝ) (f₀ : Phase → ℝ) : Phase → ℝ :=
  absolutePull d a (fun _ z => f₀ z) 0
end HFM.F06

end reviewed_replay_9

section reviewed_replay_10
-- REVIEWED MODULE F06AbsoluteClassicalAssembly

open HFM.Evolution.LocalConstruction
open MeasureTheory Filter
namespace HFM.F06
open HFM.F05 F05WeightLogDisplacement

theorem absolute_local_classical_of_selfconsistent_prescribed_transport
    (W : Weights) (d : Dynamics) (H τ M : ℝ) (B L : NNReal)
    (hH : 0 ≤ H) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Set.Icc 0 H,
      ∀ (f₀ : Phase → ℝ), ContDiff ℝ 1 f₀ → (∀ z : Phase, 0 ≤ f₀ z) →
      ∀ (F : Distribution) (Glim : F04Flow.GlobalField Phase),
      (∀ (s : ℝ) (z : Phase), Glim.toFun s z =
        absoluteClampedFixedField d a (electricField (absolutePull d a F)) τ s z) →
      (∀ s ∈ Set.Icc 0 τ, ∀ z : Phase, F s z = prescribedTransport Glim f₀ s z) →
      ContDiff ℝ 1 (fun q : ℝ × Phase => prescribedTransport Glim f₀ q.1 q.2) →
      Bound1 W τ F M →
      F04PhaseClamp.PrescribedSlab τ (electricField (absolutePull d a F)) B L →
      (∀ s ∈ Set.Icc 0 τ, ∀ x : Space,
        Integrable (fun p : Space => absolutePull d a F s (x,p)) ∧
        Integrable (fun y : Space => density (absolutePull d a F) s y • coulomb (x-y))) →
      (ShiftedClassical W d (absoluteInitialDatum d a f₀) a (a+τ)
        (absolutePhysicalSolution d a (prescribedTransport Glim f₀)) ∧
       ∀ t ∈ shiftedTimes a (a+τ), ∀ z : Phase,
         firstOrderSize (absolutePhysicalSolution d a (prescribedTransport Glim f₀) t) z ≤
           C * transportedWeight W d t z) := by
  have hclamp_properties (S : ℝ) (hS : 0 ≤ S) :
      Continuous (F04PhaseClamp.clampTime S) ∧
      (∀ t : ℝ, F04PhaseClamp.clampTime S t ∈ Set.Icc 0 S) ∧
      (∀ t ∈ Set.Icc 0 S, F04PhaseClamp.clampTime S t = t) := by
    refine ⟨(continuous_id.max continuous_const).min continuous_const, ?_, ?_⟩
    · intro t
      exact ⟨le_min (le_max_right t 0) hS, min_le_right _ _⟩
    · intro t ht
      simp only [F04PhaseClamp.clampTime, max_eq_left ht.1, min_eq_left ht.2]
  have hweighted (W : Weights) (H : ℝ) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : Dynamics) (F : Distribution) (M : ℝ), 0 ≤ M →
      (∀ t ∈ Set.Icc 0 H, ContDiff ℝ 1 (F t)) →
      (∀ t ∈ Set.Icc 0 H, ∀ z : Phase,
        |F t z| + ‖fderiv ℝ (F t) z‖ ≤ M * phaseWeight W z) →
      ∀ t ∈ Set.Icc 0 H,
        ContDiff ℝ 1 (physicalPull d F t) ∧ ∀ z : Phase,
          firstOrderSize (physicalPull d F t) z ≤
            C * M * transportedWeight W d t z := by
    obtain ⟨A,hA,hsize⟩ := firstOrderSize_operator_equivalent
    obtain ⟨K,hK,hw⟩ := phaseWeight_displacement W
    have he : 0 < Real.exp (K * H) := Real.exp_pos _
    have hL : 0 < 1 + H := by linarith
    refine ⟨A * (1 + H) * Real.exp (K * H), mul_pos (mul_pos hA hL) he, ?_⟩
    intro d F M hM hc hb t ht
    let S : Phase →L[ℝ] Phase := match d with
      | .relativistic => ContinuousLinearMap.id ℝ Phase
      | .nonrelativistic =>
        ((ContinuousLinearMap.fst ℝ Space Space) - t • ContinuousLinearMap.snd ℝ Space Space).prod
          (ContinuousLinearMap.snd ℝ Space Space)
    have hS : ‖S‖ ≤ 1 + H := by
      apply ContinuousLinearMap.opNorm_le_bound S (by positivity)
      intro z
      cases d with
      | relativistic => simp only [S, ContinuousLinearMap.id_apply]; nlinarith [norm_nonneg z]
      | nonrelativistic =>
        change ‖(z.1 - t • z.2, z.2)‖ ≤ (1 + H) * ‖z‖
        rw [Prod.norm_def, max_le_iff]
        have h1 := norm_fst_le z
        have h2 := norm_snd_le z
        have hn := norm_sub_le z.1 (t • z.2)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at hn
        constructor <;> nlinarith [norm_nonneg z.2, norm_nonneg z, ht.1, ht.2]
    have hpull : physicalPull d F t = (F t) ∘ S := by cases d <;> rfl
    have hc' : ContDiff ℝ 1 (physicalPull d F t) := by
      rw [hpull]; exact (hc t ht).comp S.contDiff
    refine ⟨hc', ?_⟩
    intro z
    have hd := ((hc t ht).differentiable (by norm_num) (S z)).hasFDerivAt.comp z S.hasFDerivAt
    have hf : fderiv ℝ (physicalPull d F t) z = (fderiv ℝ (F t) (S z)).comp S := by
      rw [hpull]; exact hd.fderiv
    have hnorm : |physicalPull d F t z| + ‖fderiv ℝ (physicalPull d F t) z‖ ≤
        (1 + H) * (|F t (S z)| + ‖fderiv ℝ (F t) (S z)‖) := by
      rw [hf, hpull, Function.comp_apply]
      have hh := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ (F t) (S z)) S
      have hh' := mul_le_mul_of_nonneg_left hS (norm_nonneg (fderiv ℝ (F t) (S z)))
      nlinarith [abs_nonneg (F t (S z))]
    have hweight : phaseWeight W (S z) ≤ Real.exp (K * H) * transportedWeight W d t z := by
      let q : Phase := (z.1 - t • velocity d z.2, z.2)
      have hq : phaseWeight W q = transportedWeight W d t z := rfl
      have hdist : ‖S z - q‖ ≤ H := by
        cases d with
        | relativistic =>
          have heq : S z - q = (t • velocity .relativistic z.2, 0) := by
            simp only [S, ContinuousLinearMap.id_apply, q, Prod.sub_def]; ext <;> simp
          rw [heq, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), norm_smul,
            Real.norm_eq_abs, abs_of_nonneg ht.1]
          have hv := F04Velocity.norm_velocity_relativistic_le_one z.2
          nlinarith [ht.1, ht.2]
        | nonrelativistic =>
          have heq : S z = q := rfl
          rw [heq, sub_self, norm_zero]; exact hH
      have hh := hw q (S z)
      have hex := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdist hK)
      have hp := (phaseWeight_positive_contDiff W).2 q
      exact hh.trans (by rw [← hq]; exact mul_le_mul_of_nonneg_right hex hp.le)
    have hh := (hsize _ hc' z).1
    have hbase := hb t ht (S z)
    have hbound := hnorm.trans (mul_le_mul_of_nonneg_left hbase hL.le)
    have hwM := mul_le_mul_of_nonneg_left hweight hM
    calc
      firstOrderSize (physicalPull d F t) z ≤ A * ((1 + H) * (M * phaseWeight W (S z))) :=
        hh.trans (mul_le_mul_of_nonneg_left hbound hA.le)
      _ ≤ A * ((1 + H) * (M * (Real.exp (K * H) * transportedWeight W d t z))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwM hL.le) hA.le
      _ = _ := by ring
  obtain ⟨K,hK,hweight⟩ := hweighted W (H+1) (by linarith)
  refine ⟨K * max 0 M, mul_nonneg hK.le (le_max_left _ _), ?_⟩
  intro a ha f₀ hf₀ hf₀_nonneg F Glim hG hFV hV_c1 hbound hfield hconvergence
  let V := prescribedTransport Glim f₀
  let E := electricField (absolutePull d a F)
  let P := absolutePhysicalSolution d a V
  have hc : ContDiff ℝ 1 (fun q : ℝ × Phase => V q.1 q.2) := hV_c1
  have hfixed (s : ℝ) (hs : s ∈ Set.Icc 0 τ) (z : Phase) :
      Glim.toFun s z = match d with
        | .relativistic => (velocity .relativistic z.2, E s z.1)
        | .nonrelativistic => (-(a+s) • E s (z.1+(a+s) • z.2), E s (z.1+(a+s) • z.2)) := by
    rw [hG]
    simp only [absoluteClampedFixedField,(hclamp_properties τ hτ.le).2.2 s hs]
    rfl
  have hshift (r : ℝ) : a+(r-a)=r := by ring
  have htime (t : ℝ) (z : Phase) : HasDerivAt (fun r => V r z)
      (-(fderiv ℝ (V t) z) (Glim.toFun t z)) t := by
    let A := fderiv ℝ (fun q : ℝ × Phase => V q.1 q.2) (t,z)
    have hA : HasFDerivAt (fun q : ℝ × Phase => V q.1 q.2) A (t,z) :=
      (hc.differentiable (by norm_num) (t,z)).hasFDerivAt
    have hs := hA.comp z ((hasFDerivAt_const (𝕜 := ℝ) t z).prodMk (hasFDerivAt_id z))
    have hsapp (v : Phase) : fderiv ℝ (V t) z v = A (0,v) := by
      rw [show V t = (fun q : ℝ × Phase => V q.1 q.2) ∘ Prod.mk t from rfl,hs.fderiv]
      rfl
    have hts := hA.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
    have hAA : HasFDerivAt (fun q : ℝ × Phase => V q.1 q.2) A
        (t,F04Flow.flow Glim t t z) := by simpa only [F04Flow.flow_initial] using hA
    have htraj := hAA.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk ((F04Flow.flow_trajectory Glim t z).2 t))
    rw [F04Flow.flow_initial] at htraj
    have he : (fun r => V r (F04Flow.flow Glim r t z)) = fun _ => V t z := by
      funext r
      simp only [V,prescribedTransport,F04Flow.flow_evolution]
    change HasDerivAt (fun r => V r (F04Flow.flow Glim r t z)) (A (1,Glim.toFun t z)) t at htraj
    rw [he] at htraj
    have hz : A (1,Glim.toFun t z) = 0 := htraj.unique (hasDerivAt_const t (V t z))
    have hsum : A (1,Glim.toFun t z) = A (1,0)+A (0,Glim.toFun t z) := by rw [←map_add];simp
    rw [hsum] at hz
    rw [hsapp]
    have hh : A (1,0) = -A (0,Glim.toFun t z) := by linarith
    rw [← hh]
    exact hts
  have hpde (t : ℝ) (ht : t-a ∈ Set.Icc 0 τ) (x p : Space) :
      HasDerivAt (fun r : ℝ => P r (x,p))
        (-(fderiv ℝ (P t) (x,p)) (velocity d p, E (t-a) x)) t := by
    cases d with
    | relativistic =>
      have hh := (htime (t-a) (x,p)).comp t ((hasDerivAt_id t).sub_const a)
      change HasDerivAt (fun r => V (r-a) (x,p))
        (-(fderiv ℝ (V (t-a)) (x,p)) (velocity .relativistic p,E (t-a) x)) t
      simpa only [Function.comp_def,id_eq,hfixed (t-a) ht,mul_one] using hh
    | nonrelativistic =>
      let z : Phase := (x-t • p,p)
      let A := fderiv ℝ (fun q : ℝ × Phase => V q.1 q.2) (t-a,z)
      have hA : HasFDerivAt (fun q : ℝ × Phase => V q.1 q.2) A (t-a,z) :=
        (hc.differentiable (by norm_num)).differentiableAt.hasFDerivAt
      have hs := hA.comp z ((hasFDerivAt_const (t-a) z).prodMk (hasFDerivAt_id z))
      have hsapp (v : Phase) : fderiv ℝ (V (t-a)) z v = A (0,v) := by
        change (fderiv ℝ ((fun q : ℝ × Phase => V q.1 q.2) ∘ Prod.mk (t-a)) z) v = _
        rw [hs.fderiv]
        rfl
      have hts := hA.comp_hasDerivAt (t-a)
        ((hasDerivAt_id (t-a)).prodMk (hasDerivAt_const (t-a) z))
      have hzero : A (1,0) = -A (0,(-t • E (t-a) x,E (t-a) x)) := by
        have hh := hts.unique (htime (t-a) z)
        change A (1,0) = -(fderiv ℝ (V (t-a)) z) (Glim.toFun (t-a) z) at hh
        rw [hsapp,hfixed (t-a) ht] at hh
        simpa [z] using hh
      have hpath : HasDerivAt (fun r : ℝ => (r-a,(x-r • p,p))) (1,(-p,0)) t := by
        simpa using ((hasDerivAt_id t).sub_const a).prodMk
          (((hasDerivAt_const t x).sub ((hasDerivAt_id t).smul_const p)).prodMk
            (hasDerivAt_const t p))
      have htp := hA.comp_hasDerivAt t hpath
      have hsp := hA.comp (x,p) ((hasFDerivAt_const (t-a) (x,p)).prodMk
        (((hasFDerivAt_fst (𝕜 := ℝ) (p := (x,p))).sub
          ((hasFDerivAt_snd (𝕜 := ℝ) (p := (x,p))).const_smul t)).prodMk
            (hasFDerivAt_snd (𝕜 := ℝ) (p := (x,p)))))
      change HasFDerivAt (fun y : Phase => V (t-a) (y.1-t • y.2,y.2)) _ (x,p) at hsp
      have hspapp : fderiv ℝ (P t) (x,p) (p,E (t-a) x) =
          A (0,(p-t • E (t-a) x,E (t-a) x)) := by
        rw [show P t = (fun y : Phase => V (t-a) (y.1-t • y.2,y.2)) by
          funext y; simp [P,absolutePhysicalSolution,absolutePull,hshift],hsp.fderiv]
        rfl
      have hvec : ((1:ℝ),(-p,0)) + (0,(p-t • E (t-a) x,E (t-a) x)) =
          (1,0) + (0,(-t • E (t-a) x,E (t-a) x)) := by
        ext <;> simp
        all_goals module
      have hsum := congrArg A hvec
      simp only [map_add] at hsum
      rw [hzero] at hsum
      have hval : A (1,(-p,0)) = -A (0,(p-t • E (t-a) x,E (t-a) x)) := by linarith
      change HasDerivAt (fun r => absolutePull .nonrelativistic a V (r-a) (x,p))
        (-(fderiv ℝ (P t) (x,p)) (p,E (t-a) x)) t
      simp only [absolutePull,hshift]
      rw [hspapp]
      rw [hval] at htp
      exact htp
  have hphysc : ContDiff ℝ 1 (fun q : ℝ × Phase => P q.1 q.2) := by
    cases d with
    | relativistic => exact hc.comp ((contDiff_fst.sub (contDiff_const (c := a))).prodMk contDiff_snd)
    | nonrelativistic =>
      convert hc.comp ((contDiff_fst.sub (contDiff_const (c := a))).prodMk
        ((contDiff_snd.fst.sub (contDiff_fst.smul contDiff_snd.snd)).prodMk contDiff_snd.snd)) using 1
      funext q
      simp [P,absolutePhysicalSolution,absolutePull,hshift]
  have hslice (s : ℝ) (hs : s ∈ Set.Icc 0 τ) : F s = V s := funext (hFV s hs)
  have hphys (t : ℝ) (ht : t-a ∈ Set.Icc 0 τ) : P t = absolutePull d a F (t-a) := by
    funext z
    cases d <;> simp only [P,absolutePhysicalSolution,absolutePull,hslice (t-a) ht]
  have hE (t : ℝ) (ht : t-a ∈ Set.Icc 0 τ) : electricField P t = E (t-a) := by
    funext x
    simp only [E,electricField,density,hphys t ht]
  have habs (t : ℝ) (ht : t ∈ shiftedTimes a (a+τ)) : t-a ∈ Set.Icc 0 τ := by
    exact ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩
  have hnorm (s : ℝ) (hs : s ∈ Set.Icc 0 τ) (z : Phase) :
      |V s z|+‖fderiv ℝ (V s) z‖ ≤ M*phaseWeight W z := by
    rw [← hslice s hs]
    exact hbound.2 s hs z
  let U (b : ℝ) (z : Phase) := V (F04PhaseClamp.clampTime τ (b-a)) z
  have hclamp (b : ℝ) : F04PhaseClamp.clampTime τ (b-a) ∈ Set.Icc 0 τ :=
    (hclamp_properties τ hτ.le).2.1 (b-a)
  have hUc (b : ℝ) (_hb : b ∈ Set.Icc 0 (H+1)) : ContDiff ℝ 1 (U b) :=
    hc.comp (contDiff_const.prodMk contDiff_id)
  have hUnorm (b : ℝ) (_hb : b ∈ Set.Icc 0 (H+1)) (z : Phase) :
      |U b z|+‖fderiv ℝ (U b) z‖ ≤ M*phaseWeight W z := hnorm _ (hclamp b) z
  have hPU (t : ℝ) (ht : t-a ∈ Set.Icc 0 τ) : physicalPull d U t = P t := by
    funext z
    cases d <;> simp [physicalPull,U,P,absolutePhysicalSolution,absolutePull,
      (hclamp_properties τ hτ.le).2.2 (t-a) ht,hshift]
  have hw (t : ℝ) (ht : t ∈ shiftedTimes a (a+τ)) (z : Phase) :
      firstOrderSize (P t) z ≤ K * max 0 M * transportedWeight W d t z := by
    have htt : t ∈ Set.Icc 0 (H+1) := ⟨ha.1.trans ht.1,by linarith [ha.2,ht.2]⟩
    have hh := (hweight d U M hbound.1 hUc hUnorm t htt).2 z
    rw [hPU t (habs t ht)] at hh
    simpa only [max_eq_right hbound.1] using hh
  refine ⟨?_,hw⟩
  refine ⟨ha.1,by linarith,hphysc.contDiffOn,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht z
    cases d <;> exact hf₀_nonneg _
  · intro z
    cases d <;> simp [absolutePhysicalSolution,absoluteInitialDatum,absolutePull,prescribedTransport,F04Flow.flow_initial]
  · intro t ht x
    change Integrable (fun p : Space => P t (x,p))
    rw [hphys t (habs t ht)]
    exact (hconvergence (t-a) (habs t ht) x).1
  · intro t ht x
    change Integrable (fun y : Space => density P t y • coulomb (x-y))
    simp only [density,hphys t (habs t ht)]
    exact (hconvergence (t-a) (habs t ht) x).2
  · intro t ht
    rw [hE t (habs t ht)]
    exact hfield.spatial_differentiable (t-a) (habs t ht)
  · intro t ht x p
    rw [(hpde t (habs t ht) x p).hasDerivWithinAt.derivWithin
      ((uniqueDiffWithinAt_Ici t).mono (Set.Ici_subset_Ici.mpr ht.1)),hE t (habs t ht)]
    exact neg_add_cancel _
  · intro S hS
    exact ⟨K*max 0 M,mul_nonneg hK.le (le_max_left _ _),fun t ht z =>
      hw t ⟨ht.1,ht.2.trans_lt hS.2⟩ z⟩
  · intro S hS
    have hh : ContinuousOn (fun q : ℝ × Space => E (q.1-a) q.2) (shiftedSpaceSlab a S) :=
      hfield.continuous.comp
      ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousOn
      (fun q hq => show q.1-a ∈ Set.Icc 0 τ from ⟨by linarith [hq.1],by linarith [hq.2,hS.2]⟩)
    apply hh.congr
    intro q hq
    exact congrFun (hE q.1 ⟨by linarith [hq.1],by linarith [hq.2,hS.2]⟩) q.2
  · intro S hS
    have hh : ContinuousOn (fun q : ℝ × Space => fderiv ℝ (E (q.1-a)) q.2) (shiftedSpaceSlab a S) :=
      hfield.derivative_continuous.comp
      ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousOn
      (fun q hq => show q.1-a ∈ Set.Icc 0 τ from ⟨by linarith [hq.1],by linarith [hq.2,hS.2]⟩)
    apply hh.congr
    intro q hq
    dsimp [spatialFieldDerivative]
    rw [hE q.1 ⟨by linarith [hq.1],by linarith [hq.2,hS.2]⟩]
  · intro S hS
    refine ⟨max (B:ℝ) (L:ℝ),fun t ht x => ?_⟩
    have ht' : t-a ∈ Set.Icc 0 τ := ⟨by linarith [ht.1],by linarith [ht.2,hS.2]⟩
    dsimp [spatialFieldDerivative]
    rw [hE t ht']
    exact ⟨(hfield.field_bound (t-a) ht' x).trans (le_max_left _ _),
      (hfield.derivative_bound (t-a) ht' x).trans (le_max_right _ _)⟩

end HFM.F06

end reviewed_replay_10

section reviewed_replay_11
-- REVIEWED MODULE HFM.F06NormalizationData

open HFM.Evolution.LocalConstruction

namespace HFM.F06
/-- Actual absolute-time nonrelativistic shear on the maximum-norm phase product. -/
def nonrelativisticShear (t : ℝ) (z : Phase) : Phase :=
  (z.1 + t • z.2, z.2)
end HFM.F06

end reviewed_replay_11

section reviewed_replay_12
-- REVIEWED MODULE F06NRShearFirstOrder

open HFM.Evolution.LocalConstruction

namespace HFM.F06

theorem nonrelativisticShear_firstOrderSize (H : ℝ) (hH : 0 ≤ H) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t ∈ Set.Icc 0 H, ∀ (g : Phase → ℝ),
      Differentiable ℝ g → ∀ z : Phase,
      firstOrderSize (fun q => g (nonrelativisticShear t q)) z ≤
        K * firstOrderSize g (nonrelativisticShear t z) ∧
      firstOrderSize (fun q => g (nonrelativisticShear (-t) q)) z ≤
        K * firstOrderSize g (nonrelativisticShear (-t) z) := by
  have hbound (s : ℝ) (hs : |s| ≤ H) (g : Phase → ℝ)
      (hg : Differentiable ℝ g) (z : Phase) :
      firstOrderSize (fun q => g (nonrelativisticShear s q)) z ≤
        (H + 1) * firstOrderSize g (nonrelativisticShear s z) := by
    let S : Phase →L[ℝ] Phase :=
      ((ContinuousLinearMap.fst ℝ Space Space) +
        s • ContinuousLinearMap.snd ℝ Space Space).prod
          (ContinuousLinearMap.snd ℝ Space Space)
    have hS : HasFDerivAt (nonrelativisticShear s) S z := by
      exact ((hasFDerivAt_fst.add (hasFDerivAt_snd.const_smul s)).prodMk
        hasFDerivAt_snd)
    have hd : fderiv ℝ (fun q => g (nonrelativisticShear s q)) z =
        (fderiv ℝ g (nonrelativisticShear s z)).comp S :=
      ((hg (nonrelativisticShear s z)).hasFDerivAt.comp z hS).fderiv
    have hx (i : Fin 3) :
        fderiv ℝ (fun q => g (nonrelativisticShear s q)) z (basis i, 0) =
          fderiv ℝ g (nonrelativisticShear s z) (basis i, 0) := by
      rw [hd]
      simp [S]
    have hp (i : Fin 3) :
        fderiv ℝ (fun q => g (nonrelativisticShear s q)) z (0, basis i) =
          s * fderiv ℝ g (nonrelativisticShear s z) (basis i, 0) +
          fderiv ℝ g (nonrelativisticShear s z) (0, basis i) := by
      rw [hd]
      have hev : S (0, basis i) = (s • basis i, basis i) := by simp [S]
      rw [ContinuousLinearMap.comp_apply, hev]
      have he : (s • basis i, basis i) = s • (basis i, (0 : Space)) + (0, basis i) := by simp
      rw [he, map_add, map_smul]
      rfl
    have hsum : (∑ i : Fin 3,
        |fderiv ℝ (fun q => g (nonrelativisticShear s q)) z (0, basis i)|) ≤
        H * (∑ i : Fin 3, |fderiv ℝ g (nonrelativisticShear s z) (basis i, 0)|) +
        ∑ i : Fin 3, |fderiv ℝ g (nonrelativisticShear s z) (0, basis i)| := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [hp]
      calc
        _ ≤ |s * fderiv ℝ g (nonrelativisticShear s z) (basis i, 0)| +
          |fderiv ℝ g (nonrelativisticShear s z) (0, basis i)| := abs_add_le _ _
        _ ≤ _ := by rw [abs_mul]; gcongr
    simp only [firstOrderSize, hx]
    have ha := abs_nonneg (g (nonrelativisticShear s z))
    have hb : 0 ≤ ∑ i : Fin 3, |fderiv ℝ g (nonrelativisticShear s z) (0, basis i)| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    nlinarith
  refine ⟨H + 1, by linarith, ?_⟩
  intro t ht g hg z
  have htH : |t| ≤ H := by rw [abs_of_nonneg ht.1]; exact ht.2
  exact ⟨hbound t htH g hg z, hbound (-t) (by simpa only [abs_neg] using htH) g hg z⟩

end HFM.F06

end reviewed_replay_12

section reviewed_replay_13
-- REVIEWED MODULE F05ArbitraryLocalUniqueCompact

open HFM.Evolution.LocalConstruction

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
open HFM.F05 HFM.F05WeightLogDisplacement
namespace HFM.Evolution

/-- Arbitrary competing classical solutions agree on every common compact slab.
All finite bounds must be extracted from LocalClassical, not assumed uniform up
to either maximal endpoint. -/
theorem arbitrary_local_unique_on_compact (W : Weights) (d : Dynamics)
    (f₀ : Phase → ℝ) (T S : ℝ) (f g : Distribution)
    (hf : LocalClassical W d f₀ T f) (hg : LocalClassical W d f₀ S g)
    (R : ℝ) (hR : R ∈ times (min T S)) :
    ∀ t ∈ Set.Icc 0 R, ∀ z : Phase, g t z = f t z := by
  have hR0 : 0 ≤ R := hR.1
  have hRT : R < T := hR.2.trans_le (min_le_left _ _)
  have hRS : R < S := hR.2.trans_le (min_le_right _ _)
  have htT (r : ℝ) (hr : r ∈ Set.Icc 0 R) : r ∈ times T := ⟨hr.1,hr.2.trans_lt hRT⟩
  have htS (r : ℝ) (hr : r ∈ Set.Icc 0 R) : r ∈ times S := ⟨hr.1,hr.2.trans_lt hRS⟩
  let U : Distribution := fun t z => match d with
    | .relativistic => f t z
    | .nonrelativistic => f t (z.1+t • z.2,z.2)
  let V : Distribution := fun t z => match d with
    | .relativistic => g t z
    | .nonrelativistic => g t (z.1+t • z.2,z.2)
  have hPU : physicalPull d U = f := by cases d <;> funext t z <;> simp [U,physicalPull]
  have hPV : physicalPull d V = g := by cases d <;> funext t z <;> simp [V,physicalPull]
  have hslice (Q : ℝ) (u : Distribution) (hu : LocalClassical W d f₀ Q u)
      (r : ℝ) (hr : r ∈ times Q) : ContDiff ℝ 1 (u r) :=
    hu.c1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => hr)
  obtain ⟨mf,hmf,hfb⟩ := hf.weighted R ⟨hR0,hRT⟩
  obtain ⟨mg,hmg,hgb⟩ := hg.weighted R ⟨hR0,hRS⟩
  obtain ⟨cf,hcf,hconvert⟩ := physical_to_fixed_operator_control W R hR0
  have hUr := hconvert d U mf hmf (by rw [hPU]; exact fun r hr => hslice T f hf r (htT r hr))
    (by rw [hPU]; exact hfb)
  have hVr := hconvert d V mg hmg (by rw [hPV]; exact fun r hr => hslice S g hg r (htS r hr))
    (by rw [hPV]; exact hgb)
  let M : ℝ := cf*(mf+mg)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hp (z : Phase) : 0 < phaseWeight W z := (phaseWeight_positive_contDiff W).2 z
  have hUb (r : ℝ) (hr : r ∈ Set.Icc 0 R) (z : Phase) : |U r z| ≤ M*phaseWeight W z := by
    have hh := (hUr r hr).2 z
    have hm : cf*mf ≤ M := by dsimp [M]; nlinarith
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hh.trans (mul_le_mul_of_nonneg_right hm (hp z).le))
  have hVb (r : ℝ) (hr : r ∈ Set.Icc 0 R) (z : Phase) : |V r z| ≤ M*phaseWeight W z := by
    have hh := (hVr r hr).2 z
    have hm : cf*mg ≤ M := by dsimp [M]; nlinarith
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hh.trans (mul_le_mul_of_nonneg_right hm (hp z).le))
  obtain ⟨Cs,hCs,hsource⟩ := arbitrary_local_interval_source_bound W d f₀ T S f g hf hg R hR
  obtain ⟨Ce,hCe,hfield⟩ := actual_field_difference_bound W R hR0
  let h : ℝ := (2*Cs*Ce)⁻¹
  have hh : 0 < h := by dsimp [h]; positivity
  have hhalf : Cs*h*Ce = (1/2 : ℝ) := by dsimp [h]; field_simp
  have hadvance (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ R) (hlen : b-a ≤ h)
      (hold : ∀ r ∈ Set.Icc 0 a, ∀ z : Phase, g r z = f r z) :
      ∀ r ∈ Set.Icc 0 b, ∀ z : Phase, g r z = f r z := by
    have hb0 : 0 ≤ b := ha.trans hab
    have hbr (r : ℝ) (hr : r ∈ Set.Icc 0 b) : r ∈ Set.Icc 0 R := ⟨hr.1,hr.2.trans hb⟩
    let Aset : Set ℝ := {v | ∃ r ∈ Set.Icc 0 b, ∃ z : Phase, v=|U r z-V r z|/phaseWeight W z}
    have hne : Aset.Nonempty := ⟨_,0,⟨le_rfl,hb0⟩,0,rfl⟩
    have hbounded : BddAbove Aset := by
      refine ⟨2*M,?_⟩
      rintro v ⟨r,hr,z,rfl⟩
      apply (div_le_iff₀ (hp z)).mpr
      calc
        |U r z-V r z| ≤ |U r z|+|V r z| := abs_sub _ _
        _ ≤ M*phaseWeight W z+M*phaseWeight W z := add_le_add (hUb r (hbr r hr) z) (hVb r (hbr r hr) z)
        _ = 2*M*phaseWeight W z := by ring
    let Q : ℝ := sSup Aset
    have hquot (r : ℝ) (hr : r ∈ Set.Icc 0 b) (z : Phase) :
        |U r z-V r z|/phaseWeight W z ≤ Q := le_csSup hbounded ⟨r,hr,z,rfl⟩
    have hQ : 0 ≤ Q := (div_nonneg (abs_nonneg _) (hp 0).le).trans (hquot 0 ⟨le_rfl,hb0⟩ 0)
    have herror (r : ℝ) (hr : r ∈ Set.Icc 0 b) (z : Phase) :
        |U r z-V r z| ≤ Q*phaseWeight W z := (div_le_iff₀ (hp z)).mp (hquot r hr z)
    have hdist : Dist0 W b U V Q := ⟨hQ,herror⟩
    have hfielderr (r : ℝ) (hr : r ∈ Set.Icc 0 b) (x : Space) :
        ‖electricField f r x-electricField g r x‖ ≤ Ce*Q := by
      have hh := hfield d b ⟨hb0,hb⟩ U V M M
        (fun s hs => (hUr s (hbr s hs)).1.continuous.measurable)
        (fun s hs => (hVr s (hbr s hs)).1.continuous.measurable)
        ⟨hM,fun s hs z => hUb s (hbr s hs) z⟩ ⟨hM,fun s hs z => hVb s (hbr s hs) z⟩
        Q hdist r hr x
      simpa only [hPU,hPV] using hh.2.2.2.2
    have hs := hsource a b (Ce*Q) ha hab hb (mul_nonneg hCe.le hQ)
      (fun z => (hold a ⟨ha,le_rfl⟩ z).symm)
      (fun s hs x => hfielderr s ⟨ha.trans hs.1,hs.2⟩ x)
    have hcoef : Cs*(b-a)*Ce ≤ (1/2 : ℝ) := by
      calc
        _ ≤ Cs*h*Ce := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen hCs.le) hCe.le
        _ = _ := hhalf
    have hQs : Q ≤ (Cs*(b-a)*Ce)*Q := by
      apply csSup_le hne
      rintro v ⟨r,hr,z,rfl⟩
      by_cases hra : r ≤ a
      · have hvu : V r z=U r z := by
          cases d with
          | relativistic => exact hold r ⟨hr.1,hra⟩ z
          | nonrelativistic => exact hold r ⟨hr.1,hra⟩ (z.1+r • z.2,z.2)
        rw [hvu,sub_self,abs_zero,zero_div]
        exact mul_nonneg (mul_nonneg (mul_nonneg hCs.le (sub_nonneg.mpr hab)) hCe.le) hQ
      · have hrs : r ∈ Set.Icc a b := ⟨le_of_not_ge hra,hr.2⟩
        have hh' : |U r z-V r z| ≤ Cs*(b-a)*(Ce*Q)*phaseWeight W z := by cases d <;> exact hs r hrs z
        apply (div_le_iff₀ (hp z)).mpr
        exact hh'.trans_eq (by ring)
    have hQzero : Q=0 := by nlinarith [mul_le_mul_of_nonneg_right hcoef hQ]
    intro r hr z
    have hzero (z : Phase) : V r z=U r z := by
      have hh' := herror r hr z
      rw [hQzero,zero_mul] at hh'
      exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh' (abs_nonneg _)))).symm
    cases d with
    | relativistic => exact hzero z
    | nonrelativistic => simpa [U,V] using hzero (z.1-r • z.2,z.2)
  have hmesh : ∀ n : ℕ, ∀ r ∈ Set.Icc 0 R, r ≤ (n : ℝ)*h → ∀ z : Phase, g r z=f r z := by
    intro n
    induction n with
    | zero =>
      intro r hr hn z
      have he : r=0 := by simpa using le_antisymm hn (by simpa using hr.1)
      subst r
      rw [hg.initial,hf.initial]
    | succ n ih =>
      let a : ℝ := min ((n : ℝ)*h) R
      let b : ℝ := min (((n+1 : ℕ) : ℝ)*h) R
      have ha : 0 ≤ a := le_min (mul_nonneg (Nat.cast_nonneg _) hh.le) hR0
      have hab : a ≤ b := min_le_min (by push_cast; nlinarith) le_rfl
      have hb : b ≤ R := min_le_right _ _
      have hlen : b-a ≤ h := by
        dsimp [a,b]
        by_cases hn : (n : ℝ)*h ≤ R
        · rw [min_eq_left hn]
          have hh' := min_le_left (((n+1 : ℕ) : ℝ)*h) R
          push_cast at hh' ⊢
          linarith
        · rw [min_eq_right (le_of_not_ge hn)]
          exact (sub_nonpos.mpr (min_le_right _ _)).trans hh.le
      have hold : ∀ r ∈ Set.Icc 0 a, ∀ z : Phase, g r z=f r z := by
        intro r hr z
        exact ih r ⟨hr.1,hr.2.trans (min_le_right _ _)⟩ (hr.2.trans (min_le_left _ _)) z
      have hs := hadvance a b ha hab hb hlen hold
      intro r hr hn z
      exact hs r ⟨hr.1,le_min hn hr.2⟩ z
  obtain ⟨n,hn⟩ := exists_nat_gt (R/h)
  have hnh : R ≤ (n : ℝ)*h := by
    exact ((div_lt_iff₀ hh).mp hn).le
  intro t ht z
  exact hmesh n t ht (ht.2.trans hnh) z

end HFM.Evolution

end reviewed_replay_13

section reviewed_replay_14
-- REVIEWED MODULE F06ShiftedClassicalUniqueness

open HFM.Evolution.LocalConstruction
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory HFM.F05 HFM.F05WeightLogDisplacement
namespace HFM.F06

/-- Prospective interface only: arbitrary shifted classical solutions with the same
physical datum agree throughout the common half-open absolute-time interval. -/
theorem shiftedClassical_unique_on_overlap (W : Weights) (d : Dynamics)
    (h : Phase → ℝ) (a T S : ℝ) (f g : Distribution)
    (hf : ShiftedClassical W d h a T f)
    (hg : ShiftedClassical W d h a S g) :
    ∀ t ∈ shiftedTimes a (min T S), ∀ z : Phase, g t z = f t z := by
  have hsource : ∀ (R : ℝ), R ∈ shiftedTimes a (min T S) →
      ∃ C : ℝ, 0 < C ∧ ∀ l b D : ℝ, a ≤ l → l ≤ b → b ≤ R → 0 ≤ D →
      (∀ z : Phase, f l z = g l z) →
      (∀ t ∈ Set.Icc l b, ∀ x : Space,
        ‖electricField f t x - electricField g t x‖ ≤ D) →
      ∀ t ∈ Set.Icc l b, ∀ z : Phase,
        |(match d with
          | .relativistic => f t z
          | .nonrelativistic => f t (z.1 + t • z.2, z.2)) -
         (match d with
          | .relativistic => g t z
          | .nonrelativistic => g t (z.1 + t • z.2, z.2))| ≤
        C * (b-l) * D * phaseWeight W z := by
    intro R hR
    have hR0 : 0 ≤ R := hf.start_nonneg.trans hR.1
    have hRT : R < T := hR.2.trans_le (min_le_left _ _)
    have hRS : R < S := hR.2.trans_le (min_le_right _ _)
    have htT (r : ℝ) (hr : r ∈ Set.Icc a R) : r ∈ shiftedTimes a T := ⟨hr.1, hr.2.trans_lt hRT⟩
    have htS (r : ℝ) (hr : r ∈ Set.Icc a R) : r ∈ shiftedTimes a S := ⟨hr.1, hr.2.trans_lt hRS⟩
    obtain ⟨M,hM,hbound⟩ := hf.weighted R ⟨hR.1,hRT⟩
    obtain ⟨Bg,hBg⟩ := hg.field_bounded R ⟨hR.1,hRS⟩
    let B : NNReal := ⟨max 0 Bg, le_max_left _ _⟩
    let k : ℝ → ℝ := fun r => max a (min R r)
    have hk : Continuous k := continuous_const.max (continuous_const.min continuous_id)
    have hkm (r : ℝ) : k r ∈ Set.Icc a R :=
      ⟨le_max_left _ _, max_le hR.1 (min_le_left _ _)⟩
    have hkid (r : ℝ) (hr : r ∈ Set.Icc a R) : k r = r := by
      simp only [k, min_eq_right hr.2, max_eq_right hr.1]
    let E : ℝ → Space → Space := fun r x => electricField g (k r) x
    have hE : F04PhaseClamp.PrescribedSlab R E B B := by
      refine ⟨hR0, ?_, ?_, ?_, ?_, ?_⟩
      · exact (hg.field_continuous R ⟨hR.1,hRS⟩).comp
          ((hk.comp continuous_fst).prodMk continuous_snd).continuousOn
          (fun q _ => hkm q.1)
      · intro r _; exact hg.field_differentiable (k r) (htS _ (hkm r))
      · exact (hg.derivative_continuous R ⟨hR.1,hRS⟩).comp
          ((hk.comp continuous_fst).prodMk continuous_snd).continuousOn
          (fun q _ => hkm q.1)
      · intro r _ x; exact (hBg (k r) (hkm r) x).1.trans (le_max_right _ _)
      · intro r _ x; exact (hBg (k r) (hkm r) x).2.trans (le_max_right _ _)
    have hpackage : ∃ C : ℝ, 0 < C ∧ ∀ (d : Dynamics) (E : ℝ → Space → Space) (B L : NNReal),
      F04PhaseClamp.PrescribedSlab R E B L →
      ∃ F : F04Flow.GlobalField Phase,
        (∀ (t : ℝ) (z : Phase), F.toFun t z = clampedFixedField d E R t z) ∧
        (∀ t ∈ Set.Icc 0 R, ∀ z : Phase, F.toFun t z = fixedField d E t z) ∧
        (∀ t : ℝ, ContDiff ℝ 1 (F.toFun t)) ∧
        Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) ∧
        (∀ (t : ℝ) (z : Phase), ‖fderiv ℝ (F.toFun t) z‖ ≤ C * (1 + (L : ℝ))) ∧
        (F.K : ℝ) ≤ C * (1 + (L : ℝ)) ∧
        (∀ (t : ℝ) (z : Phase), ‖F.toFun t z‖ ≤ C * (1 + (B : ℝ))) := by
      let C : ℝ := (1 + R) ^ 2
      have hC : 1 ≤ C := by dsimp [C]; nlinarith
      refine ⟨C, by linarith, ?_⟩
      intro d E B L hE
      have hc := F04PhaseClamp.clampTime_properties R hR0
      have he := F04PhaseClamp.clampedField_properties R E B L hE
      let τ := F04PhaseClamp.clampTime R
      let e := F04PhaseClamp.clampedField E R
      have ht (t : ℝ) : |τ t| ≤ R := by
        rw [abs_of_nonneg (hc.2.1 t).1]
        exact (hc.2.1 t).2
      have hp (f : ℝ → Phase → Phase)
          (hf : Continuous (fun q : ℝ × Phase => f q.1 q.2))
          (hd : ∀ t, Differentiable ℝ (f t))
          (hD : Continuous (fun q : ℝ × Phase => fderiv ℝ (f q.1) q.2))
          (hn : ∀ t z, ‖fderiv ℝ (f t) z‖ ≤ C * (1 + (L : ℝ)))
          (hv : ∀ t z, ‖f t z‖ ≤ C * (1 + (B : ℝ)))
          (heq : ∀ t z, f t z = clampedFixedField d E R t z) :
          ∃ F : F04Flow.GlobalField Phase,
            (∀ t z, F.toFun t z = clampedFixedField d E R t z) ∧
            (∀ t ∈ Set.Icc 0 R, ∀ z, F.toFun t z = fixedField d E t z) ∧
            (∀ t, ContDiff ℝ 1 (F.toFun t)) ∧
            Continuous (fun q : ℝ × Phase => fderiv ℝ (F.toFun q.1) q.2) ∧
            (∀ t z, ‖fderiv ℝ (F.toFun t) z‖ ≤ C * (1 + (L : ℝ))) ∧
            (F.K : ℝ) ≤ C * (1 + (L : ℝ)) ∧
            (∀ t z, ‖F.toFun t z‖ ≤ C * (1 + (B : ℝ))) := by
        let K : NNReal := ⟨C * (1 + (L : ℝ)), by positivity⟩
        have hlip (t : ℝ) : LipschitzWith K (f t) := by
          apply lipschitzWith_of_nnnorm_fderiv_le (hd t)
          intro z
          exact_mod_cast hn t z
        refine ⟨⟨f, hf, K, hlip⟩, heq, ?_, ?_, hD, hn, le_rfl, hv⟩
        · intro t htt z
          change f t z = _
          rw [heq, clampedFixedField, hc.2.2 t htt]
        · intro t
          exact contDiff_one_iff_fderiv.mpr ⟨hd t, hD.comp (continuous_const.prodMk continuous_id)⟩
      cases d with
      | relativistic =>
        let f := F04PhaseClamp.phaseField Dynamics.relativistic e
        have hd (t : ℝ) (z : Phase) := F04PhaseClamp.phaseField_hasFDerivAt Dynamics.relativistic e t (he.2.1 t) z
        have hj := F04PhaseClamp.phaseField_joint_continuity Dynamics.relativistic e he.1 he.2.2.1
        have hl := F04PhaseClamp.phaseField_lipschitz Dynamics.relativistic e L he.2.1 he.2.2.2.2.1
        apply hp f hj.1 (fun t z => (hd t z).1.differentiableAt)
        · convert hj.2 using 1
          funext q
          exact (hd q.1 q.2).2
        · intro t z
          rw [(hd t z).2]
          exact (hl.1 t z).trans (by
            change max (1 : ℝ) (L : ℝ) ≤ C * (1 + (L : ℝ))
            apply max_le <;> nlinarith [L.coe_nonneg])
        · intro t z
          apply max_le
          · exact (F04Velocity.norm_velocity_relativistic_le_one z.2).trans (by nlinarith [B.coe_nonneg])
          · exact (he.2.2.2.1 t z.1).trans (by nlinarith [B.coe_nonneg])
        · intro t z; rfl
      | nonrelativistic =>
        let S (t : ℝ) : Phase →L[ℝ] Space :=
          (ContinuousLinearMap.fst ℝ Space Space) + τ t • (ContinuousLinearMap.snd ℝ Space Space)
        let O (t : ℝ) : Space →L[ℝ] Phase :=
          ((-τ t) • ContinuousLinearMap.id ℝ Space).prod (ContinuousLinearMap.id ℝ Space)
        let f (t : ℝ) (z : Phase) : Phase := O t (e t (S t z))
        let D (t : ℝ) (z : Phase) : Phase →L[ℝ] Phase :=
          (O t).comp ((fderiv ℝ (e t) (S t z)).comp (S t))
        have hs : Continuous S := by
          exact continuous_const.add (hc.1.smul continuous_const)
        have ho : Continuous O := by
          exact (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := Space) (F := Space) (G := Space) ℝ).continuous.comp
            ((hc.1.neg.smul continuous_const).prodMk continuous_const)
        have hmap : Continuous (fun q : ℝ × Phase => (q.1, S q.1 q.2)) :=
          continuous_fst.prodMk ((hs.comp continuous_fst).clm_apply continuous_snd)
        have hfc : Continuous (fun q : ℝ × Phase => f q.1 q.2) :=
          (ho.comp continuous_fst).clm_apply (he.1.comp hmap)
        have hfd (t : ℝ) (z : Phase) : HasFDerivAt (f t) (D t z) z :=
          (O t).hasFDerivAt.comp z (((he.2.1 t) (S t z)).hasFDerivAt.comp z (S t).hasFDerivAt)
        have hDc : Continuous (fun q : ℝ × Phase => D q.1 q.2) :=
          (ho.comp continuous_fst).clm_comp ((he.2.2.1.comp hmap).clm_comp (hs.comp continuous_fst))
        have hsn (t : ℝ) : ‖S t‖ ≤ 1 + R := by
          calc
            ‖S t‖ ≤ ‖ContinuousLinearMap.fst ℝ Space Space‖ +
                ‖τ t • ContinuousLinearMap.snd ℝ Space Space‖ := norm_add_le _ _
            _ ≤ 1 + |τ t| * 1 := add_le_add (ContinuousLinearMap.norm_fst_le ..)
              (by
                rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ..) (abs_nonneg _))
            _ ≤ 1 + R := by simpa using ht t
        have hon (t : ℝ) : ‖O t‖ ≤ 1 + R := by
          rw [ContinuousLinearMap.opNorm_prod]
          apply max_le
          · calc
              _ ≤ ‖-τ t‖ * ‖ContinuousLinearMap.id ℝ Space‖ := norm_smul_le _ _
              _ ≤ R * 1 := mul_le_mul (by simpa using ht t) (ContinuousLinearMap.norm_id_le) (norm_nonneg _) hR0
              _ ≤ 1 + R := by linarith
          · exact (ContinuousLinearMap.norm_id_le).trans (by linarith)
        apply hp f hfc (fun t z => (hfd t z).differentiableAt)
        · convert hDc using 1
          funext q
          exact (hfd q.1 q.2).fderiv
        · intro t z
          rw [(hfd t z).fderiv]
          calc
            ‖D t z‖ ≤ ‖O t‖ * (‖fderiv ℝ (e t) (S t z)‖ * ‖S t‖) :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
            _ ≤ (1 + R) * ((L : ℝ) * (1 + R)) := mul_le_mul (hon t)
              (mul_le_mul (he.2.2.2.2.1 t (S t z)) (hsn t) (norm_nonneg _) L.coe_nonneg)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
            _ ≤ C * (1 + (L : ℝ)) := by dsimp [C]; nlinarith [sq_nonneg (1 + R)]
        · intro t z
          calc
            ‖f t z‖ ≤ ‖O t‖ * ‖e t (S t z)‖ := (O t).le_opNorm _
            _ ≤ (1 + R) * (B : ℝ) := mul_le_mul (hon t) (he.2.2.2.1 t (S t z)) (norm_nonneg _) (by positivity)
            _ ≤ C * (1 + (B : ℝ)) := by dsimp [C]; nlinarith [B.coe_nonneg, mul_nonneg hR0 B.coe_nonneg]
        · intro t z
          rfl
    obtain ⟨A,hA,hpack⟩ := hpackage
    obtain ⟨F,hF,hslab₀,hc1,hjoint,hder,hK,hval⟩ := hpack d E B B hE
    have hslab (r : ℝ) (hr : r ∈ Set.Icc a R) (z : Phase) :
        F.toFun r z = fixedField d (electricField g) r z := by
      rw [hslab₀ r ⟨hf.start_nonneg.trans hr.1,hr.2⟩]
      cases d <;> simp only [fixedField, E, hkid r hr]
    obtain ⟨K,hK0,hweight⟩ := F05WeightLogDisplacement.phaseWeight_displacement W
    obtain ⟨c,hc,hsize⟩ := firstOrderSize_operator_equivalent
    let V : ℝ := A * (1 + (B : ℝ))
    let C : ℝ := c * M * Real.exp (K * (V*R+R)) + 1
    have hV : 0 ≤ V := by dsimp [V]; positivity
    have hC : 0 < C := by dsimp [C]; positivity
    have hslice (Q : ℝ) (u : Distribution) (hu : ShiftedClassical W d h a Q u)
        (r : ℝ) (hr : r ∈ shiftedTimes a Q) : ContDiff ℝ 1 (u r) := by
      exact hu.c1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => hr)
    have hjointD (Q : ℝ) (u : Distribution) (hu : ShiftedClassical W d h a Q u)
        (r : ℝ) (hr0 : a < r) (hrQ : r < Q) (z : Phase) :
        DifferentiableAt ℝ (fun q : ℝ × Phase => u q.1 q.2) (r,z) := by
      apply (hu.c1.contDiffAt ?_).differentiableAt (by norm_num)
      exact continuous_fst.continuousAt.preimage_mem_nhds
        (Ico_mem_nhds hr0 hrQ)
    refine ⟨C,hC,?_⟩
    intro l b D ha hab hb hD heq herr t ht z
    have hpz : 0 < F05WeightLogDisplacement.phaseWeight W z := (F05WeightLogDisplacement.phaseWeight_positive_contDiff W).2 z
    have hat : l ≤ t := ht.1
    have htR : t ≤ R := ht.2.trans hb
    have ht0 : 0 ≤ t := hf.start_nonneg.trans (ha.trans hat)
    have htime (r : ℝ) (hr : r ∈ Set.Icc l t) : r ∈ Set.Icc a R :=
      ⟨ha.trans hr.1, hr.2.trans htR⟩
    let Y (r : ℝ) : Phase := F04Flow.flow F r t z
    let P (r : ℝ) : Phase := match d with
      | .relativistic => Y r
      | .nonrelativistic => ((Y r).1 + r • (Y r).2, (Y r).2)
    let q (r : ℝ) := f r (P r) - g r (P r)
    have hY (r : ℝ) : HasDerivAt Y (F.toFun r (Y r)) r :=
      (F04Flow.flow_trajectory F t z).2 r
    have hYc : Continuous Y := continuous_iff_continuousAt.mpr (fun r => (hY r).continuousAt)
    have hPc : Continuous P := by
      cases d with
      | relativistic => exact hYc
      | nonrelativistic => exact (hYc.fst.add (continuous_id.smul hYc.snd)).prodMk hYc.snd
    have hqc : ContinuousOn q (Set.Icc l t) := by
      apply ContinuousOn.sub
      · exact hf.c1.continuousOn.comp (continuous_id.prodMk hPc).continuousOn
          (fun r hr => htT r (htime r hr))
      · exact hg.c1.continuousOn.comp (continuous_id.prodMk hPc).continuousOn
          (fun r hr => htS r (htime r hr))
    have hPd (r : ℝ) (hr : r ∈ Set.Icc l t) :
        HasDerivAt P (velocity d (P r).2, electricField g r (P r).1) r := by
      have hh := hY r
      rw [hslab r (htime r hr)] at hh
      cases d with
      | relativistic => exact hh
      | nonrelativistic =>
        have hx : HasDerivAt (fun s => (Y s).1) (-r • electricField g r ((Y r).1+r • (Y r).2)) r := hh.fst
        have hp : HasDerivAt (fun s => (Y s).2) (electricField g r ((Y r).1+r • (Y r).2)) r := hh.snd
        have hh' : HasDerivAt (fun s => ((Y s).1+s • (Y s).2,(Y s).2))
            (-r • electricField g r ((Y r).1+r • (Y r).2) +
              (r • electricField g r ((Y r).1+r • (Y r).2)+(Y r).2),
              electricField g r ((Y r).1+r • (Y r).2)) r :=
          by
            convert! (hx.add ((hasDerivAt_id r).smul hp)).prodMk hp using 1
            all_goals simp only [one_smul, id_eq]
        convert! hh' using 1
        all_goals simp [P, neg_smul, velocity]
    have hsource (Q : ℝ) (u : Distribution) (hu : ShiftedClassical W d h a Q u)
        (r : ℝ) (hr : r ∈ Set.Ioo l t) (hrQ : r < Q) :
        HasDerivAt (fun s => u s (P s))
          ((fderiv ℝ (u r) (P r))
            (0, electricField g r (P r).1 - electricField u r (P r).1)) r := by
      have hr0 : a < r := lt_of_le_of_lt ha hr.1
      have hrt : r ∈ shiftedTimes a Q := ⟨hr0.le,hrQ⟩
      let Tj := fderiv ℝ (fun q : ℝ × Phase => u q.1 q.2) (r,P r)
      let Ds := fderiv ℝ (u r) (P r)
      have hj : HasFDerivAt (fun q : ℝ × Phase => u q.1 q.2) Tj (r,P r) :=
        (hjointD Q u hu r hr0 hrQ (P r)).hasFDerivAt
      have hs : HasFDerivAt (u r) Ds (P r) :=
        (((hslice Q u hu r hrt).differentiable (by norm_num)) (P r)).hasFDerivAt
      have hspace : ∀ v : Phase, Tj (0,v) = Ds v := by
        have hh := (hj.comp (P r) ((hasFDerivAt_const (c := r) (P r)).prodMk (hasFDerivAt_id (P r)))).unique hs
        intro v
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          zero_apply, ContinuousLinearMap.id_apply] using congrArg (fun L => L v) hh
      have htimeD : HasDerivAt (fun s => u s (P r)) (Tj (1,0)) r := by
        convert! hj.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r (P r))) using 1
      have hPDE := hu.vlasov r hrt (P r).1 (P r).2
      change derivWithin (fun s => u s (P r)) (Set.Ici a) r + Ds (velocity d (P r).2,electricField u r (P r).1) = 0 at hPDE
      rw [htimeD.hasDerivWithinAt.derivWithin ((uniqueDiffWithinAt_Ici r).mono (Set.Ici_subset_Ici.mpr hr0.le))] at hPDE
      have hh := hj.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hPd r ⟨hr.1.le,hr.2.le⟩))
      have calcT : Tj (1, (velocity d (P r).2, electricField g r (P r).1)) =
          Ds (0, electricField g r (P r).1 - electricField u r (P r).1) := by
        have he : ((1 : ℝ), (velocity d (P r).2, electricField g r (P r).1)) =
            (1,0) + (0,(velocity d (P r).2,electricField g r (P r).1)) := by simp
        rw [he, map_add, hspace]
        have he' : ((0 : Space),electricField g r (P r).1-electricField u r (P r).1) =
            (velocity d (P r).2,electricField g r (P r).1) -
            (velocity d (P r).2,electricField u r (P r).1) := by simp
        rw [he',map_sub]
        change Tj (1,0) + Ds (velocity d (P r).2, electricField g r (P r).1) = _
        change Tj (1,0) + Ds (velocity d (P r).2, electricField u r (P r).1) = 0 at hPDE
        linarith
      convert! hh using 1
      exact calcT.symm
    have hqd (r : ℝ) (hr : r ∈ Set.Ioo l t) :
        HasDerivAt q ((fderiv ℝ (f r) (P r))
          (0,electricField g r (P r).1-electricField f r (P r).1)) r := by
      have h1 := hsource T f hf r hr ((hr.2.trans_le htR).trans hRT)
      have h2 := hsource S g hg r hr ((hr.2.trans_le htR).trans hRS)
      simp only [sub_self] at h2
      change HasDerivAt (fun s => g s (P s)) ((fderiv ℝ (g r) (P r)) (0 : Phase)) r at h2
      rw [map_zero] at h2
      exact (h1.sub h2).congr_deriv (sub_zero _)
    have hdisp (r : ℝ) (hr : r ∈ Set.Icc l t) : ‖Y r-z‖ ≤ V*R := by
      have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := Set.univ) (f := Y) (f' := fun s => F.toFun s (Y s))
        (fun s _ => (hY s).hasDerivWithinAt) (fun s _ => hval s _) convex_univ
        (Set.mem_univ t) (Set.mem_univ r)
      have habs : |r-t| ≤ R := by rw [abs_of_nonpos (by linarith [hr.2])]; linarith [(hf.start_nonneg.trans (htime r hr).1)]
      have hh' : ‖Y r-z‖ ≤ V*|r-t| := by simpa only [Y,F04Flow.flow_initial,Real.norm_eq_abs] using hh
      exact hh'.trans (mul_le_mul_of_nonneg_left habs hV)
    have hweightP (r : ℝ) (hr : r ∈ Set.Icc l t) :
        transportedWeight W d r (P r) ≤ Real.exp (K*(V*R+R)) * F05WeightLogDisplacement.phaseWeight W z := by
      let Z : Phase := ((P r).1-r • velocity d (P r).2,(P r).2)
      have hZY : ‖Z-Y r‖ ≤ R := by
        cases d with
        | relativistic =>
          change max ‖(Y r).1-r • velocity .relativistic (Y r).2-(Y r).1‖ ‖(Y r).2-(Y r).2‖ ≤ R
          simp only [sub_self,norm_zero,max_eq_left (norm_nonneg _)]
          rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hf.start_nonneg.trans (htime r hr).1)]
          nlinarith [F04Velocity.norm_velocity_relativistic_le_one (Y r).2,(hf.start_nonneg.trans (htime r hr).1),(htime r hr).2]
        | nonrelativistic =>
          have he : Z=Y r := by simp [Z,P,velocity]
          rw [he,sub_self,norm_zero]; exact hR0
      have hz := (F05WeightLogDisplacement.phaseWeight_positive_contDiff W).2 z
      have hZz : ‖Z-z‖ ≤ V*R+R := by
        exact (norm_sub_le_norm_sub_add_norm_sub Z (Y r) z).trans (by linarith [hdisp r hr])
      exact (hweight z Z).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hZz hK0)) hz.le)
    have hqb (r : ℝ) (hr : r ∈ Set.Ioo l t) :
        ‖deriv q r‖ ≤ C * D * F05WeightLogDisplacement.phaseWeight W z := by
      have hrcc : r ∈ Set.Icc l t := ⟨hr.1.le,hr.2.le⟩
      have hrs := htime r hrcc
      have hnorm := (hsize (f r) (hslice T f hf r (htT r hrs)) (P r)).2
      have hnorm' : ‖fderiv ℝ (f r) (P r)‖ ≤ c*M*transportedWeight W d r (P r) := by
        have hh := mul_le_mul_of_nonneg_left (hbound r hrs (P r)) hc.le
        nlinarith [abs_nonneg (f r (P r))]
      have herr' : ‖((0 : Space), electricField g r (P r).1-electricField f r (P r).1)‖ ≤ D := by
        rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),norm_sub_rev]
        exact herr r ⟨hr.1.le,hr.2.le.trans ht.2⟩ (P r).1
      rw [(hqd r hr).deriv]
      calc
        _ ≤ ‖fderiv ℝ (f r) (P r)‖ * ‖((0 : Space),electricField g r (P r).1-electricField f r (P r).1)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (c*M*(Real.exp (K*(V*R+R))*F05WeightLogDisplacement.phaseWeight W z))*D :=
          mul_le_mul (hnorm'.trans (mul_le_mul_of_nonneg_left (hweightP r hrcc) (by positivity))) herr' (norm_nonneg _) (by positivity)
        _ ≤ _ := by dsimp [C]; nlinarith [mul_nonneg hD ((F05WeightLogDisplacement.phaseWeight_positive_contDiff W).2 z).le]
    have hi := norm_sub_le_integral_of_norm_deriv_le_of_le hat hqc
      (fun r hr => (hqd r hr).differentiableAt.differentiableWithinAt)
      (ae_of_all _ (fun r hr => hqb r hr)) (intervalIntegrable_const (μ := volume))
    have hqa : q l = 0 := by dsimp [q]; rw [heq]; exact sub_self _
    have hi' : |q t| ≤ (t-l)*(C*D*F05WeightLogDisplacement.phaseWeight W z) := by
      simpa only [hqa,sub_zero,Real.norm_eq_abs,intervalIntegral.integral_const,smul_eq_mul] using hi
    have hb' : |q t| ≤ C*(b-l)*D*F05WeightLogDisplacement.phaseWeight W z := by
      calc
        _ ≤ (b-l)*(C*D*F05WeightLogDisplacement.phaseWeight W z) :=
          hi'.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 l) (by positivity))
        _ = _ := by ring
    cases d <;> simpa only [q,P,Y,F04Flow.flow_initial] using hb'
  intro R hR z
  have hR0 : 0 ≤ R := hf.start_nonneg.trans hR.1
  have hRT : R < T := hR.2.trans_le (min_le_left _ _)
  have hRS : R < S := hR.2.trans_le (min_le_right _ _)
  let k : ℝ → ℝ := fun r => max a r
  have hkm (r : ℝ) (hr : r ∈ Set.Icc 0 R) : k r ∈ Set.Icc a R :=
    ⟨le_max_left _ _, max_le hR.1 hr.2⟩
  have hkid (r : ℝ) (hr : a ≤ r) : k r = r := max_eq_right hr
  let U : Distribution := fun r z => match d with
    | .relativistic => f (k r) z
    | .nonrelativistic => f (k r) (z.1+k r • z.2,z.2)
  let V : Distribution := fun r z => match d with
    | .relativistic => g (k r) z
    | .nonrelativistic => g (k r) (z.1+k r • z.2,z.2)
  have hPU (r : ℝ) (hr : a ≤ r) : physicalPull d U r = f r := by
    cases d <;> funext z <;> simp [U,physicalPull,hkid r hr]
  have hPV (r : ℝ) (hr : a ≤ r) : physicalPull d V r = g r := by
    cases d <;> funext z <;> simp [V,physicalPull,hkid r hr]
  have hslice (Q : ℝ) (u : Distribution) (hu : ShiftedClassical W d h a Q u)
      (r : ℝ) (hr : r ∈ shiftedTimes a Q) : ContDiff ℝ 1 (u r) :=
    hu.c1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => hr)
  have hmeas (Q : ℝ) (u : Distribution) (hu : ShiftedClassical W d h a Q u)
      (hRQ : R < Q) (r : ℝ) (hr : r ∈ Set.Icc 0 R) :
      Measurable (fun z : Phase => match d with
        | .relativistic => u (k r) z
        | .nonrelativistic => u (k r) (z.1+k r • z.2,z.2)) := by
    have hc := (hslice Q u hu (k r) ⟨(hkm r hr).1,(hkm r hr).2.trans_lt hRQ⟩).continuous
    cases d with
    | relativistic => exact hc.measurable
    | nonrelativistic => exact (hc.comp ((show Continuous (fun z : Phase => z.1+k r • z.2) from continuous_fst.add ((continuous_const : Continuous (fun _ : Phase => k r)).smul continuous_snd)).prodMk continuous_snd)).measurable
  obtain ⟨mf,hmf,hfb⟩ := hf.weighted R ⟨hR.1,hRT⟩
  obtain ⟨mg,hmg,hgb⟩ := hg.weighted R ⟨hR.1,hRS⟩
  obtain ⟨K,hK,hw⟩ := phaseWeight_displacement W
  let cf := Real.exp (K*R)
  have hcf : 0 < cf := Real.exp_pos _
  have hp (z : Phase) : 0 < phaseWeight W z := (phaseWeight_positive_contDiff W).2 z
  have hval (u : Distribution) (m : ℝ) (hm : 0 ≤ m)
      (hb : ∀ r ∈ Set.Icc a R, ∀ z, firstOrderSize (u r) z ≤ m*transportedWeight W d r z)
      (r : ℝ) (hr : r ∈ Set.Icc 0 R) (z : Phase) :
      |(match d with
        | .relativistic => u (k r) z
        | .nonrelativistic => u (k r) (z.1+k r • z.2,z.2))| ≤ cf*m*phaseWeight W z := by
    have habs (w : Phase) : |u (k r) w| ≤ firstOrderSize (u (k r)) w := by
      unfold firstOrderSize
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
        (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    cases d with
    | relativistic =>
      have hd : ‖((z.1-k r • velocity .relativistic z.2,z.2) : Phase)-z‖ ≤ R := by
        change max ‖z.1-k r • velocity .relativistic z.2-z.1‖ ‖z.2-z.2‖ ≤ R
        simp only [sub_self,norm_zero,max_eq_left (norm_nonneg _)]
        rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hf.start_nonneg.trans (hkm r hr).1)]
        exact (mul_le_mul (hkm r hr).2 (F04Velocity.norm_velocity_relativistic_le_one z.2) (norm_nonneg _) hR0).trans_eq (mul_one _)
      have hweight : transportedWeight W .relativistic (k r) z ≤ cf*phaseWeight W z :=
        (hw z (z.1-k r • velocity .relativistic z.2,z.2)).trans
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hK)) (hp z).le)
      calc
        _ ≤ m*transportedWeight W .relativistic (k r) z := (habs z).trans (hb _ (hkm r hr) z)
        _ ≤ m*(cf*phaseWeight W z) := mul_le_mul_of_nonneg_left hweight hm
        _ = _ := by ring
    | nonrelativistic =>
      have hwT : transportedWeight W .nonrelativistic (k r) (z.1+k r • z.2,z.2) = phaseWeight W z := by
        simp [transportedWeight,phaseWeight,velocity]
      have he := (habs (z.1+k r • z.2,z.2)).trans (hb _ (hkm r hr) _)
      rw [hwT] at he
      exact he.trans (by
        have h1 : 1 ≤ cf := Real.one_le_exp (mul_nonneg hK hR0)
        nlinarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg hm (hp z).le)])
  let M : ℝ := cf*(mf+mg)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hUb (r : ℝ) (hr : r ∈ Set.Icc 0 R) (z : Phase) : |U r z| ≤ M*phaseWeight W z :=
    (hval f mf hmf hfb r hr z).trans (mul_le_mul_of_nonneg_right (by dsimp [M]; nlinarith) (hp z).le)
  have hVb (r : ℝ) (hr : r ∈ Set.Icc 0 R) (z : Phase) : |V r z| ≤ M*phaseWeight W z :=
    (hval g mg hmg hgb r hr z).trans (mul_le_mul_of_nonneg_right (by dsimp [M]; nlinarith) (hp z).le)
  obtain ⟨Cs,hCs,hsource⟩ := hsource R hR
  obtain ⟨Ce,hCe,hfield⟩ := actual_field_difference_bound W R hR0
  let step : ℝ := (2*Cs*Ce)⁻¹
  have hstep : 0 < step := by dsimp [step]; positivity
  have hhalf : Cs*step*Ce = (1/2 : ℝ) := by dsimp [step]; field_simp
  have hadvance (l b : ℝ) (ha : a ≤ l) (hab : l ≤ b) (hb : b ≤ R) (hlen : b-l ≤ step)
      (hold : ∀ r ∈ Set.Icc a l, ∀ z : Phase, g r z = f r z) :
      ∀ r ∈ Set.Icc a b, ∀ z : Phase, g r z = f r z := by
    have hb0 : 0 ≤ b := hf.start_nonneg.trans (ha.trans hab)
    have hbr (r : ℝ) (hr : r ∈ Set.Icc a b) : r ∈ Set.Icc a R := ⟨hr.1,hr.2.trans hb⟩
    let Aset : Set ℝ := {v | ∃ r ∈ Set.Icc a b, ∃ z : Phase, v=|U r z-V r z|/phaseWeight W z}
    have hne : Aset.Nonempty := ⟨_,a,⟨le_rfl,ha.trans hab⟩,0,rfl⟩
    have hbounded : BddAbove Aset := by
      refine ⟨2*M,?_⟩
      rintro v ⟨r,hr,z,rfl⟩
      apply (div_le_iff₀ (hp z)).mpr
      calc
        |U r z-V r z| ≤ |U r z|+|V r z| := abs_sub _ _
        _ ≤ M*phaseWeight W z+M*phaseWeight W z := add_le_add (hUb r ⟨hf.start_nonneg.trans hr.1,hr.2.trans hb⟩ z) (hVb r ⟨hf.start_nonneg.trans hr.1,hr.2.trans hb⟩ z)
        _ = 2*M*phaseWeight W z := by ring
    let Q : ℝ := sSup Aset
    have hquot (r : ℝ) (hr : r ∈ Set.Icc a b) (z : Phase) :
        |U r z-V r z|/phaseWeight W z ≤ Q := le_csSup hbounded ⟨r,hr,z,rfl⟩
    have hQ : 0 ≤ Q := (div_nonneg (abs_nonneg _) (hp 0).le).trans (hquot a ⟨le_rfl,ha.trans hab⟩ 0)
    have herror (r : ℝ) (hr : r ∈ Set.Icc a b) (z : Phase) :
        |U r z-V r z| ≤ Q*phaseWeight W z := (div_le_iff₀ (hp z)).mp (hquot r hr z)
    have herror₀ (r : ℝ) (hr : r ∈ Set.Icc 0 b) (z : Phase) :
        |U r z-V r z| ≤ Q*phaseWeight W z := by
      by_cases hra : a ≤ r
      · exact herror r ⟨hra,hr.2⟩ z
      · have hk : k r = a := max_eq_left (le_of_not_ge hra)
        have he : U r z = V r z := by
          cases d <;> simp [U,V,hk,hf.initial,hg.initial]
        rw [he,sub_self,abs_zero]
        exact mul_nonneg hQ (hp z).le
    have hdist : Dist0 W b U V Q := ⟨hQ,herror₀⟩
    have hfielderr (r : ℝ) (hr : r ∈ Set.Icc a b) (x : Space) :
        ‖electricField f r x-electricField g r x‖ ≤ Ce*Q := by
      have hh := hfield d b ⟨hb0,hb⟩ U V M M
        (fun s hs => hmeas T f hf hRT s ⟨hs.1,hs.2.trans hb⟩)
        (fun s hs => hmeas S g hg hRS s ⟨hs.1,hs.2.trans hb⟩)
        ⟨hM,fun s hs z => hUb s ⟨hs.1,hs.2.trans hb⟩ z⟩
        ⟨hM,fun s hs z => hVb s ⟨hs.1,hs.2.trans hb⟩ z⟩
        Q hdist r ⟨hf.start_nonneg.trans hr.1,hr.2⟩ x
      simpa only [electricField,density,hPU r hr.1,hPV r hr.1] using hh.2.2.2.2
    have hs := hsource l b (Ce*Q) ha hab hb (mul_nonneg hCe.le hQ)
      (fun z => (hold l ⟨ha,le_rfl⟩ z).symm)
      (fun s hs x => hfielderr s ⟨ha.trans hs.1,hs.2⟩ x)
    have hcoef : Cs*(b-l)*Ce ≤ (1/2 : ℝ) := by
      calc
        _ ≤ Cs*step*Ce := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen hCs.le) hCe.le
        _ = _ := hhalf
    have hQs : Q ≤ (Cs*(b-l)*Ce)*Q := by
      apply csSup_le hne
      rintro v ⟨r,hr,z,rfl⟩
      by_cases hra : r ≤ l
      · have hvu : V r z=U r z := by
          cases d with
          | relativistic => simpa [U,V,hkid r hr.1] using hold r ⟨hr.1,hra⟩ z
          | nonrelativistic => simpa [U,V,hkid r hr.1] using hold r ⟨hr.1,hra⟩ (z.1+r • z.2,z.2)
        rw [hvu,sub_self,abs_zero,zero_div]
        exact mul_nonneg (mul_nonneg (mul_nonneg hCs.le (sub_nonneg.mpr hab)) hCe.le) hQ
      · have hrs : r ∈ Set.Icc l b := ⟨le_of_not_ge hra,hr.2⟩
        have hstep' : |U r z-V r z| ≤ Cs*(b-l)*(Ce*Q)*phaseWeight W z := by cases d <;> simpa [U,V,hkid r hr.1] using hs r hrs z
        apply (div_le_iff₀ (hp z)).mpr
        exact hstep'.trans_eq (by ring)
    have hQzero : Q=0 := by nlinarith [mul_le_mul_of_nonneg_right hcoef hQ]
    intro r hr z
    have hzero (z : Phase) : V r z=U r z := by
      have hstep' := herror r hr z
      rw [hQzero,zero_mul] at hstep'
      exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hstep' (abs_nonneg _)))).symm
    cases d with
    | relativistic => simpa [U,V,hkid r hr.1] using hzero z
    | nonrelativistic => simpa [U,V,hkid r hr.1] using hzero (z.1-r • z.2,z.2)
  have hmesh : ∀ n : ℕ, ∀ r ∈ Set.Icc a R, r ≤ a+(n : ℝ)*step → ∀ z : Phase, g r z=f r z := by
    intro n
    induction n with
    | zero =>
      intro r hr hn z
      have he : r=a := by simpa using le_antisymm hn (by simpa using hr.1)
      subst r
      rw [hg.initial,hf.initial]
    | succ n ih =>
      let l : ℝ := min (a+(n : ℝ)*step) R
      let b : ℝ := min (a+((n+1 : ℕ) : ℝ)*step) R
      have ha : a ≤ l := le_min (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hstep.le)) hR.1
      have hab : l ≤ b := min_le_min (by push_cast; nlinarith) le_rfl
      have hb : b ≤ R := min_le_right _ _
      have hlen : b-l ≤ step := by
        dsimp [l,b]
        by_cases hn : a+(n : ℝ)*step ≤ R
        · rw [min_eq_left hn]
          have hstep' := min_le_left (a+((n+1 : ℕ) : ℝ)*step) R
          push_cast at hstep' ⊢
          linarith
        · rw [min_eq_right (le_of_not_ge hn)]
          exact (sub_nonpos.mpr (min_le_right _ _)).trans hstep.le
      have hold : ∀ r ∈ Set.Icc a l, ∀ z : Phase, g r z=f r z := by
        intro r hr z
        exact ih r ⟨hr.1,hr.2.trans (min_le_right _ _)⟩ (hr.2.trans (min_le_left _ _)) z
      have hs := hadvance l b ha hab hb hlen hold
      intro r hr hn z
      exact hs r ⟨hr.1,le_min hn hr.2⟩ z
  obtain ⟨n,hn⟩ := exists_nat_gt ((R-a)/step)
  have hnh : R ≤ a+(n : ℝ)*step := by
    have hh := (div_lt_iff₀ hstep).mp hn
    linarith
  exact hmesh n R ⟨hR.1,le_rfl⟩ hnh z

end HFM.F06

end reviewed_replay_14

section reviewed_replay_15
-- REVIEWED MODULE F06AbsoluteRestart

open HFM.Evolution.LocalConstruction

namespace HFM.F06

/-- Q03: genuine absolute-time restart with constants before both time and datum. -/
theorem uniform_absolute_time_restart (W : Weights) (d : Dynamics)
    (H M₀ : ℝ) (hH : 0 ≤ H) (hM₀ : 0 ≤ M₀) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ t₀ ∈ Set.Icc 0 H, ∀ h : Phase → ℝ,
        ContDiff ℝ 1 h → (∀ z, 0 ≤ h z) →
        (∀ z, firstOrderSize h z ≤ M₀ * transportedWeight W d t₀ z) →
        ∃ g : Distribution, ShiftedClassical W d h t₀ (t₀ + δ) g ∧
          (∀ t ∈ shiftedTimes t₀ (t₀ + δ), ∀ z,
            firstOrderSize (g t) z ≤ M * transportedWeight W d t z) ∧
          (∀ (S : ℝ) (k : Distribution), ShiftedClassical W d h t₀ S k →
            ∀ t ∈ shiftedTimes t₀ (min (t₀ + δ) S), ∀ z, k t z = g t z) := by
  have hnormalize : ∃ K : ℝ, 1 ≤ K ∧ ∀ t₀ ∈ Set.Icc 0 H,
      ∀ h : Phase → ℝ, ContDiff ℝ 1 h →
      (∀ z, firstOrderSize h z ≤ M₀*transportedWeight W .nonrelativistic t₀ z) →
      ∀ z, firstOrderSize (fun q => h (nonrelativisticShear t₀ q)) z ≤
        (K*M₀)*spatialWeight W z.1*momentumWeight W z.2 := by
    obtain ⟨K,hK,hbound⟩ := nonrelativisticShear_firstOrderSize H hH
    refine ⟨K,hK,?_⟩
    intro t₀ ht₀ h hh hb z
    have hs := (hbound t₀ ht₀ h (hh.differentiable (by norm_num)) z).1
    have hw : transportedWeight W .nonrelativistic t₀ (nonrelativisticShear t₀ z) =
        spatialWeight W z.1*momentumWeight W z.2 := by
      simp [transportedWeight,nonrelativisticShear,velocity]
    calc
      _ ≤ K*firstOrderSize h (nonrelativisticShear t₀ z) := hs
      _ ≤ K*(M₀*transportedWeight W .nonrelativistic t₀ (nonrelativisticShear t₀ z)) :=
        mul_le_mul_of_nonneg_left (hb _) (by linarith)
      _ = _ := by rw [hw]; ring
  have hweight_cancel (t₀ s : ℝ) (z : Phase) :
      transportedWeight W .nonrelativistic (t₀+s)
        (z.1+(t₀+s) • z.2,z.2) = spatialWeight W z.1*momentumWeight W z.2 := by
    simp [transportedWeight,velocity]
  classical
  have hlimit (τ A : ℝ) (hA : 0 ≤ A) (U : ℕ → Distribution)
      (hc : ∀ n, ContinuousOn (fun q : ℝ × Phase => U n q.1 q.2) (HFM.F05.phaseSlab τ))
      (hstep : ∀ n, HFM.F05.Dist0 W τ (U (n+1)) (U n) (A*(1/2:ℝ)^n)) :
      ∃ F : Distribution, ContinuousOn (fun q : ℝ × Phase => F q.1 q.2) (HFM.F05.phaseSlab τ) ∧
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → HFM.F05.Dist0 W τ (U n) F ε := by
    let w := F05WeightLogDisplacement.phaseWeight W
    have hwpos (z : Phase) : 0 ≤ w z := (F05WeightLogDisplacement.phaseWeight_positive_contDiff W).2 z |>.le
    have hwone (z : Phase) : w z ≤ 1 := by
      have hb (y : Space) : 1 ≤ bracket y := by
        unfold bracket; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖y‖])
      have hl : 1 ≤ logWeight (bracket z.1) := by
        unfold logWeight; linarith [Real.log_nonneg (hb z.1)]
      have hs := Real.rpow_le_one_of_one_le_of_nonpos (hb z.1) (show -W.a ≤ 0 by linarith [W.a_gt])
      have hm := Real.rpow_le_one_of_one_le_of_nonpos (hb z.2) (show -W.b ≤ 0 by linarith [W.b_gt])
      have hg := Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr W.sigma_nonneg)
      exact mul_le_one₀ (mul_le_one₀ hs (Real.rpow_nonneg (by linarith : 0 ≤ logWeight (bracket z.1)) _) hg) (Real.rpow_nonneg (by linarith [hb z.2] : 0 ≤ bracket z.2) _) hm
    let F : Distribution := fun t z => Filter.limUnder Filter.atTop (fun n : ℕ => U n t z)
    have hseq (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (z : Phase) (n : ℕ) :
        dist (U n t z) (U (n+1) t z) ≤ (A*w z)*(1/2:ℝ)^n := by
      simpa only [Real.dist_eq,abs_sub_comm,mul_assoc,mul_left_comm,mul_comm] using (hstep n).2 t ht z
    have htend (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (z : Phase) :
        Filter.Tendsto (fun n : ℕ => U n t z) Filter.atTop (nhds (F t z)) :=
      (cauchySeq_of_le_geometric (1/2:ℝ) (A*w z) (by norm_num) (hseq t ht z)).tendsto_limUnder
    have htail (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (z : Phase) :
        |U n t z-F t z| ≤ (2*A*(1/2:ℝ)^n)*w z := by
      have hh := dist_le_of_le_geometric_of_tendsto (1/2:ℝ) (A*w z)
        (by norm_num) (hseq t ht z) (htend t ht z) n
      rw [Real.dist_eq] at hh
      convert hh using 1
      ring
    have hz : Filter.Tendsto (fun n : ℕ => 2*A*(1/2:ℝ)^n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1/2:ℝ) < 1)).const_mul (2*A)
    have hu : TendstoUniformlyOn (fun n (q : ℝ × Phase) => U n q.1 q.2)
        (fun q : ℝ × Phase => F q.1 q.2) Filter.atTop (HFM.F05.phaseSlab τ) := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [hz.eventually (gt_mem_nhds hε)] with n hn q hq
      rw [Real.dist_eq,abs_sub_comm]
      exact ((htail n q.1 hq q.2).trans (mul_le_of_le_one_right (by positivity) (hwone q.2))).trans_lt hn
    refine ⟨F,hu.continuousOn (Filter.Eventually.frequently (Filter.Eventually.of_forall hc)),?_⟩
    intro ε hε
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hz.eventually (gt_mem_nhds hε))
    refine ⟨N,fun n hn => ⟨hε.le,fun t ht z => ?_⟩⟩
    exact (htail n t ht z).trans (mul_le_mul_of_nonneg_right (hN n hn).le (hwpos z))
  obtain ⟨K,hK,hnorm⟩ := hnormalize
  obtain ⟨c,hc,hoper⟩ := HFM.F05.firstOrderSize_operator_equivalent
  obtain ⟨Q,hQ,hdis⟩ := F05WeightLogDisplacement.phaseWeight_displacement W
  let J : ℝ := K + Real.exp (Q*H)
  have hJ : 0 ≤ J := by dsimp [J]; linarith [Real.exp_pos (Q*H)]
  let N₀ : ℝ := c*J*M₀
  have hN₀ : 0 ≤ N₀ := mul_nonneg (mul_nonneg hc.le hJ) hM₀
  obtain ⟨δ,M,B,L,hδ,hδ1,hM,hiter⟩ := uniform_absolute_characteristic_iterates W d H N₀ hH hN₀
  obtain ⟨τ,hτ,hτδ,hgeo⟩ := absolute_iterates_geometric W d H δ M B L hH hδ hδ1 hM
  have hτ1 : τ ≤ 1 := hτδ.trans hδ1
  obtain ⟨C,hC,hassembly⟩ := absolute_local_classical_of_selfconsistent_prescribed_transport W d H τ M B L hH hτ hτ1
  refine ⟨τ,hτ,hτ1,C,hC,?_⟩
  intro a ha h hh hn hb
  let f₀ : Phase → ℝ := match d with
    | .relativistic => h
    | .nonrelativistic => fun z => h (nonrelativisticShear a z)
  have hf₀ : ContDiff ℝ 1 f₀ := by
    cases d with
    | relativistic => exact hh
    | nonrelativistic => exact hh.comp (show ContDiff ℝ 1 (nonrelativisticShear a) by unfold nonrelativisticShear; fun_prop)
  have hf₀n (z : Phase) : 0 ≤ f₀ z := by cases d <;> apply hn
  have hsize (z : Phase) : firstOrderSize f₀ z ≤ J*M₀*F05WeightLogDisplacement.phaseWeight W z := by
    cases d with
    | nonrelativistic =>
      have he := hnorm a ha h hh hb z
      have hkj : K ≤ J := by dsimp [J]; linarith [Real.exp_pos (Q*H)]
      apply he.trans
      calc
        _ = K*M₀*F05WeightLogDisplacement.phaseWeight W z := by
          dsimp [F05WeightLogDisplacement.phaseWeight]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkj hM₀)
          ((F05WeightLogDisplacement.phaseWeight_positive_contDiff W).2 z).le
    | relativistic =>
      have hv : ‖velocity .relativistic z.2‖ ≤ 1 := HFM.F04Velocity.norm_velocity_relativistic_le_one _
      have hd : ‖((z.1-a • velocity .relativistic z.2,z.2) : Phase)-z‖ ≤ H := by
        change max ‖z.1-a • velocity .relativistic z.2-z.1‖ ‖z.2-z.2‖ ≤ H
        simp only [sub_sub_cancel_left,sub_self,norm_neg,norm_zero,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha.1]
        exact max_le ((mul_le_mul_of_nonneg_left hv ha.1).trans (by simpa using ha.2)) hH
      have hw := hdis z (z.1-a • velocity .relativistic z.2,z.2)
      have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hQ)
      have hj : Real.exp (Q*H) ≤ J := by dsimp [J]; linarith
      have hp := ((F05WeightLogDisplacement.phaseWeight_positive_contDiff W).2 z).le
      have hw' : transportedWeight W .relativistic a z ≤ J*F05WeightLogDisplacement.phaseWeight W z :=
        hw.trans (mul_le_mul_of_nonneg_right (he.trans hj) hp)
      exact (hb z).trans (by
        change M₀*transportedWeight W .relativistic a z ≤ _
        nlinarith [mul_le_mul_of_nonneg_left hw' hM₀])
  have hf₀b (z : Phase) : |f₀ z|+‖fderiv ℝ f₀ z‖ ≤ N₀*F05WeightLogDisplacement.phaseWeight W z := by
    exact ((hoper f₀ hf₀ z).2.trans (mul_le_mul_of_nonneg_left (hsize z) hc.le)).trans_eq (by dsimp [N₀]; ring)
  obtain ⟨U,G,hzero,hprops⟩ := hiter a ha f₀ hf₀ hf₀n hf₀b
  have hU : AbsoluteUniformIterationData W d a δ M B L f₀ U G := {
    zeroth := hzero
    control := fun n => (hprops n).1
    joint_c1 := fun n => (hprops n).2.1
    nonneg := fun n => (hprops n).2.2.1
    initial := fun n => (hprops n).2.2.2.1
    field_control := fun n => (hprops n).2.2.2.2.1
    field_eq := fun n => (hprops n).2.2.2.2.2.1
    field_c1 := fun n => (hprops n).2.2.2.2.2.2.1
    field_derivative_continuous := fun n => (hprops n).2.2.2.2.2.2.2.1
    successor := fun n => (hprops n).2.2.2.2.2.2.2.2 }
  have hsub : HFM.F05.phaseSlab τ ⊆ HFM.F05.phaseSlab δ := fun q hq => ⟨hq.1,hq.2.trans hτδ⟩
  obtain ⟨F,hFc,hlim⟩ := hlimit τ (2*M) (by positivity) U
    (fun n => (hU.control n).continuous.mono hsub) (hgeo a ha f₀ U G hU)
  have hfields := absolute_field_limit_identification W d a δ τ M B L hτ.le hτδ f₀ U G hU F hFc hlim
  have hfield : AbsoluteActualLimitFieldData d a τ B L U F := ⟨hfields.1,hfields.2.1,hfields.2.2⟩
  obtain ⟨Glim,hG,hFV,hVc,hFon,hFd,hBound,hFn,hFi⟩ :=
    absolute_iteration_limit_prescribed_transport_C1 W d a δ τ M B L hτ.le hτδ f₀ U G hU F hFc hlim hfield
  have hi : absoluteInitialDatum d a f₀ = h := by
    funext z
    cases d <;> simp [absoluteInitialDatum,absolutePull,f₀,nonrelativisticShear]
  obtain ⟨hg,hgb⟩ := hassembly a ha f₀ hf₀ hf₀n F Glim hG hFV hVc hBound hfield.field_control
    (fun s hs x => ⟨((hfield.regular s hs).2 x).1,((hfield.regular s hs).2 x).2.1⟩)
  rw [hi] at hg
  refine ⟨absolutePhysicalSolution d a (HFM.F05.prescribedTransport Glim f₀),hg,hgb,?_⟩
  intro S k hk t ht z
  exact shiftedClassical_unique_on_overlap W d h a (a + τ) S
    (absolutePhysicalSolution d a (HFM.F05.prescribedTransport Glim f₀)) k hg hk t ht z

end HFM.F06

end reviewed_replay_15

namespace HFM.Evolution.LocalConstruction
theorem uniform_absolute_time_restart (W : Weights) (d : Dynamics)
    (H B : ℝ) (hH : 0 ≤ H) (hB : 0 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ a ∈ Set.Icc 0 H, ∀ h : Phase → ℝ,
        ContDiff ℝ 1 h → (∀ z, 0 ≤ h z) →
        (∀ z, firstOrderSize h z ≤ B * transportedWeight W d a z) →
        ∃ g : Distribution, ShiftedClassical W d h a (a+δ) g ∧
          (∀ t ∈ shiftedTimes a (a+δ), ∀ z,
            firstOrderSize (g t) z ≤ M * transportedWeight W d t z) ∧
          (∀ S : ℝ, ∀ k : Distribution, ShiftedClassical W d h a S k →
            ∀ t ∈ shiftedTimes a (min (a+δ) S), ∀ z, k t z = g t z) := by
  exact HFM.F06.uniform_absolute_time_restart W d H B hH hB
end HFM.Evolution.LocalConstruction
#print axioms HFM.Evolution.LocalConstruction.uniform_absolute_time_restart

#print axioms HFM.F06.uniform_absolute_characteristic_iterates

#print axioms HFM.F06.absolute_iterates_geometric

#print axioms HFM.F06.absolute_field_value_difference_bound

#print axioms HFM.F06.absolute_field_gradient_difference_bound

#print axioms HFM.F06.absolute_field_limit_identification

#print axioms HFM.F06.absolute_iteration_limit_prescribed_transport_C1

#print axioms HFM.F06.absolute_local_classical_of_selfconsistent_prescribed_transport

#print axioms HFM.F06.nonrelativisticShear_firstOrderSize

#print axioms HFM.Evolution.arbitrary_local_unique_on_compact

#print axioms HFM.F06.shiftedClassical_unique_on_overlap

#print axioms HFM.F06.uniform_absolute_time_restart
