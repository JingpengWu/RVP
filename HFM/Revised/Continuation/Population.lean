import HFM.Revised.Continuation.ValueClass
import Lean
noncomputable section
open HFM HFM.Evolution MeasureTheory Filter
open scoped Topology ENNReal
namespace HFM.RevisedReplay
open Lean Elab Command
run_cmd elabCommand (← `(abbrev $(mkIdent `finite_speed_min) := @$(mkIdent (Name.str (Name.str (Name.str (Name.num `_private.HFM.Framework.Estimates 0) "HFM") "Evolution") "finite_speed"))))
theorem population_envelope (W : Weights) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : ValueInitial W f₀) (hf : ValueLocal W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f)
    (a₀ : ℝ) (ha₀ : 1 < a₀) (ha : a₀ ≤ min W.a 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ times T, ∀ L : Set Phase,
      (∀ q ∈ L, gamma (Z.flow t q).2 ≤ 2*gamma q.2) → ∀ x p,
      population Z L t (x,p) ≤ C * wZero a₀ x * gamma p^(-W.b) := by
  have hbr (x : Space) : 1 ≤ bracket x ∧ ‖x‖ ≤ bracket x ∧ bracket x ≤ 1+‖x‖ := by
    have hs := Real.sq_sqrt (show 0 ≤ 1+‖x‖^2 by positivity)
    have hp := Real.sqrt_nonneg (1+‖x‖^2)
    dsimp [bracket]
    constructor
    · nlinarith [sq_nonneg ‖x‖]
    · constructor <;> nlinarith [norm_nonneg x]
  have hcomp (D : ℝ) (hD : 0 ≤ D) (x y : Space) (hxy : ‖y-x‖ ≤ D) :
      wZero a₀ y ≤ (D+2)^a₀ * wZero a₀ x := by
    have hc : 0 < D+2 := by linarith
    have hn : ‖x‖ ≤ ‖y‖+D := by
      have hh := norm_le_insert' x y
      rw [norm_sub_rev] at hh
      linarith
    have hbxy : bracket x ≤ (D+2)*bracket y := by
      nlinarith [(hbr x).2.2,(hbr y).1,(hbr y).2.1]
    have hb : bracket x / (D+2) ≤ bracket y := (div_le_iff₀ hc).mpr (by simpa only [mul_comm] using hbxy)
    have hh := Real.rpow_le_rpow_of_nonpos (div_pos (by linarith [(hbr x).1]) hc) hb
      (show -a₀ ≤ 0 by linarith)
    rw [Real.div_rpow (by linarith [(hbr x).1]) hc.le, Real.rpow_neg hc.le, div_inv_eq_mul] at hh
    simpa only [wZero,mul_comm] using hh
  have hweight (x : Space) : spatialWeight W x ≤ wZero a₀ x := by
    have hb : 1 ≤ bracket x := (hbr x).1
    have hp : bracket x ^ (-W.a) ≤ bracket x ^ (-a₀) :=
      Real.rpow_le_rpow_of_exponent_le hb (by linarith [le_trans ha (min_le_left _ _)])
    have hl : 1 ≤ logWeight (bracket x) := by
      dsimp [logWeight]; linarith [Real.log_nonneg hb]
    have hlog : logWeight (bracket x) ^ (-W.sigma) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr W.sigma_nonneg)
    unfold spatialWeight wZero
    calc
      _ ≤ bracket x ^ (-W.a) * 1 := mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg (by linarith) _)
      _ ≤ _ := by simpa using hp
  obtain ⟨B, hB, hinit⟩ := h₀.2.2
  have hdatum (q : Phase) : f₀ q ≤ B * wZero a₀ q.1 * gamma q.2^(-W.b) := by
    have hsize : f₀ q ≤ valueSize f₀ q := by
      unfold valueSize
      have h1 : 0 ≤ ∑ i : Fin 3, |fderiv ℝ f₀ q (basis i,0)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have h2 : 0 ≤ ∑ i : Fin 3, |fderiv ℝ f₀ q (0,basis i)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      linarith [le_abs_self (f₀ q)]
    exact (hsize.trans (hinit q)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hweight q.1) hB) (by unfold momentumWeight gamma bracket; positivity))
  have hT := hf.positive_time
  refine ⟨B*(T+2)^a₀*2^W.b, by positivity, ?_⟩
  intro t ht L hlabel x p
  let q : Phase := (Z.flow t).symm (x,p)
  have hq : Z.flow t q = (x,p) := (Z.flow t).apply_symm_apply _
  by_cases hsel : q ∉ L
  · have hz : population Z L t (x,p) = 0 := by simp [population, q, hsel]
    rw [hz]
    unfold wZero gamma bracket
    positivity
  have hsel : q ∈ L := not_not.mp hsel
  have hbg : population Z L t (x,p) = f₀ q := by simp [population, q, hsel]
  have hdist : ‖q.1-x‖ ≤ T := by
    have hh := finite_speed_min Z t ht q
    rw [hq] at hh
    rw [norm_sub_rev]
    exact hh.trans ht.2.le
  have he : gamma p ≤ 2 * gamma q.2 := by
    simpa [hq] using hlabel q hsel
  have hgp : 0 < gamma p := by unfold gamma bracket; positivity
  have hmom : gamma q.2^(-W.b) ≤ 2^W.b * gamma p^(-W.b) := by
    have hh := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < gamma p / 2)
      (show gamma p / 2 ≤ gamma q.2 by linarith) (show -W.b ≤ 0 by linarith [W.b_gt])
    rw [Real.div_rpow hgp.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul] at hh
    simpa [mul_comm] using hh
  rw [hbg]
  calc
    f₀ q ≤ B * wZero a₀ q.1 * gamma q.2^(-W.b) := hdatum q
    _ ≤ B * ((T+2)^a₀*wZero a₀ x) * (2^W.b*gamma p^(-W.b)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (hcomp T hf.positive_time.le x q.1 hdist) hB
      · exact hmom
      · unfold gamma bracket; positivity
      · dsimp [wZero, gamma, bracket]; positivity
    _ = _ := by ring




end HFM.RevisedReplay
