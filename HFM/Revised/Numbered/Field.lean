import HFM.Revised.Numbered.Mollify
import HFM.Revised.CoulombPotential

noncomputable section
open MeasureTheory Filter Topology Set
namespace HFM.Revised.Numbered
open F03Field F03Kernel

private theorem cutoff_holder (η : ContDiffBump (0:Space)) (K : NNReal)
    (hk : LipschitzWith K (η : Space → ℝ)) (β M H : ℝ)
    (hβ : 0 < β) (hb : β < 1) (hM : 0 ≤ M) (ρ : Space → ℝ)
    (hh : HolderControl β H ρ) (hm : ∀ x, |ρ x| ≤ M) (a : Space) :
    HolderControl β (H+M*(K+2)) (fun x => η x * ρ (a+x)) := by
  have hH := hh.1
  refine ⟨by positivity,?_⟩
  intro x y
  have ht : |η x - η y| ≤ (K+2:ℝ)*‖x-y‖^β := by
    by_cases hd : ‖x-y‖ ≤ 1
    · have h := hk.dist_le_mul x y
      rw [Real.dist_eq,dist_eq_norm] at h
      refine h.trans (mul_le_mul (by linarith) ?_ (norm_nonneg _) (by positivity))
      simpa using Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg (x-y)) hd hβ.le hb.le
    · have h := Real.one_le_rpow (le_of_not_ge hd) hβ.le
      exact (show |η x - η y| ≤ 1 from abs_le.mpr
        ⟨by linarith [η.nonneg (x:=x),η.le_one (x:=y)],by linarith [η.nonneg (x:=y),η.le_one (x:=x)]⟩).trans
        (one_le_mul_of_one_le_of_one_le (by linarith [K.coe_nonneg]) h)
  calc
    _ = |η x * (ρ (a+x) - ρ (a+y)) + ρ (a+y) * (η x-η y)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ 1 * (H * ‖x-y‖ ^ β) + M * ((K+2:ℝ)*‖x-y‖^β) := by
      rw [abs_mul,abs_mul,abs_of_nonneg η.nonneg]
      exact add_le_add (mul_le_mul η.le_one (by simpa using hh.2 (a+x) (a+y))
        (abs_nonneg _) zero_le_one) (mul_le_mul (hm _) ht (abs_nonneg _) hM)
    _ = _ := by ring

/-- (2.3) with a general radial envelope. Only the two scalar bounds on
the envelope enter the constant. The absolute convergence and sharp
field bound (2.2) are supplied separately by field_le_radial. -/
theorem lemma_2_1 (β M B : ℝ) (hβ : 0 < β) (hb : β < 1) (hM : 0 ≤ M) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ → ℝ,
      (∀ r ∈ Ici 0, 0 ≤ R r) → AntitoneOn R (Ici 0) → IntegrableOn R (Ici 0) →
      R 0 ≤ M → 4 * Real.pi * (∫ r in Ici (0:ℝ), R r) ≤ B →
      ∀ H ρ, Continuous ρ → HolderControl β H ρ → (∀ y, |ρ y| ≤ R ‖y‖) →
      ContDiff ℝ 1 (field ρ) ∧ ∀ x, ‖fderiv ℝ (field ρ) x‖ ≤ C*(1+Real.log (1+H)) := by
  let η : ContDiffBump (0:Space) := ⟨1,2,by norm_num,by norm_num⟩
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport η.hasCompactSupport
    (show ContDiff ℝ 1 (η : Space → ℝ) from η.contDiff) one_ne_zero
  obtain ⟨A,hA,hlocal⟩ := compact_holder β M hβ hb hM
  let c := M*((K:ℝ)+2)
  have hc : 0 ≤ c := by unfold c; positivity
  have hl := Real.log_nonneg (show 1 ≤ 1+c by linarith)
  refine ⟨A*(1+Real.log (1+c))+8*B,by positivity,?_⟩
  intro R hn hd hi hR hI H ρ hρ hh hdom
  have hm : Measurable (fun r : Ici (0:ℝ) => R r) :=
    (show Antitone (fun r : Ici (0:ℝ) => R r) from fun x y h => hd x.2 y.2 h).measurable
  have hmρ (x : Space) : |ρ x| ≤ M := (hdom x).trans
    ((hd (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (norm_nonneg _) (norm_nonneg _)).trans hR)
  rw [contDiff_iff_contDiffAt, ← forall_and]
  intro a
  let φ (z : Space) := η z * ρ (a+z)
  let ψ (y : Space) := η (y-a) * ρ y
  let g (y : Space) := (1-η (y-a)) * ρ y
  have hlc := hlocal (H+c) φ (η.continuous.mul (hρ.comp (continuous_const.add continuous_id)))
    (cutoff_holder η K hK β M H hβ hb hM ρ hh hmρ a)
    (fun z => by
      rw [show φ z = _ from rfl,abs_mul,abs_of_nonneg η.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) η.le_one).trans (hmρ _))
    (fun z hz => by simp [φ,η.zero_of_le_dist (by simpa using hz : η.rOut ≤ dist z 0)])
  have htrans : field ψ = fun x => field φ (x-a) := by
    funext x
    unfold field
    rw [← integral_sub_right_eq_self (fun y => φ y • coulomb (x-a-y)) a]
    simp [φ,ψ,sub_sub_sub_cancel_right,add_sub_cancel]
  have hη := η.continuous.measurable
  have hρm := hρ.measurable
  have hg : Measurable g := by unfold g; fun_prop
  have hz : ∀ y ∈ Metric.ball a 1, g y = 0 := by
    intro y hy
    have he : η (y-a) = 1 := η.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall,dist_zero_right,← dist_eq_norm]
      exact (Metric.mem_ball.mp hy).le)
    simp [g,he]
  have hbg (y : Space) : |g y| ≤ R ‖y‖ := by
    dsimp [g]
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr η.le_one)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [η.nonneg (x := y-a)])).trans (hdom y)
  have hr := radial_coulomb_majorant R hm hn hd hi a
  have hgabs : Integrable (fun y : Space => |g y| / ‖a-y‖ ^ 2) := by
    apply hr.1.mono' ((hg.abs.div ((measurable_const.sub measurable_id).norm.pow_const 2)).aestronglyMeasurable)
    filter_upwards with y
    change ‖|g y| / ‖a-y‖ ^ 2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ |g y| / ‖a-y‖ ^ 2)]
    exact div_le_div_of_nonneg_right (hbg y) (sq_nonneg _)
  have hfar := far_tail_regular g a 1 (by norm_num) hg hz hgabs
  have heq : field ρ = fun x => field ψ x + field g x := by
    funext x
    have hψi := (field_le_radial R hm hn hd hi ψ (by unfold ψ; fun_prop) (fun y => by
      unfold ψ
      rw [abs_mul,abs_of_nonneg η.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) η.le_one).trans (hdom y)) x).1
    have hgi := (field_le_radial R hm hn hd hi g hg hbg x).1
    rw [field,field,field,← integral_add hψi hgi]
    apply integral_congr_ae
    filter_upwards with y
    dsimp [ψ,g]
    rw [← add_smul]
    congr 1
    ring
  have ha : a ∈ Metric.ball a ((1:ℝ)/2) := by simp
  rw [heq,htrans]
  constructor
  · exact (hlc.1.comp (contDiff_id.sub contDiff_const)).contDiffAt.add
      (hfar.1.contDiffAt (Metric.isOpen_ball.mem_nhds ha))
  have hder := ((hlc.1.differentiable one_ne_zero (a-a)).hasFDerivAt.comp (f := fun x => x - a) a
    ((hasFDerivAt_id (𝕜 := ℝ) a).sub_const a)).add (hfar.2 a ha).2
  change ‖fderiv ℝ ((field φ ∘ fun x => x-a) + field g) a‖ ≤ _
  rw [hder.fderiv,ContinuousLinearMap.comp_id]
  apply (norm_add_le _ _).trans
  have htail : ‖∫ y, g y • coulombDerivative (a-y)‖ ≤ 8*B := by
    refine (norm_integral_le_of_norm_le (hr.1.const_mul 4) ?_).trans ?_
    · filter_upwards with y
      by_cases hy : y ∈ Metric.ball a 1
      · rw [hz y hy,norm_smul,norm_zero,zero_mul]
        exact mul_nonneg (by norm_num) (div_nonneg (hn _ (norm_nonneg _)) (sq_nonneg _))
      have hl' : 1 ≤ ‖a-y‖ := by simpa [Metric.mem_ball,dist_comm y a,dist_eq_norm] using hy
      have hne : a-y ≠ 0 := norm_pos_iff.mp (by linarith)
      rw [norm_smul,Real.norm_eq_abs]
      refine (mul_le_mul (hbg y) (norm_coulombDerivative_le _ hne) (norm_nonneg _) (hn _ (norm_nonneg _))).trans ?_
      rw [div_eq_mul_inv]
      calc
        _ ≤ R ‖y‖ * (4 * (‖a-y‖^2)⁻¹) := by
          have := hn ‖y‖ (norm_nonneg _)
          simpa only [one_div] using mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (one_div_le_one_div_of_le (by positivity : 0 < ‖a-y‖^2)
              (pow_le_pow_right₀ hl' (by norm_num : (2:ℕ) ≤ 3)) |>.trans_eq (one_div _))
            (by norm_num : (0:ℝ) ≤ 4)) this
        _ = _ := by ring
    · rw [integral_const_mul]
      linarith [hr.2]
  have hH := hh.1
  have h₁ := Real.log_nonneg (show 1 ≤ 1+H by linarith)
  have h₂ := Real.log_le_log (by positivity : 0 < 1+(H+c))
    (show 1+(H+c) ≤ (1+H)*(1+c) by nlinarith)
  rw [Real.log_mul (by positivity) (by positivity)] at h₂
  refine (add_le_add (hlc.2 (a-a)) htail).trans ?_
  nlinarith [mul_nonneg (mul_nonneg hA.le hl) h₁,mul_nonneg hB h₁]
end HFM.Revised.Numbered
