import HFM.Framework.LocalConstructionSupport
import HFM.Framework.Evolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace HFM.Evolution.CutoffUniform
open HFM.F05
private theorem spatial_weight_le_one (W : Weights) (x : Space) : spatialWeight W x ≤ 1 := by
  have hb : 1 ≤ bracket x := by
    unfold bracket
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg ‖x‖]
  have hl : 1 ≤ logWeight (bracket x) := by
    dsimp [logWeight]
    linarith [Real.log_nonneg hb]
  exact mul_le_one₀ (Real.rpow_le_one_of_one_le_of_nonpos hb (by linarith [W.a_gt]))
    (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr W.sigma_nonneg))

private theorem phase_time_lipschitz
    (W : Weights) (T H B : ℝ) (hHT : H < T) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Phase → ℝ) (f : Distribution),
    LocalClassical W .nonrelativistic g T f →
    (∀ t ∈ Set.Icc 0 H, ∀ z, firstOrderSize (f t) z ≤ B * transportedWeight W .nonrelativistic t z) →
    (∀ t ∈ Set.Icc 0 H, ∀ x, ‖electricField f t x‖ ≤ B) →
    ∀ s t, s ∈ Set.Icc 0 H → t ∈ Set.Icc 0 H → ∀ x p,
      |f s (x,p)-f t (x,p)| ≤ C * momentumWeight W p * (‖p‖+B) * |s-t| := by
  obtain ⟨c,hc,hoper⟩ := firstOrderSize_operator_equivalent
  refine ⟨c*(B+1),mul_pos hc (by positivity),?_⟩
  intro g f hf hw he s t hs ht x p
  have hnu : 0 ≤ momentumWeight W p := by unfold momentumWeight gamma bracket; positivity
  have htime (r : ℝ) (hr : r ∈ Set.Icc 0 H) : r ∈ times T := ⟨hr.1,hr.2.trans_lt hHT⟩
  have hd (r : ℝ) (hr : r ∈ Set.Icc 0 H) :
      HasDerivWithinAt (fun u => f u (x,p))
        (-fderiv ℝ (f r) (x,p) (p,electricField f r x)) (Set.Icc 0 H) r := by
    have hc1 : ContDiffOn ℝ 1 (fun u : ℝ => f u (x,p)) (times T) :=
      hf.c1.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun u hu => hu)
    have hdt := ((hc1.differentiableOn (by norm_num)) r (htime r hr)).hasDerivWithinAt
    have hn : times T ∈ 𝓝[Set.Ici 0] r := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (htime r hr).2)] with u hu huT
      exact ⟨hu,huT⟩
    have hdi := hdt.mono_of_mem_nhdsWithin hn
    have hpde := hf.vlasov r (htime r hr) x p
    rw [hdi.derivWithin (uniqueDiffOn_Ici 0 r hr.1)] at hpde
    have hid : derivWithin (fun u => f u (x,p)) (times T) r =
        -fderiv ℝ (f r) (x,p) (p,electricField f r x) := by
      change _ + fderiv ℝ (f r) (x,p) (p,electricField f r x) = 0 at hpde
      linarith
    exact (hdi.congr_deriv hid).mono (fun u hu => hu.1)
  have hb (r : ℝ) (hr : r ∈ Set.Icc 0 H) :
      ‖-fderiv ℝ (f r) (x,p) (p,electricField f r x)‖ ≤
        (c*(B+1))*momentumWeight W p*(‖p‖+B) := by
    have hc1 : ContDiff ℝ 1 (f r) :=
      hf.c1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => htime r hr)
    have ho := (hoper (f r) hc1 (x,p)).2
    have hsize : firstOrderSize (f r) (x,p) ≤ B * momentumWeight W p := by
      exact (hw r hr (x,p)).trans (by
        unfold transportedWeight
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right (spatial_weight_le_one W _) hnu).trans_eq (one_mul _)) hB)
    have hop : ‖fderiv ℝ (f r) (x,p)‖ ≤ (c*(B+1))*momentumWeight W p := by
      calc
        _ ≤ c*firstOrderSize (f r) (x,p) := by linarith [abs_nonneg (f r (x,p))]
        _ ≤ c*(B*momentumWeight W p) := mul_le_mul_of_nonneg_left hsize hc.le
        _ ≤ (c*(B+1))*momentumWeight W p := by nlinarith
    rw [norm_neg]
    apply ((fderiv ℝ (f r) (x,p)).le_opNorm _).trans
    have hphase : ‖(p,electricField f r x)‖ ≤ ‖p‖+B := by
      rw [Prod.norm_def]
      exact max_le (by linarith) ((he r hr x).trans (by linarith [norm_nonneg p]))
    exact mul_le_mul hop hphase (norm_nonneg _) (by positivity)
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc 0 H) ht hs
  simpa only [Real.norm_eq_abs] using hh
end HFM.Evolution.CutoffUniform

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace HFM.Evolution.CutoffUniform
private theorem integral_min_modulus (M L : Space → ℝ)
    (hM : Continuous M) (hL : Continuous L)
    (hM0 : ∀ p, 0 ≤ M p) (hL0 : ∀ p, 0 ≤ L p) (hMi : Integrable M) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, |r| < δ →
      (∫ p : Space, min (M p) (|r| * L p)) < ε := by
  let K : ℝ → Space → ℝ := fun r p => min (M p) (|r| *L p)
  have hK (r : ℝ) : Continuous (K r) := hM.min (continuous_const.mul hL)
  have hbound (r : ℝ) (p : Space) : ‖K r p‖ ≤ M p := by
    change |min (M p) (|r| * L p)| ≤ M p
    rw [abs_of_nonneg (le_min (hM0 p) (mul_nonneg (abs_nonneg r) (hL0 p)))]
    exact min_le_left _ _
  have hlim : Tendsto (fun r : ℝ => ∫ p : Space, K r p) (𝓝 0) (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence M
      (Eventually.of_forall (fun r => (hK r).aestronglyMeasurable))
      (Eventually.of_forall (fun r => Eventually.of_forall (hbound r))) hMi
      (Eventually.of_forall (fun p => by
        have hc : Continuous (fun r : ℝ => min (M p) (|r| *L p)) :=
          continuous_const.min (continuous_abs.mul continuous_const)
        simpa [K, min_eq_right (hM0 p)] using hc.continuousAt.tendsto (x := (0 : ℝ))))
    simpa using h
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp ((Metric.tendsto_nhds.mp hlim) ε hε)
  refine ⟨δ,hδ,?_⟩
  intro r hr
  have h := hh (by simpa [Real.dist_eq] using hr)
  exact (le_abs_self _).trans_lt (by simpa [Real.dist_eq,K] using h)
end HFM.Evolution.CutoffUniform

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace HFM.Evolution.CutoffUniform
open HFM.F05 HFM.F05WeightLogDisplacement
private theorem density_profiles
    (W : Weights) (T H B : ℝ) (hH : 0 ≤ H) (hHT : H < T) (hB : 0 ≤ B)
    (g : ℕ → Phase → ℝ) (f : ℕ → Distribution)
    (hf : ∀ N, LocalClassical W .nonrelativistic (g N) T (f N))
    (hw : ∀ N t, t ∈ Set.Icc 0 H → ∀ z,
      firstOrderSize (f N t) z ≤ B*transportedWeight W .nonrelativistic t z) :
    ∃ M G : ℝ, 0 ≤ M ∧ 0 ≤ G ∧ ∀ N t, t ∈ Set.Icc 0 H →
      ContDiff ℝ 1 (density (f N) t) ∧
      (∀ x, ‖fderiv ℝ (density (f N) t) x‖ ≤ G) ∧
      (∀ x, |density (f N) t x| ≤ M * bracket x ^ (-densityExponent W)) := by
  obtain ⟨Cc,hCc,hcoord⟩ := physical_to_fixed_operator_control W H hH
  obtain ⟨Cd,hCd,hdensity⟩ := density_parameter_continuity_bound W H hH
  refine ⟨Cd*(Cc*B),Cd*(Cc*B),by positivity,by positivity,?_⟩
  intro N t ht
  have htime : t ∈ times T := ⟨ht.1,ht.2.trans_lt hHT⟩
  have hc1 : ContDiff ℝ 1 (f N t) :=
    (hf N).c1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => htime)
  let U : Distribution := fun r z => if r=t then f N t (z.1+t • z.2,z.2) else 0
  have hpull (r : ℝ) : physicalPull .nonrelativistic U r = if r=t then f N t else 0 := by
    funext z
    by_cases hr : r=t <;> simp [U,physicalPull,hr]
  have hu := hcoord .nonrelativistic U B hB (by
    intro r hr
    rw [hpull]
    split_ifs
    · exact hc1
    · exact contDiff_const) (by
    intro r hr z
    rw [hpull]
    split_ifs with hrt
    · subst r
      exact hw N t ht z
    · have hn := mul_nonneg hB ((phaseWeight_positive_contDiff W).2
        (z.1-r • z.2,z.2)).le
      simpa [firstOrderSize,phaseWeight,transportedWeight,velocity] using hn)
  let V : Distribution := fun _ => U t
  have hV : FixedDensityControl W H (Cc*B) V := by
    refine ⟨mul_nonneg hCc.le hB, ?_, ?_, ?_, ?_⟩
    · intro r hr
      exact (hu t ht).1
    · exact ((hu t ht).1.continuous.comp continuous_snd).continuousOn
    · exact (((hu t ht).1.continuous_fderiv (by norm_num)).comp continuous_snd).continuousOn
    · intro r hr z
      exact (hu t ht).2 z
  have hpullV : physicalPull .nonrelativistic V t = f N t := by
    funext z
    simp [V,U,physicalPull]
  have hρeq : density (physicalPull .nonrelativistic V) t = density (f N) t := by
    funext x
    change (∫ p : Space, physicalPull .nonrelativistic V t (x,p)) = _
    rw [hpullV]
    rfl
  have hd := hdensity .nonrelativistic (Cc*B) V hV
  have hreg := (density_spatial_regular W H (Cc*B) hH .nonrelativistic V hV t ht).1
  rw [hρeq] at hreg
  refine ⟨hreg,?_,?_⟩
  · intro x
    have hh := (hd.2.2 t ht x).1
    rwa [hρeq] at hh
  · intro x
    have hh := (hd.2.2 t ht x).2
    rwa [hρeq] at hh
end HFM.Evolution.CutoffUniform

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace HFM.Evolution.CutoffUniform
private theorem weighted_interpolation (α β M d : ℝ)
    (hβα : β < α) (hβ : 0 ≤ β) (hM : 0 ≤ M) (hd : 0 < d) :
    ∃ η : ℝ, 0 < η ∧ ∀ q : Space → ℝ,
      (∀ x, |q x| ≤ η) →
      (∀ x, |q x| ≤ M * bracket x ^ (-α)) →
      ∀ x, |q x| ≤ d * bracket x ^ (-β) := by
  have hlim : Tendsto (fun r : ℝ => M*r^(β-α)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hβα)).const_mul M
    simpa only [neg_sub, mul_zero] using h
  have hev : ∀ᶠ r : ℝ in atTop, M*r^(β-α) < d :=
    hlim.eventually (gt_mem_nhds hd)
  obtain ⟨S,hS⟩ := eventually_atTop.mp hev
  let R : ℝ := max 1 S
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hRd : M*R^(β-α) < d := hS R (le_max_right _ _)
  refine ⟨d/(R^β+1),by positivity,?_⟩
  intro q hq hdec x
  have hx : 1 ≤ bracket x := by
    unfold bracket
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg ‖x‖]
  have hxp : 0 < bracket x := lt_of_lt_of_le zero_lt_one hx
  rw [Real.rpow_neg hxp.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hxp β)).mpr
  by_cases hsmall : bracket x ≤ R
  · have hp : bracket x ^ β ≤ R^β := Real.rpow_le_rpow hxp.le hsmall hβ
    have hh : |q x| * bracket x^β ≤ (d/(R^β+1))*R^β :=
      mul_le_mul (hq x) hp (Real.rpow_nonneg hxp.le _) (by positivity)
    exact hh.trans (by rw [div_mul_eq_mul_div]; apply (div_le_iff₀ (by positivity : 0 < R^β+1)).mpr; nlinarith [Real.rpow_nonneg hR.le β])
  · have hp : bracket x ^ (β-α) ≤ R^(β-α) :=
      Real.rpow_le_rpow_of_nonpos hR (le_of_not_ge hsmall) (sub_nonpos.mpr hβα.le)
    calc
      |q x| * bracket x^β ≤ (M*bracket x^(-α))*bracket x^β :=
        mul_le_mul_of_nonneg_right (hdec x) (Real.rpow_nonneg hxp.le _)
      _ = M*bracket x^(β-α) := by rw [mul_assoc,← Real.rpow_add hxp]; congr 2 <;> ring
      _ ≤ M*R^(β-α) := mul_le_mul_of_nonneg_left hp hM
      _ ≤ d := hRd.le
end HFM.Evolution.CutoffUniform

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace HFM.Evolution.CutoffUniform
open HFM.F03Field
private theorem field_translation (ρ : Space → ℝ) (h : Space) :
    field (fun z => ρ (z+h)) = fun x => field ρ (x+h) := by
  funext x
  unfold field
  have hh := integral_add_right_eq_self (μ := volume) (fun z : Space => ρ z • coulomb (x+h-z)) h
  simpa only [add_sub_add_right_eq_sub] using hh

private theorem field_derivative_translation (ρ : Space → ℝ) (h : Space)
    (hc : Differentiable ℝ (field ρ)) (x : Space) :
    fderiv ℝ (field (fun z => ρ (z+h))) x = fderiv ℝ (field ρ) (x+h) := by
  rw [field_translation]
  have hd := (hc (x+h)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const h)
  simpa [Function.comp_def] using hd.fderiv
end HFM.Evolution.CutoffUniform

#print axioms HFM.Evolution.CutoffUniform.phase_time_lipschitz
#print axioms HFM.Evolution.CutoffUniform.integral_min_modulus
#print axioms HFM.Evolution.CutoffUniform.density_profiles
#print axioms HFM.Evolution.CutoffUniform.weighted_interpolation
#print axioms HFM.Evolution.CutoffUniform.field_derivative_translation


namespace HFM.Evolution.CutoffUniform
open HFM.F05 HFM.F05WeightLogDisplacement
private theorem density_time_modulus
    (W : Weights) (T H B : ℝ) (hHT : H < T) (hB : 0 ≤ B)
    (g : ℕ → Phase → ℝ) (f : ℕ → Distribution)
    (hf : ∀ N, LocalClassical W .nonrelativistic (g N) T (f N))
    (hw : ∀ N t, t ∈ Set.Icc 0 H → ∀ z,
      firstOrderSize (f N t) z ≤ B*transportedWeight W .nonrelativistic t z)
    (he : ∀ N t, t ∈ Set.Icc 0 H → ∀ x, ‖electricField (f N) t x‖ ≤ B) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ N s t, s ∈ Set.Icc 0 H → t ∈ Set.Icc 0 H → |s-t| < δ →
        ∀ x, |density (f N) s x-density (f N) t x| < ε := by
  obtain ⟨C,hC,hphase⟩ := phase_time_lipschitz W T H B hHT hB
  have hν : Continuous (momentumWeight W) := by
    have hc := (phaseWeight_positive_contDiff W).1.continuous.comp
      ((continuous_const : Continuous (fun _ : Space => (0 : Space))).prodMk continuous_id)
    simpa [Function.comp_def,phaseWeight,spatialWeight,bracket,logWeight] using hc
  have hn (p : Space) : 0 ≤ momentumWeight W p := by unfold momentumWeight gamma bracket; positivity
  let M : Space → ℝ := fun p => 2*B*momentumWeight W p
  let L : Space → ℝ := fun p => C*momentumWeight W p*(‖p‖+B)
  have hM : Continuous M := continuous_const.mul hν
  have hL : Continuous L := (continuous_const.mul hν).mul (continuous_norm.add continuous_const)
  have hM0 (p : Space) : 0 ≤ M p := by dsimp [M]; exact mul_nonneg (mul_nonneg (by norm_num) hB) (hn p)
  have hL0 (p : Space) : 0 ≤ L p := by dsimp [L]; exact mul_nonneg (mul_nonneg hC.le (hn p)) (add_nonneg (norm_nonneg _) hB)
  have hMi : Integrable M := (momentumWeight_integrable W).const_mul (2*B)
  intro ε hε
  obtain ⟨δ,hδ,hmod⟩ := integral_min_modulus M L hM hL hM0 hL0 hMi ε hε
  refine ⟨δ,hδ,?_⟩
  intro N s t hs ht hst x
  have htime (r : ℝ) (hr : r ∈ Set.Icc 0 H) : r ∈ times T := ⟨hr.1,hr.2.trans_lt hHT⟩
  have hval (r : ℝ) (hr : r ∈ Set.Icc 0 H) (p : Space) : |f N r (x,p)| ≤ B*momentumWeight W p := by
    have ha : |f N r (x,p)| ≤ firstOrderSize (f N r) (x,p) := by
      dsimp [firstOrderSize]
      have hx : 0 ≤ ∑ i : Fin 3, |fderiv ℝ (f N r) (x,p) (basis i,0)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have hp : 0 ≤ ∑ i : Fin 3, |fderiv ℝ (f N r) (x,p) (0,basis i)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      linarith
    exact (ha.trans (hw N r hr (x,p))).trans (by
      unfold transportedWeight
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (spatial_weight_le_one W _) (hn p)).trans_eq (one_mul _)) hB)
  have hpt (p : Space) : |f N s (x,p)-f N t (x,p)| ≤ min (M p) (|s-t| *L p) := by
    apply le_min
    · exact (abs_sub _ _).trans (by dsimp [M]; linarith [hval s hs p,hval t ht p])
    · have hh := hphase (g N) (f N) (hf N) (hw N) (he N) s t hs ht x p
      exact hh.trans_eq (by dsimp [L]; ring)
  have hki : Integrable (fun p => min (M p) (|s-t| *L p)) := by
    apply hMi.mono' ((hM.min (continuous_const.mul hL)).aestronglyMeasurable)
    filter_upwards [] with p
    change |min (M p) (|s-t| * L p)| ≤ M p
    rw [abs_of_nonneg (le_min (hM0 p) (mul_nonneg (abs_nonneg _) (hL0 p)))]
    exact min_le_left _ _
  have hsi := (hf N).density_integrable s (htime s hs) x
  have hti := (hf N).density_integrable t (htime t ht) x
  calc
    |density (f N) s x-density (f N) t x| = |∫ p : Space, f N s (x,p)-f N t (x,p)| := by
      rw [integral_sub hsi hti]
      rfl
    _ ≤ ∫ p : Space, |f N s (x,p)-f N t (x,p)| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun p : Space => f N s (x,p)-f N t (x,p))
    _ ≤ ∫ p : Space, min (M p) (|s-t| *L p) := integral_mono (hsi.sub hti).norm hki hpt
    _ < ε := hmod (s-t) hst
end HFM.Evolution.CutoffUniform
#print axioms HFM.Evolution.CutoffUniform.density_time_modulus


namespace HFM.Evolution.CutoffUniform
open HFM.F03Field HFM.F05WeightLogDisplacement
private theorem power_weight_shift (α b : ℝ) (hα : 1 < α) (hb : 3 < b) :
    ∃ D : ℝ, 0 < D ∧ ∀ h : Space, ‖h‖ ≤ 1 → ∀ x : Space,
      bracket (x+h)^(-α) ≤ D*bracket x^(-α) := by
  let A : Weights := ⟨α,b,0,hα,hb,le_rfl⟩
  obtain ⟨K,hK,hw⟩ := phaseWeight_displacement A
  refine ⟨Real.exp K,Real.exp_pos _,?_⟩
  intro h hh x
  have he := hw (x,(0:Space)) ((x+h),(0:Space))
  have hnorm : ‖((x+h,0) : Phase)-(x,0)‖ = ‖h‖ := by simp [Prod.norm_def]
  rw [hnorm] at he
  have he' : bracket (x+h)^(-α) ≤ Real.exp (K*‖h‖)*bracket x^(-α) := by
    simpa [phaseWeight,spatialWeight,momentumWeight,A,gamma,bracket,logWeight] using he
  exact he'.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by nlinarith)) (by unfold bracket; positivity))

private theorem abstract_field_modulus
    (W : Weights) (H M G : ℝ) (hM : 0 ≤ M) (hG : 0 ≤ G)
    (ρ : ℕ → ℝ → Space → ℝ)
    (hρ : ∀ N t, t ∈ Set.Icc 0 H → ContDiff ℝ 1 (ρ N t) ∧
      (∀ x, ‖fderiv ℝ (ρ N t) x‖ ≤ G) ∧
      (∀ x, |ρ N t x| ≤ M*bracket x^(-HFM.F05.densityExponent W)))
    (hmod : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ N s t, s ∈ Set.Icc 0 H → t ∈ Set.Icc 0 H → |s-t| < δ →
        ∀ x, |ρ N s x-ρ N t x| < η) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ N s t, s ∈ Set.Icc 0 H → t ∈ Set.Icc 0 H → ∀ x y : Space,
      |s-t|+‖x-y‖ < δ →
      ‖fderiv ℝ (field (ρ N s)) x-fderiv ℝ (field (ρ N t)) y‖ < ε := by
  let α : ℝ := HFM.F05.densityExponent W
  have hα : 1 < α := by
    have hm : 1 < min W.a 3 := lt_min W.a_gt (by norm_num)
    dsimp [α,HFM.F05.densityExponent]
    linarith
  let β : ℝ := (1+α)/2
  have hβ : 1 < β := by dsimp [β]; linarith
  have hβα : β < α := by dsimp [β]; linarith
  let A : Weights := ⟨β,W.b,0,hβ,W.b_gt,le_rfl⟩
  obtain ⟨D,hD,hshift⟩ := power_weight_shift α W.b hα W.b_gt
  obtain ⟨C,hC,hfield⟩ := field_gradient_difference_bound A G hG
  have hbr (x : Space) : 1 ≤ bracket x := by
    unfold bracket
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg ‖x‖]
  have hpow (x : Space) : bracket x^(-α) ≤ bracket x^(-β) :=
    Real.rpow_le_rpow_of_exponent_le (hbr x) (neg_le_neg hβα.le)
  intro ε hε
  let a : ℝ := min 1 (ε/(4*C))
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have ha1 : a ≤ 1 := min_le_left _ _
  have hCa : C*a ≤ ε/4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*C)).mp (min_le_right 1 (ε/(4*C)))
    dsimp [a]
    nlinarith
  let d : ℝ := ε/(4*C*(1+|Real.log a|))
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨η,hη,hinterp⟩ := weighted_interpolation α β (M*(1+D)) d hβα (by linarith) (by positivity) hd
  obtain ⟨δ₀,hδ₀,htime⟩ := hmod (η/2) (by positivity)
  let δ : ℝ := min 1 (min δ₀ (η/(2*(G+1))))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min hδ₀ (by positivity))
  refine ⟨δ,hδ,?_⟩
  intro N s t hs ht x y hxy
  let h : Space := y-x
  have hhn : ‖h‖ = ‖x-y‖ := norm_sub_rev y x
  have hh : ‖h‖ ≤ 1 := by
    have hh' : ‖x-y‖ < δ := lt_of_le_of_lt (by linarith [abs_nonneg (s-t)]) hxy
    rw [hhn]
    exact (hh'.trans_le (min_le_left _ _)).le
  have hst : |s-t| < δ₀ := by
    exact (lt_of_le_of_lt (by linarith [norm_nonneg (x-y)]) hxy).trans_le
      ((min_le_right _ _).trans (min_le_left _ _))
  have hhh : G*‖h‖ ≤ η/2 := by
    have hn : ‖h‖ < η/(2*(G+1)) := by
      rw [hhn]
      exact (lt_of_le_of_lt (by linarith [abs_nonneg (s-t)]) hxy).trans_le
        ((min_le_right _ _).trans (min_le_right _ _))
    have hv := (lt_div_iff₀ (by positivity : 0 < 2*(G+1))).mp hn
    nlinarith [norm_nonneg h]
  have hregS := hρ N s hs
  have hregT := hρ N t ht
  let τ : Space → ℝ := fun z => ρ N t (z+h)
  have hτc : ContDiff ℝ 1 τ := hregT.1.comp (contDiff_id.add contDiff_const)
  have hτd (z : Space) : fderiv ℝ τ z = fderiv ℝ (ρ N t) (z+h) := by
    have hh := ((hregT.1.differentiable (by norm_num)) (z+h)).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const h)
    simpa [τ,Function.comp_def] using hh.fderiv
  have hτG (z : Space) : ‖fderiv ℝ τ z‖ ≤ G := by rw [hτd]; exact hregT.2.1 _
  have hτenv (z : Space) : |τ z| ≤ (M*D)*bracket z^(-α) := by
    exact (hregT.2.2 (z+h)).trans ((mul_le_mul_of_nonneg_left (hshift h hh z) hM).trans_eq (by ring))
  have hcontrolS : DensityControl A M (ρ N s) := by
    refine ⟨hM,hregS.1,?_,⟨G,?_⟩⟩
    · intro z
      simpa [A,spatialWeight] using (hregS.2.2 z).trans (mul_le_mul_of_nonneg_left (hpow z) hM)
    · rintro _ ⟨z,rfl⟩
      exact hregS.2.1 z
  have hcontrolT : DensityControl A (M*D) τ := by
    refine ⟨by positivity,hτc,?_,⟨G,?_⟩⟩
    · intro z
      simpa [A,spatialWeight] using (hτenv z).trans (mul_le_mul_of_nonneg_left (hpow z) (by positivity : 0 ≤ M*D))
    · rintro _ ⟨z,rfl⟩
      exact hτG z
  have hdiff (z : Space) : |ρ N s z-τ z| ≤ d*spatialWeight A z := by
    have hq : |ρ N s z-τ z| ≤ η := by
      have hspt := htime N s t hs ht hst z
      have hxpt := (convex_univ : Convex ℝ (Set.univ : Set Space)).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => (hregT.1.differentiable (by norm_num)) z) (fun z _ => hregT.2.1 z)
        (Set.mem_univ z) (Set.mem_univ (z+h))
      have hxt : |ρ N t z-τ z| ≤ G*‖h‖ := by
        simpa [τ,Real.norm_eq_abs,abs_sub_comm] using hxpt
      exact (abs_sub_le (ρ N s z) (ρ N t z) (τ z)).trans (by linarith)
    have hqdec (z : Space) : |ρ N s z-τ z| ≤ (M*(1+D))*bracket z^(-α) := by
      exact (abs_sub _ _).trans ((add_le_add (hregS.2.2 z) (hτenv z)).trans_eq (by ring))
    have hglobal : ∀ z, |ρ N s z-τ z| ≤ η := by
      intro z
      have hspt := htime N s t hs ht hst z
      have hxpt := (convex_univ : Convex ℝ (Set.univ : Set Space)).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => (hregT.1.differentiable (by norm_num)) z) (fun z _ => hregT.2.1 z)
        (Set.mem_univ z) (Set.mem_univ (z+h))
      have hxt : |ρ N t z-τ z| ≤ G*‖h‖ := by
        simpa [τ,Real.norm_eq_abs,abs_sub_comm] using hxpt
      exact (abs_sub_le (ρ N s z) (ρ N t z) (τ z)).trans (by linarith)
    simpa [A,spatialWeight] using hinterp (fun z => ρ N s z-τ z) hglobal hqdec z
  have hgs : gradientNorm (ρ N s) ≤ G := csSup_le (Set.range_nonempty _) (by
    rintro _ ⟨z,rfl⟩; exact hregS.2.1 z)
  have hgt : gradientNorm τ ≤ G := csSup_le (Set.range_nonempty _) (by
    rintro _ ⟨z,rfl⟩; exact hτG z)
  have hv := hfield M (M*D) (ρ N s) τ hcontrolS hcontrolT hgs hgt d hd.le hdiff a ha ha1 x
  have htrans : fderiv ℝ (field τ) x = fderiv ℝ (field (ρ N t)) y := by
    have hh := field_derivative_translation (ρ N t) h
      ((field_principal_value A M (ρ N t) (by
        refine ⟨hM,hregT.1,?_,⟨G,?_⟩⟩
        · intro z
          simpa [A,spatialWeight] using (hregT.2.2 z).trans (mul_le_mul_of_nonneg_left (hpow z) hM)
        · rintro _ ⟨z,rfl⟩; exact hregT.2.1 z)).1.differentiable (by norm_num)) x
    simpa [τ,h] using hh
  rw [htrans] at hv
  have hterm : C*(1+|Real.log a|)*d = ε/4 := by dsimp [d]; field_simp
  exact hv.trans_lt (by rw [hterm]; linarith)
end HFM.Evolution.CutoffUniform
#print axioms HFM.Evolution.CutoffUniform.abstract_field_modulus

namespace HFM.Evolution.CutoffUniform
/-- Exact reviewed contract, in a temporary candidate namespace. -/
theorem uniform_field_derivative_modulus
    (W : Weights) (T H B : ℝ) (hH : 0 ≤ H) (hHT : H < T) (hB : 0 ≤ B)
    (g : ℕ → Phase → ℝ) (f : ℕ → Distribution)
    (hf : ∀ N : ℕ, LocalClassical W .nonrelativistic (g N) T (f N))
    (hweighted : ∀ (N : ℕ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) H → ∀ z : Phase,
      firstOrderSize (f N t) z ≤ B * transportedWeight W .nonrelativistic t z)
    (hfield : ∀ (N : ℕ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) H → ∀ x : Space,
      ‖electricField (f N) t x‖ ≤ B) :
    ∀ R ε : ℝ, 0 ≤ R → 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (N : ℕ) (s t : ℝ), s ∈ Set.Icc (0 : ℝ) H →
        t ∈ Set.Icc (0 : ℝ) H → ∀ x y : Space,
        ‖x‖ ≤ R → ‖y‖ ≤ R → |s-t| + ‖x-y‖ < δ →
        ‖spatialFieldDerivative (f N) s x -
          spatialFieldDerivative (f N) t y‖ < ε := by
  obtain ⟨M,G,hM,hG,hprofiles⟩ := density_profiles W T H B hH hHT hB g f hf hweighted
  have htime := density_time_modulus W T H B hHT hB g f hf hweighted hfield
  have hjoint := abstract_field_modulus W H M G hM hG
    (fun N t => density (f N) t) hprofiles htime
  intro R ε hR hε
  obtain ⟨δ,hδ,hmod⟩ := hjoint ε hε
  refine ⟨δ,hδ,?_⟩
  intro N s t hs ht x y hx hy hxy
  exact hmod N s t hs ht x y hxy
end HFM.Evolution.CutoffUniform
#print axioms HFM.Evolution.CutoffUniform.uniform_field_derivative_modulus
