import HFM.Revised.Numbered.Field
import HFM.Revised.Numbered.Flows
import HFM.Revised.Margin

/-!
# arXiv:2611.01004v3, pp. 49–50. Removing just the spatial cutoff

This checks the approximating family in the manuscript, with arbitrary
real radii tending to infinity. Only χ(|x|/N) multiplies the data.

The proof adapts arguments from the supplied HFM/Revised files Approximation,
Extraction, Extracted, SlicePackage, FieldLimitTools, TrajectoryTransport and
Margin. We use their revised C¹ solution class throughout. No C¹ regularity
of the charge density or weighted decay of the initial derivatives is assumed.
The uniform slab bound is the stronger consequence of Proposition 6.2 from
Numbered/Uniform, whose own proof does use double cutoffs.
-/
noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology ENNReal
open HFM.Evolution HFM.Evolution.Remaining
namespace HFM.Revised.V3Single
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

/-! The electrostatic derivative modulus below requires Hölder control of
the densities, with no density derivative assumption. Normalize their
difference by r, use a common spatial profile of exponent (1+a)/2,
and reduce the Hölder exponent from β to β/2 before applying Lemma 2.1. -/

private theorem scaled_holder (β H r δ : ℝ) (hr : 0 < r) (hd : δ ≤ r^2)
    (ρ σ : Space → ℝ) (hρ : F03Field.HolderControl β H ρ)
    (hσ : F03Field.HolderControl β H σ) (hs : ∀ x, |ρ x - σ x| ≤ δ) :
    F03Field.HolderControl (β/2) (2*(H+1)) (fun x => (ρ x - σ x)/r) := by
  have hH := hρ.1
  refine ⟨by positivity,?_⟩
  intro x y
  rw [← sub_div,abs_div,abs_of_pos hr,div_le_iff₀ hr]
  let d := ‖x-y‖^(β/2)
  have hn : 0 ≤ d := Real.rpow_nonneg (norm_nonneg _) _
  have deq : ‖x-y‖^β = d*d := by
    unfold d
    rw [← sq,← Real.rpow_mul_natCast (norm_nonneg _)]
    norm_num
  have hx := abs_sub (ρ x-σ x) (ρ y-σ y)
  have he : |ρ x-σ x-(ρ y-σ y)| ≤ 2*H*(d*d) := by
    rw [show ρ x-σ x-(ρ y-σ y) = (ρ x-ρ y)-(σ x-σ y) by ring, ← deq]
    linarith [abs_sub (ρ x-ρ y) (σ x-σ y),hρ.2 x y,hσ.2 x y]
  change |ρ x-σ x-(ρ y-σ y)| ≤ 2*(H+1)*d*r
  rcases le_total d r with h|h
  · calc
      _ ≤ 2*H*(d*d) := he
      _ ≤ 2*(H+1)*(d*r) := by gcongr; linarith
      _ = _ := by ring
  · calc
      _ ≤ 2*(r*r) := by nlinarith [hs x,hs y]
      _ ≤ 2*(H+1)*(d*r) := by gcongr; linarith
      _ = _ := by ring

private theorem holder_cont {β H : ℝ} (hβ : 0 < β) {ρ : Space → ℝ}
    (h : F03Field.HolderControl β H ρ) : Continuous ρ := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hlim : Continuous (fun y : Space => H*‖y-x‖^β) := by
    fun_prop (disch := exact hβ.le)
  have hzero : Tendsto (fun y : Space => H*‖y-x‖^β) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self,norm_zero,Real.zero_rpow hβ.ne',mul_zero] using hlim.tendsto x
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun y => by rw [Real.dist_eq]; exact h.2 y x) hzero

private theorem small_coefficient (K p eta : ℝ) (hp : 0 < p) (he : 0 < eta) :
    ∃ delta : ℝ, 0 < delta ∧ K * delta ^ p < eta := by
  have hc : ContinuousAt (fun d : ℝ => K * d ^ p) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 p (Or.inr hp.le))
  have ht : Tendsto (fun d : ℝ => K * d ^ p) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, Real.zero_rpow hp.ne', mul_zero] using hc
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp ht eta he)
  refine ⟨r/2, by positivity, ?_⟩
  have hd : dist (r/2) (0:ℝ) < r := by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith
  exact (le_abs_self _).trans_lt (by simpa [Real.dist_eq,sub_zero] using h hd)

theorem holder_field_modulus (W : Exponents) (β M H : ℝ)
    (hb0 : 0 < β) (hb1 : β < 1) (hM : 0 ≤ M) (hH : 0 ≤ H) :
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ ρ σ : Space → ℝ,
        (∀ y, |ρ y| ≤ M*HFM.spatialWeight W.legacy y) →
        (∀ y, |σ y| ≤ M*HFM.spatialWeight W.legacy y) →
        F03Field.HolderControl β H ρ → F03Field.HolderControl β H σ →
        Differentiable ℝ (F03Field.field ρ) → Differentiable ℝ (F03Field.field σ) →
        (∀ x, Integrable (fun y => ρ y • coulomb (x-y))) →
        (∀ x, Integrable (fun y => σ y • coulomb (x-y))) →
        (∀ x, |ρ x - σ x| ≤ δ) → ∀ x, ‖fderiv ℝ (F03Field.field ρ) x -
          fderiv ℝ (F03Field.field σ) x‖ ≤ η := by
  intro η hη
  let V : Exponents := ⟨(1+W.a)/2,W.b,by linarith [W.a_gt], W.b_gt⟩
  let θ := ((1+W.a)/2)/W.a
  have ha : 0 < W.a := by linarith [W.a_gt]
  have ht : 0 < θ := div_pos (by linarith [W.a_gt]) ha
  have ht1 : θ < 1 := (div_lt_one ha).mpr (by linarith [W.a_gt])
  let R := HFM.spatialProfile V.legacy
  obtain ⟨_,hn,hdec,hint,hsp⟩ := HFM.spatialProfile_properties V.legacy
  let J := 4 * Real.pi * (∫ r in Set.Ici (0:ℝ), R r)
  have hJ : 0 ≤ J := mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_Ici hn (μ := volume))
  have hb : 0 < β/2 := by linarith
  obtain ⟨C,hC,hbound⟩ := Numbered.lemma_2_1 (β/2) (R 0) J hb
    (by linarith) (hn 0 (Set.mem_Ici.mpr le_rfl)) hJ
  let L := C*(1+Real.log (1+2*(H+1)))
  have hL : 0 < L := by
    have := Real.log_nonneg (show 1 ≤ 1+2*(H+1) by linarith)
    unfold L
    positivity
  let r := η/L
  have hr : 0 < r := div_pos hη hL
  obtain ⟨e,he,he'⟩ := small_coefficient ((2*M)^θ) (1-θ) r (by linarith) hr
  let δ := min e (r^2)
  have hd : 0 < δ := lt_min he (by positivity)
  refine ⟨δ,hd,?_⟩
  intro ρ σ hρ hσ hhρ hhσ hdρ hdσ hiρ hiσ hs x
  let u := fun y => (ρ y-σ y)/r
  have h1 : ∀ y, |ρ y-σ y| ≤ 2*M*bracket y^(-W.a) := by
    intro y
    have h1 := hρ y
    have h2 := hσ y
    simp only [HFM.spatialWeight, Exponents.legacy, neg_zero,Real.rpow_zero,mul_one] at h1 h2
    linarith [abs_sub (ρ y) (σ y)]
  have h2 := density_envelope_interpolation W.a θ (2*M) e (fun y => ρ y-σ y) ha ht ht1
    (by positivity) he.le h1 (fun y => (hs y).trans (min_le_left _ _))
  have hu : ∀ y, |u y| ≤ R ‖y‖ := by
    intro y
    have hex : θ*W.a = (1+W.a)/2 := div_mul_cancel₀ _ ha.ne'
    have hk : R ‖y‖ = bracket y ^ (-(θ*W.a)) := by
      unfold R
      rw [hsp]
      simp [HFM.spatialWeight,V,Exponents.legacy,hex]
    rw [hk]
    unfold u
    rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,mul_comm]
    exact (h2 y).trans (mul_le_mul_of_nonneg_right he'.le
      (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
  have hhold := scaled_holder β H r δ hr (min_le_right _ _) ρ σ hhρ hhσ hs
  obtain ⟨hc1,hf⟩ := hbound R hn hdec hint le_rfl le_rfl (2*(H+1)) u
    (holder_cont hb hhold) hhold hu
  have heq : F03Field.field ρ - F03Field.field σ = fun y => r • F03Field.field u y := by
    funext z
    simp only [Pi.sub_apply,F03Field.field]
    rw [← integral_sub (hiρ z) (hiσ z), ← integral_smul]
    apply integral_congr_ae
    filter_upwards [] with y
    rw [smul_smul,← sub_smul,show r*u y = ρ y-σ y from mul_div_cancel₀ _ hr.ne']
  have hdeq : fderiv ℝ (F03Field.field ρ) x - fderiv ℝ (F03Field.field σ) x =
      r • fderiv ℝ (F03Field.field u) x := by
    rw [← fderiv_sub (hdρ x) (hdσ x),heq]
    exact fderiv_const_smul (hc1.differentiable (by norm_num) x) r
  rw [hdeq,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  exact (mul_le_mul_of_nonneg_left (hf x) hr.le).trans_eq
    (show r*L=η from div_mul_cancel₀ _ hL.ne')

theorem holder_field_cauchy (W : Exponents)
    (beta M H R : ℝ) (hb0 : 0 < beta) (hb1 : beta < 1)
    (hM : 0 ≤ M) (hH : 0 ≤ H)
    (rho : ℕ → ℝ → Space → ℝ) (r : ℝ → Space → ℝ)
    (hc : ∀ n t, t ∈ Set.Icc 0 R → ∀ y, |rho n t y| ≤ M*HFM.spatialWeight W.legacy y)
    (hh : ∀ n t, t ∈ Set.Icc 0 R → F03Field.HolderControl beta H (rho n t))
    (hd : ∀ n t, t ∈ Set.Icc 0 R → Differentiable ℝ (F03Field.field (rho n t)))
    (hi : ∀ n t, t ∈ Set.Icc 0 R → ∀ x, Integrable (fun y => rho n t y • coulomb (x-y)))
    (hu : TendstoUniformlyOn (fun n (q : ℝ × Space) => rho n q.1 q.2)
      (fun q => r q.1 q.2) atTop (slab R)) :
    ∀ eta : ℝ, 0 < eta → ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n →
      ∀ q ∈ slab R, ‖fderiv ℝ (F03Field.field (rho m q.1)) q.2 -
        fderiv ℝ (F03Field.field (rho n q.1)) q.2‖ < eta := by
  intro eta heta
  obtain ⟨delta,hdelta,hmod⟩ := holder_field_modulus W beta M H hb0 hb1 hM hH (eta/2) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hu (delta/2) (by positivity))
  refine ⟨N,?_⟩
  intro m n hm hn q hq
  have hdiff (x : Space) : |rho m q.1 x-rho n q.1 x| ≤ delta := by
    have h1 := hN m hm (q.1,x) hq
    have h2 := hN n hn (q.1,x) hq
    rw [Real.dist_eq] at h1 h2
    have h3 := abs_sub_le (rho m q.1 x) (r q.1 x) (rho n q.1 x)
    dsimp only at h1 h2
    have h1a : |rho m q.1 x-r q.1 x| < delta/2 := by simpa only [abs_sub_comm] using h1
    linarith
  exact (hmod (rho m q.1) (rho n q.1) (hc m q.1 hq) (hc n q.1 hq)
    (hh m q.1 hq) (hh n q.1 hq) (hd m q.1 hq) (hd n q.1 hq)
    (hi m q.1 hq) (hi n q.1 hq) hdiff q.2).trans_lt (by linarith)

/-! The original single spatial cutoff, (6.4) and (6.32). -/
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

private theorem datum_le_value_bound (W : Exponents) (f₀ : Phase → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hval : ∀ z, |f₀ z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2)
    (z : Phase) : |f₀ z| ≤ B := by
  have hbr (x : Space) : 1 ≤ bracket x := by
    unfold bracket
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg ‖x‖]
  have hx : spatialWeight W z.1 ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (hbr _) (by linarith [W.a_gt])
  have hv : momentumWeight W z.2 ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (hbr _) (by linarith [W.b_gt])
  have hv0 : 0 ≤ momentumWeight W z.2 := Real.rpow_nonneg (by unfold gamma bracket; positivity) _
  exact (hval z).trans ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hB hx) hv0).trans (mul_le_of_le_one_right hB hv))

theorem cutoff_data_bounds (W : Exponents) (χ : Cutoff) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀) :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ ∀ N : ℝ, 1 ≤ N →
      (∀ z, |truncatedData χ f₀ N z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) ∧
      (∀ z, ‖fderiv ℝ (truncatedData χ f₀ N) z‖ ≤ D) := by
  obtain ⟨B,hB,hval⟩ := h₀.2.2.1
  obtain ⟨D,hD,hder⟩ := h₀.2.2.2
  obtain ⟨K,hK⟩ := radial_lip χ
  refine ⟨B,D+B*K,hB,by positivity,?_⟩
  intro N hN
  have hp : 0 < N := by linarith
  let r (z : Phase) := χ.chi (‖z.1‖ / N)
  have hs : ContDiff ℝ 1 r := NRAssembly.Active64.radial_c1_revised χ (χ.smooth.of_le (by simp)) N hp
  have hn (z : Phase) : 0 ≤ r z := χ.nonneg _ (div_nonneg (norm_nonneg _) hp.le)
  have hl (z : Phase) : r z ≤ 1 := χ.le_one _ (div_nonneg (norm_nonneg _) hp.le)
  have hfv := datum_le_value_bound W f₀ B hB hval
  change (∀ z, |(r*f₀) z| ≤ _) ∧ (∀ z, ‖fderiv ℝ (r*f₀) z‖ ≤ _)
  constructor
  · intro z
    rw [Pi.mul_apply,abs_mul,abs_of_nonneg (hn z)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hl z)).trans (hval z)
  · intro z
    rw [fderiv_mul (hs.differentiable one_ne_zero z) (h₀.1.differentiable one_ne_zero z)]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hn z)]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (hl z)).trans (hder z))
      (mul_le_mul (hfv z) (norm_fderiv_le_of_lipschitz ℝ (hK N hN)) (norm_nonneg _) hB)

/-- The uniform bound (6.32) is valid for every real N ≥ 1. -/
theorem eq_6_32 (W : Exponents) (χ : Cutoff) (f₀ : Phase → ℝ) (h₀ : InitialData W f₀)
    (T : ℝ) (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ∀ f : Distribution,
      GlobalClassical W .nonrelativistic (truncatedData χ f₀ N) f →
      (∀ t ∈ Set.Icc 0 T, ∀ z, |f t z| ≤ C*solutionWeight W .nonrelativistic t z ∧
         ‖fderiv ℝ (f t) z‖ ≤ C) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x, ‖electricField f t x‖ ≤ C ∧
         ‖spatialFieldDerivative f t x‖ ≤ C) := by
  obtain ⟨B,D,hB,hD,h⟩ := cutoff_data_bounds W χ f₀ h₀
  obtain ⟨C,hC,hc⟩ := Numbered.proposition_6_2_bounds W B D T hB hD hT.le
  refine ⟨C,hC,?_⟩
  intro N hN f hf
  exact hc _ (spatial_cutoff_initial W χ f₀ h₀ N hN) (h N hN).1 (h N hN).2
    (T+1) (by linarith) f (global_open_restrict hf _ (by linarith))

theorem spatial_agreement (χ : Cutoff) (f₀ : Phase → ℝ) (r : ℕ → ℝ)
    (hr : ∀ n, 1 ≤ r n) (hrTop : Tendsto r atTop atTop) :
    ∀ K : Set Phase, IsCompact K → ∃ N : ℕ, ∀ n, N ≤ n → ∀ z ∈ K,
      truncatedData χ f₀ (r n) z = f₀ z := by
  intro K hK
  obtain ⟨R,_,hbound⟩ := hK.isBounded.exists_pos_norm_lt
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hrTop.eventually (eventually_ge_atTop R))
  refine ⟨N,?_⟩
  intro n hn z hz
  have hp : 0 < r n := lt_of_lt_of_le zero_lt_one (hr n)
  have hle : ‖z.1‖ ≤ r n := (norm_fst_le z).trans ((hbound z hz).le.trans (hN n hn))
  have hχ := χ.one _ ⟨div_nonneg (norm_nonneg _) hp.le,(div_le_one hp).mpr hle⟩
  simp only [truncatedData,hχ,one_mul]

/-! Equicontinuity and extraction for the revised solution class. -/
theorem phase_slice_lipschitz (W : Exponents) (d : Dynamics)
    (a : Phase → ℝ) (f : Distribution) (hf : GlobalClassical W d a f)
    (t C : ℝ) (ht : 0 ≤ t)
    (hg : ∀ z, ‖fderiv ℝ (f t) z‖ ≤ C) :
    ∀ z w, |f t z - f t w| ≤ C * ‖z-w‖ := by
  have hc : ContDiff ℝ 1 (f t) :=
    hf.c1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ht)
  intro z w
  have h := (convex_univ : Convex ℝ (Set.univ : Set Phase)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hc.differentiable (by norm_num) x)
    (fun x _ => hg x) (Set.mem_univ w) (Set.mem_univ z)
  simpa only [Real.norm_eq_abs] using h


theorem time_slice_lipschitz (W : Exponents) (d : Dynamics)
    (a : Phase → ℝ) (f : Distribution) (hf : GlobalClassical W d a f)
    (S C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hg : ∀ t ∈ Set.Icc 0 S, ∀ z, ‖fderiv ℝ (f t) z‖ ≤ C)
    (he : ∀ t ∈ Set.Icc 0 S, ∀ x, ‖electricField f t x‖ ≤ C)
    (z : Phase) (hz : ‖z‖ ≤ R) :
    ∀ t u, t ∈ Set.Icc 0 S → u ∈ Set.Icc 0 S →
      |f t z - f u z| ≤ C*(R+1+C)*|t-u| := by
  have hd (r : ℝ) (hr : r ∈ Set.Icc 0 S) :
      HasDerivWithinAt (fun u => f u z)
        (-fderiv ℝ (f r) z (velocity d z.2,electricField f r z.1)) (Set.Icc 0 S) r := by
    have hc1 : ContDiffOn ℝ 1 (fun u : ℝ => f u z) (Set.Ici 0) :=
      hf.c1.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun u hu => hu)
    have hdt := ((hc1.differentiableOn (by norm_num)) r hr.1).hasDerivWithinAt
    have hpde := hf.vlasov r hr.1 z.1 z.2
    rw [hdt.derivWithin (uniqueDiffOn_Ici 0 r hr.1)] at hpde
    have hid : derivWithin (fun u => f u z) (Set.Ici 0) r =
        -fderiv ℝ (f r) z (velocity d z.2,electricField f r z.1) := by linarith
    exact (hdt.congr_deriv hid).mono (fun u hu => hu.1)
  have hv : ‖velocity d z.2‖ ≤ R+1 := by
    cases d
    · have h := (HFM.Evolution.Complete53.velocity_norm_lt_one z.2).le
      exact h.trans (by linarith)
    · change ‖z.2‖ ≤ R+1
      exact (norm_snd_le z).trans (by linarith)
  have hb (r : ℝ) (hr : r ∈ Set.Icc 0 S) :
      ‖-fderiv ℝ (f r) z (velocity d z.2,electricField f r z.1)‖ ≤ C*(R+1+C) := by
    rw [norm_neg]
    apply ((fderiv ℝ (f r) z).le_opNorm _).trans
    apply mul_le_mul (hg r hr z) _ (norm_nonneg _) hC
    rw [Prod.norm_def]
    exact max_le (hv.trans (by linarith)) ((he r hr z.1).trans (by linarith))
  intro t u ht hu
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc 0 S) hu ht

theorem vlasov_compact_equicontinuity (W : Exponents) (d : Dynamics)
    (S C : ℝ) (_hS : 0 < S) (hC : 0 ≤ C)
    (a : ℕ → Phase → ℝ) (f : ℕ → Distribution)
    (hf : ∀ n, GlobalClassical W d (a n) (f n))
    (_hv : ∀ n t, t ∈ Set.Icc 0 S → ∀ z, |f n t z| ≤ C)
    (hg : ∀ n t, t ∈ Set.Icc 0 S → ∀ z, ‖fderiv ℝ (f n t) z‖ ≤ C)
    (he : ∀ n t, t ∈ Set.Icc 0 S → ∀ x, ‖electricField (f n) t x‖ ≤ C) :
    ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ n t u, t ∈ Set.Icc 0 S → u ∈ Set.Icc 0 S →
      ∀ z w : Phase, ‖z‖ ≤ R → ‖w‖ ≤ R →
        |f n t z - f n u w| ≤ L * (|t-u| + ‖z-w‖) := by
  intro R hR
  refine ⟨C*(R+1+C)+C, by positivity, ?_⟩
  intro n t u ht hu z w hz _hw
  have htime := time_slice_lipschitz W d (a n) (f n) (hf n) S C R hC hR
    (hg n) (he n) z hz t u ht hu
  have hspace := phase_slice_lipschitz W d (a n) (f n) (hf n) u C hu.1
    (hg n u hu) z w
  have htri := abs_sub_le (f n t z) (f n u z) (f n u w)
  nlinarith [abs_nonneg (t-u), norm_nonneg (z-w), mul_nonneg (show 0 ≤ C*(R+1+C) by positivity) (norm_nonneg (z-w)), mul_nonneg hC (abs_nonneg (t-u))]

theorem extract_family (W : Exponents) (d : Dynamics)
    (a : ℕ → Phase → ℝ) (R : ℝ) (hR : 0 < R)
    (f : ℕ → Distribution) (hf : ∀ n, GlobalClassical W d (a n) (f n))
    (C : ℝ) (hC : 0 ≤ C)
    (hvalue : ∀ n t, t ∈ Set.Icc 0 R → ∀ z,
      |f n t z| ≤ C * solutionWeight W d t z)
    (hgrad : ∀ n t, t ∈ Set.Icc 0 R → ∀ z,
      ‖fderiv ℝ (f n t) z‖ ≤ C)
    (hfield : ∀ n t, t ∈ Set.Icc 0 R → ∀ x,
      ‖electricField (f n) t x‖ ≤ C ∧
      ‖spatialFieldDerivative (f n) t x‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Distribution,
      ContinuousOn (fun q : ℝ × Phase => g q.1 q.2) {q | q.1 ∈ Set.Icc 0 R} ∧
      (∀ t ∈ Set.Icc 0 R, ∀ z, Tendsto (fun n => f (φ n) t z) atTop (𝓝 (g t z))) ∧
      (∀ t ∈ Set.Icc 0 R, ∀ z, 0 ≤ g t z) ∧
      (∀ t ∈ Set.Icc 0 R, ∀ z, |g t z| ≤ C*solutionWeight W d t z) ∧
      (∀ K : Set (ℝ × Phase), IsCompact K → K ⊆ {q | q.1 ∈ Set.Icc 0 R} →
        TendstoUniformlyOn (fun n (q : ℝ × Phase) => f (φ n) q.1 q.2)
          (fun q => g q.1 q.2) atTop K) := by
  have hw : ∀ t z, solutionWeight W d t z ≤ 1 := by
    have hb (x : Space) : 1 ≤ bracket x := by
      unfold bracket
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])
    have hx (x : Space) : spatialWeight W x ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hb x) (by linarith [W.a_gt])
    have hp (p : Space) : momentumWeight W p ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hb p) (by linarith [W.b_gt])
    intro t z
    cases d <;> dsimp [solutionWeight] <;>
      exact mul_le_one₀ (hx _) (Real.rpow_nonneg (show 0 ≤ gamma z.2 from Real.sqrt_nonneg _) _) (hp _)
  have hv : ∀ n t, t ∈ Set.Icc 0 R → ∀ z, |f n t z| ≤ C := by
    intro n t ht z
    exact (hvalue n t ht z).trans (mul_le_of_le_one_right hC (hw t z))
  have hcont (n : ℕ) : ContinuousOn (fun q : ℝ × Phase => f n q.1 q.2)
      {q | q.1 ∈ Set.Icc 0 R} :=
    (hf n).c1.continuousOn.mono (fun q hq => hq.1)
  have heq := vlasov_compact_equicontinuity W d R C hR hC a f hf hv hgrad
    (fun n t ht x => (hfield n t ht x).1)
  obtain ⟨φ,hφ,g,hgc,hconv⟩ := phase_subsequence_extraction R C hR.le hC f hcont hv heq
  have hl (t : ℝ) (ht : t ∈ Set.Icc 0 R) (z : Phase) :
      Tendsto (fun n => f (φ n) t z) atTop (𝓝 (g t z)) := by
    exact (hconv {(t,z)} isCompact_singleton (by intro q hq; have he := Set.mem_singleton_iff.mp hq; subst q; exact ht)).tendsto_at (Set.mem_singleton _)
  refine ⟨φ,hφ,g,hgc,hl,?_,?_,hconv⟩
  · intro t ht z
    exact ge_of_tendsto (hl t ht z) (Eventually.of_forall (fun n => (hf (φ n)).nonneg t ht.1 z))
  · intro t ht z
    exact le_of_tendsto (hl t ht z).abs (Eventually.of_forall (fun n => hvalue (φ n) t ht z))

open Set in
theorem revised_transport (W : Exponents) (d : Dynamics)
    (f₀ : Phase → ℝ) (f : Distribution) (hf : GlobalClassical W d f₀ f)
    (T : ℝ) (Z : ℝ → Phase → Phase)
    (hinit : ∀ z, Z 0 z = z)
    (hZcont : ∀ z, Continuous (fun r => Z r z))
    (htraj : ∀ r, r ∈ Icc 0 T → ∀ z,
      HasDerivAt (fun s => Z s z)
        (velocity d (Z r z).2,electricField f r (Z r z).1) r) :
    ∀ t ∈ Icc 0 T, ∀ z, f t (Z t z) = f₀ z := by
  intro t ht z
  by_cases htz : t = 0
  · subst t
    rw [hinit]
    exact hf.initial z
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htz)
  let u : ℝ → ℝ := fun r => f r (Z r z)
  have hucont : ContinuousOn u (Icc 0 t) := by
    change ContinuousOn ((fun q : ℝ × Phase => f q.1 q.2) ∘ (fun r => (r,Z r z))) (Icc 0 t)
    apply hf.c1.continuousOn.comp
      (continuous_id.prodMk (hZcont z)).continuousOn
    intro r hr
    exact hr.1
  have hdu (r : ℝ) (hr : r ∈ Ioo 0 t) : HasDerivAt u 0 r := by
    let q : ℝ × Phase := (r, Z r z)
    let V : Phase := (velocity d (Z r z).2, electricField f r (Z r z).1)
    have hrT : 0 ≤ r := hr.1.le
    have hn : future ∈ 𝓝 q := by
      apply mem_of_superset ((continuous_fst.tendsto q).eventually
        (Ioi_mem_nhds hr.1))
      intro v hv
      exact le_of_lt (show 0 < v.1 from hv)
    have hj := ((hf.c1 q hrT).contDiffAt hn).differentiableAt (by norm_num)
    let A := fderiv ℝ (fun q : ℝ × Phase => f q.1 q.2) q
    have hA : HasFDerivAt (fun q : ℝ × Phase => f q.1 q.2) A q := hj.hasFDerivAt
    have htime : HasDerivAt (fun s => f s (Z r z)) (A (1,0)) r := by
      exact hA.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r (Z r z)))
    have hspace : HasFDerivAt (f r)
        (A.comp (ContinuousLinearMap.inr ℝ ℝ Phase)) (Z r z) := by
      exact hA.comp (Z r z) (hasFDerivAt_prodMk_right r (Z r z))
    have hsplit : A (1,V) = A (1,0) + fderiv ℝ (f r) (Z r z) V := by
      rw [hspace.fderiv]
      change A (1,V) = A (1,0) + A (0,V)
      rw [← map_add]
      congr 1
      simp
    have hpde := hf.vlasov r hrT (Z r z).1 (Z r z).2
    have hz : A (1,V) = 0 := by
      rw [hsplit]
      rw [← htime.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_of_mem_nhds (Ici_mem_nhds hr.1) : UniqueDiffWithinAt ℝ (Ici 0) r)]
      exact hpde
    have hh := hA.comp_hasDerivAt r ((hasDerivAt_id r).prodMk
      (htraj r ⟨hr.1.le, le_trans hr.2.le ht.2⟩ z))
    change HasDerivAt u (A (1,V)) r at hh
    rw [hz] at hh
    exact hh
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo 0 t).isPreconnected
    (fun r hr => (hdu r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hdu r hr).deriv)
  have hcl : EqOn u (fun _ => c) (Icc 0 t) := by
    apply (show EqOn u (fun _ => c) (Ioo 0 t) from hc).of_subset_closure
      hucont continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo htpos.ne])
  have htval := hcl (right_mem_Icc.mpr htpos.le)
  have hzero := hcl (left_mem_Icc.mpr htpos.le)
  have heq : u t = u 0 := htval.trans hzero.symm
  have hzero : u 0 = f₀ z := by
    change f 0 (Z 0 z) = f₀ z
    rw [hinit]
    exact hf.initial z
  exact heq.trans hzero

/-- Both clauses in (6.33), including the transported integral itself. -/
theorem eq_6_33 (W : Exponents) (R C : ℝ) (hC : 0 ≤ C) :
    ∃ β H : ℝ, β = 1-3/W.b ∧ 0 < β ∧ β < 1 ∧ 0 ≤ H ∧
    ∀ f : Distribution, ∀ t ∈ Set.Icc 0 R, ContDiff ℝ 1 (f t) →
      (∀ z, 0 ≤ f t z) →
      (∀ z, |f t z| ≤ C * solutionWeight W .nonrelativistic t z) →
      (∀ z, ‖fderiv ℝ (f t) z‖ ≤ C) →
      (∀ x, 0 ≤ density f t x ∧ density f t x ≤ C *
        ∫ p : Space, spatialWeight W (x - t • p) * momentumWeight W p) ∧
        F03Field.HolderControl β H (density f t) := by
  obtain ⟨J,hJ,hholder⟩ := density_holder_estimate W.b W.b_gt
  let β := 1-3/W.b
  have hb : 0 < W.b := by linarith [W.b_gt]
  have hβ : 0 < β := by dsimp [β]; rw [sub_pos, div_lt_one hb]; exact W.b_gt
  have hβ1 : β < 1 := by dsimp [β]; linarith [div_pos (show (0:ℝ)<3 by norm_num) hb]
  refine ⟨β,J*C^(3/W.b)*C^β,rfl,hβ,hβ1,by positivity,?_⟩
  intro f t _ hc1 hpos hv hg
  have hm (x p : Space) : |f t (x,p)| ≤ C*gamma p^(-W.b) :=
    (hv _).trans (mul_le_mul_of_nonneg_left
      (solution_weight_le_momentum W .nonrelativistic t (x,p)) hC)
  have hl (x y p : Space) : |f t (x,p)-f t (y,p)| ≤ C*‖x-y‖ := by
    have h := (convex_univ : Convex ℝ (Set.univ : Set Phase)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hc1.differentiable (by norm_num) z) (fun z _ => hg z)
      (Set.mem_univ (y,p)) (Set.mem_univ (x,p))
    simpa [Real.norm_eq_abs, Prod.norm_def] using h
  obtain ⟨hi,hh⟩ := hholder (f t) C C hC hC hc1.continuous hm hl
  refine ⟨?_,⟨by positivity,?_⟩⟩
  · intro x
    have ha : Integrable (fun p : Space => spatialWeight W (x-t • p) * momentumWeight W p) := by
      apply (HFM.momentumWeight_integrable W.legacy).mono'
        (by unfold spatialWeight momentumWeight gamma bracket; fun_prop)
      filter_upwards [] with p
      rw [Real.norm_eq_abs,abs_of_nonneg (by unfold spatialWeight momentumWeight gamma bracket; positivity)]
      simpa [HFM.momentumWeight,Exponents.legacy,solutionWeight,momentumWeight]
        using solution_weight_le_momentum W .nonrelativistic t (x,p)
    refine ⟨integral_nonneg (fun p => hpos (x,p)),?_⟩
    rw [← integral_const_mul]
    exact integral_mono (hi x) (ha.const_mul C)
      (fun p => (le_abs_self _).trans (hv (x,p)))
  · intro x y
    have h := hh x y
    dsimp [density]
    rw [Real.mul_rpow hC (norm_nonneg _)] at h
    simpa [β,mul_assoc] using h

/-- Compact convergence of the distributions, uniform convergence of
the densities (6.34), of the fields and their derivatives (6.35),
and convergence of the forward and inverse characteristic maps. -/
structure Limits (R : ℝ) (a : ℕ → Phase → ℝ) (f : ℕ → Distribution)
    (f₀ : Phase → ℝ) (g : Distribution) : Prop where
  local_phase : ∀ K : Set (ℝ × Phase), IsCompact K → K ⊆ {q | q.1 ∈ Set.Icc 0 R} →
    TendstoUniformlyOn (fun n (q : ℝ × Phase) => f n q.1 q.2)
      (fun q => g q.1 q.2) atTop K
  densities : TendstoUniformlyOn (fun n (q : ℝ × Space) => density (f n) q.1 q.2)
      (fun q => density g q.1 q.2) atTop (slab R)
  fields : TendstoUniformlyOn (fun n (q : ℝ × Space) => electricField (f n) q.1 q.2)
      (fun q => electricField g q.1 q.2) atTop (slab R)
  derivatives : TendstoUniformlyOn (fun n (q : ℝ × Space) => spatialFieldDerivative (f n) q.1 q.2)
      (fun q => spatialFieldDerivative g q.1 q.2) atTop (slab R)
  transport : ∃ Fn : ℕ → F04Flow.GlobalField Phase, ∃ F : F04Flow.GlobalField Phase,
    (∀ n t, t ∈ Set.Icc 0 R → ∀ z, (Fn n).toFun t z = (z.2, electricField (f n) t z.1)) ∧
    (∀ t ∈ Set.Icc 0 R, ∀ z, F.toFun t z = (z.2, electricField g t z.1)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Set.Icc 0 R, ∀ z : Phase,
      ‖F04Flow.flow (Fn n) t 0 z - F04Flow.flow F t 0 z‖ ≤ ε ∧
      ‖F04Flow.flow (Fn n) 0 t z - F04Flow.flow F 0 t z‖ ≤ ε) ∧
    (∀ n t, t ∈ Set.Icc 0 R → ∀ z, f n t z = a n (F04Flow.flow (Fn n) 0 t z)) ∧
    (∀ t ∈ Set.Icc 0 R, ∀ z, g t z = f₀ (F04Flow.flow F 0 t z))

/-- Compact convergence from uniform bounds. The proof does not call any
global existence theorem, or any estimate of the increments. -/
theorem compact_limit (W : Exponents) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀) (R : ℝ) (hR : 0 < R)
    (a : ℕ → Phase → ℝ)
    (ha : ∀ K : Set Phase, IsCompact K → ∃ N : ℕ, ∀ n, N ≤ n → ∀ z ∈ K, a n z = f₀ z)
    (f : ℕ → Distribution) (hf : ∀ n, GlobalClassical W .nonrelativistic (a n) (f n))
    (C : ℝ) (hC : 0 ≤ C)
    (hvalue : ∀ n t, t ∈ Set.Icc 0 R → ∀ z,
      |f n t z| ≤ C * solutionWeight W .nonrelativistic t z)
    (hgrad : ∀ n t, t ∈ Set.Icc 0 R → ∀ z,
      ‖fderiv ℝ (f n t) z‖ ≤ C)
    (hfield : ∀ n t, t ∈ Set.Icc 0 R → ∀ x,
      ‖electricField (f n) t x‖ ≤ C ∧ ‖spatialFieldDerivative (f n) t x‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Distribution,
      LocalClassicalOn W .nonrelativistic f₀ R g ∧
      Limits R (fun n => a (φ n)) (fun n => f (φ n)) f₀ g ∧
      (∀ t ∈ Set.Icc 0 R, ∀ z, |g t z| ≤ C * solutionWeight W .nonrelativistic t z ∧
        ‖fderiv ℝ (g t) z‖ ≤ C) ∧
      (∀ t ∈ Set.Icc 0 R, ∀ x, ‖electricField g t x‖ ≤ C ∧
        ‖spatialFieldDerivative g t x‖ ≤ C) := by
  classical
  let d : Dynamics := .nonrelativistic
  obtain ⟨φ,hφ,g,hgc,hpoint,hgn,hgv,hcompact⟩ :=
    extract_family W d a R hR f hf C hC hvalue hgrad hfield
  let fn : ℕ → Distribution := fun n => f (φ n)
  have hfn (n : ℕ) := hf (φ n)
  have hvs : ∀ n t, t ∈ Set.Icc 0 R → ∀ z, |fn n t z| ≤ C*solutionWeight W d t z :=
    fun n t ht z => hvalue (φ n) t ht z
  have hgs : ∀ n t, t ∈ Set.Icc 0 R → ∀ z, ‖fderiv ℝ (fn n t) z‖ ≤ C :=
    fun n t ht z => hgrad (φ n) t ht z
  have hgcont (t : ℝ) (ht : t ∈ Set.Icc 0 R) : Continuous (g t) :=
    hgc.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ht)
  obtain ⟨hintn,hintg,hrhou⟩ := density_limit_global W d R C hR.le hC fn g
    (fun n t ht => ((hf (φ n)).c1.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun _ => ht.1)).continuous)
    hgcont hvs hgv hcompact
  let V : Exponents := ⟨F05.densityExponent W.legacy,W.b,by
    change 1 < (1+min W.a 3)/2
    have := lt_min W.a_gt (show (1:ℝ) < 3 by norm_num)
    linarith, W.b_gt⟩
  obtain ⟨D,hD,hlimit⟩ := density_limit_envelope W d R C hR.le hC
  have henvn (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc 0 R) :=
    hlimit (fn n) (fun s hs => ((hfn n).c1.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun _ => hs.1)).continuous) (hvs n) t ht
  have heqV (x : Space) : HFM.spatialWeight V.legacy x = bracket x ^ (-HFM.F05.densityExponent W.legacy) := by
    simp [HFM.spatialWeight,Exponents.legacy,V]
  have hden (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc 0 R) (x : Space) :
      |density (fn n) t x| ≤ D*HFM.spatialWeight V.legacy x := by
    rw [heqV]; exact (henvn n t ht).2 x
  have henvg (t : ℝ) (ht : t ∈ Set.Icc 0 R) (x : Space) :
      |density g t x| ≤ D*HFM.spatialWeight V.legacy x := by
    rw [heqV]; exact (hlimit g hgcont hgv t ht).2 x
  have hfieldconv := uniform_coulomb_convergence V D R hD
    (fun n => density (fn n)) (density g)
    (fun n t ht => (henvn n t ht).1) (fun t ht => (hlimit g hgcont hgv t ht).1)
    hden henvg hrhou
  obtain ⟨β,H,_,hβ0,hβ1,hH,hpackage⟩ := eq_6_33 W R C hC
  have hgradcauchy := holder_field_cauchy V β D H R hβ0 hβ1 hD hH
    (fun n => density (fn n)) (density g) hden
    (fun n t ht => (hpackage (fn n) t ht
      ((hfn n).c1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ht.1))
      ((hfn n).nonneg t ht.1) (hvs n t ht) (hgs n t ht)).2)
    (fun n t ht => (hfn n).field_differentiable t ht.1)
    (fun n t ht => (hfn n).field_integrable t ht.1) hrhou
  have hgradient := (field_C1_limit R C hR.le hC (fun n => electricField (fn n)) (electricField g)
    (fun n => (hfn n).field_continuous R hR.le)
    (fun n t ht => (hfn n).field_differentiable t ht.1)
    (fun n => (hfn n).field_derivative_continuous R hR.le)
    (fun n t ht x => (hfield (φ n) t ht x).2) hfieldconv hgradcauchy).2.2.1
  have hprescribed := prescribed_limit_field R C hR.le hC fn g
    (fun n => (hf (φ n)).field_continuous R hR.le)
    (fun n t ht => (hf (φ n)).field_differentiable t ht.1)
    (fun n => (hf (φ n)).field_derivative_continuous R hR.le)
    (fun n t ht x => hfield (φ n) t ht x)
    hfieldconv hgradcauchy
  let B : NNReal := ⟨C,hC⟩
  let F := prescribedPhaseField d R B (electricField g) hprescribed
  have hregular := prescribedPhaseField_regular d R B (electricField g) hprescribed
  let a₀ : Distribution := fun t z => f₀ (HFM.F04Flow.flow F 0 t z)
  have hC1 := (flow_pullback_C1_vlasov F hregular.1 hregular.2.1
    (max 1 B) hregular.2.2 f₀ h₀.1).1
  have hpde := (flow_pullback_C1_vlasov F hregular.1 hregular.2.1
    (max 1 B) hregular.2.2 f₀ h₀.1).2
  have hpresn (n : ℕ) : HFM.F04PhaseClamp.PrescribedSlab R (electricField (fn n)) B B := by
    refine ⟨hR.le,(hf (φ n)).field_continuous R hR.le,?_,
      (hf (φ n)).field_derivative_continuous R hR.le,?_,?_⟩
    · intro t ht
      exact (hf (φ n)).field_differentiable t ht.1
    · intro t ht x
      exact (hfield (φ n) t ht x).1
    · intro t ht x
      exact (hfield (φ n) t ht x).2
  let Fn := fun n => prescribedPhaseField d R B (electricField (fn n)) (hpresn n)
  have hphaseconv := prescribedPhaseField_convergence d R B (fun n => electricField (fn n))
    (electricField g) hpresn hprescribed hfieldconv
  have hflowconv := uniform_field_flow_value_limits R Fn F (max 1 B) hR.le
    (fun n t => (Fn n).lipschitz t) hphaseconv
  have hlabels (t : ℝ) (ht : t ∈ Set.Icc 0 R) (z : Phase) :
      Tendsto (fun n => HFM.F04Flow.flow (Fn n) 0 t z) atTop
        (𝓝 (HFM.F04Flow.flow F 0 t z)) := by
    apply Metric.tendsto_atTop.mpr
    intro eps heps
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hflowconv (eps/2) (by positivity))
    refine ⟨N,fun n hn => ?_⟩
    rw [dist_eq_norm]
    exact (hN n hn t ht z).2.trans_lt (by linarith)
  have hrepn (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc 0 R) (z : Phase) :
      fn n t z = a (φ n) (HFM.F04Flow.flow (Fn n) 0 t z) := by
    have htraj (r : ℝ) (hr : r ∈ Set.Icc 0 R) (w : Phase) :
        HasDerivAt (fun s => HFM.F04Flow.flow (Fn n) s 0 w)
          (velocity d (HFM.F04Flow.flow (Fn n) r 0 w).2,
            electricField (fn n) r (HFM.F04Flow.flow (Fn n) r 0 w).1) r := by
      have hh := (HFM.F04Flow.flow_trajectory (Fn n) 0 w).2 r
      have he := (HFM.F04PhaseClamp.clampedField_properties R (electricField (fn n)) B B (hpresn n)).2.2.2.2.2 r hr
      simpa only [Fn,prescribedPhaseField,HFM.F04PhaseClamp.phaseField,he] using hh
    have htr := revised_transport W d _ (fn n) (hfn n) R
      (fun r w => HFM.F04Flow.flow (Fn n) r 0 w)
      (HFM.F04Flow.flow_initial (Fn n) 0)
      (fun w => (HFM.F04Flow.flow_trajectory (Fn n) 0 w).1.continuous)
      htraj t ht (HFM.F04Flow.flow (Fn n) 0 t z)
    have hi := (HFM.F04Flow.flow_inverse (Fn n) t 0).2 z
    simpa only [hi] using htr
  have haini (K : Set Phase) (hK : IsCompact K) :
      ∃ N : ℕ, ∀ n, N ≤ n → ∀ z ∈ K, a (φ n) z = f₀ z := by
    obtain ⟨N,hN⟩ := ha K hK
    exact ⟨N,fun n hn z hz => hN (φ n) (hn.trans (hφ.id_le n)) z hz⟩
  have heq := flow_transport_limit R f₀ h₀.1.continuous
    (fun n => a (φ n)) fn g
    (fun n t z => HFM.F04Flow.flow (Fn n) 0 t z)
    (fun t z => HFM.F04Flow.flow F 0 t z) haini hrepn hlabels hpoint
  have hsub (t : ℝ) (ht : t ∈ Set.Icc 0 R) : t ∈ Set.Icc 0 R :=
    ⟨ht.1,ht.2.trans (le_refl R)⟩
  have hslice (t : ℝ) (ht : t ∈ Set.Icc 0 R) : a₀ t = g t :=
    funext (fun z => (heq t ht z).symm)
  have hEf (t : ℝ) (ht : t ∈ Set.Icc 0 R) : electricField a₀ t = electricField g t := by
    unfold electricField density
    rw [hslice t ht]
  have hgradlim := gradient_bound_of_pointwise_limit fn g R C hC
    (fun n t ht => ((hf (φ n)).c1.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun _ => ht.1)).differentiable (by norm_num)) hgs hpoint
  have ha₀c (t : ℝ) : ContDiff ℝ 1 (a₀ t) :=
    hC1.comp (contDiff_const.prodMk contDiff_id)
  have ha₀t (t : ℝ) (z : Phase) : DifferentiableAt ℝ (fun r => a₀ r z) t :=
    (hC1.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) t
  have hfi (t : ℝ) (ht : t ∈ Set.Icc 0 R) (x : Space) :
      Integrable (fun y => density a₀ t y • coulomb (x-y)) := by
    have hh := HFM.spatialWeight_coulomb_majorant V.legacy x
    have he (y : Space) : |density a₀ t y| ≤ D*HFM.spatialWeight V.legacy y := by
      dsimp only [density]
      rw [hslice t ht]
      exact henvg t ht y
    have hm : Measurable (density a₀ t) := by
      unfold density
      rw [hslice t ht]
      exact (hlimit g hgcont hgv t ht).1
    apply (hh.1.const_mul D).mono'
      ((hm.smul (by unfold coulomb; fun_prop)).aestronglyMeasurable)
    filter_upwards [] with y
    change ‖density a₀ t y • coulomb (x-y)‖ ≤ D*(HFM.spatialWeight V.legacy y/‖x-y‖^2)
    rw [norm_smul,Real.norm_eq_abs,HFM.F03Kernel.norm_coulomb]
    exact (mul_le_mul_of_nonneg_right (he y) (by positivity)).trans_eq (by ring)
  refine ⟨φ,hφ,a₀,?_,?_,?_,?_⟩
  refine ⟨hC1.contDiffOn,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    exact ha₀c t
  · intro t ht x p
    exact (ha₀t t (x,p)).differentiableWithinAt
  · intro t ht z
    rw [hslice t (hsub t ht)]
    exact hgn t (hsub t ht) z
  · intro z
    change f₀ (HFM.F04Flow.flow F 0 0 z) = f₀ z
    rw [HFM.F04Flow.flow_initial]
  · intro t ht x
    rw [hslice t (hsub t ht)]
    exact hintg t (hsub t ht) x
  · intro t ht x
    exact hfi t (hsub t ht) x
  · intro t ht
    rw [hEf t (hsub t ht)]
    exact hprescribed.spatial_differentiable t (hsub t ht)
  · intro t ht x p
    have htime := (ha₀t t (x,p)).hasDerivAt.hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Ici 0) t ht.1)
    rw [htime]
    have he := (HFM.F04PhaseClamp.clampedField_properties R (electricField g) B B hprescribed).2.2.2.2.2 t (hsub t ht)
    have hh := hpde t (x,p)
    have hFs : F.toFun t (x,p) = (velocity d p,electricField a₀ t x) := by
      change (velocity d p,HFM.F04PhaseClamp.clampedField (electricField g) R t x) = _
      rw [he,hEf t (hsub t ht)]
    rw [hFs] at hh
    exact hh
  · intro T hT
    refine ⟨C,hC,?_⟩
    intro t ht z
    have htr : t ∈ Set.Icc 0 R := ⟨ht.1,ht.2.trans (hT.2.trans (le_refl R))⟩
    rw [hslice t htr]
    exact hgv t htr z
  · intro T hT
    refine ⟨C,hC,?_⟩
    intro t ht z
    have htr : t ∈ Set.Icc 0 R := ⟨ht.1,ht.2.trans (hT.2.trans (le_refl R))⟩
    rw [hslice t htr]
    exact (hgradlim t htr).2 z
  · intro T hT
    exact (hprescribed.continuous.mono (fun q hq =>
      ⟨hq.1,hq.2.trans (hT.2.trans (le_refl R))⟩)).congr
      (fun q hq => congrFun (hEf q.1 ⟨hq.1,hq.2.trans (hT.2.trans (le_refl R))⟩) q.2)
  · intro T hT
    exact (hprescribed.derivative_continuous.mono (fun q hq =>
      ⟨hq.1,hq.2.trans (hT.2.trans (le_refl R))⟩)).congr
      (fun q hq => by
        change fderiv ℝ (electricField a₀ q.1) q.2 = fderiv ℝ (electricField g q.1) q.2
        rw [hEf q.1 ⟨hq.1,hq.2.trans (hT.2.trans (le_refl R))⟩])
  · intro T hT
    refine ⟨C,?_⟩
    intro t ht x
    have htr : t ∈ Set.Icc 0 R := ⟨ht.1,ht.2.trans (hT.2.trans (le_refl R))⟩
    have he := hEf t htr
    unfold spatialFieldDerivative
    rw [he]
    exact ⟨hprescribed.field_bound t htr x,hprescribed.derivative_bound t htr x⟩

  · refine ⟨?_,?_,?_,?_,?_⟩
    · intro K hK hsubK
      exact (hcompact K hK hsubK).congr_right fun q hq =>
        (congrFun (hslice q.1 (hsubK hq)) q.2).symm
    · refine hrhou.congr_right ?_
      intro q hq
      dsimp only [density]
      rw [hslice q.1 hq]
    · exact hfieldconv.congr_right fun q hq => (congrFun (hEf q.1 hq) q.2).symm
    · refine hgradient.congr_right ?_
      intro q hq
      dsimp only [spatialFieldDerivative]
      rw [hEf q.1 hq]
    · refine ⟨Fn,F,?_,?_,hflowconv,hrepn,fun _ _ _ => rfl⟩
      · intro n t ht z
        have hc' := (HFM.F04PhaseClamp.clampedField_properties R
          (electricField (fn n)) B B (hpresn n)).2.2.2.2.2 t ht
        change (z.2,HFM.F04PhaseClamp.clampedField (electricField (fn n)) R t z.1) =
          (z.2,electricField (fn n) t z.1)
        rw [hc']
      · intro t ht z
        have hc' := (HFM.F04PhaseClamp.clampedField_properties R
          (electricField g) B B hprescribed).2.2.2.2.2 t ht
        change (z.2,HFM.F04PhaseClamp.clampedField (electricField g) R t z.1) =
          (z.2,electricField a₀ t z.1)
        rw [hc',hEf t ht]
  · intro t ht z
    rw [hslice t ht]
    exact ⟨hgv t ht z,(hgradlim t ht).2 z⟩
  · intro t ht x
    unfold spatialFieldDerivative
    rw [hEf t ht]
    exact ⟨hprescribed.field_bound t ht x,hprescribed.derivative_bound t ht x⟩

/-- Spatial cutoff only. The sequence can be any sequence of radii ≥ 1
tending to infinity, and the solutions any corresponding global solutions. -/
theorem single_subsequence (W : Exponents) (χ : Cutoff) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀) (R : ℝ) (hR : 0 < R)
    (r : ℕ → ℝ) (hr : ∀ n, 1 ≤ r n) (hrTop : Tendsto r atTop atTop)
    (f : ℕ → Distribution)
    (hf : ∀ n, GlobalClassical W .nonrelativistic (truncatedData χ f₀ (r n)) (f n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Distribution,
      LocalClassicalOn W .nonrelativistic f₀ R g ∧
      Limits R (fun n => truncatedData χ f₀ (r (φ n))) (fun n => f (φ n)) f₀ g := by
  classical
  obtain ⟨C,hC,hc⟩ := eq_6_32 W χ f₀ h₀ R hR
  have hvalue := fun n t ht z => ((hc (r n) (hr n) _ (hf n)).1 t ht z).1
  have hgrad := fun n t ht z => ((hc (r n) (hr n) _ (hf n)).1 t ht z).2
  have hfield := fun n => (hc (r n) (hr n) _ (hf n)).2
  obtain ⟨φ,hφ,g,hg,limits,_⟩ := compact_limit W f₀ h₀ R hR (fun n => truncatedData χ f₀ (r n))
    (spatial_agreement χ f₀ r hr hrTop) f hf C hC hvalue hgrad hfield
  exact ⟨φ,hφ,g,hg,limits⟩

/-- The family used in single_subsequence is nonempty. This instance
uses N = n+1 and produces all the limits in the proof of Lemma 6.6. -/
theorem spatial_limits_exist (W : Exponents) (χ : Cutoff) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀) (R : ℝ) (hR : 0 < R) :
    ∃ f : ℕ → Distribution,
      (∀ n : ℕ, GlobalClassical W .nonrelativistic (truncatedData χ f₀ ((n:ℝ)+1)) (f n)) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Distribution,
        LocalClassicalOn W .nonrelativistic f₀ R g ∧
        Limits R (fun n => truncatedData χ f₀ ((φ n:ℝ)+1)) (fun n => f (φ n)) f₀ g := by
  have hN (n : ℕ) : 1 ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have htop : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  choose f hf using fun n => Exists.imp (fun _ h => h.1)
    (Numbered.spatial_truncations_exist W χ f₀ h₀ R hR _ (hN n))
  exact ⟨f,hf,single_subsequence W χ f₀ h₀ R hR _ hN htop f hf⟩

open Lean in
run_cmd do
  for n in [``holder_field_modulus,``eq_6_32,``eq_6_33,``single_subsequence,``spatial_limits_exist] do
    let axs ← collectAxioms n
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{n}: unexpected axiom {ax}"
    logInfo m!"{n} depends on {axs}"
end HFM.Revised.V3Single
