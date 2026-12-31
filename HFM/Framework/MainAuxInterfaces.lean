import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import HFM.Framework.Remaining
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
open Set MeasureTheory Filter
open scoped NNReal ENNReal BigOperators Topology
namespace HFM.Evolution
open HFM.Evolution.Remaining

theorem characteristics_flow_overlap
    (W : Weights) (d : Dynamics) (f₀ : Phase → ℝ)
    (S T : ℝ) (f g : Distribution)
    (hf : LocalClassical W d f₀ S f) (hg : LocalClassical W d f₀ T g)
    (Zf : Characteristics d S f₀ f) (Zg : Characteristics d T f₀ g)
    (hfg : ∀ t ∈ times (min S T), ∀ z : Phase, f t z = g t z) :
    ∀ t ∈ times (min S T), ∀ z : Phase, Zf.flow t z = Zg.flow t z := by
  intro b hb z
  have hbf : b ∈ times S := ⟨hb.1, lt_of_lt_of_le hb.2 (min_le_left _ _)⟩
  have hbg : b ∈ times T := ⟨hb.1, lt_of_lt_of_le hb.2 (min_le_right _ _)⟩
  have huf (u : ℝ) (hu : u ∈ Icc 0 b) : u ∈ times S := ⟨hu.1, lt_of_le_of_lt hu.2 hbf.2⟩
  have hug (u : ℝ) (hu : u ∈ Icc 0 b) : u ∈ times T := ⟨hu.1, lt_of_le_of_lt hu.2 hbg.2⟩
  have hderf (u : ℝ) (hu : u ∈ Icc 0 b) :=
    (Zf.position u (huf u hu) z).prodMk (Zf.momentum u (huf u hu) z)
  have hderg (u : ℝ) (hu : u ∈ Icc 0 b) :=
    (Zg.position u (hug u hu) z).prodMk (Zg.momentum u (hug u hu) z)
  have hcf : ContinuousOn (fun u => Zf.flow u z) (Icc 0 b) := by
    intro u hu
    exact (hderf u hu).continuousWithinAt.mono (fun v hv => hv.1)
  have hcg : ContinuousOn (fun u => Zg.flow u z) (Icc 0 b) := by
    intro u hu
    exact (hderg u hu).continuousWithinAt.mono (fun v hv => hv.1)
  obtain ⟨Bf, hBf⟩ := isCompact_Icc.exists_bound_of_continuousOn hcf
  obtain ⟨Bg, hBg⟩ := isCompact_Icc.exists_bound_of_continuousOn hcg
  let R := max Bf Bg
  have hvel : ContDiff ℝ ⊤ (velocity d) := by
    cases d with
    | nonrelativistic => exact contDiff_id
    | relativistic =>
      have hg : ContDiff ℝ ⊤ gamma := by
        unfold gamma bracket
        exact (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt (fun p => by positivity)
      exact (hg.inv (fun p => by unfold gamma bracket; positivity)).smul contDiff_id
  obtain ⟨Kv, hKv⟩ := hvel.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : Space) R) (isCompact_closedBall 0 R)
  obtain ⟨C, hC⟩ := hf.field_bounded b hbf
  let Ke : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  have hKe (u : ℝ) (hu : u ∈ Icc 0 b) : LipschitzWith Ke (electricField f u) := by
    apply lipschitzWith_of_nnnorm_fderiv_le (hf.field_differentiable u (huf u hu))
    intro x
    change ‖spatialFieldDerivative f u x‖₊ ≤ Ke
    exact_mod_cast (le_trans (hC u hu x).2 (le_max_left C 0))
  have hfield (u : ℝ) (hu : u ∈ Icc 0 b) : electricField f u = electricField g u := by
    have he : f u = g u := funext (hfg u ⟨hu.1, lt_of_le_of_lt hu.2 hb.2⟩)
    have hd : density f u = density g u := funext fun x =>
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => congrFun he (x,p))
    unfold electricField
    rw [hd]
  let v : ℝ → Phase → Phase := fun u q => (velocity d q.2, electricField f u q.1)
  let A : Set Phase := {q | q.2 ∈ Metric.closedBall 0 R}
  have hAf (u : ℝ) (hu : u ∈ Icc 0 b) : Zf.flow u z ∈ A := by
    change dist (Zf.flow u z).2 0 ≤ R
    simpa only [dist_zero_right] using le_trans (norm_snd_le (Zf.flow u z))
      (le_trans (hBf u hu) (le_max_left Bf Bg))
  have hAg (u : ℝ) (hu : u ∈ Icc 0 b) : Zg.flow u z ∈ A := by
    change dist (Zg.flow u z).2 0 ≤ R
    simpa only [dist_zero_right] using le_trans (norm_snd_le (Zg.flow u z))
      (le_trans (hBg u hu) (le_max_right Bf Bg))
  have hv (u : ℝ) (hu : u ∈ Ico 0 b) : LipschitzOnWith (max Kv Ke) (v u) A := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    change dist (velocity d x.2, electricField f u x.1)
      (velocity d y.2, electricField f u y.1) ≤ _
    rw [Prod.dist_eq]
    apply max_le
    · exact le_trans (hKv.dist_le_mul x.2 hx y.2 hy)
        (mul_le_mul (by exact_mod_cast le_max_left Kv Ke) (show dist x.2 y.2 ≤ dist x y by rw [Prod.dist_eq]; exact le_max_right _ _) dist_nonneg (by positivity))
    · exact le_trans ((hKe u ⟨hu.1, hu.2.le⟩).dist_le_mul x.1 y.1)
        (mul_le_mul (by exact_mod_cast le_max_right Kv Ke) (show dist x.1 y.1 ≤ dist x y by rw [Prod.dist_eq]; exact le_max_left _ _) dist_nonneg (by positivity))
  have heq := ODE_solution_unique_of_mem_Icc_right hv hcf
    (fun u hu => (hderf u ⟨hu.1, hu.2.le⟩).mono (show Set.Ici u ⊆ Set.Ici 0 from fun _ hv => le_trans hu.1 hv))
    (fun u hu => hAf u ⟨hu.1, hu.2.le⟩) hcg
    (fun u hu => by
      have hd := (hderg u ⟨hu.1, hu.2.le⟩).mono (show Set.Ici u ⊆ Set.Ici 0 from fun _ hv => le_trans hu.1 hv)
      simpa only [v, hfield u ⟨hu.1, hu.2.le⟩, Prod.mk.eta] using hd)
    (fun u hu => hAg u ⟨hu.1, hu.2.le⟩)
    (by rw [Zf.initial, Zg.initial])
  exact heq ⟨hb.1, le_rfl⟩

private theorem radial_c1 (χ : Cutoff) (hc : ContDiff ℝ 1 χ.chi) (R : ℝ) (hR : 0 < R) :
    ContDiff ℝ 1 (fun z : Phase => χ.chi (‖z.1‖ / R)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z.1 = 0
  · have he : (fun q : Phase => χ.chi (‖q.1‖ / R)) =ᶠ[𝓝 z] (fun _ => (1 : ℝ)) := by
      have hev : ∀ᶠ q : Phase in 𝓝 z, ‖q.1‖ < R := by
        exact (continuous_norm.comp continuous_fst).continuousAt.eventually_lt_const
          (by simpa [hz] using hR)
      filter_upwards [hev] with q hq
      exact χ.one _ ⟨div_nonneg (norm_nonneg _) hR.le,
        (div_le_one hR).2 hq.le⟩
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact hc.contDiffAt.comp z ((contDiffAt_fst.norm ℝ hz).div_const R)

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
      simpa using K.coe_nonneg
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

theorem radial_cutoff_error_firstOrder_tail
    (W : Weights) (χ : Cutoff) (f₀ : Phase → ℝ) (h₀ : InitialData W f₀) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ L : ℝ, 1 ≤ L → ∀ z : Phase,
      firstOrderSize (fun q : Phase => Remaining.truncatedData χ f₀ L q - f₀ q) z ≤
        if ‖z.1‖ ≤ L then 0 else
          A * spatialWeight W z.1 * momentumWeight W z.2 := by
  obtain ⟨K, hK⟩ := radial_lip χ
  obtain ⟨hf, hn, C, hC, hbound⟩ := h₀
  have hc : ContDiff ℝ 1 χ.chi := χ.smooth.of_le (by exact_mod_cast (show (1 : ℕ∞) ≤ ⊤ from le_top))
  refine ⟨(1+6*(K:ℝ))*C, by positivity, ?_⟩
  intro L hL z
  have hLp : 0 < L := by linarith
  let r : Phase → ℝ := fun q => χ.chi (‖q.1‖ / L)
  have hr : ContDiff ℝ 1 r := radial_c1 χ hc L hLp
  have hdr := (hr.differentiable (by norm_num)).differentiableAt (x := z)
  have hdf := (hf.differentiable (by norm_num)).differentiableAt (x := z)
  have heq (v : Phase) :
      fderiv ℝ (fun q => truncatedData χ f₀ L q - f₀ q) z v =
        (r z - 1) * fderiv ℝ f₀ z v + f₀ z * fderiv ℝ r z v := by
    change fderiv ℝ (r * f₀ - f₀) z v = _
    rw [fderiv_sub (hdr.mul hdf) hdf, fderiv_mul hdr hdf]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hrnn (q : Phase) : 0 ≤ r q := χ.nonneg _ (div_nonneg (norm_nonneg _) hLp.le)
  have hrle (q : Phase) : r q ≤ 1 := χ.le_one _ (div_nonneg (norm_nonneg _) hLp.le)
  by_cases hz : ‖z.1‖ ≤ L
  · have hrz : r z = 1 := χ.one _ ⟨div_nonneg (norm_nonneg _) hLp.le, (div_le_one hLp).2 hz⟩
    have hmax : IsLocalMax r z := Filter.Eventually.of_forall (fun q => by rw [hrz]; exact hrle q)
    have hzero := hmax.fderiv_eq_zero
    rw [if_pos hz]
    have hd0 (v : Phase) : fderiv ℝ (fun q => truncatedData χ f₀ L q - f₀ q) z v = 0 := by
      rw [heq, hrz, hzero]; simp
    simp only [firstOrderSize, hd0, abs_zero, Finset.sum_const_zero, add_zero]
    change |r z * f₀ z - f₀ z| ≤ 0
    simp [hrz]
  · rw [if_neg hz]
    have hsize : |f₀ z| ≤ firstOrderSize f₀ z := by
      dsimp [firstOrderSize]; have h1 : 0 ≤ ∑ i : Fin 3, |fderiv ℝ f₀ z (basis i, 0)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _); have h2 : 0 ≤ ∑ i : Fin 3, |fderiv ℝ f₀ z (0, basis i)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _); linarith
    have hnorm : ‖fderiv ℝ r z‖ ≤ (K:ℝ) := norm_fderiv_le_of_lipschitz ℝ (hK L hL)
    have hdir (v : Phase) (hv : ‖v‖ ≤ 1) :
        |fderiv ℝ (fun q => truncatedData χ f₀ L q - f₀ q) z v| ≤
          |fderiv ℝ f₀ z v| + (K:ℝ) * |f₀ z| := by
      have hdv : |fderiv ℝ r z v| ≤ (K:ℝ) := by
        calc
          |fderiv ℝ r z v| = ‖fderiv ℝ r z v‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ r z‖ * ‖v‖ := (fderiv ℝ r z).le_opNorm v
          _ ≤ (K:ℝ) * 1 := mul_le_mul hnorm hv (norm_nonneg _) K.coe_nonneg
          _ = (K:ℝ) := mul_one _
      have hcoef : |r z - 1| ≤ 1 := by rw [abs_of_nonpos (by linarith [hrle z])]; linarith [hrnn z]
      rw [heq]
      calc
        _ ≤ |(r z - 1) * fderiv ℝ f₀ z v| + |f₀ z * fderiv ℝ r z v| := abs_add_le _ _
        _ ≤ |fderiv ℝ f₀ z v| + (K:ℝ) * |f₀ z| := by
          rw [abs_mul, abs_mul]
          nlinarith [mul_le_mul_of_nonneg_right hcoef (abs_nonneg (fderiv ℝ f₀ z v)),
            mul_le_mul_of_nonneg_left hdv (abs_nonneg (f₀ z))]
    have hvalue : |truncatedData χ f₀ L z - f₀ z| ≤ |f₀ z| := by
      change |r z * f₀ z - f₀ z| ≤ _
      rw [← sub_one_mul, abs_mul]
      have : |r z - 1| ≤ 1 := by rw [abs_of_nonpos (by linarith [hrle z])]; linarith [hrnn z]
      simpa using mul_le_mul_of_nonneg_right this (abs_nonneg (f₀ z))
    have hx := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hdir (basis i,0) (by simp [basis, PiLp.norm_single]))
    have hp := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hdir (0,basis i) (by simp [basis, PiLp.norm_single]))
    have hs : firstOrderSize (fun q => truncatedData χ f₀ L q - f₀ q) z ≤
        (1+6*(K:ℝ)) * firstOrderSize f₀ z := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hx hp
      dsimp [firstOrderSize] at *
      nlinarith [mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ 6*(K:ℝ))]
    calc
      _ ≤ (1+6*(K:ℝ)) * firstOrderSize f₀ z := hs
      _ ≤ (1+6*(K:ℝ)) * (C * spatialWeight W z.1 * momentumWeight W z.2) :=
        mul_le_mul_of_nonneg_left (hbound z) (by positivity)
      _ = _ := by ring

end HFM.Evolution
