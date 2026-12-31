import V3Local.Maximal
import HFM.Revised.Approximation

/-!
# The literal two radial cutoffs of Proposition 2.2, p. 8

The same function χ is used in x and in p. The integer radius is n+1
for n starting at zero. The earlier local theory applies at each radius.
Radial estimates below adapt HFM/Revised/Approximation.lean.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped NNReal Topology ENNReal
open HFM.Evolution HFM.Evolution.Remaining
namespace HFM.Revised.V3Local
set_option maxHeartbeats 1800000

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


def cutoffData (χ : Cutoff) (a : Phase → ℝ) (n : ℕ) (z : Phase) : ℝ :=
  a z * (χ.chi (‖z.1‖ / ((n:ℝ)+1)) * χ.chi (‖z.2‖ / ((n:ℝ)+1)))


private theorem snd_c1 (χ : Cutoff) (hc : ContDiff ℝ 1 χ.chi) (R : ℝ) (hR : 0 < R) :
    ContDiff ℝ 1 (fun z : Phase => χ.chi (‖z.2‖ / R)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z.2 = 0
  · have he : (fun q : Phase => χ.chi (‖q.2‖ / R)) =ᶠ[𝓝 z] (fun _ => (1 : ℝ)) := by
      have hev : ∀ᶠ q : Phase in 𝓝 z, ‖q.2‖ < R := by
        exact (continuous_norm.comp continuous_snd).continuousAt.eventually_lt_const
          (by simpa [hz] using hR)
      filter_upwards [hev] with q hq
      exact χ.one _ ⟨div_nonneg (norm_nonneg _) hR.le,
        (div_le_one hR).2 hq.le⟩
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact hc.contDiffAt.comp z ((contDiffAt_snd.norm ℝ hz).div_const R)

private theorem snd_bound (χ : Cutoff) (r : ℝ) (L : NNReal)
    (h : LipschitzWith L (fun z : Phase => χ.chi (‖z.1‖ / r))) (z : Phase) :
    ‖fderiv ℝ (fun z : Phase => χ.chi (‖z.2‖ / r)) z‖ ≤ L := by
  have hh : LipschitzWith L (fun z : Phase => χ.chi (‖z.2‖ / r)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have he : dist x.swap y.swap = dist x y := by
      simp only [Prod.dist_eq,Prod.fst_swap,Prod.snd_swap]
      exact max_comm _ _
    have hb := h.dist_le_mul x.swap y.swap
    rw [he] at hb
    exact hb
  exact norm_fderiv_le_of_lipschitz ℝ hh

private theorem grad_product {u v : Phase → ℝ} (hu : ContDiff ℝ 1 u)
    (hv : ContDiff ℝ 1 v) (z : Phase) (A B C D : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h1 : |u z| ≤ A) (h2 : |v z| ≤ B)
    (h3 : ‖fderiv ℝ u z‖ ≤ C) (h4 : ‖fderiv ℝ v z‖ ≤ D) :
    ‖fderiv ℝ (u*v) z‖ ≤ A*D + B*C := by
  rw [fderiv_mul (hu.differentiable (by norm_num) z) (hv.differentiable (by norm_num) z)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul h1 h4 (norm_nonneg _) ha) (mul_le_mul h2 h3 (norm_nonneg _) hb)

theorem exact_initial_cutoffs (W : Exponents) (χ : Cutoff) (B D : ℝ)
    (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ a, InitialData W a →
      (∀ z, |a z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
      (∀ z, ‖fderiv ℝ a z‖ ≤ D) →
      (∀ n, HFM.InitialData W.legacy (cutoffData χ a n)) ∧
      (∀ n z, |cutoffData χ a n z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2 ∧
        ‖fderiv ℝ (cutoffData χ a n) z‖ ≤ G) ∧
      (∀ K : Set Phase, IsCompact K → ∃ N : ℕ, ∀ n, N ≤ n → ∀ z ∈ K, cutoffData χ a n z = a z) ∧
      (∀ n, HasCompactSupport (cutoffData χ a n)) := by
  obtain ⟨L,hL⟩ := radial_lip χ
  refine ⟨B*(2*(L:ℝ))+D,by positivity,?_⟩
  intro a ha hv hd
  let R (n : ℕ) : ℝ := (n:ℝ)+1
  have hp (n : ℕ) : 0 < R n := by unfold R; positivity
  have h1 (n : ℕ) : 1 ≤ R n := by unfold R; linarith [Nat.cast_nonneg (α := ℝ) n]
  let u (n : ℕ) (z : Phase) := χ.chi (‖z.1‖ / R n)
  let v (n : ℕ) (z : Phase) := χ.chi (‖z.2‖ / R n)
  let k (n : ℕ) : Phase → ℝ := u n * v n
  have su (n : ℕ) : ContDiff ℝ 1 (u n) := radial_c1 χ (χ.smooth.of_le (by simp)) _ (hp n)
  have sv (n : ℕ) : ContDiff ℝ 1 (v n) :=
    snd_c1 χ (χ.smooth.of_le (by simp)) _ (hp n)
  have sk (n : ℕ) : ContDiff ℝ 1 (k n) := (su n).mul (sv n)
  have un (n : ℕ) (z : Phase) : 0 ≤ u n z := χ.nonneg _ (div_nonneg (norm_nonneg _) (hp n).le)
  have vn (n : ℕ) (z : Phase) : 0 ≤ v n z := χ.nonneg _ (div_nonneg (norm_nonneg _) (hp n).le)
  have ul (n : ℕ) (z : Phase) : u n z ≤ 1 := χ.le_one _ (div_nonneg (norm_nonneg _) (hp n).le)
  have vl (n : ℕ) (z : Phase) : v n z ≤ 1 := χ.le_one _ (div_nonneg (norm_nonneg _) (hp n).le)
  have kn (n : ℕ) (z : Phase) : 0 ≤ k n z := mul_nonneg (un n z) (vn n z)
  have kl (n : ℕ) (z : Phase) : k n z ≤ 1 := mul_le_one₀ (ul n z) (vn n z) (vl n z)
  have kc (n : ℕ) : HasCompactSupport (k n) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0:Phase) (2*R n))
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,not_le,lt_max_iff] at hz
    change u n z * v n z = 0
    rcases hz with hx|hp'
    · exact mul_eq_zero_of_left (χ.zero _ ((le_div_iff₀ (hp n)).mpr hx.le)) _
    · exact mul_eq_zero_of_right _ (χ.zero _ ((le_div_iff₀ (hp n)).mpr hp'.le))
  have du (n : ℕ) (z : Phase) : ‖fderiv ℝ (u n) z‖ ≤ L :=
    norm_fderiv_le_of_lipschitz ℝ (hL _ (h1 n))
  have dv (n : ℕ) (z : Phase) : ‖fderiv ℝ (v n) z‖ ≤ L := by
    exact snd_bound χ _ L (hL _ (h1 n)) z
  have dk (n : ℕ) (z : Phase) : ‖fderiv ℝ (k n) z‖ ≤ 2*(L:ℝ) := by
    have h := grad_product (su n) (sv n) z 1 1 L L zero_le_one zero_le_one
      (by rw [abs_of_nonneg (un n z)]; exact ul n z) (by rw [abs_of_nonneg (vn n z)]; exact vl n z)
      (du n z) (dv n z)
    simpa only [one_mul,two_mul] using h
  have hkeq (n : ℕ) : cutoffData χ a n = a * k n := rfl
  refine ⟨?_,?_,?_,?_⟩
  · intro n
    exact cutoff_initialData_legacy W a (k n) ha (sk n) (kc n) (kn n) (kl n)
  · intro n z
    rw [hkeq]
    have hb : |k n z| ≤ 1 := by rw [abs_of_nonneg (kn n z)]; exact kl n z
    constructor
    · rw [Pi.mul_apply,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans (hv z)
    · have h := grad_product ha.1 (sk n) z B 1 D (2*(L:ℝ)) hB zero_le_one
        (datum_le_value_bound W a B hB hv z) hb (hd z) (dk n z)
      rw [one_mul] at h
      exact h
  · intro K hK
    obtain ⟨m,_,hm⟩ := hK.isBounded.exists_pos_norm_lt
    obtain ⟨N,hN⟩ := exists_nat_ge m
    refine ⟨N,fun n hn z hz => ?_⟩
    have hh : ‖z‖ ≤ R n := by
      unfold R
      linarith [hm z hz,(Nat.cast_le.mpr hn : (N:ℝ) ≤ (n:ℝ))]
    have he (x : Space) (h : ‖x‖ ≤ ‖z‖) := χ.one (‖x‖/R n)
      ⟨div_nonneg (norm_nonneg _) (hp n).le,(div_le_one (hp n)).mpr (h.trans hh)⟩
    change a z * (u n z * v n z) = _
    unfold u v
    rw [he z.1 (norm_fst_le z),he z.2 (norm_snd_le z),mul_one,mul_one]

  · intro n
    rw [hkeq n]
    exact (kc n).mul_left

#print axioms exact_initial_cutoffs
end HFM.Revised.V3Local
