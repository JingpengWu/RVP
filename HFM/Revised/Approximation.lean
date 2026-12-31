import HFM.Revised.PhaseCutoff
import HFM.Revised.NonrelativisticMomentum
import HFM.Revised.CutoffSolution
import HFM.Framework.Main
noncomputable section
open MeasureTheory Filter
open scoped Topology
open HFM.Evolution HFM.Evolution.Remaining
namespace HFM.Revised
/-- Both cutoff factors are explicit, and the spatial cutoff radius tends to infinity. -/
def doubleCutoffData (χ : Cutoff) (η : PhaseCutoffFamily)
    (f₀ : Phase → ℝ) (n : ℕ) : Phase → ℝ :=
  truncatedData χ (fun z => f₀ z * η.cutoff n z) ((n : ℝ) + 1)

structure ApproximateInitialData (W : Exponents) (χ : Cutoff) (f₀ : Phase → ℝ) where
  phase : PhaseCutoffFamily
  legacy : ∀ n, HFM.InitialData W.legacy (doubleCutoffData χ phase f₀ n)
  bounds : ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ ∀ n z,
    |doubleCutoffData χ phase f₀ n z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2 ∧
    ‖fderiv ℝ (doubleCutoffData χ phase f₀ n) z‖ ≤ D
  eventually_equal : ∀ K : Set Phase, IsCompact K →
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ z ∈ K, doubleCutoffData χ phase f₀ n z = f₀ z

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

/-- A spatial cutoff alone preserves the revised data class. -/
theorem spatial_cutoff_initial (W : Exponents) (χ : Cutoff) (f₀ : Phase → ℝ)
    (h₀ : InitialData W f₀) (N : ℝ) (hN : 1 ≤ N) :
    InitialData W (truncatedData χ f₀ N) := by
  obtain ⟨B,hB,hval⟩ := h₀.2.2.1
  obtain ⟨D,hD,hder⟩ := h₀.2.2.2
  obtain ⟨K,hK⟩ := radial_lip χ
  have hp : 0 < N := by linarith
  let r (z : Phase) := χ.chi (‖z.1‖ / N)
  have hs : ContDiff ℝ 1 r := radial_c1 χ (χ.smooth.of_le (by simp)) N hp
  have hn (z : Phase) : 0 ≤ r z := χ.nonneg _ (div_nonneg (norm_nonneg _) hp.le)
  have hl (z : Phase) : r z ≤ 1 := χ.le_one _ (div_nonneg (norm_nonneg _) hp.le)
  have hfv := datum_le_value_bound W f₀ B hB hval
  change InitialData W (r*f₀)
  refine ⟨hs.mul h₀.1, fun z => mul_nonneg (hn z) (h₀.2.1 z),
    ⟨B,hB,?_⟩, D+B*K, by positivity, ?_⟩
  · intro z
    rw [Pi.mul_apply,abs_mul,abs_of_nonneg (hn z)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hl z)).trans (hval z)
  · intro z
    rw [fderiv_mul (hs.differentiable one_ne_zero z) (h₀.1.differentiable one_ne_zero z)]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hn z)]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (hl z)).trans (hder z))
      (mul_le_mul (hfv z) (norm_fderiv_le_of_lipschitz ℝ (hK N hN)) (norm_nonneg _) hB)

/-- The same derivative bound works for every datum in the indicated class. -/
theorem approximateInitialData_family (W : Exponents) (χ : Cutoff)
    (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ f₀, InitialData W f₀ →
      (∀ z, |f₀ z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
      (∀ z, ‖fderiv ℝ f₀ z‖ ≤ D) →
      ∃ A : ApproximateInitialData W χ f₀, ∀ n z,
        |doubleCutoffData χ A.phase f₀ n z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2 ∧
        ‖fderiv ℝ (doubleCutoffData χ A.phase f₀ n) z‖ ≤ G := by
  classical
  obtain ⟨η⟩ := phaseCutoffFamily_exists
  obtain ⟨E,hE,hη⟩ := η.gradient_bound
  obtain ⟨K,hK⟩ := radial_lip χ
  refine ⟨D+B*E+B*(K:ℝ),by positivity,?_⟩
  intro f₀ h₀ hval hder
  have hn (n : ℕ) : 1 ≤ (n:ℝ)+1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hp (n : ℕ) : 0 < (n:ℝ)+1 := by positivity
  let r (n : ℕ) : Phase → ℝ := fun z => χ.chi (‖z.1‖ / ((n:ℝ)+1))
  have hrs (n : ℕ) : ContDiff ℝ 1 (r n) :=
    radial_c1 χ (χ.smooth.of_le (by simp)) _ (hp n)
  have hrn (n : ℕ) (z : Phase) : 0 ≤ r n z :=
    χ.nonneg _ (div_nonneg (norm_nonneg _) (hp n).le)
  have hrl (n : ℕ) (z : Phase) : r n z ≤ 1 :=
    χ.le_one _ (div_nonneg (norm_nonneg _) (hp n).le)
  have hrd (n : ℕ) (z : Phase) : ‖fderiv ℝ (r n) z‖ ≤ K :=
    norm_fderiv_le_of_lipschitz ℝ (hK _ (hn n))
  have hfv := datum_le_value_bound W f₀ B hB hval
  have hlegacy (n : ℕ) : HFM.InitialData W.legacy (doubleCutoffData χ η f₀ n) := by
    have hh := cutoff_initialData_legacy W f₀ (fun z => r n z * η.cutoff n z) h₀
      ((hrs n).mul (η.smooth n)) ((η.compact n).mul_left)
      (fun z => mul_nonneg (hrn n z) (η.nonneg n z))
      (fun z => (mul_le_mul_of_nonneg_right (hrl n z) (η.nonneg n z)).trans (by simpa using η.le_one n z))
    convert hh using 1
    funext z
    dsimp [doubleCutoffData,truncatedData,r]
    ring
  have hbounds (n : ℕ) (z : Phase) :
      |doubleCutoffData χ η f₀ n z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2 ∧
      ‖fderiv ℝ (doubleCutoffData χ η f₀ n) z‖ ≤ D+B*E+B*(K:ℝ) := by
    have hmult : |r n z * (f₀ z * η.cutoff n z)| ≤ |f₀ z| := by
      rw [abs_mul,abs_mul,abs_of_nonneg (hrn n z),abs_of_nonneg (η.nonneg n z)]
      exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (η.nonneg n z)) (hrl n z)).trans (mul_le_of_le_one_right (abs_nonneg _) (η.le_one n z))
    constructor
    · exact hmult.trans (hval z)
    · have hd1 := (hrs n).differentiable (by norm_num)
      have hd2 := h₀.1.differentiable (by norm_num)
      have hd3 := (η.smooth n).differentiable (by norm_num)
      change ‖fderiv ℝ (r n * (f₀ * η.cutoff n)) z‖ ≤ _
      rw [fderiv_mul (hd1 z) ((hd2 z).mul (hd3 z)),fderiv_mul (hd2 z) (hd3 z)]
      calc
        _ ≤ ‖r n z • (f₀ z • fderiv ℝ (η.cutoff n) z + η.cutoff n z • fderiv ℝ f₀ z)‖ +
            ‖(f₀ z * η.cutoff n z) • fderiv ℝ (r n) z‖ := norm_add_le _ _
        _ ≤ 1 * (B*E+1*D) + (B*1)*(K:ℝ) := by
          have hi : ‖f₀ z • fderiv ℝ (η.cutoff n) z + η.cutoff n z • fderiv ℝ f₀ z‖ ≤ B*E+D := by
            apply (norm_add_le _ _).trans
            simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (η.nonneg n z)]
            exact add_le_add
              (mul_le_mul (hfv z) (hη n z) (norm_nonneg _) hB)
              ((mul_le_mul (η.le_one n z) (hder z) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).trans_eq (one_mul D))
          simp only [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hrn n z),
            abs_of_nonneg (η.nonneg n z),one_mul]
          exact add_le_add
            ((mul_le_mul (hrl n z) hi (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).trans_eq (one_mul _))
            (mul_le_mul (mul_le_mul (hfv z) (η.le_one n z) (η.nonneg n z) hB)
              (hrd n z) (norm_nonneg _) (by positivity))
        _ = _ := by ring
  refine ⟨⟨η,hlegacy,⟨B,D+B*E+B*(K:ℝ),hB,by positivity,hbounds⟩,?_⟩,hbounds⟩
  · intro A hA
    obtain ⟨R,hR,hbound⟩ := hA.isBounded.exists_pos_norm_lt
    obtain ⟨n₀,hn₀⟩ := exists_nat_ge R
    refine ⟨n₀,fun n hn z hz => ?_⟩
    have hzR : ‖z‖ ≤ (n:ℝ)+1 := by
      have hn' : (n₀:ℝ) ≤ n := by exact_mod_cast hn
      linarith [hbound z hz]
    have he := η.one_on_ball n z hzR
    have hs : χ.chi (‖z.1‖ / ((n:ℝ)+1)) = 1 :=
      χ.one _ ⟨div_nonneg (norm_nonneg _) (hp n).le,
        (div_le_one (hp n)).2 ((norm_fst_le z).trans hzR)⟩
    simp [doubleCutoffData,truncatedData,he,hs]

theorem approximateInitialData_exists (W : Exponents) (χ : Cutoff)
    (f₀ : Phase → ℝ) (h₀ : InitialData W f₀) :
    Nonempty (ApproximateInitialData W χ f₀) := by
  obtain ⟨B,hB,hval⟩ := h₀.2.2.1
  obtain ⟨D,hD,hder⟩ := h₀.2.2.2
  obtain ⟨_,_,h⟩ := approximateInitialData_family W χ B D hB hD
  obtain ⟨A,_⟩ := h f₀ h₀ hval hder
  exact ⟨A⟩

theorem nr_global_approximants (W : Exponents) (χ : Cutoff)
    (f₀ : Phase → ℝ) (h₀ : InitialData W f₀) (S : ℝ) (hS : 0 ≤ S) :
    ∃ A : ApproximateInitialData W χ f₀,
      ∃ C : ℝ, 0 ≤ C ∧ ∃ f : ℕ → Distribution,
        (∀ n, HFM.GlobalClassical W.legacy .nonrelativistic
          (doubleCutoffData χ A.phase f₀ n) (f n)) ∧
        ∀ n, ∃ Z : Characteristics .nonrelativistic (S + 1)
          (doubleCutoffData χ A.phase f₀ n) (f n),
          momentumIncrement Z S ≤ ENNReal.ofReal C := by
  classical
  obtain ⟨A⟩ := approximateInitialData_exists W χ f₀ h₀
  obtain ⟨B,hB,hval⟩ := h₀.2.2.1
  obtain ⟨R,C,hR,hC,hbound⟩ :=
    HFM.Evolution.Remaining.NRAssembly.Active64.lemma_6_4_candidate_value W.legacy χ B hB S hS
  have hbase (n : ℕ) : HFM.InitialData W.legacy (fun z => f₀ z * A.phase.cutoff n z) :=
    cutoff_initialData_legacy W f₀ (A.phase.cutoff n) h₀ (A.phase.smooth n)
      (A.phase.compact n) (A.phase.nonneg n) (A.phase.le_one n)
  have hvalue (n : ℕ) (z : Phase) :
      |f₀ z * A.phase.cutoff n z| ≤ B * HFM.spatialWeight W.legacy z.1 *
          HFM.momentumWeight W.legacy z.2 := by
    have hh : |f₀ z * A.phase.cutoff n z| ≤ |f₀ z| := by
      rw [abs_mul,abs_of_nonneg (A.phase.nonneg n z)]
      exact mul_le_of_le_one_right (abs_nonneg _) (A.phase.le_one n z)
    simpa [HFM.spatialWeight,HFM.momentumWeight,Exponents.legacy,spatialWeight,momentumWeight] using hh.trans (hval z)
  have hex (n : ℕ) := HFM.theorem_1_1 W.legacy .nonrelativistic _ (A.legacy n)
  choose f hf using fun n => Exists.imp (fun _ h => h.1) (hex n)
  refine ⟨A,C,hC,f,hf,?_⟩
  intro n
  have hl := HFM.MainChain.global_restrict (hf n) (S+1) (by linarith)
  obtain ⟨Z,_⟩ := HFM.Evolution.classical_characteristics W.legacy .nonrelativistic _ (S+1) (f n) (A.legacy n) hl
  refine ⟨Z,?_⟩
  have hb := (hbound _ (hbase n) (hvalue n)).2 ((n:ℝ)+1) (by have := Nat.cast_nonneg (α := ℝ) n; linarith) (S+1)
    (by linarith) (f n) hl Z
  exact hb.2.2

end HFM.Revised
