import V3Local.Main

/-!
# The original tail exponent in (6.26)–(6.28)

We retain the spatial indicator after transport and apply (6.2) and (6.3).
The same constant works simultaneously for all intervals of length S,
data bounds B, cutoffs, radii R ≥ 4S+2 and all measurable label sets
with the stated bounded history. In particular we use the strict stopped
population, which excludes the first hit, even on a plateau.
-/
noncomputable section
open MeasureTheory Set Filter
open HFM.Evolution HFM.Evolution.Remaining HFM.Evolution.Remaining.NRAssembly.Active64
open scoped ENNReal Topology
namespace HFM.Revised.V3Local.Exterior
set_option maxHeartbeats 1600000

def tail (W : Exponents) (R : ℝ) : Space → ℝ :=
  {y : Space | R / 2 < ‖y‖}.indicator (spatialWeight W)

def decay (W : Exponents) (R : ℝ) : ℝ := Real.sqrt (1 + R^2) ^ (1 - W.a)

theorem decay_pos (W : Exponents) (R : ℝ) : 0 < decay W R := by
  unfold decay
  positivity

theorem tail_pos (W : Exponents) (R : ℝ) (y : Space) : 0 ≤ tail W R y :=
  indicator_nonneg (fun x _ => by unfold spatialWeight bracket; positivity) _

/-- (6.26) and the bound with the transported indicator below it. -/
theorem envelope (W : Exponents) (S : ℝ) (hS : 0 ≤ S) :
    ∃ E : ℝ, 0 < E ∧ ∀ (B R : ℝ) (g : Phase → ℝ), 0 ≤ B → 4*S+2 ≤ R →
      (∀ z, |g z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
      ∀ (T : ℝ) (u : Distribution) (Z : Characteristics .nonrelativistic T g u),
      ∀ t ∈ times T, t ≤ S → ∀ L : Set Phase,
      (∀ z ∈ L, R < ‖z.1‖ ∧ ∀ s ∈ Icc (0:ℝ) t, ‖(Z.flow s z).2-z.2‖ ≤ 1) →
      ∀ q : Phase, |population Z L t q| ≤
        E * B * (tail W R (q.1 - t • q.2) * momentumWeight W q.2) := by
  obtain ⟨E,hE,htransfer⟩ := history_weight_transfer_revised W.legacy S hS
  refine ⟨E,hE,?_⟩
  intro B R g hB hR he T u Z t ht htS L hL q
  let z := (Z.flow t).symm q
  change |L.indicator g z| ≤ _
  by_cases hz : z ∈ L
  · obtain ⟨hfar,hist⟩ := hL z hz
    have hdis := bounded_history_displacement_revised Z t ht z hist
    have hflow : Z.flow t z = q := by simp [z]
    have hpx : ‖q.2-z.2‖ ≤ 1 := by simpa only [hflow] using hist t ⟨ht.1,le_rfl⟩
    have hxx : ‖q.1-t • q.2-z.1‖ ≤ 2*S := by rw [hflow] at hdis; linarith
    have hy : R / 2 < ‖q.1 - t • q.2‖ := by
      have hh := norm_sub_norm_le z.1 (q.1 - t • q.2)
      rw [norm_sub_rev z.1] at hh
      linarith
    rw [indicator_of_mem hz,tail,indicator_of_mem (show q.1 - t • q.2 ∈
      {y : Space | R/2 < ‖y‖} from hy)]
    have hw : spatialWeight W z.1 * momentumWeight W z.2 ≤
        E * (spatialWeight W (q.1 - t • q.2) * momentumWeight W q.2) :=
      by simpa [HFM.spatialWeight,HFM.momentumWeight,Exponents.legacy,transportedWeight,velocity,
        spatialWeight,momentumWeight] using htransfer t q z hxx hpx
    apply (he z).trans
    rw [mul_assoc B, mul_comm E B, mul_assoc B E]
    exact mul_le_mul_of_nonneg_left hw hB
  · rw [indicator_of_notMem hz,abs_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (tail_pos _ _ _)
      (by unfold momentumWeight gamma bracket; positivity))

theorem field_le (v : Distribution) (t : ℝ) (x : Space) :
    ENNReal.ofReal ‖electricField v t x‖ ≤ coulombPotential (density v t) := by
  apply le_trans _ (le_iSup (fun x : Space =>
    ∫⁻ y : Space, ENNReal.ofReal (|density v t y| / ‖x-y‖ ^ 2)) x)
  rw [ofReal_norm]
  apply (enorm_integral_le_lintegral_enorm (μ := volume)
    (fun y : Space => density v t y • coulomb (x-y))).trans
  apply lintegral_mono
  intro y
  dsimp only
  rw [← ofReal_norm,norm_smul,Real.norm_eq_abs,HFM.F03Kernel.norm_coulomb,div_eq_mul_inv]

theorem potential_le (W : Exponents) (R K : ℝ) (hK : 0 ≤ K) (v : Distribution) (t : ℝ)
    (h : ∀ q : Phase, |v t q| ≤ K * (tail W R (q.1 - t • q.2) * momentumWeight W q.2)) :
    coulombPotential (density v t) ≤ ENNReal.ofReal K *
      ((∫⁻ p : Space, ENNReal.ofReal (momentumWeight W p)) * coulombPotential (tail W R)) := by
  have hm : Measurable (tail W R) := by
    apply Measurable.indicator
    · unfold spatialWeight bracket
      fun_prop
    exact (isOpen_lt continuous_const continuous_norm).measurableSet
  apply iSup_le
  intro x
  apply le_trans _ (mul_le_mul_right (transported_potential_le W _ hm (tail_pos W R) t x)
    (ENNReal.ofReal K))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  have hh : ENNReal.ofReal |density v t y| ≤ ∫⁻ p : Space, ENNReal.ofReal |v t (y,p)| := by
    simpa only [density,← ofReal_norm, Real.norm_eq_abs] using
      (enorm_integral_le_lintegral_enorm (μ := volume) (fun p : Space => v t (y,p)))
  dsimp only
  rw [div_eq_mul_inv,ENNReal.ofReal_mul (abs_nonneg _),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply le_trans (mul_le_mul_left hh _)
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro p
  dsimp only
  rw [← ENNReal.ofReal_mul (abs_nonneg _),← ENNReal.ofReal_mul hK,← mul_div_assoc,
    div_eq_mul_inv]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (h (y,p)) (by positivity))

theorem half_decay (W : Exponents) (R : ℝ) :
    decay W (R/2) ≤ decay W R / (2:ℝ)^(1-W.a) := by
  have hh : Real.sqrt (1+R^2) / 2 ≤ Real.sqrt (1+(R/2)^2) := by
    have hn := Real.sqrt_nonneg (1+(R/2)^2)
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1+R^2),
      Real.sq_sqrt (by positivity : 0 ≤ 1+(R/2)^2)]
  have hw := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < Real.sqrt (1+R^2)/2)
    hh (by linarith [W.a_gt] : 1-W.a ≤ 0)
  rw [Real.div_rpow (by positivity) (by norm_num)] at hw
  exact hw

theorem tail_bound (W : Exponents) (S : ℝ) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B R : ℝ) (g : Phase → ℝ), 0 ≤ B → 4*S+2 ≤ R →
      (∀ z, |g z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
      ∀ (T : ℝ) (u : Distribution) (Z : Characteristics .nonrelativistic T g u),
      ∀ t ∈ times T, t ≤ S → ∀ L : Set Phase,
      (∀ z ∈ L, R < ‖z.1‖ ∧ ∀ s ∈ Icc (0:ℝ) t, ‖(Z.flow s z).2-z.2‖ ≤ 1) →
      coulombPotential (density (population Z L) t) ≤ ENNReal.ofReal (C * B * decay W R) := by
  obtain ⟨E,hE,henv⟩ := envelope W S hS
  let I := ∫ p : Space, momentumWeight W p
  have hi : Integrable (momentumWeight W) := HFM.momentumWeight_integrable W.legacy
  have hn (p : Space) : 0 ≤ momentumWeight W p := by unfold momentumWeight gamma bracket; positivity
  have hI : 0 ≤ I := integral_nonneg hn
  let K := 4 * Real.pi * (1 + 1/(W.a-1))
  have ha : 0 < W.a-1 := by linarith [W.a_gt]
  have hK : 0 < K := by unfold K; positivity
  let D := E * I * K / (2:ℝ)^(1-W.a)
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨D+1,by positivity,?_⟩
  intro B R g hB hR hg T u Z t ht htS L hL
  have hT : coulombPotential (tail W R) ≤ ENNReal.ofReal (K * decay W (R/2)) :=
    spatial_tail_potential_le W (R/2) (by linarith)
  have hh := potential_le W R (E*B) (by positivity) _ t (henv B R g hB hR hg T u Z t ht htS L hL)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hn)] at hh
  apply hh.trans
  change ENNReal.ofReal (E*B) * (ENNReal.ofReal I * _) ≤ _
  apply le_trans (mul_le_mul_right (mul_le_mul_right hT (ENNReal.ofReal I)) _)
  rw [← ENNReal.ofReal_mul hI,← ENNReal.ofReal_mul (by positivity : 0 ≤ E*B)]
  apply ENNReal.ofReal_le_ofReal
  have hd := decay_pos W R
  calc
    _ ≤ E * B * (I * (K * (decay W R / (2:ℝ)^(1-W.a)))) := by
      gcongr
      exact half_decay W R
    _ = D * B * decay W R := by unfold D; ring
    _ ≤ _ := by gcongr; linarith
#print axioms tail_bound

end HFM.Revised.V3Local.Exterior
