import V3Local.Exterior
import V3Local.Stopping

/-! # Sharp far-field estimates for the two populations of Lemma 6.5

The use of the actual hit time in the final display is justified by
stopped_eq. The choice of the radius is independent of the data with a
fixed upper bound B. No momentum increment bound is used here.
-/
noncomputable section
open MeasureTheory Set Filter
open HFM.Evolution HFM.Evolution.Remaining HFM.Evolution.Remaining.NRAssembly.Active64
open scoped ENNReal Topology
namespace HFM.Revised.V3Local.Exterior
set_option maxHeartbeats 1800000

theorem eq_6_26 (W : Exponents) (χ : Cutoff) (g : Phase → ℝ)
    (hg : InitialData W g) (B : ℝ)
    (he : ∀ z, |g z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2)
    (N : ℝ) (hN : 1 ≤ N) (z : Phase) :
    0 ≤ truncatedData χ g N z ∧ truncatedData χ g N z ≤ g z ∧
    |truncatedData χ g N z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2 := by
  have ha : 0 ≤ ‖z.1‖ / N := div_nonneg (norm_nonneg _) (by linarith)
  have hn : 0 ≤ truncatedData χ g N z := mul_nonneg (χ.nonneg _ ha) (hg.2.1 z)
  have hl : truncatedData χ g N z ≤ g z := mul_le_of_le_one_left (hg.2.1 z) (χ.le_one _ ha)
  exact ⟨hn,hl,by rw [abs_of_nonneg hn]; exact hl.trans ((le_abs_self _).trans (he z))⟩

/-- Same constant in (6.27) and (6.28). Applies to any such datum, including
every individual spatial cutoff via eq_6_26. -/
theorem eq_6_27_28 (W : Exponents) (S : ℝ) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B R : ℝ) (g : Phase → ℝ), 0 ≤ B → 4*S+2 ≤ R →
      (∀ z, |g z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
      ∀ (T : ℝ) (hST : S < T) (u : Distribution) (Z : Characteristics .nonrelativistic T g u),
      ∀ t ∈ Icc 0 S,
      let A := activeLabels Z S R
      let r := population Z Aᶜ
      let k := population Z (stopped Z S R t)
      (∀ x, ENNReal.ofReal ‖electricField r t x‖ ≤ coulombPotential (density r t)) ∧
      coulombPotential (density r t) ≤ ENNReal.ofReal (C * B * decay W R) ∧
      coulombPotential (density k t) ≤ ENNReal.ofReal (C * B * decay W R) ∧
      Measurable (hit Z S R hST) ∧
      ∀ z, k t (Z.flow t z) =
        (exteriorActive_revised Z S R ∩ {w | ENNReal.ofReal t < hit Z S R hST w}).indicator g z := by
  obtain ⟨C,hC,h⟩ := tail_bound W S hS
  refine ⟨C,hC,?_⟩
  intro B R g hB hR he T hST u Z t ht A r k
  have htT : t ∈ times T := ⟨ht.1,ht.2.trans_lt hST⟩
  have h₁ := h B R g hB hR he T u Z t htT ht.2
  refine ⟨field_le r t,h₁ Aᶜ ?_,h₁ (stopped Z S R t) ?_,hit_measurable Z S R hS hST,?_⟩
  · intro z hz
    obtain ⟨hZ,hist⟩ := inactive_increment_revised Z S R z hz
    exact ⟨hZ,fun s hs => hist s ⟨hs.1,hs.2.trans ht.2⟩⟩
  · intro z hz
    exact ⟨hz.1.2,(history_le_one_iff_revised Z t ht.1 z).mp (le_of_lt hz.2)⟩
  · intro z
    simp only [k,population,MeasurableEquiv.symm_apply_apply,stopped_eq Z S R hST t ht]

theorem large_radius (W : Exponents) (S C B : ℝ)
    (hS : 0 ≤ S) (hC : 0 ≤ C) (hB : 0 ≤ B) :
    ∀ᶠ R : ℝ in atTop, 4*S+2 ≤ R ∧ C*B*decay W R*S ≤ 1/3 := by
  have ht : Tendsto (fun R : ℝ => C*B*R^(1-W.a)*S) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (sub_pos.mpr W.a_gt)).const_mul (C*B)).mul_const S
    simpa only [mul_zero,zero_mul,neg_sub] using h
  filter_upwards [eventually_ge_atTop (4*S+2),ht.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/3))] with R hR h
  have hp : 0 < R := by linarith
  have hr : R ≤ Real.sqrt (1+R^2) :=
    (Real.le_sqrt hp.le (by positivity)).mpr (by linarith)
  have hd : decay W R ≤ R^(1-W.a) :=
    Real.rpow_le_rpow_of_nonpos hp hr (by linarith [W.a_gt])
  exact ⟨hR,(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
    (mul_nonneg hC hB)) hS).trans h.le⟩

#print axioms eq_6_27_28
#print axioms large_radius
end HFM.Revised.V3Local.Exterior
