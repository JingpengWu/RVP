import V3Local.Work
import V3Local.FarField

/-! # Lemma 6.5 by the first-hit argument of (6.26)–(6.30)

All sufficiently large radii work. The smallness condition is precisely
the one on page 48. The field bound in (6.25) is chosen before the radius.
No prior bound on the full momentum increment is used.
-/
noncomputable section
open MeasureTheory Set Filter
open HFM.Evolution HFM.Evolution.Remaining HFM.Evolution.Remaining.NRAssembly.Active64
open HFM.RevisedReplay HFM.MinimalKernelPort
open scoped ENNReal Topology
namespace HFM.Revised.V3Local.Exterior
set_option maxHeartbeats 1800000

/-- Last step of (6.30) on page 49. -/
theorem absorb (m c e : ℝ≥0∞) (hm : m ≠ ⊤) (hce : m = c+e)
    (δ : ℝ) (hd : 0 ≤ δ) (hs : δ ≤ 1/3)
    (hb : ENNReal.ofReal (1-δ)*e ≤ ENNReal.ofReal δ*m) :
    m ≤ 2*c := by
  have hc : c ≠ ⊤ := ne_top_of_le_ne_top hm (hce ▸ le_add_right le_rfl)
  have he : e ≠ ⊤ := ne_top_of_le_ne_top hm (hce ▸ le_add_left le_rfl)
  have heq : m.toReal = c.toReal+e.toReal := by rw [hce,ENNReal.toReal_add hc he]
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm) hb
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by linarith : 0 ≤ 1-δ),
    ENNReal.toReal_ofReal hd] at hh
  have h1 := mul_le_mul_of_nonneg_right hs (ENNReal.toReal_nonneg (a := m))
  have h2 := mul_le_mul_of_nonneg_right hs (ENNReal.toReal_nonneg (a := e))
  have hr : m.toReal ≤ 2*c.toReal := by linarith
  apply (ENNReal.toReal_le_toReal hm (ENNReal.mul_ne_top (by norm_num) hc)).mp
  simpa using hr

theorem absorption {W T f₀ f} (h₀ : ValueInitial W f₀)
    (hf : ValueLocal W .nonrelativistic f₀ T f)
    (Z : Characteristics .nonrelativistic T f₀ f) (S R B : ℝ)
    (hS : 0 ≤ S) (hST : S < T) (hB : 0 ≤ B) (hsmall : B*S ≤ 1/3)
    (hm : (∫⁻ z, ENNReal.ofReal (f₀ z)) < ⊤)
    (hrem : ∀ t ∈ Icc (0:ℝ) S, ∀ x,
      ‖electricField (population Z (activeLabels Z S R)ᶜ) t x‖ ≤ B)
    (hρ : ∀ t ∈ Icc (0:ℝ) S, coulombPotential (density (population Z (stopped Z S R t)) t)
      ≤ ENNReal.ofReal B) :
    mass f₀ (activeLabels Z S R) ≤ 2 * mass f₀ {z : Phase | ‖z.1‖ ≤ R} := by
  have hfin : mass f₀ (activeLabels Z S R) ≠ ⊤ :=
    (lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hm).ne
  obtain ⟨hl,hu⟩ := eq_6_30 h₀ hf Z S R B hS hST hB hrem hρ
  exact absorb _ _ _ hfin (active_mass_partition_revised Z S R hS hST)
    (B*S) (mul_nonneg hB hS) hsmall (hl.trans hu)

/-- (6.25) uniformly for all real N ≥ 1 and all sufficiently large R.
The two constants F, M also control the background field and active mass
when applying Proposition 6.4. F is independent of R. -/
theorem lemma_6_5 (W : Exponents) (χ : Cutoff) (B S : ℝ) (hB : 0 ≤ B) (hS : 0 < S) :
    ∃ F : ℝ, 0 < F ∧ ∀ᶠ R : ℝ in atTop, 4*S+2 ≤ R ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ g : Phase → ℝ, InitialData W g →
      (∀ z, |g z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
      2 * mass g {z : Phase | ‖z.1‖ ≤ R} ≤ ENNReal.ofReal M ∧
      ∀ N : ℝ, 1 ≤ N → ∀ (T : ℝ), S < T → ∀ f : Distribution,
        LocalClassicalOpen W .nonrelativistic (truncatedData χ g N) T f →
        ∀ Z : Characteristics .nonrelativistic T (truncatedData χ g N) f,
        mass (truncatedData χ g N) (activeLabels Z S R) ≤ 2 * mass g {z : Phase | ‖z.1‖ ≤ R} ∧
        ∀ t ∈ Icc 0 S, ∀ x, ‖electricField (population Z (activeLabels Z S R)ᶜ) t x‖ ≤ F := by
  obtain ⟨C,hC,h⟩ := eq_6_27_28 W S hS.le
  refine ⟨1/S,by positivity,?_⟩
  filter_upwards [large_radius W S C B hS.le hC.le hB] with R hR
  obtain ⟨M,hM,hcore⟩ :=
    «HFM.Evolution.Remaining.NRAssembly.Active64.uniform_core_mass_value» W.legacy B R hB
  refine ⟨hR.1,M,hM,?_⟩
  intro g hg he
  have hv (z : Phase) : |g z| ≤ B * HFM.spatialWeight W.legacy z.1 * HFM.momentumWeight W.legacy z.2 :=
    by simpa [HFM.spatialWeight,HFM.momentumWeight,Exponents.legacy,spatialWeight,momentumWeight] using he z
  refine ⟨hcore g (revised_to_value_initial W g hg) hv,?_⟩
  intro N hN T hST f hf Z
  have hN₀ := spatial_cutoff_initial W χ g hg N hN
  have hl := open_to_value_local W _ _ _ _ hf
  let D := C * B * decay W R
  have hD : 0 ≤ D := mul_nonneg (by positivity) (decay_pos W R).le
  have hsmall : D*S ≤ 1/3 := hR.2
  have hh := h B R (truncatedData χ g N) hB hR.1 (fun z => (eq_6_26 W χ g hg B he N hN z).2.2)
    T hST f Z
  have hrem (t : ℝ) (ht : t ∈ Icc 0 S) (x : Space) :
      ‖electricField (population Z (activeLabels Z S R)ᶜ) t x‖ ≤ D :=
    (ENNReal.ofReal_le_ofReal_iff hD).mp (((hh t ht).1 x).trans (hh t ht).2.1)
  have hm := V3Chain.spatial_finite_mass W χ g hg N hN
  have hmass := absorption (revised_to_value_initial W _ hN₀) hl Z S R D hS.le hST hD
    hsmall hm hrem (fun t ht => (hh t ht).2.2.1)
  refine ⟨hmass.trans (mul_le_mul_right ?_ _),?_⟩
  · exact lintegral_mono (fun z => ENNReal.ofReal_le_ofReal (eq_6_26 W χ g hg B he N hN z).2.1)
  · exact fun t ht x => (hrem t ht x).trans ((le_div_iff₀ hS).mpr (by linarith))

#print axioms absorb
#print axioms lemma_6_5
end HFM.Revised.V3Local.Exterior
