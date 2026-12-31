import V3.ScopeBound
import HFM.Revised.Numbered.Field

/-!
# Lemma 2.1 with the Lebesgue essential norm, and (2.4)

We also allow Lebesgue measurable densities rather than insisting on Borel
representatives in the absolute convergence statement. The logarithmic
bound uses the essential supremum of the radial envelope. A value of R at
zero above that supremum cannot change the conclusion.
-/
noncomputable section
open MeasureTheory Set Filter HFM HFM.Revised HFM.F03Field
open scoped ENNReal Topology
namespace ArXivV3.Coulomb
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

private theorem radial_measurable {R : ℝ → ℝ} (hd : AntitoneOn R (Ici 0)) :
    Measurable (fun r : Ici (0:ℝ) => R r) :=
  (show Antitone (fun r : Ici (0:ℝ) => R r) from fun x y h => hd x.2 y.2 h).measurable

theorem eq_2_2 (R : ℝ → ℝ) (hn : ∀ r ∈ Ici 0, 0 ≤ R r) (hd : AntitoneOn R (Ici 0))
    (hi : IntegrableOn R (Ici 0)) (ρ : Space → ℝ) (hm : AEMeasurable ρ volume)
    (hdom : ∀ᵐ y : Space, |ρ y| ≤ R ‖y‖) :
    coulombPotential (fun y => R ‖y‖) = ENNReal.ofReal (4*Real.pi * ∫ r in Ici (0:ℝ), R r) ∧
    ∀ x, Integrable (fun y => ρ y • coulomb (x-y)) ∧
      ‖field ρ x‖ ≤ 4*Real.pi * ∫ r in Ici (0:ℝ), R r := by
  have hR := radial_measurable hd
  refine ⟨radial_potential_eq R hR hn hd hi,?_⟩
  let s : Set Space := {y | |hm.mk ρ y| ≤ R ‖y‖}
  have hs : MeasurableSet s := measurableSet_le hm.measurable_mk.abs
    (hR.comp (continuous_norm.subtype_mk (fun y => norm_nonneg y)).measurable)
  let g := s.indicator (hm.mk ρ)
  have hg : Measurable g := hm.measurable_mk.indicator hs
  have hb (y : Space) : |g y| ≤ R ‖y‖ := by
    by_cases h : y ∈ s
    · rwa [show g y = hm.mk ρ y by exact indicator_of_mem h _]
    rw [show g y = 0 from indicator_of_notMem h _,abs_zero]; exact hn _ (norm_nonneg _)
  have he : g =ᵐ[volume] ρ := by
    filter_upwards [hm.ae_eq_mk,hdom] with y hy hy'
    rw [hy] at hy'
    exact (indicator_of_mem (show y ∈ s from hy') _).trans hy.symm
  intro x
  have heq : (fun y => g y • coulomb (x-y)) =ᵐ[volume] (fun y => ρ y • coulomb (x-y)) := by
    filter_upwards [he] with y hy
    rw [hy]
  obtain ⟨h₁,h₂⟩ := field_le_radial R hR hn hd hi g hg hb x
  exact ⟨h₁.congr heq,by rw [field,← integral_congr_ae heq]; exact h₂⟩

theorem eq_2_3 (β M B : ℝ) (hβ : 0 < β) (hb : β < 1) (hM : 0 ≤ M) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ → ℝ,
      (∀ r ∈ Ici 0, 0 ≤ R r) → AntitoneOn R (Ici 0) → IntegrableOn R (Ici 0) →
      eLpNorm (fun y : Space => R ‖y‖) ∞ volume ≤ ENNReal.ofReal M →
      4 * Real.pi * (∫ r in Ici (0:ℝ), R r) ≤ B →
      ∀ H ρ, Continuous ρ → HolderControl β H ρ → (∀ y, |ρ y| ≤ R ‖y‖) →
      ContDiff ℝ 1 (field ρ) ∧ ∀ x, ‖fderiv ℝ (field ρ) x‖ ≤ C*(1+Real.log (1+H)) := by
  obtain ⟨C,hC,h⟩ := Numbered.lemma_2_1 β M B hβ hb hM hB
  refine ⟨C,hC,?_⟩
  intro R hn hd hi hR hI H ρ hc hh hdom
  have ha : ∀ᵐ y : Space, |ρ y| ≤ M := by
    filter_upwards [ArXivV3.Scope.ae_norm hM hR] with y hy
    exact (hdom y).trans ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hy))
  have hm (y : Space) : |ρ y| ≤ M :=
    (isClosed_le hc.abs (continuous_const (y:=M))).closure_subset (volume.dense_of_ae ha y)
  let V (r : ℝ) := min (R r) M
  have hv (r) (hr : r ∈ Ici (0:ℝ)) : 0 ≤ V r := le_min (hn r hr) hM
  have hd' : AntitoneOn V (Ici 0) := fun _ hi _ hj hij => min_le_min (hd hi hj hij) le_rfl
  have hvi : IntegrableOn V (Ici 0) := by
    have hm' : AEStronglyMeasurable V (volume.restrict (Ici (0:ℝ))) :=
      hi.aestronglyMeasurable.inf aestronglyMeasurable_const
    apply hi.mono' hm'
    filter_upwards [ae_restrict_mem (measurableSet_Ici (a := (0:ℝ)))] with r hr
    rw [Real.norm_eq_abs,abs_of_nonneg (hv r hr)]
    exact min_le_left _ _
  have hle : (∫ r in Ici (0:ℝ), V r) ≤ (∫ r in Ici (0:ℝ), R r) :=
    integral_mono hvi hi (fun _ => min_le_left _ _)
  exact h V hv hd' hvi (min_le_right _ _) ((mul_le_mul_of_nonneg_left hle
    (by positivity : 0 ≤ 4*Real.pi)).trans hI) H ρ hc hh (fun y => le_min (hdom y) (hm y))

private theorem potential_identity (ρ : Space → ℝ) (x : Space)
    (hi : Integrable (fun y => ρ y • coulomb (x-y))) :
    ENNReal.ofReal (potential ρ x) = ∫⁻ y, ENNReal.ofReal (|ρ y|/‖x-y‖^2) := by
  rw [potential,ofReal_integral_eq_lintegral_ofReal hi.norm (.of_forall fun _ => norm_nonneg _)]
  apply lintegral_congr
  intro y
  rw [norm_smul,Real.norm_eq_abs,F03Kernel.norm_coulomb,div_eq_mul_inv]

/-- The C¹ bound in (2.4) for all 0 < ε ≤ 1. In particular, the far term
uses the actual potential of |ρ|. Its finiteness is part of the conclusion. -/
theorem eq_2_4 (R : ℝ → ℝ) (hn : ∀ r ∈ Ici 0, 0 ≤ R r) (hd : AntitoneOn R (Ici 0))
    (hi : IntegrableOn R (Ici 0)) (ρ : Space → ℝ) (hc : Continuous ρ)
    (hdom : ∀ y, |ρ y| ≤ R ‖y‖) (β H : ℝ) (hβ : 0 < β) (hb : β < 1)
    (hh : HolderControl β H ρ) :
    MemLp ρ ∞ volume ∧ coulombPotential ρ < ⊤ ∧ ContDiff ℝ 1 (field ρ) ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x,
      ‖field ρ x‖ + ‖fderiv ℝ (field ρ) x‖ ≤
        (48*Real.pi + 256*Real.pi/β) * (H*ε^β) +
        (8*Real.pi + 512*Real.pi*Real.log (1/ε)) * lpNorm ρ ∞ volume +
        65 * (coulombPotential ρ).toReal := by
  have hM := hn _ (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)
  have hρ (y : Space) : |ρ y| ≤ R 0 := (hdom y).trans (hd (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (norm_nonneg _) (norm_nonneg _))
  have hLp : MemLp ρ ∞ volume := memLp_top_of_bound hc.aestronglyMeasurable (R 0)
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hρ y)
  have hN (x : Space) : |ρ x| ≤ lpNorm ρ ∞ volume := by
    rw [← Real.norm_eq_abs]
    exact (isClosed_le hc.norm continuous_const).closure_subset
      (volume.dense_of_ae (ae_le_lpNorm_exponent_top hLp) x)
  have hhint := field_le_radial R (radial_measurable hd) hn hd hi ρ hc.measurable hdom
  have hp : coulombPotential ρ < ⊤ := by
    apply lt_of_le_of_lt (b := coulombPotential (fun y => R ‖y‖))
    · refine iSup_mono (fun x => lintegral_mono ?_)
      intro y
      dsimp only
      rw [abs_of_nonneg (hn _ (norm_nonneg y))]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hdom y) (sq_nonneg _))
    rw [radial_potential_eq R (radial_measurable hd) hn hd hi]
    exact ENNReal.ofReal_lt_top
  have hB : 0 ≤ 4 * Real.pi * (∫ r in Ici (0:ℝ), R r) :=
    mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ici hn)
  obtain ⟨_,_,h⟩ := Numbered.lemma_2_1 β _ _ hβ hb hM hB
  have hC := (h R hn hd hi le_rfl le_rfl H ρ hc hh hdom).1
  refine ⟨hLp,hp,hC,?_⟩
  intro ε he he1 x
  have hw : potential ρ x ≤ (coulombPotential ρ).toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal hp.ne).mp
    rw [potential_identity _ x (hhint x).1]
    exact le_iSup (fun z => ∫⁻ y, ENNReal.ofReal (|ρ y|/‖z-y‖^2)) x
  have heq : Real.log (1/ε) = |Real.log ε| := by
    rw [one_div,Real.log_inv,abs_of_nonpos (Real.log_nonpos he.le he1)]
  have h0 : ‖field ρ x‖ ≤ potential ρ x := norm_integral_le_integral_norm _
  have h1 := gradient_epsilon ρ β _ _ hβ hh.1 hN hh.2 (fun y => (hhint y).1)
    (hC.differentiable one_ne_zero) ε he he1 x
  rw [heq]
  linarith

#print axioms ArXivV3.Coulomb.eq_2_2
#print axioms ArXivV3.Coulomb.eq_2_3
#print axioms ArXivV3.Coulomb.eq_2_4
end ArXivV3.Coulomb
