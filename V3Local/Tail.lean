import V3.Tail612

/-!
# The exact norm version of (6.12), including Lebesgue labels

The density of a transported population changes only on a null set if the
initial labels are changed on a null set, at each time separately.
Consequently the Borel representative proof also gives the two Lebesgue
norm inequalities, with the actual active mass as the L¹ constant.
-/
noncomputable section
open MeasureTheory Set Filter HFM HFM.Revised HFM.Revised.Numbered
open HFM.Evolution HFM.Evolution.Remaining
open scoped ENNReal Topology
namespace ArXivV3.Scope
set_option maxHeartbeats 1500000

theorem high_density_ae {T : ℝ} {a : Phase → ℝ} {u : Distribution} (Z : ClosedFlow T a u)
    {L J : Set Phase} (h : L =ᵐ[volume] J) (P t : ℝ) (ht : t ∈ Icc 0 T) :
    density (population Z.toOpen L - low Z L P) t =ᵐ[volume]
    density (population Z.toOpen J - low Z J P) t := by
  have hl : low Z L P t =ᵐ[volume] low Z J P t :=
    populations_ae Z (ae_eq_set_inter h (EventuallyEq.rfl)) t ht
  have he : (population Z.toOpen L - low Z L P) t =ᵐ[volume]
      (population Z.toOpen J - low Z J P) t :=
    (populations_ae Z h t ht).sub hl
  have hp : ∀ᵐ x : Space, ∀ᵐ p : Space, (population Z.toOpen L - low Z L P) t (x,p) =
      (population Z.toOpen J - low Z J P) t (x,p) :=
    Measure.ae_ae_of_ae_prod (p := fun q => (population Z.toOpen L - low Z L P) t q =
      (population Z.toOpen J - low Z J P) t q) he
  filter_upwards [hp] with y hy
  exact integral_congr_ae hy

theorem eq_6_12 (b C₀ : ℝ) (hb : 3 < b) (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Phase → ℝ) (T : ℝ) (u : Distribution), 0 < T →
      Datum a → Bounds T u → ∀ Z : ClosedFlow T a u,
      ∀ F M B₀ : ℝ, 0 ≤ F → 0 ≤ M → 0 ≤ B₀ → ∀ A : Active67 Z b C₀ F M B₀,
      ∀ P t : ℝ, 2 ≤ P → t ∈ Icc 0 T →
      momentumIncrement Z.toOpen t ≤ ENNReal.ofReal P →
      let r := density (population Z.toOpen A.labels - low Z A.labels P) t
      Integrable r ∧ eLpNorm r ∞ volume ≤ ENNReal.ofReal (C * P ^ (3-b)) ∧
        eLpNorm r 1 volume ≤ ENNReal.ofReal M := by
  obtain ⟨C,hC,hh⟩ := ArXivV3.eq_6_12 b C₀ hb hC₀
  refine ⟨C,hC,?_⟩
  intro a T u hT h₀ hu Z F M B₀ hF hM hB A P t hP ht hQ r
  obtain ⟨D,hD⟩ := active_borel Z h₀ hu hT hb hC₀ hF hB A
  let s := density (population Z.toOpen D.labels - activeLow D.toOpen P) t
  have he : s =ᵐ[volume] r := high_density_ae Z hD P t ht
  obtain ⟨hpos,hi,hm⟩ := hh (exps b hb) rfl a T u h₀ Z F M B₀ hM D P t hP ht hQ
  refine ⟨hi.congr he, ?_, ?_⟩
  · rw [← eLpNorm_congr_ae he,eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]
    refine essSup_le_of_ae_le _ ?_
    apply Eventually.of_forall
    intro x
    have hn : 0 ≤ s x := (hpos x).1
    change ‖s x‖ₑ ≤ ENNReal.ofReal (C * P ^ (3 - b))
    rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg hn]
    exact ENNReal.ofReal_le_ofReal (hpos x).2
  · rw [← eLpNorm_congr_ae he,eLpNorm_one_eq_lintegral_enorm,
      ← ofReal_integral_norm_eq_lintegral_enorm hi]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.norm_eq_abs] using hm
#print axioms eq_6_12

end ArXivV3.Scope
