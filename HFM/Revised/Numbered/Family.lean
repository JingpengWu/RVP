import HFM.Revised.Numbered.Extract
import HFM.Revised.Manuscript
import HFM.Revised.OpenCharacteristics

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace HFM.Revised.Numbered.Family
open Evolution Remaining

/-- All solutions with the same exponents, time horizon and upper bound B
on the weighted initial value. No common bound on the derivative is needed. -/
structure Sample (W : Exponents) (T B : ℝ) where
  initial : Phase → ℝ
  solution : Distribution
  data : InitialData W initial
  nonneg : 0 ≤ B
  envelope : ∀ z, |initial z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2
  classical : LocalClassicalOpen W .relativistic initial T solution
  flow : Characteristics .relativistic T initial solution

theorem Sample.bounded {W T B} (d : Sample W T B) : InitialData W d.initial :=
  ⟨d.data.1,d.data.2.1,⟨B,d.nonneg,d.envelope⟩,d.data.2.2.2⟩

/-- Every classical solution from (1.5) with weighted norm at most B is
represented. In particular, the common envelope keeps exactly the given B. -/
theorem covers (W : Exponents) (T B : ℝ) (f₀ : Phase → ℝ) (f : Distribution)
    (h₀ : ManuscriptData W f₀)
    (hB : lpNorm (fun z : Phase => bracket z.1 ^ W.a * gamma z.2 ^ W.b * f₀ z)
      ∞ volume ≤ B)
    (hf : LocalClassicalOpen W .relativistic f₀ T f) :
    ∃ d : Sample W T B, d.initial = f₀ ∧ d.solution = f := by
  let g (z : Phase) := bracket z.1 ^ W.a * gamma z.2 ^ W.b * f₀ z
  have hc : Continuous g := by
    have h := h₀.1.continuous
    unfold g gamma bracket
    fun_prop (disch := linarith [W.a_gt, W.b_gt])
  have ha : ∀ᵐ z ∂volume, ‖g z‖ ≤ B :=
    (ae_le_lpNorm_exponent_top h₀.2.2.2).mono fun _ h => h.trans hB
  have hall (z : Phase) : ‖g z‖ ≤ B :=
    (isClosed_le hc.norm continuous_const).closure_subset (volume.dense_of_ae ha z)
  obtain ⟨Z, _⟩ := OpenFlow.classical_characteristics W .relativistic f₀ T f hf
  refine ⟨⟨f₀,f,(initialData_iff_manuscriptData W f₀).mpr h₀,
    (norm_nonneg _).trans (hall 0), ?_,hf,Z⟩,rfl,rfl⟩
  intro z
  have hx : 0 < bracket z.1 := by unfold bracket; positivity
  have hp : 0 < gamma z.2 := by unfold gamma bracket; positivity
  have hz := hall z
  unfold g at hz
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity :
    0 < bracket z.1 ^ W.a * gamma z.2 ^ W.b)] at hz
  unfold spatialWeight momentumWeight
  rwa [Real.rpow_neg hx.le, Real.rpow_neg hp.le, mul_assoc B, ← mul_inv, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), mul_comm |f₀ z|]

end HFM.Revised.Numbered.Family
