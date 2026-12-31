import HFM.Revised.Numbered.Static
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Changing a representative on a null set. For the bond fields, fix x
and integrate along each affine map in r, discarding θ = 0, 1. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Matrix.Norms.Elementwise
namespace HFM.Revised.Numbered.Rep
open Static EnergyShell

def clip {α : Type} [MeasureSpace α] (g : α → ℝ) (x : α) :=
  min (g x) (lpNorm g ∞ volume)

theorem clip_eq {α : Type} [MeasureSpace α] {g : α → ℝ} (hg : MemLp g ∞ volume) :
    clip g =ᵐ[volume] g := by
  filter_upwards [ae_le_lpNorm_exponent_top hg] with x hx
  exact min_eq_left ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hx))

theorem momentum {g : E → ℝ} (hg : MemLp g ∞ volume) (hn : ∀ p, 0 ≤ g p) :
    BoundedMomentum (clip g) (lpNorm g ∞ volume) :=
  ⟨hg.aestronglyMeasurable.aemeasurable.min aemeasurable_const,
   fun p => le_min (hn p) lpNorm_nonneg, fun _ => min_le_right _ _⟩

theorem moments {g h : E → ℝ} (he : g =ᵐ[volume] h) : mom g = mom h := by
  funext w
  apply lintegral_congr_ae
  filter_upwards [he] with p hp
  rw [hp]

theorem pair {g h g' h' : E → ℝ} (he : g =ᵐ[volume] g') (he' : h =ᵐ[volume] h') :
    pairShell g h = pairShell g' h' := by
  funext n
  apply lintegral_congr_ae
  filter_upwards [he] with p hp
  apply lintegral_congr_ae
  filter_upwards [he'] with q hq
  rw [hp,hq]

def cut (g : Density) : Density := Function.curry (clip (Function.uncurry g))

theorem phase {g : Density} (hg : MemLp (Function.uncurry g) ∞ volume) (hn : ∀ x p, 0 ≤ g x p) :
    BoundedPhase (cut g) (lpNorm (Function.uncurry g) ∞ volume) :=
  ⟨hg.aestronglyMeasurable.aemeasurable.min aemeasurable_const,
   fun x p => le_min (hn x p) lpNorm_nonneg, fun _ _ => min_le_right _ _⟩

theorem support {g : Density} {x p : E} (h : cut g x p ≠ 0) : g x p ≠ 0 := by
  intro he
  apply h
  change min (g x p) (lpNorm (Function.uncurry g) ∞ volume) = 0
  rw [he,min_eq_left lpNorm_nonneg]

abbrev Same (g h : Density) :=
  Function.uncurry g =ᵐ[(volume : Measure E).prod volume] Function.uncurry h

theorem cut_eq {g : Density} (hg : MemLp (Function.uncurry g) ∞ volume) : Same (cut g) g := by
  unfold Same
  rw [← Measure.volume_eq_prod]
  exact clip_eq hg

variable {g h : Density} (he : Same g h)
include he

theorem slices : ∀ᵐ x, g x =ᵐ[volume] h x := Measure.ae_ae_of_ae_prod he

theorem energy : H g = H h := by
  apply lintegral_congr_ae
  filter_upwards [slices he] with x hx
  exact congrFun (moments hx) _

theorem total : mass g = mass h := by
  apply lintegral_congr_ae
  filter_upwards [slices he] with x hx
  exact congrFun (moments hx) _

theorem logMoment : Y g = Y h := by
  funext r
  apply lintegral_congr_ae
  filter_upwards [slices he] with x hx
  exact congrFun (moments hx) _

theorem transverseMoment : D g = D h := by
  funext X u
  apply lintegral_congr_ae
  filter_upwards [slices he] with x hx
  simp only [V,moments hx]

theorem spatial : ∀ᵐ x, Static.density g x = Static.density h x ∧ current g x = current h x := by
  filter_upwards [slices he] with x hx
  refine ⟨integral_congr_ae hx,integral_congr_ae ?_⟩
  filter_upwards [hx] with p hp
  rw [hp]

theorem integrands (X : E) : fieldIntegrand g X =ᵐ[volume] fieldIntegrand h X := by
  filter_upwards [spatial he] with x hx
  simp only [fieldIntegrand,hx.1]

theorem fields : Static.field g = Static.field h := by
  funext X
  exact integral_congr_ae (integrands he X)

theorem near : nearInteraction g = nearInteraction h := by
  apply lintegral_congr_ae
  filter_upwards [slices he] with x hx
  apply lintegral_congr_ae
  filter_upwards [slices he] with y hy
  apply lintegral_congr_ae
  filter_upwards [hx] with p hp
  apply lintegral_congr_ae
  filter_upwards [hy] with q hq
  rw [hp,hq]

theorem cost (K : (E × E) × (E × E) → ℝ≥0∞) : phasePairCost K g = phasePairCost K h := by
  apply lintegral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
    Measure.quasiMeasurePreserving_snd.ae he] with z hz hu
  change g z.1.1 z.1.2 = h z.1.1 z.1.2 at hz
  change g z.2.1 z.2.2 = h z.2.1 z.2.2 at hu
  rw [hz,hu]

theorem densityCost :
    (∫⁻ z : E × E in {z | ‖z.1-z.2‖ < 1},
      nn (‖z.1-z.2‖⁻¹)^2 * ρ (g z.1) * ρ (g z.2) ∂((volume : Measure E).prod volume)) =
    (∫⁻ z : E × E in {z | ‖z.1-z.2‖ < 1},
      nn (‖z.1-z.2‖⁻¹)^2 * ρ (h z.1) * ρ (h z.2) ∂((volume : Measure E).prod volume)) := by
  apply lintegral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (slices he),
    Measure.quasiMeasurePreserving_snd.ae (slices he)] with z hz hu
  simp only [ρ,moments hz,moments hu]

private theorem affine (x : E) (r : ℝ) (hr : r ≠ 0) :
    ∀ᵐ p : E, Static.density g (x+r • p) = Static.density h (x+r • p) ∧
      current g (x+r • p) = current h (x+r • p) :=
  (Measure.quasiMeasurePreserving_smul volume hr).ae
    ((measurePreserving_add_left volume x).quasiMeasurePreserving.ae (spatial he))

open CutBond

theorem bonds (χ : CutFactor) : CutBond.stress χ g = CutBond.stress χ h ∧
    CutBond.bondFlux χ g = CutBond.bondFlux χ h := by
  have ha : ∀ᵐ θ : ℝ ∂volume.restrict (Set.Icc (0:ℝ) 1), θ ≠ 0 ∧ θ ≠ 1 := by
    apply ae_restrict_of_ae
    have hne (a : ℝ) : ∀ᵐ θ : ℝ, θ ≠ a := by rw [ae_iff]; simp
    exact (hne 0).and (hne 1)
  constructor <;> funext x <;> apply integral_congr_ae <;>
    filter_upwards [ha] with θ ht <;> apply integral_congr_ae <;>
    filter_upwards [affine he x (-θ) (neg_ne_zero.mpr ht.1),
      affine he x (1-θ) (sub_ne_zero.mpr (Ne.symm ht.2))] with r h₁ h₂
  · simp only [neg_smul,← sub_eq_add_neg] at h₁
    simp only [ws,bondStressIntegrand,h₁.1,h₂.1]
  · simp only [neg_smul,← sub_eq_add_neg] at h₁
    simp only [wf,bondFluxIntegrand,h₁.1,h₂.1,h₁.2,h₂.2]
end HFM.Revised.Numbered.Rep
