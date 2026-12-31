import V3.ScopeBound
import HFM.Revised.Numbered.Nonrelativistic

/-!
# Equations (6.7)–(6.10) and Proposition 6.4 without spatial decay

Only the active initial population has a momentum envelope. The full
data need no spatial weight and no finite mass. The set of labels can
be Lebesgue measurable. We take the two L∞ bounds as essential bounds.
The lifted results below include the final time. The actual equations
for the flow, preservation of volume and transport enter via ClosedFlow.
-/
noncomputable section
open MeasureTheory Set Filter HFM HFM.Revised HFM.Revised.Numbered
open HFM.Evolution HFM.Evolution.Remaining
open scoped ENNReal Topology
namespace ArXivV3.Scope
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

open Lean Elab Command in
run_cmd do
  let cache ← liftIO <| IO.mkRef ({} : NameMap Name)
  for n in [`HFM.Revised.Numbered.lemma_6_3,`HFM.Revised.Numbered.proposition_6_4,
      `HFM.Revised.Numbered.Terminal.subpopulation_local_integrals,
      `HFM.Revised.Numbered.Terminal.subpopulation_density_finite] do
    let r ← generalizeTerms cache n
    unless r != n do throwError "Generalization of {n} did not change its hypotheses"
    logInfo m!"Checked {r}"

variable {T : ℝ} {f₀ : Phase → ℝ} {f : Distribution} {b C₀ F M B₀ : ℝ}

structure Active67 (Z : ClosedFlow T f₀ f) (b C₀ F M B₀ : ℝ) where
  labels : Set Phase
  measurable : NullMeasurableSet labels volume
  initial_envelope : ∀ z, labels.indicator f₀ z ≤ C₀ * gamma z.2 ^ (-b)
  initial_bound : eLpNorm f₀ ∞ volume ≤ ENNReal.ofReal F
  mass_bound : (∫⁻ z : Phase, ENNReal.ofReal (labels.indicator f₀ z)) ≤ ENNReal.ofReal M
  remainder_bound : ∀ t ∈ Icc 0 T,
    eLpNorm (fun x => electricField f t x - electricField (population Z.toOpen labels) t x)
      ∞ volume ≤ ENNReal.ofReal B₀

def low (Z : ClosedFlow T f₀ f) (L : Set Phase) (P : ℝ) :=
  population Z.toOpen (L ∩ {q : Phase | ‖q.2‖ ≤ P})

theorem populations_ae (Z : ClosedFlow T f₀ f) {L J : Set Phase} (h : L =ᵐ[volume] J)
    (t : ℝ) (ht : t ∈ Icc 0 T) : population Z.toOpen L t =ᵐ[volume] population Z.toOpen J t :=
  ((Z.preserve t ht).symm (Z.toOpen.flow t)).quasiMeasurePreserving.ae_eq
    (indicator_ae_eq_of_ae_eq_set (f := f₀) h)

theorem fields_eq (Z : ClosedFlow T f₀ f) {L J : Set Phase} (h : L =ᵐ[volume] J)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    electricField (population Z.toOpen L) t = electricField (population Z.toOpen J) t := by
  funext x
  apply integral_congr_ae
  have he := populations_ae Z h t ht
  have hp : ∀ᵐ y : Space, ∀ᵐ p : Space, population Z.toOpen L t (y,p) =
      population Z.toOpen J t (y,p) :=
    Measure.ae_ae_of_ae_prod (p := fun q => population Z.toOpen L t q =
      population Z.toOpen J t q) he
  filter_upwards [hp] with y hy
  exact congrArg (fun r : ℝ => r • coulomb (x-y)) (integral_congr_ae hy)

theorem D_eq (Z : ClosedFlow T f₀ f) {L J : Set Phase} (h : L =ᵐ[volume] J)
    (P t : ℝ) (ht : t ∈ Icc 0 T) (x v : Space) :
    massTransverse (low Z L P) t x v = massTransverse (low Z J P) t x v := by
  have he : low Z L P t =ᵐ[volume] low Z J P t :=
    populations_ae Z (ae_eq_set_inter h (EventuallyEq.rfl)) t ht
  apply lintegral_congr_ae
  filter_upwards [he] with q hq
  rw [hq]

/-- The parameter a of the existing Active structure is unused. -/
def exps (b : ℝ) (hb : 3 < b) : Exponents := ⟨2,b,by norm_num,hb⟩

theorem active_borel (Z : ClosedFlow T f₀ f) (h₀ : Datum f₀) (hf : Bounds T f)
    (ht : 0 < T) (hb : 3 < b) (hC : 0 ≤ C₀) (hF : 0 ≤ F) (hB : 0 ≤ B₀)
    (A : Active67 Z b C₀ F M B₀) :
    ∃ B : Active (exps b hb) f₀ T f Z C₀ F M B₀, B.labels =ᵐ[volume] A.labels := by
  obtain ⟨L,hL,hLm,hLe⟩ := A.measurable.exists_measurable_subset_ae_eq
  have henv (q : Phase) : L.indicator f₀ q ≤ C₀ * Revised.momentumWeight (exps b hb) q.2 := by
    apply le_trans _ (A.initial_envelope q)
    by_cases hq : q ∈ L
    · rw [indicator_of_mem hq,indicator_of_mem (hL hq)]
    rw [indicator_of_notMem hq]
    exact indicator_nonneg (fun z _ => h₀.2 z) q
  have hinit (q : Phase) : f₀ q ≤ F :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using pointwise_norm hF h₀.1.continuous A.initial_bound q)
  have hm : (∫⁻ q : Phase, ENNReal.ofReal (L.indicator f₀ q)) ≤ ENNReal.ofReal M := by
    apply le_trans _ A.mass_bound
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [indicator_ae_eq_of_ae_eq_set (f := f₀) hLe] with q hq
    rw [hq]
  refine ⟨⟨L,hLm,henv,hinit,hm,?_⟩,hLe⟩
  intro t h x
  have hi := Checked.«HFM.Revised.Numbered.Terminal.subpopulation_local_integrals»
    (exps b hb) f₀ T f h₀ hf Z L hLm t h
  obtain ⟨D,hD⟩ := active_density_bound (exps b hb) ht hf h₀ Z.toOpen Z.momentum_continuous
    L hLm C₀ hC henv
  have hc : Continuous (electricField (population Z.toOpen L) t) :=
    ArXivV3.Coulomb.field_continuous _ D (hD t h) hi.2
  have hr := A.remainder_bound t h
  rw [← fields_eq Z hLe t h] at hr
  exact pointwise_norm hB ((field_at_time hf t h).sub hc) hr x

/-- Lemma 6.3 with all endpoint conventions, under (6.7). -/
theorem lemma_6_3 (b : ℝ) (hb : 3 < b) (C₀ F M B₀ : ℝ)
    (hC : 0 ≤ C₀) (hF : 0 ≤ F) (hM : 0 ≤ M) (hB : 0 ≤ B₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution), 0 < T →
      Datum f₀ → Bounds T f →
      ∀ Z : ClosedFlow T f₀ f, ∀ A : Active67 Z b C₀ F M B₀,
      ∀ P : ℝ, 2 ≤ P → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ∀ I : Set ℝ, Ioo s t ⊆ I → I ⊆ Icc s t →
      (∀ τ ∈ I, momentumIncrement Z.toOpen τ ≤ ENNReal.ofReal P) → ∀ z : Phase,
        let R := P+‖z.2‖
        let D := fun τ => massTransverse (low Z A.labels P) τ
          (Z.toOpen.flow τ z).1 (Z.toOpen.flow τ z).2
        (∫⁻ τ in I, D τ / ENNReal.ofReal R) ≤
          ENNReal.ofReal C * (1 + ENNReal.ofReal (1/R) *
            (∫⁻ τ in I, ENNReal.ofReal ‖electricField f τ (Z.toOpen.flow τ z).1‖) +
            ENNReal.ofReal ((t-s)/R)) ∧
        (∀ τ ∈ I,
          ENNReal.ofReal (‖electricField f τ (Z.toOpen.flow τ z).1‖/P) ≤
            ENNReal.ofReal C * (1 +
              (ENNReal.ofReal (logWeight P) * D τ / ENNReal.ofReal R)^(1/2 : ℝ))) := by
  obtain ⟨C,hp,hh⟩ := Checked.«HFM.Revised.Numbered.lemma_6_3» b hb C₀ F M B₀ hC hF hM hB
  refine ⟨C,hp,?_⟩
  intro u S g hS hu hg Z A P hP s t hs hst ht I hi hI hQ z R D
  obtain ⟨B,hL⟩ := active_borel Z hu hg hS hb hC hF hB A
  obtain ⟨h1,h2⟩ := hh (exps b hb) rfl u S g hu hg Z B P hP s t hs hst ht I hi hI hQ z
  let D' := fun τ => massTransverse (activeLow B.toOpen P) τ
    (Z.toOpen.flow τ z).1 (Z.toOpen.flow τ z).2
  have he (τ : ℝ) (h : τ ∈ Icc s t) : D τ = D' τ :=
    (D_eq Z hL P τ ⟨hs.trans h.1,h.2.trans ht⟩ _ _).symm
  constructor
  · apply le_trans _ h1
    apply le_of_eq
    apply lintegral_congr_ae
    have hae : ∀ᵐ τ ∂volume.restrict I, τ ∈ Icc s t :=
      ae_mono (Measure.restrict_mono hI le_rfl) (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hae] with τ hτ
    rw [he τ hτ]
  · intro τ hτ
    rw [he τ (hI hτ)]
    exact h2 τ hτ

/-- Proposition 6.4 on [0,T] under the same unweighted hypotheses. -/
theorem proposition_6_4 (b : ℝ) (hb : 3 < b) (C₀ F M B₀ T : ℝ)
    (hC : 0 ≤ C₀) (hF : 0 ≤ F) (hM : 0 ≤ M) (hB : 0 ≤ B₀) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f₀ : Phase → ℝ) (f : Distribution),
      Datum f₀ → Bounds T f → ∀ Z : ClosedFlow T f₀ f,
      Active67 Z b C₀ F M B₀ → momentumIncrement Z.toOpen T ≤ ENNReal.ofReal C := by
  obtain ⟨C,hp,hh⟩ := Checked.«HFM.Revised.Numbered.proposition_6_4» b hb C₀ F M B₀ T hC hF hM hB hT
  refine ⟨C,hp,?_⟩
  intro u g hu hg Z A
  obtain ⟨B,_⟩ := active_borel Z hu hg hT hb hC hF hB A
  exact hh (exps b hb) rfl u g hu hg Z B

#print axioms ArXivV3.Scope.lemma_6_3
#print axioms ArXivV3.Scope.proposition_6_4
end ArXivV3.Scope
