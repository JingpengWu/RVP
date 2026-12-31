import V3.Statement
import HFM.Revised.Main
import HFM.Revised.DensityLimit
import HFM.Revised.SlicePackage

/-!
# A statement-level cross-check for arXiv:2611.01004v3, Theorem 1.1, pp. 1–3

Local PDF SHA-256 b8251e1c8648c3597bb3c14aac1eb35e350824450ca94fdea75436f3965a1357
Source ZIP SHA-256 ddecee896dafeb3a1c6e2cc5efd8a17d01108f5937b469229430fff496d7e861

See Statement.lean for the independent mathematical target.
We first use an auxiliary predicate with an operator norm. The phase space is
the product of two Euclidean 3-spaces.
All finite-dimensional choices of this norm give the same finiteness property.
The Vlasov equation below uses the two actual partial Fréchet derivatives.
The integrals' absolute convergence is derived below, not assumed of a competitor.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace ArXivV3

/-- (1.5): separate unweighted bounds for the function and its derivative. -/
def Data (a b : ℝ) (u : Z → ℝ) : Prop :=
  (∀ z, 0 ≤ u z) ∧ ContDiff ℝ 1 u ∧
  (∃ M : ℝ, ∀ z, |u z| ≤ M) ∧ (∃ D : ℝ, ∀ z, ‖fderiv ℝ u z‖ ≤ D) ∧
  MemLp (fun z : Z => jp z.1 ^ a * jp z.2 ^ b * u z) ∞ volume

/-- (1.4) and (1.6). Use extended nonnegative suprema to detect unboundedness. -/
def normSum (a b : ℝ) (rel : Bool) (f : F) (T : ℝ) : ℝ≥0∞ :=
  ⨆ t ∈ Set.Icc (0 : ℝ) T,
    (⨆ z, ENNReal.ofReal (|f t z| / wt a b rel t z)) +
    (⨆ z, ENNReal.ofReal ‖fderiv ℝ (f t) z‖)

/-- (1.1) in split form. At zero the time derivative is taken from the right. -/
def Transport (rel : Bool) (f : F) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ x p : E,
    derivWithin (fun s : ℝ => f s (x,p)) (Set.Ici 0) t +
      fderiv ℝ (fun y : E => f t (y,p)) x (speed rel p) +
      fderiv ℝ (fun q : E => f t (x,q)) p (force f t x) = 0

/-- Classical solution on every finite time slab. The field is given by the
repulsive integral. Its spatial derivative exists and both are bounded continuous. -/
structure Solution (a b : ℝ) (rel : Bool) (u : Z → ℝ) (f : F) : Prop where
  trace : ∀ z, f 0 z = u z
  pos : ∀ t, 0 ≤ t → ∀ z, 0 ≤ f t z
  pde : Transport rel f
  c1 : ∀ T : ℝ, 0 < T →
    ContDiffOn ℝ 1 (fun q : ℝ × Z => f q.1 q.2) {q | q.1 ∈ Set.Icc 0 T}
  diff : ∀ t, 0 ≤ t → Differentiable ℝ (force f t)
  cont : ∀ T : ℝ, 0 < T → ContinuousOn (fun q : ℝ × E => force f q.1 q.2) (strip T)
  contD : ∀ T : ℝ, 0 < T →
    ContinuousOn (fun q : ℝ × E => fderiv ℝ (force f q.1) q.2) (strip T)
  bdd : ∀ T : ℝ, 0 < T → ∃ B : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x,
    ‖force f t x‖ ≤ B ∧ ‖fderiv ℝ (force f t) x‖ ≤ B
  finite : ∀ T : ℝ, 0 < T → normSum a b rel f T < ⊤

/-- Uniqueness on the domain [0,∞), without fixing extensions to negative time. -/
def WellPosed (a b : ℝ) (rel : Bool) (u : Z → ℝ) : Prop :=
  ∃ f : F, Solution a b rel u f ∧ ∀ g : F, Solution a b rel u g →
    ∀ t, 0 ≤ t → ∀ z, g t z = f t z

def BothSystems : Prop :=
  ∀ a b : ℝ, 1 < a → 3 < b → ∀ u : Z → ℝ, Data a b u →
    WellPosed a b true u ∧ WellPosed a b false u

/-! The bridge to the archive starts here. -/
open HFM.Revised
def isRel : HFM.Dynamics → Bool
  | .relativistic => true
  | .nonrelativistic => false

theorem data_iff (W : Exponents) (u : Z → ℝ) :
    Data W.a W.b u ↔ ManuscriptData W u := by
  constructor
  · rintro ⟨hn,hc,⟨M,hM⟩,⟨D,hD⟩,hL⟩
    exact ⟨hc,hn,⟨max M D,fun z =>
      ⟨(hM z).trans (le_max_left _ _), (hD z).trans (le_max_right _ _)⟩⟩,hL⟩
  · rintro ⟨hc,hn,⟨B,hB⟩,hL⟩
    exact ⟨hn,hc,⟨B,fun z => (hB z).1⟩,⟨B,fun z => (hB z).2⟩,hL⟩

theorem pointwise_iff (W : Exponents) (u : Z → ℝ) :
    Data W.a W.b u ↔ InitialData W u :=
  (data_iff W u).trans (initialData_iff_manuscriptData W u).symm

theorem weight_eq (W : Exponents) (d : HFM.Dynamics) (t : ℝ) (z : Z) :
    wt W.a W.b (isRel d) t z = solutionWeight W d t z := by
  cases d <;> rfl

theorem speed_eq (d : HFM.Dynamics) (p : E) :
    speed (isRel d) p = HFM.velocity d p := by
  cases d <;> rfl

theorem force_eq (f : F) : force f = HFM.electricField f := rfl

/-- Chain rule for the inclusions x ↦ (x,p) and p ↦ (x,p). -/
theorem split_derivative (g : Z → ℝ) (hg : ContDiff ℝ 1 g) (x p v e : E) :
    fderiv ℝ (fun y : E => g (y,p)) x v + fderiv ℝ (fun q : E => g (x,q)) p e =
      fderiv ℝ g (x,p) (v,e) := by
  have h := (hg.differentiable (by norm_num) (x,p)).hasFDerivAt
  have h₁ := h.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x p)
  have h₂ := h.comp p (hasFDerivAt_prodMk_right (𝕜 := ℝ) x p)
  change fderiv ℝ (g ∘ (fun y : E => (y,p))) x v +
    fderiv ℝ (g ∘ (fun q : E => (x,q))) p e = _
  rw [h₁.fderiv,h₂.fderiv]
  change fderiv ℝ g (x,p) (v,0) + fderiv ℝ g (x,p) (0,e) = _
  rw [← map_add]
  simp

def FutureC1 (f : F) := ContDiffOn ℝ 1 (fun q : ℝ × Z => f q.1 q.2) HFM.future

theorem slabs_iff (f : F) :
    (∀ T : ℝ, 0 < T →
      ContDiffOn ℝ 1 (fun q : ℝ × Z => f q.1 q.2) {q | q.1 ∈ Set.Icc 0 T}) ↔
      FutureC1 f := by
  constructor
  · intro h q hq
    have hq0 : 0 ≤ q.1 := hq
    have hl : q.1 < q.1+1 := by linarith
    apply (h (q.1+1) (by linarith) q ⟨hq0,hl.le⟩).mono_of_mem_nhdsWithin
    have ho : {r : ℝ × Z | r.1 < q.1+1} ∈ 𝓝 q :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds hl
    filter_upwards [mem_nhdsWithin_of_mem_nhds ho, self_mem_nhdsWithin] with r hr hs
    exact ⟨hs,le_of_lt hr⟩
  · intro h T _
    exact ContDiffOn.mono h (fun _ hq => hq.1)

theorem sliceC1 {f : F} (hc : FutureC1 f) (t : ℝ) (ht : 0 ≤ t) : ContDiff ℝ 1 (f t) := by
  unfold FutureC1 at hc
  exact hc.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ht)

theorem transport_iff (d : HFM.Dynamics) (f : F) (hc : FutureC1 f) :
    Transport (isRel d) f ↔
      ∀ t : ℝ, 0 ≤ t → ∀ x p : E,
        derivWithin (fun s : ℝ => f s (x,p)) (Set.Ici 0) t +
          fderiv ℝ (f t) (x,p) (HFM.velocity d p, HFM.electricField f t x) = 0 := by
  unfold Transport
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  apply forall_congr'
  intro x
  apply forall_congr'
  intro p
  rw [add_assoc, split_derivative _ (sliceC1 hc t ht), speed_eq, force_eq]

/-- Reverse direction of the norm comparison. Enlarge T to T+1 to include T=0. -/
theorem bounds_of_finite (W : Exponents) (d : HFM.Dynamics) (f : F)
    (hf : ∀ T : ℝ, 0 < T → normSum W.a W.b (isRel d) f T < ⊤)
    (T : ℝ) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 T, ∀ z,
      |f t z| ≤ C * solutionWeight W d t z ∧ ‖fderiv ℝ (f t) z‖ ≤ C := by
  let A := normSum W.a W.b (isRel d) f (T+1)
  have hA : A ≠ ⊤ := (hf (T+1) (by linarith)).ne
  refine ⟨A.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro t ht z
  have ht' : t ∈ Set.Icc (0 : ℝ) (T+1) := ⟨ht.1,by linarith [ht.2]⟩
  have hh :
      (⨆ y, ENNReal.ofReal (|f t y| / wt W.a W.b (isRel d) t y)) +
      (⨆ y, ENNReal.ofReal ‖fderiv ℝ (f t) y‖) ≤ A :=
    le_iSup₂_of_le t ht' le_rfl
  have hw : 0 < solutionWeight W d t z := by
    cases d <;> simp only [solutionWeight,spatialWeight,momentumWeight,HFM.gamma,HFM.bracket] <;>
      positivity
  constructor
  · apply (div_le_iff₀ hw).mp
    rw [← weight_eq W d]
    apply (ENNReal.ofReal_le_iff_le_toReal hA).mp
    exact le_trans (le_iSup_of_le z le_rfl) (le_trans le_self_add hh)
  · apply (ENNReal.ofReal_le_iff_le_toReal hA).mp
    exact le_trans (le_iSup_of_le z le_rfl) (le_trans le_add_self hh)

/-- The solution conditions force both integrals to exist. This prevents
a possible narrowing of the uniqueness class by extra integrability hypotheses. -/
theorem absolute_convergence (W : Exponents) (d : HFM.Dynamics) (f : F)
    (hc : FutureC1 f)
    (hb : ∀ T : ℝ, 0 < T → normSum W.a W.b (isRel d) f T < ⊤)
    (t : ℝ) (ht : 0 ≤ t) (x : E) :
    Integrable (fun p : E => f t (x,p)) ∧
    Integrable (fun y : E => rho f t y • K (x-y)) := by
  obtain ⟨C,hC,h⟩ := bounds_of_finite W d f hb t ht
  have hv : ∀ s ∈ Set.Icc 0 t, ∀ z, |f s z| ≤ C * solutionWeight W d s z :=
    fun s hs z => (h s hs z).1
  have hc' : ∀ s ∈ Set.Icc 0 t, Continuous (f s) :=
    fun s hs => (sliceC1 hc s hs.1).continuous
  have htt : t ∈ Set.Icc 0 t := ⟨ht,le_rfl⟩
  refine ⟨slice_integrable_of_value_bound W d t C hC _ (hc' t htt) (hv t htt) x,?_⟩
  obtain ⟨M,_,hm⟩ := density_limit_envelope W d t C ht hC
  obtain ⟨hmρ,henv⟩ := hm f hc' hv t htt
  have hα : 1 < HFM.F05.densityExponent W.legacy := by
    change 1 < (1 + min W.a 3) / 2
    have hmin := lt_min W.a_gt (show (1 : ℝ) < 3 by norm_num)
    linarith
  let V : Exponents := ⟨HFM.F05.densityExponent W.legacy,W.b,hα,W.b_gt⟩
  have hdom (y : E) : |HFM.density f t y| ≤ M * HFM.spatialWeight V.legacy y := by
    simpa [HFM.spatialWeight,Exponents.legacy,V] using henv y
  change Integrable (fun y : E => HFM.density f t y • HFM.coulomb (x-y))
  apply ((HFM.spatialWeight_coulomb_majorant V.legacy x).1.const_mul M).mono'
    ((hmρ.smul (by unfold HFM.coulomb; fun_prop)).aestronglyMeasurable)
  filter_upwards [] with y
  change ‖HFM.density f t y • HFM.coulomb (x-y)‖ ≤
    M * (HFM.spatialWeight V.legacy y / ‖x-y‖ ^ 2)
  rw [norm_smul,Real.norm_eq_abs,HFM.F03Kernel.norm_coulomb]
  exact (mul_le_mul_of_nonneg_right (hdom y) (by positivity)).trans_eq (by ring)

/-- An equivalence for *every* candidate solution, independent of existence. -/
theorem solution_iff (W : Exponents) (d : HFM.Dynamics) (u : Z → ℝ) (f : F) :
    Solution W.a W.b (isRel d) u f ↔ GlobalClassical W d u f := by
  constructor
  · intro h
    have hc := (slabs_iff f).mp h.c1
    have hi := absolute_convergence W d f hc h.finite
    have he := bounds_of_finite W d f h.finite
    have sub (T : ℝ) : HFM.slab T ⊆ strip (T+1) :=
      fun q hq => ⟨hq.1,hq.2.trans (le_add_of_nonneg_right zero_le_one)⟩
    refine {
      c1 := hc
      nonneg := h.pos
      initial := h.trace
      density_integrable := fun t ht x => (hi t ht x).1
      field_integrable := fun t ht x => (hi t ht x).2
      field_differentiable := h.diff
      vlasov := (transport_iff d f hc).mp h.pde
      weighted_bound := ?_
      derivative_bound := ?_
      field_continuous := fun T hT => (h.cont (T+1) (by linarith)).mono (sub T)
      field_derivative_continuous := fun T hT => (h.contD (T+1) (by linarith)).mono (sub T)
      field_bounded := ?_ }
    · intro T hT
      obtain ⟨C,hC,hB⟩ := he T hT
      exact ⟨C,hC,fun t ht z => (hB t ht z).1⟩
    · intro T hT
      obtain ⟨C,hC,hB⟩ := he T hT
      exact ⟨C,hC,fun t ht z => (hB t ht z).2⟩
    · intro T hT
      obtain ⟨C,hC⟩ := h.bdd (T+1) (by linarith)
      exact ⟨C,fun t ht => hC t ⟨ht.1,by linarith [ht.2]⟩⟩
  · intro h
    refine {
      trace := h.initial
      pos := h.nonneg
      pde := (transport_iff d f h.c1).mpr h.vlasov
      c1 := (slabs_iff f).mpr h.c1
      diff := h.field_differentiable
      cont := fun T hT => h.field_continuous T hT.le
      contD := fun T hT => h.field_derivative_continuous T hT.le
      bdd := fun T hT => h.field_bounded T hT.le
      finite := ?_ }
    intro T hT
    simpa only [normSum, weight_eq] using h.slab_norm_lt_top T hT.le

theorem wellPosed_iff (W : Exponents) (d : HFM.Dynamics) (u : Z → ℝ) :
    WellPosed W.a W.b (isRel d) u ↔
    ∃ f : HFM.Distribution, GlobalClassical W d u f ∧
      ∀ g : HFM.Distribution, GlobalClassical W d u g →
        ∀ t, 0 ≤ t → ∀ z, g t z = f t z := by
  constructor
  · rintro ⟨f,hf,hu⟩
    exact ⟨f,(solution_iff W d u f).mp hf,fun g hg => hu g ((solution_iff W d u g).mpr hg)⟩
  · rintro ⟨f,hf,hu⟩
    exact ⟨f,(solution_iff W d u f).mpr hf,fun g hg => hu g ((solution_iff W d u g).mp hg)⟩

/-- This equivalence uses no global existence or uniqueness theorem. -/
theorem statement_iff : BothSystems ↔ GlobalWellPosedness := by
  constructor
  · intro h W d u hu
    have he := h W.a W.b W.a_gt W.b_gt u ((pointwise_iff W u).mpr hu)
    apply (wellPosed_iff W d u).mp
    cases d
    · exact he.1
    · exact he.2
  · intro h a b ha hb u hu
    let W : Exponents := ⟨a,b,ha,hb⟩
    have hp := (pointwise_iff W u).mp hu
    exact ⟨(wellPosed_iff W .relativistic u).mpr (h W .relativistic u hp),
      (wellPosed_iff W .nonrelativistic u).mpr (h W .nonrelativistic u hp)⟩

/-- Apply the manuscript entry point to each of the two systems separately. -/
theorem theorem_1_1_v3 : BothSystems := by
  intro a b ha hb u hu
  let W : Exponents := ⟨a,b,ha,hb⟩
  have hdata := (data_iff W u).mp hu
  have both (d : HFM.Dynamics) : WellPosed W.a W.b (isRel d) u := by
    obtain ⟨f,hf,huniq,_⟩ := HFM.Revised.theorem_1_1_manuscript W d u hdata
    exact (wellPosed_iff W d u).mpr ⟨f,hf,huniq⟩
  exact ⟨both .relativistic, both .nonrelativistic⟩

open Lean in
run_cmd do
  for n in [``data_iff,``pointwise_iff,``weight_eq,``speed_eq,``force_eq,
      ``split_derivative,``slabs_iff,``transport_iff,``bounds_of_finite,``absolute_convergence,
      ``solution_iff,``wellPosed_iff,``statement_iff,``theorem_1_1_v3] do
    let axs ← collectAxioms n
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{n}: unexpected axiom {ax}"
    logInfo m!"{n} depends on {axs}"
end ArXivV3

/-!
## Literal gradient and Lebesgue norm formulation

This formulation uses the Euclidean length of the two three-dimensional
gradients, dot products in the transport equation and genuine L∞ seminorms.
The comparison below is uniform in the phase point and in time.
-/
namespace ArXivV3.Paper

open HFM.Revised

theorem gradSize_eq (u : Z → ℝ) (hu : ContDiff ℝ 1 u) (z : Z) :
    gradSize u z =
      Real.sqrt (‖(fderiv ℝ u z).comp (ContinuousLinearMap.inl ℝ E E)‖ ^ 2 +
        ‖(fderiv ℝ u z).comp (ContinuousLinearMap.inr ℝ E E)‖ ^ 2) := by
  rcases z with ⟨x,p⟩
  have h := (hu.differentiable (by norm_num) (x,p)).hasFDerivAt
  have h₁ := h.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x p)
  have h₂ := h.comp p (hasFDerivAt_prodMk_right (𝕜 := ℝ) x p)
  simp only [gradSize,gradient,LinearIsometryEquiv.norm_map]
  change Real.sqrt (‖fderiv ℝ (u ∘ fun y : E => (y,p)) x‖ ^ 2 +
    ‖fderiv ℝ (u ∘ fun q : E => (x,q)) p‖ ^ 2) = _
  rw [h₁.fderiv,h₂.fderiv]

theorem gradSize_continuous (u : Z → ℝ) (hu : ContDiff ℝ 1 u) :
    Continuous (gradSize u) := by
  rw [funext (gradSize_eq u hu)]
  have h := hu.continuous_fderiv (by norm_num)
  exact (((h.clm_comp continuous_const).norm.pow 2).add
    ((h.clm_comp continuous_const).norm.pow 2)).sqrt

/-- No equality of numerical norms is presumed. Both comparison factors are uniform. -/
theorem gradSize_bounds (u : Z → ℝ) (hu : ContDiff ℝ 1 u) (z : Z) :
    gradSize u z ≤ 2 * ‖fderiv ℝ u z‖ ∧ ‖fderiv ℝ u z‖ ≤ 2 * gradSize u z := by
  rw [gradSize_eq u hu z]
  let D := fderiv ℝ u z
  let A := D.comp (ContinuousLinearMap.inl ℝ E E)
  let B := D.comp (ContinuousLinearMap.inr ℝ E E)
  let G := Real.sqrt (‖A‖^2+‖B‖^2)
  have hG : G ^ 2 = ‖A‖^2 + ‖B‖^2 := Real.sq_sqrt (by positivity)
  have hn : 0 ≤ G := Real.sqrt_nonneg _
  have hA : ‖A‖ ≤ ‖D‖ := by
    simpa only [ContinuousLinearMap.norm_inl, mul_one] using
      D.opNorm_comp_le (ContinuousLinearMap.inl ℝ E E)
  have hB : ‖B‖ ≤ ‖D‖ := by
    simpa only [ContinuousLinearMap.norm_inr, mul_one] using
      D.opNorm_comp_le (ContinuousLinearMap.inr ℝ E E)
  change G ≤ 2 * ‖D‖ ∧ ‖D‖ ≤ 2 * G
  constructor
  · nlinarith [sq_le_sq₀ (norm_nonneg A) (norm_nonneg D) |>.mpr hA,
      sq_le_sq₀ (norm_nonneg B) (norm_nonneg D) |>.mpr hB,norm_nonneg D]
  · apply D.opNorm_le_bound (by positivity)
    intro w
    have h₁ : ‖A‖ ≤ G := by nlinarith [sq_nonneg ‖B‖]
    have h₂ : ‖B‖ ≤ G := by nlinarith [sq_nonneg ‖A‖]
    have he : D w = A w.1 + B w.2 := by
      change D w = D (w.1,0) + D (0,w.2)
      rw [← map_add]
      simp
    rw [he]
    calc
      _ ≤ ‖A w.1‖ + ‖B w.2‖ := norm_add_le _ _
      _ ≤ ‖A‖ * ‖w.1‖ + ‖B‖ * ‖w.2‖ := add_le_add (A.le_opNorm _) (B.le_opNorm _)
      _ ≤ G * ‖w‖ + G * ‖w‖ := add_le_add
        (mul_le_mul h₁ (norm_fst_le w) (norm_nonneg _) hn)
        (mul_le_mul h₂ (norm_snd_le w) (norm_nonneg _) hn)
      _ = _ := by ring

theorem essential_sup (g : Z → ℝ) (hg : Continuous g) :
    eLpNorm g ∞ volume = ⨆ z, ENNReal.ofReal |g z| := by
  rw [eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]
  simp only [Real.enorm_eq_ofReal_abs]
  apply le_antisymm
  · exact essSup_le_of_ae_le _ (Eventually.of_forall fun z => le_iSup (fun y : Z => ENNReal.ofReal |g y|) z)
  · let h := fun z : Z => ENNReal.ofReal |g z|
    have hc : Continuous h := ENNReal.continuous_ofReal.comp hg.abs
    have ha : ∀ᵐ z ∂(volume : Measure Z), h z ≤ essSup h volume := ENNReal.ae_le_essSup h
    exact iSup_le fun z => (isClosed_le hc continuous_const).closure_subset
      (volume.dense_of_ae ha z)

theorem grad_norm_eq (u : Z → ℝ) (hu : ContDiff ℝ 1 u) :
    eLpNorm (gradSize u) ∞ volume = ⨆ z, ENNReal.ofReal (gradSize u z) := by
  rw [essential_sup _ (gradSize_continuous u hu)]
  exact iSup_congr fun _ => congrArg _ (abs_of_nonneg (Real.sqrt_nonneg _))

private theorem sup_iff (g : Z → ℝ) :
    (⨆ z, ENNReal.ofReal (g z)) < ⊤ ↔ ∃ C : ℝ, ∀ z, g z ≤ C := by
  constructor
  · intro h
    exact ⟨_,fun z => (ENNReal.ofReal_le_iff_le_toReal h.ne).mp (le_iSup (fun y : Z => ENNReal.ofReal (g y)) z)⟩
  · rintro ⟨C,hC⟩
    exact lt_of_le_of_lt (iSup_le fun z => ENNReal.ofReal_le_ofReal (hC z)) ENNReal.ofReal_lt_top

theorem data_iff (a b : ℝ) (u : Z → ℝ) : Data a b u ↔ ArXivV3.Data a b u := by
  unfold Data ArXivV3.Data
  refine and_congr_right fun _ => and_congr_right fun hu => ?_
  rw [ENNReal.add_lt_top,essential_sup _ hu.continuous,grad_norm_eq u hu,sup_iff,sup_iff,and_assoc]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  constructor
  · rintro ⟨C,hC⟩
    exact ⟨2*C,fun z => (gradSize_bounds u hu z).2.trans (by gcongr; apply hC)⟩
  · rintro ⟨C,hC⟩
    exact ⟨2*C,fun z => (gradSize_bounds u hu z).1.trans (by gcongr; apply hC)⟩

private theorem compare_sums (T : ℝ) (v : ℝ → ℝ≥0∞) (g h : ℝ → Z → ℝ)
    (hyp : ∀ t ∈ Set.Icc (0:ℝ) T, ∀ z, g t z ≤ 2 * h t z) :
    (⨆ t ∈ Set.Icc (0:ℝ) T, v t + ⨆ z, ENNReal.ofReal (h t z)) < ⊤ →
    (⨆ t ∈ Set.Icc (0:ℝ) T, v t + ⨆ z, ENNReal.ofReal (g t z)) < ⊤ := by
  intro htop
  let C := ⨆ t ∈ Set.Icc (0:ℝ) T, v t + ⨆ z, ENNReal.ofReal (h t z)
  have hc : C < ⊤ := htop
  refine lt_of_le_of_lt ?_ (ENNReal.add_lt_top.mpr ⟨hc,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc⟩ : C + ENNReal.ofReal 2 * C < ⊤)
  apply iSup₂_le
  intro t ht
  have hb : v t + (⨆ z, ENNReal.ofReal (h t z)) ≤ C := le_iSup₂_of_le t ht le_rfl
  refine add_le_add (le_self_add.trans hb) (iSup_le fun z => ?_)
  refine (ENNReal.ofReal_le_ofReal (hyp t ht z)).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_right ((le_iSup_of_le z le_rfl).trans (le_add_self.trans hb)) _

theorem slab_iff (a b : ℝ) (rel : Bool) (f : F) (hc : FutureC1 f) (T : ℝ) :
    normSum a b rel f T < ⊤ ↔ ArXivV3.normSum a b rel f T < ⊤ := by
  let v := fun t => ⨆ z, ENNReal.ofReal (|f t z| / wt a b rel t z)
  have he : normSum a b rel f T =
      ⨆ t ∈ Set.Icc (0:ℝ) T, v t + ⨆ z, ENNReal.ofReal (gradSize (f t) z) := by
    unfold normSum
    apply iSup_congr
    intro t
    apply iSup_congr
    intro ht
    rw [grad_norm_eq _ (sliceC1 hc t ht.1)]
  rw [he]
  exact ⟨compare_sums T v _ _ (fun t ht z => (gradSize_bounds _ (sliceC1 hc t ht.1) z).2),
    compare_sums T v _ _ (fun t ht z => (gradSize_bounds _ (sliceC1 hc t ht.1) z).1)⟩

theorem solution_iff (a b : ℝ) (rel : Bool) (u : Z → ℝ) (f : F) :
    Solution a b rel u f ↔ ArXivV3.Solution a b rel u f := by
  have htr : Transport rel f ↔ ArXivV3.Transport rel f := by
    simp only [Transport, ArXivV3.Transport, inner_gradient_left]
  constructor
  · intro h
    exact ⟨h.trace,h.pos,htr.mp h.pde,h.c1,h.diff,h.cont,h.contD,h.bdd,
      fun T ht => (slab_iff a b rel f ((slabs_iff f).mp h.c1) T).mp (h.finite T ht)⟩
  · intro h
    exact ⟨h.trace,h.pos,htr.mpr h.pde,h.c1,h.diff,h.cont,h.contD,h.bdd,
      fun T ht => (slab_iff a b rel f ((slabs_iff f).mp h.c1) T).mpr (h.finite T ht)⟩

theorem manuscript_data_iff (W : Exponents) (u : Z → ℝ) :
    Data W.a W.b u ↔ ManuscriptData W u :=
  (data_iff _ _ _).trans (ArXivV3.data_iff W u)

theorem classical_iff (W : Exponents) (d : HFM.Dynamics) (u : Z → ℝ) (f : F) :
    Solution W.a W.b (isRel d) u f ↔ GlobalClassical W d u f :=
  (solution_iff _ _ _ _ _).trans (ArXivV3.solution_iff W d u f)

theorem wellPosed_iff (a b : ℝ) (rel : Bool) (u : Z → ℝ) :
    WellPosed a b rel u ↔ ArXivV3.WellPosed a b rel u := by
  simp only [WellPosed,ArXivV3.WellPosed,solution_iff]

theorem statement_iff : BothSystems ↔ GlobalWellPosedness := by
  rw [← ArXivV3.statement_iff]
  simp only [BothSystems,ArXivV3.BothSystems,wellPosed_iff,data_iff]

theorem theorem_1_1_v3 : BothSystems := by
  intro a b ha hb u hu
  obtain ⟨hR,hN⟩ := ArXivV3.theorem_1_1_v3 a b ha hb u ((data_iff _ _ _).mp hu)
  exact ⟨(wellPosed_iff _ _ _ _).mpr hR, (wellPosed_iff _ _ _ _).mpr hN⟩

open Lean in
run_cmd do
  for n in [``gradSize_eq,``gradSize_continuous,``gradSize_bounds,``essential_sup,
      ``grad_norm_eq,``data_iff,``slab_iff,``solution_iff,``manuscript_data_iff,
      ``classical_iff,``wellPosed_iff,``statement_iff,``theorem_1_1_v3] do
    let axs ← collectAxioms n
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{n}: unexpected axiom {ax}"
    logInfo m!"{n} depends on {axs}"

end ArXivV3.Paper
