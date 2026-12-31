import Theorem11

/-!
# Six-dimensional and paired coordinates for Theorem 1.1

In the manuscript the first three coordinates describe position and the last
three momentum. The proof uses pairs of three-vectors. The splitting map
preserves volume in both directions. With the two partial gradients, we obtain
the length of the actual six-dimensional gradient, and then the same numerical
quantity in (1.6). The equivalence holds for each candidate solution.

The proof of `target_iff` below changes coordinates and uses no existence
theorem. The declared statement and the derivation used for v3 are in Main.lean.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace RVP.Coordinates
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

abbrev Three := EuclideanSpace ℝ (Fin 3)
abbrev Six := EuclideanSpace ℝ (Fin 6)

def split : Six ≃L[ℝ] Three × Three :=
  EuclideanSpace.finAddEquivProd (n := 3) (m := 3)

def paired (u : Six → ℝ) (z : Three × Three) : ℝ := u (split.symm z)

def bracket (x : Three) := Real.sqrt (1 + ‖x‖ ^ 2)

def Data (a b : ℝ) (u : Six → ℝ) : Prop :=
  (∀ z, 0 ≤ u z) ∧ ContDiff ℝ 1 u ∧
  eLpNorm u ∞ volume + eLpNorm (gradient u) ∞ volume < ⊤ ∧
  MemLp (fun z => bracket (split z).1 ^ a * bracket (split z).2 ^ b * u z) ∞ volume

def field (f : ℝ → Six → ℝ) (t : ℝ) (x : Three) :=
  ∫ y : Three, (∫ p : Three, f t (split.symm (y,p))) • ((‖x-y‖ ^ 3)⁻¹ • (x-y))

def speed (rel : Bool) (p : Three) : Three :=
  if rel then (bracket p)⁻¹ • p else p

def weight (a b : ℝ) (rel : Bool) (t : ℝ) (z : Six) : ℝ :=
  let (x,p) := split z
  bracket (if rel then x else x - t • p) ^ (-a) * bracket p ^ (-b)

def normSum (a b : ℝ) (rel : Bool) (f : ℝ → Six → ℝ) (T : ℝ) :=
  ⨆ t ∈ Icc (0:ℝ) T,
    (⨆ z, ENNReal.ofReal (|f t z| / weight a b rel t z)) +
    eLpNorm (gradient (f t)) ∞ volume

structure Slab (a b : ℝ) (rel : Bool) (u : Six → ℝ) (T : ℝ) (f : ℝ → Six → ℝ) : Prop where
  trace : ∀ z, f 0 z = u z
  nonneg : ∀ t ∈ Icc 0 T, ∀ z, 0 ≤ f t z
  transport : ∀ t ∈ Icc 0 T, ∀ z,
    derivWithin (fun s : ℝ => f s z) (Icc 0 T) t +
      inner ℝ (gradient (f t) z) (split.symm (speed rel (split z).2, field f t (split z).1)) = 0
  c1 : ContDiffOn ℝ 1 (fun q : ℝ × Six => f q.1 q.2) {q | q.1 ∈ Icc 0 T}
  diff : ∀ t ∈ Icc 0 T, Differentiable ℝ (field f t)
  cont : ContinuousOn (fun q : ℝ × Three => field f q.1 q.2) {q | q.1 ∈ Icc 0 T}
  contD : ContinuousOn (fun q : ℝ × Three => fderiv ℝ (field f q.1) q.2) {q | q.1 ∈ Icc 0 T}
  bdd : ∃ B : ℝ, ∀ t ∈ Icc 0 T, ∀ x,
    ‖field f t x‖ ≤ B ∧ ‖fderiv ℝ (field f t) x‖ ≤ B
  finite : normSum a b rel f T < ⊤

def Target : Prop :=
  ∀ a b : ℝ, 1 < a → 3 < b → ∀ u : Six → ℝ, Data a b u →
    ∀ rel : Bool, ∃! f : ℝ≥0 → Six → ℝ, ∀ T : ℝ, 0 < T →
      Slab a b rel u T (fun t => f t.toNNReal)

private def iso : Six ≃ₗᵢ[ℝ] WithLp 2 (Three × Three) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finSumFinEquiv (m := 3) (n := 3)).symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ ↦ ℝ))

theorem first (z : Six) (i : Fin 3) : (split z).1 i = z (i.castAdd 3) := by rfl
theorem last (z : Six) (i : Fin 3) : (split z).2 i = z (i.natAdd 3) := by rfl

theorem volume_split : MeasurePreserving split :=
  (WithLp.volume_preserving_ofLp Three Three).comp iso.measurePreserving

theorem volume_join : MeasurePreserving split.symm :=
  iso.symm.measurePreserving.comp (WithLp.volume_preserving_toLp Three Three)

theorem paired_c1 (u : Six → ℝ) : ContDiff ℝ 1 u ↔ ContDiff ℝ 1 (paired u) := by
  constructor
  · exact fun h => h.comp split.symm.contDiff
  · intro h
    simpa only [Function.comp_def, paired, split.symm_apply_apply] using h.comp split.contDiff

theorem directional (u : Six → ℝ) (hu : ContDiff ℝ 1 u) (x p v e : Three) :
    inner ℝ (gradient u (split.symm (x,p))) (split.symm (v,e)) =
      inner ℝ (gradient (fun y => paired u (y,p)) x) v +
      inner ℝ (gradient (fun q => paired u (x,q)) p) e := by
  simp only [inner_gradient_left]
  rw [ArXivV3.split_derivative (paired u) ((paired_c1 u).mp hu)]
  have h := ((hu.differentiable (by norm_num) (split.symm (x,p))).hasFDerivAt).comp
    (x,p) (split.symm.hasFDerivAt)
  change _ = fderiv ℝ (u ∘ split.symm) (x,p) (v,e)
  rw [h.fderiv]
  rfl

theorem gradient_split (u : Six → ℝ) (hu : ContDiff ℝ 1 u) (x p : Three) :
    split (gradient u (split.symm (x,p))) =
      (gradient (fun y => paired u (y,p)) x, gradient (fun q => paired u (x,q)) p) := by
  have hp : iso (gradient u (split.symm (x,p))) = WithLp.toLp 2
      (gradient (fun y => paired u (y,p)) x, gradient (fun q => paired u (x,q)) p) := by
    apply ext_inner_right ℝ
    intro w
    obtain ⟨⟨v,e⟩, rfl⟩ := (WithLp.equiv 2 (Three × Three)).symm.surjective w
    change inner ℝ (iso _) (WithLp.toLp 2 (v,e)) = _
    rw [← iso.symm.inner_map_map]
    rw [iso.symm_apply_apply]
    exact directional u hu x p v e
  exact congrArg WithLp.ofLp hp

theorem gradient_length (u : Six → ℝ) (hu : ContDiff ℝ 1 u) (z : Three × Three) :
    ‖gradient u (split.symm z)‖ = ArXivV3.Paper.gradSize (paired u) z := by
  rw [← iso.norm_map (gradient u (split.symm z)), WithLp.prod_norm_eq_of_L2]
  change Real.sqrt (‖(split (gradient u (split.symm z))).1‖ ^ 2 +
    ‖(split (gradient u (split.symm z))).2‖ ^ 2) = _
  rcases z with ⟨x,p⟩
  rw [gradient_split u hu]
  rfl

theorem grad_exact (u : Six → ℝ) (hu : ContDiff ℝ 1 u) :
    eLpNorm (gradient u) ∞ volume = eLpNorm (ArXivV3.Paper.gradSize (paired u)) ∞ volume := by
  have h : Continuous (fun s => ‖gradient u s‖) := by
    simp only [gradient,LinearIsometryEquiv.norm_map]
    exact (hu.continuous_fderiv (by norm_num)).norm
  rw [← eLpNorm_norm (gradient u), ← eLpNorm_comp_measurePreserving h.aestronglyMeasurable volume_join]
  exact congrArg (fun g : (Three × Three) → ℝ => eLpNorm g ∞ volume)
    (funext (gradient_length u hu))


theorem data_iff (a b : ℝ) (u : Six → ℝ) :
    Data a b u ↔ ArXivV3.Paper.Data a b (paired u) := by
  have hpos : (∀ s, 0 ≤ u s) ↔ ∀ z, 0 ≤ paired u z :=
    by unfold paired; exact split.symm.surjective.forall
  have hweight :
      MemLp (fun z => bracket (split z).1 ^ a * bracket (split z).2 ^ b * u z) ∞ volume ↔
      MemLp (fun z : Three × Three => ArXivV3.jp z.1 ^ a * ArXivV3.jp z.2 ^ b * paired u z) ∞ volume := by
    constructor
    · intro h
      simpa only [Function.comp_def,split.apply_symm_apply,paired,bracket,ArXivV3.jp]
        using h.comp_measurePreserving volume_join
    · intro h
      simpa only [Function.comp_def,paired,split.symm_apply_apply,bracket,ArXivV3.jp]
        using h.comp_measurePreserving volume_split
  have hsum (hc : ContDiff ℝ 1 u) : eLpNorm u ∞ volume + eLpNorm (gradient u) ∞ volume =
      eLpNorm (paired u) ∞ volume + eLpNorm (ArXivV3.Paper.gradSize (paired u)) ∞ volume := by
    rw [grad_exact _ hc]
    exact congrArg (fun s => s + _) (eLpNorm_comp_measurePreserving
      (p := ∞) hc.continuous.aestronglyMeasurable volume_join).symm
  constructor
  · rintro ⟨hp,hc,hb,hw⟩
    exact ⟨hpos.mp hp,(paired_c1 u).mp hc,(hsum hc).symm.trans_lt hb,hweight.mp hw⟩
  · rintro ⟨hp,hc,hb,hw⟩
    have h := (paired_c1 u).mpr hc
    exact ⟨hpos.mpr hp,h,(hsum h).trans_lt hb,hweight.mpr hw⟩

theorem space_time (f : ℝ → Six → ℝ) (T : ℝ) :
    ContDiffOn ℝ 1 (fun q : ℝ × Six => f q.1 q.2) {q | q.1 ∈ Icc 0 T} ↔
    ContDiffOn ℝ 1 (fun q : ℝ × ArXivV3.Z => paired (f q.1) q.2) {q | q.1 ∈ Icc 0 T} := by
  constructor
  · intro h
    exact h.comp (contDiff_fst.prodMk (split.symm.contDiff.comp contDiff_snd)).contDiffOn
      (fun _ ht => ht)
  · intro h
    have hmap : ContDiff ℝ 1 (fun q : ℝ × Six => (q.1,split q.2)) :=
      contDiff_fst.prodMk (split.contDiff.comp contDiff_snd)
    have hh := h.comp hmap.contDiffOn (show MapsTo (fun q : ℝ × Six => (q.1,split q.2))
      {q | q.1 ∈ Icc 0 T} {q | q.1 ∈ Icc 0 T} from fun _ ht => ht)
    simpa only [Function.comp_def, paired, split.symm_apply_apply] using hh

theorem exact_normSum (a b : ℝ) (rel : Bool) (f : ℝ → Six → ℝ) (T : ℝ)
    (hf : ContDiffOn ℝ 1 (fun q : ℝ × Six => f q.1 q.2) {q | q.1 ∈ Icc 0 T}) :
    normSum a b rel f T = ArXivV3.Paper.normSum a b rel (fun t => paired (f t)) T := by
  unfold normSum ArXivV3.Paper.normSum
  refine iSup_congr fun t => iSup_congr fun ht => ?_
  have hc : ContDiff ℝ 1 (f t) :=
    hf.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ht)
  rw [grad_exact _ hc]
  congr 1
  rw [← split.symm.surjective.iSup_comp
    (fun z => ENNReal.ofReal (|f t z| / weight a b rel t z))]
  refine iSup_congr fun z => ?_
  simp only [weight, split.apply_symm_apply]
  rfl

theorem slab_iff (a b : ℝ) (rel : Bool) (u : Six → ℝ) (T : ℝ) (f : ℝ → Six → ℝ) :
    Slab a b rel u T f ↔ ArXivV3.Paper.Slab a b rel (paired u) T
      (fun t => paired (f t)) := by
  have haux (hc : ContDiffOn ℝ 1 (fun q : ℝ × Six => f q.1 q.2) {q | q.1 ∈ Icc 0 T})
      (t : ℝ) (ht : t ∈ Icc 0 T) (x p : Three) :
      (derivWithin (fun s => f s (split.symm (x,p))) (Icc 0 T) t +
        inner ℝ (gradient (f t) (split.symm (x,p)))
          (split.symm (speed rel p,field f t x)) = 0) ↔
      derivWithin (fun s => paired (f s) (x,p)) (Icc 0 T) t +
        inner ℝ (gradient (fun y => paired (f t) (y,p)) x) (ArXivV3.speed rel p) +
        inner ℝ (gradient (fun q => paired (f t) (x,q)) p) (ArXivV3.force (fun s => paired (f s)) t x) = 0 := by
    have hs : ContDiff ℝ 1 (f t) :=
      hc.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ht)
    rw [directional _ hs, ← add_assoc]
    rfl
  constructor
  · intro h
    refine ⟨fun z => h.trace (split.symm z),fun t ht z => h.nonneg t ht (split.symm z),
      ?_,(space_time _ _).mp h.c1,h.diff,h.cont,h.contD,h.bdd,
      (exact_normSum a b rel f T h.c1).symm.trans_lt h.finite⟩
    intro t ht x p
    apply (haux h.c1 t ht x p).mp
    simpa only [split.apply_symm_apply] using h.transport t ht (split.symm (x,p))
  · intro h
    have hc := (space_time _ _).mpr h.c1
    refine ⟨?_,?_,?_,hc,h.diff,h.cont,h.contD,h.bdd,(exact_normSum a b rel f T hc).trans_lt h.finite⟩
    · intro z
      simpa only [paired,split.symm_apply_apply] using h.trace (split z)
    · intro t ht z
      simpa only [paired,split.symm_apply_apply] using h.nonneg t ht (split z)
    · intro t ht z
      obtain ⟨⟨x,p⟩,rfl⟩ := split.symm.surjective z
      rw [split.apply_symm_apply]
      exact (haux hc t ht x p).mpr (h.transport t ht x p)

/-- Change coordinates on initial data and on the entire solution domain. -/
theorem target_iff : Target ↔
    (∀ a b : ℝ, 1 < a → 3 < b → ∀ u : ArXivV3.Z → ℝ, ArXivV3.Paper.Data a b u →
      ∀ rel : Bool, ∃! f : ℝ≥0 → ArXivV3.Z → ℝ, ∀ T : ℝ, 0 < T →
        ArXivV3.Paper.Slab a b rel u T (ArXivV3.Paper.futureValues f)) := by
  refine forall_congr' fun a => forall_congr' fun b =>
    imp_congr_right fun _ => imp_congr_right fun _ => ?_
  let e := Equiv.arrowCongr split.toEquiv (Equiv.refl ℝ)
  apply e.forall_congr
  intro u
  apply imp_congr (data_iff a b u)
  refine forall_congr' fun rel => ?_
  let e' := Equiv.arrowCongr (Equiv.refl ℝ≥0) e
  apply e'.existsUnique_congr
  intro f
  exact forall_congr' fun T => imp_congr_right fun _ =>
    slab_iff a b rel u T (fun t => f t.toNNReal)

end RVP.Coordinates
