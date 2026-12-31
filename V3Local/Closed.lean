import V3Local.Endpoints
import V3.ArXivV3
import HFM.Revised.Restriction

/-!
# Closed intervals and the full local solution class

The equivalence is for the actual restriction of a function to [0,R].
The archive uses total functions and a derivative on [0,∞) at R.
We exhibit a representative for which that derivative has the correct
value, and we can go back to any representative of the same restriction.
-/
noncomputable section
open MeasureTheory Filter Set HFM.Revised
open scoped ENNReal Topology
namespace ArXivV3.Paper
set_option maxHeartbeats 1600000
variable {R : ℝ} {W : Exponents} {d : HFM.Dynamics} {u : Z → ℝ} {f g : F}

private theorem field_congr {t : ℝ} (he : g t = f t) :
    HFM.electricField g t = HFM.electricField f t := by
  unfold HFM.electricField HFM.density
  rw [he]

theorem Slab.pointwise (h : Slab W.a W.b (isRel d) u R f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 R, ∀ z, |f t z| ≤ C * solutionWeight W d t z ∧
      ‖fderiv ℝ (f t) z‖ ≤ C := by
  let A := normSum W.a W.b (isRel d) f R
  have hA : A ≠ ⊤ := h.finite.ne
  refine ⟨2*A.toReal,by positivity,?_⟩
  intro t ht z
  have hh :
      (⨆ y, ENNReal.ofReal (|f t y| / wt W.a W.b (isRel d) t y)) +
      eLpNorm (gradSize (f t)) ∞ volume ≤ A :=
    le_iSup₂_of_le t ht le_rfl
  rw [grad_norm_eq _ (h.slice _ ht)] at hh
  have hw : 0 < solutionWeight W d t z := by
    cases d <;> simp only [solutionWeight,spatialWeight,momentumWeight,HFM.gamma,HFM.bracket] <;>
      positivity
  constructor
  · apply (div_le_iff₀ hw).mp
    rw [← weight_eq W d]
    apply le_trans _ (show A.toReal ≤ 2*A.toReal by linarith [ENNReal.toReal_nonneg (a:=A)])
    apply (ENNReal.ofReal_le_iff_le_toReal hA).mp
    exact le_trans (le_iSup_of_le z le_rfl) (le_trans le_self_add hh)
  · apply (gradSize_bounds _ (h.slice _ ht) z).2.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (ENNReal.ofReal_le_iff_le_toReal hA).mp
    exact le_trans (le_iSup_of_le z le_rfl) (le_trans le_add_self hh)

theorem Slab.integrals (h : Slab W.a W.b (isRel d) u R f) (t : ℝ) (ht : t ∈ Icc 0 R) (x : E) :
    Integrable (fun p : E => f t (x,p)) ∧
    Integrable (fun y : E => HFM.density f t y • HFM.coulomb (x-y)) := by
  obtain ⟨C,hC,hb⟩ := h.pointwise
  have hv : ∀ s ∈ Icc 0 t, ∀ z, |f s z| ≤ C * solutionWeight W d s z :=
    fun s hs z => (hb s ⟨hs.1,hs.2.trans ht.2⟩ z).1
  have hc' : ∀ s ∈ Icc 0 t, Continuous (f s) :=
    fun s hs => (h.slice s ⟨hs.1,hs.2.trans ht.2⟩).continuous
  have htt : t ∈ Icc 0 t := ⟨ht.1,le_rfl⟩
  refine ⟨slice_integrable_of_value_bound W d t C hC _ (hc' t htt) (hv t htt) x,?_⟩
  obtain ⟨M,_,hm⟩ := density_limit_envelope W d t C ht.1 hC
  obtain ⟨hmρ,henv⟩ := hm f hc' hv t htt
  have hα : 1 < HFM.F05.densityExponent W.legacy := by
    change 1 < (1 + min W.a 3) / 2
    have hmin := lt_min W.a_gt (show (1 : ℝ) < 3 by norm_num)
    linarith
  let V : Exponents := ⟨HFM.F05.densityExponent W.legacy,W.b,hα,W.b_gt⟩
  have hdom (y : E) : |HFM.density f t y| ≤ M * HFM.spatialWeight V.legacy y := by
    simpa [HFM.spatialWeight,Exponents.legacy,V] using henv y
  apply ((HFM.spatialWeight_coulomb_majorant V.legacy x).1.const_mul M).mono'
    ((hmρ.smul (by unfold HFM.coulomb; fun_prop)).aestronglyMeasurable)
  filter_upwards [] with y
  change ‖HFM.density f t y • HFM.coulomb (x-y)‖ ≤
    M * (HFM.spatialWeight V.legacy y / ‖x-y‖ ^ 2)
  rw [norm_smul,Real.norm_eq_abs,HFM.F03Kernel.norm_coulomb]
  exact (mul_le_mul_of_nonneg_right (hdom y) (by positivity)).trans_eq (by ring)

theorem Slab.transport_total (h : Slab W.a W.b (isRel d) u R f)
    (t : ℝ) (ht : t ∈ Icc 0 R) (x p : E) :
    derivWithin (fun s : ℝ => f s (x,p)) (Icc 0 R) t +
    fderiv ℝ (f t) (x,p) (HFM.velocity d p,HFM.electricField f t x) = 0 := by
  have e := h.transport t ht x p
  rw [inner_gradient_left,inner_gradient_left,add_assoc,split_derivative _ (h.slice t ht),
    speed_eq,force_eq] at e
  exact e

theorem Slab.representative (h : Slab W.a W.b (isRel d) u R f) (hR : 0 < R) :
    LocalClassicalOn W d u R (linExt R f) := by
  let g := linExt R f
  have e : EqOn g f (Icc 0 R) := fun t ht => linExt_eq R f t ht.2
  have Eeq (t : ℝ) (ht : t ∈ Icc 0 R) := field_congr (g:=g) (f:=f) (e ht)
  have Ssub {T : ℝ} (hT : T ∈ Icc 0 R) : Icc 0 T ⊆ Icc (0:ℝ) R :=
    fun _ ht => ⟨ht.1,ht.2.trans hT.2⟩
  have Xsub {T : ℝ} (hT : T ∈ Icc 0 R) : HFM.slab T ⊆ strip R :=
    fun _ hq => Ssub hT hq
  obtain ⟨C,hC,hb⟩ := h.pointwise
  change LocalClassicalOn W d u R g
  refine {
    c1 := h.c1.congr (fun q hq => congrFun (e hq) q.2)
    spatial_c1 := ?_
    time_differentiable := fun t ht x p => (h.linExt_time hR t ht (x,p)).differentiableWithinAt
    nonneg := ?_
    initial := ?_
    density_integrable := ?_
    field_integrable := ?_
    field_differentiable := ?_
    vlasov := ?_
    weighted_bound := ?_
    derivative_bound := ?_
    field_continuous := ?_
    field_derivative_continuous := ?_
    field_bounded := ?_ }
  · intro t ht; rw [e ht]; exact h.slice t ht
  · intro t ht; rw [e ht]; exact h.nonneg t ht
  · rw [e (show (0:ℝ) ∈ Icc 0 R from ⟨le_rfl,hR.le⟩)]; exact h.trace
  · intro t ht x; rw [e ht]; exact (h.integrals t ht x).1
  · intro t ht x; unfold HFM.density; rw [e ht]; exact (h.integrals t ht x).2
  · intro t ht; rw [Eeq t ht]; exact h.diff t ht
  · intro t ht x p
    have hd : derivWithin (fun s => g s (x,p)) (Ici 0) t =
        derivWithin (fun s => f s (x,p)) (Icc 0 R) t :=
      (h.linExt_time hR t ht (x,p)).derivWithin (uniqueDiffOn_Ici 0 t ht.1)
    rw [hd,e ht,Eeq t ht]
    exact h.transport_total t ht x p
  · intro T hT
    refine ⟨C,hC,?_⟩
    intro t ht z
    rw [e (Ssub hT ht)]
    exact (hb t (Ssub hT ht) z).1
  · intro T hT
    refine ⟨C,hC,?_⟩
    intro t ht z
    rw [e (Ssub hT ht)]
    exact (hb t (Ssub hT ht) z).2
  · intro T hT
    apply (h.cont.mono (Xsub hT)).congr
    intro q hq
    exact congrFun (Eeq q.1 (Ssub hT hq)) q.2
  · intro T hT
    apply (h.contD.mono (Xsub hT)).congr
    intro q hq
    change fderiv ℝ (HFM.electricField g q.1) q.2 = fderiv ℝ (HFM.electricField f q.1) q.2
    rw [Eeq q.1 (Ssub hT hq)]
  · intro T hT
    obtain ⟨B,hB⟩ := h.bdd
    refine ⟨B,?_⟩
    intro t ht x
    unfold HFM.spatialFieldDerivative
    rw [Eeq t (Ssub hT ht)]
    exact hB t (Ssub hT ht) x

/-- Any total function with the right restriction gives the same
one-sided solution. There is no constraint on its arbitrary future. -/
theorem of_representative (hR : 0 < R) (h : LocalClassicalOn W d u R g)
    (e : EqOn g f (Icc 0 R)) : Slab W.a W.b (isRel d) u R f := by
  have Eeq (t : ℝ) (ht : t ∈ Icc 0 R) : force f t = HFM.electricField g t :=
    (field_congr (g:=g) (f:=f) (e ht)).symm
  have h0 : (0:ℝ) ∈ Icc 0 R := ⟨le_rfl,hR.le⟩
  have h1 : R ∈ Icc 0 R := ⟨hR.le,le_rfl⟩
  refine {
    trace := ?_
    nonneg := ?_
    transport := ?_
    c1 := h.c1.congr (fun q hq => congrFun (e hq).symm q.2)
    diff := ?_
    cont := ?_
    contD := ?_
    bdd := ?_
    finite := ?_ }
  · rw [← e h0]; exact h.initial
  · intro t ht; rw [← e ht]; exact h.nonneg t ht
  · intro t ht x p
    have hd : HasDerivWithinAt (fun s => f s (x,p))
        (derivWithin (fun s : ℝ => g s (x,p)) (Ici 0) t) (Icc 0 R) t :=
      ((h.time_differentiable t ht x p).hasDerivWithinAt.mono
        (show Icc 0 R ⊆ Ici (0:ℝ) from fun _ hs => hs.1)).congr
        (fun s hs => congrFun (e hs).symm _) (congrFun (e ht).symm _)
    rw [hd.derivWithin (uniqueDiffOn_Icc hR t ht),← e ht,Eeq t ht,inner_gradient_left,
      inner_gradient_left,add_assoc,split_derivative _ (h.spatial_c1 t ht),speed_eq]
    exact h.vlasov t ht x p
  · intro t ht; rw [Eeq t ht]; exact h.field_differentiable t ht
  · apply (h.field_continuous R h1).congr
    exact fun q hq => congrFun (Eeq q.1 hq) q.2
  · apply (h.field_derivative_continuous R h1).congr
    intro q hq
    change fderiv ℝ (force f q.1) q.2 = fderiv ℝ (HFM.electricField g q.1) q.2
    rw [Eeq q.1 hq]
  · obtain ⟨B,hB⟩ := h.field_bounded R h1
    refine ⟨B,?_⟩
    intro t ht x
    rw [Eeq t ht]
    exact hB t ht x
  · obtain ⟨C,_,hv⟩ := h.weighted_bound R h1
    obtain ⟨D,_,hg⟩ := h.derivative_bound R h1
    refine lt_of_le_of_lt ?_ (ENNReal.add_lt_top.mpr
      ⟨ENNReal.ofReal_lt_top (r := C), ENNReal.ofReal_lt_top (r := 2*D)⟩)
    apply iSup₂_le
    intro t ht
    rw [← e ht,grad_norm_eq _ (h.spatial_c1 t ht)]
    apply add_le_add
    · apply iSup_le
      intro z
      rw [weight_eq]
      have hw : 0 < solutionWeight W d t z := by
        cases d <;> simp only [solutionWeight,spatialWeight,momentumWeight,HFM.gamma,HFM.bracket] <;>
          positivity
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hw).mpr (hv t ht z))
    · apply iSup_le
      intro z
      apply ENNReal.ofReal_le_ofReal
      exact (gradSize_bounds _ (h.spatial_c1 t ht) z).1.trans
        (mul_le_mul_of_nonneg_left (hg t ht z) (by norm_num))

theorem closed_iff (W : Exponents) (d : HFM.Dynamics) (u : Z → ℝ) (R : ℝ) (hR : 0 < R)
    (f : F) : Slab W.a W.b (isRel d) u R f ↔
      ∃ g : F, EqOn g f (Icc 0 R) ∧ LocalClassicalOn W d u R g := by
  constructor
  · intro h
    exact ⟨_,fun t ht => linExt_eq R f t ht.2,h.representative hR⟩
  · rintro ⟨g,e,h⟩
    exact of_representative hR h e

#print axioms closed_iff
end ArXivV3.Paper
