import HFM.Framework.Static
import Mathlib.Tactic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
noncomputable section
open MeasureTheory WithLp
open scoped ENNReal NNReal Pointwise
set_option maxHeartbeats 4000000
namespace HFM.Static
open HFM.Static

theorem P04_sphere_cap_latitude_pushforward :
  ∃ K : ℝ, 0 < K ∧ ∀ (ω x : E) (σ : ℝ),
  ‖ω‖ = 1 → ‖x‖ = 1 → 0 < σ → σ ≤ 1/64 → α ω x ≤ 8*σ →
  ∀ f : ℝ → ℝ, Measurable f → (∀ t, 0 ≤ f t) →
  (∫⁻ u : Metric.sphere (0:E) 1 in
    {u | σ ≤ ‖x-dot x (u:E) • (u:E)‖ ∧ ‖x-dot x (u:E) • (u:E)‖ < 2*σ},
      nn (f (dot ω (u:E))) ∂(volume : Measure E).toSphere) ≤
    nn (K*σ) * ∫⁻ t : ℝ in Set.Icc (-16*σ) (16*σ), nn (f t) := by
  classical
  have parameter_density :
  (∀ B : OrthonormalBasis (Fin 3) ℝ E,
  let Φ : ℝ × ℝ → E := fun q => B.repr.symm
    (toLp 2 ![q.1, Real.sqrt (1-q.1^2)*Real.cos q.2,
      Real.sqrt (1-q.1^2)*Real.sin q.2])
  let D : Set (ℝ × ℝ) := (Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi)
  let μ : Measure (ℝ × ℝ) := ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict D
  let ν : Measure (Set.Ioi (0:ℝ)) := (Measure.volumeIoiPow 2).restrict
    (Set.Iio ⟨1, by norm_num⟩)
  let Ψ : (ℝ × ℝ) × Set.Ioi (0:ℝ) → E := fun p => (p.2:ℝ) • Φ p.1
  let C : (ℝ × ℝ) × Set.Ioi (0:ℝ) → E := fun p => toLp 2 ![p.1.1, p.1.2, (p.2:ℝ)]
  let S : Set E := {p | -1 < p 0 ∧ p 0 < 1 ∧
    -Real.pi < p 1 ∧ p 1 < Real.pi ∧ 0 < p 2 ∧ p 2 < 1}
  let G : E → E := fun p => toLp 2 ![p 2*p 0,
    p 2*Real.sqrt (1-(p 0)^2)*Real.cos (p 1),
    p 2*Real.sqrt (1-(p 0)^2)*Real.sin (p 1)]
  Measure.map C (μ.prod ν) =
    ((volume : Measure E).restrict S).withDensity (fun p => nn ((p 2)^2)) : Prop) := by
    intro B
    dsimp only
    let K : (ℝ × ℝ) × ℝ → E := fun p => toLp 2 ![p.1.1, p.1.2, p.2]
    let Q : E ≃ᵐ ((ℝ × ℝ) × ℝ) :=
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm |>.trans
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).trans
          ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow) |>.trans
            MeasurableEquiv.prodComm)
    have hQ : MeasurePreserving Q volume volume := by
      have ha := PiLp.volume_preserving_ofLp (Fin 3)
      have hb := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
      have hc := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
      have hd := Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
        (ν := (volume : Measure (ℝ × ℝ)))
      exact hd.comp (hc.comp (hb.comp ha))
    have hK : K = Q.symm := by
      funext p
      apply Q.injective
      simp [Q, K, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.finTwoArrow]
      rfl
    have hKm : Measurable K := hK ▸ Q.symm.measurable
    have hKpres : MeasurePreserving K volume volume := hK ▸ hQ.symm Q
    have hweight {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
        (f : α → β) (m : Measure α) (w : β → ℝ≥0∞)
        (hf : Measurable f) (hw : Measurable w) :
        Measure.map f (m.withDensity (w ∘ f)) = (Measure.map f m).withDensity w := by
      apply Measure.ext_of_lintegral
      intro z hz
      rw [lintegral_map hz hf]
      change (∫⁻ a, (z ∘ f) a ∂m.withDensity (w ∘ f)) = _
      rw [lintegral_withDensity_eq_lintegral_mul _ (hw.comp hf) (hz.comp hf),
        lintegral_withDensity_eq_lintegral_mul _ hw hz,
        lintegral_map (hw.mul hz) hf]
      rfl
    let R : Set.Ioi (0:ℝ) → ℝ := Subtype.val
    let m : Measure (Set.Ioi (0:ℝ)) := (Measure.comap R volume).restrict
      (Set.Iio ⟨1, by norm_num⟩)
    have hRm : Measurable R := measurable_subtype_coe
    have hRbase : Measure.map R m = (volume : Measure ℝ).restrict (Set.Ioo 0 1) := by
      have he := MeasurableEmbedding.subtype_coe (measurableSet_Ioi : MeasurableSet (Set.Ioi (0:ℝ)))
      have hp : R ⁻¹' Set.Iio (1:ℝ) = Set.Iio (⟨1, by norm_num⟩ : Set.Ioi (0:ℝ)) := rfl
      dsimp [m]
      rw [← hp, ← he.restrict_map, he.map_comap]
      simp only [Subtype.range_coe]
      rw [Measure.restrict_restrict measurableSet_Iio]
      congr 1
      ext r
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioi, Set.mem_Ioo]
      tauto
    have hw : Measurable (fun r : ℝ => nn (r^2)) := by unfold nn; fun_prop
    have hrad : Measure.map R
        ((Measure.volumeIoiPow 2).restrict (Set.Iio (⟨1, by norm_num⟩ : Set.Ioi (0:ℝ)))) =
        ((volume : Measure ℝ).restrict (Set.Ioo 0 1)).withDensity (fun r => nn (r^2)) := by
      change Measure.map R (((Measure.comap R volume).withDensity
        ((fun r : ℝ => nn (r^2)) ∘ R)).restrict _) = _
      rw [restrict_withDensity measurableSet_Iio, hweight R m _ hRm hw, hRbase]
    let a : Measure (ℝ × ℝ) := ((volume : Measure ℝ).prod volume).restrict
      ((Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi))
    let b : Measure (Set.Ioi (0:ℝ)) := (Measure.volumeIoiPow 2).restrict
      (Set.Iio ⟨1, by norm_num⟩)
    let c : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo 0 1)
    let T : Set E := {p | -1 < p 0 ∧ p 0 < 1 ∧ -Real.pi < p 1 ∧
      p 1 < Real.pi ∧ 0 < p 2 ∧ p 2 < 1}
    have hpre : K ⁻¹' T = ((Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi)) ×ˢ
        (Set.Ioo 0 1) := by
      ext p
      simp [K, T, Set.mem_prod, Set.mem_Ioo, and_assoc]
    have hbase : Measure.map K (a.prod c) = (volume : Measure E).restrict T := by
      have hKe : MeasurableEmbedding K := hK ▸ Q.symm.measurableEmbedding
      dsimp [a, c]
      rw [Measure.prod_restrict]
      change Measure.map K ((volume : Measure ((ℝ × ℝ) × ℝ)).restrict _) = _
      rw [← hpre, ← hKe.restrict_map, hKpres.map_eq]
    have hprod : Measure.map (Prod.map id R) (a.prod b) = a.prod (Measure.map R b) := by
      simpa only [Measure.map_id] using
        (Measure.map_prod_map a b measurable_id hRm).symm
    have hwe : Measurable (fun p : E => nn ((p 2)^2)) := by
      unfold nn
      fun_prop
    change Measure.map (K ∘ Prod.map id R) (a.prod b) =
      ((volume : Measure E).restrict T).withDensity (fun p => nn ((p 2)^2))
    rw [← Measure.map_map hKm (measurable_id.prodMap hRm), hprod]
    rw [show Measure.map R b = c.withDensity (fun r => nn (r^2)) from hrad,
      prod_withDensity_right hw]
    change Measure.map K ((a.prod c).withDensity ((fun p : E => nn ((p 2)^2)) ∘ K)) = _
    rw [hweight K (a.prod c) _ hKm hwe, hbase]
  have canonical_jacobian :
  (∀ B : OrthonormalBasis (Fin 3) ℝ E,
  let Φ : ℝ × ℝ → E := fun q => B.repr.symm
    (toLp 2 ![q.1, Real.sqrt (1-q.1^2)*Real.cos q.2,
      Real.sqrt (1-q.1^2)*Real.sin q.2])
  let D : Set (ℝ × ℝ) := (Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi)
  let μ : Measure (ℝ × ℝ) := ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict D
  let ν : Measure (Set.Ioi (0:ℝ)) := (Measure.volumeIoiPow 2).restrict
    (Set.Iio ⟨1, by norm_num⟩)
  let Ψ : (ℝ × ℝ) × Set.Ioi (0:ℝ) → E := fun p => (p.2:ℝ) • Φ p.1
  let C : (ℝ × ℝ) × Set.Ioi (0:ℝ) → E := fun p => toLp 2 ![p.1.1, p.1.2, (p.2:ℝ)]
  let S : Set E := {p | -1 < p 0 ∧ p 0 < 1 ∧
    -Real.pi < p 1 ∧ p 1 < Real.pi ∧ 0 < p 2 ∧ p 2 < 1}
  let G : E → E := fun p => toLp 2 ![p 2*p 0,
    p 2*Real.sqrt (1-(p 0)^2)*Real.cos (p 1),
    p 2*Real.sqrt (1-(p 0)^2)*Real.sin (p 1)]
  ∀ p ∈ S, |(fderiv ℝ G p).det| = (p 2)^2 : Prop) := by
    intro B Φ D μ ν Ψ C S G p hp
    have hpos : 0 < 1 - (p 0)^2 := by
      have ht : -1 < p 0 ∧ p 0 < 1 := ⟨hp.1, hp.2.1⟩
      nlinarith
    let T := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
    let c (i : Fin 3) : E →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp T.toContinuousLinearMap
    have hc (i : Fin 3) : HasFDerivAt (fun x : E => x i) (c i) p := (c i).hasFDerivAt
    have hs := ((hasFDerivAt_const (1:ℝ) p).sub ((hc 0).pow 2)).sqrt hpos.ne'
    let l0 : E →L[ℝ] ℝ := p 2 • c 0 + p 0 • c 2
    let lS : E →L[ℝ] ℝ := (1 / (2 * Real.sqrt (1-(p 0)^2))) • (0 - (2 • (p 0)^1) • c 0)
    let lR : E →L[ℝ] ℝ := p 2 • lS + Real.sqrt (1-(p 0)^2) • c 2
    let l1 : E →L[ℝ] ℝ := (p 2 * Real.sqrt (1-(p 0)^2)) • (-Real.sin (p 1) • c 1) + Real.cos (p 1) • lR
    let l2 : E →L[ℝ] ℝ := (p 2 * Real.sqrt (1-(p 0)^2)) • (Real.cos (p 1) • c 1) + Real.sin (p 1) • lR
    let L : E →L[ℝ] E := T.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![l0, l1, l2])
    have hd0 : HasFDerivAt (fun x : E => x 2*x 0) l0 p := (hc 2).mul (hc 0)
    have hd1 : HasFDerivAt (fun x : E => x 2*Real.sqrt (1-(x 0)^2)*Real.cos (x 1)) l1 p := ((hc 2).mul hs).mul (hc 1).cos
    have hd2 : HasFDerivAt (fun x : E => x 2*Real.sqrt (1-(x 0)^2)*Real.sin (x 1)) l2 p := ((hc 2).mul hs).mul (hc 1).sin
    have hd : HasFDerivAt G L p := by
      apply T.symm.toContinuousLinearMap.hasFDerivAt.comp p
      apply hasFDerivAt_pi.mpr
      intro i
      fin_cases i
      · exact hd0
      · exact hd1
      · exact hd2
    have hsq : (Real.sqrt (1-(p 0)^2))^2 = 1-(p 0)^2 := Real.sq_sqrt hpos.le
    have hsne : Real.sqrt (1-(p 0)^2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hdet : L.toLinearMap.det = -(p 2)^2 := by
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
      rw [Matrix.det_fin_three]
      simp [LinearMap.toMatrix_apply, L, T, l0, l1, l2, lR, lS, c,
        EuclideanSpace.basisFun_apply]
      field_simp
      ring_nf
      rw [hsq]
      have htrig := congrArg (fun z : ℝ => (p 2)^2*z) (Real.sin_sq_add_cos_sq (p 1))
      nlinarith only [htrig]
    rw [hd.fderiv]
    change |L.toLinearMap.det| = _
    rw [hdet, abs_neg, abs_of_nonneg (sq_nonneg _)]
  have canonical_chart_geometry :
  (∀ B : OrthonormalBasis (Fin 3) ℝ E,
  let Φ : ℝ × ℝ → E := fun q => B.repr.symm
    (toLp 2 ![q.1, Real.sqrt (1-q.1^2)*Real.cos q.2,
      Real.sqrt (1-q.1^2)*Real.sin q.2])
  let D : Set (ℝ × ℝ) := (Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi)
  let μ : Measure (ℝ × ℝ) := ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict D
  let ν : Measure (Set.Ioi (0:ℝ)) := (Measure.volumeIoiPow 2).restrict
    (Set.Iio ⟨1, by norm_num⟩)
  let Ψ : (ℝ × ℝ) × Set.Ioi (0:ℝ) → E := fun p => (p.2:ℝ) • Φ p.1
  let C : (ℝ × ℝ) × Set.Ioi (0:ℝ) → E := fun p => toLp 2 ![p.1.1, p.1.2, (p.2:ℝ)]
  let S : Set E := {p | -1 < p 0 ∧ p 0 < 1 ∧
    -Real.pi < p 1 ∧ p 1 < Real.pi ∧ 0 < p 2 ∧ p 2 < 1}
  let G : E → E := fun p => toLp 2 ![p 2*p 0,
    p 2*Real.sqrt (1-(p 0)^2)*Real.cos (p 1),
    p 2*Real.sqrt (1-(p 0)^2)*Real.sin (p 1)]
  Set.InjOn G S ∧ G '' S =ᵐ[volume] Metric.ball (0:E) 1 : Prop) := by
    intro B
    dsimp only
    let S : Set E := {p | -1 < p 0 ∧ p 0 < 1 ∧ -Real.pi < p 1 ∧ p 1 < Real.pi ∧ 0 < p 2 ∧ p 2 < 1}
    let G : E → E := fun p => toLp 2 ![p 2*p 0,
      p 2*Real.sqrt (1-(p 0)^2)*Real.cos (p 1),p 2*Real.sqrt (1-(p 0)^2)*Real.sin (p 1)]
    change Set.InjOn G S ∧ G '' S =ᵐ[volume] Metric.ball (0:E) 1
    have hnorm (x : E) : ‖x‖^2 = (x 0)^2+(x 1)^2+(x 2)^2 := by
      simpa [Fin.sum_univ_succ,add_assoc] using EuclideanSpace.real_norm_sq_eq x
    have hrad (p : E) (hp : p ∈ S) : ‖G p‖ = p 2 := by
      have ht : 0 ≤ 1-(p 0)^2 := by nlinarith [hp.1,hp.2.1]
      have hs := Real.sq_sqrt ht
      have hc := Real.cos_sq_add_sin_sq (p 1)
      have hn := hnorm (G p)
      simp [G] at hn
      have he : ‖G p‖^2 = (p 2)^2 := by
        calc
          _ = (p 2)^2*((p 0)^2+Real.sqrt (1-(p 0)^2)^2*(Real.cos (p 1)^2+Real.sin (p 1)^2)) := by rw [hn]; ring
          _ = _ := by rw [hc,hs]; ring
      exact (sq_eq_sq₀ (norm_nonneg _) hp.2.2.2.2.1.le).mp he
    have hsinj : Set.InjOn G S := by
      intro p hp q hq he
      have hr : p 2 = q 2 := by rw [←hrad p hp,←hrad q hq,he]
      have he0 := congrArg (fun x : E => x 0) he
      have he1 := congrArg (fun x : E => x 1) he
      have he2 := congrArg (fun x : E => x 2) he
      simp [G] at he0 he1 he2
      have ht : p 0 = q 0 := by
        rw [←hr] at he0
        exact mul_left_cancel₀ hp.2.2.2.2.1.ne' he0
      have hs : 0 < Real.sqrt (1-(p 0)^2) := Real.sqrt_pos.mpr (by nlinarith [hp.1,hp.2.1])
      have ha : 0 < p 2*Real.sqrt (1-(p 0)^2) := mul_pos hp.2.2.2.2.1 hs
      have hcos : Real.cos (p 1) = Real.cos (q 1) := by rw [←hr,←ht] at he1; nlinarith
      have hsin : Real.sin (p 1) = Real.sin (q 1) := by rw [←hr,←ht] at he2; nlinarith
      have harg : p 1 = q 1 := by
        have hpθ : p 1 ∈ Set.Ioc (-Real.pi) Real.pi := ⟨hp.2.2.1,hp.2.2.2.1.le⟩
        have hqθ : q 1 ∈ Set.Ioc (-Real.pi) Real.pi := ⟨hq.2.2.1,hq.2.2.2.1.le⟩
        rw [←Complex.arg_cos_add_sin_mul_I hpθ,←Complex.arg_cos_add_sin_mul_I hqθ]
        simp only [←Complex.ofReal_cos,←Complex.ofReal_sin,hcos,hsin]
      ext i
      fin_cases i <;> simp [ht,harg,hr]
    have hsub : G '' S ⊆ Metric.ball (0:E) 1 := by
      rintro x ⟨p,hp,rfl⟩
      simpa [Metric.mem_ball,dist_zero_right,hrad p hp] using hp.2.2.2.2.2
    have hcover (x : E) (hx : x ∈ Metric.ball (0:E) 1) (hx2 : x 2 ≠ 0) : x ∈ G '' S := by
      let r := ‖x‖
      let z : ℂ := ⟨x 1,x 2⟩
      have hr : 0 < r := by
        apply norm_pos_iff.mpr
        intro he
        apply hx2
        simp [he]
      have hr1 : r < 1 := by simpa [r,Metric.mem_ball,dist_zero_right] using hx
      have hn := hnorm x
      have hz0 : z ≠ 0 := by
        intro he
        apply hx2
        exact congrArg Complex.im he
      have hz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hzs : ‖z‖^2 = (x 1)^2+(x 2)^2 := by
        simpa [z,Complex.normSq_apply,pow_two] using Complex.sq_norm z
      have ht : -1 < x 0/r ∧ x 0/r < 1 := by
        constructor
        · apply (lt_div_iff₀ hr).mpr
          nlinarith [sq_pos_of_ne_zero hx2]
        · apply (div_lt_iff₀ hr).mpr
          nlinarith [sq_pos_of_ne_zero hx2]
      have hts : 0 < 1-(x 0/r)^2 := by nlinarith [ht.1,ht.2]
      have hs : r*Real.sqrt (1-(x 0/r)^2) = ‖z‖ := by
        have he := Real.sq_sqrt hts.le
        have hrr : r ≠ 0 := hr.ne'
        have hsq : (r*Real.sqrt (1-(x 0/r)^2))^2 = ‖z‖^2 := by
          rw [mul_pow,he,div_pow]
          field_simp
          dsimp [r] at *
          nlinarith
        exact (sq_eq_sq₀ (mul_nonneg hr.le (Real.sqrt_nonneg _)) hz.le).mp hsq
      let p : E := toLp 2 ![x 0/r,Complex.arg z,r]
      refine ⟨p,?_,?_⟩
      · change -1 < x 0/r ∧ x 0/r < 1 ∧ -Real.pi < Complex.arg z ∧ Complex.arg z < Real.pi ∧ 0 < r ∧ r < 1
        exact ⟨ht.1,ht.2,Complex.neg_pi_lt_arg z,Complex.arg_lt_pi_iff.mpr (Or.inr hx2),hr,hr1⟩
      · have hc := Complex.norm_mul_cos_arg z
        have hsi := Complex.norm_mul_sin_arg z
        ext i
        fin_cases i
        · simp [G,p]
          field_simp
        · change r*Real.sqrt (1-(x 0/r)^2)*Real.cos (Complex.arg z)=x 1
          rw [hs]
          exact hc
        · change r*Real.sqrt (1-(x 0/r)^2)*Real.sin (Complex.arg z)=x 2
          rw [hs]
          exact hsi
    let T : Submodule ℝ E :=
      { carrier := {x | x 2 = 0}
        zero_mem' := rfl
        add_mem' := by
          intro x y hx hy
          change x 2 = 0 at hx
          change y 2 = 0 at hy
          change x 2+y 2=0
          rw [hx,hy]; norm_num
        smul_mem' := by
          intro c x hx
          change x 2=0 at hx
          change c*x 2=0
          rw [hx,mul_zero] }
    have hT : T ≠ ⊤ := by
      intro he
      have hx : (toLp 2 ![0,0,1] : E) ∈ T := by rw [he]; trivial
      change (1:ℝ) = 0 at hx
      norm_num at hx
    have hnull : (volume : Measure E) (T : Set E) = 0 := Measure.addHaar_submodule volume T hT
    have hne : ∀ᵐ x : E ∂volume, x 2 ≠ 0 := by
      change ∀ᵐ x : E ∂volume, x ∉ (T : Set E)
      apply ae_iff.mpr
      simpa using hnull
    refine ⟨hsinj,?_⟩
    filter_upwards [hne] with x hx
    exact propext ⟨fun h => hsub h,fun h => hcover x h hx⟩
  have P04_orthonormal_spherical_volume_chart :
    ∀ B : OrthonormalBasis (Fin 3) ℝ E,
    let Φ : ℝ × ℝ → E := fun q => B.repr.symm
      (toLp 2 ![q.1, Real.sqrt (1-q.1^2)*Real.cos q.2,
        Real.sqrt (1-q.1^2)*Real.sin q.2])
    let D : Set (ℝ × ℝ) := (Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi)
    let μ : Measure (ℝ × ℝ) := ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict D
    let ν : Measure (Set.Ioi (0:ℝ)) := (Measure.volumeIoiPow 2).restrict
      (Set.Iio ⟨1, by norm_num⟩)
    let Ψ : (ℝ × ℝ) × Set.Ioi (0:ℝ) → E := fun p => (p.2:ℝ) • Φ p.1
    Measure.map Ψ (μ.prod ν) =
        (volume : Measure E).restrict (Metric.ball 0 1) := by
    intro B
    let Φ : ℝ × ℝ → E := fun q => B.repr.symm
      (toLp 2 ![q.1, Real.sqrt (1-q.1^2)*Real.cos q.2,
        Real.sqrt (1-q.1^2)*Real.sin q.2])
    let D : Set (ℝ × ℝ) := (Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi)
    let μ : Measure (ℝ × ℝ) := ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict D
    let ν : Measure (Set.Ioi (0:ℝ)) := (Measure.volumeIoiPow 2).restrict
      (Set.Iio ⟨1, by norm_num⟩)
    let Ψ : (ℝ × ℝ) × Set.Ioi (0:ℝ) → E := fun p => (p.2:ℝ) • Φ p.1
    let C : (ℝ × ℝ) × Set.Ioi (0:ℝ) → E := fun p => toLp 2 ![p.1.1, p.1.2, (p.2:ℝ)]
    let S : Set E := {p | -1 < p 0 ∧ p 0 < 1 ∧
      -Real.pi < p 1 ∧ p 1 < Real.pi ∧ 0 < p 2 ∧ p 2 < 1}
    let G : E → E := fun p => toLp 2 ![p 2*p 0,
      p 2*Real.sqrt (1-(p 0)^2)*Real.cos (p 1),
      p 2*Real.sqrt (1-(p 0)^2)*Real.sin (p 1)]
    have hparam : Measure.map C (μ.prod ν) =
        ((volume : Measure E).restrict S).withDensity (fun p => nn ((p 2)^2)) := by
      exact parameter_density B
    have hdiff : ∀ p ∈ S, DifferentiableAt ℝ G p := by
      intro p hp
      have hp0 : -1 < p 0 ∧ p 0 < 1 := ⟨hp.1, hp.2.1⟩
      have hpos : 0 < 1 - (p 0)^2 := by nlinarith [sq_nonneg (p 0 + 1), sq_nonneg (p 0 - 1)]
      have hc (i : Fin 3) : DifferentiableAt ℝ (fun x : E => x i) p :=
        ((ContinuousLinearMap.proj i).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap).differentiableAt
      dsimp [G]
      apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.differentiableAt.comp p
      apply differentiableAt_pi.mpr
      intro i
      fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk]
      all_goals fun_prop (disch := positivity)
    have hdet : ∀ p ∈ S, |(fderiv ℝ G p).det| = (p 2)^2 := by
      exact canonical_jacobian B
    have hcalc : ∀ p ∈ S, DifferentiableAt ℝ G p ∧
        |(fderiv ℝ G p).det| = (p 2)^2 := fun p hp => ⟨hdiff p hp, hdet p hp⟩
    have hnorm : ∀ p ∈ S, ‖G p‖ = p 2 := by
      intro p hp
      have ht : 0 ≤ 1-(p 0)^2 := by nlinarith [hp.1, hp.2.1]
      have hs : ‖G p‖^2 = (p 2)^2 := by
        dsimp [G]
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ, Real.norm_eq_abs, sq_abs, mul_pow]
        rw [Real.sq_sqrt ht]
        have hh := congrArg (fun z : ℝ => (p 2)^2*(1-(p 0)^2)*z)
          (Real.sin_sq_add_cos_sq (p 1))
        nlinarith only [hh]
      have hr : 0 < p 2 := hp.2.2.2.2.1
      nlinarith [norm_nonneg (G p)]
    have hsubset : G '' S ⊆ Metric.ball (0:E) 1 := by
      rintro _ ⟨p, hp, rfl⟩
      simpa [Metric.mem_ball, dist_zero_right, hnorm p hp] using hp.2.2.2.2.2
    have htop : Set.InjOn G S ∧ G '' S =ᵐ[volume] Metric.ball (0:E) 1 := by
      exact canonical_chart_geometry B
    have hC : Measurable C := by dsimp [C]; fun_prop
    have hG : Measurable G := by dsimp [G]; fun_prop
    have hS : MeasurableSet S := by dsimp [S]; measurability
    have hchange := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure E)
      hS.nullMeasurableSet (fun p hp => (hcalc p hp).1.hasFDerivAt.hasFDerivWithinAt) htop.1
    have hdensity : ((volume : Measure E).restrict S).withDensity
        (fun p => ENNReal.ofReal |(fderiv ℝ G p).det|) =
        ((volume : Measure E).restrict S).withDensity (fun p => nn ((p 2)^2)) := by
      apply withDensity_congr_ae
      filter_upwards [ae_restrict_mem hS] with p hp
      rw [(hcalc p hp).2]
      rfl
    rw [hdensity, Measure.restrict_congr_set htop.2] at hchange
    have hball : (B.repr.symm : E → E) ⁻¹' Metric.ball 0 1 = Metric.ball 0 1 := by
      ext p
      simp [Metric.mem_ball, dist_zero_right]
    have hL := B.repr.symm.measurePreserving.restrict_preimage (s := Metric.ball (0:E) 1) measurableSet_ball
    rw [hball] at hL
    have hfunc : Ψ = B.repr.symm ∘ G ∘ C := by
      funext p
      dsimp [Ψ, Φ, G, C, Function.comp_def]
      rw [← LinearIsometryEquiv.map_smul]
      congr 1
      ext i
      fin_cases i <;> simp [mul_assoc]
    change Measure.map Ψ (μ.prod ν) = _
    rw [hfunc, ← Measure.map_map B.repr.symm.continuous.measurable (hG.comp hC),
      ← Measure.map_map hG hC, hparam, hchange]
    exact hL.map_eq
  have P04_orthonormal_sphere_chart_pushforward :
    ∀ B : OrthonormalBasis (Fin 3) ℝ E,
        let Φ : ℝ × ℝ → E := fun q => B.repr.symm
          (toLp 2 ![q.1, Real.sqrt (1-q.1^2)*Real.cos q.2,
            Real.sqrt (1-q.1^2)*Real.sin q.2])
        Measure.map Φ (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
          ((Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi))) =
        Measure.map (Subtype.val : Metric.sphere (0:E) 1 → E)
          (volume : Measure E).toSphere := by
    have hradial : Measure.map (Subtype.val : Metric.sphere (0:E) 1 → E)
        (volume : Measure E).toSphere =
        (3:ℝ≥0∞) • Measure.map (unit : E → E) ((volume : Measure E).restrict (Metric.ball 0 1)) := by
      have hm : Measurable (unit : E → E) := by unfold unit; fun_prop
      ext A hA
      rw [Measure.map_apply measurable_subtype_coe hA,
        Measure.toSphere_apply' _ (hA.preimage measurable_subtype_coe)]
      rw [Measure.smul_apply, Measure.map_apply hm hA, Measure.restrict_apply (hA.preimage hm)]
      simp only [finrank_euclideanSpace_fin, smul_eq_mul]
      congr 1
      have he : Set.Ioo (0:ℝ) 1 • ((Subtype.val : Metric.sphere (0:E) 1 → E) ''
          ((Subtype.val : Metric.sphere (0:E) 1 → E) ⁻¹' A)) =
          ((unit ⁻¹' A) ∩ Metric.ball (0:E) 1) \ {0} := by
        ext y
        constructor
        · rintro ⟨c, hc, z, ⟨u, hu, rfl⟩, rfl⟩
          have hn : ‖(u:E)‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using u.property
          have hnorm : ‖c • (u:E)‖ = c := by simp [norm_smul, hn, abs_of_pos hc.1]
          have hunit : unit (c • (u:E)) = (u:E) := by
            simp [unit, hnorm, smul_smul, hc.1.ne']
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · simpa [Set.mem_preimage, hunit] using hu
          · simpa [Metric.mem_ball, dist_zero_right, hnorm] using hc.2
          · simp only [Set.mem_singleton_iff]
            intro hzero
            have : c = 0 := by simpa [hzero] using hnorm.symm
            linarith [hc.1]
        · rintro ⟨⟨hyA, hyball⟩, hy0⟩
          have hy : y ≠ 0 := by simpa using hy0
          have hn : ‖unit y‖ = 1 := by simp [unit, norm_smul, norm_ne_zero_iff.mpr hy]
          refine ⟨‖y‖, ⟨norm_pos_iff.mpr hy, ?_⟩, unit y, ?_, ?_⟩
          · simpa [Metric.mem_ball, dist_zero_right] using hyball
          · exact ⟨⟨unit y, by simpa [Metric.mem_sphere, dist_zero_right] using hn⟩, hyA, rfl⟩
          · simp [unit, smul_smul, norm_ne_zero_iff.mpr hy]
      rw [he, measure_sdiff_null (measure_singleton _)]
    intro B
    let Φ : ℝ × ℝ → E := fun q => B.repr.symm
      (toLp 2 ![q.1, Real.sqrt (1-q.1^2)*Real.cos q.2,
        Real.sqrt (1-q.1^2)*Real.sin q.2])
    let D : Set (ℝ × ℝ) := (Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi)
    let μ : Measure (ℝ × ℝ) := ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict D
    let ν : Measure (Set.Ioi (0:ℝ)) := (Measure.volumeIoiPow 2).restrict
      (Set.Iio ⟨1, by norm_num⟩)
    let Ψ : (ℝ × ℝ) × Set.Ioi (0:ℝ) → E := fun p => (p.2:ℝ) • Φ p.1
    have hvolume : Measure.map Ψ (μ.prod ν) =
        (volume : Measure E).restrict (Metric.ball 0 1) := by
      exact P04_orthonormal_spherical_volume_chart B
    have hΦ : Continuous Φ := by
      apply B.repr.symm.continuous.comp
      apply (PiLp.continuous_toLp 2 _).comp
      fun_prop
    have hΨ : Measurable Ψ := by dsimp [Ψ]; fun_prop
    have hunit : Measurable (unit : E → E) := by unfold unit; fun_prop
    have hD : MeasurableSet D := measurableSet_Ioo.prod measurableSet_Ioo
    have hnorm (q : ℝ × ℝ) (hq : q ∈ D) : ‖Φ q‖ = 1 := by
      have ht : 0 ≤ 1-q.1^2 := by
        have hh := hq.1
        nlinarith [hh.1, hh.2]
      have hs : ‖Φ q‖^2 = 1 := by
        dsimp [Φ]
        rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ, Real.norm_eq_abs, sq_abs, mul_pow]
        rw [Real.sq_sqrt ht]
        have hh := congrArg (fun z : ℝ => (1-q.1^2)*z) (Real.sin_sq_add_cos_sq q.2)
        nlinarith [hh]
      nlinarith [norm_nonneg (Φ q)]
    have hae : ∀ᵐ p ∂μ.prod ν, p.1 ∈ D := by
      apply (Measure.ae_prod_iff_ae_ae (hD.preimage measurable_fst)).mpr
      filter_upwards [ae_restrict_mem hD] with q hq
      exact Filter.Eventually.of_forall (fun _ => hq)
    have hmaps : Measure.map (unit ∘ Ψ) (μ.prod ν) =
        Measure.map (Φ ∘ Prod.fst) (μ.prod ν) := by
      apply Measure.map_congr
      filter_upwards [hae] with p hp
      have hr : 0 < (p.2:ℝ) := p.2.property
      simp [Ψ, unit, norm_smul, hnorm p.1 hp,
        abs_of_pos hr, smul_smul, hr.ne']
    have hmν : ν Set.univ = (1/3 : ℝ≥0∞) := by
      dsimp [ν]
      rw [Measure.restrict_apply_univ, Measure.volumeIoiPow_apply_Iio]
      norm_num [ENNReal.ofReal_div_of_pos]
    have he : Measure.map unit ((volume : Measure E).restrict (Metric.ball 0 1)) =
        (1/3 : ℝ≥0∞) • Measure.map Φ μ := by
      rw [← hvolume, Measure.map_map hunit hΨ, hmaps,
        ← Measure.map_map hΦ.measurable measurable_fst, Measure.map_fst_prod,
        Measure.map_smul, hmν]
    change Measure.map Φ μ = _
    rw [hradial, he, smul_smul]
    rw [one_div, ENNReal.mul_inv_cancel (by norm_num : (3:ℝ≥0∞) ≠ 0)
      (by simp : (3:ℝ≥0∞) ≠ ⊤), one_smul]
  have P04_sphere_latitude_angle_disintegration :
    ∀ (b : OrthonormalBasis (Fin 3) ℝ E) (G : E → ℝ≥0∞), Measurable G →
    (∫⁻ u : Metric.sphere (0:E) 1, G (u:E) ∂(volume : Measure E).toSphere) =
    ∫⁻ t : ℝ in Set.Ioo (-1) 1, ∫⁻ θ : ℝ in Set.Ioc 0 (2*Real.pi),
      G (t • b 0 + Real.sqrt (1-t^2) •
        (Real.cos θ • b 1 + Real.sin θ • b 2)) := by
    intro b G hG
    let Φ : ℝ × ℝ → E := fun q => b.repr.symm
      (toLp 2 ![q.1,Real.sqrt (1-q.1^2)*Real.cos q.2,Real.sqrt (1-q.1^2)*Real.sin q.2])
    have hΦ : Measurable Φ := by
      apply b.repr.symm.continuous.measurable.comp
      fun_prop
    have hrepr (t θ : ℝ) : Φ (t,θ) = t • b 0 + Real.sqrt (1-t^2) •
        (Real.cos θ • b 1 + Real.sin θ • b 2) := by
      rw [show Φ (t,θ) = b.repr.symm (toLp 2 ![t,Real.sqrt (1-t^2)*Real.cos θ,Real.sqrt (1-t^2)*Real.sin θ]) from rfl,
        ←b.sum_repr_symm]
      simp [Fin.sum_univ_succ,smul_add,smul_smul]
    have hsplit (f : ℝ → ℝ≥0∞) (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
        (∫⁻ θ in Set.Ioc a c, f θ) = (∫⁻ θ in Set.Ioc a b, f θ) + ∫⁻ θ in Set.Ioc b c, f θ := by
      rw [←Set.Ioc_union_Ioc_eq_Ioc hab hbc]
      apply lintegral_union measurableSet_Ioc
      apply Set.disjoint_left.mpr
      intro θ hθ hθ'
      exact (not_lt_of_ge hθ.2) hθ'.1
    have hperiod (f : ℝ → ℝ≥0∞) (hf : ∀ θ, f (θ+2*Real.pi)=f θ) :
        (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, f θ) =
          ∫⁻ θ in Set.Ioc 0 (2*Real.pi), f θ := by
      have hp := Real.pi_pos
      have himage : (fun θ : ℝ => θ+2*Real.pi) '' Set.Ioc (-Real.pi) 0 = Set.Ioc Real.pi (2*Real.pi) := by
        ext θ
        constructor
        · rintro ⟨s,hs,rfl⟩
          constructor <;> linarith [hs.1,hs.2]
        · intro hθ
          refine ⟨θ-2*Real.pi,⟨by linarith [hθ.1],by linarith [hθ.2]⟩,by ring⟩
      have ht : (∫⁻ θ in Set.Ioc (-Real.pi) 0, f θ) = ∫⁻ θ in Set.Ioc Real.pi (2*Real.pi), f θ := by
        calc
          _ = ∫⁻ θ in Set.Ioc (-Real.pi) 0, f (θ+2*Real.pi) := by simp_rw [hf]
          _ = ∫⁻ θ in (fun θ : ℝ => θ+2*Real.pi) '' Set.Ioc (-Real.pi) 0, f θ :=
            (measurePreserving_add_right (volume : Measure ℝ) (2*Real.pi)).setLIntegral_comp_emb
              (MeasurableEquiv.addRight (2*Real.pi)).measurableEmbedding f _
          _ = _ := by rw [himage]
      rw [setLIntegral_congr Ioo_ae_eq_Ioc,
        hsplit f (-Real.pi) 0 Real.pi (by linarith) hp.le,
        hsplit f 0 Real.pi (2*Real.pi) hp.le (by linarith),ht,add_comm]
    have hchart := P04_orthonormal_sphere_chart_pushforward b
    change Measure.map Φ _ = _ at hchart
    calc
      _ = ∫⁻ x : E, G x ∂Measure.map (Subtype.val : Metric.sphere (0:E) 1 → E) (volume : Measure E).toSphere :=
        (lintegral_map hG measurable_subtype_coe).symm
      _ = ∫⁻ q : ℝ × ℝ in (Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi), G (Φ q) ∂((volume : Measure ℝ).prod volume) := by
        rw [←hchart,lintegral_map hG hΦ]
      _ = ∫⁻ t : ℝ in Set.Ioo (-1) 1, ∫⁻ θ : ℝ in Set.Ioo (-Real.pi) Real.pi, G (Φ (t,θ)) := by
        rw [←Measure.prod_restrict]
        exact lintegral_prod _ ((hG.comp hΦ).aemeasurable)
      _ = _ := by
        apply lintegral_congr
        intro t
        simp_rw [hrepr]
        apply hperiod
        intro θ
        rw [Real.cos_add_two_pi,Real.sin_add_two_pi]
  have P04_sine_band_measure :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
    volume {θ : ℝ | θ ∈ Set.Ioc 0 (2*Real.pi) ∧ |Real.sin θ| ≤ ε} ≤
      ENNReal.ofReal (8*ε) := by
    intro ε hε hεhalf
    have _ := hεhalf
    have hnear (t : ℝ) (ht : |t| ≤ Real.pi/2) (hs : |Real.sin t| ≤ ε) : |t| ≤ 2*ε := by
      have hb := Real.mul_abs_le_abs_sin ht
      have hp := Real.pi_pos
      have hlt := Real.pi_lt_four
      have hm : (2/Real.pi)*|t| ≤ ε := hb.trans hs
      have hm' := mul_le_mul_of_nonneg_left hm hp.le
      have he : Real.pi*((2/Real.pi)*|t|)=2*|t| := by field_simp
      rw [he] at hm'
      nlinarith [mul_le_mul_of_nonneg_right (le_of_lt hlt) hε.le]
    let S := {θ : ℝ | θ ∈ Set.Ioc 0 (2*Real.pi) ∧ |Real.sin θ| ≤ ε}
    let U := Set.Icc (0:ℝ) (2*ε)
    let V := Set.Icc (Real.pi-2*ε) (Real.pi+2*ε)
    let W := Set.Icc (2*Real.pi-2*ε) (2*Real.pi)
    have hsub : S ⊆ (U ∪ V) ∪ W := by
      intro t ht
      have ht0 := ht.1.1
      have ht2 := ht.1.2
      by_cases h1 : t ≤ Real.pi/2
      · have hn := hnear t (by rw [abs_of_pos ht0]; exact h1) ht.2
        exact Or.inl (Or.inl ⟨ht0.le,by simpa only [abs_of_pos ht0] using hn⟩)
      · by_cases h2 : t ≤ 3*Real.pi/2
        · have ha : |t-Real.pi| ≤ Real.pi/2 := by rw [abs_le]; constructor <;> linarith
          have hs : |Real.sin (t-Real.pi)| ≤ ε := by simpa only [Real.sin_sub_pi,abs_neg] using ht.2
          have hn := hnear (t-Real.pi) ha hs
          rw [abs_le] at hn
          exact Or.inl (Or.inr ⟨by linarith [hn.1],by linarith [hn.2]⟩)
        · have ha : |t-2*Real.pi| ≤ Real.pi/2 := by rw [abs_le]; constructor <;> linarith
          have hs : |Real.sin (t-2*Real.pi)| ≤ ε := by simpa only [Real.sin_sub_two_pi] using ht.2
          have hn := hnear (t-2*Real.pi) ha hs
          rw [abs_le] at hn
          exact Or.inr ⟨by linarith [hn.1],ht2⟩
    calc
      volume S ≤ volume ((U ∪ V) ∪ W) := measure_mono hsub
      _ ≤ volume U + volume V + volume W :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ = ENNReal.ofReal (8*ε) := by
        dsimp only [U,V,W]
        rw [Real.volume_Icc,Real.volume_Icc,Real.volume_Icc]
        have h1 : 2*ε-0=2*ε := sub_zero _
        have h2 : (Real.pi+2*ε)-(Real.pi-2*ε)=4*ε := by ring
        have h3 : 2*Real.pi-(2*Real.pi-2*ε)=2*ε := by ring
        rw [h1,h2,h3,← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  have hsupport (ω x u : E) (σ : ℝ)
      (hω : ‖ω‖ = 1) (hx : ‖x‖ = 1) (hu : ‖u‖ = 1)
      (hσ : 0 < σ) (hσmax : σ ≤ 1/64) (ha : α ω x ≤ 8*σ)
      (hs : ‖x-dot x u • u‖ < 2*σ) :
      dot ω u ∈ Set.Icc (-16*σ) (16*σ) := by
    have hgram : ‖x-dot x u • u‖^2 = 1-(dot x u)^2 := by
      rw [norm_sub_sq_real]
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu, hx,
        dot, real_inner_smul_right]
      ring
    have hc : (3/4:ℝ) ≤ |dot x u| := by
      have hs0 := norm_nonneg (x-dot x u • u)
      nlinarith [sq_abs (dot x u), abs_nonneg (dot x u)]
    have he : dot x u * dot ω u = dot ω x - dot ω (x-dot x u • u) := by
      simp only [dot, inner_sub_right, real_inner_smul_right]
      ring
    have hw : |dot ω (x-dot x u • u)| ≤ ‖x-dot x u • u‖ := by
      simpa [dot, hω] using abs_real_inner_le_norm ω (x-dot x u • u)
    have ha' : |dot ω x| ≤ 8*σ := by simpa [α, hx] using ha
    have hm : |dot x u| * |dot ω u| ≤ 8*σ + ‖x-dot x u • u‖ := by
      calc
        _ = |dot ω x - dot ω (x-dot x u • u)| := by rw [← abs_mul, he]
        _ ≤ |dot ω x| + |dot ω (x-dot x u • u)| := abs_sub _ _
        _ ≤ _ := add_le_add ha' hw
    have hb : |dot ω u| ≤ 16*σ := by
      nlinarith [abs_nonneg (dot ω u)]
    simpa only [Set.mem_Icc, neg_mul] using abs_le.mp hb
  have hnoncritical (σ β : ℝ) (hσmax : σ ≤ 1/64)
      (hb : β ∈ Set.Icc (-16*σ) (16*σ)) :
      1/2 ≤ Real.sqrt (1-β^2) := by
    have ha : |β| ≤ 1/4 := by
      apply abs_le.mpr
      constructor <;> linarith [hb.1, hb.2]
    have hsquare : β^2 ≤ 1/16 := by nlinarith [sq_abs β, abs_nonneg β]
    have hpos : 0 ≤ 1-β^2 := by linarith
    nlinarith [Real.sq_sqrt hpos, Real.sqrt_nonneg (1-β^2)]
  refine ⟨64,by norm_num,?_⟩
  intro ω x σ hω hx hσ hσmax ha f hf hfn
  let r : E := x-dot ω x • ω
  have hrperp : dot ω r = 0 := by simp [r,dot,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hω]
  have hrnorm : ‖r‖^2 = 1-(dot ω x)^2 := by
    dsimp [r]
    rw [norm_sub_sq_real]
    simp [dot,real_inner_smul_right,norm_smul,hω,hx,Real.norm_eq_abs,sq_abs]
    rw [real_inner_comm x ω]
    ring
  have ha' : |dot ω x| ≤ 1/8 := by
    have hh : |dot ω x| ≤ 8*σ := by simpa [α,hx] using ha
    linarith
  have hrp : 0 < ‖r‖ := by nlinarith [sq_abs (dot ω x),abs_nonneg (dot ω x),norm_nonneg r]
  let y : E := ‖r‖⁻¹ • r
  have hyn : ‖y‖ = 1 := by simp [y,norm_smul,abs_of_pos (inv_pos.2 hrp),hrp.ne']
  have hyperp : dot ω y = 0 := by
    change inner ℝ ω (‖r‖⁻¹ • r) = 0
    rw [real_inner_smul_right]
    change _ * dot ω r = 0
    rw [hrperp,mul_zero]
  let v : Fin 3 → E := fun i => if i=0 then ω else y
  have hv : Orthonormal ℝ (({0,1}:Set (Fin 3)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i,hi⟩ ⟨j,hj⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp_all [v,dot,real_inner_self_eq_norm_sq,real_inner_comm]
  obtain ⟨b,hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℝ E = Fintype.card (Fin 3))
  have hb0 : b 0 = ω := by simpa [v] using hb 0 (by simp)
  have hb1 : b 1 = y := by simpa [v] using hb 1 (by simp)
  have hxrepr : x = dot ω x • b 0 + ‖r‖ • b 1 := by
    rw [hb0,hb1]
    dsimp [y]
    rw [smul_smul,mul_inv_cancel₀ hrp.ne',one_smul]
    dsimp [r]
    abel
  have hx2 : dot (b 2) x = 0 := by
    rw [hxrepr]
    simp only [dot,inner_add_right,inner_smul_right]
    rw [b.orthonormal.inner_eq_zero (by decide : (2:Fin 3) ≠ 0),
      b.orthonormal.inner_eq_zero (by decide : (2:Fin 3) ≠ 1)]
    ring
  let Φ : ℝ → ℝ → E := fun t θ => t • b 0 + Real.sqrt (1-t^2) •
    (Real.cos θ • b 1+Real.sin θ • b 2)
  have hΦ (t θ : ℝ) : Φ t θ = b.repr.symm
      (toLp 2 ![t,Real.sqrt (1-t^2)*Real.cos θ,Real.sqrt (1-t^2)*Real.sin θ]) := by
    rw [←b.sum_repr_symm]
    simp [Φ,Fin.sum_univ_succ,smul_add,smul_smul]
  have hdot0 (t θ : ℝ) : dot ω (Φ t θ) = t := by
    rw [dot,←hb0,←b.repr_apply_apply,hΦ]
    simp
  have hdot2 (t θ : ℝ) : dot (b 2) (Φ t θ) = Real.sqrt (1-t^2)*Real.sin θ := by
    rw [dot,←b.repr_apply_apply,hΦ]
    simp
  have hnorm (t θ : ℝ) (ht : t ∈ Set.Ioo (-1:ℝ) 1) : ‖Φ t θ‖ = 1 := by
    have ht0 : 0 ≤ 1-t^2 := by nlinarith [ht.1,ht.2]
    have hs : ‖Φ t θ‖^2 = 1 := by
      rw [hΦ,LinearIsometryEquiv.norm_map,EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,Matrix.cons_val_zero,
        Matrix.cons_val_succ,Real.norm_eq_abs,sq_abs,mul_pow]
      rw [Real.sq_sqrt ht0]
      have hh := congrArg (fun z : ℝ => (1-t^2)*z) (Real.sin_sq_add_cos_sq θ)
      nlinarith [hh]
    nlinarith [norm_nonneg (Φ t θ)]
  let S : Set E := {u | σ ≤ ‖x-dot x u • u‖ ∧ ‖x-dot x u • u‖ < 2*σ}
  let I : Set ℝ := Set.Icc (-16*σ) (16*σ)
  let J : Set ℝ := Set.Ioc 0 (2*Real.pi)
  let B : Set ℝ := {θ | θ ∈ J ∧ |Real.sin θ| ≤ 8*σ}
  have hSm : MeasurableSet S := by
    have hc : Continuous (fun u : E => ‖x-dot x u • u‖) := by unfold dot; fun_prop
    exact (measurableSet_le measurable_const hc.measurable).inter
      (measurableSet_lt hc.measurable measurable_const)
  have hBm : MeasurableSet B := by
    exact measurableSet_Ioc.inter (measurableSet_le (Real.continuous_sin.abs.measurable) measurable_const)
  have hI : MeasurableSet I := measurableSet_Icc
  have hBvol : volume B ≤ nn (64*σ) := by
    simpa only [B,J,show (8:ℝ)*(8*σ)=64*σ by ring,nn] using
      P04_sine_band_measure (8*σ) (by positivity) (by linarith)
  have hfiber (t θ : ℝ) (ht : t ∈ Set.Ioo (-1:ℝ) 1) (hu : Φ t θ ∈ S) :
      t ∈ I ∧ |Real.sin θ| ≤ 8*σ := by
    have hun := hnorm t θ ht
    have hsup := hsupport ω x (Φ t θ) σ hω hx hun hσ hσmax ha hu.2
    rw [hdot0] at hsup
    refine ⟨hsup,?_⟩
    have hgram : ‖x-dot x (Φ t θ) • Φ t θ‖^2 = 1-(dot x (Φ t θ))^2 := by
      rw [norm_sub_sq_real]
      simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hun,hx,dot,real_inner_smul_right]
      ring
    have hcoef : (3/4:ℝ) ≤ |dot x (Φ t θ)| := by
      have hn := norm_nonneg (x-dot x (Φ t θ) • Φ t θ)
      nlinarith [sq_abs (dot x (Φ t θ)),abs_nonneg (dot x (Φ t θ)),hu.2]
    have he : dot x (Φ t θ)*dot (b 2) (Φ t θ) =
        -dot (b 2) (x-dot x (Φ t θ) • Φ t θ) := by
      simp only [dot,inner_sub_right,inner_smul_right] at hx2 ⊢
      linarith
    have heabs : |dot x (Φ t θ)| * |dot (b 2) (Φ t θ)| ≤
        ‖x-dot x (Φ t θ) • Φ t θ‖ := by
      rw [←abs_mul,he,abs_neg]
      simpa [dot,b.orthonormal.norm_eq_one] using
        abs_real_inner_le_norm (b 2) (x-dot x (Φ t θ) • Φ t θ)
    have hbd : |dot (b 2) (Φ t θ)| ≤ 4*σ := by
      nlinarith [hu.2,abs_nonneg (dot (b 2) (Φ t θ))]
    rw [hdot2,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at hbd
    have hsqrt := hnoncritical σ t hσmax hsup
    nlinarith [abs_nonneg (Real.sin θ)]
  let G : E → ℝ≥0∞ := S.indicator (fun u => nn (f (dot ω u)))
  have hG : Measurable G := by
    apply Measurable.indicator _ hSm
    exact (hf.comp (by unfold dot; fun_prop)).ennreal_ofReal
  have heq : (∫⁻ u : Metric.sphere (0:E) 1 in {u | (u:E) ∈ S}, nn (f (dot ω (u:E)))
      ∂(volume : Measure E).toSphere) =
      ∫⁻ t : ℝ in Set.Ioo (-1) 1, ∫⁻ θ : ℝ in J, G (Φ t θ) := by
    rw [← P04_sphere_latitude_angle_disintegration b G hG]
    rw [← lintegral_indicator (f := fun u : Metric.sphere (0:E) 1 => nn (f (dot ω (u:E))))
      (show MeasurableSet {u : Metric.sphere (0:E) 1 | (u:E) ∈ S} from hSm.preimage measurable_subtype_coe)]
    apply lintegral_congr
    intro u
    rfl
  change (∫⁻ u : Metric.sphere (0:E) 1 in {u | (u:E) ∈ S}, nn (f (dot ω (u:E)))
    ∂(volume : Measure E).toSphere) ≤ _
  rw [heq]
  have hbound (t : ℝ) (ht : t ∈ Set.Ioo (-1:ℝ) 1) :
      (∫⁻ θ : ℝ in J, G (Φ t θ)) ≤ nn (64*σ)*I.indicator (fun t => nn (f t)) t := by
    by_cases htI : t ∈ I
    · rw [Set.indicator_of_mem htI]
      calc
        _ ≤ ∫⁻ θ : ℝ, B.indicator (fun _ => nn (f t)) θ := by
          apply le_trans ?_ (MeasureTheory.setLIntegral_le_lintegral J (B.indicator (fun _ => nn (f t))))
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
          by_cases hu : Φ t θ ∈ S
          · have hb := (hfiber t θ ht hu).2
            simp [G,Set.indicator_of_mem hu,Set.indicator_of_mem (show θ ∈ B from ⟨hθ,hb⟩),hdot0]
          · simp [G,hu]
        _ = nn (f t)*volume B := by rw [lintegral_indicator hBm]; simp
        _ ≤ nn (f t)*nn (64*σ) := mul_le_mul_right hBvol _
        _ = _ := mul_comm _ _
    · rw [Set.indicator_of_notMem htI,mul_zero]
      apply le_of_eq
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      have hu : Φ t θ ∉ S := fun hu => htI (hfiber t θ ht hu).1
      simp [G,hu]
  calc
    _ ≤ ∫⁻ t : ℝ in Set.Ioo (-1) 1, nn (64*σ)*I.indicator (fun t => nn (f t)) t := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hbound t ht
    _ ≤ ∫⁻ t : ℝ, nn (64*σ)*I.indicator (fun t => nn (f t)) t :=
      MeasureTheory.setLIntegral_le_lintegral (Set.Ioo (-1) 1) (fun t => nn (64*σ)*I.indicator (fun t => nn (f t)) t)
    _ = nn (64*σ)*(∫⁻ t : ℝ in I, nn (f t)) := by
      rw [lintegral_const_mul' (nn (64*σ)) _ (by exact ENNReal.ofReal_ne_top),lintegral_indicator hI]

end HFM.Static
#print axioms HFM.Static.P04_sphere_cap_latitude_pushforward
