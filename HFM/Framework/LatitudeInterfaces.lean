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
open scoped ENNReal NNReal
namespace HFM.Static

open scoped Pointwise
set_option maxHeartbeats 4000000
theorem P04_sphere_latitude_pushforward :
  ∃ K : ℝ, 0 < K ∧ ∀ (ω : E), ‖ω‖ = 1 →
  ∀ f : ℝ → ℝ, Measurable f → (∀ t, 0 ≤ f t) →
  (∫⁻ u : Metric.sphere (0:E) 1, nn (f (dot ω (u:E)))
    ∂(volume : Measure E).toSphere) ≤
    nn K * ∫⁻ t : ℝ in Set.Icc (-1) 1, nn (f t) := by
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
  have hchart : ∀ B : OrthonormalBasis (Fin 3) ℝ E,
      let Φ : ℝ × ℝ → E := fun q => B.repr.symm
        (toLp 2 ![q.1, Real.sqrt (1-q.1^2)*Real.cos q.2,
          Real.sqrt (1-q.1^2)*Real.sin q.2])
      Measure.map Φ (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
        ((Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi))) =
      Measure.map (Subtype.val : Metric.sphere (0:E) 1 → E)
        (volume : Measure E).toSphere := by
    exact P04_orthonormal_sphere_chart_pushforward
  refine ⟨2*Real.pi, by positivity, ?_⟩
  intro ω hω f hf _hfn
  have hv : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (fun _ : Fin 3 => ω)) := by
    rw [orthonormal_subsingleton_iff]
    intro i
    exact hω
  obtain ⟨B, hB⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp :
    Module.finrank ℝ E = Fintype.card (Fin 3))
  have hB0 : B 0 = ω := hB 0 (by simp)
  let Φ : ℝ × ℝ → E := fun q => B.repr.symm
    (toLp 2 ![q.1, Real.sqrt (1-q.1^2)*Real.cos q.2,
      Real.sqrt (1-q.1^2)*Real.sin q.2])
  have hΦ : Continuous Φ := by
    apply B.repr.symm.continuous.comp
    apply (PiLp.continuous_toLp 2 _).comp
    fun_prop
  have hdot (q : ℝ × ℝ) : dot ω (Φ q) = q.1 := by
    rw [dot, ← hB0, ← B.repr_apply_apply]
    simp [Φ]
  have hmeas : Measurable (fun z : E => nn (f (dot ω z))) := by
    apply Measurable.ennreal_ofReal
    exact hf.comp (by unfold dot; fun_prop)
  have hpush : (∫⁻ u : Metric.sphere (0:E) 1, nn (f (dot ω (u:E)))
      ∂(volume : Measure E).toSphere) =
      ∫⁻ q : ℝ × ℝ in (Set.Ioo (-1) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi),
        nn (f q.1) ∂(volume : Measure ℝ).prod (volume : Measure ℝ) := by
    rw [← lintegral_map hmeas measurable_subtype_coe, ← hchart B,
      lintegral_map hmeas hΦ.measurable]
    apply lintegral_congr_ae
    filter_upwards with q
    rw [hdot]
  rw [hpush, setLIntegral_prod (fun q : ℝ × ℝ => nn (f q.1))
    ((hf.comp measurable_fst).ennreal_ofReal.aemeasurable)]
  simp only [lintegral_const, Measure.restrict_apply_univ]
  have hlen : (volume : Measure ℝ) (Set.Ioo (-Real.pi) Real.pi) = nn (2*Real.pi) := by
    rw [Real.volume_Ioo]
    congr 1
    ring
  rw [hlen]
  calc
    _ = nn (2*Real.pi) * ∫⁻ t : ℝ in Set.Ioo (-1) 1, nn (f t) := by
      rw [lintegral_mul_const' (nn (2*Real.pi)) (fun t : ℝ => nn (f t)) ENNReal.ofReal_ne_top]
      exact mul_comm _ _
    _ ≤ _ := mul_le_mul_right (lintegral_mono_set Set.Ioo_subset_Icc_self) _

end HFM.Static
#print axioms HFM.Static.P04_sphere_latitude_pushforward
