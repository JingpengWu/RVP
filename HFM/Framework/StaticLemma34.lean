import HFM.Framework.Static
import HFM.Framework.FarAngularInterfaces
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Group.LIntegral

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open Set WithLp
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal BigOperators
set_option maxHeartbeats 4000000
namespace HFM.Static
open HFM.Static

theorem lemma_3_4 : ∃ C : ℝ, 0 < C ∧ ∀ (ω : E) (δ : ℝ) (q : E → ℝ),
    ‖ω‖ = 1 → 0 < δ → δ ≤ 1 / 2 → AEMeasurable q volume → (∀ y, 0 ≤ q y) →
    (∫⁻ y₁, ∫⁻ y₂, nn (q y₁ * q y₂) * A ω y₁ y₂) ≤
      nn (C * Real.log (2 / δ)) * (∫⁻ y, nn (q y ^ 2 * d δ ω y / ‖y‖)) ∧
    (∫⁻ y₁, ∫⁻ y₂, nn (q y₁ * q y₂ * (α ω y₁ ^ 2 + α ω y₂ ^ 2 + δ ^ 2)) * A₀ y₁ y₂) ≤
      nn (C * Real.log (2 / δ)) * (∫⁻ y, nn (q y ^ 2 * d δ ω y / ‖y‖)) := by
  have hA (ω : E) : Measurable (fun z : E × E => A ω z.1 z.2) := by
    have hf : Measurable (fun z : (E × E) × ℝ =>
        nn (|dot ω (segment z.1.1 z.1.2 z.2)|^2 / ‖segment z.1.1 z.1.2 z.2‖^4)) := by
      unfold nn dot segment
      fun_prop
    have hi := Measurable.lintegral_prod_right
      (f := fun (z : E × E) (t : ℝ) => nn (|dot ω (segment z.1 z.2 t)|^2 / ‖segment z.1 z.2 t‖^4))
      (ν := volume.restrict (Set.Icc (0:ℝ) 1)) hf
    have hn : Measurable (fun z : E × E => nn ((‖z.1-z.2‖^2)⁻¹)) := by
      unfold nn
      fun_prop
    exact hn.mul hi
  have hA0 : Measurable (fun z : E × E => A₀ z.1 z.2) := by
    have hf : Measurable (fun z : (E × E) × ℝ =>
        nn ((‖segment z.1.1 z.1.2 z.2‖^2)⁻¹)) := by
      unfold nn segment
      fun_prop
    have hi := Measurable.lintegral_prod_right
      (f := fun (z : E × E) (t : ℝ) => nn ((‖segment z.1 z.2 t‖^2)⁻¹))
      (ν := volume.restrict (Set.Icc (0:ℝ) 1)) hf
    have hn : Measurable (fun z : E × E => nn ((‖z.1-z.2‖^2)⁻¹)) := by
      unfold nn
      fun_prop
    exact hn.mul hi
  have hα (ω : E) : Measurable (α ω) := by
    unfold α dot
    fun_prop
  have hd (δ : ℝ) (ω : E) : Measurable (d δ ω) := by
    unfold d
    exact (measurable_const.add ((hα ω).pow_const 2)).sqrt
  have hK0 (ω : E) (δ : ℝ) : Measurable (fun z : E × E =>
      nn (α ω z.1^2 + α ω z.2^2 + δ^2) * A₀ z.1 z.2) := by
    exact (ENNReal.measurable_ofReal.comp
      (((hα ω).comp measurable_fst |>.pow_const 2).add
        ((hα ω).comp measurable_snd |>.pow_const 2) |>.add measurable_const)).mul hA0
  have hflip (x y : E) (f : E → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ t in Set.Icc (0:ℝ) 1, f (segment x y t)) =
      ∫⁻ t in Set.Icc (0:ℝ) 1, f (segment y x t) := by
    have he : (fun t : ℝ => 1-t) ⁻¹' Set.Icc (0:ℝ) 1 = Set.Icc 0 1 := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Icc]
      constructor <;> intro ht <;> constructor <;> linarith [ht.1,ht.2]
    have hp : MeasurePreserving (fun t : ℝ => 1-t)
        (volume.restrict (Set.Icc (0:ℝ) 1)) (volume.restrict (Set.Icc (0:ℝ) 1)) := by
      simpa only [he] using ((volume : Measure ℝ).measurePreserving_sub_left (1:ℝ)).restrict_preimage (s := Set.Icc (0:ℝ) 1) measurableSet_Icc
    have hs : Measurable (fun t : ℝ => f (segment x y t)) := hf.comp (by unfold segment; fun_prop)
    calc
      _ = ∫⁻ t in Set.Icc (0:ℝ) 1, f (segment x y (1-t)) := (hp.lintegral_comp hs).symm
      _ = _ := by
        apply lintegral_congr
        intro t
        congr 1
        unfold segment
        module
  have hsym (ω : E) (x y : E) : A ω x y = A ω y x ∧ A₀ x y = A₀ y x := by
    constructor
    · unfold A
      rw [norm_sub_rev x y]
      congr 1
      exact hflip x y (fun z => nn (|dot ω z|^2/‖z‖^4)) (by unfold nn dot; fun_prop)
    · unfold A₀
      rw [norm_sub_rev x y]
      congr 1
      exact hflip x y (fun z => nn ((‖z‖^2)⁻¹)) (by unfold nn; fun_prop)
  have inverse_square_ball_projection_cylinder_reduction : ∀ (ω x : E) (r : ℝ) (F : ℝ → ℝ),
          ‖ω‖ = 1 → 0 < r → Measurable F → (∀ t, 0 ≤ F t) →
          (∫⁻ y : E in Metric.ball x (r / 2),
            nn ((‖x-y‖^2)⁻¹) * nn (F (dot ω (y-x)))) ≤
          ∫⁻ t : ℝ in Set.Ioo (-r/2) (r/2), nn (F t) *
            (∫⁻ z : EuclideanSpace ℝ (Fin 2) in Metric.ball 0 (r/2),
              nn ((t^2 + ‖z‖^2)⁻¹)) := by
    intro ω x r F hω hr hF hFn
    have _ := hFn
    have hcoord : ∃ e : E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)),
        ∀ u : E, (e u).fst = dot ω u := by
      let V := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))
      have hdV : Module.finrank ℝ V = 3 := by
        rw [(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin 2))).finrank_eq]
        simp
      have hdE : Module.finrank ℝ E = 3 := by simp [E]
      let L : E ≃ₗᵢ[ℝ] V := (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ V)
        (finCongr (hdE.trans hdV.symm))
      let v0 : V := WithLp.toLp 2 (1,0)
      have hv0 : ‖v0‖ = 1 := by
        change ‖(WithLp.toLp 2 (1,(0:EuclideanSpace ℝ (Fin 2))):WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))‖ = 1
        rw [WithLp.prod_norm_eq_of_L2]
        norm_num
      let R := (ℝ ∙ (ω-L.symm v0))ᗮ.reflection
      have hR : R ω = L.symm v0 := Submodule.reflection_sub (by rw [hω,L.symm.norm_map,hv0])
      let e := R.trans L
      have heω : e ω = v0 := by
        change L (R ω) = v0
        rw [hR,L.apply_symm_apply]
      refine ⟨e, ?_⟩
      intro u
      have hh := e.inner_map_map ω u
      rw [heω] at hh
      change inner ℝ (WithLp.toLp 2 (1,(0:EuclideanSpace ℝ (Fin 2)))) (e u) = inner ℝ ω u at hh
      rw [WithLp.prod_inner_apply] at hh
      simpa [dot] using hh
    obtain ⟨e,he⟩ := hcoord
    let T : E ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2) :=
      (MeasurableEquiv.subRight x).trans (e.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 _).symm)
    let C : Set (ℝ × EuclideanSpace ℝ (Fin 2)) := Set.Ioo (-r/2) (r/2) ×ˢ Metric.ball 0 (r/2)
    let G : (ℝ × EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞ :=
      fun q => nn (F q.1) * nn ((q.1^2+‖q.2‖^2)⁻¹)
    have hshift : MeasurePreserving (fun y : E => y-x) volume volume := by
      simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure E) (-x)
    have hMP : MeasurePreserving T volume volume :=
      (WithLp.volume_preserving_ofLp ℝ (EuclideanSpace ℝ (Fin 2))).comp (e.measurePreserving.comp hshift)
    have ht (y : E) : (T y).1 = dot ω (y-x) := he (y-x)
    have hnorm (y : E) : ‖x-y‖^2 = (T y).1^2+‖(T y).2‖^2 := by
      change ‖x-y‖^2 = (e (y-x)).fst^2+‖(e (y-x)).snd‖^2
      have hh := WithLp.prod_norm_sq_eq_of_L2 (e (y-x))
      simpa only [Real.norm_eq_abs,sq_abs,e.norm_map,norm_sub_rev] using hh
    have hsubset : Metric.ball x (r/2) ⊆ T ⁻¹' C := by
      intro y hy
      have hn : ‖y-x‖ < r/2 := by simpa only [Metric.mem_ball,dist_eq_norm] using hy
      have hf := WithLp.norm_fst_le ℝ (e (y-x))
      have hs := WithLp.norm_snd_le ℝ (e (y-x))
      rw [e.norm_map] at hf hs
      have htf : |(T y).1| < r/2 := hf.trans_lt hn
      have hts : ‖(T y).2‖ < r/2 := hs.trans_lt hn
      exact ⟨by simpa only [Set.mem_Ioo,neg_div] using abs_lt.mp htf,by simpa only [Metric.mem_ball,dist_zero_right] using hts⟩
    have hG : Measurable G := by
      dsimp only [G,nn]
      exact (ENNReal.measurable_ofReal.comp (hF.comp measurable_fst)).mul (by fun_prop)
    have hC : MeasurableSet C := measurableSet_Ioo.prod measurableSet_ball
    have hchange : (∫⁻ y : E in T ⁻¹' C, G (T y)) = ∫⁻ q in C, G q :=
      (hMP.restrict_preimage hC).lintegral_comp_emb T.measurableEmbedding G
    calc
      _ = ∫⁻ y : E in Metric.ball x (r/2), G (T y) := by
        apply lintegral_congr
        intro y
        dsimp only [G]
        rw [hnorm,← ht]
        exact mul_comm _ _
      _ ≤ ∫⁻ y : E in T ⁻¹' C, G (T y) := lintegral_mono_set hsubset
      _ = ∫⁻ q in C, G q := hchange
      _ = ∫⁻ t : ℝ in Set.Ioo (-r/2) (r/2), nn (F t) *
          (∫⁻ z : EuclideanSpace ℝ (Fin 2) in Metric.ball 0 (r/2), nn ((t^2+‖z‖^2)⁻¹)) := by
        rw [MeasureTheory.Measure.volume_eq_prod]
        rw [setLIntegral_prod _ hG.aemeasurable]
        apply lintegral_congr
        intro t
        simpa only [G,nn] using (lintegral_const_mul' (ENNReal.ofReal (F t)) (fun z : EuclideanSpace ℝ (Fin 2) => ENNReal.ofReal ((t^2+‖z‖^2)⁻¹)) ENNReal.ofReal_ne_top)

  have planar_inverse_square_ball_section_integral : ∀ (r t : ℝ), 0 < r → t ≠ 0 →
          (∫⁻ z : EuclideanSpace ℝ (Fin 2) in Metric.ball 0 (r/2),
            nn ((t^2 + ‖z‖^2)⁻¹)) =
          nn (Real.pi * Real.log (1 + (r / (2 * |t|))^2)) := by
    intro r t hr ht
    have hpos (s : ℝ) : 0 < t^2 + s^2 := by nlinarith [sq_pos_of_ne_zero ht, sq_nonneg s]
    have hc : Continuous (fun s : ℝ => (t^2+s^2)⁻¹) := by
      exact (continuous_const.add (continuous_id.pow 2)).inv₀ (fun s => (hpos s).ne')
    have hw : Continuous (fun s : ℝ => s * (t^2+s^2)⁻¹) := continuous_id.mul hc
    have hi : IntegrableOn (fun s : ℝ => s * (t^2+s^2)⁻¹) (Ioo 0 (r/2)) :=
      hw.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hz : IntegrableOn (fun z : EuclideanSpace ℝ (Fin 2) => (t^2+‖z‖^2)⁻¹)
        (Metric.ball 0 (r/2)) := by
      apply (integrableOn_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        (f := fun s : ℝ => (t^2+s^2)⁻¹) (r := r/2)).mpr
      simpa using hi
    have hpolar := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      ((Iio (r/2)).indicator (fun s : ℝ => (t^2+s^2)⁻¹))
    have hleft : (fun z : EuclideanSpace ℝ (Fin 2) =>
        (Iio (r/2)).indicator (fun s : ℝ => (t^2+s^2)⁻¹) ‖z‖) =
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (r/2)).indicator
          (fun z => (t^2+‖z‖^2)⁻¹) := by
      funext z
      simp only [indicator, mem_Iio, Metric.mem_ball, dist_zero_right]
    rw [hleft, integral_indicator measurableSet_ball] at hpolar
    have hright : (∫ s : ℝ in Ioi 0,
        s * (Iio (r/2)).indicator (fun s : ℝ => (t^2+s^2)⁻¹) s) =
        ∫ s : ℝ in Ioo 0 (r/2), s * (t^2+s^2)⁻¹ := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
      congr 1
      funext s
      by_cases hs : 0 < s <;> by_cases hsr : s < r/2 <;> simp [hs, hsr, indicator]
    have hunit : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (Metric.ball 0 1) = Real.pi := by
      simp [Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_ofReal Real.pi_pos.le]
    simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub,
      pow_one, smul_eq_mul, nsmul_eq_mul] at hpolar
    rw [hright, hunit] at hpolar
    have hradial : (∫ s : ℝ in Ioo 0 (r/2), s * (t^2+s^2)⁻¹) =
        (Real.log (t^2+(r/2)^2) - Real.log (t^2))/2 := by
      have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Real.log (t^2+s^2) / 2)
          (s * (t^2+s^2)⁻¹) s := by
        intro s
        convert (((hasDerivAt_const s (t^2)).add (hasDerivAt_pow 2 s)).log
          (hpos s).ne').div_const 2 using 1 <;>
          first | rfl | (norm_num; ring)
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : 0 ≤ r/2)]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
        (hw.intervalIntegrable 0 (r/2))]
      norm_num
      ring
    change (∫⁻ z : EuclideanSpace ℝ (Fin 2) in Metric.ball 0 (r/2),
      ENNReal.ofReal ((t^2+‖z‖^2)⁻¹)) = ENNReal.ofReal _
    rw [← ofReal_integral_eq_lintegral_ofReal hz (Filter.Eventually.of_forall (fun z => inv_nonneg.mpr (hpos ‖z‖).le))]
    congr 1
    rw [hpolar, hradial]
    have hquot : 1 + (r / (2 * |t|))^2 = (t^2+(r/2)^2) / t^2 := by
      field_simp
      nlinarith [sq_abs t]
    rw [hquot, Real.log_div (hpos (r/2)).ne' (pow_ne_zero 2 ht)]
    ring

  have inverse_square_ball_projection_log_bound : ∃ P : ℝ, 0 < P ∧ ∀ (ω x : E) (r : ℝ) (F : ℝ → ℝ),
        ‖ω‖=1 → 0<r → Measurable F → (∀ t,0≤F t) →
        (∫⁻ y : E in Metric.ball x (r/2), nn ((‖x-y‖^2)⁻¹)*nn (F (dot ω (y-x)))) ≤
          nn P * (∫⁻ t : ℝ in Set.Ioo (-r/2) (r/2), nn (F t*Real.log (2+r*|t|⁻¹))) := by
      have hcylinder : ∀ (ω x : E) (r : ℝ) (F : ℝ → ℝ),
          ‖ω‖ = 1 → 0 < r → Measurable F → (∀ t, 0 ≤ F t) →
          (∫⁻ y : E in Metric.ball x (r / 2),
            nn ((‖x-y‖^2)⁻¹) * nn (F (dot ω (y-x)))) ≤
          ∫⁻ t : ℝ in Set.Ioo (-r/2) (r/2), nn (F t) *
            (∫⁻ z : EuclideanSpace ℝ (Fin 2) in Metric.ball 0 (r/2),
              nn ((t^2 + ‖z‖^2)⁻¹)) := by
        exact inverse_square_ball_projection_cylinder_reduction
      have hsection : ∀ (r t : ℝ), 0 < r → t ≠ 0 →
          (∫⁻ z : EuclideanSpace ℝ (Fin 2) in Metric.ball 0 (r/2),
            nn ((t^2 + ‖z‖^2)⁻¹)) =
          nn (Real.pi * Real.log (1 + (r / (2 * |t|))^2)) := by
        exact planar_inverse_square_ball_section_integral
      refine ⟨2 * Real.pi, by positivity, ?_⟩
      intro ω x r F hω hr hF hFn
      apply (hcylinder ω x r F hω hr hF hFn).trans
      calc
        _ ≤ ∫⁻ t : ℝ in Set.Ioo (-r/2) (r/2),
            nn (2 * Real.pi) * nn (F t * Real.log (2 + r * |t|⁻¹)) := by
          apply lintegral_mono_ae
          have hne : ∀ᵐ t : ℝ ∂(volume : Measure ℝ), t ≠ 0 := by
            rw [ae_iff]
            simp
          filter_upwards [ae_restrict_of_ae hne] with t ht
          rw [hsection r t hr ht]
          have ha : 0 < |t| := abs_pos.mpr ht
          have hu : 0 < r / |t| := div_pos hr ha
          have hd : r / (2 * |t|) = (r / |t|) / 2 := by ring
          have hm : 1 + (r / (2 * |t|)) ^ 2 ≤ (2 + r / |t|) ^ 2 := by
            rw [hd]
            nlinarith [sq_nonneg (r / |t|)]
          have hl := Real.log_le_log (by positivity : 0 < 1 + (r / (2 * |t|)) ^ 2) hm
          rw [Real.log_pow, Nat.cast_ofNat] at hl
          have hp := mul_le_mul_of_nonneg_left hl Real.pi_pos.le
          have hscalar : Real.pi * Real.log (1 + (r / (2 * |t|)) ^ 2) ≤
              (2 * Real.pi) * Real.log (2 + r * |t|⁻¹) := by
            simpa only [div_eq_mul_inv] using
              (show Real.pi * Real.log (1 + (r / (2 * |t|)) ^ 2) ≤
                (2 * Real.pi) * Real.log (2 + r / |t|) by nlinarith)
          calc
            _ ≤ nn (F t) * nn ((2 * Real.pi) * Real.log (2 + r * |t|⁻¹)) :=
              mul_le_mul_right (ENNReal.ofReal_le_ofReal hscalar) _
            _ = _ := by
              rw [nn, nn, nn, nn, ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi),
                ENNReal.ofReal_mul (hFn t)]
              ac_rfl
        _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

  have log_interval_mass_bound : ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 0 < r →
      (∫⁻ t : ℝ in Set.Ioo (-r/2) (r/2), nn (Real.log (2+r*|t|⁻¹))) ≤ nn (K*r) := by
    let f : ℝ → ℝ := fun v => Real.log 2+|Real.log v|
    have hfn (v : ℝ) : 0 ≤ f v := by
      dsimp [f]; exact add_nonneg (Real.log_nonneg (by norm_num)) (abs_nonneg _)
    have hi : IntervalIntegrable f volume (-1/2) (1/2) :=
      intervalIntegrable_const.add (intervalIntegral.intervalIntegrable_log' : IntervalIntegrable Real.log volume (-1/2) (1/2)).abs
    let I : ℝ := ∫ v : ℝ in (-1/2)..(1/2), f v
    have hI : 0 ≤ I := intervalIntegral.integral_nonneg (by norm_num) (fun v _ => hfn v)
    refine ⟨I+1,by linarith,?_⟩
    intro r hr
    have hscaled : IntervalIntegrable (fun t : ℝ => f (t/r)) volume (-r/2) (r/2) := by
      have hh := hi.comp_mul_right (c := r⁻¹)
      convert hh using 1 <;> field_simp
    have hsi : IntegrableOn (fun t : ℝ => f (t/r)) (Set.Ioo (-r/2) (r/2)) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : -r/2 ≤ r/2)).mp hscaled
    have hmass : (∫ t : ℝ in Set.Ioo (-r/2) (r/2), f (t/r)) = r*I := by
      rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by linarith : -r/2 ≤ r/2),
        intervalIntegral.integral_comp_div f hr.ne']
      have hleft : (-r/2)/r = (-1/2:ℝ) := by field_simp
      have hright : (r/2)/r = (1/2:ℝ) := by field_simp
      rw [hleft,hright,smul_eq_mul]
    have hnorm (v : ℝ) (hv : |v| ≤ 1/2) : Real.log (2+|v|⁻¹) ≤ f v := by
      by_cases hz : v = 0
      · simp [hz,f]
      · have hp : 0 < |v| := abs_pos.mpr hz
        have ha : 2+|v|⁻¹ ≤ 2/|v| := by
          apply (le_div_iff₀ hp).mpr
          rw [add_mul,inv_mul_cancel₀ hp.ne']
          linarith
        have hl := Real.log_le_log (show 0 < 2+|v|⁻¹ by positivity) ha
        rw [Real.log_div (by norm_num) hp.ne',Real.log_abs] at hl
        exact hl.trans (by dsimp [f]; linarith [neg_le_abs (Real.log v)])
    have hmajor (t : ℝ) (ht : t ∈ Set.Ioo (-r/2) (r/2)) :
        Real.log (2+r*|t|⁻¹) ≤ f (t/r) := by
      have ha : |t| ≤ r/2 := abs_le.mpr ⟨by linarith [ht.1],ht.2.le⟩
      have hb : |t/r| ≤ 1/2 := by
        rw [abs_div,abs_of_pos hr]
        exact (div_le_iff₀ hr).mpr (by linarith)
      have he : r*|t|⁻¹ = |t/r|⁻¹ := by
        rw [abs_div,abs_of_pos hr,inv_div]
        exact (div_eq_mul_inv r |t|).symm
      rw [he]
      exact hnorm _ hb
    calc
      _ ≤ ∫⁻ t : ℝ in Set.Ioo (-r/2) (r/2), nn (f (t/r)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact ENNReal.ofReal_le_ofReal (hmajor t ht)
      _ = nn (∫ t : ℝ in Set.Ioo (-r/2) (r/2), f (t/r)) :=
        (ofReal_integral_eq_lintegral_ofReal hsi (ae_of_all _ (fun t => hfn (t/r)))).symm
      _ = nn (r*I) := congrArg nn hmass
      _ ≤ nn ((I+1)*r) := ENNReal.ofReal_le_ofReal (by nlinarith)

  have shifted_inverse_sqrt_interval_log_bound : ∃ J : ℝ, 0 < J ∧ ∀ r a δ : ℝ,
      0 < r → |a| ≤ r → 0 < δ → δ ≤ 1/2 →
      (∫⁻ t : ℝ in Set.Ioo (-r/2) (r/2),
        nn ((Real.sqrt ((r*δ)^2+(a+t)^2))⁻¹)) ≤ nn (J*Real.log (2/δ)) := by
    refine ⟨4, by norm_num, ?_⟩
    intro r a δ hr ha hδ hδhalf
    let c := r*δ
    have hc : 0 < c := mul_pos hr hδ
    have hcn : c ≠ 0 := ne_of_gt hc
    let f : ℝ → ℝ := fun t => (Real.sqrt (c^2+(a+t)^2))⁻¹
    have hpos (t : ℝ) : 0 < c^2+(a+t)^2 := by nlinarith [sq_nonneg (a+t),sq_pos_of_pos hc]
    have hcont : Continuous f := by
      apply Continuous.inv₀
      · fun_prop
      · intro t
        exact ne_of_gt (Real.sqrt_pos.2 (hpos t))
    have hderiv (t : ℝ) : HasDerivAt (fun t => Real.arsinh ((a+t)/c)) (f t) t := by
      have hd := (Real.hasDerivAt_arsinh ((a+t)/c)).comp t (((hasDerivAt_id t).const_add a).div_const c)
      have hs : Real.sqrt (1+((a+t)/c)^2) = Real.sqrt (c^2+(a+t)^2)/c := by
        rw [show 1+((a+t)/c)^2 = (c^2+(a+t)^2)/c^2 by field_simp]
        rw [Real.sqrt_div (le_of_lt (hpos t)),Real.sqrt_sq (le_of_lt hc)]
      have he : (Real.sqrt (1+((a+t)/c)^2))⁻¹ * (1/c) = f t := by
        dsimp only [f]
        rw [hs]
        field_simp
      simpa only [Function.comp_def,id_eq,he] using hd
    have hint : IntervalIntegrable f volume (-r/2) (r/2) := hcont.intervalIntegrable _ _
    have hI : (∫ t in (-r/2)..(r/2), f t) = Real.arsinh ((a+r/2)/c)-Real.arsinh ((a+(-r/2))/c) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) hint
    let q := 2/δ
    have hq : 4 ≤ q := by dsimp [q]; apply (le_div_iff₀ hδ).2; linarith
    have hqp : 0 < q := by linarith
    have hqc : q*c = 2*r := by dsimp [q,c]; field_simp
    have hau : (a+r/2)/c ≤ q := by
      apply (div_le_iff₀ hc).2
      rw [hqc]
      have := (abs_le.mp ha).2
      linarith
    have hal : -q ≤ (a+(-r/2))/c := by
      apply (le_div_iff₀ hc).2
      rw [neg_mul,hqc]
      have := (abs_le.mp ha).1
      linarith
    have hsqr : Real.sqrt (1+q^2) ≤ q+1 := by
      apply (Real.sqrt_le_iff).2
      constructor <;> nlinarith
    have hlog : Real.arsinh q ≤ 2*Real.log q := by
      unfold Real.arsinh
      calc
        Real.log (q+Real.sqrt (1+q^2)) ≤ Real.log (q^2) :=
          Real.log_le_log (by positivity) (by nlinarith)
        _ = _ := by rw [Real.log_pow]; norm_num
    have hbound : (∫ t in (-r/2)..(r/2), f t) ≤ 4*Real.log (2/δ) := by
      rw [hI]
      have hu := Real.arsinh_le_arsinh.mpr hau
      have hl := Real.arsinh_le_arsinh.mpr hal
      rw [Real.arsinh_neg] at hl
      dsimp only [q] at hlog
      linarith
    have hab : -r/2 ≤ r/2 := by linarith
    have hio : IntegrableOn f (Set.Ioo (-r/2) (r/2)) volume :=
      (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioo (-r/2) (r/2))] f := Filter.Eventually.of_forall (fun t => by dsimp [f]; positivity)
    change (∫⁻ t : ℝ in Set.Ioo (-r/2) (r/2), ENNReal.ofReal (f t)) ≤ ENNReal.ofReal (4*Real.log (2/δ))
    rw [← ofReal_integral_eq_lintegral_ofReal hio hnonneg]
    apply ENNReal.ofReal_le_ofReal
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hab]
    exact hbound

  have shifted_sqrt_log_interval_bound : ∃ Q : ℝ, 0<Q ∧ ∀ (r a δ : ℝ), 0<r → |a|≤r → 0<δ → δ≤1/2 →
        (∫⁻ t : ℝ in Set.Ioo (-r/2) (r/2),
          nn ((a^2+(a+t)^2+(r*δ)^2)/Real.sqrt ((r*δ)^2+(a+t)^2)*Real.log (2+r*|t|⁻¹))) ≤
          nn (Q*r^2*Real.log (2/δ)) := by
      have hlog : ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 0 < r →
          (∫⁻ t : ℝ in Set.Ioo (-r/2) (r/2), nn (Real.log (2+r*|t|⁻¹))) ≤ nn (K*r) := by
        exact log_interval_mass_bound
      have hkernel : ∃ J : ℝ, 0 < J ∧ ∀ r a δ : ℝ,
          0 < r → |a| ≤ r → 0 < δ → δ ≤ 1/2 →
          (∫⁻ t : ℝ in Set.Ioo (-r/2) (r/2),
            nn ((Real.sqrt ((r*δ)^2+(a+t)^2))⁻¹)) ≤ nn (J*Real.log (2/δ)) := by
        exact shifted_inverse_sqrt_interval_log_bound
      obtain ⟨K,hK,hlog⟩ := hlog
      obtain ⟨J,hJ,hkernel⟩ := hkernel
      have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
      let Q : ℝ := 6*K/Real.log 2+2*J
      have hQ : 0 < Q := by dsimp [Q]; positivity
      refine ⟨Q,hQ,?_⟩
      intro r a δ hr ha hδ hδ1
      let L : ℝ → ℝ := fun t => Real.log (2+r*|t|⁻¹)
      let D : ℝ → ℝ := fun t => Real.sqrt ((r*δ)^2+(a+t)^2)
      have hLn (t : ℝ) : 0 ≤ L t := Real.log_nonneg (by
        have h : 0 ≤ r*|t|⁻¹ := mul_nonneg hr.le (inv_nonneg.mpr (abs_nonneg t))
        linarith)
      have hDp (t : ℝ) : 0 < D t := by dsimp [D]; positivity
      have hDs (t : ℝ) : (D t)^2 = (r*δ)^2+(a+t)^2 := Real.sq_sqrt (by positivity)
      have hmajor (t : ℝ) (ht : t ∈ Set.Ioo (-r/2) (r/2)) :
          (a^2+(a+t)^2+(r*δ)^2)/D t*L t ≤ 6*r*L t+2*r^2*(D t)⁻¹ := by
        have htabs : |t| ≤ r/2 := (abs_le).mpr ⟨by linarith [ht.1],ht.2.le⟩
        have htsq : t^2 ≤ r^2/4 := by
          have hs := (sq_le_sq₀ (abs_nonneg t) (show 0 ≤ r/2 by positivity)).mpr htabs
          nlinarith [sq_abs t]
        have hua : |a+t| ≤ 3*r/2 := (abs_add_le a t).trans (by linarith)
        have husq : (a+t)^2 ≤ 9*r^2/4 := by
          have hs := (sq_le_sq₀ (abs_nonneg (a+t)) (show 0 ≤ 3*r/2 by positivity)).mpr hua
          nlinarith [sq_abs (a+t)]
        have hb : 0 ≤ r*δ := by positivity
        have hbu : r*δ ≤ r/2 := by nlinarith
        have hbsq : (r*δ)^2 ≤ r^2/4 := by nlinarith [sq_nonneg (r/2-r*δ)]
        have hDu : D t ≤ 2*r := by nlinarith [hDs t,(hDp t).le]
        have htl : t^2*L t ≤ r^2 := by
          by_cases hz : t = 0
          · simp [hz]; positivity
          · have htpos : 0 < |t| := abs_pos.mpr hz
            have hl := Real.log_le_self (show 0 ≤ 2+r*|t|⁻¹ by positivity)
            have he : t^2*(2+r*|t|⁻¹) = 2*t^2+r*|t| := by
              have hs : t^2 = |t|^2 := (sq_abs t).symm
              rw [hs]; field_simp
            have hh := mul_le_mul_of_nonneg_left hl (sq_nonneg t)
            change t^2*L t ≤ r^2
            change t^2*Real.log (2+r*|t|⁻¹) ≤ r^2
            rw [he] at hh
            nlinarith [mul_le_mul_of_nonneg_left htabs hr.le]
        have hn : a^2+(a+t)^2+(r*δ)^2 ≤ 3*(D t)^2+2*t^2 := by
          nlinarith [hDs t,sq_nonneg (a+2*t)]
        have hdiv : (a^2+(a+t)^2+(r*δ)^2)/D t ≤ 3*D t+2*t^2/D t := by
          apply (div_le_iff₀ (hDp t)).mpr
          rw [add_mul,div_mul_cancel₀ _ (hDp t).ne']
          nlinarith
        calc
          _ ≤ (3*D t+2*t^2/D t)*L t := mul_le_mul_of_nonneg_right hdiv (hLn t)
          _ = 3*D t*L t+2*(t^2*L t)*(D t)⁻¹ := by ring
          _ ≤ 6*r*L t+2*r^2*(D t)⁻¹ := by
            nlinarith [mul_le_mul_of_nonneg_right hDu (hLn t),
              mul_le_mul_of_nonneg_right htl (inv_nonneg.mpr (hDp t).le)]
      have hmL : Measurable (fun t : ℝ => nn (L t)) := by dsimp [nn,L]; fun_prop
      have hmD : Measurable (fun t : ℝ => nn ((D t)⁻¹)) := by dsimp [nn,D]; fun_prop
      have he : (∫⁻ t : ℝ in Set.Ioo (-r/2) (r/2),
          nn ((a^2+(a+t)^2+(r*δ)^2)/D t*L t)) ≤
          nn (6*r)*(∫⁻ t : ℝ in Set.Ioo (-r/2) (r/2), nn (L t))+
            nn (2*r^2)*(∫⁻ t : ℝ in Set.Ioo (-r/2) (r/2), nn ((D t)⁻¹)) := by
        calc
          _ ≤ ∫⁻ t : ℝ in Set.Ioo (-r/2) (r/2),
              (nn (6*r)*nn (L t)+nn (2*r^2)*nn ((D t)⁻¹)) := by
            apply lintegral_mono_ae
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            have hn := ENNReal.ofReal_le_ofReal (hmajor t ht)
            change ENNReal.ofReal ((a^2+(a+t)^2+(r*δ)^2)/D t*L t) ≤
              ENNReal.ofReal (6*r)*ENNReal.ofReal (L t)+ENNReal.ofReal (2*r^2)*ENNReal.ofReal ((D t)⁻¹)
            rw [← ENNReal.ofReal_mul (show 0 ≤ 6*r by positivity),
              ← ENNReal.ofReal_mul (show 0 ≤ 2*r^2 by positivity),
              ← ENNReal.ofReal_add (show 0 ≤ 6*r*L t from mul_nonneg (by positivity) (hLn t))
                (show 0 ≤ 2*r^2*(D t)⁻¹ by positivity)]
            exact hn
          _ = _ := by
            have hm : Measurable (fun t : ℝ => nn (6*r)*nn (L t)) := measurable_const.mul hmL
            rw [lintegral_add_left hm,lintegral_const_mul _ hmL,lintegral_const_mul _ hmD]
      have hloglower : Real.log 2 ≤ Real.log (2/δ) := by
        apply Real.log_le_log (by norm_num)
        apply (le_div_iff₀ hδ).mpr
        linarith
      have hreal : (6*r)*(K*r)+(2*r^2)*(J*Real.log (2/δ)) ≤ Q*r^2*Real.log (2/δ) := by
        have hb : 6*K ≤ (6*K/Real.log 2)*Real.log (2/δ) := by
          have hmul := mul_le_mul_of_nonneg_left hloglower (show 0 ≤ 6*K/Real.log 2 by positivity)
          rw [div_mul_cancel₀ _ htwo.ne'] at hmul
          exact hmul
        have hh := mul_le_mul_of_nonneg_right hb (sq_nonneg r)
        dsimp [Q]
        nlinarith
      exact he.trans ((add_le_add
        (mul_le_mul_of_nonneg_left (hlog r hr) (by positivity))
        (mul_le_mul_of_nonneg_left (hkernel r a δ hr ha hδ hδ1) (by positivity))).trans (by
          change ENNReal.ofReal (6*r)*ENNReal.ofReal (K*r)+
            ENNReal.ofReal (2*r^2)*ENNReal.ofReal (J*Real.log (2/δ)) ≤ ENNReal.ofReal (Q*r^2*Real.log (2/δ))
          rw [← ENNReal.ofReal_mul (show 0 ≤ 6*r by positivity),
            ← ENNReal.ofReal_mul (show 0 ≤ 2*r^2 by positivity),
            ← ENNReal.ofReal_add (show 0 ≤ (6*r)*(K*r) by positivity) (show 0 ≤ (2*r^2)*(J*Real.log (2/δ)) by have hl : 0 ≤ Real.log (2/δ) := le_trans htwo.le hloglower; positivity)]
          exact ENNReal.ofReal_le_ofReal hreal))

  have lemma_3_4_near_weighted_rows : ∃ C : ℝ, 0 < C ∧ ∀ (ω : E) (δ : ℝ),
        ‖ω‖ = 1 → 0 < δ → δ ≤ 1/2 → ∀ x : E, x ≠ 0 →
        (∫⁻ y : E in Metric.ball x (‖x‖/2), A ω x y * nn ((‖y‖*d δ ω y)⁻¹)) ≤
          nn (C*Real.log (2/δ)/‖x‖^2) ∧
        (∫⁻ y : E in Metric.ball x (‖x‖/2), nn (α ω x^2+α ω y^2+δ^2)*A₀ x y * nn ((‖y‖*d δ ω y)⁻¹)) ≤
          nn (C*Real.log (2/δ)/‖x‖^2) := by
    have hseg (x y : E) (hne : ‖x-y‖ < ‖x‖/2) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
        ‖x‖/2 ≤ ‖segment x y t‖ := by
      have hid : segment x y t-x = t • (y-x) := by unfold segment; module
      have hd : ‖segment x y t-x‖ ≤ ‖x-y‖ := by
        rw [hid,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,norm_sub_rev]
        nlinarith [ht.2,norm_nonneg (x-y)]
      have hb := norm_le_norm_sub_add x (segment x y t)
      rw [norm_sub_rev x (segment x y t)] at hb
      linarith
    have hdotseg (ω x y : E) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
        |dot ω (segment x y t)|^2 ≤ (dot ω x)^2+(dot ω y)^2 := by
      have he : dot ω (segment x y t) = (1-t)*dot ω x+t*dot ω y := by
        simp [dot,segment,inner_add_right,inner_smul_right]
      rw [he,sq_abs]
      have h1 : 0 ≤ 1-t := by linarith [ht.2]
      have hv := mul_nonneg (mul_nonneg ht.1 h1) (sq_nonneg (dot ω x-dot ω y))
      have hc : ((1-t)*dot ω x+t*dot ω y)^2 ≤ (1-t)*(dot ω x)^2+t*(dot ω y)^2 := by nlinarith [hv]
      nlinarith [mul_nonneg ht.1 (sq_nonneg (dot ω x)),mul_nonneg h1 (sq_nonneg (dot ω y))]
    have hAnear (ω x y : E) (hx : x ≠ 0) (hne : ‖x-y‖ < ‖x‖/2) :
        A ω x y ≤ nn ((‖x-y‖^2)⁻¹) * nn (16*((dot ω x)^2+(dot ω y)^2)/‖x‖^4) := by
      have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
      unfold A
      apply mul_le_mul_right
      calc
        _ ≤ ∫⁻ t in Set.Icc (0:ℝ) 1, nn (16*((dot ω x)^2+(dot ω y)^2)/‖x‖^4) := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          apply ENNReal.ofReal_le_ofReal
          have hs := hseg x y hne t ht
          have hsp : 0 < ‖segment x y t‖ := by linarith
          have hs4 : (‖x‖/2)^4 ≤ ‖segment x y t‖^4 := by gcongr
          have hi := (inv_le_inv₀ (pow_pos hsp 4) (pow_pos (by linarith : 0 < ‖x‖/2) 4)).2 hs4
          calc
            _ ≤ ((dot ω x)^2+(dot ω y)^2) * (‖segment x y t‖^4)⁻¹ := by
              rw [div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_right (hdotseg ω x y t ht) (by positivity)
            _ ≤ ((dot ω x)^2+(dot ω y)^2) * ((‖x‖/2)^4)⁻¹ :=
              mul_le_mul_of_nonneg_left hi (by positivity)
            _ = _ := by field_simp; ring
        _ = _ := by simp [nn]
    have hA0near (x y : E) (hx : x ≠ 0) (hne : ‖x-y‖ < ‖x‖/2) :
        A₀ x y ≤ nn ((‖x-y‖^2)⁻¹) * nn (4/‖x‖^2) := by
      have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
      unfold A₀
      apply mul_le_mul_right
      calc
        _ ≤ ∫⁻ t in Set.Icc (0:ℝ) 1, nn (4/‖x‖^2) := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          apply ENNReal.ofReal_le_ofReal
          have hs := hseg x y hne t ht
          have hsp : 0 < ‖segment x y t‖ := by linarith
          have hs2 : (‖x‖/2)^2 ≤ ‖segment x y t‖^2 := by gcongr
          have hi := (inv_le_inv₀ (sq_pos_of_pos hsp) (sq_pos_of_pos (by linarith : 0 < ‖x‖/2))).2 hs2
          exact hi.trans_eq (by field_simp; ring)
        _ = _ := by simp [nn]
    have hweight (ω : E) (δ : ℝ) (hδ : 0 < δ) (x y : E) (hx : x ≠ 0)
        (hne : ‖x-y‖ < ‖x‖/2) :
        nn ((‖y‖*d δ ω y)⁻¹) ≤ nn (2/Real.sqrt ((‖x‖*δ)^2+(dot ω y)^2)) := by
      have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hy : ‖x‖/2 ≤ ‖y‖ := by have hb := norm_le_norm_sub_add x y; linarith
      have hyp : 0 < ‖y‖ := by linarith
      have hdn : 0 ≤ d δ ω y := Real.sqrt_nonneg _
      have hd2 : (d δ ω y)^2=δ^2+(|dot ω y|/‖y‖)^2 := Real.sq_sqrt (by positivity)
      have hD2 : (‖y‖*d δ ω y)^2=(‖y‖*δ)^2+(dot ω y)^2 := by
        rw [mul_pow,hd2,mul_add,div_pow,sq_abs]
        field_simp [hyp.ne']
      have hsn : 0 ≤ Real.sqrt ((‖x‖*δ)^2+(dot ω y)^2) := Real.sqrt_nonneg _
      have hs2 : (Real.sqrt ((‖x‖*δ)^2+(dot ω y)^2))^2=(‖x‖*δ)^2+(dot ω y)^2 := Real.sq_sqrt (by positivity)
      have hsp : 0 < Real.sqrt ((‖x‖*δ)^2+(dot ω y)^2) := Real.sqrt_pos.mpr (by positivity)
      have hlow : Real.sqrt ((‖x‖*δ)^2+(dot ω y)^2)/2 ≤ ‖y‖*d δ ω y := by
        have hb : ‖x‖*δ ≤ 2*(‖y‖*δ) := by nlinarith [mul_le_mul_of_nonneg_right hy hδ.le]
        have hh : (‖x‖*δ)^2 ≤ 4*(‖y‖*δ)^2 := by
          have hz := mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 2*(‖y‖*δ)+‖x‖*δ by positivity)
          nlinarith [hz]
        nlinarith [sq_nonneg (dot ω y),mul_nonneg (norm_nonneg y) hdn]
      apply ENNReal.ofReal_le_ofReal
      have hp : 0 < ‖y‖*d δ ω y := lt_of_lt_of_le (by linarith : 0 < Real.sqrt ((‖x‖*δ)^2+(dot ω y)^2)/2) hlow
      exact ((inv_le_inv₀ hp (by linarith)).2 hlow).trans_eq (by field_simp)
    have hfactor (ω x y : E) (δ : ℝ) (hx : x ≠ 0) (hne : ‖x-y‖ < ‖x‖/2) :
        α ω x^2+α ω y^2+δ^2 ≤ 4*((dot ω x)^2+(dot ω y)^2+(‖x‖*δ)^2)/‖x‖^2 := by
      have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hy : ‖x‖/2 ≤ ‖y‖ := by have hb := norm_le_norm_sub_add x y; linarith
      have hyp : 0 < ‖y‖ := by linarith
      have hs : ‖x‖^2 ≤ 4*‖y‖^2 := by nlinarith
      have hb : (dot ω y)^2/‖y‖^2 ≤ 4*(dot ω y)^2/‖x‖^2 := by
        apply (div_le_div_iff₀ (sq_pos_of_pos hyp) (sq_pos_of_pos hr)).mpr
        nlinarith [mul_nonneg (sq_nonneg (dot ω y)) (sub_nonneg.mpr hs)]
      simp only [α,div_pow,sq_abs]
      calc
        _ ≤ (dot ω x)^2/‖x‖^2+4*(dot ω y)^2/‖x‖^2+δ^2 := by linarith
        _ ≤ _ := by
          apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
          field_simp
          nlinarith [sq_nonneg (dot ω x),sq_nonneg (‖x‖*δ)]
    have hnn (a b : ℝ) (ha : 0 ≤ a) : nn a * nn b = nn (a*b) :=
      (ENNReal.ofReal_mul ha).symm
    have hpoint (ω : E) (δ : ℝ) (hδ : 0<δ) (x y : E) (hx : x ≠ 0)
        (hne : ‖x-y‖ < ‖x‖/2) :
        A ω x y * nn ((‖y‖*d δ ω y)⁻¹) ≤
          nn ((‖x-y‖^2)⁻¹)*nn (32/‖x‖^4)*
            nn (((dot ω x)^2+(dot ω y)^2+(‖x‖*δ)^2)/Real.sqrt ((‖x‖*δ)^2+(dot ω y)^2)) ∧
        nn (α ω x^2+α ω y^2+δ^2)*A₀ x y*nn ((‖y‖*d δ ω y)⁻¹) ≤
          nn ((‖x-y‖^2)⁻¹)*nn (32/‖x‖^4)*
            nn (((dot ω x)^2+(dot ω y)^2+(‖x‖*δ)^2)/Real.sqrt ((‖x‖*δ)^2+(dot ω y)^2)) := by
      have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let B : ℝ := (dot ω x)^2+(dot ω y)^2+(‖x‖*δ)^2
      let T : ℝ := Real.sqrt ((‖x‖*δ)^2+(dot ω y)^2)
      have hT : 0 < T := Real.sqrt_pos.mpr (by positivity)
      have hB : 0 ≤ B := by dsimp [B]; positivity
      have htop : nn ((‖x-y‖^2)⁻¹)*nn (32/‖x‖^4)*nn (B/T) =
          nn ((‖x-y‖^2)⁻¹)*nn ((32/‖x‖^4)*(B/T)) := by
        rw [mul_assoc,hnn _ _ (by positivity)]
      change _ ≤ nn ((‖x-y‖^2)⁻¹)*nn (32/‖x‖^4)*nn (B/T) ∧
        _ ≤ nn ((‖x-y‖^2)⁻¹)*nn (32/‖x‖^4)*nn (B/T)
      rw [htop]
      constructor
      · calc
          _ ≤ (nn ((‖x-y‖^2)⁻¹)*nn (16*((dot ω x)^2+(dot ω y)^2)/‖x‖^4))*nn (2/T) :=
            mul_le_mul' (hAnear ω x y hx hne) (hweight ω δ hδ x y hx hne)
          _ = nn ((‖x-y‖^2)⁻¹)*nn ((16*((dot ω x)^2+(dot ω y)^2)/‖x‖^4)*(2/T)) := by
            rw [mul_assoc,hnn _ _ (by positivity)]
          _ ≤ _ := by
            apply mul_le_mul_right
            apply ENNReal.ofReal_le_ofReal
            dsimp [B]
            field_simp
            nlinarith [sq_nonneg (‖x‖*δ)]
      · calc
          _ ≤ nn (α ω x^2+α ω y^2+δ^2)*(nn ((‖x-y‖^2)⁻¹)*nn (4/‖x‖^2))*nn (2/T) :=
            mul_le_mul' (mul_le_mul_right (hA0near x y hx hne) _) (hweight ω δ hδ x y hx hne)
          _ = nn ((‖x-y‖^2)⁻¹)*(nn (α ω x^2+α ω y^2+δ^2)*nn (4/‖x‖^2)*nn (2/T)) := by ac_rfl
          _ = nn ((‖x-y‖^2)⁻¹)*nn ((α ω x^2+α ω y^2+δ^2)*(4/‖x‖^2)*(2/T)) := by
            rw [hnn _ _ (by positivity),hnn _ _ (by positivity)]
          _ ≤ _ := by
            apply mul_le_mul_right
            apply ENNReal.ofReal_le_ofReal
            calc
              _ ≤ (4*B/‖x‖^2)*(4/‖x‖^2)*(2/T) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hfactor ω x y δ hx hne) (by positivity)) (by positivity)
              _ = _ := by field_simp; ring
    have hprojection : ∃ P : ℝ, 0 < P ∧ ∀ (ω x : E) (r : ℝ) (F : ℝ → ℝ),
        ‖ω‖=1 → 0<r → Measurable F → (∀ t,0≤F t) →
        (∫⁻ y : E in Metric.ball x (r/2), nn ((‖x-y‖^2)⁻¹)*nn (F (dot ω (y-x)))) ≤
          nn P * (∫⁻ t : ℝ in Set.Ioo (-r/2) (r/2), nn (F t*Real.log (2+r*|t|⁻¹))) := by
      exact inverse_square_ball_projection_log_bound
    have hscalar : ∃ Q : ℝ, 0<Q ∧ ∀ (r a δ : ℝ), 0<r → |a|≤r → 0<δ → δ≤1/2 →
        (∫⁻ t : ℝ in Set.Ioo (-r/2) (r/2),
          nn ((a^2+(a+t)^2+(r*δ)^2)/Real.sqrt ((r*δ)^2+(a+t)^2)*Real.log (2+r*|t|⁻¹))) ≤
          nn (Q*r^2*Real.log (2/δ)) := by
      exact shifted_sqrt_log_interval_bound
    obtain ⟨P,hP,hproj⟩ := hprojection
    obtain ⟨Q,hQ,hsc⟩ := hscalar
    refine ⟨32*P*Q,mul_pos (mul_pos (by norm_num) hP) hQ,?_⟩
    intro ω δ hω hδ hδu x hx
    let r : ℝ := ‖x‖
    let a : ℝ := dot ω x
    let F : ℝ → ℝ := fun t => (a^2+(a+t)^2+(r*δ)^2)/Real.sqrt ((r*δ)^2+(a+t)^2)
    let G : E → ℝ≥0∞ := fun y => nn ((‖x-y‖^2)⁻¹)*nn (F (dot ω (y-x)))
    have hr : 0<r := norm_pos_iff.mpr hx
    have ha : |a|≤r := by
      simpa only [a,r,dot,hω,one_mul] using abs_real_inner_le_norm ω x
    have hFm : Measurable F := by dsimp [F]; fun_prop
    have hFn : ∀ t,0≤F t := by intro t; dsimp [F]; positivity
    have hmajor : (∫⁻ y : E in Metric.ball x (r/2), G y) ≤ nn P*nn (Q*r^2*Real.log (2/δ)) :=
      (hproj ω x r F hω hr hFm hFn).trans (mul_le_mul_right (hsc r a δ hr ha hδ hδu) _)
    have hdot (y : E) : a+dot ω (y-x)=dot ω y := by
      dsimp [a,dot]
      rw [inner_sub_right]
      ring
    have hbound1 : (∫⁻ y : E in Metric.ball x (r/2), A ω x y*nn ((‖y‖*d δ ω y)⁻¹)) ≤
        nn (32/r^4)*(∫⁻ y : E in Metric.ball x (r/2),G y) := by
      calc
        _ ≤ ∫⁻ y : E in Metric.ball x (r/2), nn (32/r^4)*G y := by
          apply setLIntegral_mono' measurableSet_ball
          intro y hy
          have hy' : ‖x-y‖ < ‖x‖/2 := by simpa only [Metric.mem_ball,dist_eq_norm,norm_sub_rev,r] using hy
          have hp := (hpoint ω δ hδ x y hx hy').1
          simpa only [G,F,hdot,r,mul_assoc,mul_left_comm] using hp
        _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have hbound2 : (∫⁻ y : E in Metric.ball x (r/2), nn (α ω x^2+α ω y^2+δ^2)*A₀ x y*nn ((‖y‖*d δ ω y)⁻¹)) ≤
        nn (32/r^4)*(∫⁻ y : E in Metric.ball x (r/2),G y) := by
      calc
        _ ≤ ∫⁻ y : E in Metric.ball x (r/2), nn (32/r^4)*G y := by
          apply setLIntegral_mono' measurableSet_ball
          intro y hy
          have hy' : ‖x-y‖ < ‖x‖/2 := by simpa only [Metric.mem_ball,dist_eq_norm,norm_sub_rev,r] using hy
          have hp := (hpoint ω δ hδ x y hx hy').2
          simpa only [G,F,hdot,r,mul_assoc,mul_left_comm] using hp
        _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have hl : 0<Real.log (2/δ) := Real.log_pos ((lt_div_iff₀ hδ).mpr (by linarith))
    have hfinish : nn (32/r^4)*(∫⁻ y : E in Metric.ball x (r/2),G y) ≤
        nn ((32*P*Q)*Real.log (2/δ)/r^2) := by
      calc
        _ ≤ nn (32/r^4)*(nn P*nn (Q*r^2*Real.log (2/δ))) := mul_le_mul_right hmajor _
        _ = nn ((32/r^4)*(P*(Q*r^2*Real.log (2/δ)))) := by
          rw [hnn _ _ hP.le,hnn _ _ (by positivity)]
        _ = _ := by congr 1; field_simp
    exact ⟨hbound1.trans hfinish,hbound2.trans hfinish⟩

  have P04_far_segment_line_majorants : ∃ C : ℝ, 0 < C ∧ ∀ (ω x u : E) (R : ℝ),
    ‖ω‖ = 1 → ‖x‖ = 1 → ‖u‖ = 1 → 0 < R →
    1/2 ≤ ‖x - R • u‖ →
    let s := ‖x - dot x u • u‖
    0 < s →
    A ω x (R • u) ≤
      nn (C / (‖x - R • u‖ ^ 2 * R * s) *
        min 1 ((α ω x ^ 2 + dot ω u ^ 2) / s ^ 2)) ∧
    A₀ x (R • u) ≤ nn (C / (‖x - R • u‖ ^ 2 * R * s)) := by
    have hscalar (h r a : ℝ) (hh : 0 < h) (hr : 0 < r) :
        (∫⁻ θ in Set.Icc (0 : ℝ) 1, nn ((h^2+r^2*(θ-a)^2)⁻¹)) ≤
          nn (Real.pi / (r*h)) := by
      let g (t : ℝ) := (h^2+r^2*(t-a)^2)⁻¹
      have hp (t : ℝ) : 0 < h^2+r^2*(t-a)^2 := by positivity
      have hc : Continuous g := by
        exact (continuous_const.add (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))).inv₀ (fun t => (hp t).ne')
      have hd (t : ℝ) : HasDerivAt (fun t : ℝ => (r*h)⁻¹ * Real.arctan (r*(t-a)/h)) (g t) t := by
        have hv := ((((hasDerivAt_id t).sub_const a).const_mul r).div_const h).arctan
        convert hv.const_mul ((r*h)⁻¹) using 1 <;> first | rfl | (dsimp [g]; field_simp [hh.ne', hr.ne'])
      have hi : (∫ t in (0:ℝ)..1, g t) =
          (r*h)⁻¹ * (Real.arctan (r*(1-a)/h) - Real.arctan (r*(0-a)/h)) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]
        ring
      have hb : (∫ t in (0:ℝ)..1, g t) ≤ Real.pi/(r*h) := by
        rw [hi]
        have hangle : Real.arctan (r*(1-a)/h) - Real.arctan (r*(0-a)/h) ≤ Real.pi := by
          linarith [Real.arctan_lt_pi_div_two (r*(1-a)/h), Real.neg_pi_div_two_lt_arctan (r*(0-a)/h)]
        calc
          _ ≤ (r*h)⁻¹ * Real.pi := mul_le_mul_of_nonneg_left hangle (by positivity)
          _ = _ := by ring
      rw [show (∫⁻ θ in Set.Icc (0:ℝ) 1, nn ((h^2+r^2*(θ-a)^2)⁻¹)) =
        ENNReal.ofReal (∫ θ in Set.Icc (0:ℝ) 1, g θ) by
          exact (ofReal_integral_eq_lintegral_ofReal hc.continuousOn.integrableOn_Icc
            (ae_of_all _ (fun t => (inv_pos.mpr (hp t)).le))).symm]
      apply ENNReal.ofReal_le_ofReal
      simpa only [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc] using hb
    refine ⟨2 * Real.pi, by positivity, ?_⟩
    intro ω x u R hω hx hu hR hfar
    dsimp only
    intro hs
    let s := ‖x - dot x u • u‖
    let r := ‖x - R • u‖
    let c := dot x u
    have hr : 0 < r := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hfar
    have hs' : 0 < s := hs
    have hs2 : s^2 = 1-c^2 := by
      dsimp [s, c]
      rw [norm_sub_sq_real]
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu, hx,
        dot, real_inner_smul_right]
      ring
    have hr2 : r^2 = 1-2*R*c+R^2 := by
      dsimp [r,c]
      rw [norm_sub_sq_real]
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu, hx,
        dot, real_inner_smul_right]
      ring
    let h := R*s/r
    let a := (1-R*c)/r^2
    have hh : 0 < h := div_pos (mul_pos hR hs') hr
    have hnorm (θ : ℝ) : ‖segment x (R • u) θ‖^2 = h^2+r^2*(θ-a)^2 := by
      have he : ‖segment x (R • u) θ‖^2 = (1-θ)^2 + 2*(1-θ)*θ*R*c+θ^2*R^2 := by
        unfold segment
        rw [norm_add_sq_real]
        simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu, hx,
          real_inner_smul_left, real_inner_smul_right]
        dsimp [c, dot]
        ring
      rw [he]
      dsimp [h,a]
      field_simp
      rw [hs2]
      rw [hr2]
      ring
    have hz (θ : ℝ) : 0 < ‖segment x (R • u) θ‖^2 := by rw [hnorm]; positivity
    have hA0 : A₀ x (R • u) ≤ nn (Real.pi / (r^2*R*s)) := by
      unfold A₀
      have hb := hscalar h r a hh hr
      simp only [← hnorm] at hb
      calc
        _ ≤ nn ((r^2)⁻¹) * nn (Real.pi/(r*h)) := mul_le_mul_right hb _
        _ = _ := by
          unfold nn
          rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (r^2)⁻¹)]
          congr 1
          dsimp [h]
          field_simp
    let v := α ω x ^ 2 + dot ω u ^ 2
    let q := v / s^2
    let k := 2 * min 1 q
    have hv : 0 ≤ v := by dsimp [v]; positivity
    have hq : 0 ≤ q := by dsimp [q]; positivity
    have hk : 0 ≤ k := by dsimp [k]; positivity
    have hnum (θ : ℝ) : |dot ω (segment x (R • u) θ)|^2 ≤ k * ‖segment x (R • u) θ‖^2 := by
      let b := R*θ
      let a := 1-θ
      let z := segment x (R • u) θ
      have he : ‖z‖^2 = a^2+2*a*b*c+b^2 := by
        dsimp [z, segment]
        rw [norm_add_sq_real]
        simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu, hx,
          real_inner_smul_left, real_inner_smul_right]
        dsimp [a,b,c,dot]
        ring
      have hp : s^2*(a^2+b^2) ≤ 2*‖z‖^2 := by
        have hid : 2*‖z‖^2-s^2*(a^2+b^2) = (a+b*c)^2+(b+a*c)^2 := by rw [he,hs2]; ring
        nlinarith [sq_nonneg (a+b*c), sq_nonneg (b+a*c)]
      have hd : dot ω z = a * dot ω x + b * dot ω u := by
        dsimp [z,segment,dot,a,b]
        simp only [inner_add_right,real_inner_smul_right]
        ring
      have hv' : v = (dot ω x)^2+(dot ω u)^2 := by simp [v,α,hx,sq_abs]
      have hcs : (dot ω z)^2 ≤ v*(a^2+b^2) := by
        rw [hd,hv']
        nlinarith [sq_nonneg (a*dot ω u-b*dot ω x)]
      have hquad : (dot ω z)^2 ≤ 2*q*‖z‖^2 := by
        have h1 := mul_le_mul_of_nonneg_right hcs (sq_nonneg s)
        have h2 := mul_le_mul_of_nonneg_left hp hv
        calc
          _ ≤ 2*v*‖z‖^2/s^2 := (le_div_iff₀ (sq_pos_of_pos hs')).2 (by nlinarith only [h1,h2])
          _ = _ := by dsimp [q]; ring
      have hunit : (dot ω z)^2 ≤ ‖z‖^2 := by
        have ht : |dot ω z| ≤ ‖z‖ := by simpa [dot,hω] using abs_real_inner_le_norm ω z
        nlinarith [sq_abs (dot ω z), abs_nonneg (dot ω z), norm_nonneg z]
      change |dot ω z|^2 ≤ k*‖z‖^2
      rw [sq_abs]
      by_cases hhq : 1 ≤ q
      · dsimp [k]; rw [min_eq_left hhq]
        nlinarith [sq_nonneg ‖z‖]
      · dsimp [k]; rw [min_eq_right (le_of_not_ge hhq)]
        exact hquad
    have hAless : A ω x (R • u) ≤ nn k * A₀ x (R • u) := by
      have hint : (∫⁻ θ in Set.Icc (0:ℝ) 1,
          nn (|dot ω (segment x (R • u) θ)|^2 / ‖segment x (R • u) θ‖^4)) ≤
          nn k * ∫⁻ θ in Set.Icc (0:ℝ) 1, nn ((‖segment x (R • u) θ‖^2)⁻¹) := by
        rw [← lintegral_const_mul _ (by unfold nn segment; fun_prop)]
        apply lintegral_mono
        intro θ
        unfold nn
        dsimp only
        rw [← ENNReal.ofReal_mul hk]
        apply ENNReal.ofReal_le_ofReal
        have hn : ‖segment x (R • u) θ‖ ≠ 0 := by nlinarith [hz θ]
        calc
          _ ≤ (k*‖segment x (R • u) θ‖^2) / ‖segment x (R • u) θ‖^4 :=
            div_le_div_of_nonneg_right (hnum θ) (by positivity)
          _ = _ := by field_simp
      unfold A A₀
      exact (mul_le_mul_right hint _).trans_eq (by ring)
    constructor
    · calc
        _ ≤ nn k * nn (Real.pi/(r^2*R*s)) := hAless.trans (by gcongr)
        _ = _ := by
          unfold nn
          rw [← ENNReal.ofReal_mul hk]
          congr 1
          dsimp [k,q,v,r,s]
          ring
    · exact hA0.trans (ENNReal.ofReal_le_ofReal (by
        have hp : 0 ≤ Real.pi/(r^2*R*s) := by positivity
        change Real.pi/(r^2*R*s) ≤ (2*Real.pi)/(r^2*R*s)
        calc
          _ ≤ 2 * (Real.pi/(r^2*R*s)) := by linarith
          _ = _ := by ring))

  have P04_far_radial_integral : ∃ C : ℝ, 0 < C ∧ ∀ (x u : E), ‖x‖ = 1 → ‖u‖ = 1 →
    (∫⁻ R : ℝ in Set.Ioi 0,
      if 1/2 ≤ ‖x - R • u‖ then nn ((‖x - R • u‖ ^ 2)⁻¹) else 0) ≤ nn C := by
    let f : ℝ → ℝ := fun R => 25*(1+R^2)⁻¹
    have hfi : Integrable f := integrable_inv_one_add_sq.const_mul 25
    have hfn (R : ℝ) : 0 ≤ f R := by dsimp [f]; positivity
    let C : ℝ := (∫ R : ℝ, f R)+1
    have hC : 0 < C := by
      have hi : 0 ≤ ∫ R : ℝ, f R := integral_nonneg hfn
      dsimp [C]; linarith
    refine ⟨C,hC,?_⟩
    intro x u hx hu
    have hbound (R : ℝ) (hR : 0 < R) :
        (if 1/2 ≤ ‖x-R • u‖ then nn ((‖x-R • u‖^2)⁻¹) else 0) ≤ nn (f R) := by
      by_cases hr : 1/2 ≤ ‖x-R • u‖
      · rw [if_pos hr]
        have htri : R ≤ ‖x-R • u‖+1 := by
          calc
            R = ‖R • u‖ := by simp [norm_smul,Real.norm_eq_abs,abs_of_pos hR,hu]
            _ = ‖(R • u-x)+x‖ := by congr 1; abel
            _ ≤ ‖R • u-x‖+‖x‖ := norm_add_le _ _
            _ = ‖x-R • u‖+1 := by rw [norm_sub_rev,hx]
        have hgeom : 1+R ≤ 5*‖x-R • u‖ := by linarith
        have hp : 0 < ‖x-R • u‖^2 := by positivity
        have hden : 1+R^2 ≤ 25*‖x-R • u‖^2 := by
          nlinarith [sq_nonneg (5*‖x-R • u‖-(1+R))]
        apply ENNReal.ofReal_le_ofReal
        change (‖x-R • u‖^2)⁻¹ ≤ 25*(1+R^2)⁻¹
        have hd : 0 < 1+R^2 := by positivity
        have he : (1:ℝ)/(‖x-R • u‖^2) ≤ 25/(1+R^2) :=
          (div_le_div_iff₀ hp hd).mpr (by nlinarith)
        simpa only [one_div,div_eq_mul_inv,one_mul] using he
      · rw [if_neg hr]; exact bot_le
    calc
      _ ≤ ∫⁻ R : ℝ in Set.Ioi 0, nn (f R) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with R hR
        exact hbound R hR
      _ ≤ ∫⁻ R : ℝ, nn (f R) := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = nn (∫ R : ℝ, f R) := (ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hfn)).symm
      _ ≤ nn C := ENNReal.ofReal_le_ofReal (by dsimp [C]; linarith)

  have hpolar (F : E → ℝ≥0∞) (hF : Measurable F) :
      (∫⁻ y : E, F y) = ∫⁻ u : Metric.sphere (0:E) 1,
        (∫⁻ R : ℝ in Set.Ioi 0, nn (R^2) * F (R • (u:E)))
          ∂(volume : Measure E).toSphere := by
    let e := homeomorphUnitSphereProd E
    have hm := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
    have he : (∫⁻ y : ({0}ᶜ : Set E), F (y:E) ∂(volume : Measure E).comap Subtype.val) =
        ∫⁻ q : Metric.sphere (0:E) 1 × Set.Ioi (0:ℝ), F ((e.symm q : ({0}ᶜ : Set E)):E)
          ∂(volume : Measure E).toSphere.prod (Measure.volumeIoiPow 2) := by
      simpa [e] using hm.lintegral_comp_emb e.measurableEmbedding
        (fun q => F ((e.symm q : ({0}ᶜ : Set E)):E))
    calc
      _ = ∫⁻ y : ({0}ᶜ : Set E), F (y:E) ∂(volume : Measure E).comap Subtype.val := by
        rw [lintegral_subtype_comap (measurableSet_singleton _).compl]
        rw [Measure.restrict_eq_self_of_ae_mem (by simpa using (volume : Measure E).ae_ne (0:E))]
      _ = ∫⁻ q : Metric.sphere (0:E) 1 × Set.Ioi (0:ℝ), F ((e.symm q : ({0}ᶜ : Set E)):E)
          ∂(volume : Measure E).toSphere.prod (Measure.volumeIoiPow 2) := he
      _ = _ := by
        rw [lintegral_prod _ (show AEMeasurable (fun q : Metric.sphere (0:E) 1 × Set.Ioi (0:ℝ) => F ((e.symm q : ({0}ᶜ : Set E)):E))
          ((volume : Measure E).toSphere.prod (Measure.volumeIoiPow 2)) from
          ((hF.comp measurable_subtype_coe).comp e.symm.measurable).aemeasurable)]
        apply lintegral_congr
        intro u
        simp only [e,homeomorphUnitSphereProd_symm_apply_coe]
        rw [Measure.volumeIoiPow,lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
          (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
        exact lintegral_subtype_comap measurableSet_Ioi (fun R => nn (R^2)*F (R • (u:E)))
  have hscale_int (F : E → ℝ≥0∞) (c : ℝ) (hc : 0 < c) :
      (∫⁻ y : E, F y) = nn (c^3) * ∫⁻ y : E, F (c • y) := by
    have hm := lintegral_map_equiv F (MeasurableEquiv.smul₀ c hc.ne') (μ := (volume : Measure E))
    change (∫⁻ y : E, F y ∂Measure.map (fun y : E => c • y) volume) = _ at hm
    rw [Measure.map_addHaar_smul volume hc.ne',lintegral_smul_measure] at hm
    have hh : c^3 * |(c^3)⁻¹| = 1 := by
      rw [abs_of_pos (inv_pos.2 (pow_pos hc 3)),mul_inv_cancel₀ (pow_ne_zero 3 hc.ne')]
    calc
      _ = nn (c^3) * (nn (|(c^3)⁻¹|) * ∫⁻ y : E, F y) := by
        rw [←mul_assoc,nn,nn,←ENNReal.ofReal_mul (pow_nonneg hc.le 3),hh]
        simp [nn]
      _ = _ := by simpa [nn,E] using congrArg (fun z => nn (c^3)*z) hm
  have hhom_alpha (ω y : E) (c : ℝ) (hc : 0 < c) : α ω (c • y) = α ω y := by
    simp only [α,dot,real_inner_smul_right,abs_mul,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    exact mul_div_mul_left _ _ hc.ne'
  have hhom_d (δ : ℝ) (ω y : E) (c : ℝ) (hc : 0 < c) : d δ ω (c • y) = d δ ω y := by
    simp only [d,hhom_alpha ω y c hc]
  have hhom_A (ω x y : E) (c : ℝ) (hc : 0 < c) :
      A ω (c • x) (c • y) = nn ((c^4)⁻¹) * A ω x y ∧
      A₀ (c • x) (c • y) = nn ((c^4)⁻¹) * A₀ x y := by
    have hseg (t : ℝ) : segment (c • x) (c • y) t = c • segment x y t := by
      unfold segment
      module
    have hnorm : ‖c • x-c • y‖^2 = c^2 * ‖x-y‖^2 := by
      rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hc,mul_pow]
    have hi (z : E) : |dot ω (c • z)|^2 / ‖c • z‖^4 = (c^2)⁻¹ * (|dot ω z|^2 / ‖z‖^4) := by
      simp only [dot,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hc,mul_pow]
      by_cases hz : ‖z‖ = 0
      · simp [hz]
      · field_simp
    have hi0 (z : E) : (‖c • z‖^2)⁻¹ = (c^2)⁻¹*(‖z‖^2)⁻¹ := by
      simp [norm_smul,Real.norm_eq_abs,abs_of_pos hc,mul_pow,mul_inv,mul_comm]
    have he : nn ((c^2)⁻¹) * nn ((c^2)⁻¹) = nn ((c^4)⁻¹) := by
      rw [nn,nn,←ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    have hpre : nn ((‖c • x-c • y‖^2)⁻¹) = nn ((c^2)⁻¹)*nn ((‖x-y‖^2)⁻¹) := by
      rw [hnorm]
      simp only [nn,mul_inv]
      rw [ENNReal.ofReal_mul (by positivity)]
    constructor
    · have hint : (∫⁻ t in Set.Icc (0:ℝ) 1, nn (|dot ω (segment (c • x) (c • y) t)|^2/‖segment (c • x) (c • y) t‖^4)) =
          nn ((c^2)⁻¹) * ∫⁻ t in Set.Icc (0:ℝ) 1, nn (|dot ω (segment x y t)|^2/‖segment x y t‖^4) := by
        simp_rw [hseg,hi,nn,ENNReal.ofReal_mul (by positivity : 0 ≤ (c^2)⁻¹)]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      unfold A
      rw [hpre,hint]
      simpa only [mul_assoc,mul_left_comm,mul_comm] using congrArg
        (fun z => z * nn ((‖x-y‖^2)⁻¹) * ∫⁻ t in Set.Icc (0:ℝ) 1, nn (|dot ω (segment x y t)|^2/‖segment x y t‖^4)) he
    · have hint : (∫⁻ t in Set.Icc (0:ℝ) 1, nn ((‖segment (c • x) (c • y) t‖^2)⁻¹)) =
          nn ((c^2)⁻¹) * ∫⁻ t in Set.Icc (0:ℝ) 1, nn ((‖segment x y t‖^2)⁻¹) := by
        simp_rw [hseg,hi0,nn,ENNReal.ofReal_mul (by positivity : 0 ≤ (c^2)⁻¹)]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      unfold A₀
      rw [hpre,hint]
      simpa only [mul_assoc,mul_left_comm,mul_comm] using congrArg
        (fun z => z * nn ((‖x-y‖^2)⁻¹) * ∫⁻ t in Set.Icc (0:ℝ) 1, nn ((‖segment x y t‖^2)⁻¹)) he
  have hscale_rows (ω : E) (δ : ℝ) (K : E → E → ℝ≥0∞)
      (hKh : ∀ (c : ℝ), 0 < c → ∀ x y : E,
        K (c • x) (c • y) = nn ((c^4)⁻¹)*K x y)
      (x : E) (hx : x ≠ 0) :
      (∫⁻ y : E in (Metric.ball x (‖x‖/2))ᶜ, K x y*nn ((‖y‖*d δ ω y)⁻¹)) =
      nn ((‖x‖^2)⁻¹) * ∫⁻ y : E in (Metric.ball (‖x‖⁻¹ • x) (1/2))ᶜ,
        K (‖x‖⁻¹ • x) y*nn ((‖y‖*d δ ω y)⁻¹) := by
    let r : ℝ := ‖x‖
    let z : E := r⁻¹ • x
    have hr : 0 < r := norm_pos_iff.2 hx
    have hxz : x = r • z := by simp [z,smul_smul,hr.ne']
    let Fx : E → ℝ≥0∞ := (Metric.ball x (r/2))ᶜ.indicator
      (fun y => K x y*nn ((‖y‖*d δ ω y)⁻¹))
    let Fz : E → ℝ≥0∞ := (Metric.ball z (1/2))ᶜ.indicator
      (fun y => K z y*nn ((‖y‖*d δ ω y)⁻¹))
    have hweight (y : E) : nn ((‖r • y‖*d δ ω (r • y))⁻¹) =
        nn (r⁻¹) * nn ((‖y‖*d δ ω y)⁻¹) := by
      rw [hhom_d δ ω y r hr,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
      rw [mul_assoc,mul_inv_rev]
      rw [mul_comm _ r⁻¹]
      exact ENNReal.ofReal_mul (by positivity)
    have hc : nn ((r^4)⁻¹)*nn (r⁻¹) = nn ((r^5)⁻¹) := by
      rw [nn,nn,←ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    have hcomp (y : E) : Fx (r • y) = nn ((r^5)⁻¹)*Fz y := by
      have hd : ‖r • y-x‖ = r*‖y-z‖ := by
        rw [hxz,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
      have hmem : (r • y ∈ (Metric.ball x (r/2))ᶜ) ↔ y ∈ (Metric.ball z (1/2))ᶜ := by
        simp only [Set.mem_compl_iff,Metric.mem_ball,dist_eq_norm,hd]
        constructor <;> intro h <;> intro hlt <;> apply h <;> nlinarith
      by_cases hy : y ∈ (Metric.ball z (1/2))ᶜ
      · have hxy := hmem.mpr hy
        simp only [Fx,Fz,Set.indicator_of_mem hxy,Set.indicator_of_mem hy]
        conv_lhs => rw [hxz]
        rw [hKh r hr z y,hweight]
        simpa only [mul_assoc,mul_left_comm,mul_comm] using congrArg
          (fun c => c*K z y*nn ((‖y‖*d δ ω y)⁻¹)) hc
      · have hxy : r • y ∉ (Metric.ball x (r/2))ᶜ := fun h => hy (hmem.mp h)
        simp only [Fx,Fz,Set.indicator_of_notMem hxy,Set.indicator_of_notMem hy]
        simp
    have hi : (∫⁻ y : E, Fx y) = nn ((r^2)⁻¹)*(∫⁻ y : E,Fz y) := by
      rw [hscale_int Fx r hr]
      simp_rw [hcomp]
      rw [lintegral_const_mul' (nn ((r^5)⁻¹)) _ ENNReal.ofReal_ne_top,←mul_assoc]
      congr 1
      rw [nn,nn,←ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hr0 : r ≠ 0 := ne_of_gt hr
      field_simp [hr0]
    simpa only [Fx,Fz,z,r,lintegral_indicator measurableSet_ball.compl] using hi
  have lemma_3_4_far_weighted_rows : ∃ C : ℝ, 0 < C ∧ ∀ (ω : E) (δ : ℝ),
        ‖ω‖ = 1 → 0 < δ → δ ≤ 1/2 → ∀ x : E, x ≠ 0 →
        (∫⁻ y : E in (Metric.ball x (‖x‖/2))ᶜ, A ω x y * nn ((‖y‖*d δ ω y)⁻¹)) ≤
          nn (C*Real.log (2/δ)/‖x‖^2) ∧
        (∫⁻ y : E in (Metric.ball x (‖x‖/2))ᶜ, nn (α ω x^2+α ω y^2+δ^2)*A₀ x y * nn ((‖y‖*d δ ω y)⁻¹)) ≤
          nn (C*Real.log (2/δ)/‖x‖^2) := by
    have hunitrows : ∃ C : ℝ, 0 < C ∧ ∀ (ω x : E) (δ : ℝ),
        ‖ω‖ = 1 → ‖x‖ = 1 → 0 < δ → δ ≤ 1/2 →
        (∫⁻ y : E in (Metric.ball x (1/2))ᶜ,
          A ω x y * nn ((‖y‖*d δ ω y)⁻¹)) ≤ nn (C*Real.log (2/δ)) ∧
        (∫⁻ y : E in (Metric.ball x (1/2))ᶜ,
          nn (α ω x^2+α ω y^2+δ^2)*A₀ x y * nn ((‖y‖*d δ ω y)⁻¹)) ≤
          nn (C*Real.log (2/δ)) := by
      have hweighted_angular_scalar (a s δ : ℝ) (ha : 0 ≤ a) (ha2 : a ≤ 2)
          (hs : 0 < s) (hs1 : s ≤ 1) (hδ : 0 < δ) (b : ℝ) :
          (a+δ^2)/(s*Real.sqrt (δ^2+b^2)) ≤
            2*(min 1 (a/s^2)/(s*Real.sqrt (δ^2+b^2))) + δ/s := by
        have hroot : 0 < Real.sqrt (δ^2+b^2) :=
          Real.sqrt_pos.2 (by nlinarith [sq_nonneg b])
        have hδroot : δ ≤ Real.sqrt (δ^2+b^2) := by
          exact (Real.le_sqrt hδ.le (by positivity)).2 (by nlinarith [sq_nonneg b])
        have ham : a ≤ 2*min 1 (a/s^2) := by
          by_cases h : 1 ≤ a/s^2
          · rw [min_eq_left h]; linarith
          · rw [min_eq_right (le_of_not_ge h)]
            have hsq : 0 < s^2 := sq_pos_of_pos hs
            have hle : a ≤ a/s^2 := (le_div_iff₀ hsq).2
              (by nlinarith [mul_nonneg ha (show 0 ≤ 1-s^2 by nlinarith)])
            linarith [div_nonneg ha hsq.le]
        apply (div_le_iff₀ (mul_pos hs hroot)).2
        have he : (2*(min 1 (a/s^2)/(s*Real.sqrt (δ^2+b^2))) + δ/s) *
            (s*Real.sqrt (δ^2+b^2)) =
            2*min 1 (a/s^2) + δ*Real.sqrt (δ^2+b^2) := by
          field_simp
        rw [he]
        nlinarith
      have hpoles (x : E) (hx : ‖x‖ = 1) :
          ∀ᵐ u : Metric.sphere (0:E) 1 ∂(volume : Measure E).toSphere,
            0 < ‖x-dot x (u:E) • (u:E)‖ := by
        obtain ⟨K,hK,hlat⟩ := P04_sphere_latitude_pushforward
        let f : ℝ → ℝ := ({(1:ℝ),-1}:Set ℝ).indicator (fun _ => 1)
        have hfm : Measurable f := measurable_const.indicator (by measurability)
        have hfn : ∀ t, 0 ≤ f t := fun t => by simp [f,Set.indicator]; split_ifs <;> norm_num
        have hfzero : (∫⁻ t : ℝ in Set.Icc (-1) 1, nn (f t)) = 0 := by
          apply lintegral_eq_zero_of_ae_eq_zero
          filter_upwards [ae_restrict_of_ae ((volume : Measure ℝ).ae_ne 1),
            ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (-1))] with t ht ht'
          simp [f,ht,ht',nn]
        have hz : (∫⁻ u : Metric.sphere (0:E) 1, nn (f (dot x (u:E)))
            ∂(volume : Measure E).toSphere) = 0 := by
          apply le_antisymm _ bot_le
          simpa [hfzero] using hlat x hx f hfm hfn
        have hm : Measurable (fun u : Metric.sphere (0:E) 1 => nn (f (dot x (u:E)))) := by
          exact ENNReal.measurable_ofReal.comp (hfm.comp (by unfold dot; fun_prop))
        have hae := (lintegral_eq_zero_iff' hm.aemeasurable).1 hz
        filter_upwards [hae] with u hu
        have hun : ‖(u:E)‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using u.property
        have hgram : ‖x-dot x (u:E) • (u:E)‖^2 = 1-(dot x (u:E))^2 := by
          rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hx,hun]
          simp only [real_inner_smul_right,dot]
          ring
        have ht : dot x (u:E) ≠ 1 ∧ dot x (u:E) ≠ -1 := by
          constructor <;> intro h <;> simp [f,h,nn] at hu
        have hn : ‖x-dot x (u:E) • (u:E)‖ ≠ 0 := by
          intro hzero
          have hs : (dot x (u:E))^2 = 1 := by nlinarith [hgram]
          rcases eq_or_eq_neg_of_sq_eq_sq (dot x (u:E)) (1:ℝ) (by simpa using hs) with h | h
          · exact ht.1 h
          · exact ht.2 h
        exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
      have hradial_pull (x u : E) (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B)
          (hx : ‖x‖ = 1) (hu : ‖u‖ = 1)
          (hbound : (∫⁻ R : ℝ in Set.Ioi 0,
            if 1/2 ≤ ‖x-R • u‖ then nn ((‖x-R • u‖^2)⁻¹) else 0) ≤ nn C) :
          (∫⁻ R : ℝ in Set.Ioi 0,
            if 1/2 ≤ ‖x-R • u‖ then nn (B*(‖x-R • u‖^2)⁻¹) else 0) ≤ nn (B*C) := by
        have he : (fun R : ℝ =>
            if 1/2 ≤ ‖x-R • u‖ then nn (B*(‖x-R • u‖^2)⁻¹) else 0) =
            (fun R => nn B * (if 1/2 ≤ ‖x-R • u‖ then nn ((‖x-R • u‖^2)⁻¹) else 0)) := by
          funext R
          split_ifs <;> simp [nn,ENNReal.ofReal_mul hB]
        rw [he,lintegral_const_mul' (nn B) _ ENNReal.ofReal_ne_top]
        apply (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq
        exact (ENNReal.ofReal_mul hB).symm
      have hpolar_far (x : E) (K : E → E → ℝ≥0∞)
          (hKm : Measurable (Function.uncurry K)) (ω : E) (δ : ℝ) :
          (∫⁻ y : E in (Metric.ball x (1/2))ᶜ,
            K x y*nn ((‖y‖*d δ ω y)⁻¹)) =
          ∫⁻ u : Metric.sphere (0:E) 1,
            (∫⁻ R : ℝ in Set.Ioi 0, nn (R^2) *
              (if 1/2 ≤ ‖x-R • (u:E)‖ then
                K x (R • (u:E))*nn ((‖R • (u:E)‖*d δ ω (R • (u:E)))⁻¹) else 0))
            ∂(volume : Measure E).toSphere := by
        let F : E → ℝ≥0∞ := (Metric.ball x (1/2))ᶜ.indicator
          (fun y => K x y*nn ((‖y‖*d δ ω y)⁻¹))
        have hF : Measurable F := by
          apply Measurable.indicator _ measurableSet_ball.compl
          exact (hKm.comp (measurable_const.prodMk measurable_id)).mul
            (ENNReal.measurable_ofReal.comp (by fun_prop))
        rw [←lintegral_indicator measurableSet_ball.compl]
        change (∫⁻ y : E, F y) = _
        rw [hpolar F hF]
        apply lintegral_congr
        intro u
        apply lintegral_congr
        intro R
        congr 1
        dsimp only [F]
        have he : (R • (u:E) ∈ (Metric.ball x (1/2))ᶜ) ↔ 1/2 ≤ ‖x-R • (u:E)‖ := by
          simp only [Set.mem_compl_iff,Metric.mem_ball,dist_eq_norm,not_lt]
          rw [norm_sub_rev]
        by_cases hh : 1/2 ≤ ‖x-R • (u:E)‖
        · rw [Set.indicator_of_mem (he.mpr hh),if_pos hh]
        · rw [Set.indicator_of_notMem (fun h => hh (he.mp h)),if_neg hh]
      have hcancel_radial (R s b δ c t a : ℝ) (hR : 0 < R)
          (hs : 0 < s) (hδ : 0 < δ) (hc : 0 ≤ c) (ht : 0 < t) (ha : 0 ≤ a) :
          nn (R^2) * nn (c/(t^2*R*s)*a) *
              nn ((R*Real.sqrt (δ^2+b^2))⁻¹) =
          nn (c*(a/(s*Real.sqrt (δ^2+b^2)))*(t^2)⁻¹) := by
        rw [nn,nn,←ENNReal.ofReal_mul (by positivity),nn,
          ←ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp [hR.ne',hs.ne',ht.ne', (Real.sqrt_pos.2 (show 0 < δ^2+b^2 by positivity)).ne']
        <;> ring
      have hweight_ray (ω u : E) (δ R : ℝ) (hu : ‖u‖ = 1) (hR : 0 < R) :
          nn ((‖R • u‖*d δ ω (R • u))⁻¹) =
            nn ((R*Real.sqrt (δ^2+(dot ω u)^2))⁻¹) := by
        rw [hhom_d δ ω u R hR]
        simp only [norm_smul,Real.norm_eq_abs,abs_of_pos hR,hu,mul_one,d,α,div_one,sq_abs]
      have hA_ray (c : ℝ) (hc : 0 < c) (ω x u : E) (δ R : ℝ)
          (hω : ‖ω‖ = 1) (hx : ‖x‖ = 1) (hu : ‖u‖ = 1)
          (hδ : 0 < δ) (hR : 0 < R) (hs : 0 < ‖x-dot x u • u‖)
          (hline : 1/2 ≤ ‖x-R • u‖ → A ω x (R • u) ≤
            nn (c/(‖x-R • u‖^2*R*‖x-dot x u • u‖)*
              min 1 ((α ω x^2+(dot ω u)^2)/‖x-dot x u • u‖^2))) :
          nn (R^2) * (if 1/2 ≤ ‖x-R • u‖ then
              A ω x (R • u)*nn ((‖R • u‖*d δ ω (R • u))⁻¹) else 0) ≤
            (if 1/2 ≤ ‖x-R • u‖ then
              nn ((c*(min 1 ((α ω x^2+(dot ω u)^2)/‖x-dot x u • u‖^2) /
                (‖x-dot x u • u‖*Real.sqrt (δ^2+(dot ω u)^2)))) * (‖x-R • u‖^2)⁻¹) else 0) := by
        by_cases hf : 1/2 ≤ ‖x-R • u‖
        · rw [if_pos hf,if_pos hf,hweight_ray ω u δ R hu hR]
          have hm : 0 ≤ min 1 ((α ω x^2+(dot ω u)^2)/‖x-dot x u • u‖^2) := by positivity
          have hnorm : 0 < ‖x-R • u‖ := by linarith
          calc
            _ ≤ nn (R^2)*nn (c/(‖x-R • u‖^2*R*‖x-dot x u • u‖)*
                min 1 ((α ω x^2+(dot ω u)^2)/‖x-dot x u • u‖^2)) *
                nn ((R*Real.sqrt (δ^2+(dot ω u)^2))⁻¹) := by
              simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hline hf) (show 0 ≤ nn (R^2) by positivity))
                (show 0 ≤ nn ((R*Real.sqrt (δ^2+(dot ω u)^2))⁻¹) by positivity)
            _ = _ := by
              convert hcancel_radial R _ (dot ω u) δ c ‖x-R • u‖ _ hR hs hδ hc.le hnorm hm using 1 <;> ring
        · rw [if_neg hf,if_neg hf,mul_zero]
      have hA_unit_bound (c Cr Ca : ℝ) (hc : 0 < c) (hCr : 0 < Cr) (hCa : 0 < Ca)
          (ω x : E) (δ : ℝ) (hω : ‖ω‖ = 1) (hx : ‖x‖ = 1) (hδ : 0 < δ)
          (hδmax : δ ≤ 1/2)
          (hline : ∀ u R, ‖u‖ = 1 → 0 < R → 1/2 ≤ ‖x-R • u‖ →
            0 < ‖x-dot x u • u‖ → A ω x (R • u) ≤
              nn (c/(‖x-R • u‖^2*R*‖x-dot x u • u‖)*
                min 1 ((α ω x^2+(dot ω u)^2)/‖x-dot x u • u‖^2)))
          (hradial : ∀ u, ‖u‖ = 1 → (∫⁻ R : ℝ in Set.Ioi 0,
            if 1/2 ≤ ‖x-R • u‖ then nn ((‖x-R • u‖^2)⁻¹) else 0) ≤ nn Cr)
          (hang : (∫⁻ u : Metric.sphere (0:E) 1,
              nn (min 1 ((α ω x^2+(dot ω (u:E))^2)/‖x-dot x (u:E) • (u:E)‖^2) /
                (‖x-dot x (u:E) • (u:E)‖*Real.sqrt (δ^2+(dot ω (u:E))^2)))
                ∂(volume : Measure E).toSphere) ≤ nn (Ca*Real.log (2/δ))) :
          (∫⁻ y : E in (Metric.ball x (1/2))ᶜ,
            A ω x y*nn ((‖y‖*d δ ω y)⁻¹)) ≤ nn (c*Cr*Ca*Real.log (2/δ)) := by
        let F : Metric.sphere (0:E) 1 → ℝ := fun u =>
          min 1 ((α ω x^2+(dot ω (u:E))^2)/‖x-dot x (u:E) • (u:E)‖^2) /
            (‖x-dot x (u:E) • (u:E)‖*Real.sqrt (δ^2+(dot ω (u:E))^2))
        have hFn (u) : 0 ≤ F u := by dsimp [F]; positivity
        rw [hpolar_far x (A ω) (hA ω) ω δ]
        calc
          _ ≤ ∫⁻ u : Metric.sphere (0:E) 1, nn (c*F u*Cr) ∂(volume : Measure E).toSphere := by
            apply lintegral_mono_ae
            filter_upwards [hpoles x hx] with u hs
            have hu : ‖(u:E)‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using u.property
            apply le_trans _ (hradial_pull x (u:E) Cr (c*F u) hCr.le (mul_nonneg hc.le (hFn u)) hx hu (hradial (u:E) hu))
            apply lintegral_mono_ae
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with R hR
            simpa [F] using hA_ray c hc ω x (u:E) δ R hω hx hu hδ hR hs
              (fun hf => hline (u:E) R hu hR hf hs)
          _ = nn (c*Cr) * ∫⁻ u : Metric.sphere (0:E) 1, nn (F u) ∂(volume : Measure E).toSphere := by
            simp_rw [show ∀ u, c*F u*Cr = (c*Cr)*F u by intro u; ring]
            simp_rw [nn,ENNReal.ofReal_mul (mul_nonneg hc.le hCr.le)]
            exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ nn (c*Cr)*nn (Ca*Real.log (2/δ)) := mul_le_mul_of_nonneg_left hang (by positivity)
          _ = _ := by
            rw [nn,nn,←ENNReal.ofReal_mul (mul_nonneg hc.le hCr.le)]
            congr 1
            ring
      have hunit_first : ∃ C : ℝ, 0 < C ∧ ∀ (ω x : E) (δ : ℝ),
          ‖ω‖ = 1 → ‖x‖ = 1 → 0 < δ → δ ≤ 1/2 →
          (∫⁻ y : E in (Metric.ball x (1/2))ᶜ,
            A ω x y*nn ((‖y‖*d δ ω y)⁻¹)) ≤ nn (C*Real.log (2/δ)) := by
        obtain ⟨c,hc,hline⟩ := P04_far_segment_line_majorants
        obtain ⟨Cr,hCr,hradial⟩ := P04_far_radial_integral
        obtain ⟨Ca,hCa,hang⟩ := HFM.Static.P04_far_angular_minimum_log
        refine ⟨c*Cr*Ca,by positivity,?_⟩
        intro ω x δ hω hx hδ hδmax
        exact hA_unit_bound c Cr Ca hc hCr hCa ω x δ hω hx hδ hδmax
          (fun u R hu hR hf hs => (hline ω x u R hω hx hu hR hf hs).1)
          (fun u hu => hradial x u hx hu) (hang ω x δ hω hx hδ hδmax).1
      have halpha_unit (ω u : E) (hu : ‖u‖ = 1) : α ω u^2 = (dot ω u)^2 := by
        simp only [α,hu,div_one,sq_abs]
      have halpha_le (ω u : E) (hω : ‖ω‖ = 1) : α ω u ≤ 1 := by
        unfold α dot
        apply div_le_one_of_le₀
        · simpa [hω] using abs_real_inner_le_norm ω u
        · exact norm_nonneg _
      have htransverse_le (x u : E) (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) :
          ‖x-dot x u • u‖ ≤ 1 := by
        have hg : ‖x-dot x u • u‖^2 = 1-(dot x u)^2 := by
          rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hx,hu]
          simp only [real_inner_smul_right,dot]
          ring
        nlinarith [sq_nonneg (dot x u),norm_nonneg (x-dot x u • u)]
      have hlog_delta (δ : ℝ) (hδ : 0 < δ) (hδmax : δ ≤ 1/2) :
          δ ≤ Real.log (2/δ) := by
        have hl : 1-δ/2 ≤ Real.log (2/δ) := by
          have hh := Real.log_le_sub_one_of_pos (show 0 < δ/2 by positivity)
          have he : Real.log (δ/2) = -Real.log (2/δ) := by
            rw [show δ/2 = (2/δ)⁻¹ by field_simp,Real.log_inv]
          rw [he] at hh
          linarith
        linarith
      have hsecond_angular (ω x : E) (δ Ca : ℝ) (hω : ‖ω‖ = 1)
          (hx : ‖x‖ = 1) (hδ : 0 < δ) (hδmax : δ ≤ 1/2) (hCa : 0 < Ca)
          (hfirst : (∫⁻ u : Metric.sphere (0:E) 1,
            nn (min 1 ((α ω x^2+(dot ω (u:E))^2)/‖x-dot x (u:E) • (u:E)‖^2) /
              (‖x-dot x (u:E) • (u:E)‖*Real.sqrt (δ^2+(dot ω (u:E))^2)))
              ∂(volume : Measure E).toSphere) ≤ nn (Ca*Real.log (2/δ)))
          (hsecond : (∫⁻ u : Metric.sphere (0:E) 1,
            nn (‖x-dot x (u:E) • (u:E)‖⁻¹) ∂(volume : Measure E).toSphere) ≤ nn Ca) :
          (∫⁻ u : Metric.sphere (0:E) 1,
            nn ((α ω x^2+(dot ω (u:E))^2+δ^2) /
              (‖x-dot x (u:E) • (u:E)‖*Real.sqrt (δ^2+(dot ω (u:E))^2)))
              ∂(volume : Measure E).toSphere) ≤ nn (3*Ca*Real.log (2/δ)) := by
        let F : Metric.sphere (0:E) 1 → ℝ := fun u =>
          min 1 ((α ω x^2+(dot ω (u:E))^2)/‖x-dot x (u:E) • (u:E)‖^2) /
            (‖x-dot x (u:E) • (u:E)‖*Real.sqrt (δ^2+(dot ω (u:E))^2))
        have hFm : Measurable F := by dsimp [F]; unfold α dot; fun_prop
        have hFn : ∀ u, 0 ≤ F u := by intro u; dsimp [F]; positivity
        calc
          _ ≤ ∫⁻ u : Metric.sphere (0:E) 1,
              nn (2*F u + δ*‖x-dot x (u:E) • (u:E)‖⁻¹) ∂(volume : Measure E).toSphere := by
            apply lintegral_mono_ae
            filter_upwards [hpoles x hx] with u hs
            have hu : ‖(u:E)‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using u.property
            have ha : 0 ≤ α ω x := div_nonneg (abs_nonneg _) (norm_nonneg _)
            have hb : |dot ω (u:E)| ≤ 1 := by simpa [dot,hω,hu] using abs_real_inner_le_norm ω (u:E)
            have ha2 : α ω x^2+(dot ω (u:E))^2 ≤ 2 := by
              nlinarith [halpha_le ω x hω,(abs_le.mp hb).1,(abs_le.mp hb).2]
            exact ENNReal.ofReal_le_ofReal (by
              simpa [F,div_eq_mul_inv] using hweighted_angular_scalar
                (α ω x^2+(dot ω (u:E))^2) _ δ (by positivity) ha2 hs
                (htransverse_le x (u:E) hx hu) hδ (dot ω (u:E)))
          _ = 2*(∫⁻ u : Metric.sphere (0:E) 1, nn (F u) ∂(volume : Measure E).toSphere) +
              nn δ*(∫⁻ u : Metric.sphere (0:E) 1, nn (‖x-dot x (u:E) • (u:E)‖⁻¹) ∂(volume : Measure E).toSphere) := by
            have he (u : Metric.sphere (0:E) 1) :
                nn (2*F u + δ*‖x-dot x (u:E) • (u:E)‖⁻¹) =
                  (2:ℝ≥0∞)*nn (F u) + nn δ*nn (‖x-dot x (u:E) • (u:E)‖⁻¹) := by
              rw [nn,ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_mul hδ.le]
              norm_num [nn]
            simp_rw [he]
            have hm : AEMeasurable (fun u => (2:ℝ≥0∞)*nn (F u)) (volume : Measure E).toSphere :=
              (measurable_const.mul (ENNReal.measurable_ofReal.comp hFm)).aemeasurable
            rw [lintegral_add_left' hm]
            rw [lintegral_const_mul' (2:ℝ≥0∞) _ (by norm_num)]
            rw [lintegral_const_mul' (nn δ) _ (by exact ENNReal.ofReal_ne_top)]
          _ ≤ 2*nn (Ca*Real.log (2/δ)) + nn δ*nn Ca := add_le_add
            (mul_le_mul_of_nonneg_left hfirst (by positivity)) (mul_le_mul_of_nonneg_left hsecond (by positivity))
          _ ≤ nn (3*Ca*Real.log (2/δ)) := by
            rw [show (2:ℝ≥0∞) = ENNReal.ofReal (2:ℝ) by norm_num]
            change ENNReal.ofReal (2:ℝ)*ENNReal.ofReal (Ca*Real.log (2/δ)) +
              ENNReal.ofReal δ*ENNReal.ofReal Ca ≤ _
            rw [←ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),←ENNReal.ofReal_mul hδ.le,
              ←ENNReal.ofReal_add
                (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
                  (mul_nonneg hCa.le (hδ.le.trans (hlog_delta δ hδ hδmax))))
                (mul_nonneg hδ.le hCa.le)]
            exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_left (hlog_delta δ hδ hδmax) hCa.le])
      have hA0_ray (c : ℝ) (hc : 0 < c) (ω x u : E) (δ R : ℝ)
          (hu : ‖u‖ = 1) (hδ : 0 < δ) (hR : 0 < R) (hs : 0 < ‖x-dot x u • u‖)
          (hline : 1/2 ≤ ‖x-R • u‖ → A₀ x (R • u) ≤ nn (c/(‖x-R • u‖^2*R*‖x-dot x u • u‖))) :
          nn (R^2) * (if 1/2 ≤ ‖x-R • u‖ then
              nn (α ω x^2+α ω (R • u)^2+δ^2)*A₀ x (R • u)*nn ((‖R • u‖*d δ ω (R • u))⁻¹) else 0) ≤
            (if 1/2 ≤ ‖x-R • u‖ then
              nn ((c*((α ω x^2+(dot ω u)^2+δ^2) /
                (‖x-dot x u • u‖*Real.sqrt (δ^2+(dot ω u)^2)))) * (‖x-R • u‖^2)⁻¹) else 0) := by
        by_cases hf : 1/2 ≤ ‖x-R • u‖
        · rw [if_pos hf,if_pos hf,hweight_ray ω u δ R hu hR,hhom_alpha ω u R hR,halpha_unit ω u hu]
          have hm : 0 ≤ α ω x^2+(dot ω u)^2+δ^2 := by positivity
          have ht : 0 < ‖x-R • u‖ := by linarith
          have hineq := mul_le_mul_of_nonneg_left (hline hf)
            (show 0 ≤ nn (α ω x^2+(dot ω u)^2+δ^2) by positivity)
          have hineq2 := mul_le_mul_of_nonneg_left hineq (show 0 ≤ nn (R^2) by positivity)
          rw [←mul_assoc]
          apply (mul_le_mul_of_nonneg_right hineq2
            (show 0 ≤ nn ((R*Real.sqrt (δ^2+(dot ω u)^2))⁻¹) by positivity)).trans_eq
          have hfactor : nn (α ω x^2+(dot ω u)^2+δ^2) *
              nn (c/(‖x-R • u‖^2*R*‖x-dot x u • u‖)) =
              nn (c/(‖x-R • u‖^2*R*‖x-dot x u • u‖)*(α ω x^2+(dot ω u)^2+δ^2)) := by
            rw [nn,nn,←ENNReal.ofReal_mul hm]
            congr 1
            ring
          rw [mul_assoc (nn (R^2)),hfactor,←mul_assoc]
          convert hcancel_radial R _ (dot ω u) δ c ‖x-R • u‖
            (α ω x^2+(dot ω u)^2+δ^2) hR hs hδ hc.le ht hm using 1 <;> ring
        · rw [if_neg hf,if_neg hf,mul_zero]
      have hunit_second : ∃ C : ℝ, 0 < C ∧ ∀ (ω x : E) (δ : ℝ),
          ‖ω‖ = 1 → ‖x‖ = 1 → 0 < δ → δ ≤ 1/2 →
          (∫⁻ y : E in (Metric.ball x (1/2))ᶜ,
            nn (α ω x^2+α ω y^2+δ^2)*A₀ x y*nn ((‖y‖*d δ ω y)⁻¹)) ≤ nn (C*Real.log (2/δ)) := by
        obtain ⟨c,hc,hline⟩ := P04_far_segment_line_majorants
        obtain ⟨Cr,hCr,hradial⟩ := P04_far_radial_integral
        obtain ⟨Ca,hCa,hang⟩ := HFM.Static.P04_far_angular_minimum_log
        refine ⟨c*Cr*(3*Ca),by positivity,?_⟩
        intro ω x δ hω hx hδ hδmax
        let K : E → E → ℝ≥0∞ := fun a b => nn (α ω a^2+α ω b^2+δ^2)*A₀ a b
        let F : Metric.sphere (0:E) 1 → ℝ := fun u =>
          (α ω x^2+(dot ω (u:E))^2+δ^2) /
            (‖x-dot x (u:E) • (u:E)‖*Real.sqrt (δ^2+(dot ω (u:E))^2))
        have hFn (u) : 0 ≤ F u := by dsimp [F]; positivity
        change (∫⁻ y : E in (Metric.ball x (1/2))ᶜ, K x y*nn ((‖y‖*d δ ω y)⁻¹)) ≤ _
        rw [hpolar_far x K (hK0 ω δ) ω δ]
        calc
          _ ≤ ∫⁻ u : Metric.sphere (0:E) 1, nn (c*F u*Cr) ∂(volume : Measure E).toSphere := by
            apply lintegral_mono_ae
            filter_upwards [hpoles x hx] with u hs
            have hu : ‖(u:E)‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using u.property
            apply le_trans _ (hradial_pull x (u:E) Cr (c*F u) hCr.le (mul_nonneg hc.le (hFn u)) hx hu (hradial x (u:E) hx hu))
            apply lintegral_mono_ae
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with R hR
            simpa [F,K] using hA0_ray c hc ω x (u:E) δ R hu hδ hR hs
              (fun hf => (hline ω x (u:E) R hω hx hu hR hf hs).2)
          _ = nn (c*Cr) * ∫⁻ u : Metric.sphere (0:E) 1, nn (F u) ∂(volume : Measure E).toSphere := by
            simp_rw [show ∀ u, c*F u*Cr = (c*Cr)*F u by intro u; ring]
            simp_rw [nn,ENNReal.ofReal_mul (mul_nonneg hc.le hCr.le)]
            exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ nn (c*Cr)*nn (3*Ca*Real.log (2/δ)) := by
            exact mul_le_mul_of_nonneg_left
              (hsecond_angular ω x δ Ca hω hx hδ hδmax hCa
                (hang ω x δ hω hx hδ hδmax).1 (hang ω x δ hω hx hδ hδmax).2) (by positivity)
          _ = _ := by
            rw [nn,nn,←ENNReal.ofReal_mul (mul_nonneg hc.le hCr.le)]
            congr 1
            ring
      obtain ⟨C₁,hC₁,hfirst⟩ := hunit_first
      obtain ⟨C₂,hC₂,hsecond⟩ := hunit_second
      refine ⟨C₁+C₂,add_pos hC₁ hC₂,?_⟩
      intro ω x δ hω hx hδ hδmax
      have hl : 0 ≤ Real.log (2/δ) := (Real.log_pos ((lt_div_iff₀ hδ).2 (by linarith))).le
      constructor
      · apply (hfirst ω x δ hω hx hδ hδmax).trans
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
      · apply (hsecond ω x δ hω hx hδ hδmax).trans
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
    obtain ⟨C,hC,hrows⟩ := hunitrows
    refine ⟨C,hC,?_⟩
    intro ω δ hω hδ hδmax x hx
    let z : E := ‖x‖⁻¹ • x
    have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hz : ‖z‖ = 1 := by
      simp [z,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 hr),hr.ne']
    have hu := hrows ω z δ hω hz hδ hδmax
    have hlog : 0 < Real.log (2/δ) :=
      Real.log_pos ((lt_div_iff₀ hδ).2 (by linarith))
    have hscalar : nn ((‖x‖^2)⁻¹)*nn (C*Real.log (2/δ)) =
        nn (C*Real.log (2/δ)/‖x‖^2) := by
      rw [nn,nn,←ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    constructor
    · rw [hscale_rows ω δ (A ω) (fun c hc a b => (hhom_A ω a b c hc).1) x hx]
      calc
        nn ((‖x‖^2)⁻¹) * (∫⁻ y : E in (Metric.ball z (1/2))ᶜ,
            A ω z y * nn ((‖y‖*d δ ω y)⁻¹)) ≤
            nn ((‖x‖^2)⁻¹) * nn (C*Real.log (2/δ)) :=
          mul_le_mul_of_nonneg_left hu.1 (by positivity)
        _ = nn (C*Real.log (2/δ)/‖x‖^2) := hscalar
    · let K : E → E → ℝ≥0∞ := fun a b => nn (α ω a^2+α ω b^2+δ^2)*A₀ a b
      have hKh : ∀ c : ℝ, 0 < c → ∀ a b : E,
          K (c • a) (c • b) = nn ((c^4)⁻¹)*K a b := by
        intro c hc a b
        dsimp only [K]
        rw [hhom_alpha ω a c hc,hhom_alpha ω b c hc,(hhom_A ω a b c hc).2]
        ring
      change (∫⁻ y : E in (Metric.ball x (‖x‖/2))ᶜ,
        K x y*nn ((‖y‖*d δ ω y)⁻¹)) ≤ _
      rw [hscale_rows ω δ K hKh x hx]
      calc
        nn ((‖x‖^2)⁻¹) * (∫⁻ y : E in (Metric.ball z (1/2))ᶜ,
            K z y * nn ((‖y‖*d δ ω y)⁻¹)) ≤
            nn ((‖x‖^2)⁻¹) * nn (C*Real.log (2/δ)) :=
          mul_le_mul_of_nonneg_left hu.2 (by positivity)
        _ = nn (C*Real.log (2/δ)/‖x‖^2) := hscalar
  have hrow : ∃ C : ℝ, 0 < C ∧ ∀ (ω : E) (δ : ℝ),
      ‖ω‖ = 1 → 0 < δ → δ ≤ 1/2 → ∀ x : E, x ≠ 0 →
      (∫⁻ y : E, A ω x y * nn ((‖y‖*d δ ω y)⁻¹)) ≤
        nn (C*Real.log (2/δ)/‖x‖^2) ∧
      (∫⁻ y : E, nn (α ω x^2+α ω y^2+δ^2)*A₀ x y * nn ((‖y‖*d δ ω y)⁻¹)) ≤
        nn (C*Real.log (2/δ)/‖x‖^2) := by
    obtain ⟨Cn,hCn,hn⟩ := lemma_3_4_near_weighted_rows
    obtain ⟨Cf,hCf,hf⟩ := lemma_3_4_far_weighted_rows
    refine ⟨Cn+Cf,add_pos hCn hCf,?_⟩
    intro ω δ hω hδ hδmax x hx
    have hlog : 0 < Real.log (2/δ) := Real.log_pos (by
      apply (lt_div_iff₀ hδ).2
      linarith)
    have hsum : nn (Cn*Real.log (2/δ)/‖x‖^2) + nn (Cf*Real.log (2/δ)/‖x‖^2) =
        nn ((Cn+Cf)*Real.log (2/δ)/‖x‖^2) := by
      rw [nn,nn,←ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    have hn' := hn ω δ hω hδ hδmax x hx
    have hf' := hf ω δ hω hδ hδmax x hx
    constructor
    · rw [←lintegral_add_compl (fun y : E => A ω x y * nn ((‖y‖*d δ ω y)⁻¹))
        (A := Metric.ball x (‖x‖/2)) measurableSet_ball]
      exact (add_le_add hn'.1 hf'.1).trans_eq hsum
    · rw [←lintegral_add_compl (fun y : E => nn (α ω x^2+α ω y^2+δ^2)*A₀ x y * nn ((‖y‖*d δ ω y)⁻¹))
        (A := Metric.ball x (‖x‖/2)) measurableSet_ball]
      exact (add_le_add hn'.2 hf'.2).trans_eq hsum
  have hschur (K : E → E → ℝ≥0∞) (h w : E → ℝ)
      (hK : AEMeasurable (Function.uncurry K) (volume.prod volume))
      (hsym : ∀ x y, K x y = K y x)
      (hh : Measurable h) (hw : Measurable w)
      (hhpos : ∀ᵐ x : E ∂volume, 0 < h x) (hwn : ∀ x, 0 ≤ w x)
      (hrow : ∀ᵐ x : E ∂volume,
        (∫⁻ y : E, K x y * nn (h y)) ≤ nn (w x * h x))
      (q : E → ℝ) (hq : AEMeasurable q volume) (hqn : ∀ x, 0 ≤ q x) :
      (∫⁻ x : E, ∫⁻ y : E, nn (q x * q y) * K x y) ≤
        ∫⁻ x : E, nn (q x ^ 2 * w x) := by
    let L : E × E → ℝ≥0∞ := fun z => nn (q z.1 * q z.2) * K z.1 z.2
    let P : E × E → ℝ≥0∞ := fun z => nn (q z.1 ^ 2 / h z.1) * K z.1 z.2 * nn (h z.2)
    have hqf : AEMeasurable (fun z : E × E => q z.1) (volume.prod volume) := hq.comp_fst
    have hqs : AEMeasurable (fun z : E × E => q z.2) (volume.prod volume) := hq.comp_snd
    have hL : AEMeasurable L (volume.prod volume) := by dsimp [L, nn]; fun_prop
    have hP : AEMeasurable P (volume.prod volume) := by dsimp [P, nn]; fun_prop
    have hpos : ∀ᵐ z : E × E ∂volume.prod volume, 0 < h z.1 ∧ 0 < h z.2 := by
      apply (Measure.ae_prod_iff_ae_ae ?_).2
      · filter_upwards [hhpos] with x hx
        filter_upwards [hhpos] with y hy
        exact ⟨hx,hy⟩
      · exact (measurableSet_lt measurable_const (hh.comp measurable_fst)).inter
          (measurableSet_lt measurable_const (hh.comp measurable_snd))
    have hpoint : ∀ᵐ z : E × E ∂volume.prod volume, 2 * L z ≤ P z + P z.swap := by
      filter_upwards [hpos] with z hz
      have hy : 2 * (q z.1 * q z.2) ≤ q z.1 ^ 2 / h z.1 * h z.2 + q z.2 ^ 2 / h z.2 * h z.1 := by
        have he : q z.1 ^ 2 / h z.1 * h z.2 + q z.2 ^ 2 / h z.2 * h z.1 =
            (q z.1 ^ 2 * h z.2 ^ 2 + q z.2 ^ 2 * h z.1 ^ 2) / (h z.1 * h z.2) := by
          field_simp
        rw [he]
        apply (le_div_iff₀ (mul_pos hz.1 hz.2)).2
        nlinarith [sq_nonneg (q z.1 * h z.2 - q z.2 * h z.1)]
      have hn1 : 0 ≤ q z.1 ^ 2 / h z.1 := div_nonneg (sq_nonneg _) hz.1.le
      have hn2 : 0 ≤ q z.2 ^ 2 / h z.2 := div_nonneg (sq_nonneg _) hz.2.le
      have hy' := ENNReal.ofReal_le_ofReal hy
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_add (mul_nonneg hn1 hz.2.le) (mul_nonneg hn2 hz.1.le),
        ENNReal.ofReal_mul hn1, ENNReal.ofReal_mul hn2] at hy'
      norm_num only [ENNReal.ofReal_ofNat] at hy'
      have hm := mul_le_mul_left hy' (K z.1 z.2)
      simpa [L, P, nn, hsym z.2 z.1, mul_add, add_mul, mul_comm, mul_left_comm, mul_assoc] using hm
    have hrowP : (∫⁻ z, P z ∂volume.prod volume) ≤ ∫⁻ x : E, nn (q x ^ 2 * w x) := by
      rw [lintegral_prod _ hP]
      apply lintegral_mono_ae
      filter_upwards [hhpos,hrow] with x hx hrowx
      have hpull : (∫⁻ y : E, P (x,y)) = nn (q x ^ 2 / h x) * (∫⁻ y : E, K x y * nn (h y)) := by
        simpa only [P, mul_assoc] using
          (lintegral_const_mul' (nn (q x ^ 2 / h x)) (fun y => K x y * nn (h y)) ENNReal.ofReal_ne_top)
      rw [hpull]
      apply (mul_le_mul_right hrowx _).trans
      have hn : 0 ≤ q x ^ 2 / h x := div_nonneg (sq_nonneg _) hx.le
      change ENNReal.ofReal (q x ^ 2 / h x) * ENNReal.ofReal (w x * h x) ≤ ENNReal.ofReal (q x ^ 2 * w x)
      rw [← ENNReal.ofReal_mul hn]
      apply ENNReal.ofReal_le_ofReal
      have he : q x ^ 2 / h x * (w x * h x) = q x ^ 2 * w x := by field_simp
      exact he.le
    have hswap : (∫⁻ z : E × E, P z.swap ∂volume.prod volume) = ∫⁻ z : E × E, P z ∂volume.prod volume := by
      exact lintegral_prod_swap P
    have htot : 2 * (∫⁻ z, L z ∂volume.prod volume) ≤
        2 * (∫⁻ x : E, nn (q x ^ 2 * w x)) := by
      rw [← lintegral_const_mul' 2 L (by norm_num)]
      calc
        (∫⁻ z, 2 * L z ∂volume.prod volume) ≤ ∫⁻ z, P z + P z.swap ∂volume.prod volume := lintegral_mono_ae hpoint
        _ = (∫⁻ z, P z ∂volume.prod volume) + ∫⁻ z, P z.swap ∂volume.prod volume := lintegral_add_left' hP _
        _ ≤ (∫⁻ x : E, nn (q x ^ 2 * w x)) + ∫⁻ x : E, nn (q x ^ 2 * w x) := by rw [hswap]; exact add_le_add hrowP hrowP
        _ = 2 * (∫⁻ x : E, nn (q x ^ 2 * w x)) := (two_mul _).symm
    have hout := (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).1 htot
    rw [lintegral_prod L hL] at hout
    exact hout
  obtain ⟨C,hC,hrows⟩ := hrow
  refine ⟨C,hC,?_⟩
  intro ω δ q hω hδ hδu hq hqn
  let c : ℝ := C*Real.log (2/δ)
  have hlog : 0 < Real.log (2/δ) := Real.log_pos ((lt_div_iff₀ hδ).2 (by linarith))
  have hc : 0 ≤ c := (mul_pos hC hlog).le
  let h : E → ℝ := fun x => (‖x‖*d δ ω x)⁻¹
  let w : E → ℝ := fun x => c*d δ ω x/‖x‖
  have hdp (x : E) : 0 < d δ ω x := by
    unfold d
    exact Real.sqrt_pos.2 (by nlinarith [sq_pos_of_pos hδ,sq_nonneg (α ω x)])
  have hm : Measurable h := by dsimp [h]; fun_prop
  have wm : Measurable w := by dsimp [w]; fun_prop
  have hn : ∀ᵐ x : E, x ≠ 0 := volume.ae_ne 0
  have hp : ∀ᵐ x : E, 0 < h x := by
    filter_upwards [hn] with x hx
    exact inv_pos.2 (mul_pos (norm_pos_iff.2 hx) (hdp x))
  have wn (x : E) : 0 ≤ w x := div_nonneg (mul_nonneg hc (hdp x).le) (norm_nonneg _)
  have hwh (x : E) (hx : x ≠ 0) : w x*h x = c/‖x‖^2 := by
    dsimp [w,h]
    field_simp [(norm_ne_zero_iff.2 hx),(hdp x).ne']
  have hfinal (K : E → E → ℝ≥0∞)
      (hKm : Measurable (Function.uncurry K)) (hKs : ∀ x y, K x y=K y x)
      (hKr : ∀ x, x ≠ 0 → (∫⁻ y : E, K x y*nn (h y)) ≤ nn (c/‖x‖^2)) :
      (∫⁻ x : E, ∫⁻ y : E, nn (q x*q y)*K x y) ≤
        nn c*(∫⁻ x : E, nn (q x^2*d δ ω x/‖x‖)) := by
    have hrr : ∀ᵐ x : E, (∫⁻ y : E, K x y*nn (h y)) ≤ nn (w x*h x) := by
      filter_upwards [hn] with x hx
      rw [hwh x hx]
      exact hKr x hx
    have hh := hschur K h w hKm.aemeasurable hKs hm wm hp wn hrr q hq hqn
    apply hh.trans_eq
    rw [← lintegral_const_mul' (nn c) _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro x
    dsimp only [nn]
    rw [← ENNReal.ofReal_mul hc]
    congr 1
    dsimp [w]
    ring
  constructor
  · exact hfinal (A ω) (hA ω) (fun x y => (hsym ω x y).1)
      (fun x hx => (hrows ω δ hω hδ hδu x hx).1)
  · let K : E → E → ℝ≥0∞ := fun x y => nn (α ω x^2+α ω y^2+δ^2)*A₀ x y
    have hh := hfinal K (hK0 ω δ) (by
      intro x y
      dsimp [K]
      rw [(hsym ω x y).2,add_comm (α ω x^2) (α ω y^2)])
      (fun x hx => (hrows ω δ hω hδ hδu x hx).2)
    apply le_trans ?_ hh
    apply lintegral_mono
    intro x
    apply lintegral_mono
    intro y
    dsimp [K,nn]
    rw [ENNReal.ofReal_mul (mul_nonneg (hqn x) (hqn y))]
    exact le_of_eq (mul_assoc _ _ _)

end HFM.Static
#print axioms HFM.Static.lemma_3_4
