import Action41

/-!
# A route through the estimates on pp. 45–47 of arXiv:2611.01004v3

This proof combines Action41.lean and Page44.lean. The theorem
ArXivV3.Paper.theorem_1_1_pages has the type in Theorem11.lean. Its
relativistic branch uses the action identity of p. 41. For the other branch
we derive the uniform bound (6.13) from (6.12), the transverse integral
bound from the actual action identity (6.14) and the self-field sign
(6.15), and the field bound using the rational weight in (6.17)–(6.18).

For the time integration we first work in the interior. We clip a
measurable upper bound for the nonnegative interaction, integrate by the
FTC inequality, and exhaust the interval. No differentiability at either
endpoint of the interval or prior time integrability of D is assumed.

The constants in the estimates precede the sample, threshold, interval
and target. Here the solution class is HFM.Revised.LocalClassicalOn,
with Borel labels as used in the proof of Theorem 1.1. Statements allowing
Lebesgue labels can be found in V3/ActiveScope.lean and V3Local/Tail.lean.

This file reuses the established auxiliary results of the archive and
adapts arguments from HFM/Revised/Numbered/Terminal.lean and
Nonrelativistic.lean, HFM/Framework/Estimates.lean (41194–41219, 43574–43590,
44127–44483), V3Local/Submission.lean, V3/SpatialChain.lean and Page44.lean.
See Verification.lean for the type comparisons and dependency checks.
-/

noncomputable section
open MeasureTheory Filter
open Set hiding unit
open scoped ENNReal NNReal Topology
namespace HFM.Revised.Page45
open Evolution Remaining Numbered.Terminal Packing62
open Numbered hiding transverse
open ArXivV3.Details
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem high_field (b C₀ M : ℝ) (hb : 3 < b)
    (hC₀ : 0 ≤ C₀) (hM : 0 ≤ M) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ W : Exponents,W.b = b → ∀ f₀ T f,
      InitialData W f₀ → ∀ Z : ClosedFlow T f₀ f,
      ∀ F B₀, ∀ A : Active W f₀ T f Z C₀ F M B₀,
      ∀ P t : ℝ,2 ≤ P → t ∈ Set.Icc 0 T →
      momentumIncrement Z.toOpen t ≤ ENNReal.ofReal P → ∀ x,
      ‖electricField (population Z.toOpen (A.labels ∩ {q : Phase | P < ‖q.2‖})) t x‖ ≤ C := by
  obtain ⟨K,hK,hfield⟩ := Remainder62ForPacking.bounded_density_coulomb_field_bound_uniform
  obtain ⟨D,hD,h12⟩ := ArXivV3.eq_6_12 b C₀ hb hC₀
  refine ⟨D*K+M,by positivity,?_⟩
  intro W hW f₀ T f h₀ Z F B₀ A P t hP ht hQ x
  let L := A.labels ∩ {q : Phase | P < ‖q.2‖}
  have hL : MeasurableSet L := A.measurable.inter
    (isOpen_lt continuous_const continuous_snd.norm).measurableSet
  obtain ⟨hm,_,_⟩ := subpopulation_density_finite W f₀ T f h₀ Z C₀ F M B₀ hM A L hL
    Set.inter_subset_left t ht
  have h := h12 W hW f₀ T f ⟨h₀.1,h₀.2.1⟩ Z F M B₀ hM A P t hP ht hQ
  dsimp only at h
  rw [ArXivV3.high_eq_difference A P] at h
  obtain ⟨hbnd,hint,hmass⟩ := h
  have hbound (y : Space) : density (population Z.toOpen L) t y ≤ D :=
    (hbnd y).2.trans (mul_le_of_le_one_right hD.le
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)))
  have hm0 : (∫ y, density (population Z.toOpen L) t y) ≤ M := by
    simpa only [fun y => abs_of_nonneg (hbnd y).1] using hmass
  exact (hfield _ hm hint (fun y => (hbnd y).1) D M hD.le hbound hm0 x).2

/-- Estimate (6.13). The P-uniform bound is obtained *after* the P^(3-b) estimate. -/
theorem eq_6_13 (b C₀ M B₀ : ℝ) (hb : 3 < b)
    (hC₀ : 0 ≤ C₀) (hM : 0 ≤ M) (hB₀ : 0 ≤ B₀) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ W : Exponents,W.b = b → ∀ f₀ T f,
      InitialData W f₀ → LocalClassicalOn W .nonrelativistic f₀ T f →
      ∀ Z : ClosedFlow T f₀ f,
      ∀ F, ∀ A : Active W f₀ T f Z C₀ F M B₀,
      ∀ P t : ℝ,2 ≤ P → t ∈ Set.Icc 0 T →
      momentumIncrement Z.toOpen t ≤ ENNReal.ofReal P → ∀ x,
      ‖electricField f t x-electricField (activeLow A.toOpen P) t x‖ ≤ C := by
  obtain ⟨D,hD,hfield⟩ := high_field b C₀ M hb hC₀ hM
  refine ⟨B₀+D,by positivity,?_⟩
  intro W hW f₀ T f h₀ hf Z F A P t hP ht hQ x
  have hs : MeasurableSet {q : Phase | ‖q.2‖ ≤ P} :=
    (isClosed_le continuous_snd.norm continuous_const).measurableSet
  have hsplit := population_field_partition W f₀ T f h₀ hf Z A.labels
    {q : Phase | ‖q.2‖ ≤ P} A.measurable hs t ht x
  have hcomp : ({q : Phase | ‖q.2‖ ≤ P} : Set Phase)ᶜ = {q | P < ‖q.2‖} := by
    ext q
    simp
  rw [hcomp] at hsplit
  change electricField (population Z.toOpen A.labels) t x = electricField (activeLow A.toOpen P) t x + _ at hsplit
  have hb := A.remainder_bound t ht x
  have hh := hfield W hW f₀ T f h₀ Z F B₀ A P t hP ht hQ x
  calc
    _ = ‖(electricField f t x-electricField (population Z.toOpen A.labels) t x)+
      electricField (population Z.toOpen (A.labels ∩ {q : Phase | P < ‖q.2‖})) t x‖ := by
        congr 1
        rw [hsplit]
        abel
    _ ≤ ‖electricField f t x-electricField (population Z.toOpen A.labels) t x‖+
      ‖electricField (population Z.toOpen (A.labels ∩ {q : Phase | P < ‖q.2‖})) t x‖ := norm_add_le _ _
    _ ≤ B₀+D := add_le_add hb hh

#print axioms eq_6_13

end HFM.Revised.Page45

end

noncomputable section
open MeasureTheory Filter
open Set hiding unit
open scoped ENNReal NNReal Topology
namespace HFM.Revised.Page45
open Evolution Remaining Numbered.Terminal Packing62
open Numbered hiding transverse
open ArXivV3.Details
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- The factor 5 is moved from the absolute constant 1280 into the weight.
The angular dependence is precisely P² / (P + |P_n V|). -/
def scaled (P : ℝ) (V n : Space) := 5 * ArXivV3.Details.beta P V n

theorem scaled_measurable (P : ℝ) (V : Space) : Measurable (scaled P V) := by
  have hp : Measurable (fun n : Space => transverse n V) := by
    unfold transverse
    exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
  exact measurable_const.mul (measurable_const.div (measurable_const.add hp.norm))

theorem scaled_nonneg (P : ℝ) (V n : Space) (hp : 0 ≤ P) : 0 ≤ scaled P V n := by
  unfold scaled ArXivV3.Details.beta
  positivity

theorem scaled_reverse_unit (P : ℝ) (V r : Space) :
    scaled P V (unit (-r)) = scaled P V (unit r) := by
  have he : unit (-r) = -unit r := by simp [unit,HFM.Static.unit,norm_neg]
  unfold scaled ArXivV3.Details.beta
  rw [he,transverse_negative_direction]

 theorem scaled_annulus_factor (P : ℝ) (V X : Space) (η : ℝ)
    (hη : 0 < η) (hη1 : η ≤ 1) :
    (∫⁻ y : Space in {y | η ≤ ‖y-X‖ ∧ ‖y-X‖ ≤ 1},
      ENNReal.ofReal (scaled P V (unit (y-X))/‖y-X‖^3)) =
      ENNReal.ofReal (Real.log (η⁻¹))*
        (∫⁻ n : Metric.sphere (0:Space) 1,ENNReal.ofReal (scaled P V n)
          ∂(volume : Measure Space).toSphere) := by
  have hm : Measurable (fun n : Metric.sphere (0:Space) 1 => ENNReal.ofReal (scaled P V n)) :=
    ((scaled_measurable P V).comp measurable_subtype_coe).ennreal_ofReal
  have hh := closed_annulus_transport η hη hη1 _ hm X
  rw [← hh]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet {y : Space | η ≤ ‖y-X‖ ∧ ‖y-X‖ ≤ 1} by measurability)] with y hy
  have hr : y-X ≠ 0 := norm_pos_iff.mp (hη.trans_le hy.1)
  rw [dif_neg hr,← ENNReal.ofReal_mul (by positivity : 0 ≤ ‖y-X‖⁻¹ ^ 3)]
  congr 1
  ring

theorem scaled_sphere_initial_radius : ∃ K : ℝ, 0 < K ∧
    ∀ P : ℝ, 2 ≤ P → ∀ V v₀ : Space, ‖V-v₀‖ ≤ P →
    (∫⁻ n : Metric.sphere (0:Space) 1, ENNReal.ofReal (scaled P V n)
      ∂(volume : Measure Space).toSphere) ≤ ENNReal.ofReal (K*P^2/(P+‖v₀‖)) := by
  refine ⟨20*Real.pi^2, by positivity, ?_⟩
  intro P hP V v₀ hi
  have h := eq_6_18 P V v₀ (by linarith) hi
  have h' := h.2.1.trans h.2.2.1
  simp only [scaled, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply (mul_le_mul_right h' _).trans_eq
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5)]
  congr 1
  ring

theorem packing (W : Exponents) (f₀ : Phase → ℝ) (T : ℝ)
    (f : Distribution) (h₀ : InitialData W f₀)
    (Z : ClosedFlow T f₀ f) (C₀ F M B₀ : ℝ)
    (hF : 0 ≤ F) (A : Active W f₀ T f Z C₀ F M B₀)
    (P : ℝ) (hP : 2 ≤ P) (t : ℝ) (ht : t ∈ Set.Icc 0 T)
    (hQ : momentumIncrement Z.toOpen t ≤ ENNReal.ofReal P) (x n V : Space) (hn : ‖n‖ = 1) :
    (density (activeLow A.toOpen P) t x)^2 ≤ 256*F*scaled P V n*
      (∫ p : Space,activeLow A.toOpen P t (x,p)*‖transverse n (p-V)‖^2) := by
  obtain ⟨hm,hnon,hbd,hsupp,hmass⟩ := active_low_raw_slice W f₀ T f h₀ Z C₀ F M B₀ hF A P hP t ht hQ
  have hmi : Measurable (fun p : Space => activeLow A.toOpen P t (x,p)) :=
    hm.comp (measurable_const.prodMk measurable_id)
  have hp := eq_6_17 (fun p => activeLow A.toOpen P t (x,p)) F P hF (by linarith)
    hmi.aemeasurable (fun p => hnon (x,p)) (fun p => hbd (x,p))
    (fun p => hsupp (x,p)) n V hn
  refine hp.trans_eq ?_
  unfold scaled
  ring

theorem middle (W : Exponents) (f₀ : Phase → ℝ) (T : ℝ)
    (f : Distribution) (h₀ : InitialData W f₀)
    (Z : ClosedFlow T f₀ f) (C₀ F M B₀ : ℝ)
    (hF : 0 ≤ F) (A : Active W f₀ T f Z C₀ F M B₀)
    (P : ℝ) (hP : 2 ≤ P) (t : ℝ) (ht : t ∈ Set.Icc 0 T)
    (hQ : momentumIncrement Z.toOpen t ≤ ENNReal.ofReal P) (X V : Space)
    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    (∫⁻ y : Space in {y | η ≤ ‖y-X‖ ∧ ‖y-X‖ ≤ 1},
      ENNReal.ofReal (density (activeLow A.toOpen P) t y/‖y-X‖^2)) ≤
      (ENNReal.ofReal (256*F))^(1/2:ℝ)*
        (massTransverse (activeLow A.toOpen P) t X V *
          (ENNReal.ofReal (Real.log (η⁻¹))*
            ∫⁻ n : Metric.sphere (0:Space) 1,ENNReal.ofReal (scaled P V n)
              ∂(volume : Measure Space).toSphere))^(1/2:ℝ) := by
  obtain ⟨hm,hnon,hbd,hsupp,hmass⟩ := active_low_raw_slice W f₀ T f h₀ Z C₀ F M B₀ hF A P hP t ht hQ
  have hρm : Measurable (density (activeLow A.toOpen P) t) :=
    (show StronglyMeasurable (Function.uncurry (fun y p : Space => activeLow A.toOpen P t (y,p))) from
      hm.stronglyMeasurable).integral_prod_right.measurable
  have hunitm : Measurable (fun y : Space => unit (y-X)) := by dsimp [unit,HFM.Static.unit]; fun_prop
  have hβm := (scaled_measurable P V).comp hunitm
  have hdm := rawMomentSlice_measurable (activeLow A.toOpen P) t hm X V
  have hdn : ∀ y,0 ≤ rawMomentSlice (activeLow A.toOpen P) t X V y := fun y =>
    integral_nonneg (fun p => mul_nonneg (hnon (y,p)) (sq_nonneg _))
  have hpack : ∀ y,η ≤ ‖y-X‖ → ‖y-X‖ ≤ 1 →
      (density (activeLow A.toOpen P) t y)^2 ≤ 256*F*scaled P V (unit (y-X))*rawMomentSlice (activeLow A.toOpen P) t X V y := by
    intro y hy _
    have hr : X-y ≠ 0 := by
      intro he
      have hh : y-X = 0 := by rw [← neg_sub X y,he,neg_zero]
      simp [hh] at hy
      linarith
    have hn : ‖unit (X-y)‖ = 1 := by simp [unit,HFM.Static.unit,norm_smul,norm_ne_zero_iff.mpr hr]
    have hh := packing W f₀ T f h₀ Z C₀ F M B₀ hF A P hP t ht hQ y (unit (X-y)) V hn
    have he : X-y = -(y-X) := by abel
    change (density (activeLow A.toOpen P) t y)^2 ≤ 256*F*scaled P V (unit (X-y))*rawMomentSlice (activeLow A.toOpen P) t X V y at hh
    rw [he,scaled_reverse_unit] at hh
    exact hh
  have hh := generic_middle_force_bound _ _ _ hρm hdm hβm
    (fun y => integral_nonneg (fun p => hnon (y,p))) hdn
    (fun y => scaled_nonneg P V _ (by linarith)) (256*F) (by positivity) X η hη hpack
  have hD := massTransverse_raw_moment_slice (activeLow A.toOpen P) t hm hnon F P hF (by linarith) hbd hsupp X V
  have hDeq : (∫⁻ y : Space,ENNReal.ofReal (rawMomentSlice (activeLow A.toOpen P) t X V y/‖y-X‖)) =
      massTransverse (activeLow A.toOpen P) t X V := by simpa only [norm_sub_rev] using hD.symm
  dsimp only [Function.comp_def] at hh
  rw [hDeq,scaled_annulus_factor P V X η hη hη1] at hh
  exact hh


theorem raw_bound : ∃ N K : ℝ,0 ≤ N ∧ 0 < K ∧
    ∀ (W : Exponents) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution),
    InitialData W f₀ → ∀ (Z : ClosedFlow T f₀ f)
    (C₀ F M B₀ : ℝ),0 ≤ F → ∀ (A : Active W f₀ T f Z C₀ F M B₀)
    (P : ℝ),2 ≤ P → ∀ (t : ℝ),t ∈ Set.Icc 0 T →
    momentumIncrement Z.toOpen t ≤ ENNReal.ofReal P → ∀ X V v0 : Space,‖V-v0‖ ≤ P →
      ENNReal.ofReal ‖electricField (activeLow A.toOpen P) t X‖ ≤
        ENNReal.ofReal (N*F*P) +
          (ENNReal.ofReal (256*F))^(1/2:ℝ)*
            (massTransverse (activeLow A.toOpen P) t X V *
              (ENNReal.ofReal (Real.log ((P^(-2:ℤ))⁻¹))*
                ENNReal.ofReal (K*P^2/(P+‖v0‖))))^(1/2:ℝ) + ENNReal.ofReal M := by
  obtain ⟨K,hK,hangular⟩ := scaled_sphere_initial_radius
  let B := ∫ z : Space in Metric.ball 0 1,(‖z‖^2)⁻¹
  have hB : 0 ≤ B := integral_nonneg (fun z => by positivity)
  refine ⟨64*B,K,by positivity,hK,?_⟩
  intro W f₀ T f h₀ Z C₀ F M B₀ hF A P hP t ht hQ X V v0 hV
  let η : ℝ := P^(-2:ℤ)
  have hP0 : 0 < P := by linarith
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := by
    dsimp [η]
    rw [show P^(-2:ℤ) = (P^2)⁻¹ by simp]
    exact (inv_le_one₀ (sq_pos_of_pos hP0)).2 (by nlinarith)
  obtain ⟨hm,hnon,hbd,hsupp,hmass⟩ := active_low_raw_slice W f₀ T f h₀ Z C₀ F M B₀ hF A P hP t ht hQ
  have hρ := compact_raw_density_bound (activeLow A.toOpen P) t hm hnon F P hF hP0.le hbd hsupp
  have hnear := generic_near_force_bound (density (activeLow A.toOpen P) t) (64*F*P^3) (by positivity)
    (fun y => (hρ y).2) X η hη
  have he : (64*F*P^3)*η*B = (64*B)*F*P := by
    dsimp [η]
    simp only [zpow_neg]
    field_simp
  change _ ≤ ENNReal.ofReal ((64*F*P^3)*η*B) at hnear
  rw [he] at hnear
  have hnear' : (∫⁻ y : Space in {y | ‖y-X‖ < η},
      ENNReal.ofReal (density (activeLow A.toOpen P) t y/‖y-X‖^2)) ≤ ENNReal.ofReal ((64*B)*F*P) := by
    simpa only [norm_sub_rev] using hnear
  have hfar := generic_far_force_bound (density (activeLow A.toOpen P) t) (fun y => (hρ y).1) X
  have hρmass := compact_raw_density_mass (activeLow A.toOpen P) t hm hnon F P hF hbd hsupp
  have hfar' : (∫⁻ y : Space in {y | 1 ≤ ‖y-X‖},
      ENNReal.ofReal (density (activeLow A.toOpen P) t y/‖y-X‖^2)) ≤ ENNReal.ofReal M := by
    have hh := hfar.trans (hρmass.le.trans hmass)
    simpa only [norm_sub_rev] using hh
  have hmiddle := middle W f₀ T f h₀ Z C₀ F M B₀ hF A P hP t ht hQ X V η hη hη1
  have hangular' := hangular P hP V v0 hV
  have hmiddle' := hmiddle.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
    (mul_le_mul' le_rfl (mul_le_mul' le_rfl hangular')) (by norm_num : (0:ℝ) ≤ 1/2)))
  have hsubset : {y : Space | η ≤ ‖y-X‖ ∧ ‖y-X‖ < 1} ⊆
      {y : Space | η ≤ ‖y-X‖ ∧ ‖y-X‖ ≤ 1} := fun y hy => ⟨hy.1,hy.2.le⟩
  have hmiddle'' := (lintegral_mono' (Measure.restrict_mono_set volume hsubset)
    (fun y => le_rfl : ∀ y : Space,ENNReal.ofReal (density (activeLow A.toOpen P) t y/‖y-X‖^2) ≤ _)).trans hmiddle'
  have hfield := actual_field_positive_kernel_bound (activeLow A.toOpen P) t hnon X
  have hfield' : ENNReal.ofReal ‖electricField (activeLow A.toOpen P) t X‖ ≤
      ∫⁻ y : Space,ENNReal.ofReal (density (activeLow A.toOpen P) t y/‖y-X‖^2) := by
    simpa only [norm_sub_rev] using hfield
  rw [near_middle_far _ X η hη1] at hfield'
  exact hfield'.trans (add_le_add (add_le_add hnear' hmiddle'') hfar')



#print axioms raw_bound

end HFM.Revised.Page45

end

noncomputable section
open MeasureTheory Filter
open Set hiding unit
open scoped ENNReal NNReal Topology
namespace HFM.Revised.Page45
open Evolution Remaining Numbered.Terminal Packing62
open Numbered hiding transverse
open ArXivV3.Details
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem eq_6_10 (b : ℝ) (hb : 3 < b) (C₀ F M B₀ : ℝ)
    (hC₀ : 0 ≤ C₀) (hF : 0 ≤ F) (hM : 0 ≤ M) (hB : 0 ≤ B₀) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ W : Exponents,W.b = b → ∀ f₀ T f,
      InitialData W f₀ → LocalClassicalOn W .nonrelativistic f₀ T f →
      ∀ Z : ClosedFlow T f₀ f,
      ∀ A : Active W f₀ T f Z C₀ F M B₀,
      ∀ P : ℝ,2 ≤ P → ∀ s t : ℝ,0 ≤ s → s ≤ t → t ≤ T →
      (∀ τ ∈ Set.Icc s t,momentumIncrement Z.toOpen τ ≤ ENNReal.ofReal P) → ∀ z : Phase,
        let R := P+‖z.2‖
        ∀ τ ∈ Set.Icc s t,
          ENNReal.ofReal (‖electricField f τ (Z.toOpen.flow τ z).1‖/P) ≤
            ENNReal.ofReal (C*F+C/P) + ENNReal.ofReal C *
              (ENNReal.ofReal (F*logWeight P)*massTransverse (activeLow A.toOpen P) τ
                (Z.toOpen.flow τ z).1 (Z.toOpen.flow τ z).2/ENNReal.ofReal R)^(1/2:ℝ) := by
  obtain ⟨N,K,hN,hK,hraw⟩ := raw_bound
  obtain ⟨B,hB0,hrem⟩ := eq_6_13 b C₀ M B₀ hb hC₀ hM hB
  let Q : ℝ := (512*K)^(1/2:ℝ)
  have hQ0 : 0 ≤ Q := Real.rpow_nonneg (by positivity) _
  let C := N+(M+B)+Q+1
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hCN : N ≤ C := by dsimp [C]; linarith
  have hCB : M+B ≤ C := by dsimp [C]; linarith
  have hCQ : Q ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC0,?_⟩
  intro W hW f₀ T f h₀ hf Z A P hP s t hs hst ht hinc z
  dsimp only
  intro τ hτ
  have hP0 : 0 < P := by linarith
  have hτtime : τ ∈ Set.Icc 0 T := ⟨le_trans hs hτ.1,hτ.2.trans ht⟩
  have hincτ := hinc τ hτ
  let X := (Z.toOpen.flow τ z).1
  let V := (Z.toOpen.flow τ z).2
  let R := P+‖z.2‖
  have hR : 0 < R := by dsimp [R]; positivity
  have hL : 0 ≤ logWeight P := add_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hV := target_momentum_increment_bound Z P τ hP0.le hτtime hincτ z
  have hh := hraw W f₀ T f h₀ Z C₀ F M B₀ hF A P hP τ hτtime hincτ X V z.2 hV
  let D := massTransverse (activeLow A.toOpen P) τ X V
  let middle : ℝ≥0∞ := (ENNReal.ofReal (256*F))^(1/2:ℝ)*
    (D*(ENNReal.ofReal (Real.log ((P^(-2:ℤ))⁻¹))*ENNReal.ofReal (K*P^2/R)))^(1/2:ℝ)
  have hmid : middle/ENNReal.ofReal P ≤ ENNReal.ofReal Q*
      (ENNReal.ofReal (F*logWeight P)*D/ENNReal.ofReal R)^(1/2:ℝ) := by
    have hm : middle ≤ (ENNReal.ofReal (256*F))^(1/2:ℝ)*
        (D*(ENNReal.ofReal (2*logWeight P)*ENNReal.ofReal (K*P^2/R)))^(1/2:ℝ) := by
      apply mul_le_mul' le_rfl
      apply ENNReal.rpow_le_rpow _ (by norm_num : (0:ℝ) ≤ 1/2)
      exact mul_le_mul' le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal (inverse_square_radius_log P hP)) le_rfl)
    have hm' := mul_le_mul' hm (le_refl ((ENNReal.ofReal P)⁻¹))
    change middle/ENNReal.ofReal P ≤ _ at hm'
    exact hm'.trans_eq (raw_middle_scale_identity F K P R (logWeight P) hF hK.le hP0 hR hL D)
  have hremτ := hrem W hW f₀ T f h₀ hf Z F A P τ hP hτtime hincτ X
  have htriangle : ‖electricField f τ X‖ ≤ ‖electricField (activeLow A.toOpen P) τ X‖+B := by
    calc
      _ = ‖(electricField f τ X-electricField (activeLow A.toOpen P) τ X)+electricField (activeLow A.toOpen P) τ X‖ := by rw [sub_add_cancel]
      _ ≤ ‖electricField f τ X-electricField (activeLow A.toOpen P) τ X‖+‖electricField (activeLow A.toOpen P) τ X‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hfbound : ENNReal.ofReal ‖electricField f τ X‖ ≤
      ENNReal.ofReal (N*F*P)+middle+ENNReal.ofReal M+ENNReal.ofReal B := by
    calc
      _ ≤ ENNReal.ofReal (‖electricField (activeLow A.toOpen P) τ X‖+B) := ENNReal.ofReal_le_ofReal htriangle
      _ = ENNReal.ofReal ‖electricField (activeLow A.toOpen P) τ X‖+ENNReal.ofReal B := ENNReal.ofReal_add (norm_nonneg _) hB0
      _ ≤ _ := add_le_add hh le_rfl
  have hnearDiv : ENNReal.ofReal (N*F*P)/ENNReal.ofReal P = ENNReal.ofReal (N*F) := by
    rw [← ENNReal.ofReal_div_of_pos hP0]
    congr 1
    field_simp
  have hfarDiv : ENNReal.ofReal M/ENNReal.ofReal P+ENNReal.ofReal B/ENNReal.ofReal P =
      ENNReal.ofReal ((M+B)/P) := by
    rw [← ENNReal.add_div,← ENNReal.ofReal_add hM hB0,← ENNReal.ofReal_div_of_pos hP0]
  have hlin : N*F+(M+B)/P ≤ C*F+C/P := by
    exact add_le_add (mul_le_mul_of_nonneg_right hCN hF)
      (div_le_div_of_nonneg_right hCB hP0.le)
  have hboundDiv := mul_le_mul' hfbound (le_refl ((ENNReal.ofReal P)⁻¹))
  change ENNReal.ofReal ‖electricField f τ X‖/ENNReal.ofReal P ≤
    (ENNReal.ofReal (N*F*P)+middle+ENNReal.ofReal M+ENNReal.ofReal B)/ENNReal.ofReal P at hboundDiv
  rw [ENNReal.add_div,ENNReal.add_div,ENNReal.add_div,hnearDiv] at hboundDiv
  change ENNReal.ofReal (‖electricField f τ X‖/P) ≤ _
  rw [ENNReal.ofReal_div_of_pos hP0]
  calc
    _ ≤ ENNReal.ofReal (N*F)+middle/ENNReal.ofReal P+
        ENNReal.ofReal M/ENNReal.ofReal P+ENNReal.ofReal B/ENNReal.ofReal P := hboundDiv
    _ = ENNReal.ofReal (N*F)+ENNReal.ofReal ((M+B)/P)+middle/ENNReal.ofReal P := by
      rw [← hfarDiv]; ac_rfl
    _ ≤ ENNReal.ofReal (N*F)+ENNReal.ofReal ((M+B)/P)+
        ENNReal.ofReal Q*(ENNReal.ofReal (F*logWeight P)*D/ENNReal.ofReal R)^(1/2:ℝ) := add_le_add le_rfl hmid
    _ = ENNReal.ofReal (N*F+(M+B)/P)+
        ENNReal.ofReal Q*(ENNReal.ofReal (F*logWeight P)*D/ENNReal.ofReal R)^(1/2:ℝ) := by
      rw [ENNReal.ofReal_add (by positivity : 0 ≤ N*F) (by positivity : 0 ≤ (M+B)/P)]
    _ ≤ _ := add_le_add (ENNReal.ofReal_le_ofReal hlin)
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hCQ) le_rfl)


#print axioms eq_6_10

end HFM.Revised.Page45

end

noncomputable section
open MeasureTheory Filter
open Set hiding unit
open scoped ENNReal NNReal Topology
namespace HFM.Revised.Page45
open Evolution Remaining Numbered.Terminal Packing62
open Numbered hiding transverse
open ArXivV3.Details
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem normalized_mass_time_bound
    (m : ℝ → ℝ≥0∞) (E : ℝ → ℝ) (s t R M C : ℝ)
    (hR : 0 < R) (hM : 0 ≤ M) (hC : 0 ≤ C) (hst : s ≤ t)
    (hi : IntegrableOn E (Set.Icc s t)) (hE : ∀ u,0 ≤ E u)
    (hh : (∫⁻ u in Set.Icc s t,m u) ≤
      ENNReal.ofReal (6*R*M+M*(∫ u in s..t,E u)+C*M*(t-s))) :
    (∫⁻ u in Set.Icc s t,m u / ENNReal.ofReal R) ≤
      ENNReal.ofReal (6*M)+ENNReal.ofReal (M/R)*(∫⁻ u in Set.Icc s t,ENNReal.ofReal (E u))+
        ENNReal.ofReal (C*M/R*(t-s)) := by
  have hI : 0 ≤ ∫ u in s..t,E u := intervalIntegral.integral_nonneg hst (fun u _ => hE u)
  have heq : (∫⁻ u in Set.Icc s t,ENNReal.ofReal (E u)) =
      ENNReal.ofReal (∫ u in s..t,E u) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hE),
      integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hst]
  rw [heq]
  have ha : (6*R*M+M*(∫ u in s..t,E u)+C*M*(t-s))/R =
      6*M+(M/R)*(∫ u in s..t,E u)+(C*M/R*(t-s)) := by field_simp [ne_of_gt hR]
  calc
    _ = (∫⁻ u in Set.Icc s t,m u)/ENNReal.ofReal R := by
      simp only [div_eq_mul_inv]
      exact lintegral_mul_const' _ _ (by simp [ENNReal.ofReal_ne_zero_iff.mpr hR])
    _ ≤ ENNReal.ofReal (6*R*M+M*(∫ u in s..t,E u)+C*M*(t-s))/ENNReal.ofReal R := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_div_of_pos hR,ha,
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (div_nonneg hM hR.le)]

/-- FTC inequality on subintervals. Clip the measurable upper bound for
D before integrating it. Thus we need no joint measurability assumption
on D and no prior time-integral estimate for the singular interaction. -/
theorem integrate_mass (A E : ℝ → ℝ) (D : ℝ → ℝ≥0∞) (s t R M C : ℝ)
    (hst : s ≤ t) (hR : 0 < R) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hE : ∀ x, 0 ≤ E x) (hiE : IntegrableOn E (Icc s t))
    (ha : ∀ x ∈ Icc s t, ‖A x‖ ≤ 3*R*M)
    (h : ∀ x ∈ Icc s t, HasDerivAt A (deriv A x) x ∧
      D x < ⊤ ∧ (D x).toReal - M*(E x+C) ≤ deriv A x) :
    (∫⁻ x in Icc s t, D x / ENNReal.ofReal R) ≤
      ENNReal.ofReal (6*M)+ENNReal.ofReal (M/R)*(∫⁻ x in Icc s t,ENNReal.ofReal (E x))+
        ENNReal.ofReal (C*M/R*(t-s)) := by
  apply normalized_mass_time_bound D E s t R M C hR hM hC hst hiE hE
  let b := fun x => deriv A x + M*(E x+C)
  let d (n : ℕ) (x : ℝ) := min (max (b x) 0) (n:ℝ)
  have hm : AEMeasurable b (volume.restrict (Icc s t)) :=
    (measurable_deriv A).aemeasurable.add
      (aemeasurable_const.mul (hiE.aemeasurable.add aemeasurable_const))
  have hdm (n : ℕ) : AEMeasurable (d n) (volume.restrict (Icc s t)) :=
    (hm.max aemeasurable_const).min aemeasurable_const
  have hn (n : ℕ) (x : ℝ) : 0 ≤ d n x := le_min (le_max_right _ _) (Nat.cast_nonneg _)
  have hb (x : ℝ) (hx : x ∈ Icc s t) : (D x).toReal ≤ b x :=
    sub_le_iff_le_add.mp (h x hx).2.2
  have mono : Monotone (fun n : ℕ => fun x => ENNReal.ofReal (d n x)) :=
    fun i j hij x => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hij))
  have hs1 : (∫⁻ x in Icc s t, D x) ≤ ∫⁻ x in Icc s t, ⨆ n, ENNReal.ofReal (d n x) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with x hx
    obtain ⟨n,hx'⟩ := exists_nat_ge (max (b x) 0)
    apply le_iSup_of_le n
    change D x ≤ ENNReal.ofReal (d n x)
    unfold d
    rw [min_eq_left hx',← ENNReal.ofReal_toReal (h x hx).2.1.ne]
    exact ENNReal.ofReal_le_ofReal ((hb x hx).trans (le_max_left _ _))
  apply hs1.trans
  rw [lintegral_iSup' (fun n => (hdm n).ennreal_ofReal)
    (Eventually.of_forall fun x _ _ hij => mono hij x)]
  apply iSup_le
  intro n
  have hd : IntegrableOn (d n) (Icc s t) := by
    refine (integrableOn_const (C:=(n:ℝ)) measure_Icc_lt_top.ne).mono'
      (hdm n).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (hn _ _)]
    exact min_le_right _ _
  have der (x : ℝ) (hx : x ∈ Ioo s t) : d n x - M*(E x+C) ≤ deriv A x := by
    have hx' := Ioo_subset_Icc_self hx
    have hb0 : 0 ≤ b x := ENNReal.toReal_nonneg.trans (hb x hx')
    apply sub_le_iff_le_add.mpr
    change min (max (b x) 0) (n:ℝ) ≤ b x
    rw [max_eq_left hb0]
    exact min_le_left _ _
  have hh := First62ForAssembly.action_time_integral_bound A (deriv A) (d n) E s t R M C
    hst hM hC (fun x hx => (h x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (h x (Ioo_subset_Icc_self hx)).1) hd hiE der
    (ha s ⟨le_rfl,hst⟩) (ha t ⟨hst,le_rfl⟩)
  rw [← ofReal_integral_eq_lintegral_ofReal hd (Eventually.of_forall (hn n)),
     integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hst]
  exact ENNReal.ofReal_le_ofReal hh

#print axioms integrate_mass
end HFM.Revised.Page45

end

noncomputable section
open MeasureTheory Filter
open Set hiding unit
open scoped ENNReal NNReal Topology
namespace HFM.Revised.Page45
open Evolution Remaining Numbered.Terminal Packing62
open Numbered hiding transverse
open ArXivV3.Details
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- A countable exhaustion by closed subintervals of the interior.
Both endpoints are immaterial for the positive integral. -/
theorem exhaust_interior (s t : ℝ) (I : Set ℝ) (hi : Ioo s t ⊆ I) (hI : I ⊆ Icc s t)
    (m : ℝ → ℝ≥0∞) (B : ℝ≥0∞)
    (h : ∀ a b : ℝ, s < a → a ≤ b → b < t → (∫⁻ x in Icc a b, m x) ≤ B) :
    (∫⁻ x in I, m x) ≤ B := by
  have he : I =ᵐ[volume] Ioo s t := by
    filter_upwards [Ioo_ae_eq_Icc (μ:=volume) (a:=s) (b:=t)] with x hx
    exact propext ⟨fun hx' => Eq.mpr hx (hI hx'), fun hx' => hi hx'⟩
  rw [Measure.restrict_congr_set he]
  let J := {q : ℚ × ℚ // s < (q.1:ℝ) ∧ (q.1:ℝ) ≤ (q.2:ℝ) ∧ (q.2:ℝ) < t}
  let U : J → Set ℝ := fun q => Icc (q.val.1:ℝ) (q.val.2:ℝ)
  have hu : Ioo s t = ⋃ q, U q := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,hxa⟩ := exists_rat_btwn hx.1
      obtain ⟨b,hxb,hb⟩ := exists_rat_btwn hx.2
      exact mem_iUnion.mpr ⟨⟨(a,b),ha,hxa.le.trans hxb.le,hb⟩,hxa.le,hxb.le⟩
    · intro hx
      obtain ⟨q,hq⟩ := mem_iUnion.mp hx
      exact ⟨q.2.1.trans_le hq.1,hq.2.trans_lt q.2.2.2⟩
  have hd : Directed (· ⊆ ·) U := by
    intro q r
    let p : J := ⟨(min q.val.1 r.val.1,max q.val.2 r.val.2), by
      simp only [Rat.cast_min,Rat.cast_max]
      exact ⟨lt_min q.2.1 r.2.1,
        (min_le_left _ _).trans (q.2.2.1.trans (le_max_left _ _)), max_lt q.2.2.2 r.2.2.2⟩⟩
    refine ⟨p,?_,?_⟩
    · dsimp only [U,p]
      rw [Rat.cast_min,Rat.cast_max]
      exact Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)
    · dsimp only [U,p]
      rw [Rat.cast_min,Rat.cast_max]
      exact Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)
  rw [hu,setLIntegral_iUnion_of_directed _ hd]
  exact iSup_le fun q => h _ _ q.2.1 q.2.2.1 q.2.2.2

theorem whole_mass (A E : ℝ → ℝ) (D : ℝ → ℝ≥0∞) (s t R M C : ℝ)
    (hR : 0 < R) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (I : Set ℝ) (hi : Ioo s t ⊆ I) (hI : I ⊆ Icc s t)
    (hE : ∀ x, 0 ≤ E x) (hc : ContinuousOn E (Ioo s t))
    (ha : ∀ x ∈ Ioo s t, ‖A x‖ ≤ 3*R*M)
    (h : ∀ x ∈ Ioo s t, HasDerivAt A (deriv A x) x ∧
      D x < ⊤ ∧ (D x).toReal - M*(E x+C) ≤ deriv A x) :
    (∫⁻ x in I, D x / ENNReal.ofReal R) ≤
      ENNReal.ofReal (6*M)+ENNReal.ofReal (M/R)*(∫⁻ x in I,ENNReal.ofReal (E x))+
        ENNReal.ofReal (C*M/R*(t-s)) := by
  apply exhaust_interior s t I hi hI
  intro a b hsa hab hbt
  have hsub : Icc a b ⊆ Ioo s t := fun x hx => ⟨hsa.trans_le hx.1,hx.2.trans_lt hbt⟩
  apply (integrate_mass A E D a b R M C hab hR hM hC hE
    (hc.mono hsub).integrableOn_Icc (fun x hx => ha x (hsub hx)) (fun x hx => h x (hsub hx))).trans
  exact add_le_add
    (add_le_add le_rfl (mul_le_mul_right (lintegral_mono_set (hsub.trans hi)) _))
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))

#print axioms whole_mass
end HFM.Revised.Page45

end

noncomputable section
open MeasureTheory Filter
open Set hiding unit
open scoped ENNReal NNReal Topology
namespace HFM.Revised.Page45
open Evolution Remaining Numbered.Terminal Packing62
open Numbered hiding transverse
open ArXivV3.Details
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

open ArXivV3.Details.Mass

theorem active67 {W : Exponents} {f₀ T f} {Z : ClosedFlow T f₀ f} {C₀ F M B₀ : ℝ}
    (h₀ : InitialData W f₀) (A : Active W f₀ T f Z C₀ F M B₀) :
    ∃ L : ArXivV3.Scope.Active67 Z W.b C₀ F M B₀, L.labels = A.labels := by
  refine ⟨⟨A.labels,A.measurable.nullMeasurableSet,A.initial_envelope,?_,A.mass_bound,?_⟩,rfl⟩
  · rw [eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]
    refine essSup_le_of_ae_le _ ?_
    apply Eventually.of_forall
    intro q
    change ‖f₀ q‖ₑ ≤ ENNReal.ofReal F
    rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg (h₀.2.1 q)]
    exact ENNReal.ofReal_le_ofReal (A.initial_bound q)
  · intro t ht
    rw [eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]
    refine essSup_le_of_ae_le _ ?_
    apply Eventually.of_forall
    intro x
    exact (ofReal_norm _).symm.le.trans (ENNReal.ofReal_le_ofReal (A.remainder_bound t ht x))

/-- The regularity in the revised solution class supplies the hypotheses
on the full solution in the independent proof of (6.14). -/
theorem field_bounds {W : Exponents} {f₀ T f}
    (hf : LocalClassicalOn W .nonrelativistic f₀ T f) (hT : 0 ≤ T) :
    ArXivV3.Scope.Bounds T f :=
  ⟨hf.nonneg,hf.density_integrable,hf.field_integrable,
    hf.field_continuous T ⟨hT,le_rfl⟩,hf.field_bounded T ⟨hT,le_rfl⟩⟩

/-- The sign of the self-field and the residual field estimate imply the
lower bound on the force term in (6.14). -/
theorem source_lower (g f : Distribution) (t : ℝ) (X : Space)
    (D M C : ℝ) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hρ : Measurable (density g t)) (hInt : Integrable (density g t))
    (hn : ∀ x, 0 ≤ density g t x) (hd : ∀ x, density g t x ≤ D)
    (hm : (∫ y, density g t y) ≤ M)
    (hsrc : Integrable (fun y => density g t y * force f t X y))
    (hrem : ∀ y, ‖electricField f t y-electricField g t y‖ ≤ C) :
    -(M*(‖electricField f t X‖+C)) ≤ ∫ y, density g t y * force f t X y := by
  let r := density g t
  let e := ‖electricField f t X‖+C
  let q := fun y => r y*inner ℝ (unit (y-X)) (electricField g t y)
  obtain ⟨hqi,hpos⟩ := eq_6_15 (density g t) hρ hInt hn D hD hd X
  change Integrable q volume at hqi
  change 0 ≤ (∫ y, q y) at hpos
  have hlo (y : Space) : q y ≤ r y * force f t X y + r y * e := by
    have hi : inner ℝ (unit (y-X)) (electricField g t y) - force f t X y ≤ e := by
      unfold force
      rw [← inner_sub_right,show electricField g t y - (electricField f t y - electricField f t X)
        = electricField f t X - (electricField f t y - electricField g t y) by abel]
      exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (direction_le _)).trans
          ((norm_sub_le _ _).trans (add_le_add le_rfl (hrem _)))))
    unfold q
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left ((sub_le_iff_le_add'.mp hi)) (hn _)
  have ha := integral_mono hqi (hsrc.add (hInt.mul_const e)) hlo
  simp only [Pi.add_apply] at ha
  rw [integral_add hsrc (hInt.mul_const e), integral_mul_const] at ha
  have hb := mul_le_mul_of_nonneg_right hm (show 0 ≤ e by unfold e; positivity)
  change -(M*e) ≤ _
  linarith

#print axioms source_lower
end HFM.Revised.Page45

end

noncomputable section
open MeasureTheory Filter
open Set hiding unit
open scoped ENNReal NNReal Topology
namespace HFM.Revised.Page45
open Evolution Remaining Numbered.Terminal Packing62
open Numbered hiding transverse
open ArXivV3.Details
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

open ArXivV3.Details.Mass

theorem coefficients (b : ℝ) (hb : 3 < b) (C₀ F M B₀ : ℝ)
    (hC₀ : 0 ≤ C₀) (hF : 0 ≤ F) (hM : 0 ≤ M) (hB : 0 ≤ B₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : Exponents, W.b = b → ∀ f₀ T f,
      InitialData W f₀ → LocalClassicalOn W .nonrelativistic f₀ T f →
      ∀ Z : ClosedFlow T f₀ f, ∀ A : Active W f₀ T f Z C₀ F M B₀,
      ∀ P : ℝ, 2 ≤ P → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ∀ I : Set ℝ, Set.Ioo s t ⊆ I → I ⊆ Set.Icc s t →
      (∀ τ ∈ I, momentumIncrement Z.toOpen τ ≤ ENNReal.ofReal P) → ∀ z : Phase,
        let R := P+‖z.2‖
        let D := fun τ => massTransverse (activeLow A.toOpen P) τ
          (Z.toOpen.flow τ z).1 (Z.toOpen.flow τ z).2
        (∫⁻ τ in I, D τ / ENNReal.ofReal R) ≤
          ENNReal.ofReal (6*M) + ENNReal.ofReal (M/R) *
            (∫⁻ τ in I, ENNReal.ofReal ‖electricField f τ (Z.toOpen.flow τ z).1‖) +
            ENNReal.ofReal (C*M/R*(t-s)) ∧
        (∀ τ ∈ I,
          ENNReal.ofReal (‖electricField f τ (Z.toOpen.flow τ z).1‖/P) ≤
            ENNReal.ofReal (C*F+C/P) + ENNReal.ofReal C *
              (ENNReal.ofReal (F*logWeight P) * D τ / ENNReal.ofReal R)^(1/2 : ℝ)) := by
  obtain ⟨C,hC,hfirst⟩ := eq_6_13 b C₀ M B₀ hb hC₀ hM hB
  obtain ⟨K,hK,hsecond⟩ := eq_6_10 b hb C₀ F M B₀ hC₀ hF hM hB
  refine ⟨C+K,add_nonneg hC hK,?_⟩
  intro W hW f₀ T f h₀ hf Z A P hP s t hs hst ht I hI hi hQ z R D
  have hp : 0 < P := by linarith
  constructor
  · let g := activeLow A.toOpen P
    let E := fun u => ‖electricField f u (Z.toOpen.flow u z).1‖
    let a := actionTrace Z.toOpen g z
    have hT := hs.trans (hst.trans ht)
    have hbnd := field_bounds hf hT
    obtain ⟨L,hL⟩ := active67 h₀ A
    have hlaw := eq_6_14 ⟨h₀.1,h₀.2.1⟩ hbnd Z hF hM L P hP s t hs ht I hI hi hQ z
    dsimp only at hlaw
    rw [hL] at hlaw
    have hh (u : ℝ) (hu : u ∈ Ioo s t) : u ∈ times T :=
      ⟨hs.trans hu.1.le,hu.2.trans_le ht⟩
    have hcpos : ContinuousOn (fun u => (Z.toOpen.flow u z).1) (Ioo s t) := by
      intro u hu
      exact ((Z.toOpen.position u (hh u hu) z).mono
        (fun v hv => le_trans hs hv.1.le)).continuousWithinAt
    have hce : ContinuousOn E (Ioo s t) := by
      apply ContinuousOn.norm
      apply hbnd.field_continuous.comp (continuousOn_id.prodMk hcpos)
      intro u hu
      exact ⟨(hh u hu).1,(hh u hu).2.le⟩
    have hbase (u : ℝ) (hu : u ∈ Ioo s t) : ‖a u‖ ≤ 3*R*M := by
      rw [Real.norm_eq_abs]
      exact (hlaw.1 u (hI hu)).2
    apply whole_mass a E D s t R M (C+K) (by unfold R; positivity) hM
      (by positivity) I hI hi (fun u => norm_nonneg _) hce hbase
    intro u hu
    let X := (Z.toOpen.flow u z).1
    have hu' : u ∈ Icc 0 T := ⟨(hh u hu).1,(hh u hu).2.le⟩
    have hqu := hQ u (hI hu)
    have h14 : MassLaw Z.toOpen g z u := hlaw.2.1 u hu
    obtain ⟨hfin,hsrc,hder⟩ := h14
    have he : deriv a u = (D u).toReal + ∫ y, density g u y * force f u X y := hder.deriv
    refine ⟨hder.differentiableAt.hasDerivAt,hfin,?_⟩
    rw [he,sub_eq_add_neg]
    apply add_le_add le_rfl
    let S := A.labels ∩ {q : Phase | ‖q.2‖ ≤ P}
    have hS : MeasurableSet S := A.measurable.inter
      (isClosed_le continuous_snd.norm continuous_const).measurableSet
    obtain ⟨hm,hint,hmass⟩ := subpopulation_density_finite W f₀ T f h₀ Z C₀ F M B₀
      hM A S hS inter_subset_left u hu'
    obtain ⟨hm',hn,hbd,hsupp,_⟩ := active_low_raw_slice W f₀ T f h₀ Z C₀ F M B₀ hF A P hP u hu' hqu
    have hd := compact_raw_density_bound g u hm' hn F P hF hp.le hbd hsupp
    have hrem (y : Space) : ‖electricField f u y - electricField g u y‖ ≤ C+K :=
      (hfirst W hW f₀ T f h₀ hf Z F A P u hP hu' hqu y).trans (le_add_of_nonneg_right hK)
    exact source_lower g f u X (64*F*P^3) M (C+K) (by positivity) (by positivity)
      hm hint (fun y => (hd y).1) (fun y => (hd y).2) hmass hsrc hrem
  · intro τ hτ
    have hu := hi hτ
    apply (hsecond W hW f₀ T f h₀ hf Z A P hP τ τ (hs.trans hu.1) le_rfl (hu.2.trans ht)
      (fun u h => by rw [le_antisymm h.2 h.1]; exact hQ τ hτ) z τ ⟨le_rfl,le_rfl⟩).trans
    have hk : K ≤ C+K := by linarith
    exact add_le_add (ENNReal.ofReal_le_ofReal (add_le_add (mul_le_mul_of_nonneg_right hk hF)
      (div_le_div_of_nonneg_right hk hp.le))) (mul_le_mul' (ENNReal.ofReal_le_ofReal hk) le_rfl)

set_option maxHeartbeats 1200000 in
/-- Equations (6.9) and (6.10) with a single positive constant chosen
before the time horizon, solution, interval, P and target label. -/
theorem lemma_6_3 (b : ℝ) (hb : 3 < b) (C₀ F M B₀ : ℝ)
    (hC₀ : 0 ≤ C₀) (hF : 0 ≤ F) (hM : 0 ≤ M) (hB : 0 ≤ B₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : Exponents, W.b = b → ∀ f₀ T f,
      InitialData W f₀ → LocalClassicalOn W .nonrelativistic f₀ T f →
      ∀ Z : ClosedFlow T f₀ f, ∀ A : Active W f₀ T f Z C₀ F M B₀,
      ∀ P : ℝ, 2 ≤ P → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ∀ I : Set ℝ, Set.Ioo s t ⊆ I → I ⊆ Set.Icc s t →
      (∀ τ ∈ I, momentumIncrement Z.toOpen τ ≤ ENNReal.ofReal P) → ∀ z : Phase,
        let R := P+‖z.2‖
        let D := fun τ => massTransverse (activeLow A.toOpen P) τ
          (Z.toOpen.flow τ z).1 (Z.toOpen.flow τ z).2
        (∫⁻ τ in I, D τ / ENNReal.ofReal R) ≤
          ENNReal.ofReal C * (1 + ENNReal.ofReal (1/R) *
            (∫⁻ τ in I, ENNReal.ofReal ‖electricField f τ (Z.toOpen.flow τ z).1‖) +
            ENNReal.ofReal ((t-s)/R)) ∧
        (∀ τ ∈ I,
          ENNReal.ofReal (‖electricField f τ (Z.toOpen.flow τ z).1‖/P) ≤
            ENNReal.ofReal C * (1 +
              (ENNReal.ofReal (logWeight P) * D τ / ENNReal.ofReal R)^(1/2 : ℝ))) := by
  obtain ⟨K,hK,h⟩ := coefficients b hb C₀ F M B₀ hC₀ hF hM hB
  let C := 1 + 6*M + K*M + K*F + K + K*F^(1/2:ℝ)
  have hKM := mul_nonneg hK hM
  have hKF := mul_nonneg hK hF
  have hroot := mul_nonneg hK (Real.rpow_nonneg hF (1/2:ℝ))
  have h₁ : 6*M ≤ C := by unfold C; linarith
  have h₂ : K*M ≤ C := by unfold C; linarith
  have h₃ : K*F + K ≤ C := by unfold C; linarith
  have h₄ : K*F^(1/2:ℝ) ≤ C := by unfold C; linarith
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,?_⟩
  intro W hW f₀ T f h₀ hf Z A P hP s t hs hst ht I hI hi hQ z R D
  obtain ⟨ha,he⟩ := h W hW f₀ T f h₀ hf Z A P hP s t hs hst ht I hI hi hQ z
  have hp : 0 < P := by linarith
  have hR : 0 ≤ R := by unfold R; positivity
  constructor
  · apply ha.trans
    rw [mul_add, mul_add, mul_one, ← mul_assoc, ← ENNReal.ofReal_mul hc.le,
      ← ENNReal.ofReal_mul hc.le]
    refine add_le_add (add_le_add (ENNReal.ofReal_le_ofReal h₁) ?_) ?_
    · apply mul_le_mul' _ le_rfl
      apply ENNReal.ofReal_le_ofReal
      rw [← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (by linarith) hR
    · apply ENNReal.ofReal_le_ofReal
      rw [div_mul_eq_mul_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hst)) hR
  · intro τ hτ
    apply (he τ hτ).trans
    rw [mul_add, mul_one]
    apply add_le_add
    · apply ENNReal.ofReal_le_ofReal
      exact le_trans (add_le_add le_rfl (div_le_self hK (by linarith : 1 ≤ P))) h₃
    · rw [ENNReal.ofReal_mul hF, mul_assoc (ENNReal.ofReal F), mul_div_assoc,
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2),
          ENNReal.ofReal_rpow_of_nonneg hF (by norm_num : (0:ℝ) ≤ 1/2),
          ← mul_assoc, ← ENNReal.ofReal_mul hK]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal h₄) le_rfl

#print axioms lemma_6_3

end HFM.Revised.Page45

end

noncomputable section
open MeasureTheory Filter
open Set hiding unit
open scoped ENNReal NNReal Topology
namespace HFM.Revised.Page45
open Evolution Remaining Numbered.Terminal Packing62
open Numbered hiding transverse
open ArXivV3.Details
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem lintegral_sqrt_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : α → ℝ≥0∞) :
    (∫⁻ x, g x ^ (1/2 : ℝ) ∂μ) ≤
      (μ Set.univ)^(1/2 : ℝ) * (∫⁻ x, g x ∂μ)^(1/2 : ℝ) := by
  obtain ⟨q,hq,hqg,heq⟩ := exists_measurable_le_lintegral_eq μ
    (fun x => g x ^ (1/2 : ℝ))
  have hq2 : ∀ x, q x ^ (2 : ℝ) ≤ g x := by
    intro x
    have h := ENNReal.rpow_le_rpow (hqg x) (by norm_num : (0:ℝ) ≤ 2)
    simpa only [← ENNReal.rpow_mul, show (1/2:ℝ)*2 = 1 by norm_num,
      ENNReal.rpow_one] using h
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    (show Real.HolderConjugate (2:ℝ) 2 from Real.holderConjugate_iff.mpr (by norm_num))
    hq.aemeasurable (show AEMeasurable (fun _ : α => (1:ℝ≥0∞)) μ from measurable_const.aemeasurable)
  rw [heq]
  calc
    (∫⁻ x, q x ∂μ) ≤ (∫⁻ x, q x ^ (2:ℝ) ∂μ)^(1/2:ℝ) *
        (μ Set.univ)^(1/2:ℝ) := by simpa using hh
    _ ≤ (∫⁻ x, g x ∂μ)^(1/2:ℝ) * (μ Set.univ)^(1/2:ℝ) :=
      mul_le_mul_of_nonneg_right
        (ENNReal.rpow_le_rpow (lintegral_mono hq2) (by norm_num))
        (by positivity)
    _ = _ := mul_comm _ _


-- The scalar absorption in the proof of Lemma 6.3, with an explicit uniform constant.
-- Kept private: this is an internal proof step rather than a new paper assertion.
private theorem impulse_absorption (K M : ℝ) (hK : 0 ≤ K) (hM : 0 ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ τ L J : ℝ,
      0 ≤ τ → 1 ≤ L → 0 ≤ J → τ * L ≤ ε →
      J ≤ K * τ + K * Real.sqrt (τ * L * M * (1 + J + K * τ)) →
      J < 1 / 16 := by
  let ε : ℝ := 1 / (65536 * (K+1)^2 * (M+1))
  have hden : 0 < 65536 * (K+1)^2 * (M+1) := by positivity
  have he : 0 < ε := by dsimp [ε]; positivity
  refine ⟨ε, he, ?_⟩
  intro τ L J hτ hL hJ hsmall hbound
  have hτL : τ ≤ τ * L := by nlinarith
  have hτe : τ ≤ ε := hτL.trans hsmall
  have hunit : K ≤ (K+1)^2 := by nlinarith [sq_nonneg K]
  have hK2 : K^2 ≤ (K+1)^2 := by nlinarith
  have hM1 : 1 ≤ M+1 := by linarith
  have hεden : ε * (65536 * (K+1)^2 * (M+1)) = 1 := by
    dsimp [ε]; field_simp
  have hprod : 1 ≤ (K+1)^2 * (M+1) := by
    have : 1 ≤ (K+1)^2 := by nlinarith [sq_nonneg K]
    nlinarith
  have hε1 : ε ≤ 1 := by nlinarith
  have ha : K * τ ≤ 1 / 65536 := by
    have hu : K ≤ (K+1)^2 * (M+1) := by nlinarith
    have := mul_le_mul_of_nonneg_left hu he.le
    have := mul_le_mul_of_nonneg_left hτe hK
    nlinarith
  have hq : K^2 * (τ * L * M) ≤ 1 / 65536 := by
    have hu : K^2 * M ≤ (K+1)^2 * (M+1) := by nlinarith [sq_nonneg K]
    have ha := mul_le_mul_of_nonneg_left hsmall (mul_nonneg (sq_nonneg K) hM)
    have hb := mul_le_mul_of_nonneg_left hu he.le
    nlinarith
  let r := Real.sqrt (τ * L * M * (1+J+K*τ))
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = τ * L * M * (1+J+K*τ) := by
    dsimp [r]
    rw [Real.sq_sqrt]
    positivity
  have hscaled : (K*r)^2 ≤ (2+J)/65536 := by
    have hc : 0 ≤ τ * L * M := by positivity
    have hd := mul_le_mul_of_nonneg_left (show 1+J+K*τ ≤ 2+J by linarith) (mul_nonneg (sq_nonneg K) hc)
    have he' := mul_le_mul_of_nonneg_right hq (show 0 ≤ 2+J by positivity)
    nlinarith [sq_nonneg K]
  by_contra hfail
  have hj : 1/16 ≤ J := le_of_not_gt hfail
  have hk : 0 ≤ K*r := mul_nonneg hK hr0
  have hb : J ≤ 1/65536 + K*r := by
    dsimp [r]
    linarith [hbound, ha]
  have hhalf : J/2 ≤ K*r := by linarith
  have hsq := mul_self_le_mul_self (show 0 ≤ J/2 by positivity) hhalf
  have hjprod : 0 ≤ J*(J-1/16) := mul_nonneg hJ (by linarith)
  nlinarith


/-- Uniform short-interval impulse, based on the two new estimates. -/
theorem impulse (b : ℝ) (hb : 3 < b) (C₀ F M B₀ : ℝ)
    (hC₀ : 0 ≤ C₀) (hF : 0 ≤ F) (hM : 0 ≤ M) (hB : 0 ≤ B₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ W : Exponents, W.b = b → ∀ f₀ T f,
      InitialData W f₀ → LocalClassicalOn W .nonrelativistic f₀ T f →
      ∀ Z : ClosedFlow T f₀ f,
      Active W f₀ T f Z C₀ F M B₀ →
      ∀ P : ℝ, 2 ≤ P → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t < T →
      (∀ τ ∈ Set.Icc s t, momentumIncrement Z.toOpen τ ≤ ENNReal.ofReal P) →
      t-s ≤ ε/logWeight P → ∀ z : Phase,
        (∫⁻ τ in Set.Icc s t, ENNReal.ofReal ‖electricField f τ (Z.toOpen.flow τ z).1‖)
          < ENNReal.ofReal (P/8) := by
  obtain ⟨C,hC,hestimate⟩ := coefficients b hb C₀ F M B₀ hC₀ hF hM hB
  let K : ℝ := 10*(C+1)*(F+1)*(M+1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨ε,hε,habsorb⟩ := impulse_absorption K M hK hM
  refine ⟨ε,hε,?_⟩
  intro W hW f₀ T f h₀ hf Z A P hP s t hs hst ht hQ hshort z
  have hPpos : 0 < P := by linarith
  have hL : 1 ≤ logWeight P := by
    dsimp [logWeight]
    linarith [Real.log_nonneg (show 1 ≤ P by linarith)]
  have hLpos : 0 < logWeight P := by linarith
  have htime : ∀ u ∈ Set.Icc s t, u ∈ times T := by
    intro u hu
    exact ⟨le_trans hs hu.1, lt_of_le_of_lt hu.2 ht⟩
  have hcpos : ContinuousOn (fun u => (Z.toOpen.flow u z).1) (Set.Icc s t) := by
    intro u hu
    exact ((Z.toOpen.position u (htime u hu) z).mono
      (fun v hv => le_trans hs hv.1)).continuousWithinAt
  have hcfield : ContinuousOn (fun u => electricField f u (Z.toOpen.flow u z).1) (Set.Icc s t) := by
    apply (hf.field_continuous t ⟨le_trans hs hst,ht.le⟩).comp
      (continuousOn_id.prodMk hcpos)
    intro u hu
    exact ⟨le_trans hs hu.1,hu.2⟩
  let J : ℝ := (∫ u in Set.Icc s t, ‖electricField f u (Z.toOpen.flow u z).1‖) / P
  have hI : IntegrableOn (fun u => ‖electricField f u (Z.toOpen.flow u z).1‖) (Set.Icc s t) :=
    hcfield.norm.integrableOn_Icc
  have hJ : 0 ≤ J := div_nonneg (integral_nonneg (fun _ => norm_nonneg _)) hPpos.le
  have hscalar : J ≤ K*(t-s) + K*Real.sqrt
      ((t-s)*logWeight P*M*(1+J+K*(t-s))) := by
    have h62 := hestimate W hW f₀ T f h₀ hf Z A P hP s t hs hst ht.le (Icc s t) Ioo_subset_Icc_self Subset.rfl hQ z
    let μ : Measure ℝ := volume.restrict (Set.Icc s t)
    let D : ℝ → ℝ≥0∞ := fun u =>
      massTransverse (activeLow A.toOpen P) u (Z.toOpen.flow u z).1 (Z.toOpen.flow u z).2 /
        ENNReal.ofReal (P+‖z.2‖)
    let I : ℝ := ∫ u in Set.Icc s t, ‖electricField f u (Z.toOpen.flow u z).1‖
    have hIn : 0 ≤ I := integral_nonneg (fun _ => norm_nonneg _)
    have hIeq : (∫⁻ u, ENNReal.ofReal ‖electricField f u (Z.toOpen.flow u z).1‖ ∂μ) =
        ENNReal.ofReal I :=
      (ofReal_integral_eq_lintegral_ofReal hI
        (Filter.Eventually.of_forall (fun _ => norm_nonneg _))).symm
    have hμ : μ Set.univ = ENNReal.ofReal (t-s) := by simp [μ,Real.volume_Icc]
    have hD := h62.1
    change (∫⁻ u, D u ∂μ) ≤ _ at hD
    rw [hIeq] at hD
    have hroot : (∫⁻ u, (ENNReal.ofReal (F*logWeight P)*D u)^(1/2:ℝ) ∂μ) ≤
        (ENNReal.ofReal (t-s))^(1/2:ℝ) *
          (ENNReal.ofReal (F*logWeight P) * (∫⁻ u, D u ∂μ))^(1/2:ℝ) := by
      apply (lintegral_sqrt_le μ _).trans_eq
      rw [hμ,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hnorm : ENNReal.ofReal J ≤
        ENNReal.ofReal (C*F+C/P) * ENNReal.ofReal (t-s) +
          ENNReal.ofReal C *
            ((ENNReal.ofReal (t-s))^(1/2:ℝ) *
              (ENNReal.ofReal (F*logWeight P) * (∫⁻ u, D u ∂μ))^(1/2:ℝ)) := by
      have hpoint0 : (∫⁻ u, ENNReal.ofReal
          (‖electricField f u (Z.toOpen.flow u z).1‖/P) ∂μ) ≤
          ∫⁻ u, ENNReal.ofReal (C*F+C/P) + ENNReal.ofReal C *
            (ENNReal.ofReal (F*logWeight P) * massTransverse (activeLow A.toOpen P)
              u (Z.toOpen.flow u z).1 (Z.toOpen.flow u z).2 / ENNReal.ofReal (P+‖z.2‖))^(1/2:ℝ) ∂μ := by
        apply lintegral_mono_ae (μ := μ)
        filter_upwards [ae_restrict_mem measurableSet_Icc (μ := volume)] with u hu
        exact h62.2 u hu
      have hleft : (∫⁻ u, ENNReal.ofReal
          (‖electricField f u (Z.toOpen.flow u z).1‖/P) ∂μ) = ENNReal.ofReal J := by
        calc
          (∫⁻ u, ENNReal.ofReal (‖electricField f u (Z.toOpen.flow u z).1‖/P) ∂μ) =
              ∫⁻ u, ENNReal.ofReal ‖electricField f u (Z.toOpen.flow u z).1‖ /
                ENNReal.ofReal P ∂μ := by
            congr 1
            funext u
            exact ENNReal.ofReal_div_of_pos hPpos
          _ = ENNReal.ofReal P⁻¹ *
              ∫⁻ u, ENNReal.ofReal ‖electricField f u (Z.toOpen.flow u z).1‖ ∂μ := by
            calc
              _ = (∫⁻ u, ENNReal.ofReal ‖electricField f u (Z.toOpen.flow u z).1‖ *
                    (ENNReal.ofReal P)⁻¹ ∂μ) := by
                rfl
              _ = (∫⁻ u, ENNReal.ofReal ‖electricField f u (Z.toOpen.flow u z).1‖ ∂μ) *
                    (ENNReal.ofReal P)⁻¹ :=
                lintegral_mul_const' _ _
                  (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr hPpos))
              _ = _ := by rw [ENNReal.ofReal_inv_of_pos hPpos, mul_comm]
          _ = ENNReal.ofReal J := by
            rw [hIeq]
            calc
              ENNReal.ofReal P⁻¹ * ENNReal.ofReal I =
                  ENNReal.ofReal I / ENNReal.ofReal P := by
                rw [div_eq_mul_inv, ENNReal.ofReal_inv_of_pos hPpos, mul_comm]
              _ = ENNReal.ofReal (I/P) := (ENNReal.ofReal_div_of_pos hPpos).symm
              _ = ENNReal.ofReal J := rfl
      rw [hleft] at hpoint0
      have hpoint : ENNReal.ofReal J ≤ ∫⁻ u, ENNReal.ofReal (C*F+C/P) +
          ENNReal.ofReal C*(ENNReal.ofReal (F*logWeight P)*D u)^(1/2:ℝ) ∂μ := by
        simpa only [D, div_eq_mul_inv, mul_assoc] using hpoint0
      rw [lintegral_add_left measurable_const,lintegral_const,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hμ] at hpoint
      exact hpoint.trans (add_le_add_right
        (mul_le_mul_of_nonneg_left hroot (show 0 ≤ ENNReal.ofReal C from zero_le)) _)
    have hRpos : 0 < P+‖z.2‖ := by positivity
    have hRI : M/(P+‖z.2‖)*I ≤ M*J := by
      dsimp [J,I]
      have hdiv : M/(P+‖z.2‖) ≤ M/P :=
        div_le_div_of_nonneg_left hM hPpos (by nlinarith [norm_nonneg z.2])
      have := mul_le_mul_of_nonneg_right hdiv hIn
      have hPbound : M/P * (∫ u in Set.Icc s t, ‖electricField f u (Z.toOpen.flow u z).1‖) =
          M * ((∫ u in Set.Icc s t, ‖electricField f u (Z.toOpen.flow u z).1‖)/P) := by ring
      rw [hPbound] at this
      exact this
    have hRT : C*M/(P+‖z.2‖)*(t-s) ≤ C*M*(t-s) := by
      have hdiv : C*M/(P+‖z.2‖) ≤ C*M :=
        (div_le_self (mul_nonneg hC hM) (by linarith [norm_nonneg z.2]))
      exact mul_le_mul_of_nonneg_right hdiv (sub_nonneg.mpr hst)
    have hDbound : (∫⁻ u, D u ∂μ) ≤ ENNReal.ofReal (M*(6+J+C*(t-s))) := by
      apply hD.trans
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ M/(P+‖z.2‖)),
        ← ENNReal.ofReal_add (by positivity : 0 ≤ 6*M) (by positivity : 0 ≤ M/(P+‖z.2‖)*I),
        ← ENNReal.ofReal_add (by positivity : 0 ≤ 6*M + M/(P+‖z.2‖)*I)
          (by positivity : 0 ≤ C*M/(P+‖z.2‖)*(t-s))]
      apply ENNReal.ofReal_le_ofReal
      nlinarith
    -- All quantities on the RHS are now finite. Convert the explicit ENNReal
    -- bound to real arithmetic, then enlarge C,F and the numerical 6 by K.
    have hnormalized : J ≤ (C*F+C/P)*(t-s) + C*Real.sqrt
        ((t-s)*(F*logWeight P)*(M*(6+J+C*(t-s)))) := by
      have hprod : ENNReal.ofReal (F*logWeight P) * (∫⁻ u, D u ∂μ) ≤
          ENNReal.ofReal (F*logWeight P) * ENNReal.ofReal
            (M*(6+J+C*(t-s))) :=
        mul_le_mul_of_nonneg_left hDbound (show 0 ≤ ENNReal.ofReal (F*logWeight P) from zero_le)
      have hrootD := ENNReal.rpow_le_rpow hprod (by norm_num : (0:ℝ) ≤ 1/2)
      have hrootScale : (ENNReal.ofReal C * (ENNReal.ofReal (t-s))^(1/2:ℝ)) *
          (ENNReal.ofReal (F*logWeight P) * ∫⁻ u, D u ∂μ)^(1/2:ℝ) ≤
          (ENNReal.ofReal C * (ENNReal.ofReal (t-s))^(1/2:ℝ)) *
            (ENNReal.ofReal (F*logWeight P) * ENNReal.ofReal
              (M*(6+J+C*(t-s))))^(1/2:ℝ) :=
        mul_le_mul_of_nonneg_left hrootD (show 0 ≤ ENNReal.ofReal C * (ENNReal.ofReal (t-s))^(1/2:ℝ) from zero_le)
      have hh : ENNReal.ofReal J ≤ ENNReal.ofReal (C*F+C/P) * ENNReal.ofReal (t-s) +
          (ENNReal.ofReal C * (ENNReal.ofReal (t-s))^(1/2:ℝ)) *
            (ENNReal.ofReal (F*logWeight P) * ENNReal.ofReal
              (M*(6+J+C*(t-s))))^(1/2:ℝ) := by
        exact hnorm.trans (by
          simpa only [mul_assoc] using add_le_add_right hrootScale
            (ENNReal.ofReal (C*F+C/P) * ENNReal.ofReal (t-s)))
      have hform : ENNReal.ofReal J ≤ ENNReal.ofReal
          ((C*F+C/P)*(t-s) + C*Real.sqrt
            ((t-s)*(F*logWeight P)*(M*(6+J+C*(t-s))))) := by
        have hconvert : ENNReal.ofReal
            ((C*F+C/P)*(t-s) + C*Real.sqrt
              ((t-s)*(F*logWeight P)*(M*(6+J+C*(t-s))))) =
            ENNReal.ofReal (C*F+C/P) * ENNReal.ofReal (t-s) +
            (ENNReal.ofReal C * ENNReal.ofReal (t-s)^(1/2:ℝ)) *
              (ENNReal.ofReal (F*logWeight P) * ENNReal.ofReal
                (M*(6+J+C*(t-s))))^(1/2:ℝ) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by positivity : 0 ≤ C*F+C/P),
            ENNReal.ofReal_mul hC, Real.sqrt_eq_rpow,
            ← ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ (t-s)*(F*logWeight P)*(M*(6+J+C*(t-s)))) (by norm_num : 0 ≤ (1/2:ℝ)),
            ENNReal.ofReal_mul (by positivity : 0 ≤ (t-s)*(F*logWeight P)),
            ENNReal.ofReal_mul (sub_nonneg.mpr hst)]
          simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1/2:ℝ)), mul_assoc]
        rw [hconvert]
        exact hh
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hform
    have hcoeff : C*F+C/P ≤ K := by
      have hcdiv : C/P ≤ C := div_le_self hC (by linarith)
      dsimp [K]
      nlinarith [mul_nonneg hC hF,mul_nonneg hC hM,mul_nonneg hF hM,
        mul_nonneg (mul_nonneg hC hF) hM]
    have hsqrt : C*Real.sqrt ((t-s)*(F*logWeight P)*(M*(6+J+C*(t-s)))) ≤
        K*Real.sqrt ((t-s)*logWeight P*M*(1+J+K*(t-s))) := by
      have hCK : C ≤ K := by
        dsimp [K]
        nlinarith [mul_nonneg hC hF, mul_nonneg hC hM, mul_nonneg hF hM,
          mul_nonneg (mul_nonneg hC hF) hM]
      have hKF : C^2*(6*F) ≤ K^2 := by
        have hrF : Real.sqrt (6*F) ≤ 3*(F+1) := by
          rw [Real.sqrt_le_iff]
          constructor
          · positivity
          · nlinarith [sq_nonneg F]
        have hcr : C*Real.sqrt (6*F) ≤ K := by
          dsimp [K]
          calc
            C*Real.sqrt (6*F) ≤ (C+1)*(3*(F+1)) := by
              exact mul_le_mul (by linarith : C ≤ C+1) hrF
                (Real.sqrt_nonneg _) (by positivity)
            _ ≤ 10*(C+1)*(F+1)*(M+1) := by
              have hcf : 0 ≤ (C+1)*(F+1) := by positivity
              nlinarith [mul_nonneg hcf hM]
        have hsq := mul_self_le_mul_self (show 0 ≤ C*Real.sqrt (6*F) by positivity) hcr
        have hrootSq : Real.sqrt (6*F)^2 = 6*F := Real.sq_sqrt (by positivity)
        nlinarith [hsq]
      have hinside : 6+J+C*(t-s) ≤ 6*(1+J+K*(t-s)) := by
        nlinarith [mul_le_mul_of_nonneg_right hCK (sub_nonneg.mpr hst)]
      have hnon : 0 ≤ (t-s)*logWeight P*M := by positivity
      have hi := mul_le_mul_of_nonneg_left hinside (mul_nonneg (sq_nonneg C)
        (mul_nonneg hnon hF))
      have hk := mul_le_mul_of_nonneg_right hKF
        (mul_nonneg hnon (show 0 ≤ 1+J+K*(t-s) by positivity))
      have hsq : (C*Real.sqrt ((t-s)*(F*logWeight P)*(M*(6+J+C*(t-s)))))^2 ≤
          (K*Real.sqrt ((t-s)*logWeight P*M*(1+J+K*(t-s))))^2 := by
        rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
        have hfactor : C^2*(t-s)*(F*logWeight P)*M*(6+J+C*(t-s)) ≤
            K^2*((t-s)*logWeight P*M*(1+J+K*(t-s))) := by
          calc
            C^2*(t-s)*(F*logWeight P)*M*(6+J+C*(t-s)) ≤
                C^2*(t-s)*(F*logWeight P)*M*(6*(1+J+K*(t-s))) := by
              gcongr
            _ = (t-s)*logWeight P*M*(C^2*(6*F))*(1+J+K*(t-s)) := by ring
            _ ≤ (t-s)*logWeight P*M*(K^2)*(1+J+K*(t-s)) := by
              gcongr
            _ = K^2*((t-s)*logWeight P*M*(1+J+K*(t-s))) := by ring
        convert hfactor using 1; ring
      have hleftnon : 0 ≤ C*Real.sqrt ((t-s)*(F*logWeight P)*(M*(6+J+C*(t-s)))) := by positivity
      have hrightnon : 0 ≤ K*Real.sqrt ((t-s)*logWeight P*M*(1+J+K*(t-s))) := by positivity
      nlinarith [Real.sqrt_nonneg ((t-s)*(F*logWeight P)*(M*(6+J+C*(t-s)))),
        Real.sqrt_nonneg ((t-s)*logWeight P*M*(1+J+K*(t-s)))]
    calc
      J ≤ (C*F+C/P)*(t-s) + C*Real.sqrt
          ((t-s)*(F*logWeight P)*(M*(6+J+C*(t-s)))) := hnormalized
      _ ≤ K*(t-s) + K*Real.sqrt
          ((t-s)*logWeight P*M*(1+J+K*(t-s))) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_right hcoeff (sub_nonneg.mpr hst)) hsqrt
      _ = K*(t-s) + K*Real.sqrt
          ((t-s)*logWeight P*M*(1+J+K*(t-s))) := by ring
  have hτ : (t-s)*logWeight P ≤ ε := (le_div_iff₀ hLpos).mp hshort
  have hj := habsorb (t-s) (logWeight P) J (sub_nonneg.mpr hst) hL hJ hτ hscalar
  have hi : (∫ u in Set.Icc s t, ‖electricField f u (Z.toOpen.flow u z).1‖) < P/8 := by
    have hj' : J < 1/8 := by linarith
    dsimp [J] at hj'
    have := (div_lt_iff₀ hPpos).mp hj'
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall (fun _ => norm_nonneg _))]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < P/8)).2 hi

#print axioms impulse

end HFM.Revised.Page45

end

noncomputable section
open MeasureTheory Filter
open Set hiding unit
open scoped ENNReal NNReal Topology
namespace HFM.Revised.Page45
open Evolution Remaining Numbered.Terminal Packing62
open Numbered hiding transverse
open ArXivV3.Details
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

open NRAssembly.Active64 RevisedReplay _root_.HFM.MinimalKernelPort

theorem proposition_6_4 (b : ℝ) (hb : 3 < b) (C₀ F M B₀ T : ℝ)
    (hC₀ : 0 ≤ C₀) (hF : 0 ≤ F) (hM : 0 ≤ M) (hB : 0 ≤ B₀) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : Exponents, W.b = b → ∀ f₀ f,
      InitialData W f₀ → LocalClassicalOn W .nonrelativistic f₀ T f →
      ∀ Z : ClosedFlow T f₀ f, Active W f₀ T f Z C₀ F M B₀ →
      momentumIncrement Z.toOpen T ≤ ENNReal.ofReal C := by
  obtain ⟨ε,hε,himp⟩ := impulse
    b hb C₀ F M B₀ hC₀ hF hM hB
  obtain ⟨N,hN⟩ := reciprocal_log_dyadic_diverges_revised 4 ε (by norm_num) hε T
  let C := dyadic_revised 4 N
  have hC : 0 < C := by dsimp [C,dyadic_revised]; positivity
  refine ⟨C,hC,?_⟩
  intro W hW f₀ f h₀ hf Z A
  have hl := open_to_value_local W _ f₀ T f (closed_to_open W _ f₀ T hT f hf)
  have hbound (r : ℝ) (hr : r ∈ times T) : momentumIncrement Z.toOpen r ≤ ENNReal.ofReal C :=
    «HFM.Evolution.Remaining.NRAssembly.Active64.finite_bound_revised» hl Z.toOpen r ε hr.1 hr.2 hε
      (himp W hW f₀ T f h₀ hf Z A) N (hr.2.trans hN)
  refine iSup_le fun z => iSup_le fun t => ENNReal.ofReal_le_ofReal ?_
  have hall : ∀ r ∈ Set.Ico (0:ℝ) T, ‖(Z.toOpen.flow r z).2-z.2‖ ≤ C := by
    intro r hr
    apply (ENNReal.ofReal_le_ofReal_iff hC.le).mp
    apply le_trans _ (hbound r hr)
    apply le_iSup_of_le z
    exact le_iSup (fun u : Set.Icc (0:ℝ) r => ENNReal.ofReal ‖(Z.toOpen.flow u z).2-z.2‖) ⟨r,hr.1,le_rfl⟩
  have hc := ((Z.momentum_continuous z).sub (continuousOn_const (c := z.2))).norm
  rw [← closure_Ico hT.ne] at hc
  exact le_on_closure hall hc continuousOn_const (by rw [closure_Ico hT.ne]; exact t.property)

#print axioms proposition_6_4

end HFM.Revised.Page45

end

noncomputable section
open MeasureTheory Filter
open Set hiding unit
open scoped ENNReal NNReal Topology
namespace HFM.Revised.Page45
open Evolution Remaining Numbered.Terminal Packing62
open Numbered hiding transverse
open ArXivV3.Details
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

open NRAssembly.Active64 RevisedReplay _root_.HFM.MinimalKernelPort
open V3Local.Exterior

private theorem value_estimates (W : Exponents) (a : Phase → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hv : ∀ z, |a z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) (z : Phase) :
    a z ≤ B * HFM.momentumWeight W.legacy z.2 ∧ a z ≤ B := by
  have hx : spatialWeight W z.1 ≤ 1 := by
    simpa [HFM.spatialWeight,Exponents.legacy,spatialWeight] using
      spatial_weight_le_one_revised W.legacy z.1
  have hp : 0 ≤ momentumWeight W z.2 := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hbr : 1 ≤ gamma z.2 := by
    unfold gamma bracket
    exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith [sq_nonneg ‖z.2‖])
  have hw : momentumWeight W z.2 ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hbr (by linarith [W.b_gt])
  have he := ((le_abs_self _).trans (hv z)).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hB hx) hp)
  exact ⟨he, he.trans (mul_le_of_le_one_right hB hw)⟩

theorem bounded_Q_of_finite_mass (W : Exponents) (a : Phase → ℝ) (ha : InitialData W a)
    (hm : (∫⁻ z : Phase, ENNReal.ofReal (a z)) < ⊤)
    (T : ℝ) (u : Distribution) (hu : LocalClassicalOpen W .nonrelativistic a T u)
    (Z : Characteristics .nonrelativistic T a u) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ times T, momentumIncrement Z s ≤ ENNReal.ofReal L := by
  obtain ⟨B,hB,hv⟩ := ha.2.2.1
  let M := (∫⁻ z : Phase, ENNReal.ofReal (a z)).toReal
  obtain ⟨ε,hε,himp⟩ := impulse W.b W.b_gt B B M 0 hB hB ENNReal.toReal_nonneg le_rfl
  obtain ⟨N,hN⟩ := reciprocal_log_dyadic_diverges_revised 4 ε (by norm_num) hε T
  have hl := open_to_value_local W _ a T u hu
  refine ⟨dyadic_revised 4 N,by dsimp [dyadic_revised]; positivity,?_⟩
  intro s hs
  refine «HFM.Evolution.Remaining.NRAssembly.Active64.finite_bound_revised»
    hl Z s ε hs.1 hs.2 hε ?_ N (hs.2.trans hN)
  intro P hP c d hc hcd hd hQ hshort z
  obtain ⟨S,hS,hST⟩ := exists_between hd
  let Y := V3Local.Submission.restrictFlow Z S hST
  let A : Active W a S u Y B B M 0 := {
    labels := Set.univ
    measurable := MeasurableSet.univ
    initial_envelope := fun w => by
      rw [indicator_of_mem (Set.mem_univ w)]
      exact (value_estimates W a B hB hv w).1
    initial_bound := fun w => (value_estimates W a B hB hv w).2
    mass_bound := by simp [M,ENNReal.ofReal_toReal hm.ne]
    remainder_bound := by
      intro t ht x
      have he : population Y.toOpen Set.univ t = u t := by
        funext w
        simpa [population] using (Y.transport t ht ((Y.toOpen.flow t).symm w)).symm
      unfold electricField density
      rw [he,sub_self,norm_zero] }
  have hvS := open_restrict_closed W _ a S T ((hc.trans hcd).trans hS.le) hST u hu
  exact himp W rfl a S u ha hvS Y A P hP c d hc hcd hS hQ hshort z

/-- Finite mass is used only for an individual approximation. -/
theorem finite_mass_global (W : Exponents) (a : Phase → ℝ) (ha : InitialData W a)
    (hm : (∫⁻ z : Phase, ENNReal.ofReal (a z)) < ⊤) :
    ∃ u, GlobalClassical W .nonrelativistic a u := by
  rcases V3Page44.proposition_6_2 W a ha with ⟨u,hu,_⟩ | ⟨T,u,hu,hmax,_⟩
  · exact ⟨u,hu⟩
  · obtain ⟨Z,_⟩ := OpenFlow.classical_characteristics W _ a T u hu
    obtain ⟨L,hL,hq⟩ := bounded_Q_of_finite_mass W a ha hm T u hu Z
    exact (hmax (V3Page44.extend W a ha T u hu Z L hL hq)).elim


/-- Formula (6.31) for all real radii and every observation time S < T.
The bound precedes the data, N, T, solution and flow. -/
theorem eq_6_31 (W : Exponents) (χ : Cutoff) (B S : ℝ) (hB : 0 ≤ B) (hS : 0 < S) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : Phase → ℝ, InitialData W g →
      (∀ z, |g z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
      ∀ N : ℝ, 1 ≤ N → ∀ (T : ℝ), S < T → ∀ f : Distribution,
      LocalClassicalOpen W .nonrelativistic (truncatedData χ g N) T f →
      ∀ Z : Characteristics .nonrelativistic T (truncatedData χ g N) f,
        momentumIncrement Z S ≤ ENNReal.ofReal C := by
  obtain ⟨F,hF,hev⟩ := V3Local.Exterior.lemma_6_5 W χ B S hB hS
  obtain ⟨R,_,M,hM,h⟩ := hev.exists
  obtain ⟨C,hC,hq⟩ := HFM.Revised.Page45.proposition_6_4 W.b W.b_gt B B M F S hB hB hM hF.le hS
  refine ⟨C,hC,?_⟩
  intro g hg he N hN T hST f hf Z
  let a := truncatedData χ g N
  let A := activeLabels Z S R
  have ha := spatial_cutoff_initial W χ g hg N hN
  have hvalue (z : Phase) :=
    value_estimates W a B hB (fun w => (eq_6_26 W χ g hg B he N hN w).2.2) z
  have hA := active_labels_measurable_revised Z S R hS.le hST
  obtain ⟨hcore,hm⟩ := h g hg he
  obtain ⟨hZ,hrem⟩ := hm N hN T hST f hf Z
  let d : Active W a S f (V3Local.Submission.restrictFlow Z S hST) B B M F := {
    labels := A
    measurable := hA
    initial_envelope := by
      intro z
      by_cases hz : z ∈ A
      · rw [indicator_of_mem hz]
        exact (hvalue z).1
      rw [indicator_of_notMem hz]
      exact mul_nonneg hB (by unfold momentumWeight gamma bracket; positivity)
    initial_bound := fun z => (hvalue z).2
    mass_bound := by
      rw [indicator_mass a A hA]
      exact hZ.trans hcore
    remainder_bound := by
      intro t ht x
      have hh := «HFM.Evolution.Remaining.NRAssembly.Active64.population_field_split_revised»
        (revised_to_value_initial W a ha) (open_to_value_local W _ _ _ _ hf)
        Z A hA t ⟨ht.1,ht.2.trans_lt hST⟩ x
      rw [V3Local.Submission.restrict_population Z S hST A]
      rw [hh,add_sub_cancel_left]
      exact hrem t ht x }
  rw [V3Local.Submission.restrict_increment Z S hST]
  exact hq W rfl a f ha (open_restrict_closed W _ a S T hS.le hST f hf) _ d

theorem approximants (W : Exponents) (χ : Cutoff) (a : Phase → ℝ) (ha : InitialData W a)
    (R : ℝ) (hR : 0 < R) (r : ℕ → ℝ) (hr : ∀ n, 1 ≤ r n) :
    ∃ f : ℕ → Distribution,
      (∀ n, GlobalClassical W .nonrelativistic (truncatedData χ a (r n)) (f n)) ∧
      V3Chain.QBound R (fun n => truncatedData χ a (r n)) f := by
  obtain ⟨B,hB,hv⟩ := ha.2.2.1
  obtain ⟨C,hC,h⟩ := HFM.Revised.Page45.eq_6_31 W χ B R hB hR
  choose f hf using fun n => finite_mass_global W _
    (spatial_cutoff_initial W χ a ha (r n) (hr n)) (V3Chain.spatial_finite_mass W χ a ha (r n) (hr n))
  refine ⟨f,hf,C,hC.le,?_⟩
  intro n
  obtain ⟨Z,_⟩ := OpenFlow.classical_characteristics W _ _ (R+1) (f n)
    (global_open_restrict (hf n) _ (by linarith))
  exact ⟨Z,h a ha hv _ (hr n) _ (by linarith : R < R+1) (f n)
    (global_open_restrict (hf n) _ (by linarith)) Z⟩

/-- On each finite horizon, the solution is a subsequential limit of
solutions with the actual single spatial cutoff χ(|x|/(n+1)). -/
theorem spatial_limit (W : Exponents) (χ : Cutoff) (a : Phase → ℝ) (ha : InitialData W a)
    (R : ℝ) (hR : 0 < R) :
    ∃ f : ℕ → Distribution,
      (∀ n : ℕ, GlobalClassical W .nonrelativistic (truncatedData χ a ((n:ℝ)+1)) (f n)) ∧
      V3Chain.QBound R (fun n => truncatedData χ a ((n:ℝ)+1)) f ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Distribution,
        LocalClassicalOn W .nonrelativistic a R g ∧
        V3Single.Limits R (fun n => truncatedData χ a ((φ n:ℝ)+1)) (fun n => f (φ n)) a g := by
  have hN (n : ℕ) : 1 ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have htop : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  obtain ⟨f,hf,hq⟩ := approximants W χ a ha R hR _ hN
  exact ⟨f,hf,hq,V3Page44.lemma_6_6 W χ a ha R hR _ hN htop f hf hq⟩

/-- The complete nonrelativistic conclusion through the spatial sequence. -/
theorem nr_global (W : Exponents) (a : Phase → ℝ) (ha : InitialData W a) :
    ∃ f : Distribution, GlobalClassical W .nonrelativistic a f ∧
      ∀ g : Distribution, GlobalClassical W .nonrelativistic a g →
        ∀ t, 0 ≤ t → ∀ z, g t z = f t z := by
  obtain ⟨χ⟩ := MainChain.cutoff_exists
  apply global_of_open_solutions W .nonrelativistic a ha
  intro S hS
  obtain ⟨_,_,_,_,_,g,hg,_⟩ := spatial_limit W χ a ha (S+1) (by linarith)
  exact ⟨S+1,by linarith,g,closed_to_open W _ a _ (by linarith) g hg⟩


theorem both : GlobalWellPosedness := by
  intro W d a ha
  cases d with
  | relativistic => exact ArXivV3.Page41.rvp_global W a ha
  | nonrelativistic => exact nr_global W a ha

#print axioms nr_global
#print axioms both

end HFM.Revised.Page45

namespace ArXivV3.Paper
/-- One signature for both repulsive systems. This path goes through both
local regularizations, (4.39), (5.5), (5.16), the estimates on pp. 45–46,
the first hitting time and the limit of the spatially truncated solutions. -/
theorem theorem_1_1_pages :
    ∀ a b : ℝ, 1 < a → 3 < b → ∀ u : Z → ℝ, Data a b u →
      ∀ rel : Bool, ∃! f : ℝ≥0 → Z → ℝ, ∀ T : ℝ, 0 < T → Slab a b rel u T (futureValues f) :=
  future_iff.mpr (statement_iff.mpr HFM.Revised.Page45.both)

#print axioms theorem_1_1_pages
end ArXivV3.Paper

end
