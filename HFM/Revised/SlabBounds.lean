import HFM.Revised.Closure
import HFM.Revised.ValueProvider
import HFM.Revised.DensityRegular
import HFM.Revised.Coefficient
import HFM.Revised.LogGradient
noncomputable section
open MeasureTheory
namespace HFM.Revised
open HFM.Evolution HFM.F03Field
theorem quantitative_log_inputs
    (W : Exponents) (d : Dynamics) (S B G Q : ℝ)
    (hS : 0 ≤ S) (hB : 0 ≤ B) (hG : 0 ≤ G) (hQ : 0 ≤ Q) :
    ∃ A L K : ℝ, 1 ≤ A ∧ 0 ≤ L ∧ 0 ≤ K ∧
      ∀ (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution),
      HFM.InitialData W.legacy f₀ → S < T →
      (∀ z, |f₀ z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
      (∀ z, ‖fderiv ℝ f₀ z‖ ≤ G) →
      LocalClassical W.legacy d f₀ T f →
      ∀ Z : Characteristics d T f₀ f, IncrementBound Z S Q →
      let D := fun t : ℝ => A * Real.exp (L *
        (t + ∫ u in (0 : ℝ)..t, ContinuationAux.fieldGradientSup T f u))
      (∀ t ∈ Set.Icc (0 : ℝ) S, 1 ≤ D t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) S, ∀ z, ‖fderiv ℝ (f t) z‖ ≤ G * D t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) S,
        ContinuationAux.fieldGradientSup T f t ≤ K * (1 + Real.log (D t))) := by
  obtain ⟨M,hM,hvalue⟩ := uniform_value_envelope_of_increment W d S B Q hS hB hQ
  obtain ⟨R,hR,hdensity⟩ := uniform_density_field_of_increment W d S B Q hS hB hQ
  obtain ⟨P,hP,hcoeff⟩ := unweighted_derivative_integral_coefficient S hS
  have ha : 1 < HFM.F05.densityExponent W.legacy := by
    have hh : 1 < min W.legacy.a 3 := lt_min W.a_gt (by norm_num)
    dsimp [HFM.F05.densityExponent]
    linarith
  let V : Weights := ⟨HFM.F05.densityExponent W.legacy,W.b,0,ha,W.b_gt,le_rfl⟩
  obtain ⟨K,hK,hlog⟩ := instantaneous_unweighted_log_bound W.b W.b_gt V M R G hM hR hG
  refine ⟨1+S,P,K,by linarith,hP.le,hK,?_⟩
  intro f₀ T f h₀ hST hinit hgrad hf Z hinc
  let b := ContinuationAux.fieldGradientSup T f
  obtain ⟨hb,hbn,hDb,hbi⟩ := ContinuationAux.fieldGradientSup_measurable_locally_integrable W.legacy d f₀ T f hf
  have htime (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) S) : t ∈ times T := ⟨ht.1,ht.2.trans_lt hST⟩
  have hbb (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) S) : 0 ≤ b t := hbn t (htime t ht)
  have hint (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) S) : IntervalIntegrable b volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2 (hbi t (htime t ht))
  have hDge (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) S) :
      1 ≤ (1+S)*Real.exp (P*(t+∫ u in (0:ℝ)..t,b u)) := by
    have hi : 0 ≤ ∫ u in (0:ℝ)..t,b u :=
      intervalIntegral.integral_nonneg ht.1 (fun u hu => hbb u ⟨hu.1,hu.2.trans ht.2⟩)
    have he : 1 ≤ Real.exp (P*(t+∫ u in (0:ℝ)..t,b u)) := Real.one_le_exp_iff.2 (mul_nonneg hP.le (add_nonneg ht.1 hi))
    nlinarith
  have hder := hcoeff W.legacy d f₀ T f hf G R hG hR h₀.1 hgrad hST
    (fun u hu x => (hdensity f₀ T f h₀ hST hinit hf Z hinc u hu x).2.2)
    b hbb hint (fun u hu => hDb u (htime u hu))
  refine ⟨hDge,?_,?_⟩
  · intro t ht z
    simpa [mul_assoc,mul_comm,mul_left_comm] using hder t ht z
  · intro t ht
    have hc : ContDiff ℝ 1 (f t) := hf.c1.comp_contDiff
      (contDiff_const.prodMk contDiff_id) (fun _ => htime t ht)
    have hd := ContinuationAux.legacy_density_C1_and_bdd W.legacy d f₀ T f hf t (htime t ht)
    have hρ : DensityControl V R (density (fun _ => f t) 0) := by
      refine ⟨hR,hd.1,?_,hd.2⟩
      intro x
      simpa [density,HFM.spatialWeight,V] using
        (hdensity f₀ T f h₀ hST hinit hf Z hinc t ht x).1
    have hmom (x p : Space) : |f t (x,p)| ≤ M*gamma p^(-W.b) := by
      have hv := (hvalue f₀ T f h₀ hST hinit hf Z hinc t ht (x,p)).1
      have hs (y : Space) : spatialWeight W y ≤ 1 := by
        have hh : 1 ≤ bracket y := by
          unfold bracket
          rw [Real.le_sqrt (by norm_num) (by positivity)]
          nlinarith [sq_nonneg ‖y‖]
        exact Real.rpow_le_one_of_one_le_of_nonpos hh (by linarith [W.a_gt])
      cases d with
      | relativistic =>
        have hh := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM (hs x))
          (Real.rpow_nonneg (show 0 ≤ gamma p from Real.sqrt_nonneg _) (-W.b))
        exact hv.trans (by simpa [solutionWeight,momentumWeight,mul_assoc] using hh)
      | nonrelativistic =>
        have hh := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM (hs (x-t • p)))
          (Real.rpow_nonneg (show 0 ≤ gamma p from Real.sqrt_nonneg _) (-W.b))
        exact hv.trans (by simpa [solutionWeight,momentumWeight,mul_assoc] using hh)
    have hz := hlog (f t) _ (hDge t ht) hc hmom
      (fun z => by simpa [mul_assoc,mul_comm,mul_left_comm] using hder t ht z) hρ
    rw [ContinuationAux.fieldGradientSup,if_pos (htime t ht)]
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    exact hz x
theorem unweighted_flow_log_majorant
    (W : Exponents) (d : Dynamics) (S B G Q : ℝ)
    (hS : 0 ≤ S) (hB : 0 ≤ B) (hG : 0 ≤ G) (hQ : 0 ≤ Q) :
    ∃ A L K : ℝ, 1 ≤ A ∧ 0 ≤ L ∧ 0 ≤ K ∧
      ∀ (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution),
      HFM.InitialData W.legacy f₀ → S < T →
      (∀ z, |f₀ z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
      (∀ z, ‖fderiv ℝ f₀ z‖ ≤ G) →
      LocalClassical W.legacy d f₀ T f →
      ∀ Z : Characteristics d T f₀ f, IncrementBound Z S Q →
      let D := fun t : ℝ => A * Real.exp (L *
        (t + ∫ u in (0 : ℝ)..t, ContinuationAux.fieldGradientSup T f u))
      (∀ t ∈ Set.Icc (0 : ℝ) S, ∀ z,
        ‖fderiv ℝ (f t) z‖ ≤ G * D t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) S,
        ContinuationAux.fieldGradientSup T f t ≤ K * (1 + Real.log (D t))) ∧
      (∀ R ∈ Set.Icc (0 : ℝ) S, AbsolutelyContinuousOnInterval D 0 R) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) S),
        deriv D t ≤ L * (1 + K) * D t * (1 + Real.log (D t))) := by
  obtain ⟨A,L,K,hA,hL,hK,hinputs⟩ := quantitative_log_inputs W d S B G Q hS hB hG hQ
  refine ⟨A,L,K,hA,hL,hK,?_⟩
  intro f₀ T f h₀ hST hinit hgrad hf Z hinc
  obtain ⟨hD,hgradD,hlogD⟩ := hinputs f₀ T f h₀ hST hinit hgrad hf Z hinc
  obtain ⟨hb,hbn,hdom,hbi⟩ := ContinuationAux.fieldGradientSup_measurable_locally_integrable W.legacy d f₀ T f hf
  have hsT : S ∈ times T := ⟨hS,hST⟩
  have hclosure := integral_exp_closure S A L K hS hA hL hK
    (ContinuationAux.fieldGradientSup T f) (hbi S hsT)
    (fun t ht => hbn t ⟨ht.1,ht.2.trans_lt hST⟩) hlogD
  exact ⟨hgradD,hlogD,hclosure.1,hclosure.2⟩
theorem uniform_slab_apriori
    (W : Exponents) (d : Dynamics) (S B G Q : ℝ)
    (hS : 0 ≤ S) (hB : 0 ≤ B) (hG : 0 ≤ G) (hQ : 0 ≤ Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution),
      HFM.InitialData W.legacy f₀ → S < T →
      (∀ z, |f₀ z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
      (∀ z, ‖fderiv ℝ f₀ z‖ ≤ G) →
      LocalClassical W.legacy d f₀ T f →
      ∀ Z : Characteristics d T f₀ f, IncrementBound Z S Q →
      (∀ t ∈ Set.Icc (0 : ℝ) S, ∀ z,
        |f t z| ≤ C * solutionWeight W d t z ∧ ‖fderiv ℝ (f t) z‖ ≤ C) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) S, ∀ x,
        ‖electricField f t x‖ ≤ C ∧ ‖spatialFieldDerivative f t x‖ ≤ C) ∧
      ContinuousOn (fun q : ℝ × Space => electricField f q.1 q.2) (slab S) ∧
      ContinuousOn (fun q : ℝ × Space => spatialFieldDerivative f q.1 q.2) (slab S) := by
  obtain ⟨A,L,K,hA,hL,hK,hmajor⟩ := unweighted_flow_log_majorant W d S B G Q hS hB hG hQ
  obtain ⟨M,hM,hvalue⟩ := uniform_value_envelope_of_increment W d S B Q hS hB hQ
  obtain ⟨R,hR,hdensity⟩ := uniform_density_field_of_increment W d S B Q hS hB hQ
  let E := Real.exp ((1+Real.log A)*Real.exp ((L*(1+K))*S)-1)
  let C := M+G*E+R+K*(1+Real.log E)+1
  have hLA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hE : 1 ≤ E := by
    apply Real.one_le_exp_iff.2
    have hh : 1 ≤ Real.exp ((L*(1+K))*S) := Real.one_le_exp_iff.2 (by positivity)
    nlinarith
  have hLE : 0 ≤ Real.log E := Real.log_nonneg hE
  have hC : 0 ≤ C := by dsimp [C]; nlinarith [mul_nonneg hG (hE.trans' (by norm_num)),mul_nonneg hK (show 0 ≤ 1+Real.log E by linarith)]
  refine ⟨C,hC,?_⟩
  intro f₀ T f h₀ hST hinit hgrad hf Z hinc
  obtain ⟨hg,hlog,hAC,hd⟩ := hmajor f₀ T f h₀ hST hinit hgrad hf Z hinc
  let D := fun t : ℝ => A*Real.exp (L*(t+∫ u in (0:ℝ)..t,ContinuationAux.fieldGradientSup T f u))
  have hD (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) S) : 1 ≤ D t := by
    obtain ⟨hb,hbn,hdom,hbi⟩ := ContinuationAux.fieldGradientSup_measurable_locally_integrable W.legacy d f₀ T f hf
    have hint : 0 ≤ ∫ u in (0:ℝ)..t,ContinuationAux.fieldGradientSup T f u :=
      intervalIntegral.integral_nonneg ht.1 (fun u hu => hbn u ⟨hu.1,(hu.2.trans ht.2).trans_lt hST⟩)
    have hh : 1 ≤ Real.exp (L*(t+∫ u in (0:ℝ)..t,ContinuationAux.fieldGradientSup T f u)) :=
      Real.one_le_exp_iff.2 (mul_nonneg hL (add_nonneg ht.1 hint))
    dsimp [D]
    nlinarith
  obtain ⟨hb,hbn,hdom,hbi⟩ := ContinuationAux.fieldGradientSup_measurable_locally_integrable W.legacy d f₀ T f hf
  have hbound0 := integral_exp_endpoint_bound S A L K hS hA hL hK
    (ContinuationAux.fieldGradientSup T f) (hbi S ⟨hS,hST⟩)
    (fun t ht => hbn t ⟨ht.1,ht.2.trans_lt hST⟩) hlog
  have hbound (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) S) : D t ≤ E := by
    simpa [D,E,mul_assoc] using hbound0 t ht
  have hE0 : 0 ≤ E := hE.trans' (by norm_num)
  have hCt : G*E ≤ C := by dsimp [C]; nlinarith [mul_nonneg hG hE0,mul_nonneg hK (show 0 ≤ 1+Real.log E by linarith)]
  have hCr : R ≤ C := by dsimp [C]; nlinarith [mul_nonneg hG hE0,mul_nonneg hK (show 0 ≤ 1+Real.log E by linarith)]
  have hCm : M ≤ C := by dsimp [C]; nlinarith [mul_nonneg hG hE0,mul_nonneg hK (show 0 ≤ 1+Real.log E by linarith)]
  have hCk : K*(1+Real.log E) ≤ C := by dsimp [C]; nlinarith [mul_nonneg hG hE0,mul_nonneg hK (show 0 ≤ 1+Real.log E by linarith)]
  refine ⟨?_,?_,hf.field_continuous S ⟨hS,hST⟩,hf.derivative_continuous S ⟨hS,hST⟩⟩
  · intro t ht z
    constructor
    · exact ((hvalue f₀ T f h₀ hST hinit hf Z hinc t ht z).1).trans
        (mul_le_mul_of_nonneg_right hCm (by cases d <;> dsimp [solutionWeight,spatialWeight,momentumWeight] <;> exact mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)))
    · exact (hg t ht z).trans ((mul_le_mul_of_nonneg_left (hbound t ht) hG).trans hCt)
  · intro t ht x
    refine ⟨((hdensity f₀ T f h₀ hST hinit hf Z hinc t ht x).2.2).trans hCr,?_⟩
    have hh := (ContinuationAux.fieldGradientSup_measurable_locally_integrable W.legacy d f₀ T f hf).2.2.1 t ⟨ht.1,ht.2.trans_lt hST⟩ x
    calc
      _ ≤ ContinuationAux.fieldGradientSup T f t := hh
      _ ≤ K*(1+Real.log (D t)) := hlog t ht
      _ ≤ K*(1+Real.log E) := mul_le_mul_of_nonneg_left
        (add_le_add_right (Real.log_le_log (by linarith [hD t ht]) (hbound t ht)) 1) hK
      _ ≤ C := hCk
end HFM.Revised
