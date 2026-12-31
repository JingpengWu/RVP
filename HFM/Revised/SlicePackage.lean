import HFM.Revised
import HFM.Revised.DensityRegular
import HFM.Revised.DensityHolder
import HFM.Revised.HolderField
import HFM.Framework.Main
noncomputable section
open MeasureTheory
namespace HFM.Revised
theorem density_slice_package (W : Exponents) (d : Dynamics) (R C : ℝ)
    (hR : 0 ≤ R) (hC : 0 ≤ C)
    (a : ℕ → Phase → ℝ) (f : ℕ → Distribution)
    (hf : ∀ n, HFM.GlobalClassical W.legacy d (a n) (f n))
    (hv : ∀ n t, t ∈ Set.Icc 0 R → ∀ z, |f n t z| ≤ C * solutionWeight W d t z)
    (hg : ∀ n t, t ∈ Set.Icc 0 R → ∀ z, ‖fderiv ℝ (f n t) z‖ ≤ C) :
    ∃ V : Exponents, V.a = HFM.F05.densityExponent W.legacy ∧ V.b = W.b ∧
      ∃ M H β : ℝ, 0 ≤ M ∧ 0 ≤ H ∧ β = 1-3/W.b ∧ 0 < β ∧ β < 1 ∧
      ∀ n t, t ∈ Set.Icc 0 R →
        HFM.F03Field.DensityControl V.legacy M (density (f n) t) ∧
        HFM.F03Field.HolderControl β H (density (f n) t) ∧
        (∀ x, 0 ≤ density (f n) t x) := by
  have hα : 1 < HFM.F05.densityExponent W.legacy := by
    unfold HFM.F05.densityExponent
    change 1 < (1+min W.a 3)/2
    have h := lt_min W.a_gt (show (1:ℝ)<3 by norm_num)
    linarith
  let V : Exponents := ⟨HFM.F05.densityExponent W.legacy,W.b,hα,W.b_gt⟩
  obtain ⟨A,hA,hmajor⟩ := HFM.F05.transported_density_majorant W.legacy R hR
  obtain ⟨J,hJ,hholder⟩ := density_holder_estimate W.b W.b_gt
  let β := 1-3/W.b
  have hb : 0 < W.b := by linarith [W.b_gt]
  have hβ : 0 < β := by dsimp [β]; rw [sub_pos, div_lt_one hb]; exact W.b_gt
  have hβ1 : β < 1 := by dsimp [β]; linarith [div_pos (show (0:ℝ)<3 by norm_num) hb]
  refine ⟨V,rfl,rfl,A*C,J*C^(3/W.b)*C^β,β,
    mul_nonneg hA.le hC,by positivity,rfl,hβ,hβ1,?_⟩
  intro n t ht
  have hc1 : ContDiff ℝ 1 (f n t) :=
    (hf n).c1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ht.1)
  have hweight (z : Phase) : solutionWeight W d t z ≤ momentumWeight W z.2 := by
    have hw (x : Space) : spatialWeight W x ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos
      · unfold bracket; rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg ‖x‖]
      · linarith [W.a_gt]
    have hp : 0 ≤ momentumWeight W z.2 := by unfold momentumWeight gamma bracket; positivity
    cases d <;> exact (mul_le_mul_of_nonneg_right (hw _) hp).trans_eq (one_mul _)
  have hm (x p : Space) : |f n t (x,p)| ≤ C*gamma p^(-W.b) :=
    (hv n t ht _).trans (mul_le_mul_of_nonneg_left (hweight _) hC)
  have hl (x y p : Space) : |f n t (x,p)-f n t (y,p)| ≤ C*‖x-y‖ := by
    have h := (convex_univ : Convex ℝ (Set.univ : Set Phase)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hc1.differentiable (by norm_num) z) (fun z _ => hg n t ht z)
      (Set.mem_univ (y,p)) (Set.mem_univ (x,p))
    simpa [Real.norm_eq_abs, Prod.norm_def] using h
  have hh := (hholder (f n t) C C hC hC hc1.continuous hm hl).2
  have hreg := HFM.Evolution.ContinuationAux.legacy_density_C1_and_bdd
    W.legacy d (a n) (R+1) (f n)
    (HFM.MainChain.global_restrict (hf n) (R+1) (by linarith)) t ⟨ht.1,by linarith [ht.2]⟩
  have hden : ∀ x, |density (f n) t x| ≤ A*C*HFM.spatialWeight V.legacy x := by
    let τ := match d with | .relativistic => 0 | .nonrelativistic => t
    have hτ : τ ∈ Set.Icc 0 R := by cases d <;> simp [τ,ht,hR]
    have he (z : Phase) : |f n t z| ≤ C*HFM.transportedWeight W.legacy d τ z := by
      have h := hv n t ht z
      cases d <;> simpa [τ,solutionWeight,HFM.transportedWeight,HFM.spatialWeight,
        HFM.momentumWeight,Exponents.legacy,spatialWeight,momentumWeight,velocity] using h
    intro x
    simpa [density,HFM.spatialWeight,V,Exponents.legacy] using
      (hmajor d τ hτ (f n t) C hc1.continuous.measurable hC he x).2
  refine ⟨⟨mul_nonneg hA.le hC,hreg.1,hden,hreg.2⟩,⟨by positivity,?_⟩,?_⟩
  · intro x y
    have h := hh x y
    dsimp [density]
    rw [Real.mul_rpow hC (norm_nonneg _)] at h
    simpa [β,mul_assoc] using h
  · intro x
    exact integral_nonneg (fun p => (hf n).nonneg t ht.1 (x,p))
theorem density_limit_envelope (W : Exponents) (d : Dynamics) (R C : ℝ)
    (hR : 0 ≤ R) (hC : 0 ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g : Distribution,
      (∀ t ∈ Set.Icc 0 R, Continuous (g t)) →
      (∀ t ∈ Set.Icc 0 R, ∀ z, |g t z| ≤ C * solutionWeight W d t z) →
      ∀ t ∈ Set.Icc 0 R,
        Measurable (density g t) ∧ ∀ x,
          |density g t x| ≤ M * bracket x ^ (-HFM.F05.densityExponent W.legacy) := by
  obtain ⟨A,hA,hmajor⟩ := HFM.F05.transported_density_majorant W.legacy R hR
  refine ⟨A*C,mul_nonneg hA.le hC,?_⟩
  intro g hgc hgv t ht
  let τ := match d with | .relativistic => 0 | .nonrelativistic => t
  have hτ : τ ∈ Set.Icc 0 R := by cases d <;> simp [τ,ht,hR]
  have he (z : Phase) : |g t z| ≤ C*HFM.transportedWeight W.legacy d τ z := by
    have h := hgv t ht z
    cases d <;> simpa [τ,solutionWeight,HFM.transportedWeight,HFM.spatialWeight,
      HFM.momentumWeight,Exponents.legacy,spatialWeight,momentumWeight,velocity] using h
  refine ⟨(hgc t ht).measurable.stronglyMeasurable.integral_prod_right'.measurable,?_⟩
  intro x
  simpa [density] using (hmajor d τ hτ (g t) C (hgc t ht).measurable hC he x).2
end HFM.Revised
