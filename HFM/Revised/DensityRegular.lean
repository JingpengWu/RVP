import HFM.Framework.DerivativeMajorantInterfaces

noncomputable section
open MeasureTheory
namespace HFM.Evolution.ContinuationAux

open HFM.F05 HFM.F03Field HFM.F05WeightLogDisplacement
/-- Quantitative spatial differentiation of density for one time slice,
retaining the legacy weighted first-order constant only as a local input.
This is the density regularity bridge used inside the older instantaneous
field logarithmic estimate. -/
theorem density_C1_bdd_of_slice_weighted_derivative
    (W : Weights) (S : ℝ) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : Dynamics) (t : ℝ),
      t ∈ Set.Icc (0 : ℝ) S → ∀ (g : Phase → ℝ) (G : ℝ),
      0 ≤ G → ContDiff ℝ 1 g →
      (∀ z, firstOrderSize g z ≤ G * transportedWeight W d t z) →
      ContDiff ℝ 1 (fun x : Space => ∫ p : Space, g (x,p)) ∧
      ∀ x : Space,
        ‖fderiv ℝ (fun y : Space => ∫ p : Space, g (y,p)) x‖ ≤ C * G := by
  classical
  obtain ⟨Cc,hCc,hcoord⟩ := physical_to_fixed_operator_control W S hS
  obtain ⟨Cd,hCd,hdensity⟩ := density_parameter_continuity_bound W S hS
  refine ⟨Cd*Cc,mul_pos hCd hCc,?_⟩
  intro d t ht g G hG hc1 hfirst
  let U : Distribution := fun r z => if r=t then
    match d with
    | .relativistic => g z
    | .nonrelativistic => g (z.1+t • z.2,z.2)
    else 0
  have hpull : ∀ r, physicalPull d U r = if r=t then g else 0 := by
    intro r
    funext z
    cases d <;> by_cases hr : r=t <;> simp [U,physicalPull,hr]
  have hu := hcoord d U G hG (by
    intro r hr
    rw [hpull]
    split_ifs
    · exact hc1
    · exact contDiff_const) (by
    intro r hr z
    rw [hpull]
    split_ifs with hrt
    · subst r
      exact hfirst z
    · have hn := mul_nonneg hG ((phaseWeight_positive_contDiff W).2
        (z.1-r • velocity d z.2,z.2)).le
      simpa [firstOrderSize,phaseWeight,transportedWeight] using hn)
  let V : Distribution := fun _ => U t
  have hV : FixedDensityControl W S (Cc*G) V := by
    refine ⟨mul_nonneg hCc.le hG, ?_, ?_, ?_, ?_⟩
    · intro r hr
      exact (hu t ht).1
    · exact ((hu t ht).1.continuous.comp continuous_snd).continuousOn
    · exact (((hu t ht).1.continuous_fderiv (by norm_num)).comp continuous_snd).continuousOn
    · intro r hr z
      exact (hu t ht).2 z
  have hpullV : physicalPull d V t = g := by
    funext z
    cases d <;> simp [V,U,physicalPull]
  have hρeq : HFM.density (physicalPull d V) t = HFM.density (fun _ => g) t := by
    funext x
    change (∫ p : Space, (physicalPull d V t) (x,p)) = _
    rw [hpullV]
    rfl
  have hd := hdensity d (Cc*G) V hV
  have hgradρ (x : Space) : ‖fderiv ℝ (density (fun _ => g) t) x‖ ≤ (Cd*Cc)*G := by
    have hh := (hd.2.2 t ht x).1
    rw [hρeq] at hh
    simpa only [mul_assoc] using hh
  have hcρ : ContDiff ℝ 1 (density (fun _ => g) t) := by
    rw [← hρeq]
    exact (density_spatial_regular W S (Cc*G) hS d V hV t ht).1
  exact ⟨hcρ,hgradρ⟩



/-- Density regularity of an individual legacy classical approximant.
The bound on density derivatives is qualitative and may depend on t and f. -/
theorem legacy_density_C1_and_bdd
    (W : Weights) (d : Dynamics) (f₀ : Phase → ℝ) (T : ℝ)
    (f : Distribution) (hf : LocalClassical W d f₀ T f)
    (t : ℝ) (ht : t ∈ times T) :
    ContDiff ℝ 1 (density f t) ∧
      BddAbove (Set.range (fun x : Space => ‖fderiv ℝ (density f t) x‖)) := by
  obtain ⟨G,hG,hfirst⟩ := hf.weighted t ht
  have hc1 : ContDiff ℝ 1 (f t) :=
    hf.c1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ht)
  obtain ⟨C,hC,h⟩ := density_C1_bdd_of_slice_weighted_derivative W t ht.1
  have hh := h d t ⟨ht.1,le_rfl⟩ (f t) G hG hc1 (hfirst t ⟨ht.1,le_rfl⟩)
  exact ⟨hh.1,⟨C*G,by rintro _ ⟨x,rfl⟩; exact hh.2 x⟩⟩



end HFM.Evolution.ContinuationAux
