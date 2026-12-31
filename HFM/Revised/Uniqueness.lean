import HFM.Revised.FlowComparison
import HFM.Revised.ForceComparison
import HFM.Revised.Osgood
import HFM.Revised.Characteristics
import HFM.Revised.CoulombBounds
noncomputable section
open MeasureTheory
namespace HFM.Revised
theorem running_distance_comparison (W : Exponents) (d : Dynamics)
    (f₀ : Phase → ℝ) (f g : Distribution) (T : ℝ) (hT : 0 ≤ T)
    (hf : GlobalClassical W d f₀ f) (hg : GlobalClassical W d f₀ g)
    (Z : Evolution.Characteristics d (T+1) f₀ f)
    (Y : Evolution.Characteristics d (T+1) f₀ g) :
    ContinuousOn (runningFlowDistance Z Y) (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, 0 ≤ runningFlowDistance Z Y t) ∧
      runningFlowDistance Z Y 0 = 0 ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 T,
        runningFlowDistance Z Y t ≤ C * ∫ s in (0 : ℝ)..t,
          logOsgoodModulus (runningFlowDistance Z Y s) := by
  obtain ⟨Bf,hBf,hfb⟩ := density_absolute_coulomb_bound W d f₀ f hf T hT
  obtain ⟨Bg,hBg,hgb⟩ := density_absolute_coulomb_bound W d f₀ g hg T hT
  obtain ⟨C,hC,hforce⟩ := force_difference_log_bound (Bf+Bg) (add_nonneg hBf hBg)
  have hb : ∀ t ∈ Set.Icc 0 T, ∀ x : Space,
      |density f t x| ≤ Bf+Bg ∧ |density g t x| ≤ Bf+Bg ∧
      (∫ y : Space, ‖density f t y • coulomb (x-y)‖) ≤ Bf+Bg ∧
      (∫ y : Space, ‖density g t y • coulomb (x-y)‖) ≤ Bf+Bg := by
    intro t ht x
    obtain ⟨h1,h2⟩ := hfb t ht x
    obtain ⟨h3,h4⟩ := hgb t ht x
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  exact ⟨running_distance_continuous W d f₀ f g T hT hf hg Z Y,
    running_distance_nonneg W d f₀ f g T hT hf hg Z Y,
    running_distance_zero Z Y,1+C,by linarith,
    running_distance_integral_of_force W d f₀ f g T hT hf hg Z Y C hC.le
      (hforce W d f₀ f g T hT hf hg Z Y hb)⟩

theorem global_unique (W : Exponents) (d : Dynamics) (f₀ : Phase → ℝ)
    (f g : Distribution) (hf : GlobalClassical W d f₀ f)
    (hg : GlobalClassical W d f₀ g) :
    ∀ t, 0 ≤ t → ∀ z, g t z = f t z := by
  intro t ht z
  obtain ⟨Z,hZ⟩ := classical_characteristics W d f₀ f hf (t+1) (by linarith)
  obtain ⟨Y,hY⟩ := classical_characteristics W d f₀ g hg (t+1) (by linarith)
  obtain ⟨hc,hn,hzero,C,hC,hi⟩ := running_distance_comparison W d f₀ f g t ht hf hg Z Y
  have hdist := zero_initial_log_osgood t C ht hC (runningFlowDistance Z Y)
    hc hn hzero hi
  have hflow (q : Phase) : Z.flow t q = Y.flow t q := by
    have hh := (running_distance_controls_labels W d f₀ f g t ht hf hg Z Y t
      ⟨ht,le_refl t⟩).2 t ⟨ht,le_refl t⟩ q
    rw [hdist t ⟨ht,le_refl t⟩] at hh
    have h1 : (Z.flow t q).1 = (Y.flow t q).1 := by
      apply sub_eq_zero.mp
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg ((Z.flow t q).2-(Y.flow t q).2),norm_nonneg ((Z.flow t q).1-(Y.flow t q).1)])
    have h2 : (Z.flow t q).2 = (Y.flow t q).2 := by
      apply sub_eq_zero.mp
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg ((Z.flow t q).2-(Y.flow t q).2),norm_nonneg ((Z.flow t q).1-(Y.flow t q).1)])
    exact Prod.ext h1 h2
  let q := (Z.flow t).symm z
  have hq : Z.flow t q = z := (Z.flow t).apply_symm_apply z
  have hyt : Y.flow t q = z := (hflow q).symm.trans hq
  have hft := Z.transport t ⟨ht,by linarith⟩ q
  have hgt := Y.transport t ⟨ht,by linarith⟩ q
  rw [hq] at hft
  rw [hyt] at hgt
  exact hgt.trans hft.symm
end HFM.Revised
