import HFM.Framework.Main
noncomputable section
open MeasureTheory Filter Set
open scoped NNReal Topology
namespace HFM.Revised
theorem uniform_field_flow_value_limits
    (H : ℝ) (Fₙ : ℕ → F04Flow.GlobalField Phase) (F : F04Flow.GlobalField Phase)
    (K : NNReal) (hH : 0 ≤ H)
    (hlip : ∀ n t, LipschitzWith K ((Fₙ n).toFun t))
    (hconv : TendstoUniformlyOn (fun n (q : ℝ × Phase) => (Fₙ n).toFun q.1 q.2)
      (fun q => F.toFun q.1 q.2) atTop {q | q.1 ∈ Icc 0 H}) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc 0 H, ∀ z : Phase,
      ‖F04Flow.flow (Fₙ n) t 0 z-F04Flow.flow F t 0 z‖ ≤ ε ∧
      ‖F04Flow.flow (Fₙ n) 0 t z-F04Flow.flow F 0 t z‖ ≤ ε := by
  have hback : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ∀ t ∈ Set.Icc 0 H, ∀ z : Phase, ∀ r ∈ Set.Icc 0 t,
        ‖F04Flow.flow (Fₙ n) r t z-F04Flow.flow F r t z‖ ≤ δ := by
    intro δ hδ
    let M : ℝ := (K : ℝ)+1
    let D := (Real.exp (M*H)-1)/M
    have hM : 0 < M := by dsimp [M]; positivity
    have hD : 0 ≤ D := div_nonneg
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hM.le hH))) hM.le
    let μ := δ/(D+1)
    have hμ : 0 < μ := div_pos hδ (by linarith)
    have he := (Metric.tendstoUniformlyOn_iff.1 hconv) μ hμ
    filter_upwards [he] with n hn
    intro t ht z r hr
    let R (u : ℝ) := F04Flow.flow (Fₙ n) u t z-F04Flow.flow F u t z
    let E (u : ℝ) := (Fₙ n).toFun u (F04Flow.flow (Fₙ n) u t z)-F.toFun u (F04Flow.flow F u t z)
    have hd (u : ℝ) : HasDerivAt R (E u) u :=
      ((F04Flow.flow_trajectory (Fₙ n) t z).2 u).sub ((F04Flow.flow_trajectory F t z).2 u)
    have hzero : R t = 0 := by simp [R,F04Flow.flow_initial]
    have hcont : Continuous R := continuous_iff_continuousAt.mpr (fun u => (hd u).continuousAt)
    have hforce (u : ℝ) (hu : u ∈ Set.Icc 0 t) : ‖E u‖ ≤ M*‖R u‖+μ := by
      have huH : u ∈ Set.Icc 0 H := ⟨hu.1,hu.2.trans ht.2⟩
      have herr : ‖(Fₙ n).toFun u (F04Flow.flow F u t z)-F.toFun u (F04Flow.flow F u t z)‖ ≤ μ := by
        simpa only [dist_eq_norm,norm_sub_rev] using (hn (u,F04Flow.flow F u t z) huH).le
      have hl := (hlip n u).norm_sub_le
        (F04Flow.flow (Fₙ n) u t z) (F04Flow.flow F u t z)
      have hb := norm_sub_le_norm_sub_add_norm_sub
        ((Fₙ n).toFun u (F04Flow.flow (Fₙ n) u t z))
        ((Fₙ n).toFun u (F04Flow.flow F u t z)) (F.toFun u (F04Flow.flow F u t z))
      change ‖E u‖ ≤ _ at hb
      dsimp [R,E,M] at *
      nlinarith [norm_nonneg (F04Flow.flow (Fₙ n) u t z-F04Flow.flow F u t z)]
    have hdneg (u : ℝ) : HasDerivAt (fun u => R (-u)) (-E (-u)) u := by
      simpa only [Function.comp_def,neg_one_smul] using (hd (-u)).scomp u (hasDerivAt_neg u)
    have hg := norm_le_gronwallBound_of_norm_deriv_right_le
      (K := M) (ε := μ) (δ := 0)
      ((hcont.comp continuous_neg).continuousOn : ContinuousOn (fun u => R (-u)) (Set.Icc (-t) (-r)))
      (fun u _ => (hdneg u).hasDerivWithinAt)
      (by simpa using (show ‖R t‖ ≤ 0 by rw [hzero]; simp))
      (fun u hu => by rw [norm_neg]; exact hforce (-u) ⟨by linarith [hu.2,hr.1],by linarith [hu.1]⟩)
      (-r) (show -r ∈ Set.Icc (-t) (-r) from ⟨by linarith [hr.2],le_rfl⟩)
    simp only [Function.comp_def,neg_neg] at hg
    have hh : t-r ≤ H := by linarith [ht.2,hr.1]
    calc
      ‖F04Flow.flow (Fₙ n) r t z-F04Flow.flow F r t z‖ ≤ gronwallBound 0 M μ (t-r) := by
        simpa only [R,sub_neg_eq_add,neg_add_eq_sub] using hg
      _ ≤ gronwallBound 0 M μ H := (gronwallBound_mono (δ := 0) (K := M) (ε := μ)
        (by norm_num) hμ.le hM.le) hh
      _ = μ*D := by rw [gronwallBound_of_K_ne_0 hM.ne']; dsimp [D]; ring
      _ ≤ δ := by
        have he : μ*(D+1)=δ := by dsimp [μ]; field_simp
        nlinarith
  have hforward : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ∀ t ∈ Set.Icc 0 H, ∀ z : Phase, ∀ r ∈ Set.Icc 0 t,
        ‖F04Flow.flow (Fₙ n) r 0 z-F04Flow.flow F r 0 z‖ ≤ δ := by
    intro δ hδ
    let M : ℝ := (K : ℝ)+1
    let D := (Real.exp (M*H)-1)/M
    have hM : 0 < M := by dsimp [M]; positivity
    have hD : 0 ≤ D := div_nonneg
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hM.le hH))) hM.le
    let μ := δ/(D+1)
    have hμ : 0 < μ := div_pos hδ (by linarith)
    have he := (Metric.tendstoUniformlyOn_iff.1 hconv) μ hμ
    filter_upwards [he] with n hn
    intro t ht z r hr
    let R (u : ℝ) := F04Flow.flow (Fₙ n) u 0 z-F04Flow.flow F u 0 z
    let E (u : ℝ) := (Fₙ n).toFun u (F04Flow.flow (Fₙ n) u 0 z)-F.toFun u (F04Flow.flow F u 0 z)
    have hd (u : ℝ) : HasDerivAt R (E u) u :=
      ((F04Flow.flow_trajectory (Fₙ n) 0 z).2 u).sub ((F04Flow.flow_trajectory F 0 z).2 u)
    have hzero : R 0 = 0 := by simp [R,F04Flow.flow_initial]
    have hcont : Continuous R := continuous_iff_continuousAt.mpr (fun u => (hd u).continuousAt)
    have hforce (u : ℝ) (hu : u ∈ Set.Icc 0 t) : ‖E u‖ ≤ M*‖R u‖+μ := by
      have huH : u ∈ Set.Icc 0 H := ⟨hu.1,hu.2.trans ht.2⟩
      have herr : ‖(Fₙ n).toFun u (F04Flow.flow F u 0 z)-F.toFun u (F04Flow.flow F u 0 z)‖ ≤ μ := by
        simpa only [dist_eq_norm,norm_sub_rev] using (hn (u,F04Flow.flow F u 0 z) huH).le
      have hl := (hlip n u).norm_sub_le
        (F04Flow.flow (Fₙ n) u 0 z) (F04Flow.flow F u 0 z)
      have hb := norm_sub_le_norm_sub_add_norm_sub
        ((Fₙ n).toFun u (F04Flow.flow (Fₙ n) u 0 z))
        ((Fₙ n).toFun u (F04Flow.flow F u 0 z)) (F.toFun u (F04Flow.flow F u 0 z))
      change ‖E u‖ ≤ _ at hb
      dsimp [R,E,M] at *
      nlinarith [norm_nonneg (F04Flow.flow (Fₙ n) u 0 z-F04Flow.flow F u 0 z)]
    have hg := norm_le_gronwallBound_of_norm_deriv_right_le
      (K := M) (ε := μ) (δ := 0) (hcont.continuousOn : ContinuousOn R (Set.Icc 0 r))
      (fun u _ => (hd u).hasDerivWithinAt)
      (by rw [hzero];simp)
      (fun u hu => hforce u ⟨hu.1,hu.2.le.trans hr.2⟩)
      r (show r ∈ Set.Icc 0 r from ⟨hr.1,le_rfl⟩)
    calc
      ‖F04Flow.flow (Fₙ n) r 0 z-F04Flow.flow F r 0 z‖ ≤ gronwallBound 0 M μ r := by
        simpa only [R,sub_zero] using hg
      _ ≤ gronwallBound 0 M μ H := (gronwallBound_mono (δ := 0) (K := M) (ε := μ)
        (by norm_num) hμ.le hM.le) (hr.2.trans ht.2)
      _ = μ*D := by rw [gronwallBound_of_K_ne_0 hM.ne']; dsimp [D]; ring
      _ ≤ δ := by
        have he : μ*(D+1)=δ := by dsimp [μ]; field_simp
        nlinarith
  intro ε hε
  filter_upwards [hback ε hε,hforward ε hε] with n hn hm
  intro t ht z
  exact ⟨hm t ht z t ⟨ht.1,le_rfl⟩,hn t ht z 0 ⟨le_rfl,ht.1⟩⟩


end HFM.Revised
