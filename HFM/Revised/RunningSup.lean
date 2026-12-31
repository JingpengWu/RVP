import HFM.Framework.LocalConstructionSupport
noncomputable section
namespace HFM.Revised
theorem running_sup_lipschitz (F : ℝ → Phase → ℝ) (T L K : ℝ)
    (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hb : ∀ t ∈ Set.Icc 0 T, ∀ z, F t z ≤ K)
    (hl : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ z,
      |F t z-F s z| ≤ L*|t-s|) :
    LipschitzOnWith ⟨L,hL⟩
      (fun t => sSup {r : ℝ | ∃ s ∈ Set.Icc 0 t, ∃ z, r=F s z})
      (Set.Icc 0 T) := by
  let D := fun t => sSup {r : ℝ | ∃ s ∈ Set.Icc 0 t, ∃ z, r=F s z}
  have hbd (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      BddAbove {r : ℝ | ∃ s ∈ Set.Icc 0 t, ∃ z, r=F s z} := by
    refine ⟨K,?_⟩
    rintro r ⟨s,hs,z,rfl⟩
    exact hb s ⟨hs.1,hs.2.trans ht.2⟩ z
  have hne (t : ℝ) (ht : 0 ≤ t) :
      {r : ℝ | ∃ s ∈ Set.Icc 0 t, ∃ z, r=F s z}.Nonempty :=
    ⟨F 0 0,0,⟨le_refl 0,ht⟩,0,rfl⟩
  have hu (t : ℝ) (ht : t ∈ Set.Icc 0 T)
      (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
      D t ≤ D s + L*|t-s| := by
    apply csSup_le (hne t ht.1)
    rintro r ⟨u,hu,z,rfl⟩
    by_cases hus : u ≤ s
    · have hh : F u z ≤ D s := le_csSup (hbd s hs) ⟨u,⟨hu.1,hus⟩,z,rfl⟩
      exact hh.trans (le_add_of_nonneg_right (mul_nonneg hL (abs_nonneg _)))
    · have hsu : s ≤ u := (lt_of_not_ge hus).le
      have hh := hl u ⟨hu.1,hu.2.trans ht.2⟩ s hs z
      have hf : F s z ≤ D s := le_csSup (hbd s hs) ⟨s,⟨hs.1,le_refl s⟩,z,rfl⟩
      have ha : |u-s| ≤ |t-s| := by
        rw [abs_of_nonneg (sub_nonneg.mpr hsu),
          abs_of_nonneg (sub_nonneg.mpr (hsu.trans hu.2))]
        linarith [hu.2]
      have hb := mul_le_mul_of_nonneg_left ha hL
      have hc := le_abs_self (F u z-F s z)
      linarith
  apply (lipschitzOnWith_iff_dist_le_mul (K := (⟨L,hL⟩ : NNReal))).2
  intro t ht s hs
  change |D t-D s| ≤ L*|t-s|
  apply abs_le.mpr
  constructor
  · have hh := hu s hs t ht
    rw [abs_sub_comm s t] at hh
    linarith
  · linarith [hu t ht s hs]
end HFM.Revised
