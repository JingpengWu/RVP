import Mathlib
noncomputable section
open Set
theorem short_bootstrap (A : ℝ → ℝ) (δ C : ℝ) (hδ : 0 < δ)
    (hC : 0 ≤ C) (htime : C*δ < 1)
    (hc : ContinuousOn A (Icc 0 δ)) (hz : A 0 = 0)
    (hbound : ∀ s ∈ Icc 0 δ, (∀ u ∈ Icc 0 s,A u ≤ 1) → A s ≤ C*s) :
    ∀ s ∈ Icc 0 δ, A s ≤ 1 := by
  by_contra! hn
  obtain ⟨t,ht,hgt⟩ := hn
  have hex : ∃ s ∈ Icc 0 t, A s=1 :=
    intermediate_value_Icc ht.1 (hc.mono (Icc_subset_Icc (le_refl 0) ht.2))
      ⟨by rw [hz]; norm_num,hgt.le⟩
  let F := Icc 0 t ∩ A ⁻¹' {1}
  have hFc : IsCompact F := isCompact_Icc.of_isClosed_subset
    ((hc.mono (Icc_subset_Icc (le_refl 0) ht.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton) inter_subset_left
  have hFn : F.Nonempty := by
    obtain ⟨s,hs,he⟩ := hex
    exact ⟨s,hs,he⟩
  obtain ⟨s,hs,hmin⟩ := hFc.exists_isMinOn hFn continuousOn_id
  have hsδ : s ∈ Icc 0 δ := ⟨hs.1.1,hs.1.2.trans ht.2⟩
  have hall : ∀ u ∈ Icc 0 s,A u ≤ 1 := by
    intro u hu
    by_contra! hbad
    have hcross : ∃ v ∈ Icc 0 u,A v=1 :=
      intermediate_value_Icc hu.1
        (hc.mono (Icc_subset_Icc (le_refl 0) (hu.2.trans hsδ.2)))
        ⟨by rw [hz]; norm_num,hbad.le⟩
    obtain ⟨v,hv,he⟩ := hcross
    have hvF : v ∈ F := ⟨⟨hv.1,hv.2.trans (hu.2.trans hs.1.2)⟩,he⟩
    have hsv : s ≤ v := hmin hvF
    have hsu : s ≤ u := hsv.trans hv.2
    have heq : u=s := le_antisymm hu.2 hsu
    rw [heq,hs.2] at hbad
    exact (lt_irrefl 1) hbad
  have hb := hbound s hsδ hall
  have hm := mul_le_mul_of_nonneg_left hsδ.2 hC
  rw [hs.2] at hb
  linarith
