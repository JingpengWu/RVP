import HFM.Revised.UnitField
import HFM.Revised.EnergyControl
import HFM.Revised.Bootstrap
noncomputable section
open MeasureTheory Set
open HFM.Evolution HFM.Evolution.CrossingScalar
namespace HFM.Revised
theorem smooth_local_increment (W : Exponents) (B : ℝ) (hB : 0 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (g₀ : Phase → ℝ) (f : Distribution),
      HFM.InitialData W.legacy g₀ →
      (∀ z, |g₀ z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
      HFM.GlobalClassical W.legacy .relativistic g₀ f →
      ∀ Z : HFM.Evolution.Characteristics .relativistic (δ + 1) g₀ f,
        HFM.Evolution.energyIncrement Z δ ≤ ENNReal.ofReal 1 := by
  obtain ⟨C,hC,hfield⟩ := rel_field_unit W B hB
  let δ := min 1 (1/(2*(C+1)))
  have hd : 0 < δ := lt_min (by norm_num) (by positivity)
  have hd1 : δ ≤ 1 := min_le_left _ _
  have htime : C*δ < 1 := by
    have hh := min_le_right (1:ℝ) (1/(2*(C+1)))
    have hp : 0 < 2*(C+1) := by positivity
    have hm := (le_div_iff₀ hp).mp hh
    dsimp [δ]
    nlinarith [mul_nonneg hd.le hC]
  refine ⟨δ,hd,?_⟩
  intro g₀ f h₀ hval hglobal Z
  have hf := HFM.MainChain.global_restrict hglobal (δ+1) (by linarith)
  obtain ⟨A,hAc,hA0,hA⟩ := energy_real_control hf Z δ hd.le (by linarith)
  have hboot : ∀ s ∈ Icc 0 δ, (∀ u ∈ Icc 0 s,A u ≤ 1) → A s ≤ C*s := by
    intro s hs hprev
    have hinc : IncrementBound Z s 1 := by
      change energyIncrement Z s ≤ ENNReal.ofReal 1
      rw [← (hA s hs).2]
      exact ENNReal.ofReal_le_ofReal (hprev s ⟨hs.1,le_rfl⟩)
    have hfb := hfield s hs.1 (hs.2.trans hd1) g₀ (δ+1) f h₀
      (by linarith [hs.2]) hval hf Z hinc
    let e : Phase → ℝ → ℝ := fun z t => gamma (Z.flow t z).2-gamma z.2
    have hgamma (p : Space) : 1 ≤ gamma p := by
      dsimp [gamma,bracket]
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith [sq_nonneg ‖p‖]
    have hgp (p : Space) : 0 < gamma p := by linarith [hgamma p]
    have hpn (p : Space) : ‖p‖ ≤ gamma p := by
      dsimp [gamma,bracket]
      rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
      nlinarith
    let v : Phase → ℝ → ℝ := fun z t =>
      (2 * inner ℝ (Z.flow t z).2 (electricField f t (Z.flow t z).1)) /
        (2 * gamma (Z.flow t z).2)
    have hder (z : Phase) (t : ℝ) (ht : t ∈ times (δ+1)) :
        HasDerivWithinAt (e z) (v z t) (Set.Ici 0) t := by
      have hh := (((Z.momentum t ht z).norm_sq).const_add 1).sqrt
        (by positivity : 1 + ‖(Z.flow t z).2‖^2 ≠ 0)
      exact hh.sub_const (gamma z.2)
    have hbound (z : Phase) (t : ℝ) (ht : t ∈ Icc 0 s) : |v z t| ≤ C := by
      have he := (hfb t ht (Z.flow t z).1).2.2
      have hi := abs_real_inner_le_norm (Z.flow t z).2 (electricField f t (Z.flow t z).1)
      dsimp [v]
      rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
        abs_of_pos (mul_pos (by norm_num) (hgp _))]
      apply (div_le_iff₀ (mul_pos (by norm_num) (hgp _))).mpr
      nlinarith [hpn (Z.flow t z).2,norm_nonneg (Z.flow t z).2,
        norm_nonneg (electricField f t (Z.flow t z).1)]
    have he (z : Phase) (t : ℝ) (ht : t ∈ Icc 0 s) :
        gamma (Z.flow t z).2-gamma z.2 ≤ C*s := by
      have hh := norm_image_sub_le_of_norm_deriv_le_segment'
        (fun u hu => (hder z u ⟨hu.1,by linarith [hu.2,ht.2,hs.2]⟩).mono
          (fun _ hv => hv.1))
        (fun u hu => by simpa only [Real.norm_eq_abs] using hbound z u ⟨hu.1,hu.2.le.trans ht.2⟩)
        t ⟨ht.1,le_rfl⟩
      have hinit : e z 0=0 := by simp [e,Z.initial]
      rw [hinit,sub_zero,Real.norm_eq_abs] at hh
      exact (le_abs_self _).trans (hh.trans (by nlinarith [mul_nonneg hC (sub_nonneg.mpr ht.2)]))
    have hE : energyIncrement Z s ≤ ENNReal.ofReal (C*s) := by
      apply iSup_le
      intro z
      apply iSup_le
      intro t
      exact ENNReal.ofReal_le_ofReal (he z t t.property)
    rw [← (hA s hs).2] at hE
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC hs.1)).mp hE
  have hall := short_bootstrap A δ C hd hC htime hAc hA0 hboot
  rw [← (hA δ ⟨hd.le,le_rfl⟩).2]
  exact ENNReal.ofReal_le_ofReal (hall δ ⟨hd.le,le_rfl⟩)
end HFM.Revised
