import HFM.Framework.Main
noncomputable section
open MeasureTheory Set Filter
open HFM.Evolution HFM.Evolution.CrossingScalar
namespace HFM.Revised
 theorem energy_family {W f₀ T f}
    (hf : LocalClassical W .relativistic f₀ T f)
    (Z : Characteristics .relativistic T f₀ f) :
    CompactLipschitzFamily (fun z t => max (gamma (Z.flow t z).2-gamma z.2) 0) T := by
  classical
  let e : Phase → ℝ → ℝ := fun z t => gamma (Z.flow t z).2 - gamma z.2
  let a : Phase → ℝ → ℝ := fun z t => max (e z t) 0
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
  have hder (z : Phase) (t : ℝ) (ht : t ∈ times T) :
      HasDerivWithinAt (e z) (v z t) (Set.Ici 0) t := by
    have hh := (((Z.momentum t ht z).norm_sq).const_add 1).sqrt
      (by positivity : 1 + ‖(Z.flow t z).2‖^2 ≠ 0)
    exact hh.sub_const (gamma z.2)
  have hcont (z : Phase) (u w : ℝ) (hu : 0 ≤ u) (hw : w < T) :
      ContinuousOn (e z) (Set.Icc u w) := by
    intro t ht
    exact ((hder z t ⟨hu.trans ht.1, ht.2.trans_lt hw⟩).mono (fun _ h => hu.trans h.1)).continuousWithinAt
  have hfamily : CompactLipschitzFamily a T := by
    refine ⟨hf.positive_time, ?_, ?_, ?_⟩
    · intro z
      simp [a,e,Z.initial]
    · intro z t ht
      exact le_max_right _ _
    · intro H hH hHT
      obtain ⟨B,hB⟩ := hf.field_bounded H ⟨hH,hHT⟩
      let K : NNReal := ⟨max B 0,le_max_right _ _⟩
      have hbd (z : Phase) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) H) : |v z t| ≤ K := by
        have he := (hB t ht (Z.flow t z).1).1
        have hi := abs_real_inner_le_norm (Z.flow t z).2 (electricField f t (Z.flow t z).1)
        dsimp [v]
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (mul_pos (by norm_num) (hgp _))]
        apply (div_le_iff₀ (mul_pos (by norm_num) (hgp _))).mpr
        change 2 * |inner ℝ _ _| ≤ max B 0 * (2 * gamma _)
        nlinarith [hpn (Z.flow t z).2, norm_nonneg (Z.flow t z).2,
          norm_nonneg (electricField f t (Z.flow t z).1), le_max_left B 0, le_max_right B 0]
      have helip (z : Phase) : LipschitzOnWith K (e z) (Set.Icc (0 : ℝ) H) := by
        apply LipschitzOnWith.of_dist_le_mul
        intro x hx y hy
        wlog hxy : y ≤ x generalizing x y
        · simpa only [dist_comm] using this y hy x hx (le_of_not_ge hxy)
        have hd (t : ℝ) (ht : t ∈ Set.Icc y x) :
            HasDerivWithinAt (e z) (v z t) (Set.Icc y x) t :=
          (hder z t ⟨hy.1.trans ht.1, (ht.2.trans hx.2).trans_lt hHT⟩).mono (fun _ h => hy.1.trans h.1)
        have hh := norm_image_sub_le_of_norm_deriv_le_segment' hd
          (fun t ht => by simpa only [Real.norm_eq_abs] using hbd z t ⟨hy.1.trans ht.1,ht.2.le.trans hx.2⟩)
          x ⟨hxy,le_rfl⟩
        simpa only [Real.dist_eq, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] using hh
      refine ⟨K,?_⟩
      intro z
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      have hh : dist (a z x) (a z y) ≤ dist (e z x) (e z y) := by
        simpa only [a, id_eq, NNReal.coe_one, one_mul] using
          (LipschitzWith.max_const (LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)) 0).dist_le_mul (e z x) (e z y)
      exact hh.trans ((helip z).dist_le_mul x hx y hy)
  exact hfamily
end HFM.Revised
