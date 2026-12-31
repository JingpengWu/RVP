import HFM.Framework.Main
noncomputable section
set_option maxHeartbeats 1200000
open MeasureTheory Filter
open scoped ENNReal BigOperators Topology
namespace HFM.Revised.Dyadic
open HFM.Evolution HFM.MainChain Set HFM.Evolution.CrossingScalar
theorem rel_crossings_extract {f₀ T f} (hT : 0 < T)
    (hfield : ∀ H ∈ times T, ∃ B : ℝ, ∀ t ∈ Set.Icc 0 H, ∀ x,
      ‖electricField f t x‖ ≤ B) (Z : Characteristics .relativistic T f₀ f)
    (hu : (⨆ S : times T, energyIncrement Z S) = ⊤) :
    ∃ R : ℝ, Nonempty (RelCrossings Z R) := by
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
    refine ⟨hT, ?_, ?_, ?_⟩
    · intro z
      simp [a,e,Z.initial]
    · intro z t ht
      exact le_max_right _ _
    · intro H hH hHT
      obtain ⟨B,hB⟩ := hfield H ⟨hH,hHT⟩
      let K : NNReal := ⟨max B 0,le_max_right _ _⟩
      have hbd (z : Phase) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) H) : |v z t| ≤ K := by
        have he := hB t ht (Z.flow t z).1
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
  have hext (S : ℝ) : extendedRunning a S = energyIncrement Z S := by
    exact extendedRunning_positive_part e S
  have hua : (⨆ S : Set.Ico (0 : ℝ) T, extendedRunning a S) = ⊤ := by
    calc
      _ = (⨆ S : times T, energyIncrement Z S) := iSup_congr (fun S => hext S)
      _ = ⊤ := hu
  let q : ℕ → ℝ := fun n => (2:ℝ)^n * 4
  have hq (n : ℕ) : 0 < q n := by dsimp [q]; positivity
  have hq2 (n : ℕ) : q (n+1) = 2*q n := by dsimp [q]; rw [pow_succ]; ring
  have hhits (n : ℕ) := first_hit a T hfamily hua (q n) (hq n)
  choose hit hhit using hhits
  have horder (n : ℕ) : hit n < hit (n+1) := by
    by_contra hn
    have hh := (hhit n).2.2.2.2.1 (hit (n+1)) ⟨(hhit (n+1)).1.1.le,le_of_not_gt hn⟩
    rw [(hhit (n+1)).2.1] at hh
    linarith [hq2 n,hq n]
  have hlabel (n : ℕ) : ∃ z : Phase, 3*q (n+1)/4 < e z (hit (n+1)) := by
    obtain ⟨z,hz⟩ := (hhit (n+1)).2.2.2.2.2 (3*q (n+1)/4) (by linarith [hq (n+1)])
    refine ⟨z,?_⟩
    rcases lt_max_iff.mp hz with h | h
    · exact h
    · linarith [hq (n+1)]
  choose label hlabel using hlabel
  have heprev (n : ℕ) : e (label n) (hit n) ≤ q (n+1)/2 := by
    obtain ⟨_,_,K,hKi,hKr,hbounds⟩ := compact_supremum_control a T hfamily (hit n) (hhit n).1.1.le (hhit n).1.2
    obtain ⟨hne,hbe,hrne,hrbe,hpos,hir,hemb,hremb⟩ := hbounds (hit n) ⟨(hhit n).1.1.le,le_rfl⟩
    have hh := (le_max_left (e (label n) (hit n)) 0).trans
      ((le_csSup hbe (Set.mem_range_self (label n))).trans hir)
    rw [(hhit n).2.1] at hh
    linarith [hq2 n]
  have hstarts (n : ℕ) := last_crossing (e (label n)) (hit n) (hit (n+1)) (q (n+1)/2)
    (horder n).le (hcont _ _ _ (hhit n).1.1.le (hhit (n+1)).1.2)
    (heprev n) (by linarith [hlabel n,hq (n+1)])
  choose start hstart using hstarts
  refine ⟨4,⟨{
    hit := hit
    start := start
    label := label
    radius := by norm_num
    time := fun n => ⟨(hhit n).1.1.le,(hhit n).1.2⟩
    window := fun n => ⟨(hstart n).1.1,(hstart n).1.2.le⟩
    level := ?_
    high := ?_
    gain := ?_ }⟩⟩
  · intro n
    obtain ⟨_,_,K,hKi,hKr,hbounds⟩ := compact_supremum_control a T hfamily (hit n) (hhit n).1.1.le (hhit n).1.2
    have hemb := (hbounds (hit n) ⟨(hhit n).1.1.le,le_rfl⟩).2.2.2.2.2.2.2
    rw [←hext,←hemb,(hhit n).2.1]
    rfl
  · intro n t ht
    have hh := (hstart n).2.2 t ht
    change q (n+1)/2 ≤ _
    dsimp [e] at hh
    linarith [hgamma (label n).2]
  · intro n
    have hs := (hstart n).2.1
    have hh := hlabel n
    change q (n+1)/4 < _
    dsimp [e] at hs hh
    linarith


theorem rel_characteristic_variation {f₀ T f}
    (hcont : ∀ H ∈ times T, ContinuousOn
      (fun q : ℝ × Space => electricField f q.1 q.2) (slab H)) (Z : Characteristics .relativistic T f₀ f)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T) (z : Phase) :
    ENNReal.ofReal (gamma (Z.flow t z).2 - gamma (Z.flow s z).2) ≤
      ∫⁻ u in Set.Icc s t,
        ENNReal.ofReal |derivWithin (fun r => gamma (Z.flow r z).2) (Set.Ici 0) u| := by
  rcases eq_or_lt_of_le hst with rfl | hst
  · simp
  have hsub : Set.Icc s t ⊆ Set.Ici (0 : ℝ) := fun u hu => le_trans hs hu.1
  have htime : ∀ u ∈ Set.Icc s t, u ∈ times T :=
    fun u hu => ⟨le_trans hs hu.1, lt_of_le_of_lt hu.2 ht⟩
  have hx : ContinuousOn (fun u => (Z.flow u z).1) (Set.Icc s t) := by
    intro u hu
    exact ((Z.position u (htime u hu) z).mono hsub).continuousWithinAt
  have hE : ContinuousOn (fun u => electricField f u (Z.flow u z).1) (Set.Icc s t) := by
    apply (hcont t ⟨le_trans hs hst.le, ht⟩).comp
      (continuousOn_id.prodMk hx)
    intro u hu
    exact ⟨le_trans hs hu.1, hu.2⟩
  have hp : ContDiffOn ℝ 1 (fun u => (Z.flow u z).2) (Set.Icc s t) := by
    apply (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hst)).2
    constructor
    · intro u hu
      exact ((Z.momentum u (htime u hu) z).mono hsub).differentiableWithinAt
    · apply hE.congr
      intro u hu
      exact ((Z.momentum u (htime u hu) z).mono hsub).derivWithin
        (uniqueDiffOn_Icc hst u hu)
  have hg : ContDiff ℝ 1 gamma := by
    unfold gamma bracket
    exact (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt (fun p => by positivity)
  have hc := hg.comp_contDiffOn hp
  have hb := enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hc hst.le
  have heq : (∫⁻ u in Set.Icc s t,
      ‖derivWithin (fun r => gamma (Z.flow r z).2) (Set.Icc s t) u‖ₑ) =
      ∫⁻ u in Set.Icc s t,
        ENNReal.ofReal |derivWithin (fun r => gamma (Z.flow r z).2) (Set.Ici 0) u| := by
    apply lintegral_congr_ae
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with u hu
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2),
      derivWithin_of_mem_nhds (Ici_mem_nhds (lt_of_le_of_lt hs hu.1))]
    simp [Real.enorm_eq_ofReal_abs]
  simp only [Function.comp_def] at hb
  rw [heq] at hb
  exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans (by simpa [Real.enorm_eq_ofReal_abs] using hb)

theorem increment_bounded {f₀ : Phase → ℝ} {T : ℝ} {f : Distribution}
    (hT : 0 < T)
    (hfield : ∀ H ∈ times T, ∃ B : ℝ, ∀ t ∈ Set.Icc 0 H, ∀ x,
      ‖electricField f t x‖ ≤ B)
    (hcont : ∀ H ∈ times T, ContinuousOn
      (fun q : ℝ × Space => electricField f q.1 q.2) (slab H))
    (Z : Characteristics .relativistic T f₀ f)
    (ε : ℝ → ℝ) (hε : Tendsto ε atTop (nhds 0))
    (hest : ∀ P : ℝ, 4 ≤ P → ∀ t₀ τ : ℝ, 0 ≤ t₀ → 0 ≤ τ → t₀+τ<T →
      energyIncrement Z (t₀+τ) ≤ ENNReal.ofReal P →
      ∀ z : Phase, (∀ t ∈ Set.Icc t₀ (t₀+τ), P/2 ≤ gamma (Z.flow t z).2) →
      τ ≤ (logWeight P)⁻¹ →
      (∫⁻ t in Set.Icc t₀ (t₀+τ),
        ENNReal.ofReal |derivWithin (fun r => gamma (Z.flow r z).2) (Set.Ici 0) t|)
          ≤ ENNReal.ofReal (P*ε P)) :
    (⨆ S : times T, energyIncrement Z S) < ⊤ := by
  by_contra hn
  have hu : (⨆ S : times T, energyIncrement Z S) = ⊤ := top_unique (not_lt.mp hn)
  obtain ⟨R,⟨D⟩⟩ := rel_crossings_extract hT hfield Z hu
  have hgap : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      (logWeight (dyadicLevel R (n+1)))⁻¹ < D.hit (n+1)-D.hit n := by
    have hR : 0 < R := by linarith [D.radius]
    have hdy : Tendsto (fun n : ℕ => dyadicLevel R n) atTop atTop := by
      exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const hR
    have he : ∀ᶠ n : ℕ in atTop, ε (dyadicLevel R n) < 1/4 :=
      (hε.comp hdy).eventually_lt_const (by norm_num)
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 he
    refine ⟨n₀, fun n hn => ?_⟩
    let P := dyadicLevel R (n+1)
    have hsmall : ε P < 1/4 := hn₀ (n+1) (by omega)
    have hP : 4 ≤ P := by
      have hp : (1 : ℝ) ≤ 2 ^ (n+1) := one_le_pow₀ (by norm_num)
      dsimp [P, dyadicLevel]
      nlinarith [D.radius]
    have hs : 0 ≤ D.start n := le_trans (D.time n).1 (D.window n).1
    have hst := (D.window n).2
    have hτ : 0 ≤ D.hit (n+1) - D.start n := sub_nonneg.2 hst
    by_contra hg
    have hshort : D.hit (n+1) - D.start n ≤ (logWeight P)⁻¹ := by
      have := le_of_not_gt hg
      dsimp [P] at *
      linarith [(D.window n).1]
    have hend : D.start n + (D.hit (n+1) - D.start n) = D.hit (n+1) := by ring
    have hi := hest P hP (D.start n) (D.hit (n+1) - D.start n) hs hτ
    rw [hend] at hi
    have hi := hi (D.time (n+1)).2 (by rw [D.level])
      (D.label n) (D.high n) hshort
    have hv := rel_characteristic_variation hcont Z (D.start n) (D.hit (n+1)) hs hst
      (D.time (n+1)).2 (D.label n)
    have hgain := D.gain n
    have hpos : 0 < gamma (Z.flow (D.hit (n+1)) (D.label n)).2 -
        gamma (Z.flow (D.start n) (D.label n)).2 := by
      change P / 4 < _ at hgain
      linarith
    have hreal := ENNReal.ofReal_le_ofReal_iff'.1 (hv.trans hi)
    rcases hreal with hreal | hreal
    · have hmul : P * ε P < P / 4 := by nlinarith
      change P / 4 < _ at hgain
      linarith
    · linarith

  obtain ⟨n₀,hg⟩ := hgap
  exact HFM.MainChain.dyadic_gap_contradiction R 1 T (by linarith [D.radius])
    (by norm_num) D.hit D.time n₀ (by simpa only [one_div] using hg)
end HFM.Revised.Dyadic
