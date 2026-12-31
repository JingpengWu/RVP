import V3.SingleCutoff
import HFM.Revised.Compatibility

/-!
# arXiv:2611.01004v3, Proposition 6.2

A conditional continuation proof for the revised data. The earlier, stronger
data theorem supplies global solutions *only for compact approximants*. We
use neither a revised global theorem nor the revised high-velocity estimates.
The main argument recovers a strict increment bound on a subsequence using
compactness and uniqueness, then continues these approximants a fixed step.
This differs from the regularized-kernel construction on pp. 43–44.

The variable endpoint estimates adapt NRValue, ValueProvider and MainInterfaces.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped NNReal Topology ENNReal
open HFM.Evolution HFM.Evolution.Remaining HFM.Evolution.CrossingScalar
namespace HFM.Revised.V3Continuation
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

private theorem envelope (W : Exponents) (S B Q : ℝ) (hS : 0 ≤ S) (hB : 0 ≤ B) (hQ0 : 0 ≤ Q) :
 ∃ M : ℝ, 0 ≤ M ∧ ∀ S₀ ∈ Icc 0 S, ∀ (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution),
 HFM.InitialData W.legacy f₀ → S₀ < T →
 (∀ z, |f₀ z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
 LocalClassical W.legacy .nonrelativistic f₀ T f →
 ∀ Z : Characteristics .nonrelativistic T f₀ f, IncrementBound Z S₀ Q →
 ∀ t ∈ Set.Icc 0 S₀, ∀ z, |f t z| ≤ M*transportedWeight W.legacy .nonrelativistic t z := by
  obtain ⟨K,hK,hweight⟩ := F05WeightLogDisplacement.phaseWeight_displacement W.legacy
  let D : ℝ := 2*S*Q+Q
  let M : ℝ := B*Real.exp (K*D)
  refine ⟨M, by dsimp [M]; positivity, ?_⟩
  intro S₀ hS₀ f₀ T f h₀ hST hb hf Z hincQ t ht z
  change Remaining.momentumIncrement Z S₀ ≤ ENNReal.ofReal Q at hincQ
  have htime (r : ℝ) (hr : r ∈ Set.Icc 0 S₀) : r ∈ times T := ⟨hr.1,hr.2.trans_lt hST⟩
  have hinc (r : ℝ) (hr : r ∈ Set.Icc 0 S₀) (a : Phase) : ‖(Z.flow r a).2-a.2‖ ≤ Q := by
    apply (ENNReal.ofReal_le_ofReal_iff hQ0).mp
    have hh : ENNReal.ofReal ‖(Z.flow r a).2-a.2‖ ≤ Remaining.momentumIncrement Z S₀ := by
      unfold Remaining.momentumIncrement
      exact le_iSup_of_le a (le_iSup_of_le (⟨r,hr⟩ : Set.Icc (0:ℝ) S₀) le_rfl)
    exact hh.trans hincQ
  have hdisp (r : ℝ) (hr : r ∈ Set.Icc 0 S₀) (a : Phase) :
      ‖(Z.flow r a).1-r • (Z.flow r a).2-a.1‖ ≤ 2*S*Q := by
    let X : ℝ → Space := fun u => (Z.flow u a).1-u • (Z.flow r a).2
    have hxc : ContinuousOn X (Set.Icc 0 r) := by
      apply ContinuousOn.sub
      · intro u hu
        exact (Z.position u (htime u ⟨hu.1,hu.2.trans hr.2⟩) a).continuousWithinAt.mono (fun v hv => hv.1)
      · exact continuousOn_id.smul continuousOn_const
    have hxd (u : ℝ) (hu : u ∈ Set.Ico 0 r) :
        HasDerivWithinAt X ((Z.flow u a).2-(Z.flow r a).2) (Set.Ici u) u := by
      have hd := Z.position u (htime u ⟨hu.1,hu.2.le.trans hr.2⟩) a
      simpa only [X,velocity,Pi.sub_apply,id_eq,one_smul] using!
        (hd.sub ((hasDerivAt_id u).smul_const (Z.flow r a).2).hasDerivWithinAt).mono
          (Set.Ici_subset_Ici.mpr hu.1)
    have hxb (u : ℝ) (hu : u ∈ Set.Ico 0 r) : ‖(Z.flow u a).2-(Z.flow r a).2‖ ≤ 2*Q := by
      have htri := norm_sub_le_norm_sub_add_norm_sub (Z.flow u a).2 a.2 (Z.flow r a).2
      have hp : ‖a.2-(Z.flow r a).2‖ ≤ Q := by rw [norm_sub_rev]; exact hinc r hr a
      linarith [hinc u ⟨hu.1,hu.2.le.trans hr.2⟩ a]
    have hh := norm_image_sub_le_of_norm_deriv_right_le_segment hxc hxd hxb r ⟨hr.1,le_rfl⟩
    have hb : ‖(Z.flow r a).1-r • (Z.flow r a).2-a.1‖ ≤ 2*Q*r := by
      simpa only [X,Z.initial,zero_smul,sub_zero] using hh
    exact hb.trans (by nlinarith [hr.2.trans hS₀.2])
  let a : Phase := (Z.flow t).symm z
  have hend : Z.flow t a = z := (Z.flow t).apply_symm_apply z
  let b : Phase := (z.1-t • z.2,z.2)
  have hab : ‖a-b‖ ≤ D := by
    rw [Prod.norm_def]
    apply max_le
    · have hx := hdisp t ht a
      rw [hend,norm_sub_rev] at hx
      exact hx.trans (by dsimp [D]; linarith)
    · have hp := hinc t ht a
      rw [hend,norm_sub_rev] at hp
      exact hp.trans (by dsimp [D]; nlinarith [mul_nonneg hS hQ0])
  have hw : F05WeightLogDisplacement.phaseWeight W.legacy a ≤ Real.exp (K*D)*F05WeightLogDisplacement.phaseWeight W.legacy b :=
    (hweight b a).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hK)) ((F05WeightLogDisplacement.phaseWeight_positive_contDiff W.legacy).2 b).le)
  have hval : f t z = f₀ a := by
    simpa only [hend] using Z.transport t (htime t ht) a
  rw [abs_of_nonneg (hf.nonneg t (htime t ht) z), hval]
  calc
    _ ≤ B*F05WeightLogDisplacement.phaseWeight W.legacy a := by simpa [F05WeightLogDisplacement.phaseWeight,HFM.spatialWeight,HFM.momentumWeight,Exponents.legacy,spatialWeight,momentumWeight,mul_assoc] using ((le_abs_self _).trans (hb a))
    _ ≤ B*(Real.exp (K*D)*F05WeightLogDisplacement.phaseWeight W.legacy b) := mul_le_mul_of_nonneg_left hw hB
    _ = M*transportedWeight W.legacy .nonrelativistic t z := by dsimp [M,b,F05WeightLogDisplacement.phaseWeight,transportedWeight,velocity]; ring


private theorem field_bound
    (W : Exponents) (S B Q : ℝ)
    (hS : 0 ≤ S) (hB : 0 ≤ B) (hQ : 0 ≤ Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S₀ ∈ Icc 0 S, ∀ (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution),
      HFM.InitialData W.legacy f₀ → S₀ < T →
      (∀ z, |f₀ z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
      LocalClassical W.legacy .nonrelativistic f₀ T f →
      ∀ Z : Characteristics .nonrelativistic T f₀ f, IncrementBound Z S₀ Q →
      ∀ t ∈ Set.Icc (0 : ℝ) S₀, ∀ x,
        |density f t x| ≤ C * bracket x ^ (-F05.densityExponent W.legacy) ∧
        Integrable (fun y : Space => density f t y • coulomb (x-y)) ∧
        ‖electricField f t x‖ ≤ C := by
  obtain ⟨M,hM,he⟩ := envelope W S B Q hS hB hQ
  obtain ⟨C₀,hC₀,hmajor⟩ := HFM.F05.transported_density_majorant W.legacy S hS
  let A : Weights := ⟨HFM.F05.densityExponent W.legacy, W.b, 0,
    by unfold HFM.F05.densityExponent; change 1 < (1 + min W.a 3) / 2; have := W.a_gt; exact by linarith [lt_min W.a_gt (show (1:ℝ)<3 by norm_num)],
    W.b_gt, le_refl 0⟩
  let K := |8 * Real.pi * ∫ r in Set.Ici (0:ℝ), spatialProfile A r|
  refine ⟨C₀*M*(1+K), by dsimp [K]; positivity, ?_⟩
  intro S₀ hS₀ f₀ T f h₀ hST hb hf Z hinc t ht x
  have htt : t ∈ times T := ⟨ht.1, ht.2.trans_lt hST⟩
  have hen (z : Phase) : |f t z| ≤ M * transportedWeight W.legacy .nonrelativistic t z :=
    he S₀ hS₀ f₀ T f h₀ hST hb hf Z hinc t ht z
  have hm : Measurable (f t) := by
    have hc := hf.c1.continuousOn.comp_continuous
      (show Continuous (fun z : Phase => (t,z)) by fun_prop)
      (fun z => htt)
    exact hc.measurable
  have hd (y : Space) : |density f t y| ≤ C₀*M*HFM.spatialWeight A y := by
    simpa [HFM.spatialWeight,A,density] using (hmajor .nonrelativistic t ⟨ht.1,ht.2.trans hS₀.2⟩ (f t) M hm hM hen y).2
  have hrad := HFM.spatialWeight_coulomb_majorant A x
  have hn (y : Space) : ‖density f t y • coulomb (x-y)‖ ≤
      (C₀*M)*(HFM.spatialWeight A y / ‖x-y‖^2) := by
    rw [norm_smul, Real.norm_eq_abs, HFM.F03Kernel.norm_coulomb]
    exact (mul_le_mul_of_nonneg_right (hd y) (by positivity)).trans_eq (by ring)
  have hi := (hf.field_integrable t htt x).norm
  have hb : (∫ y : Space, ‖density f t y • coulomb (x-y)‖) ≤ C₀*M*K := by
    calc
      _ ≤ ∫ y : Space, (C₀*M)*(HFM.spatialWeight A y / ‖x-y‖^2) :=
        integral_mono hi (hrad.1.const_mul _) hn
      _ = (C₀*M)*∫ y : Space, HFM.spatialWeight A y / ‖x-y‖^2 := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hrad.2.trans (le_abs_self _)) (by positivity)
  refine ⟨?_, hf.field_integrable t htt x, ?_⟩
  · have hh := hd x
    simp only [HFM.spatialWeight,A,neg_zero,Real.rpow_zero,mul_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp [K]; nlinarith [mul_nonneg hC₀.le hM,abs_nonneg (8 * Real.pi * ∫ r in Set.Ici (0:ℝ), spatialProfile A r)]) (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
  · have hnrm := norm_integral_le_integral_norm (μ := volume) (fun y : Space => density f t y • coulomb (x-y))
    change ‖∫ y : Space, density f t y • coulomb (x-y)‖ ≤ _
    exact hnrm.trans (hb.trans (by dsimp [K]; nlinarith [mul_nonneg hC₀.le hM]))


private theorem continuous_Q {W f₀ T f} (hf : LocalClassical W .nonrelativistic f₀ T f)
    (Z : Characteristics .nonrelativistic T f₀ f) (S : ℝ) (hS : 0 ≤ S) (hST : S < T) :
    ∃ A : ℝ → ℝ, ContinuousOn A (Icc 0 S) ∧ A 0=0 ∧
      ∀ t ∈ Icc 0 S, 0 ≤ A t ∧ ENNReal.ofReal (A t)=momentumIncrement Z t := by
  let a : Phase → ℝ → ℝ := fun z t => ‖(Z.flow t z).2-z.2‖
  have ha : CompactLipschitzFamily a T := by
    refine ⟨hf.positive_time, ?_, ?_, ?_⟩
    · intro z
      simp [a,Z.initial]
    · intro z t ht
      exact norm_nonneg _
    · intro H hH hHT
      obtain ⟨B,hB⟩ := hf.field_bounded H ⟨hH,hHT⟩
      let K : NNReal := ⟨max B 0, le_max_right _ _⟩
      refine ⟨K,?_⟩
      intro z
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      have hODE (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) H) :=
        (Z.momentum u ⟨hu.1,hu.2.trans_lt hHT⟩ z).mono (fun v (hv : v ∈ Set.Icc (0 : ℝ) H) => hv.1)
      have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        hODE (fun u hu => ((hB u hu (Z.flow u z).1).1).trans (le_max_left B 0))
        (convex_Icc (0 : ℝ) H) hy hx
      change dist ‖(Z.flow x z).2-z.2‖ ‖(Z.flow y z).2-z.2‖ ≤ _
      rw [Real.dist_eq]
      have hn := abs_norm_sub_norm_le ((Z.flow x z).2-z.2) ((Z.flow y z).2-z.2)
      rw [sub_sub_sub_cancel_right] at hn
      apply hn.trans
      change ‖(Z.flow x z).2 - (Z.flow y z).2‖ ≤ max B 0 * |x-y|
      simpa only [Real.norm_eq_abs] using hh
  obtain ⟨_,hr0,_,_,hl,hcontrol⟩ := compact_supremum_control a T ha S hS hST
  refine ⟨running a,hl.continuousOn,hr0,?_⟩
  intro t ht
  obtain ⟨_,_,_,_,hn,hl',_,he⟩ := hcontrol t ht
  exact ⟨hn.trans hl',he⟩

private theorem point_bound {T f₀ f} (Z : Characteristics .nonrelativistic T f₀ f)
    {S Q : ℝ} (hQ : 0 ≤ Q) (h : momentumIncrement Z S ≤ ENNReal.ofReal Q)
    (t : ℝ) (ht : t ∈ Icc 0 S) (z : Phase) : ‖(Z.flow t z).2 - z.2‖ ≤ Q := by
  apply (ENNReal.ofReal_le_ofReal_iff hQ).mp
  refine le_trans ?_ h
  unfold momentumIncrement
  refine le_iSup_of_le z ?_
  exact le_iSup (fun u : Set.Icc (0:ℝ) S => ENNReal.ofReal ‖(Z.flow u z).2 - z.2‖) ⟨t,ht⟩

private theorem zero_increment {T f₀ f} (Z : Characteristics .nonrelativistic T f₀ f) :
    momentumIncrement Z 0 = 0 := by
  apply bot_unique
  refine iSup_le fun z => iSup_le fun t => ?_
  have h : (t:ℝ)=0 := le_antisymm t.2.2 t.2.1
  simp [h,Z.initial]

/-- A field estimate valid until the increment reaches M+2 propagates an
M+1 bound for a positive time independent of the index of the approximant. -/
private theorem one_step (W : Exponents) (B M H : ℝ)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hH : 0 < H) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ (a : Phase → ℝ) (u : Distribution),
      HFM.InitialData W.legacy a →
      (∀ z, |a z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
      LocalClassical W.legacy .nonrelativistic a (H+1) u →
      ∀ Z : Characteristics .nonrelativistic (H+1) a u,
      ∀ s ∈ Icc (0:ℝ) H, ∀ r ∈ Icc s H, r ≤ s+δ →
        momentumIncrement Z s ≤ ENNReal.ofReal (M+1) →
        momentumIncrement Z r ≤ ENNReal.ofReal (M+2) := by
  obtain ⟨C,hC,hc⟩ := field_bound W H B (M+2) hH.le hB (by linarith)
  let δ := 1 / (2*(C+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have he : δ * (2*(C+1)) = 1 := div_mul_cancel₀ _ (by positivity)
  have hδ1 : δ ≤ 1 := by nlinarith
  have hsmall : C*δ < 1 := by nlinarith
  refine ⟨δ,hδ,hδ1,?_⟩
  intro a u ha hv hu Z s hs r hr hd hinit
  obtain ⟨A,hA,_,hrel⟩ := continuous_Q hu Z H hH.le (by linarith)
  have hrH : r ∈ Icc (0:ℝ) H := ⟨hs.1.trans hr.1,hr.2⟩
  have hstart : A s ≤ M+1 := by
    apply (ENNReal.ofReal_le_ofReal_iff (by linarith : 0 ≤ M+1)).mp
    rwa [(hrel s hs).2]
  by_contra hbad
  have hbig : M+2 < A r := lt_of_not_ge fun h => hbad (by
    rw [← (hrel r hrH).2]; exact ENNReal.ofReal_le_ofReal h)
  obtain ⟨t,ht,heq⟩ := intermediate_value_Icc hr.1
    (hA.mono (Icc_subset_Icc hs.1 hr.2)) (show M+2 ∈ Icc (A s) (A r) by
      exact ⟨by linarith,hbig.le⟩)
  have htH : t ∈ Icc (0:ℝ) H := ⟨hs.1.trans ht.1,ht.2.trans hr.2⟩
  have hit : momentumIncrement Z t = ENNReal.ofReal (M+2) := by
    rw [← (hrel t htH).2,heq]
  have hb := hc t htH a (H+1) u ha (by linarith [htH.2]) hv hu Z hit.le
  have hb' : momentumIncrement Z t ≤ ENNReal.ofReal (C*δ+(M+1)) := by
    refine iSup_le fun z => iSup_le fun v => ENNReal.ofReal_le_ofReal ?_
    by_cases hv' : (v:ℝ) ≤ s
    · exact (point_bound Z (by linarith) hinit v ⟨v.2.1,hv'⟩ z).trans
        (le_add_of_nonneg_left (by positivity))
    have hsv := (not_le.mp hv').le
    have hODE (q : ℝ) (hq : q ∈ Set.Icc s t) :=
      (Z.momentum q ⟨hs.1.trans hq.1,by linarith [hq.2,htH.2]⟩ z).mono
        (fun _ (hw : _ ∈ Set.Icc s t) => hs.1.trans hw.1)
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hODE
      (fun q hq => (hb q ⟨hs.1.trans hq.1,hq.2⟩ (Z.flow q z).1).2.2)
      (convex_Icc s t) (left_mem_Icc.mpr ht.1) (show (v:ℝ) ∈ Icc s t from ⟨hsv,v.2.2⟩)
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hsv)] at hh
    exact (norm_sub_le_norm_sub_add_norm_sub _ (Z.flow s z).2 _).trans
      (add_le_add (hh.trans (mul_le_mul_of_nonneg_left (by linarith [v.2.2,ht.2]) hC))
        (point_bound Z (by linarith) hinit s ⟨hs.1,le_rfl⟩ z))
  rw [hit] at hb'
  have hh := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C*δ+(M+1))).mp hb'
  linarith

/-- Conversion used only for the cut off approximants. -/
private theorem legacy_solution (W : Exponents) (a : Phase → ℝ) (u : Distribution)
    (h : HFM.GlobalClassical W.legacy .nonrelativistic a u) :
    GlobalClassical W .nonrelativistic a u := by
  refine ⟨h.c1,h.nonneg,h.initial,h.density_integrable,h.field_integrable,
    h.field_differentiable,h.vlasov,?_,?_,h.field_continuous,h.field_derivative_continuous,
    h.field_bounded⟩
  · intro T hT
    obtain ⟨C,hC,hb⟩ := h.transported_bound T hT
    refine ⟨C,hC,?_⟩
    intro t ht z
    have hs : 0 ≤ ∑ i : Fin 3, |fderiv ℝ (u t) z (basis i, 0)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have hp : 0 ≤ ∑ i : Fin 3, |fderiv ℝ (u t) z (0, basis i)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have hx : |u t z| ≤ firstOrderSize (u t) z := by unfold firstOrderSize; linarith
    simpa [transportedWeight,velocity,HFM.spatialWeight,HFM.momentumWeight,
      solutionWeight,spatialWeight,momentumWeight,Exponents.legacy] using hx.trans (hb t ht z)
  · intro T hT
    obtain ⟨C,hC,hb⟩ := h.transported_bound T hT
    obtain ⟨K,hK,hk⟩ := F05.firstOrderSize_operator_equivalent
    refine ⟨K*C,by positivity,?_⟩
    intro t ht z
    have hc : ContDiff ℝ 1 (u t) :=
      h.c1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ht.1)
    have hbr (x : Space) : 1 ≤ bracket x :=
      (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith [sq_nonneg ‖x‖])
    have hw : transportedWeight W.legacy .nonrelativistic t z ≤ 1 := by
      simp only [transportedWeight,HFM.spatialWeight,HFM.momentumWeight,Exponents.legacy,
        neg_zero,Real.rpow_zero,mul_one,gamma]
      exact mul_le_one₀ (Real.rpow_le_one_of_one_le_of_nonpos (hbr _) (by linarith [W.a_gt]))
        (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
        (Real.rpow_le_one_of_one_le_of_nonpos (hbr _) (by linarith [W.b_gt]))
    have hv := (hb t ht z).trans (mul_le_of_le_one_right hC hw)
    nlinarith [(hk (u t) hc z).2,abs_nonneg (u t z)]

/-- Match an arbitrary characteristic family with the phase flow used for
the compact limit. This identifies the physical label in both solutions. -/
private theorem match_flow {T f₀ f} (Z : Characteristics .nonrelativistic T f₀ f)
    (F : F04Flow.GlobalField Phase) (S : ℝ) (hST : S < T)
    (hF : ∀ t ∈ Icc 0 S, ∀ z : Phase, F.toFun t z = (z.2,electricField f t z.1)) :
    ∀ t ∈ Icc 0 S, ∀ z : Phase, Z.flow t z = F04Flow.flow F t 0 z := by
  intro t ht z
  have hD (u : ℝ) (hu : u ∈ Icc 0 S) :=
    (Z.position u ⟨hu.1,hu.2.trans_lt hST⟩ z).prodMk (Z.momentum u ⟨hu.1,hu.2.trans_lt hST⟩ z)
  have hc : ContinuousOn (fun u => Z.flow u z) (Icc 0 S) :=
    fun u hu => (hD u hu).continuousWithinAt.mono (fun _ h => h.1)
  have hv (u : ℝ) (_hu : u ∈ Ico 0 S) : LipschitzOnWith F.K (F.toFun u) Set.univ :=
    (F.lipschitz u).lipschitzOnWith
  have heq := ODE_solution_unique_of_mem_Icc_right hv hc
    (fun u hu => by
      have hd := (hD u ⟨hu.1,hu.2.le⟩).mono (Set.Ici_subset_Ici.mpr hu.1)
      rw [hF u ⟨hu.1,hu.2.le⟩]
      exact hd)
    (fun _ _ => Set.mem_univ _)
    (F04Flow.flow_trajectory F 0 z).1.continuous.continuousOn
    (fun u _ => ((F04Flow.flow_trajectory F 0 z).2 u).hasDerivWithinAt)
    (fun _ _ => Set.mem_univ _)
    (by rw [Z.initial,F04Flow.flow_initial])
  exact heq ht

/-- A family with a common value and derivative bound and local agreement
with the original datum. Its elements may have different weighted derivative
bounds. -/
private structure Family (W : Exponents) (a : Phase → ℝ) (H B G : ℝ) where
  pos : 0 < H
  b : 0 ≤ B
  g : 0 ≤ G
  data : ℕ → Phase → ℝ
  sol : ℕ → Distribution
  old : ∀ n, HFM.InitialData W.legacy (data n)
  classical : ∀ n, HFM.GlobalClassical W.legacy .nonrelativistic (data n) (sol n)
  Z : ∀ n, Characteristics .nonrelativistic (H+1) (data n) (sol n)
  value : ∀ n z, |data n z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2
  grad : ∀ n z, ‖fderiv ℝ (data n) z‖ ≤ G
  agree : ∀ K : Set Phase, IsCompact K → ∃ N : ℕ, ∀ n, N ≤ n → ∀ z ∈ K, data n z = a z

private theorem family_exists (W : Exponents) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ a, InitialData W a →
      (∀ z, |a z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
      (∀ z, ‖fderiv ℝ a z‖ ≤ D) → ∀ H, 0 < H → Nonempty (Family W a H B G) := by
  classical
  obtain ⟨χ⟩ := MainChain.cutoff_exists
  obtain ⟨G,hG,hh⟩ := approximateInitialData_family W χ B D hB hD
  refine ⟨G,hG,?_⟩
  intro a ha hv hd H hH
  obtain ⟨A,hbounds⟩ := hh a ha hv hd
  choose f hf using fun n => Exists.imp (fun _ h => h.1)
    (HFM.theorem_1_1 W.legacy .nonrelativistic _ (A.legacy n))
  have hl (n : ℕ) := MainChain.global_restrict (hf n) (H+1) (by linarith)
  choose Z _ using fun n => HFM.Evolution.classical_characteristics W.legacy .nonrelativistic
    _ (H+1) (f n) (A.legacy n) (hl n)
  exact ⟨⟨hH,hB,hG,doubleCutoffData χ A.phase a,f,A.legacy,hf,Z,
    fun n z => (hbounds n z).1,fun n z => (hbounds n z).2,A.eventually_equal⟩⟩

variable {W : Exponents} {a : Phase → ℝ} {H B G : ℝ}

/-- A subsequence (with indices in the original family) stays in the
closed increment ball of radius L over [0,S]. -/
private def Good (F : Family W a H B G) (S L : ℝ) :=
  ∃ i : ℕ → ℕ, StrictMono i ∧ ∀ n, momentumIncrement (F.Z (i n)) S ≤ ENNReal.ofReal L

private theorem at_zero (F : Family W a H B G) (L : ℝ) : Good F 0 L := by
  refine ⟨id,strictMono_id,fun n => ?_⟩
  rw [zero_increment]
  exact bot_le

private theorem advance (F : Family W a H B G) (M : ℝ) (hM : 0 ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ s ∈ Icc (0:ℝ) H, ∀ r ∈ Icc s H,
      r ≤ s+δ → Good F s (M+1) → Good F r (M+2) := by
  obtain ⟨δ,hd,hd1,hh⟩ := one_step W B M H F.b hM F.pos
  refine ⟨δ,hd,hd1,?_⟩
  rintro s hs r hr he ⟨i,hi,hb⟩
  refine ⟨i,hi,fun n => ?_⟩
  exact hh _ _ (F.old (i n)) (F.value (i n))
    (MainChain.global_restrict (F.classical (i n)) (H+1) (by linarith [F.pos]))
    (F.Z (i n)) s hs r hr he (hb n)

private def Bounds (W : Exponents) (S C : ℝ) (u : Distribution) : Prop :=
  (∀ t ∈ Icc 0 S, ∀ z, |u t z| ≤ C * solutionWeight W .nonrelativistic t z ∧
      ‖fderiv ℝ (u t) z‖ ≤ C) ∧
  (∀ t ∈ Icc 0 S, ∀ x, ‖electricField u t x‖ ≤ C ∧ ‖spatialFieldDerivative u t x‖ ≤ C)

/-- Fix the constant before the datum, its approximating family and the
family's time horizon. -/
private theorem compactness (W : Exponents) (B G S L : ℝ)
    (hB : 0 ≤ B) (hG : 0 ≤ G) (hS : 0 < S) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, InitialData W a → ∀ H, S ≤ H →
      ∀ F : Family W a H B G, Good F S L →
      ∃ i : ℕ → ℕ, StrictMono i ∧ ∃ g : Distribution,
        LocalClassicalOn W .nonrelativistic a S g ∧
        V3Single.Limits S (fun n => F.data (i n)) (fun n => F.sol (i n)) a g ∧
        Bounds W S C g := by
  obtain ⟨C,hC,hh⟩ := uniform_slab_apriori W .nonrelativistic S B G L hS.le hB hG hL
  refine ⟨C,hC,?_⟩
  rintro a ha H hSH F ⟨i,hi,hq⟩
  have hpre (n : ℕ) := hh _ (H+1) (F.sol (i n)) (F.old (i n)) (by linarith)
    (F.value (i n)) (F.grad (i n))
    (MainChain.global_restrict (F.classical (i n)) _ (by linarith)) (F.Z (i n)) (hq n)
  have hagree (K : Set Phase) (hK : IsCompact K) :
      ∃ N : ℕ, ∀ n, N ≤ n → ∀ z ∈ K, F.data (i n) z = a z := by
    obtain ⟨N,hN⟩ := F.agree K hK
    exact ⟨N,fun n hn => hN (i n) (hn.trans (hi.id_le n))⟩
  obtain ⟨j,hj,g,hg,limits,hb⟩ := V3Single.compact_limit W a ha S hS (fun n => F.data (i n))
    hagree (fun n => F.sol (i n)) (fun n => legacy_solution W _ _ (F.classical (i n))) C hC
    (fun n t ht z => ((hpre n).1 t ht z).1)
    (fun n t ht z => ((hpre n).1 t ht z).2)
    (fun n => (hpre n).2.1)
  exact ⟨i ∘ j,hi.comp hj,g,hg,limits,hb⟩

/-- The key strict improvement. If the given solution has increment ≤ M,
compactness and uniqueness improve M+2 to M+1 on a subsequence. -/
private theorem improve (F : Family W a H B G) (ha : InitialData W a) {T u}
    (hu : LocalClassicalOpen W .nonrelativistic a T u)
    (Z : Characteristics .nonrelativistic T a u)
    (M : ℝ) (hM : 0 ≤ M) (S : ℝ) (hS : 0 < S) (hST : S < T) (hSH : S ≤ H)
    (hq : momentumIncrement Z S ≤ ENNReal.ofReal M) (hgood : Good F S (M+2)) :
    Good F S (M+1) := by
  obtain ⟨_,_,hc⟩ := compactness W B G S (M+2) F.b F.g hS (by linarith)
  obtain ⟨i,hi,g,hg,limits,_⟩ := hc a ha H hSH F hgood
  have eqn (t : ℝ) (ht : t ∈ Icc (0:ℝ) S) : g t = u t :=
    funext (local_closed_unique W _ a ha S S g u hg
      (open_restrict_closed W _ a S T hS.le hST u hu) t (by simpa only [min_self] using ht))
  obtain ⟨Fn,P,hn,hP,hconv,_⟩ := limits.transport
  have hp := match_flow Z P S hST (by
    intro t ht z
    rw [hP t ht z]
    unfold electricField density
    rw [eqn t ht])
  have hfn (n : ℕ) := match_flow (F.Z (i n)) (Fn n) S (by linarith) (hn n)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hconv 1 zero_lt_one)
  refine ⟨fun n => i (n+N),hi.comp (strictMono_id.add_const N),?_⟩
  intro n
  let k := n+N
  have hk : N ≤ k := Nat.le_add_left _ _
  refine iSup_le fun z => iSup_le fun t => ENNReal.ofReal_le_ofReal ?_
  have hd : ‖(F.Z (i k) |>.flow t z).2 - (Z.flow t z).2‖ ≤ 1 := by
    rw [hfn k t t.2 z,hp t t.2 z]
    exact (norm_snd_le (F04Flow.flow (Fn k) t 0 z - F04Flow.flow P t 0 z)).trans
      (hN k hk t t.2 z).1
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Z.flow t z).2 _).trans
    ((add_le_add hd (point_bound Z hM hq t t.2 z)).trans_eq (add_comm 1 M))

private theorem mono_Q {T f₀ f} (Z : Characteristics .nonrelativistic T f₀ f) :
    Monotone (momentumIncrement Z) := by
  intro s r h
  refine iSup_le fun z => iSup_le fun t => ?_
  exact le_iSup_of_le z (le_iSup_of_le (⟨t,t.2.1,t.2.2.trans h⟩ : Icc (0:ℝ) r) le_rfl)

/-- Propagate the family up to any specified positive target, and in fact
one short step beyond it, assuming Q ≤ M strictly before that target. -/
private theorem reach (F : Family W a H B G) (ha : InitialData W a) {T u}
    (hu : LocalClassicalOpen W .nonrelativistic a T u)
    (Z : Characteristics .nonrelativistic T a u)
    (M : ℝ) (hM : 0 ≤ M) (R : ℝ) (hR : 0 < R) (hRT : R ≤ T) (hRH : R+1 ≤ H)
    (hq : ∀ s ∈ Ico (0:ℝ) R, momentumIncrement Z s ≤ ENNReal.ofReal M) :
    ∃ s : ℝ, R < s ∧ s ≤ H ∧ Good F s (M+2) := by
  obtain ⟨δ,hδ,hδ1,hstep⟩ := advance F M hM
  have induct (n : ℕ) : ∃ s ∈ Icc (0:ℝ) H, Good F s (M+2) ∧
      (R < s ∨ (s < R ∧ (n:ℝ)*(δ/2) ≤ s)) := by
    induction n with
    | zero =>
      exact ⟨0,⟨le_rfl,F.pos.le⟩,at_zero F _,Or.inr ⟨hR,by simp⟩⟩
    | succ n ih =>
      obtain ⟨s,hs,hgood,hcase⟩ := ih
      rcases hcase with hdone|⟨hlt,hlo⟩
      · exact ⟨s,hs,hgood,Or.inl hdone⟩
      have hbetter : Good F s (M+1) := by
        rcases eq_or_lt_of_le hs.1 with he|hp
        · rw [← he]; exact at_zero F _
        · exact improve F ha hu Z M hM s hp (hlt.trans_le hRT) hs.2 (hq s ⟨hs.1,hlt⟩) hgood
      have htop : s+δ ≤ H := by linarith
      by_cases hex : R < s+δ
      · exact ⟨s+δ,⟨by linarith [hs.1],htop⟩,
          hstep s hs _ ⟨by linarith,htop⟩ le_rfl hbetter,Or.inl hex⟩
      · exact ⟨s+δ/2,⟨by linarith [hs.1],by linarith⟩,
          hstep s hs _ ⟨by linarith,by linarith⟩ (by linarith) hbetter,
          Or.inr ⟨by linarith,by push_cast; nlinarith⟩⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (R/(δ/2))
  have hbig := (div_lt_iff₀ (by positivity : 0 < δ/2)).mp hn
  obtain ⟨s,hs,hgood,ho⟩ := induct n
  exact ⟨s,ho.resolve_right (by rintro ⟨h1,h2⟩; linarith),hs.2,hgood⟩

/-- The datum enters the local horizon only through the indicated bounds. -/
theorem open_nonempty (W : Exponents) (a : Phase → ℝ) (ha : InitialData W a) :
    (openLifespans W .nonrelativistic a).Nonempty := by
  obtain ⟨B,hB,hv⟩ := ha.2.2.1
  obtain ⟨D,hD,hd⟩ := ha.2.2.2
  obtain ⟨G,hG,hh⟩ := family_exists W B D hB hD
  obtain ⟨F⟩ := hh a ha hv hd 1 zero_lt_one
  obtain ⟨δ,hδ,hδ1,hstep⟩ := advance F 0 le_rfl
  have hg := hstep 0 ⟨le_rfl,zero_le_one⟩ δ ⟨hδ.le,hδ1⟩ (by linarith) (at_zero F _)
  obtain ⟨_,_,hc⟩ := compactness W B G δ (0+2) hB hG hδ (by norm_num)
  obtain ⟨_,_,g,hg',_⟩ := hc a ha 1 hδ1 F hg
  exact ⟨δ,g,closed_to_open W _ a δ hδ g hg'⟩

/-- Local continuation follows directly from control of the given flow. -/
theorem extend (W : Exponents) (a : Phase → ℝ) (ha : InitialData W a) (T : ℝ)
    (u : Distribution) (hu : LocalClassicalOpen W .nonrelativistic a T u)
    (Z : Characteristics .nonrelativistic T a u) (M : ℝ) (hM : 0 ≤ M)
    (hq : ∀ t ∈ times T, momentumIncrement Z t ≤ ENNReal.ofReal M) :
    ∃ S : ℝ, T < S ∧ ∃ g : Distribution, LocalClassicalOpen W .nonrelativistic a S g ∧
      ∀ t ∈ times T, ∀ z, g t z = u t z := by
  obtain ⟨B,hB,hv⟩ := ha.2.2.1
  obtain ⟨D,hD,hd⟩ := ha.2.2.2
  obtain ⟨G,hG,hh⟩ := family_exists W B D hB hD
  obtain ⟨F⟩ := hh a ha hv hd (T+1) (by linarith [hu.positive_time])
  obtain ⟨S,hS,hSH,hgood⟩ := reach F ha hu Z M hM T hu.positive_time le_rfl le_rfl hq
  have hpos := hu.positive_time.trans hS
  obtain ⟨_,_,hc⟩ := compactness W B G S (M+2) hB hG hpos (by linarith)
  obtain ⟨_,_,g,hg,_⟩ := hc a ha _ hSH F hgood
  have hopen := closed_to_open W _ a S hpos g hg
  refine ⟨S,hS,g,hopen,fun t ht => ?_⟩
  exact local_open_unique W _ a ha S T g u hopen hu t (by rw [min_eq_right hS.le]; exact ht)

/-- Finite maximal time forces divergence. The proof uses extend, not the
impossibility of finite maximal time for the revised datum. -/
theorem momentum_blowup (W : Exponents) (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution)
    (h₀ : InitialData W f₀) (hf : LocalClassicalOpen W .nonrelativistic f₀ T f)
    (hmax : Numbered.MaximalAt W .nonrelativistic f₀ T f)
    (Z : Characteristics .nonrelativistic T f₀ f) :
    Tendsto (momentumIncrement Z) (𝓝[<] T) (𝓝 ⊤) := by
  refine tendsto_order.mpr ⟨?_, fun b hb => (not_top_lt hb).elim⟩
  intro b hb
  have hu : ∃ t ∈ times T, b < momentumIncrement Z t := by
    by_contra! h
    apply hmax
    exact extend W f₀ h₀ T f hf Z b.toReal ENNReal.toReal_nonneg
      (fun t ht => by rw [ENNReal.ofReal_toReal hb.ne]; exact h t ht)
  obtain ⟨t,ht,hb'⟩ := hu
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.2)] with r hr
  exact hb'.trans_le (mono_Q Z (le_of_lt hr))

/-- Conditional version of (6.6). All constants precede the datum, solution
and characteristic family. -/
theorem conditional_bounds (W : Exponents) (B D S M : ℝ)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hS : 0 < S) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, InitialData W a →
      (∀ z, |a z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
      (∀ z, ‖fderiv ℝ a z‖ ≤ D) → ∀ T, S < T → ∀ u,
      LocalClassicalOpen W .nonrelativistic a T u →
      ∀ Z : Characteristics .nonrelativistic T a u, momentumIncrement Z S ≤ ENNReal.ofReal M →
      (∀ t ∈ Icc 0 S, ∀ z, |u t z| ≤ C * solutionWeight W .nonrelativistic t z ∧
        ‖fderiv ℝ (u t) z‖ ≤ C) ∧
      (∀ t ∈ Icc 0 S, ∀ x, ‖electricField u t x‖ ≤ C ∧ ‖spatialFieldDerivative u t x‖ ≤ C) := by
  obtain ⟨G,hG,hh⟩ := family_exists W B D hB hD
  obtain ⟨C,hC,hc⟩ := compactness W B G S (M+2) hB hG hS (by linarith)
  refine ⟨C,hC,?_⟩
  intro a ha hv hd T hST u hu Z hq
  obtain ⟨F⟩ := hh a ha hv hd (S+1) (by linarith)
  obtain ⟨r,hr,_,i,hi,hib⟩ := reach F ha hu Z M hM S hS hST.le le_rfl
    (fun s hs => (mono_Q Z hs.2.le).trans hq)
  have hgood : Good F S (M+2) := ⟨i,hi,fun n => (mono_Q (F.Z (i n)) hr.le).trans (hib n)⟩
  obtain ⟨_,_,g,hg,_,hb,he⟩ := hc a ha _ (by linarith : S ≤ S+1) F hgood
  have eqn (t : ℝ) (ht : t ∈ Icc (0:ℝ) S) : g t = u t :=
    funext (local_closed_unique W _ a ha S S g u hg
      (open_restrict_closed W _ a S T hS.le hST u hu) t (by simpa only [min_self] using ht))
  constructor
  · intro t ht
    rw [←eqn t ht]
    exact hb t ht
  · intro t ht
    have hE : electricField u t = electricField g t := by
      unfold electricField density
      rw [eqn t ht]
    unfold spatialFieldDerivative
    rw [hE]
    exact he t ht

/-- Equation (6.6) in its four-norm form. -/
theorem eq_6_6 (W : Exponents) (B D S M : ℝ)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hS : 0 < S) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ f₀, InitialData W f₀ →
      (∀ z, |f₀ z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
      (∀ z, ‖fderiv ℝ f₀ z‖ ≤ D) →
      ∀ T, S < T → ∀ u, LocalClassicalOpen W .nonrelativistic f₀ T u →
        ∀ Z : Characteristics .nonrelativistic T f₀ u, momentumIncrement Z S ≤ ENNReal.ofReal M →
        (⨆ t ∈ Set.Icc (0:ℝ) S,
          (⨆ z, ENNReal.ofReal (|u t z| / solutionWeight W .nonrelativistic t z)) +
          (⨆ z, ENNReal.ofReal ‖fderiv ℝ (u t) z‖) +
          (⨆ x, ENNReal.ofReal ‖electricField u t x‖) +
          (⨆ x, ENNReal.ofReal ‖spatialFieldDerivative u t x‖)) ≤ ENNReal.ofReal C := by
  obtain ⟨K,hK,h⟩ := conditional_bounds W B D S M hB hD hS hM
  refine ⟨K+K+K+K+1, by positivity, ?_⟩
  intro f₀ h₀ hv hd T hT u hu Z hq
  obtain ⟨hf,he⟩ := h f₀ h₀ hv hd T hT u hu Z hq
  apply le_trans _ (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
  rw [ENNReal.ofReal_add (by positivity) hK, ENNReal.ofReal_add (by positivity) hK,
    ENNReal.ofReal_add hK hK]
  refine iSup₂_le fun t ht => add_le_add (add_le_add (add_le_add (iSup_le fun z => ?_)
    (iSup_le fun z => ENNReal.ofReal_le_ofReal (hf t ht z).2))
    (iSup_le fun x => ENNReal.ofReal_le_ofReal (he t ht x).1))
    (iSup_le fun x => ENNReal.ofReal_le_ofReal (he t ht x).2)
  have hw : 0 < solutionWeight W .nonrelativistic t z := by
    simp only [solutionWeight, spatialWeight, momentumWeight, gamma, bracket]
    positivity
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hw).mpr (hf t ht z).1)

/-- Maximal-lifespan alternative of Proposition 6.2. -/
theorem proposition_6_2 (W : Exponents) (f₀ : Phase → ℝ) (h₀ : InitialData W f₀) :
    (∃ f : Distribution, GlobalClassical W .nonrelativistic f₀ f ∧
      ∀ T g, LocalClassicalOpen W .nonrelativistic f₀ T g →
        ∀ t ∈ times T, ∀ z, g t z = f t z) ∨
    (∃ T f, LocalClassicalOpen W .nonrelativistic f₀ T f ∧ Numbered.MaximalAt W .nonrelativistic f₀ T f ∧
      (∀ U g, LocalClassicalOpen W .nonrelativistic f₀ U g →
        ∀ t ∈ times U, ∀ z, g t z = f t z) ∧
      ∀ Z : Characteristics .nonrelativistic T f₀ f,
        Tendsto (momentumIncrement Z) (𝓝[<] T) (𝓝 ⊤)) := by
  have hne := open_nonempty W f₀ h₀
  by_cases hb : BddAbove (openLifespans W .nonrelativistic f₀)
  · right
    obtain ⟨f,hf,hu⟩ := finite_maximal_solution W .nonrelativistic f₀ h₀ hne hb
      (local_open_unique W .nonrelativistic f₀ h₀)
    have hm : Numbered.MaximalAt W .nonrelativistic f₀ (sSup (openLifespans W .nonrelativistic f₀)) f := by
      rintro ⟨U,hU,g,hg,_⟩
      exact hU.not_ge (le_csSup hb ⟨g,hg⟩)
    exact ⟨_,f,hf,hm,fun U g hg t ht z => (hu U ⟨g,hg⟩ g hg t ht z).symm,
      momentum_blowup W f₀ _ f h₀ hf hm⟩
  · left
    obtain ⟨f,hf,_⟩ := global_of_open_solutions W .nonrelativistic f₀ h₀
      (fun S _ => by
        obtain ⟨U,hU,hSU⟩ := not_bddAbove_iff.mp hb S
        exact ⟨U,hSU,hU⟩)
    exact ⟨f,hf,fun T g hg => same_open_unique W _ f₀ T f g (global_open_restrict hf T hg.positive_time) hg⟩

open Lean in
run_cmd do
  for n in [``open_nonempty,``extend,``momentum_blowup,``conditional_bounds,
      ``eq_6_6,``proposition_6_2] do
    let axs ← collectAxioms n
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
    logInfo m!"{n} depends on {axs}"

end HFM.Revised.V3Continuation
