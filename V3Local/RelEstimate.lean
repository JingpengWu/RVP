import V3Local.ShortRel
import V3.ActionDerivative

/-!
# Proposition 2.2, Step 1 for the full initial class

Uniform estimates up to a given time, depending on the two initial
norm bounds and a bound for A on the slab. Adapted from RelValueUnit,
UnitField and V3Local.LocalNR. The compact approximants only require
the local strong-data result and continuation for bounded A.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped NNReal Topology ENNReal
open HFM.Evolution HFM.Evolution.Remaining HFM.Evolution.CrossingScalar
namespace HFM.Revised.V3Local.Rel
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

private theorem value_horizon (W : Exponents) (H B Q : ℝ) (hB : 0 ≤ B) (hQ : 0 ≤ Q) :
 ∃ M : ℝ, 0 ≤ M ∧ ∀ (S : ℝ), 0 ≤ S → S ≤ H → ∀ (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution),
 HFM.InitialData W.legacy f₀ → S < T →
 (∀ z, |f₀ z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
 LocalClassical W.legacy .relativistic f₀ T f →
 ∀ Z : Characteristics .relativistic T f₀ f, IncrementBound Z S Q →
 ∀ t ∈ Set.Icc 0 S, ∀ z, |f t z| ≤ M*solutionWeight W .relativistic t z := by
  obtain ⟨K,hK,hw⟩ := F05WeightLogDisplacement.phaseWeight_displacement W.legacy
  let M := B*Real.exp (K*H)*(1+Q)^W.b
  refine ⟨M, by dsimp [M]; positivity, ?_⟩
  intro S hS hS1 f₀ T f h₀ hST hb hf Z hinc t ht z
  let a := (Z.flow t).symm z
  have hz : Z.flow t a = z := (Z.flow t).apply_symm_apply z
  have htime : t ∈ times T := ⟨ht.1,ht.2.trans_lt hST⟩
  have hdisp : ‖z.1-a.1‖ ≤ S := by
    have ho (u : ℝ) (hu : u ∈ Set.Icc 0 t) :=
     (Z.position u ⟨hu.1,hu.2.trans_lt htime.2⟩ a).mono (show Set.Icc (0:ℝ) t ⊆ Set.Ici 0 from fun v hv => hv.1)
    have hh := norm_image_sub_le_of_norm_deriv_le_segment' ho
     (fun u _ => F04Velocity.norm_velocity_relativistic_le_one (Z.flow u a).2) t ⟨ht.1,le_rfl⟩
    have hh' : ‖z.1-a.1‖ ≤ t := by simpa [hz,Z.initial] using hh
    exact hh'.trans ht.2
  have hphase := hw (z.1,a.2) a
  have hn : ‖a-(z.1,a.2)‖ ≤ S := by
    change max ‖a.1-z.1‖ ‖a.2-a.2‖ ≤ S
    simpa [norm_sub_rev] using hdisp
  have hphase' := hphase.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn hK)) ((F05WeightLogDisplacement.phaseWeight_positive_contDiff W.legacy).2 (z.1,a.2)).le)
  have hp : 0 < momentumWeight W a.2 := Real.rpow_pos_of_pos (by unfold gamma bracket; positivity) _
  have hs : spatialWeight W a.1 ≤ Real.exp (K*S)*spatialWeight W z.1 := by
    apply (mul_le_mul_iff_left₀ hp).mp
    simpa [F05WeightLogDisplacement.phaseWeight,HFM.spatialWeight,HFM.momentumWeight,Exponents.legacy,spatialWeight,momentumWeight,mul_assoc,mul_comm,mul_left_comm] using hphase'
  have hg : gamma z.2 ≤ (1+Q)*gamma a.2 := by
    have hh : ENNReal.ofReal (gamma (Z.flow t a).2-gamma a.2) ≤ energyIncrement Z S := by
     unfold energyIncrement
     exact le_iSup_of_le a (le_iSup_of_le (⟨t,ht⟩ : Set.Icc (0:ℝ) S) le_rfl)
    change energyIncrement Z S ≤ ENNReal.ofReal Q at hinc
    have hh' := (ENNReal.ofReal_le_ofReal_iff hQ).mp (hh.trans hinc)
    rw [hz] at hh'
    have hga : 1 ≤ gamma a.2 := by
     unfold gamma bracket
     rw [Real.le_sqrt (by norm_num) (by positivity)]
     nlinarith [sq_nonneg ‖a.2‖]
    nlinarith
  have hm : momentumWeight W a.2 ≤ (1+Q)^W.b*momentumWeight W z.2 := by
    have hga : 0 < gamma a.2 := by unfold gamma bracket; positivity
    have hgz : 0 < gamma z.2 := by unfold gamma bracket; positivity
    have hh := Real.rpow_le_rpow_of_nonpos hgz hg (by linarith [W.b_gt] : -W.b ≤ 0)
    rw [Real.mul_rpow (by positivity) hga.le, Real.rpow_neg (by positivity : 0 ≤ 1+Q)] at hh
    change gamma a.2 ^ (-W.b) ≤ (1+Q)^W.b * gamma z.2 ^ (-W.b)
    have hpow : 0 < (1+Q)^W.b := Real.rpow_pos_of_pos (by positivity) _
    have hh' := mul_le_mul_of_nonneg_left hh hpow.le
    simpa only [← mul_assoc, mul_inv_cancel₀ hpow.ne', one_mul] using hh'
  have hval : f t z = f₀ a := by simpa [hz] using Z.transport t htime a
  rw [abs_of_nonneg (hf.nonneg t htime z), hval]
  calc
    _ ≤ B*spatialWeight W a.1*momentumWeight W a.2 := (le_abs_self _).trans (hb a)
    _ ≤ B*(Real.exp (K*S)*spatialWeight W z.1)*((1+Q)^W.b*momentumWeight W z.2) := by
     apply mul_le_mul
     · exact mul_le_mul_of_nonneg_left hs hB
     · exact hm
     · exact (Real.rpow_nonneg (by unfold gamma bracket; positivity) _)
     · exact mul_nonneg hB (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by unfold bracket; positivity) _))
    _ ≤ M*solutionWeight W .relativistic t z := by
     have he : Real.exp (K*S) ≤ Real.exp (K*H) := Real.exp_le_exp.mpr (by nlinarith)
     dsimp [M,solutionWeight]
     have hs0 : 0 ≤ spatialWeight W z.1 := Real.rpow_nonneg (by unfold bracket; positivity) _
     have hp0 : 0 ≤ momentumWeight W z.2 := Real.rpow_nonneg (by unfold gamma bracket; positivity) _
     nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ B*spatialWeight W z.1*((1+Q)^W.b*momentumWeight W z.2) by positivity)]

private theorem field_bound (W : Exponents) (H B Q : ℝ) (_hH : 0 ≤ H) (hB : 0 ≤ B) (hQ : 0 ≤ Q) :
 ∃ C : ℝ, 0 ≤ C ∧ ∀ S : ℝ, 0 ≤ S → S ≤ H →
 ∀ (f₀ : Phase → ℝ) (T : ℝ) (f : Distribution),
 HFM.InitialData W.legacy f₀ → S < T →
 (∀ z, |f₀ z| ≤ B*spatialWeight W z.1*momentumWeight W z.2) →
 LocalClassical W.legacy .relativistic f₀ T f →
 ∀ Z : Characteristics .relativistic T f₀ f, IncrementBound Z S Q →
 ∀ t ∈ Set.Icc 0 S, ∀ x,
 |density f t x| ≤ C*bracket x ^ (-F05.densityExponent W.legacy) ∧
 Integrable (fun y : Space => density f t y • coulomb (x-y)) ∧
 ‖electricField f t x‖ ≤ C := by
  obtain ⟨M,hM,he⟩ := value_horizon W H B Q hB hQ
  obtain ⟨C₀,hC₀,hmajor⟩ := HFM.F05.transported_density_majorant W.legacy 0 (le_refl 0)
  let A : Weights := ⟨HFM.F05.densityExponent W.legacy, W.b, 0,
    by unfold HFM.F05.densityExponent; change 1 < (1 + min W.a 3) / 2; have := W.a_gt; exact by linarith [lt_min W.a_gt (show (1:ℝ)<3 by norm_num)],
    W.b_gt, le_refl 0⟩
  let K := |8 * Real.pi * ∫ r in Set.Ici (0:ℝ), spatialProfile A r|
  refine ⟨C₀*M*(1+K), by dsimp [K]; positivity, ?_⟩
  intro S hS hS1 f₀ T f h₀ hST hb hf Z hinc t ht x
  have htt : t ∈ times T := ⟨ht.1, ht.2.trans_lt hST⟩
  have hen (z : Phase) : |f t z| ≤ M * transportedWeight W.legacy .relativistic 0 z :=
    by
    have hh := he S hS hS1 f₀ T f h₀ hST hb hf Z hinc t ht z
    simpa [solutionWeight,transportedWeight,zero_smul,sub_zero,HFM.spatialWeight,HFM.momentumWeight,Exponents.legacy,spatialWeight,momentumWeight] using hh
  have hm : Measurable (f t) := by
    have hc := hf.c1.continuousOn.comp_continuous
      (show Continuous (fun z : Phase => (t,z)) by fun_prop)
      (fun z => htt)
    exact hc.measurable
  have hd (y : Space) : |density f t y| ≤ C₀*M*HFM.spatialWeight A y := by
    simpa [HFM.spatialWeight,A,density] using (hmajor .relativistic 0 (by simp) (f t) M hm hM hen y).2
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




private theorem diff_le (p q r : Space) :
    gamma p - gamma r ≤ ‖p-q‖ + (gamma q - gamma r) := by
  linarith [(le_abs_self (gamma p - gamma q)).trans (ArXivV3.Action.gamma_lip p q)]

private theorem point_bound {T f₀ f} (Z : Characteristics .relativistic T f₀ f)
    {S Q : ℝ} (hQ : 0 ≤ Q) (h : energyIncrement Z S ≤ ENNReal.ofReal Q)
    (t : ℝ) (ht : t ∈ Icc 0 S) (z : Phase) : gamma (Z.flow t z).2 - gamma z.2 ≤ Q := by
  apply (ENNReal.ofReal_le_ofReal_iff hQ).mp
  refine le_trans ?_ h
  unfold energyIncrement
  refine le_iSup_of_le z ?_
  exact le_iSup (fun u : Set.Icc (0:ℝ) S => ENNReal.ofReal (gamma (Z.flow u z).2 - gamma z.2)) ⟨t,ht⟩

private theorem zero_increment {T f₀ f} (Z : Characteristics .relativistic T f₀ f) :
    energyIncrement Z 0 = 0 := by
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
      ∀ T, LocalClassical W.legacy .relativistic a T u →
      ∀ Z : Characteristics .relativistic T a u,
      ∀ s ∈ Icc (0:ℝ) H, ∀ r ∈ Icc s H, r < T → r ≤ s+δ →
        energyIncrement Z s ≤ ENNReal.ofReal (M+1) →
        energyIncrement Z r ≤ ENNReal.ofReal (M+2) := by
  obtain ⟨C,hC,hc⟩ := field_bound W H B (M+2) hH.le hB (by linarith)
  let δ := 1 / (2*(C+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have he : δ * (2*(C+1)) = 1 := div_mul_cancel₀ _ (by positivity)
  have hδ1 : δ ≤ 1 := by nlinarith
  have hsmall : C*δ < 1 := by nlinarith
  refine ⟨δ,hδ,hδ1,?_⟩
  intro a u ha hv T hu Z s hs r hr hrt hd hinit
  obtain ⟨A,hA,_,hrel⟩ := energy_real_control hu Z r (hs.1.trans hr.1) hrt
  have hrH : r ∈ Icc (0:ℝ) r := ⟨hs.1.trans hr.1,le_rfl⟩
  have hstart : A s ≤ M+1 := by
    apply (ENNReal.ofReal_le_ofReal_iff (by linarith : 0 ≤ M+1)).mp
    rwa [(hrel s ⟨hs.1,hr.1⟩).2]
  by_contra hbad
  have hbig : M+2 < A r := lt_of_not_ge fun h => hbad (by
    rw [← (hrel r hrH).2]; exact ENNReal.ofReal_le_ofReal h)
  obtain ⟨t,ht,heq⟩ := intermediate_value_Icc hr.1
    (hA.mono (Icc_subset_Icc hs.1 le_rfl)) (show M+2 ∈ Icc (A s) (A r) by
      exact ⟨by linarith,hbig.le⟩)
  have htH : t ∈ Icc (0:ℝ) H := ⟨hs.1.trans ht.1,ht.2.trans hr.2⟩
  have hit : energyIncrement Z t = ENNReal.ofReal (M+2) := by
    rw [← (hrel t ⟨htH.1,ht.2⟩).2,heq]
  have hb := hc t htH.1 htH.2 a T u ha (ht.2.trans_lt hrt) hv hu Z hit.le
  have hb' : energyIncrement Z t ≤ ENNReal.ofReal (C*δ+(M+1)) := by
    refine iSup_le fun z => iSup_le fun v => ENNReal.ofReal_le_ofReal ?_
    by_cases hv' : (v:ℝ) ≤ s
    · exact (point_bound Z (by linarith) hinit v ⟨v.2.1,hv'⟩ z).trans
        (le_add_of_nonneg_left (by positivity))
    have hsv := (not_le.mp hv').le
    have hODE (q : ℝ) (hq : q ∈ Set.Icc s t) :=
      (Z.momentum q ⟨hs.1.trans hq.1,hq.2.trans_lt (ht.2.trans_lt hrt)⟩ z).mono
        (fun _ (hw : _ ∈ Set.Icc s t) => hs.1.trans hw.1)
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hODE
      (fun q hq => (hb q ⟨hs.1.trans hq.1,hq.2⟩ (Z.flow q z).1).2.2)
      (convex_Icc s t) (left_mem_Icc.mpr ht.1) (show (v:ℝ) ∈ Icc s t from ⟨hsv,v.2.2⟩)
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hsv)] at hh
    exact (diff_le _ (Z.flow s z).2 _).trans
      (add_le_add (hh.trans (mul_le_mul_of_nonneg_left (by linarith [v.2.2,ht.2]) hC))
        (point_bound Z (by linarith) hinit s ⟨hs.1,le_rfl⟩ z))
  rw [hit] at hb'
  have hh := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C*δ+(M+1))).mp hb'
  linarith

/-- Match an arbitrary characteristic family with the phase flow used for
the compact limit. This identifies the physical label in both solutions. -/
private theorem match_flow {T f₀ f} (Z : Characteristics .relativistic T f₀ f)
    (F : F04Flow.GlobalField Phase) (S : ℝ) (hST : S < T)
    (hF : ∀ t ∈ Icc 0 S, ∀ z : Phase, F.toFun t z = (velocity .relativistic z.2,electricField f t z.1)) :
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

  old : ∀ n, HFM.InitialData W.legacy (data n)
  A : ∀ n, Segment W .relativistic (data n) H
  value : ∀ n z, |data n z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2
  grad : ∀ n z, ‖fderiv ℝ (data n) z‖ ≤ G
  agree : ∀ K : Set Phase, IsCompact K → ∃ N : ℕ, ∀ n, N ≤ n → ∀ z ∈ K, data n z = a z

private theorem family_exists (W : Exponents) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ a, InitialData W a →
      (∀ z, |a z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
      (∀ z, ‖fderiv ℝ a z‖ ≤ D) → ∀ H, 0 < H → Nonempty (Family W a H B G) := by
  classical
  obtain ⟨χ⟩ := MainChain.cutoff_exists
  obtain ⟨G,hG,hh⟩ := exact_initial_cutoffs W χ B D hB hD
  refine ⟨G,hG,?_⟩
  intro a ha hv hd H hH
  obtain ⟨hold,hbounds,hagree,_⟩ := hh a ha hv hd
  let A := fun n => (segment_exists W .relativistic _ (hold n) H hH).some
  exact ⟨⟨hH,hB,hG,cutoffData χ a,hold,A,
    fun n z => (hbounds n z).1,fun n z => (hbounds n z).2,hagree⟩⟩

variable {W : Exponents} {a : Phase → ℝ} {H B G : ℝ}

private def Good (F : Family W a H B G) (S L : ℝ) :=
  ∃ i : ℕ → ℕ, StrictMono i ∧ ∀ n, S < (F.A (i n)).T ∧
    energyIncrement (F.A (i n)).Z S ≤ ENNReal.ofReal L

private theorem at_zero (F : Family W a H B G) (L : ℝ) : Good F 0 L := by
  refine ⟨id,strictMono_id,fun n => ⟨(F.A n).local_sol.positive_time,?_⟩⟩
  rw [zero_increment]
  exact bot_le

private theorem mono_A {T f₀ f} (Z : Characteristics .relativistic T f₀ f) :
    Monotone (energyIncrement Z) := by
  intro s r h
  refine iSup_le fun z => iSup_le fun t => ?_
  exact le_iSup_of_le z (le_iSup_of_le (⟨t,t.2.1,t.2.2.trans h⟩ : Icc (0:ℝ) r) le_rfl)


private theorem advance (F : Family W a H B G) (M : ℝ) (hM : 0 ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ s ∈ Icc (0:ℝ) H, ∀ r ∈ Icc s H,
      r ≤ s+δ → Good F s (M+1) → Good F r (M+2) := by
  obtain ⟨δ,hd,hd1,hh⟩ := one_step W B M H F.b hM F.pos
  refine ⟨δ,hd,hd1,?_⟩
  rintro s hs r hr he ⟨i,hi,hb⟩
  refine ⟨i,hi,fun n => ?_⟩
  let L := F.A (i n)
  have h1 : energyIncrement L.Z s ≤ ENNReal.ofReal (M+1) := (hb n).2
  have step := hh _ _ (F.old (i n)) (F.value (i n)) L.T L.local_sol L.Z s hs
  have h2 (t : ℝ) (ht : t ∈ times L.T) (htr : t ≤ r) :
      energyIncrement L.Z t ≤ ENNReal.ofReal (M+2) := by
    rcases le_total t s with h|h
    · exact (mono_A L.Z h).trans (h1.trans (ENNReal.ofReal_le_ofReal (by linarith)))
    · exact step t ⟨h,htr.trans hr.2⟩ ht.2 (htr.trans he) h1
  have ht : r < L.T := L.past r (M+2) hr.2 h2
  exact ⟨ht,h2 r ⟨hs.1.trans hr.1,ht⟩ le_rfl⟩

private def Bounds (W : Exponents) (S C : ℝ) (u : Distribution) : Prop :=
  (∀ t ∈ Icc 0 S, ∀ z, |u t z| ≤ C * solutionWeight W .relativistic t z ∧
      ‖fderiv ℝ (u t) z‖ ≤ C) ∧
  (∀ t ∈ Icc 0 S, ∀ x, ‖electricField u t x‖ ≤ C ∧ ‖spatialFieldDerivative u t x‖ ≤ C)

/-- Fix the constant before the datum, its approximating family and the
family's time horizon. -/
private theorem compactness (W : Exponents) (B G S L : ℝ)
    (hB : 0 ≤ B) (hG : 0 ≤ G) (hS : 0 < S) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, InitialData W a → ∀ H, S ≤ H →
      ∀ F : Family W a H B G, Good F S L →
      ∃ i : ℕ → ℕ, StrictMono i ∧ (∀ n, S < (F.A (i n)).T) ∧ ∃ g : Distribution,
        LocalClassicalOn W .relativistic a S g ∧
        V3Local.Limits .relativistic S (fun n => F.data (i n)) (fun n => (F.A (i n)).f) a g ∧
        Bounds W S C g := by
  obtain ⟨C,hC,hh⟩ := uniform_slab_apriori W .relativistic S B G L hS.le hB hG hL
  refine ⟨C,hC,?_⟩
  rintro a ha H hSH F ⟨i,hi,hq⟩
  have hpre (n : ℕ) := hh _ (F.A (i n)).T (F.A (i n)).f (F.old (i n)) (hq n).1
    (F.value (i n)) (F.grad (i n))
    (F.A (i n)).local_sol (F.A (i n)).Z (hq n).2
  have hagree (K : Set Phase) (hK : IsCompact K) :
      ∃ N : ℕ, ∀ n, N ≤ n → ∀ z ∈ K, F.data (i n) z = a z := by
    obtain ⟨N,hN⟩ := F.agree K hK
    exact ⟨N,fun n hn => hN (i n) (hn.trans (hi.id_le n))⟩
  obtain ⟨j,hj,g,hg,limits,hb⟩ := V3Local.compact_limit W .relativistic a ha S hS (fun n => F.data (i n))
    hagree (fun n => (F.A (i n)).f) (fun n => restrict_inside W .relativistic _ _
      S C hS.le (hq n).1 hC _ (F.A (i n)).local_sol (hpre n).1) C hC
    (fun n t ht z => ((hpre n).1 t ht z).1)
    (fun n t ht z => ((hpre n).1 t ht z).2)
    (fun n => (hpre n).2.1)
  exact ⟨i ∘ j,hi.comp hj,fun n => (hq (j n)).1,g,hg,limits,hb⟩

/-- The key strict improvement. If the given solution has increment ≤ M,
compactness and uniqueness improve M+2 to M+1 on a subsequence. -/
private theorem improve (F : Family W a H B G) (ha : InitialData W a) {T u}
    (hu : LocalClassicalOpen W .relativistic a T u)
    (Z : Characteristics .relativistic T a u)
    (M : ℝ) (hM : 0 ≤ M) (S : ℝ) (hS : 0 < S) (hST : S < T) (hSH : S ≤ H)
    (hq : energyIncrement Z S ≤ ENNReal.ofReal M) (hgood : Good F S (M+2)) :
    Good F S (M+1) := by
  obtain ⟨_,_,hc⟩ := compactness W B G S (M+2) F.b F.g hS (by linarith)
  obtain ⟨i,hi,htime,g,hg,limits,_⟩ := hc a ha H hSH F hgood
  have eqn (t : ℝ) (ht : t ∈ Icc (0:ℝ) S) : g t = u t :=
    funext (local_closed_unique W _ a ha S S g u hg
      (open_restrict_closed W _ a S T hS.le hST u hu) t (by simpa only [min_self] using ht))
  obtain ⟨Fn,P,hn,hP,hconv,_⟩ := limits.transport
  have hp := match_flow Z P S hST (by
    intro t ht z
    rw [hP t ht z]
    unfold electricField density
    rw [eqn t ht])
  have hfn (n : ℕ) := match_flow (F.A (i n)).Z (Fn n) S (htime n) (hn n)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hconv 1 zero_lt_one)
  refine ⟨fun n => i (n+N),hi.comp (strictMono_id.add_const N),?_⟩
  intro n
  let k := n+N
  have hk : N ≤ k := Nat.le_add_left _ _
  refine ⟨htime k,?_⟩
  refine iSup_le fun z => iSup_le fun t => ENNReal.ofReal_le_ofReal ?_
  have hd : ‖((F.A (i k)).Z.flow t z).2 - (Z.flow t z).2‖ ≤ 1 := by
    rw [hfn k t t.2 z,hp t t.2 z]
    exact (norm_snd_le (F04Flow.flow (Fn k) t 0 z - F04Flow.flow P t 0 z)).trans
      (hN k hk t t.2 z).1
  exact (diff_le _ (Z.flow t z).2 _).trans
    ((add_le_add hd (point_bound Z hM hq t t.2 z)).trans_eq (add_comm 1 M))

/-- Propagate the family up to any specified positive target, and in fact
one short step beyond it, assuming A ≤ M strictly before that target. -/
private theorem reach (F : Family W a H B G) (ha : InitialData W a) {T u}
    (hu : LocalClassicalOpen W .relativistic a T u)
    (Z : Characteristics .relativistic T a u)
    (M : ℝ) (hM : 0 ≤ M) (R : ℝ) (hR : 0 < R) (hRT : R ≤ T) (hRH : R+1 ≤ H)
    (hq : ∀ s ∈ Ico (0:ℝ) R, energyIncrement Z s ≤ ENNReal.ofReal M) :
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

/-- Conditional estimate on page 8. All constants precede the datum, solution
and characteristic family. -/
theorem conditional_bounds (W : Exponents) (B D S M : ℝ)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hS : 0 < S) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, InitialData W a →
      (∀ z, |a z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
      (∀ z, ‖fderiv ℝ a z‖ ≤ D) → ∀ T, S < T → ∀ u,
      LocalClassicalOpen W .relativistic a T u →
      ∀ Z : Characteristics .relativistic T a u, energyIncrement Z S ≤ ENNReal.ofReal M →
      (∀ t ∈ Icc 0 S, ∀ z, |u t z| ≤ C * solutionWeight W .relativistic t z ∧
        ‖fderiv ℝ (u t) z‖ ≤ C) ∧
      (∀ t ∈ Icc 0 S, ∀ x, ‖electricField u t x‖ ≤ C ∧ ‖spatialFieldDerivative u t x‖ ≤ C) := by
  obtain ⟨G,hG,hh⟩ := family_exists W B D hB hD
  obtain ⟨C,hC,hc⟩ := compactness W B G S (M+2) hB hG hS (by linarith)
  refine ⟨C,hC,?_⟩
  intro a ha hv hd T hST u hu Z hq
  obtain ⟨F⟩ := hh a ha hv hd (S+1) (by linarith)
  obtain ⟨r,hr,_,i,hi,hib⟩ := reach F ha hu Z M hM S hS hST.le le_rfl
    (fun s hs => (mono_A Z hs.2.le).trans hq)
  have hgood : Good F S (M+2) := ⟨i,hi,fun n =>
    ⟨hr.trans (hib n).1,(mono_A (F.A (i n)).Z hr.le).trans (hib n).2⟩⟩
  obtain ⟨_,_,_,g,hg,_,hb,he⟩ := hc a ha _ (by linarith : S ≤ S+1) F hgood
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


#print axioms conditional_bounds
end HFM.Revised.V3Local.Rel
