import HFM.Revised.RunningSup
import HFM.Revised
import HFM.Framework.LocalConstructionSupport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
open MeasureTheory
namespace HFM.Revised

def logOsgoodModulus (r : ℝ) : ℝ :=
  if r = 0 then 0 else r * (1 + max 0 (Real.log r⁻¹))

def runningFlowDistance {d : Dynamics} {T : ℝ} {f₀ : Phase → ℝ}
    {f g : Distribution} (Z : Evolution.Characteristics d T f₀ f)
    (Y : Evolution.Characteristics d T f₀ g) (t : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ s ∈ Set.Icc 0 t, ∃ z : Phase,
    r = ‖(Z.flow s z).1 - (Y.flow s z).1‖ +
      ‖(Z.flow s z).2 - (Y.flow s z).2‖}


/-- A common finite bound on all label distances over a fixed time slab. -/
theorem flow_distance_uniform_bound (W : Exponents) (d : Dynamics)
    (f₀ : Phase → ℝ) (f g : Distribution) (T : ℝ) (hT : 0 ≤ T)
    (hf : GlobalClassical W d f₀ f) (hg : GlobalClassical W d f₀ g)
    (Z : Evolution.Characteristics d (T+1) f₀ f)
    (Y : Evolution.Characteristics d (T+1) f₀ g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Set.Icc 0 T, ∀ z : Phase,
      ‖(Z.flow s z).1 - (Y.flow s z).1‖ +
        ‖(Z.flow s z).2 - (Y.flow s z).2‖ ≤ K := by
  obtain ⟨Bf, hBf⟩ := hf.field_bounded T hT
  obtain ⟨Bg, hBg⟩ := hg.field_bounded T hT
  let B := |Bf| + |Bg|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hp (s : ℝ) (hs : s ∈ Set.Icc 0 T) (z : Phase) :
      ‖(Z.flow s z).2 - (Y.flow s z).2‖ ≤ B * s := by
    have hd (u : ℝ) (hu : u ∈ Set.Icc 0 s) :=
      ((Z.momentum u ⟨hu.1, by linarith [hs.2, hu.2]⟩ z).sub
        (Y.momentum u ⟨hu.1, by linarith [hs.2, hu.2]⟩ z)).mono
          (show Set.Icc 0 s ⊆ Set.Ici 0 from fun _ h => h.1)
    have hb (u : ℝ) (hu : u ∈ Set.Icc 0 s) :
        ‖electricField f u (Z.flow u z).1 - electricField g u (Y.flow u z).1‖ ≤ B := by
      have huf := (hBf u ⟨hu.1,hu.2.trans hs.2⟩ (Z.flow u z).1).1
      have hug := (hBg u ⟨hu.1,hu.2.trans hs.2⟩ (Y.flow u z).1).1
      have hn := norm_sub_le (electricField f u (Z.flow u z).1) (electricField g u (Y.flow u z).1)
      dsimp [B]
      linarith [le_abs_self Bf, le_abs_self Bg]
    have hh := norm_image_sub_le_of_norm_deriv_le_segment' hd (fun u hu => hb u ⟨hu.1,hu.2.le⟩) s ⟨hs.1,le_rfl⟩
    simpa [Z.initial, Y.initial] using hh
  have hx (s : ℝ) (hs : s ∈ Set.Icc 0 T) (z : Phase) :
      ‖(Z.flow s z).1 - (Y.flow s z).1‖ ≤ (B*T)*s := by
    have hd (u : ℝ) (hu : u ∈ Set.Icc 0 s) :=
      ((Z.position u ⟨hu.1, by linarith [hs.2, hu.2]⟩ z).sub
        (Y.position u ⟨hu.1, by linarith [hs.2, hu.2]⟩ z)).mono
          (show Set.Icc 0 s ⊆ Set.Ici 0 from fun _ h => h.1)
    have hb (u : ℝ) (hu : u ∈ Set.Icc 0 s) :
        ‖velocity d (Z.flow u z).2 - velocity d (Y.flow u z).2‖ ≤ B*T := by
      have hv := (HFM.F04Velocity.lipschitzWith_velocity d).norm_sub_le (Z.flow u z).2 (Y.flow u z).2
      have hh := hp u ⟨hu.1, hu.2.trans hs.2⟩ z
      simp only [NNReal.coe_one, one_mul] at hv
      exact hv.trans (hh.trans (mul_le_mul_of_nonneg_left (hu.2.trans hs.2) hB))
    have hh := norm_image_sub_le_of_norm_deriv_le_segment' hd (fun u hu => hb u ⟨hu.1,hu.2.le⟩) s ⟨hs.1,le_rfl⟩
    simpa [Z.initial, Y.initial] using hh
  refine ⟨B*T*T+B*T, by positivity, ?_⟩
  intro s hs z
  have h1 := hp s hs z
  have h2 := hx s hs z
  nlinarith [mul_nonneg hB (sub_nonneg.mpr hs.2), mul_nonneg (mul_nonneg hB hT) (sub_nonneg.mpr hs.2)]



/-- Boundedness and pointwise control needed to interpret the real supremum. -/
theorem running_distance_controls_labels (W : Exponents) (d : Dynamics)
    (f₀ : Phase → ℝ) (f g : Distribution) (T : ℝ) (hT : 0 ≤ T)
    (hf : GlobalClassical W d f₀ f) (hg : GlobalClassical W d f₀ g)
    (Z : Evolution.Characteristics d (T+1) f₀ f)
    (Y : Evolution.Characteristics d (T+1) f₀ g) :
    ∀ t ∈ Set.Icc 0 T,
      BddAbove {r : ℝ | ∃ s ∈ Set.Icc 0 t, ∃ z : Phase,
        r = ‖(Z.flow s z).1 - (Y.flow s z).1‖ +
          ‖(Z.flow s z).2 - (Y.flow s z).2‖} ∧
      ∀ s ∈ Set.Icc 0 t, ∀ z : Phase,
        ‖(Z.flow s z).1 - (Y.flow s z).1‖ +
          ‖(Z.flow s z).2 - (Y.flow s z).2‖ ≤
            runningFlowDistance Z Y t := by
  obtain ⟨K, hK, hb⟩ := flow_distance_uniform_bound W d f₀ f g T hT hf hg Z Y
  intro t ht
  have hbounded : BddAbove {r : ℝ | ∃ s ∈ Set.Icc 0 t, ∃ z : Phase,
        r = ‖(Z.flow s z).1 - (Y.flow s z).1‖ +
          ‖(Z.flow s z).2 - (Y.flow s z).2‖} := by
    refine ⟨K, ?_⟩
    rintro r ⟨s, hs, z, rfl⟩
    exact hb s ⟨hs.1, hs.2.trans ht.2⟩ z
  refine ⟨hbounded, ?_⟩
  intro s hs z
  apply le_csSup hbounded
  exact ⟨s,hs,z,rfl⟩




theorem running_distance_nonneg (W : Exponents) (d : Dynamics)
    (f₀ : Phase → ℝ) (f g : Distribution) (T : ℝ) (hT : 0 ≤ T)
    (hf : GlobalClassical W d f₀ f) (hg : GlobalClassical W d f₀ g)
    (Z : Evolution.Characteristics d (T+1) f₀ f)
    (Y : Evolution.Characteristics d (T+1) f₀ g) :
    ∀ t ∈ Set.Icc 0 T, 0 ≤ runningFlowDistance Z Y t := by
  intro t ht
  have hh := (running_distance_controls_labels W d f₀ f g T hT hf hg Z Y t ht).2 0 ⟨le_refl 0,ht.1⟩ (0 : Phase)
  simpa [Z.initial,Y.initial] using hh

theorem running_distance_zero {d : Dynamics} {T : ℝ} {f₀ : Phase → ℝ}
    {f g : Distribution} (Z : Evolution.Characteristics d T f₀ f)
    (Y : Evolution.Characteristics d T f₀ g) :
    runningFlowDistance Z Y 0 = 0 := by
  have he : {r : ℝ | ∃ s ∈ Set.Icc 0 0, ∃ z : Phase,
    r = ‖(Z.flow s z).1 - (Y.flow s z).1‖ + ‖(Z.flow s z).2 - (Y.flow s z).2‖} = {0} := by
    ext r
    simp only [Set.mem_setOf_eq, Set.mem_Icc, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s,hs,z,hr⟩
      have : s=0 := le_antisymm hs.2 hs.1
      simpa [this,Z.initial,Y.initial] using hr
    · intro hr
      subst r
      exact ⟨0,⟨le_refl 0,le_refl 0⟩,0,by simp [Z.initial,Y.initial]⟩
  unfold runningFlowDistance
  rw [he,csSup_singleton]


theorem running_distance_continuous (W : Exponents) (d : Dynamics)
    (f₀ : Phase → ℝ) (f g : Distribution) (T : ℝ) (hT : 0 ≤ T)
    (hf : GlobalClassical W d f₀ f) (hg : GlobalClassical W d f₀ g)
    (Z : Evolution.Characteristics d (T+1) f₀ f)
    (Y : Evolution.Characteristics d (T+1) f₀ g) :
    ContinuousOn (runningFlowDistance Z Y) (Set.Icc 0 T) := by
  obtain ⟨K,hK,hb⟩ := flow_distance_uniform_bound W d f₀ f g T hT hf hg Z Y
  obtain ⟨Bf,hfB⟩ := hf.field_bounded T hT
  obtain ⟨Bg,hgB⟩ := hg.field_bounded T hT
  let B := |Bf|+|Bg|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let F := fun t z => ‖(Z.flow t z).1-(Y.flow t z).1‖ + ‖(Z.flow t z).2-(Y.flow t z).2‖
  have hstep (a b : ℝ) (ha : a ∈ Set.Icc 0 T) (hb' : b ∈ Set.Icc 0 T)
      (hab : a ≤ b) (z : Phase) : |F b z-F a z| ≤ (K+B)*(b-a) := by
    have hpder (u : ℝ) (hu : u ∈ Set.Icc a b) :=
      ((Z.momentum u ⟨ha.1.trans hu.1, by linarith [hu.2,hb'.2]⟩ z).sub
       (Y.momentum u ⟨ha.1.trans hu.1, by linarith [hu.2,hb'.2]⟩ z)).mono
        (show Set.Icc a b ⊆ Set.Ici 0 from fun _ h => ha.1.trans h.1)
    have hxder (u : ℝ) (hu : u ∈ Set.Icc a b) :=
      ((Z.position u ⟨ha.1.trans hu.1, by linarith [hu.2,hb'.2]⟩ z).sub
       (Y.position u ⟨ha.1.trans hu.1, by linarith [hu.2,hb'.2]⟩ z)).mono
        (show Set.Icc a b ⊆ Set.Ici 0 from fun _ h => ha.1.trans h.1)
    have hpbound (u : ℝ) (hu : u ∈ Set.Ico a b) :
        ‖electricField f u (Z.flow u z).1-electricField g u (Y.flow u z).1‖ ≤ B := by
      have h1 := (hfB u ⟨ha.1.trans hu.1,hu.2.le.trans hb'.2⟩ (Z.flow u z).1).1
      have h2 := (hgB u ⟨ha.1.trans hu.1,hu.2.le.trans hb'.2⟩ (Y.flow u z).1).1
      have hh := norm_sub_le (electricField f u (Z.flow u z).1) (electricField g u (Y.flow u z).1)
      dsimp [B]
      linarith [le_abs_self Bf,le_abs_self Bg]
    have hxbound (u : ℝ) (hu : u ∈ Set.Ico a b) :
        ‖velocity d (Z.flow u z).2-velocity d (Y.flow u z).2‖ ≤ K := by
      have hh := (HFM.F04Velocity.lipschitzWith_velocity d).norm_sub_le (Z.flow u z).2 (Y.flow u z).2
      simp only [NNReal.coe_one,one_mul] at hh
      have hbb := hb u ⟨ha.1.trans hu.1,hu.2.le.trans hb'.2⟩ z
      exact hh.trans (by linarith [norm_nonneg ((Z.flow u z).1-(Y.flow u z).1)])
    have hpp := norm_image_sub_le_of_norm_deriv_le_segment' hpder hpbound b ⟨hab,le_rfl⟩
    have hxx := norm_image_sub_le_of_norm_deriv_le_segment' hxder hxbound b ⟨hab,le_rfl⟩
    simp only [Pi.sub_apply] at hpp hxx
    have hpn := abs_norm_sub_norm_le ((Z.flow b z).2-(Y.flow b z).2) ((Z.flow a z).2-(Y.flow a z).2)
    have hxn := abs_norm_sub_norm_le ((Z.flow b z).1-(Y.flow b z).1) ((Z.flow a z).1-(Y.flow a z).1)
    have hsum := abs_add_le (‖(Z.flow b z).1-(Y.flow b z).1‖-‖(Z.flow a z).1-(Y.flow a z).1‖)
      (‖(Z.flow b z).2-(Y.flow b z).2‖-‖(Z.flow a z).2-(Y.flow a z).2‖)
    dsimp [F]
    have he : ‖(Z.flow b z).1-(Y.flow b z).1‖+‖(Z.flow b z).2-(Y.flow b z).2‖-
      (‖(Z.flow a z).1-(Y.flow a z).1‖+‖(Z.flow a z).2-(Y.flow a z).2‖) =
      (‖(Z.flow b z).1-(Y.flow b z).1‖-‖(Z.flow a z).1-(Y.flow a z).1‖)+
      (‖(Z.flow b z).2-(Y.flow b z).2‖-‖(Z.flow a z).2-(Y.flow a z).2‖) := by ring
    rw [he]
    nlinarith
  have hl : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ z,
      |F t z-F s z| ≤ (K+B)*|t-s| := by
    intro t ht s hs z
    rcases le_total s t with h|h
    · simpa [abs_of_nonneg (sub_nonneg.mpr h)] using hstep s t hs ht h z
    · rw [abs_sub_comm (F t z) (F s z),abs_sub_comm t s,abs_of_nonneg (sub_nonneg.mpr h)]
      exact hstep t s ht hs h z
  exact (running_sup_lipschitz F T (K+B) K hT (add_nonneg hK hB) hb hl).continuousOn

end HFM.Revised
