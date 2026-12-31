import V3Local.HalfOpen
import V3Local.Trajectories
import V3Local.ShortRel
import V3Local.LocalNR

/-!
# Formulas (1.2), (2.1), (6.1), Propositions 2.2 and 6.2

The ODE determines the trajectories. In particular a candidate in (1.2)
does not need to be supplied with any change-of-variables properties.
The maximality assertions now include a comparison of the time domains.
-/
noncomputable section
open MeasureTheory Set Filter HFM.Revised HFM.Evolution HFM.Evolution.Remaining
open scoped ENNReal NNReal Topology
namespace ArXivV3.Paper
set_option maxHeartbeats 1400000
variable {W : Exponents} {d : HFM.Dynamics} {a : Z → ℝ} {f : F} {T : ℝ}

def curves (C : Characteristics d T a f) : Paths := fun t z => C.flow t z

theorem curves_flow (C : Characteristics d T a f) : Flow (isRel d) f T (curves C) := by
  refine ⟨C.initial,?_,C.momentum⟩
  intro t ht z
  rw [speed_eq]
  exact C.position t ht z

theorem paths_unique (hf : LocalClassicalOpen W d a T f)
    {L Y : Paths} (h : Flow (isRel d) f T L) (g : Flow (isRel d) f T Y) :
    EqOn L Y (Ico 0 T) := by
  intro S hS
  funext z
  obtain ⟨B,hB⟩ := hf.field_bounded S hS
  let K : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
  let v : ℝ → Z → Z := fun s y => (speed (isRel d) y.2,force f s y.1)
  have hsub (s : ℝ) (hs : s ∈ Icc 0 S) : s ∈ Ico 0 T := ⟨hs.1,hs.2.trans_lt hS.2⟩
  have hv (s : ℝ) (hs : s ∈ Ico 0 S) : LipschitzOnWith (max 1 K) (v s) Set.univ := by
    have ht : s ∈ Icc 0 S := ⟨hs.1,hs.2.le⟩
    have hE : LipschitzWith K (HFM.electricField f s) := by
      apply lipschitzWith_of_nnnorm_fderiv_le (hf.field_differentiable s (hsub s ht))
      intro x
      change ‖HFM.spatialFieldDerivative f s x‖₊ ≤ K
      exact_mod_cast ((hB s ht x).2.trans (le_max_left B 0))
    apply LipschitzOnWith.of_dist_le_mul
    intro x _ y _
    dsimp only [v]
    rw [Prod.dist_eq,speed_eq,speed_eq,force_eq]
    apply max_le
    · exact ((HFM.F04Velocity.lipschitzWith_velocity d).dist_le_mul x.2 y.2).trans
        (mul_le_mul (by exact_mod_cast le_max_left (1:ℝ≥0) K)
          (show dist x.2 y.2 ≤ dist x y by rw [Prod.dist_eq]; exact le_max_right _ _)
          dist_nonneg (by positivity))
    · exact (hE.dist_le_mul x.1 y.1).trans
        (mul_le_mul (by exact_mod_cast le_max_right (1:ℝ≥0) K)
          (show dist x.1 y.1 ≤ dist x y by rw [Prod.dist_eq]; exact le_max_left _ _)
          dist_nonneg (by positivity))
  have hd {X : Paths} (k : Flow (isRel d) f T X) (s : ℝ) (hs : s ∈ Icc 0 S) :
      HasDerivWithinAt (fun t => X t z) (v s (X s z)) (Ici 0) s :=
    (k.position s (hsub s hs) z).prodMk (k.momentum s (hsub s hs) z)
  have hc {X : Paths} (k : Flow (isRel d) f T X) :
      ContinuousOn (fun t => X t z) (Icc 0 S) :=
    fun s hs => (hd k s hs).continuousWithinAt.mono Icc_subset_Ici_self
  have he := ODE_solution_unique_of_mem_Icc_right hv (hc h)
    (fun s hs => (hd h s ⟨hs.1,hs.2.le⟩).mono (Ici_subset_Ici.mpr hs.1))
    (fun _ _ => mem_univ _) (hc g)
    (fun s hs => (hd g s ⟨hs.1,hs.2.le⟩).mono (Ici_subset_Ici.mpr hs.1))
    (fun _ _ => mem_univ _) (by rw [h.start,g.start])
  exact he ⟨hS.1,le_rfl⟩

/-- A genuine C¹, measure-preserving characteristic flow exists.
Every family satisfying the ODE agrees with it wherever defined. -/
theorem eq_1_2 (W : Exponents) (d : HFM.Dynamics) (a : Z → ℝ) (T : ℝ) (f : F)
    (hf : HalfOpen W.a W.b (isRel d) a T f) :
    ∃ Y : Paths, Flow (isRel d) f T Y ∧
      (∀ t ∈ Ico 0 T, MeasurePreserving (Y t) volume volume ∧
        (∀ z, f t (Y t z) = a z) ∧ ContDiff ℝ 1 (Y t) ∧
        ∃ U : Z → Z, ContDiff ℝ 1 U ∧ Function.LeftInverse U (Y t) ∧ Function.RightInverse U (Y t)) ∧
      ∀ L, Flow (isRel d) f T L → EqOn L Y (Ico 0 T) := by
  have h := (halfOpen_iff W d a T f).mp hf
  obtain ⟨C,hC⟩ := OpenFlow.classical_characteristics W d a T f h
  refine ⟨curves C,curves_flow C,?_,fun _ hL => paths_unique h hL (curves_flow C)⟩
  intro t ht
  exact ⟨C.preserve t ht,C.transport t ht,(hC t ht).1,(C.flow t).symm,(hC t ht).2,
    (C.flow t).symm_apply_apply,(C.flow t).apply_symm_apply⟩

theorem eq_2_1 {Y : Paths} (C : Characteristics .relativistic T a f)
    (he : EqOn Y (curves C) (Ico 0 T)) (s : ℝ) (hs : s < T) :
    A Y s = energyIncrement C s := by
  unfold A energyIncrement
  refine iSup_congr fun z => iSup_congr fun t => ?_
  rw [he (show (t:ℝ) ∈ Ico 0 T from ⟨t.2.1,t.2.2.trans_lt hs⟩)]
  rfl

theorem eq_6_1 {Y : Paths} (C : Characteristics .nonrelativistic T a f)
    (he : EqOn Y (curves C) (Ico 0 T)) (s : ℝ) (hs : s < T) :
    Q Y s = momentumIncrement C s := by
  unfold Q momentumIncrement
  refine iSup_congr fun z => iSup_congr fun t => ?_
  rw [he (show (t:ℝ) ∈ Ico 0 T from ⟨t.2.1,t.2.2.trans_lt hs⟩)]
  rfl

private theorem infinite_case (hf : GlobalClassical W d a f)
    (he : ∀ U g, LocalClassicalOpen W d a U g →
        ∀ t ∈ times U, ∀ z, g t z = f t z) :
    Alternative W.a W.b (isRel d) a := by
  refine Or.inl ⟨f,(classical_iff W d a f).mpr hf,?_,?_⟩
  · intro g hg t ht
    have h := (classical_iff W d a g).mp hg
    exact he (t+1) g (global_open_restrict h _ (by linarith)) t ⟨ht,by linarith⟩
  · intro T g hg
    exact he T g ((halfOpen_iff W d a T g).mp hg)

private theorem finite_case (hf : LocalClassicalOpen W d a T f)
    (hm : Numbered.MaximalAt W d a T f)
    (he : ∀ U g, LocalClassicalOpen W d a U g →
        ∀ t ∈ times U, ∀ z, g t z = f t z)
    (hb : ∀ Y, Flow (isRel d) f T Y →
      Tendsto (if isRel d then A Y else Q Y) (𝓝[<] T) (𝓝 ⊤)) :
    Alternative W.a W.b (isRel d) a := by
  have hs := (halfOpen_iff W d a T f).mpr hf
  obtain ⟨Y,hY,_⟩ := eq_1_2 W d a T f hs
  refine Or.inr ⟨T,f,hs,(maximal_iff W d a T f).mpr hm,?_,⟨Y,hY⟩,hb⟩
  intro U g hg
  have h := (halfOpen_iff W d a U g).mp hg
  refine ⟨?_,he U g h⟩
  by_contra! ht
  exact hm ⟨U,ht,g,h,fun t h' => he U g h t ⟨h'.1,h'.2.trans ht⟩⟩

theorem proposition_2_2 (a b : ℝ) (ha : 1 < a) (hb : 3 < b) (u : Z → ℝ) (hu : Data a b u) :
    Alternative a b true u := by
  let W : Exponents := ⟨a,b,ha,hb⟩
  have hd := (initialData_iff_manuscriptData W u).mpr ((manuscript_data_iff W u).mp hu)
  rcases V3Local.proposition_2_2 W u hd with ⟨f,hf,he⟩|⟨T,f,hf,hm,he,hb⟩
  · exact infinite_case hf he
  refine finite_case hf hm he ?_
  intro Y hY
  obtain ⟨C,_⟩ := OpenFlow.classical_characteristics W _ u T f hf
  have hi := paths_unique hf hY (curves_flow C)
  change Tendsto (A Y) _ _
  apply (hb C).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (eq_2_1 C hi s hs).symm

theorem proposition_6_2 (a b : ℝ) (ha : 1 < a) (hb : 3 < b) (u : Z → ℝ) (hu : Data a b u) :
    Alternative a b false u := by
  let W : Exponents := ⟨a,b,ha,hb⟩
  have hd := (initialData_iff_manuscriptData W u).mpr ((manuscript_data_iff W u).mp hu)
  rcases V3Local.NR.proposition_6_2 W u hd with ⟨f,hf,he⟩|⟨T,f,hf,hm,he,hb⟩
  · exact infinite_case hf he
  refine finite_case hf hm he ?_
  intro Y hY
  obtain ⟨C,_⟩ := OpenFlow.classical_characteristics W _ u T f hf
  have hi := paths_unique hf hY (curves_flow C)
  change Tendsto (Q Y) _ _
  apply (hb C).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (eq_6_1 C hi s hs).symm

#print axioms eq_1_2
#print axioms proposition_2_2
#print axioms proposition_6_2
end ArXivV3.Paper
