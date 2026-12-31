import V3Local.Closed
import HFM.Revised.Numbered.Continuation
import HFM.Revised.Numbered.Family

/-!
# Local candidates and the original manuscript entry

Every candidate on [0,T) from (1.1), (1.6) is accepted by the local
uniqueness theorem. We can now check the exact type including the last
local extension clause of HFM.Revised.theorem_1_1_manuscript.
-/
noncomputable section
open MeasureTheory Filter Set HFM.Revised
open scoped ENNReal Topology
namespace ArXivV3.Paper
set_option maxHeartbeats 1600000

theorem halfOpen_iff (W : Exponents) (d : HFM.Dynamics) (u : Z → ℝ) (T : ℝ) (f : F) :
    HalfOpen W.a W.b (isRel d) u T f ↔ LocalClassicalOpen W d u T f := by
  constructor
  · rintro ⟨hT,h⟩
    have sub (s : ℝ) (hs : s ∈ Ico (0:ℝ) T) :
        ∃ R : ℝ, 0 < R ∧ s < R ∧ Slab W.a W.b (isRel d) u R f := by
      obtain ⟨r,hsr,hrt⟩ := exists_between hs.2
      exact ⟨r,hs.1.trans_lt hsr,hsr,h r (hs.1.trans_lt hsr) hrt⟩
    refine {
      positive_time := hT
      c1 := ?_
      initial := (h (T/2) (by linarith) (by linarith)).trace
      nonneg := ?_
      density_integrable := ?_
      field_integrable := ?_
      field_differentiable := ?_
      vlasov := ?_
      weighted_bound := ?_
      derivative_bound := ?_
      field_continuous := ?_
      field_derivative_continuous := ?_
      field_bounded := ?_ }
    · intro q hq
      obtain ⟨R,_,hR,k⟩ := sub _ hq
      apply (k.c1 q ⟨hq.1,hR.le⟩).mono_of_mem_nhdsWithin
      have ho : {s : ℝ × Z | s.1 < R} ∈ 𝓝 q :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds hR
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ho] with s hs h'
      exact ⟨hs.1,le_of_lt h'⟩
    · intro t ht
      obtain ⟨_,_,hr,k⟩ := sub t ht
      exact k.nonneg t ⟨ht.1,hr.le⟩
    · intro t ht x
      obtain ⟨_,_,hr,k⟩ := sub t ht
      exact (k.integrals t ⟨ht.1,hr.le⟩ x).1
    · intro t ht x
      obtain ⟨_,_,hr,k⟩ := sub t ht
      exact (k.integrals t ⟨ht.1,hr.le⟩ x).2
    · intro t ht
      obtain ⟨_,_,hr,k⟩ := sub t ht
      exact k.diff t ⟨ht.1,hr.le⟩
    · intro t ht x p
      obtain ⟨_,_,hr,k⟩ := sub t ht
      rw [(k.interior t ⟨ht.1,hr⟩ (x,p)).derivWithin (uniqueDiffOn_Ici 0 t ht.1)]
      exact k.transport_total t ⟨ht.1,hr.le⟩ x p
    · intro t ht
      obtain ⟨_,_,hr,k⟩ := sub t ht
      obtain ⟨C,hC,hb⟩ := k.pointwise
      exact ⟨C,hC,fun s hs z => (hb s ⟨hs.1,hs.2.trans hr.le⟩ z).1⟩
    · intro t ht
      obtain ⟨_,_,hr,k⟩ := sub t ht
      obtain ⟨C,hC,hb⟩ := k.pointwise
      exact ⟨C,hC,fun s hs z => (hb s ⟨hs.1,hs.2.trans hr.le⟩ z).2⟩
    · intro t ht
      obtain ⟨_,_,hr,k⟩ := sub t ht
      exact k.cont.mono (fun q hq => ⟨hq.1,hq.2.trans hr.le⟩)
    · intro t ht
      obtain ⟨_,_,hr,k⟩ := sub t ht
      exact k.contD.mono (fun q hq => ⟨hq.1,hq.2.trans hr.le⟩)
    · intro t ht
      obtain ⟨_,_,hr,k⟩ := sub t ht
      obtain ⟨B,hB⟩ := k.bdd
      exact ⟨B,fun s hs x => hB s ⟨hs.1,hs.2.trans hr.le⟩ x⟩
  · intro hf
    refine ⟨hf.positive_time,?_⟩
    intro R hR hr
    exact of_representative hR (open_restrict_closed W d u R T hR.le hr f hf)
      (fun _ _ => rfl)

theorem maximal_iff (W : Exponents) (d : HFM.Dynamics) (u : Z → ℝ) (T : ℝ) (f : F) :
    Inextendible W.a W.b (isRel d) u T f ↔ Numbered.MaximalAt W d u T f := by
  simp only [Inextendible,Numbered.MaximalAt,halfOpen_iff,HFM.Evolution.times]

/-- Both directions re-use exactly the specified constant B and the same initial data and solution. -/
theorem family_iff (W : Exponents) (T B : ℝ) (u : Z → ℝ) (f : F) :
    (Data W.a W.b u ∧
      lpNorm (fun z : Z => jp z.1 ^ W.a * jp z.2 ^ W.b * u z) ∞ volume ≤ B ∧
      HalfOpen W.a W.b true u T f) ↔
    ∃ s : Numbered.Family.Sample W T B, s.initial = u ∧ s.solution = f := by
  constructor
  · rintro ⟨hd,hB,hf⟩
    exact Numbered.Family.covers W T B u f ((manuscript_data_iff W u).mp hd) hB
      ((halfOpen_iff W .relativistic u T f).mp hf)
  · rintro ⟨s,rfl,rfl⟩
    have hd := (initialData_iff_manuscriptData W s.initial).mp s.data
    refine ⟨(manuscript_data_iff W s.initial).mpr hd,?_,
      (halfOpen_iff W .relativistic s.initial T s.solution).mpr s.classical⟩
    let k := fun z : Z => jp z.1 ^ W.a * jp z.2 ^ W.b * s.initial z
    have hb : eLpNorm k ∞ volume ≤ ENNReal.ofReal B := by
      refine eLpNormEssSup_le_of_ae_bound (Eventually.of_forall ?_)
      intro z
      have hx : 0 < jp z.1 := by unfold jp; positivity
      have hp : 0 < jp z.2 := by unfold jp; positivity
      have hz := s.envelope z
      change |s.initial z| ≤ B * jp z.1 ^ (-W.a) * jp z.2 ^ (-W.b) at hz
      rw [Real.rpow_neg hx.le,Real.rpow_neg hp.le,mul_assoc B,← mul_inv,← div_eq_mul_inv,
          le_div_iff₀ (by positivity),mul_comm |s.initial z|] at hz
      unfold k
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < jp z.1 ^ W.a * jp z.2 ^ W.b)]
      exact hz
    change lpNorm k ∞ volume ≤ B
    rw [← toReal_eLpNorm (show AEStronglyMeasurable k volume from hd.2.2.2.1)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal s.nonneg)

/-- The exact type of the original manuscript theorem, including agreement with every local candidate. -/
def ManuscriptTarget : Prop :=
  ∀ (W : Exponents) (d : HFM.Dynamics) (u : Z → ℝ), ManuscriptData W u →
    ∃ f : F, GlobalClassical W d u f ∧
      (∀ g : F, GlobalClassical W d u g → ∀ t, 0 ≤ t → ∀ z, g t z = f t z) ∧
      ∀ (T : ℝ) (g : F), LocalClassicalOpen W d u T g →
        ∀ t ∈ Ico 0 T, ∀ z, g t z = f t z

theorem manuscript_target_iff : ManuscriptTarget ↔ BothSystems := by
  rw [statement_iff]
  constructor
  · intro h W d u hu
    obtain ⟨f,hf,huniq,_⟩ := h W d u ((initialData_iff_manuscriptData W u).mp hu)
    exact ⟨f,hf,huniq⟩
  · intro h W d u hu
    obtain ⟨f,hf,huniq⟩ := h W d u ((initialData_iff_manuscriptData W u).mpr hu)
    refine ⟨f,hf,huniq,?_⟩
    intro T g hg
    exact same_open_unique W d u T f g (global_open_restrict hf T hg.positive_time) hg

theorem exact_signature : ManuscriptTarget := HFM.Revised.theorem_1_1_manuscript
theorem from_manuscript : SlabTarget :=
  slab_target_iff.mpr (manuscript_target_iff.mp exact_signature)

#print axioms halfOpen_iff
#print axioms maximal_iff
#print axioms family_iff
#print axioms manuscript_target_iff
#print axioms from_manuscript
end ArXivV3.Paper
