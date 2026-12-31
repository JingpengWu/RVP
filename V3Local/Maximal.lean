import HFM.Framework.Main
import HFM.Revised
import HFM.Revised.SlabBounds

/-!
# Compact approximants using only the earlier local theory

For a fixed horizon H stop each maximal solution either strictly after H
or at a finite endpoint where its increment is unbounded. This makes it
possible to construct the revised local theory without invoking any
global existence result, even on the compact approximants.
-/
noncomputable section
open MeasureTheory Filter Set
open HFM.Evolution
open scoped ENNReal
namespace HFM.Revised.V3Local

structure Segment (W : Exponents) (d : Dynamics) (a : Phase → ℝ) (H : ℝ) where
  T : ℝ
  f : Distribution
  local_sol : LocalClassical W.legacy d a T f
  Z : Characteristics d T a f
  blowup : T ≤ H → (⨆ s : times T, MainChain.increment Z s) = ⊤

theorem segment_exists (W : Exponents) (d : Dynamics) (a : Phase → ℝ)
    (ha : HFM.InitialData W.legacy a) (H : ℝ) (hH : 0 < H) :
    Nonempty (Segment W d a H) := by
  have hloc : LocalTheory W.legacy d := by
    cases d
    · exact HFM.Evolution.proposition_2_1 W.legacy
    · exact HFM.Evolution.proposition_6_1 W.legacy
  obtain ⟨M⟩ := MainChain.maximal_trajectory_exists W.legacy d a ha hloc
  by_cases hf : M.lifespan = ⊤
  · have h1 : 0 < H+1 := by linarith
    have hh : ENNReal.ofReal (H+1) < M.lifespan := hf.symm ▸ ENNReal.ofReal_lt_top
    exact ⟨⟨H+1,M.solution,M.prefix_local _ h1 hh,M.prefix_characteristics _ h1 hh,
      fun h => (by linarith : False).elim⟩⟩
  · let T := M.lifespan.toReal
    have ht : 0 < T := ENNReal.toReal_pos M.positive.ne' hf
    have eq : M.lifespan = ENNReal.ofReal T := (ENNReal.ofReal_toReal hf).symm
    exact ⟨⟨T,M.solution,M.finite_local T ht eq,M.finite_characteristics T ht eq,
      fun _ => MainChain.finite_lifespan_unbounded_increment W.legacy d a ha hloc M T ht eq⟩⟩

/-- A uniform bound at all times before a putative endpoint rules it out. -/
theorem Segment.past {W d a H} (L : Segment W d a H)
    (r M : ℝ) (hr : r ≤ H)
    (hb : ∀ t ∈ times L.T, t ≤ r → MainChain.increment L.Z t ≤ ENNReal.ofReal M) :
    r < L.T := by
  by_contra! hs
  have e := L.blowup (hs.trans hr)
  have hle : (⨆ s : times L.T, MainChain.increment L.Z s) ≤ ENNReal.ofReal M :=
    iSup_le fun s => hb s.1 s.2 (s.2.2.le.trans hs)
  rw [e] at hle
  exact ENNReal.ofReal_ne_top (top_unique hle)

#print axioms segment_exists
end HFM.Revised.V3Local
