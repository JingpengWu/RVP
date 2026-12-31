import V3Local.Flow
import V3Local.RelEstimate

/-!
# Step 1 on page 8 and (6.6) on page 43

Uniform bounds in the original norms, for arbitrary candidate solutions
in the full data class. The constants are chosen before the datum, its
lifespan, and the flow satisfying (1.2).
-/
noncomputable section
open MeasureTheory Set Filter HFM.Revised HFM.Evolution HFM.Evolution.Remaining
open scoped ENNReal NNReal Topology
namespace ArXivV3.Paper
set_option maxHeartbeats 1600000

theorem four_norms_bound {W : Exponents} {d : HFM.Dynamics} {a : Z → ℝ} {f : F} {T S K : ℝ}
    (hK : 0 ≤ K) (hS : 0 < S) (hST : S < T) (hf : LocalClassicalOpen W d a T f)
    (hv : ∀ t ∈ Icc 0 S, ∀ z, |f t z| ≤ K * solutionWeight W d t z ∧ ‖fderiv ℝ (f t) z‖ ≤ K)
    (he : ∀ t ∈ Icc 0 S, ∀ x, ‖HFM.electricField f t x‖ ≤ K ∧
        ‖HFM.spatialFieldDerivative f t x‖ ≤ K) :
    fourNorms W.a W.b (isRel d) f S ≤ ENNReal.ofReal (K+2*K+K+K) := by
  have hh := open_restrict_closed W d a S T hS.le hST f hf
  rw [ENNReal.ofReal_add (by positivity) hK,ENNReal.ofReal_add (by positivity) hK,
      ENNReal.ofReal_add hK (by positivity)]
  apply iSup₂_le
  intro t ht
  rw [grad_norm_eq _ (hh.spatial_c1 _ ht)]
  refine add_le_add (add_le_add (add_le_add (iSup_le fun z => ?_)
    (iSup_le fun z => ENNReal.ofReal_le_ofReal ?_)) ?_) ?_
  · rw [weight_eq]
    have hw : 0 < solutionWeight W d t z := by
      cases d <;> simp only [solutionWeight,spatialWeight,momentumWeight,HFM.gamma,HFM.bracket] <;>
        positivity
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hw).mpr (hv t ht z).1)
  · exact (gradSize_bounds _ (hh.spatial_c1 _ ht) z).1.trans
      (mul_le_mul_of_nonneg_left (hv t ht z).2 (by norm_num))
  · exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall (fun x => (he t ht x).1))
  · exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall (fun x => (he t ht x).2))

theorem initial_two_bounds (W : Exponents) (d : HFM.Dynamics) (B D : ℝ)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (a : Z → ℝ) (ha : Data W.a W.b a)
    (hv : (⨆ z, ENNReal.ofReal (|a z| / wt W.a W.b (isRel d) 0 z)) ≤ ENNReal.ofReal B)
    (hd : eLpNorm (gradSize a) ∞ volume ≤ ENNReal.ofReal D) :
    InitialData W a ∧ (∀ z, |a z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) ∧
      (∀ z, ‖fderiv ℝ a z‖ ≤ 2*D) := by
  have hc := ha.2.1
  refine ⟨(initialData_iff_manuscriptData W a).mpr ((manuscript_data_iff W a).mp ha),?_,?_⟩
  · intro z
    have h := (ENNReal.ofReal_le_ofReal_iff hB).mp
      ((le_iSup (fun z => ENNReal.ofReal (|a z|/wt W.a W.b (isRel d) 0 z)) z).trans hv)
    have hwt : wt W.a W.b (isRel d) 0 z = spatialWeight W z.1 * momentumWeight W z.2 := by
      rw [weight_eq]
      cases d <;> simp only [solutionWeight,zero_smul,sub_zero]
    rw [hwt] at h
    rw [mul_assoc]
    exact (div_le_iff₀ (by unfold spatialWeight momentumWeight HFM.gamma HFM.bracket; positivity)).mp h
  · intro z
    rw [grad_norm_eq _ hc] at hd
    have h := (ENNReal.ofReal_le_ofReal_iff hD).mp
      ((le_iSup (fun z => ENNReal.ofReal (gradSize a z)) z).trans hd)
    exact (gradSize_bounds _ hc z).2.trans (mul_le_mul_of_nonneg_left h (by norm_num))

theorem estimate (W : Exponents) (d : HFM.Dynamics) (B D S M : ℝ)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hS : 0 < S) (hM : 0 ≤ M) :
    Estimate W.a W.b (isRel d) B D S M := by
  have aux :
      ∃ K : ℝ, 0 ≤ K ∧ ∀ a, InitialData W a →
      (∀ z, |a z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
      (∀ z, ‖fderiv ℝ a z‖ ≤ 2*D) → ∀ T, S < T → ∀ f,
      LocalClassicalOpen W d a T f →
      ∀ Z : Characteristics d T a f, IncrementBound Z S M →
      (∀ t ∈ Icc 0 S, ∀ z, |f t z| ≤ K * solutionWeight W d t z ∧
        ‖fderiv ℝ (f t) z‖ ≤ K) ∧
      (∀ t ∈ Icc 0 S, ∀ x, ‖HFM.electricField f t x‖ ≤ K ∧
        ‖HFM.spatialFieldDerivative f t x‖ ≤ K) := by
    cases d
    · exact V3Local.Rel.conditional_bounds W B (2*D) S M hB (by positivity) hS hM
    · exact V3Local.NR.conditional_bounds W B (2*D) S M hB (by positivity) hS hM
  obtain ⟨K,hK,h⟩ := aux
  refine ⟨K+2*K+K+K+1,by positivity,?_⟩
  intro a ha hv hd T hST f hf Y hY hq
  obtain ⟨hi,hv',hd'⟩ := initial_two_bounds W d B D hB hD a ha hv hd
  have hs := (halfOpen_iff W d a T f).mp hf
  obtain ⟨C,_⟩ := OpenFlow.classical_characteristics W d a T f hs
  have heq := paths_unique hs hY (curves_flow C)
  have hc : IncrementBound C S M := by
    cases d
    · change A Y S ≤ _ at hq
      rw [eq_2_1 C heq S hST] at hq
      exact hq
    · change Q Y S ≤ _ at hq
      rw [eq_6_1 C heq S hST] at hq
      exact hq
  obtain ⟨hv'',he⟩ := h a hi hv' hd' T hST f hs C hc
  exact (four_norms_bound hK hS hST hs hv'' he).trans
    (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))

theorem page_8_step_1 (a b B D S M : ℝ) (ha : 1 < a) (hb : 3 < b)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hS : 0 < S) (hM : 0 ≤ M) :
    Estimate a b true B D S M :=
  estimate ⟨a,b,ha,hb⟩ .relativistic B D S M hB hD hS hM

theorem eq_6_6 (a b B D S M : ℝ) (ha : 1 < a) (hb : 3 < b)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hS : 0 < S) (hM : 0 ≤ M) :
    Estimate a b false B D S M :=
  estimate ⟨a,b,ha,hb⟩ .nonrelativistic B D S M hB hD hS hM

#print axioms page_8_step_1
#print axioms eq_6_6
end ArXivV3.Paper
