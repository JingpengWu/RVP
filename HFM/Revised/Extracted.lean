import HFM.Revised.Local
import HFM.Revised.Approximation
import HFM.Revised.Extraction
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace HFM.Revised
theorem extracted_uniform_approximants (W : Exponents) (d : Dynamics)
    (χ : HFM.Evolution.Cutoff) (f₀ : Phase → ℝ) (h₀ : InitialData W f₀)
    (A : ApproximateInitialData W χ f₀) (S R : ℝ) (hS : 0 ≤ S) (hSR : S < R)
    (f : ℕ → Distribution)
    (hf : ∀ n, HFM.GlobalClassical W.legacy d
      (doubleCutoffData χ A.phase f₀ n) (f n))
    (C : ℝ) (hC : 0 ≤ C)
    (hvalue : ∀ n t, t ∈ Set.Icc 0 R → ∀ z,
      |f n t z| ≤ C * solutionWeight W d t z)
    (hgrad : ∀ n t, t ∈ Set.Icc 0 R → ∀ z,
      ‖fderiv ℝ (f n t) z‖ ≤ C)
    (hfield : ∀ n t, t ∈ Set.Icc 0 R → ∀ x,
      ‖electricField (f n) t x‖ ≤ C ∧
      ‖spatialFieldDerivative (f n) t x‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Distribution,
      ContinuousOn (fun q : ℝ × Phase => g q.1 q.2) {q | q.1 ∈ Set.Icc 0 R} ∧
      (∀ t ∈ Set.Icc 0 R, ∀ z, Tendsto (fun n => f (φ n) t z) atTop (𝓝 (g t z))) ∧
      (∀ t ∈ Set.Icc 0 R, ∀ z, 0 ≤ g t z) ∧
      (∀ t ∈ Set.Icc 0 R, ∀ z, |g t z| ≤ C*solutionWeight W d t z) ∧
      (∀ K : Set (ℝ × Phase), IsCompact K → K ⊆ {q | q.1 ∈ Set.Icc 0 R} →
        TendstoUniformlyOn (fun n (q : ℝ × Phase) => f (φ n) q.1 q.2)
          (fun q => g q.1 q.2) atTop K) := by
  have hR : 0 < R := hS.trans_lt hSR
  have hw : ∀ t z, solutionWeight W d t z ≤ 1 := by
    have hb (x : Space) : 1 ≤ bracket x := by
      unfold bracket
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])
    have hx (x : Space) : spatialWeight W x ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hb x) (by linarith [W.a_gt])
    have hp (p : Space) : momentumWeight W p ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hb p) (by linarith [W.b_gt])
    intro t z
    cases d <;> dsimp [solutionWeight] <;>
      exact mul_le_one₀ (hx _) (Real.rpow_nonneg (show 0 ≤ gamma z.2 from Real.sqrt_nonneg _) _) (hp _)
  have hv : ∀ n t, t ∈ Set.Icc 0 R → ∀ z, |f n t z| ≤ C := by
    intro n t ht z
    exact (hvalue n t ht z).trans (mul_le_of_le_one_right hC (hw t z))
  have hcont (n : ℕ) : ContinuousOn (fun q : ℝ × Phase => f n q.1 q.2)
      {q | q.1 ∈ Set.Icc 0 R} :=
    (hf n).c1.continuousOn.mono (fun q hq => hq.1)
  have heq := vlasov_compact_equicontinuity W d R C hR hC _ f hf hv hgrad
    (fun n t ht x => (hfield n t ht x).1)
  obtain ⟨φ,hφ,g,hgc,hconv⟩ := phase_subsequence_extraction R C hR.le hC f hcont hv heq
  have hl (t : ℝ) (ht : t ∈ Set.Icc 0 R) (z : Phase) :
      Tendsto (fun n => f (φ n) t z) atTop (𝓝 (g t z)) := by
    exact (hconv {(t,z)} isCompact_singleton (by intro q hq; have he := Set.mem_singleton_iff.mp hq; subst q; exact ht)).tendsto_at (Set.mem_singleton _)
  refine ⟨φ,hφ,g,hgc,hl,?_,?_,hconv⟩
  · intro t ht z
    exact ge_of_tendsto (hl t ht z) (Eventually.of_forall (fun n => (hf (φ n)).nonneg t ht.1 z))
  · intro t ht z
    exact le_of_tendsto (hl t ht z).abs (Eventually.of_forall (fun n => hvalue (φ n) t ht z))

end HFM.Revised
