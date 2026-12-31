import HFM.Revised.SlabBounds
import HFM.Revised.Approximation
import HFM.Revised.Margin
noncomputable section
open MeasureTheory
namespace HFM.Revised
open HFM.Evolution
theorem nr_finite_horizon_exists (W : Exponents) (χ : Cutoff)
    (f₀ : Phase → ℝ) (h₀ : InitialData W f₀) (S : ℝ) (hS : 0 ≤ S) :
    ∃ g : Distribution, LocalClassicalOn W .nonrelativistic f₀ S g := by
  obtain ⟨A,Q,hQ,f,hf,hZ⟩ := nr_global_approximants W χ f₀ h₀ (S+1) (by linarith)
  obtain ⟨B,G,hB,hG,hbounds⟩ := A.bounds
  obtain ⟨C,hC,hslab⟩ := uniform_slab_apriori W .nonrelativistic (S+1) B G Q
    (by linarith) hB hG hQ
  have hn (n : ℕ) := hf n
  have hs (n : ℕ) := HFM.MainChain.global_restrict (hf n) (S+1+1) (by linarith)
  let hz (n : ℕ) := (hZ n).choose
  have hinc (n : ℕ) : IncrementBound (hz n) (S+1) Q := by simpa [IncrementBound,hz] using (hZ n).choose_spec
  have hd (n : ℕ) := hslab _ (S+1+1) (f n) (A.legacy n) (by linarith)
    (fun z => (hbounds n z).1) (fun z => (hbounds n z).2) (hs n) (hz n) (hinc n)
  exact limit_of_uniform_approximants W .nonrelativistic χ f₀ h₀ A S hS f hf C hC
    (fun n t ht z => (hd n).1 t ht z |>.1)
    (fun n t ht z => (hd n).1 t ht z |>.2)
    (fun n t ht x => (hd n).2.1 t ht x)
end HFM.Revised
