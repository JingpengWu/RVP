import HFM.Revised.SlabBounds
import HFM.Revised.Approximation
import HFM.Revised.Margin
import HFM.Revised.ShortTime
import HFM.Revised.Open
import HFM.Revised.InitialBounds
noncomputable section
open MeasureTheory
namespace HFM.Revised
open HFM.Evolution
theorem local_exists_value_time (W : Exponents) (B : ℝ) (hB : 0 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g₀ : Phase → ℝ,
      InitialData W g₀ →
      (∀ z, |g₀ z| ≤ B * spatialWeight W z.1 * momentumWeight W z.2) →
      ∃ g : Distribution, LocalClassicalOpen W .relativistic g₀ (2 * δ) g := by
  classical
  obtain ⟨r,hr,hshort⟩ := smooth_local_increment W B hB
  refine ⟨r/4,by positivity,?_⟩
  intro g₀ h₀ hvalue
  obtain ⟨χ⟩ := HFM.MainChain.cutoff_exists
  obtain ⟨A⟩ := approximateInitialData_exists W χ g₀ h₀
  obtain ⟨G,hG,hgrad⟩ := doubleCutoff_initial_gradient W χ g₀ A
  have hex (n : ℕ) := HFM.theorem_1_1 W.legacy .relativistic _ (A.legacy n)
  choose f hf using fun n => Exists.imp (fun _ h => h.1) (hex n)
  have hval (n : ℕ) := doubleCutoff_value_envelope W χ A.phase g₀ B hvalue n
  let Z (n : ℕ) := (classical_characteristics W.legacy .relativistic _ (r+1) (f n)
    (A.legacy n) (HFM.MainChain.global_restrict (hf n) (r+1) (by linarith))).choose
  have hinc (n : ℕ) : IncrementBound (Z n) r 1 := hshort _ (f n) (A.legacy n) (hval n) (hf n) (Z n)
  obtain ⟨C,hC,hslab⟩ := uniform_slab_apriori W .relativistic r B G 1 hr.le hB hG (by norm_num)
  have hs (n : ℕ) := hslab _ (r+1) (f n) (A.legacy n) (by linarith) (hval n) (hgrad n)
    (HFM.MainChain.global_restrict (hf n) (r+1) (by linarith)) (Z n) (hinc n)
  obtain ⟨g,hg⟩ := limit_of_uniform_approximants_of_lt W .relativistic χ g₀ h₀ A (r/2) r
    (by positivity) (by linarith) f hf C hC
    (fun n t ht z => ((hs n).1 t ht z).1)
    (fun n t ht z => ((hs n).1 t ht z).2)
    (fun n t ht x => (hs n).2.1 t ht x)
  have he : 2*(r/4) = r/2 := by ring
  rw [he]
  refine ⟨g,⟨by positivity,hg.c1.mono (fun q hq => ⟨hq.1,hq.2.le⟩),
    (fun t ht => hg.nonneg t ⟨ht.1,ht.2.le⟩),hg.initial,
    (fun t ht => hg.density_integrable t ⟨ht.1,ht.2.le⟩),
    (fun t ht => hg.field_integrable t ⟨ht.1,ht.2.le⟩),
    (fun t ht => hg.field_differentiable t ⟨ht.1,ht.2.le⟩),
    (fun t ht => hg.vlasov t ⟨ht.1,ht.2.le⟩),
    (fun t ht => hg.weighted_bound t ⟨ht.1,ht.2.le⟩),
    (fun t ht => hg.derivative_bound t ⟨ht.1,ht.2.le⟩),
    (fun t ht => hg.field_continuous t ⟨ht.1,ht.2.le⟩),
    (fun t ht => hg.field_derivative_continuous t ⟨ht.1,ht.2.le⟩),
    (fun t ht => hg.field_bounded t ⟨ht.1,ht.2.le⟩)⟩⟩
end HFM.Revised
