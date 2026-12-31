import V3Local.Intervals
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The endpoint conventions agree for every candidate

Only time values within a finite slab are used for the statement on that
slab. For a function of nonnegative time we can look at a strictly longer
slab. For an isolated closed slab a linear time extension serves instead.
The local extension is only for specifying the derivative of a total
function at the last time. No continuation of the equation is used.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace ArXivV3.Paper

variable {a b R : ℝ} {rel : Bool} {u : Z → ℝ} {f : F}

theorem Slab.slice (h : Slab a b rel u R f) (t : ℝ) (ht : t ∈ Icc 0 R) :
    ContDiff ℝ 1 (f t) :=
  h.c1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ht)

theorem Slab.time (h : Slab a b rel u R f) (t : ℝ) (ht : t ∈ Icc 0 R) (z : Z) :
    DifferentiableWithinAt ℝ (fun s : ℝ => f s z) (Icc 0 R) t := by
  have hc := h.c1.comp
    (contDiff_id.prodMk (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => z))).contDiffOn
    (show MapsTo (fun r : ℝ => (r,z)) (Icc 0 R) {q | q.1 ∈ Icc (0:ℝ) R} from fun _ hr => hr)
  exact (hc t ht).differentiableWithinAt (by norm_num)

theorem Slab.interior (h : Slab a b rel u R f)
    (t : ℝ) (ht : t ∈ Ico 0 R) (z : Z) :
    HasDerivWithinAt (fun s : ℝ => f s z)
      (derivWithin (fun s : ℝ => f s z) (Icc 0 R) t) (Ici 0) t := by
  apply (h.time t ⟨ht.1,ht.2.le⟩ z).hasDerivWithinAt.mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)] with r hr hr'
  exact ⟨hr,le_of_lt hr'⟩

theorem solution_slabs (a b : ℝ) (rel : Bool) (u : Z → ℝ) (f : F) :
    Solution a b rel u f ↔ ∀ R : ℝ, 0 < R → Slab a b rel u R f := by
  constructor
  · intro h R hR
    refine ⟨h.trace,fun t ht => h.pos t ht.1,?_,h.c1 R hR,fun t ht => h.diff t ht.1,
      h.cont R hR,h.contD R hR,h.bdd R hR,h.finite R hR⟩
    intro t ht x p
    have ht' : t ∈ Icc (0:ℝ) (R+1) := ⟨ht.1,by linarith [ht.2]⟩
    have hc := (h.c1 (R+1) (by linarith)).comp
      (contDiff_id.prodMk (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => ((x,p):Z)))).contDiffOn
      (show MapsTo (fun r : ℝ => (r,((x,p):Z))) (Icc 0 (R+1))
        {q | q.1 ∈ Icc (0:ℝ) (R+1)} from fun _ hr => hr)
    have hd : DifferentiableWithinAt ℝ (fun s : ℝ => f s (x,p)) (Ici 0) t := by
      apply ((hc t ht').differentiableWithinAt (by norm_num)).mono_of_mem_nhdsWithin
      have hlt : t < R+1 := by linarith [ht.2]
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)] with r hr hr'
      exact ⟨hr,le_of_lt hr'⟩
    have hd' := hd.hasDerivWithinAt.mono (show Icc 0 R ⊆ Ici (0:ℝ) from fun _ hq => hq.1)
    rw [hd'.derivWithin (uniqueDiffOn_Icc hR t ht)]
    exact h.pde t ht.1 x p
  · intro h
    have hh (t : ℝ) (ht : 0 ≤ t) := h (t+1) (by linarith)
    refine ⟨(h 1 zero_lt_one).trace,fun t ht => (hh t ht).nonneg t ⟨ht,by linarith⟩,?_,
      fun T hT => (h T hT).c1,fun t ht => (hh t ht).diff t ⟨ht,by linarith⟩,
      fun T hT => (h T hT).cont,fun T hT => (h T hT).contD,fun T hT => (h T hT).bdd,
      fun T hT => (h T hT).finite⟩
    intro t ht x p
    have hd := (hh t ht).interior t ⟨ht,by linarith⟩ (x,p)
    rw [hd.derivWithin (uniqueDiffOn_Ici 0 t ht)]
    exact (hh t ht).transport t ⟨ht,by linarith⟩ x p

theorem slab_target_iff : SlabTarget ↔ BothSystems := by
  simp only [SlabTarget,BothSystems,WellPosed,solution_slabs]
  constructor
  · intro h a b ha hb u hu
    exact ⟨h a b ha hb u hu true,h a b ha hb u hu false⟩
  · intro h a b ha hb u hu r
    cases r
    · exact (h a b ha hb u hu).2
    · exact (h a b ha hb u hu).1

def linExt (R : ℝ) (f : F) (t : ℝ) (z : Z) :=
  if t ≤ R then f t z else f R z + (t-R) * derivWithin (fun s => f s z) (Icc 0 R) R

theorem linExt_eq (R : ℝ) (f : F) (t : ℝ) (ht : t ≤ R) :
    linExt R f t = f t := by funext z; rw [linExt, if_pos ht]

theorem Slab.linExt_time (h : Slab a b rel u R f) (hR : 0 < R)
    (t : ℝ) (ht : t ∈ Icc 0 R) (z : Z) :
    HasDerivWithinAt (fun s => linExt R f s z)
      (derivWithin (fun s => f s z) (Icc 0 R) t) (Ici 0) t := by
  have hd : HasDerivWithinAt (fun s => linExt R f s z)
      (derivWithin (fun s => f s z) (Icc 0 R) t) (Icc 0 R) t :=
    (h.time t ht z).hasDerivWithinAt.congr
      (fun s hs => congrFun (linExt_eq R f s hs.2) z) (congrFun (linExt_eq R f t ht.2) z)
  rcases ht.2.eq_or_lt with e|hlt
  · subst t
    let d := derivWithin (fun s => f s z) (Icc 0 R) R
    have hr : HasDerivAt (fun s => f R z + (s-R)*d) d R := by
      simpa only [one_mul] using HasDerivAt.const_add (f R z) (HasDerivAt.mul_const (HasDerivAt.sub_const R (hasDerivAt_id' R)) d)
    have hr' : HasDerivWithinAt (fun s => linExt R f s z) d (Ici R) R := by
      have he (s : ℝ) (hs : s ∈ Ici R) : linExt R f s z = f R z + (s-R)*d := by
        rcases (show R ≤ s from hs).eq_or_lt with e|hlt
        · subst s; simp [linExt]
        rw [linExt,if_neg (not_le_of_gt hlt)]
      exact hr.hasDerivWithinAt.congr he (he R (mem_Ici.mpr le_rfl))
    rw [← Icc_union_Ici_eq_Ici hR.le]
    exact hd.union hr'
  · apply hd.mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)] with s hs hs'
    exact ⟨hs,le_of_lt hs'⟩

#print axioms solution_slabs
#print axioms slab_target_iff
#print axioms Slab.linExt_time
end ArXivV3.Paper
