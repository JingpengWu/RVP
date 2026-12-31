import HFM.Revised.Numbered.Representatives

/-! The L∞ versions of the Section 3 estimates. In every conclusion the
integrals still use the input function itself, including at fixed targets. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace HFM.Revised.Numbered.Essential
open Static EnergyShell CutBond Rep

theorem proposition_3_2 : ∃ C : ℝ, 0 < C ∧ ∀ (g : E → ℝ) (ξ u : E),
    MemLp g ∞ volume → (∀ p, 0 ≤ g p) → e g < ⊤ → ξ ≠ 0 → ‖u‖ < 1 →
    ρ g ^ 4 ≤ nn C * nn (lpNorm g ∞ volume) * e g ^ (9/4 : ℝ) * transverse g ξ u ^ (3/4 : ℝ) ∧
    ρ g ^ 4 * nn (Real.sqrt (1-‖proj (unit ξ) u‖^2)) ≤
      nn C * nn (lpNorm g ∞ volume) * e g ^ 2 * transverse g ξ u ∧
    mom g (fun p => ‖proj (unit ξ) (v p - u)‖^(1/2 : ℝ)) ≤
      nn C * nn (lpNorm g ∞ volume) ^ (1/4 : ℝ) * e g ^ (5/16 : ℝ) * transverse g ξ u ^ (7/16 : ℝ) ∧
    ρ g ^ 3 * J g (unit ξ) ≤ nn C * nn (lpNorm g ∞ volume) * e g ^ 2 * transverse g ξ u := by
  obtain ⟨C,hC,h⟩ := Numbered.proposition_3_2
  refine ⟨C,hC,?_⟩
  intro g ξ u hg hn he hξ hu
  have hm := moments (clip_eq hg)
  have hE : e (clip g) = e g := congrFun hm _
  simpa only [ρ,e,J,transverse,hm] using
    h _ _ ξ u (momentum hg hn) (hE.trans_lt he) hξ hu

theorem lemma_3_3 : ∃ C : ℝ, 0 < C ∧ ∀ (g h : E → ℝ) (P Q : ℝ) (ξ : E),
    MemLp g ∞ volume → (∀ p, 0 ≤ g p) → MemLp h ∞ volume → (∀ p, 0 ≤ h p) → 1 ≤ P → P ≤ Q → ξ ≠ 0 →
    (∀ p, g p ≠ 0 → P ≤ γ p ∧ γ p ≤ 2*P) →
    (∀ p, h p ≠ 0 → Q ≤ γ p ∧ γ p ≤ 2*Q) →
    (J g (unit ξ) * ρ h + ρ g * J h (unit ξ))^2 ≤
      nn C * nn (lpNorm g ∞ volume) * e h * nn ((P/Q)^2) * pairShell g h (unit ξ) := by
  obtain ⟨C,hC,hb⟩ := Numbered.lemma_3_3
  refine ⟨C,hC,?_⟩
  intro g h P Q ξ hg hn hh hm hP hQ hξ sg sh
  have hs {f : E → ℝ} {p : E} (hp : clip f p ≠ 0) : f p ≠ 0 := by
    intro hz
    exact hp (by simp only [clip,hz,min_eq_left lpNorm_nonneg])
  simpa only [ρ,e,J,moments (clip_eq hg),moments (clip_eq hh),pair (clip_eq hg) (clip_eq hh)]
    using hb _ _ _ _ P Q ξ (momentum hg hn) (momentum hh hm) hP hQ hξ
      (fun p hp => sg p (hs hp)) (fun p hp => sh p (hs hp))

theorem proposition_3_6 : ∃ C : ℝ, 0 < C ∧ ∀ (χ : CutFactor) (Ω : Set E) (g : Density) (X pstar : E),
    MemLp (Function.uncurry g) ∞ volume → (∀ x p, 0 ≤ g x p) → H g < ⊤ → D g X (v pstar) < ⊤ →
    (∫⁻ y in Ω, nn (negativeStress χ g X (v pstar) y)) +
      (∫⁻ y in Ω, nn (absoluteRelativeFlux χ g X (v pstar) y)) ≤
      nn C * nn (lpNorm (Function.uncurry g) ∞ volume) ^ (1 / 2 : ℝ) * H g *
        (nn (L (γ pstar)) * D g X (v pstar)) ^ (1 / 2 : ℝ) ∧
    (∫⁻ y in Ω, nn (-signedBond χ g X (v pstar) y)) < ⊤ ∧
    (∫⁻ y in Ω, nn (-signedBond χ g X (v pstar) y)) ≤
      (∫⁻ y in Ω, nn (signedBond χ g X (v pstar) y)) +
      nn C * nn (lpNorm (Function.uncurry g) ∞ volume) ^ (1 / 2 : ℝ) * H g *
        (nn (L (γ pstar)) * D g X (v pstar)) ^ (1 / 2 : ℝ) := by
  obtain ⟨C,hC,h⟩ := CutBond.proposition_3_6
  refine ⟨C,hC,?_⟩
  intro χ Ω g X pstar hg hn hH hD
  have he := cut_eq hg
  obtain ⟨hs,hf⟩ := bonds he χ
  have hd : D (cut g) X (v pstar) < ⊤ := by rw [transverseMoment he]; exact hD
  simpa only [CutBond.negativeStress,CutBond.absoluteRelativeFlux,CutBond.relativeFlux,
    CutBond.signedBond,CutBond.bondEnergy,hs,hf,energy he,transverseMoment he] using
    h χ Ω _ _ X pstar (phase hg hn) ((energy he).trans_lt hH) hd

theorem lemma_3_7 : ∃ C : ℝ, 0 < C ∧ ∀ (g : Density),
    MemLp (Function.uncurry g) ∞ volume → (∀ x p, 0 ≤ g x p) → H g < ⊤ →
    (∫⁻ z : E × E in {z | ‖z.1-z.2‖ < 1},
      nn (‖z.1-z.2‖⁻¹)^2 * ρ (g z.1) * ρ (g z.2)
        ∂((volume : Measure E).prod volume)) ≤ nearRHS C (lpNorm (Function.uncurry g) ∞ volume) g 1 ∧
    phasePairCost (strictNear workPairKernel) g ≤ nearRHS C (lpNorm (Function.uncurry g) ∞ volume) g 2 ∧
    phasePairCost (strictNear phiPairKernel) g +
      phasePairCost (strictNear logPairKernel) g ≤ nearRHS C (lpNorm (Function.uncurry g) ∞ volume) g 2 := by
  obtain ⟨C,hC,h⟩ := EnergyShell.lemma_3_7
  refine ⟨C,hC,?_⟩
  intro g hg hn hH
  have he := cut_eq hg
  simpa only [densityCost he,nearRHS,Rep.near he,Rep.logMoment he,energy he,cost he] using
    h _ _ (phase hg hn) ((energy he).trans_lt hH)

theorem lemma_3_8 : ∃ C : ℝ, 0 < C ∧ ∀ (g : Density) (P M : ℝ),
    MemLp (Function.uncurry g) ∞ volume → (∀ x p, 0 ≤ g x p) → 4 ≤ P → 0 ≤ M → mass g ≤ nn M →
    (∀ x p, g x p ≠ 0 → γ p ≤ 2 * P) →
    (∀ X, Integrable (fieldIntegrand g X)) ∧
    (∀ X u, ‖u‖ < 1 →
      nn (|dot u (field g X)| / P) ≤ nn (C * (lpNorm (Function.uncurry g) ∞ volume)) +
        nn C * (nn ((lpNorm (Function.uncurry g) ∞ volume) * L P) * D g X u) ^ (1 / 2 : ℝ) + nn (M / P)) ∧
    (∀ X pstar, P / 2 ≤ γ pstar →
      nn (‖field g X‖ / γ pstar) ≤ nn (C * (lpNorm (Function.uncurry g) ∞ volume)) +
        nn (C * Real.sqrt (lpNorm (Function.uncurry g) ∞ volume) * L P) * D g X (v pstar) ^ (1 / 2 : ℝ) + nn (2 * M / P)) := by
  obtain ⟨C,hC,h⟩ := Numbered.lemma_3_8
  refine ⟨C,hC,?_⟩
  intro g P M hg hn hP hm hM hs
  have he := cut_eq hg
  have hb := h _ _ P M (phase hg hn) hP hm ((total he).trans_le hM)
    (fun x p hp => hs x p (Rep.support hp))
  refine ⟨fun X => (hb.1 X).congr (integrands he X),?_⟩
  simpa only [fields he,transverseMoment he] using hb.2

end HFM.Revised.Numbered.Essential
