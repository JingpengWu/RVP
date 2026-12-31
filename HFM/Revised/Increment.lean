import HFM.Revised
import HFM.Framework.Main
noncomputable section
namespace HFM.Revised
open HFM.Evolution
/-- A common characteristic increment bound in the respective dynamics. -/
def IncrementBound {d T f₀ f} (Z : Characteristics d T f₀ f) (S Q : ℝ) : Prop :=
  match d with
  | .relativistic => energyIncrement Z S ≤ ENNReal.ofReal Q
  | .nonrelativistic => Remaining.momentumIncrement Z S ≤ ENNReal.ofReal Q


end HFM.Revised
