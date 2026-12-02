import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Real.Sqrt

/-!
# Optimal cup shape under constant drainage

Source: https://mathoverflow.net/questions/447083
Stationary profile: https://math.stackexchange.com/a/4704272

Fix the volume at π/36. Length scaling gives every other positive volume.
The variable t runs from 0 to 1 and labels enclosed volume, divided by π.
That volume has derivative q(t). Its value at t = 1 is 1/36.
A competitor x(t) gives the squared physical radius at that volume.
Recover height from the integral of q(t)/x(t) from 0 to t.
A competitor can have any finite height. Its endpoint radii can be zero.
The candidate has height t at each label t and squared radius q(t).

The physical mean exposed area is 36π times cost. The first cost term
accounts for the bottom. The density includes the liquid surface and
the side area, with the weight from constant drainage.
The last three claims compare the minimum with the area of the sphere
whose radius equals the maximum cup radius. Both areas use units of π.
-/

namespace OMA.S_mo_447083

open MeasureTheory Set

noncomputable def q (t : ℝ) : ℝ := t * (1 - t)^2 / 3

noncomputable def tailVol (t : ℝ) : ℝ := (1 - t)^3 * (1 + 3*t) / 36

noncomputable def density (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  q t * x t + tailVol t * Real.sqrt ((deriv x t)^2 + 4 * (q t)^2 / x t)

def Admissible (x : ℝ → ℝ) : Prop :=
  ContinuousOn x (Icc 0 1) ∧
  (∀ t ∈ Ioo 0 1, 0 < x t) ∧
  (∀ a b : ℝ, 0 < a → a < b → b < 1 → AbsolutelyContinuousOnInterval x a b) ∧
  IntervalIntegrable (fun t ↦ q t / x t) volume 0 1 ∧
  IntervalIntegrable (density x) volume 0 1

noncomputable def cost (x : ℝ → ℝ) : ℝ :=
  x 0 / 36 + ∫ t in (0 : ℝ)..1, density x t

theorem main :
    Admissible q ∧ cost q = 1 / 180 ∧
    (∀ x : ℝ → ℝ, Admissible x → cost q ≤ cost x) ∧
    IsGreatest (q '' (Icc 0 1)) (q (1 / 3)) ∧
    36 * cost q = (81 / 20) * q (1 / 3) ∧
    4 * q (1 / 3) < 36 * cost q := by
  sorry

end OMA.S_mo_447083
