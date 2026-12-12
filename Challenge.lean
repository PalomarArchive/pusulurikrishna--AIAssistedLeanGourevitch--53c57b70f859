module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

public section

/-!
# Gourevitch `1 / π³` benchmark

This module is the small statement surface intended for Palomar Comparator.
It deliberately leaves the theorem unproved; `Solution.lean` supplies the
machine-checked proof from the same repository snapshot.
-/

namespace Gourevitch

/-- Gourevitch's central-binomial series identity. -/
theorem gourevitch_series_identity :
    ∑' n : ℕ, ((1 + 14 * n + 76 * n ^ 2 + 168 * n ^ 3) / (2 ^ (20 * n)) : ℝ) *
      Nat.centralBinom n ^ 7 = 32 / (Real.pi ^ 3) := by
  sorry

end Gourevitch
