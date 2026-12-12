module

public import GourevitchProof

public section

/-!
# Proved Gourevitch `1 / π³` solution

Comparator connects this declaration to the identical Challenge statement and
checks it against the permitted standard Lean axioms.
-/

namespace Gourevitch

theorem gourevitch_series_identity :
    ∑' n : ℕ, ((1 + 14 * n + 76 * n ^ 2 + 168 * n ^ 3) / (2 ^ (20 * n)) : ℝ) *
      Nat.centralBinom n ^ 7 = 32 / (Real.pi ^ 3) := by
  exact RamanujanPi.GourevitchUnconditional.gourevitch_series_identity

end Gourevitch
