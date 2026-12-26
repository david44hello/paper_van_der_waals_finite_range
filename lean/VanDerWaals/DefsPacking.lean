-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Defs

/-!
# The density of the closest packing

The definitions that Theorem 1.2 needs in addition to `Defs`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace VdW

variable {d : ℕ}

/-- The largest number of particles in the cube `[0, L)^d`. -/
noncomputable def maxCard (d : ℕ) (L : ℝ) : ℕ :=
  sSup {n : ℕ | ∃ X : Conf d, HC X ∧ X.pts ⊆ box d L ∧ X.pts.Finite ∧ X.pts.ncard = n}

/-- The density `ρ_cp` of the closest packing. -/
noncomputable def rhoCP (d : ℕ) : ℝ := limUnder atTop fun L : ℝ => (maxCard d L : ℝ) / L ^ d

end VdW
