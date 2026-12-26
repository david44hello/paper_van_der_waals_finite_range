-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.Heart
public import VanDerWaals.Proofs.ExistProof5
public import VanDerWaals.Proofs.ExistProof8

/-!
# The variational principle
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace VdW.Exist

end VdW.Exist

namespace VdW

open Exist

/-- The variational principle for the pressure, and the existence of ergodic equilibrium states whose densities are the
one-sided derivatives of the pressure. The compactness of the states with bounded entropy is a hypothesis. -/
theorem variational (d : ℕ) (hc : StatesCompact d) : Variational d := by
  intro hd u R C hu
  have hex := fun μ => exists_minimizer hd hc hu μ
  refine ⟨fun μ ω hω h => gibbs_ge hd hu μ hω h, fun μ ω h => ?_, fun μ => ?_, fun μ => ?_⟩
  · obtain ⟨h1, h2⟩ := (isEquilibrium_iff hd hu hex μ ω).1 h
    exact ⟨h2.1, FreeLe.eq hd hu h1 h2, subgradient hd hu h1 h2⟩
  · obtain ⟨m, h1, h2, h3⟩ := exists_right hd hu hc hex μ
    obtain ⟨ω, h4, h5, h6, h7⟩ := exists_ergodic hd hc hu (Or.inl h2) h3
    exact ⟨ω, (isEquilibrium_iff hd hu hex μ ω).2 ⟨h4, h5⟩, h7, by rw [h6]; exact h1⟩
  · obtain ⟨m, h1, h2, h3⟩ := exists_left hd hu hc hex μ
    obtain ⟨ω, h4, h5, h6, h7⟩ := exists_ergodic hd hc hu (Or.inr h2) h3
    exact ⟨ω, (isEquilibrium_iff hd hu hex μ ω).2 ⟨h4, h5⟩, h7, by rw [h6]; exact h1⟩

end VdW
