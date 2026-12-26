-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Defs

/-!
# The topology of local convergence

Compactness of the translation invariant states whose entropy per volume is bounded below, as a statement. The proof is in
`Compact`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace VdW

variable {d : ℕ}

/-- Convergence of states in the topology of local convergence: the probabilities of all events that depend only on the
configuration in a bounded cube converge. -/
def LocalConv (ω : ℕ → Measure (Conf d)) (ω' : Measure (Conf d)) : Prop :=
  ∀ (L : ℝ) (A : Set (Conf d)), MeasurableSet A →
    Tendsto (fun n => ω n ((fun X : Conf d => X.restrict (Set.univ.pi fun _ => Ico (-L) L)) ⁻¹' A)) atTop
      (𝓝 (ω' ((fun X : Conf d => X.restrict (Set.univ.pi fun _ => Ico (-L) L)) ⁻¹' A)))

/-- Georgii and Zessin 1993, Georgii 1994, Lemma 3.4: the translation invariant states whose entropy per volume is at least
`-c` are sequentially compact in the topology of local convergence. -/
def StatesCompact (d : ℕ) : Prop :=
  ∀ (c : ℝ) (ω : ℕ → Measure (Conf d)), (∀ n, IsState (ω n)) → (∀ n, ((-c : ℝ) : EReal) ≤ entropyDensity (ω n)) →
    ∃ ω' : Measure (Conf d), IsState ω' ∧ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ LocalConv (fun n => ω (ψ n)) ω'

end VdW
