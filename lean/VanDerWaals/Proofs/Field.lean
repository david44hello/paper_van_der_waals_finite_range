-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.Grid

/-!
# Random labels of blocks: visible walls, types and the entropy of the partition

The statement of Section 3 of the paper (Lemmas 3.2, 3.3, 3.4 (a) and 3.8) for a random field of labels.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace VdW

variable {d : ℕ}

/-- A probability space with measure preserving maps `T a`, one for each vector `a` of the lattice. -/
structure Stationary {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (T : Site d → Ω → Ω) : Prop where
  prob : IsProbabilityMeasure P
  mp : ∀ a, MeasurePreserving (T a) P P

/-- The site with coordinates in `{0, …, K-1}`. -/
def boxSite {K : ℕ} (b : Fin d → Fin K) : Site d := fun i => ((b i : ℕ) : ℤ)

/-- The entropy of the pattern of `Z` in the cube of `K^d` blocks. -/
noncomputable def patEntropy {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → Site d → Fin 3) (K : ℕ) : ℝ :=
  ∑ z : (Fin d → Fin K) → Fin 3, Real.negMulLog (P.real {w | ∀ b, Z w (boxSite b) = z b})

/-- Visible walls `Γ` and types `τ` for a stationary random field of labels `t`. -/
def DomainField : Prop := ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, 1 ≤ C ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (T : Site d → Ω → Ω), Stationary P T →
  ∀ t : Ω → Site d → ℕ, (∀ b, Measurable fun w => t w b) → (∀ a w b, t (T a w) b = t w (a + b)) →
    (∀ w b, t w b ≤ 2) → (∀ w b b', Nb b b' → t w b ≠ 0 → t w b' ≠ 0 → t w b = t w b') →
  ∀ κ : ℝ, C ≤ κ → ∃ (Γ : Ω → Set (Site d)) (τ : Ω → Site d → ℕ),
    (∀ b, MeasurableSet {w | b ∈ Γ w}) ∧ (∀ b, Measurable fun w => τ w b) ∧
    (∀ a w b, b ∈ Γ (T a w) ↔ a + b ∈ Γ w) ∧ (∀ a w b, τ (T a w) b = τ w (a + b)) ∧
    -- `Γ` is a union of walls
    (∀ w b, b ∈ Γ w → t w b = 0) ∧ (∀ w b b', b ∈ Γ w → Nb b b' → t w b' = 0 → b' ∈ Γ w) ∧
    -- the types
    (∀ᵐ w ∂P, (∀ b, b ∉ Γ w → τ w b = 1 ∨ τ w b = 2) ∧
      (∀ b b', b ∉ Γ w → b' ∉ Γ w → Nb b b' → τ w b = τ w b') ∧
      (∀ b b', b ∈ Γ w → b' ∉ Γ w → Nb b b' → t w b' ≠ 0 ∧ τ w b' = t w b')) ∧
    -- the hidden blocks are rare
    P {w | 0 ∉ Γ w ∧ τ w 0 ≠ t w 0} ≤ ENNReal.ofReal (C * Real.exp (-κ / 2)) ∧
    -- the entropy of the partition
    ∀ Z : Ω → Site d → Fin 3, (∀ b, Measurable fun w => Z w b) →
      (∀ᵐ w ∂P, ∀ b, b ∉ Γ w → ((Z w b : Fin 3) : ℕ) = τ w b) →
      ∀ K : ℕ, 1 ≤ K → patEntropy P Z K ≤ (κ + C) * P.real {w | 0 ∈ Γ w} * (K : ℝ) ^ d + C * (K : ℝ) ^ (d - 1)

end VdW
