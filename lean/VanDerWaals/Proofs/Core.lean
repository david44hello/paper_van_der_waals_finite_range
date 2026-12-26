-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.Pots
public import VanDerWaals.Proofs.Local

/-!
# The interfaces of the last steps: the mean field, the partition with cheap cuts, and the gap proposition
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace VdW

variable {d : ℕ}

/-- The numbers `j_k`. -/
def JJFacts (d : ℕ) : Prop := 1 ≤ d → ∀ J : Pt d → ℝ, IsLongForce J → ∀ δ : ℝ, 0 < δ →
  (∀ k, 0 ≤ jj J δ k) ∧ (∀ k, jj J δ (-k) = jj J δ k) ∧
  (∀ D : ℕ, 1 / δ + 1 ≤ D → (∀ k, k ∉ near d D → jj J δ k = 0) ∧ ∑ k ∈ near d D, jj J δ k = ∫ x, J x)

/-- Mean values with the weights `j_k` depend continuously on the block, uniformly in `δ`. -/
def MeanCont (d : ℕ) : Prop := 1 ≤ d → ∀ J : Pt d → ℝ, IsLongForce J → ∀ N : ℝ, 0 ≤ N → ∀ ζ > 0, ∃ t₀ > 0, t₀ ≤ 1 ∧
  ∀ δ : ℝ, 0 < δ → ∀ D : ℕ, 1 / δ + 1 ≤ D → ∀ n : Site d → ℝ, (∀ b, 0 ≤ n b ∧ n b ≤ N) →
  ∀ b b' : Site d, (∀ i, |((b i - b' i : ℤ) : ℝ)| * δ ≤ t₀) →
    |∑ k ∈ near d D, jj J δ k * n (b + k) - ∑ k ∈ near d D, jj J δ k * n (b' + k)| ≤ ζ

/-- Density and energy per volume from the blocks. -/
def BlockMeans (d : ℕ) : Prop := 1 ≤ d → ∀ (u : Pt d → ℝ) (R C : ℝ), Tame u R C → ∀ (ω : Measure (Conf d)) (l : ℝ) (D : ℕ),
  IsState ω → 1 ≤ l → R ≤ l * D →
  ∫ X, num l X 0 ∂ω = density ω * l ^ d ∧
  (1 / 2) * ∑ k ∈ near d D, ∫ X, eb u l X X 0 k ∂ω = energyDensity u ω * l ^ d

/-- For a state that is ergodic under all translations, an event that is invariant under the lattice `l ℤ^d` is independent
of the mean number of particles. -/
def ErgodicLattice (d : ℕ) : Prop := 1 ≤ d → ∀ (ω : Measure (Conf d)) (l : ℝ) (T : Set (Conf d)), IsState ω → IsErgodic ω →
  0 < l → MeasurableSet T → (∀ a : Site d, Conf.shift (-(corner l a)) ⁻¹' T = T) →
  ∫ X in T, num l X 0 ∂ω = density ω * l ^ d * ω.real T

/-- The function `W` as a real number. -/
noncomputable def wR (φ : Pt d → ℝ) (α μ ρ : ℝ) : ℝ :=
  (freeEnergy φ ρ).toReal - α / 2 * ρ ^ 2 - μ * ρ + pvdW φ α μ

/-- The mean of the coarse densities around a block. -/
noncomputable def mm (J : Pt d → ℝ) (δ l r : ℝ) (D : ℕ) (X : Conf d) (b : Site d) : ℝ :=
  (∫ x, J x)⁻¹ * ∑ k ∈ near d D, jj J δ k * nn l r X (b + k)

/-- `w'_b = W(n_b) + (α/4) (n_b - m_b)²` -/
noncomputable def wp (φ J : Pt d → ℝ) (μ δ l r : ℝ) (D : ℕ) (X : Conf d) (b : Site d) : ℝ :=
  wR φ (∫ x, J x) μ (nn l r X b) + (∫ x, J x) / 4 * (nn l r X b - mm J δ l r D X b) ^ 2

/-- Section 3 of the paper: a stationary partition of the blocks into domains of the types `1` and `2` and the inner parts of the walls
(value `0`). The number `σ` is the density of the visible walls. -/
def CutPartition (d : ℕ) : Prop := 2 ≤ d → ∀ (φ J : Pt d → ℝ) (r μs ρ₁ ρ₂ : ℝ), IsShortForce φ r → IsLongForce J →
  0 ≤ ρ₁ → ρ₁ < ρ₂ →
  (∃ c > 0, ∀ ρ : ℝ, freeEnergy φ ρ < ⊤ → c * min ((ρ - ρ₁) ^ 2) ((ρ - ρ₂) ^ 2) ≤ wR φ (∫ x, J x) μs ρ) →
  ∃ c₃ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∃ δ₁ > 0, δ₁ ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ → ∃ l₁ : ℝ, ∀ l : ℝ, l₁ ≤ l →
  ∀ D : ℕ, 1 / δ + 1 ≤ D → (D : ℝ) ≤ 1 / δ + 3 →
  ∀ ω : Measure (Conf d), IsState ω → (∀ᵐ X ∂ω, freeEnergy φ (nn l r X 0) < ⊤) →
  ∃ (Z : Conf d → Site d → Fin 3) (σ : ℝ) (B : Set (Conf d)), Partition l Z ∧ 0 ≤ σ ∧ MeasurableSet B ∧
    ω.real {X | Z X 0 = 0} ≤ σ ∧
    (∀ k ∈ near d D, ∀ᵐ X ∂ω, ¬ (Z X 0 = 1 ∧ Z X k = 2) ∧ ¬ (Z X 0 = 2 ∧ Z X k = 1)) ∧
    (∀ k ∈ near d D, ω.real {X | Z X 0 = 1 ∧ Z X k ≠ 1} ≤ σ ∧ ω.real {X | Z X 0 = 2 ∧ Z X k ≠ 2} ≤ σ) ∧
    (∀ K : ℕ, 1 ≤ K → patEntropy ω Z K ≤ (c₃ / 16 * l ^ d + C) * σ * (K : ℝ) ^ d + C * (K : ℝ) ^ (d - 1)) ∧
    -- the densities in the domains
    (∫ X in {X | Z X 0 = 1}, (nn l r X 0 - ρ₁) ^ 2 ∂ω ≤
      C * ∫ X, wp φ J μs δ l r D X 0 ∂ω + C * Real.exp (-(c₃ / 32) * l ^ d)) ∧
    (∫ X in {X | Z X 0 = 2}, (nn l r X 0 - ρ₂) ^ 2 ∂ω ≤
      C * ∫ X, wp φ J μs δ l r D X 0 ∂ω + C * Real.exp (-(c₃ / 32) * l ^ d)) ∧
    -- the inner part `B` of the walls pays for the cuts
    (∀ᵐ X ∂ω, X ∈ B → Z X 0 = 0 ∧ ∀ k ∈ near d D, Z X k = 0) ∧
    c₃ * σ ≤ ∫ X in B, wp φ J μs δ l r D X 0 ∂ω ∧
    (∫ x, J x) * (∫ X in {X | Z X 0 = 1 ∧ ∃ k ∈ near d D, Z X k ≠ 1}, (nn l r X 0 - ρ₁) ^ 2 ∂ω +
      ∫ X in {X | Z X 0 = 2 ∧ ∃ k ∈ near d D, Z X k ≠ 2}, (nn l r X 0 - ρ₂) ^ 2 ∂ω) ≤
      (1 / 4) * ∫ X in B, wp φ J μs δ l r D X 0 ∂ω ∧
    -- without visible walls there is one domain
    (σ = 0 → ∀ᵐ X ∂ω, Z X 0 ≠ 0 ∧ ∀ b, Z X b = Z X 0)

/-- Proposition 5.1 of the paper for equilibrium states that are ergodic under all translations, together with the densities at the two ends of the interval of `μ`, uniformly for all forces
`t J` with `t` near `1`. -/
def GapAll (d : ℕ) : Prop := 2 ≤ d → ∀ (φ J : Pt d → ℝ) (r μs ρ₁ ρ₂ : ℝ), IsShortForce φ r → IsLongForce J →
  IsNondegenerateKink φ (∫ x, J x) μs ρ₁ ρ₂ → ∀ ε > 0, ∃ τ₁ > 0, ∀ τ₀ : ℝ, 0 < τ₀ → τ₀ ≤ τ₁ →
  ∃ s > 0, ∃ γ₀ > 0, ∀ γ t : ℝ, 0 < γ → γ ≤ γ₀ → |t - 1| ≤ s →
    (∀ μ : ℝ, |μ - μs| ≤ τ₀ → ∀ ω : Measure (Conf d), IsEquilibrium (pot φ (fun x => t * J x) γ) μ ω → IsErgodic ω →
      |density ω - ρ₁| ≤ ε ∨ |density ω - ρ₂| ≤ ε) ∧
    (∀ ω : Measure (Conf d), IsEquilibrium (pot φ (fun x => t * J x) γ) (μs - τ₀) ω → density ω ≤ ρ₁ + ε) ∧
    (∀ ω : Measure (Conf d), IsEquilibrium (pot φ (fun x => t * J x) γ) (μs + τ₀) ω → ρ₂ - ε ≤ density ω)

end VdW
