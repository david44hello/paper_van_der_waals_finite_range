-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.Conf

/-!
# The scalar theory: one convex function and parabolas that touch it

The definitions of `Model` for an arbitrary function `a` in place of the free energy.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace VdW

/-- `max_ρ (μ ρ + α ρ² / 2 - a(ρ))` -/
noncomputable def pv (a : ℝ → EReal) (α μ : ℝ) : ℝ :=
  sSup ((fun ρ : ℝ => μ * ρ + α / 2 * ρ ^ 2 - (a ρ).toReal) '' {ρ | a ρ < ⊤})

/-- `W(ρ) = a(ρ) - α ρ² / 2 - μ ρ + pv(μ)` -/
noncomputable def Wv (a : ℝ → EReal) (α μ ρ : ℝ) : EReal :=
  a ρ + ((-(α / 2) * ρ ^ 2 - μ * ρ + pv a α μ : ℝ) : EReal)

/-- a kink with its two densities -/
structure KinkWith (a : ℝ → EReal) (α μ ρ₁ ρ₂ : ℝ) : Prop where
  kink : ¬ DifferentiableAt ℝ (pv a α) μ
  least : IsLeast {ρ | Wv a α μ ρ = 0} ρ₁
  greatest : IsGreatest {ρ | Wv a α μ ρ = 0} ρ₂

/-- a nondegenerate kink -/
structure NondegKink (a : ℝ → EReal) (α μ ρ₁ ρ₂ : ℝ) : Prop extends KinkWith a α μ ρ₁ ρ₂ where
  quad : ∃ c > 0, ∀ ρ : ℝ, ((c * min (|ρ - ρ₁| ^ 2) (|ρ - ρ₂| ^ 2) : ℝ) : EReal) ≤ Wv a α μ ρ

/-- The infimum of all `α` for which `a - α ρ² / 2` is not convex. -/
noncomputable def alphaCv (a : ℝ → EReal) : ℝ :=
  sInf {α : ℝ | ¬ ConvexFn fun ρ => a ρ + ((-(α / 2) * ρ ^ 2 : ℝ) : EReal)}

/-- What is used of the free energy `a`. -/
structure Admissible (a : ℝ → EReal) (R : ℝ) : Prop where
  pos : 0 < R
  zero : a 0 = 0
  ne_bot : ∀ ρ, a ρ ≠ ⊥
  convex : ConvexFn a
  lsc : LowerSemicontinuous a
  top_left : ∀ ρ < 0, a ρ = ⊤
  top_right : ∀ ρ > R, a ρ = ⊤
  finite : ∀ ρ, 0 ≤ ρ → ρ < R → a ρ < ⊤

/-- Theorem 1.2 for an arbitrary admissible function, first part. -/
def ScalarAE : Prop := ∀ (a : ℝ → EReal) (R : ℝ), Admissible a R →
  ∀ᵐ α : ℝ, alphaCv a < α → (∃ μ, ¬ DifferentiableAt ℝ (pv a α) μ) ∧
    ∀ μ, ¬ DifferentiableAt ℝ (pv a α) μ → ∃ ρ₁ ρ₂, NondegKink a α μ ρ₁ ρ₂

/-- Theorem 1.2, second part. -/
def ScalarLarge : Prop := ∀ (a : ℝ → EReal) (R : ℝ), Admissible a R → ∀ ρ ∈ Ioo 0 R, ∃ A : ℝ, ∀ α ≥ A,
  ∃ μ ρ₁ ρ₂ : ℝ, KinkWith a α μ ρ₁ ρ₂ ∧ ρ₁ < ρ ∧ ρ < ρ₂

/-- What the proof of Theorem 1.3 uses: at almost every `α` there is a nondegenerate kink whose two densities are
continuous in `α` there. -/
def ScalarCont : Prop := ∀ (a : ℝ → EReal) (R : ℝ), Admissible a R →
  ∀ᵐ α : ℝ, alphaCv a < α → ∃ μ ρ₁ ρ₂, NondegKink a α μ ρ₁ ρ₂ ∧ ∀ ε > 0, ∃ s > 0, ∀ α' : ℝ, |α' - α| < s →
    ∃ μ' ρ₁' ρ₂', KinkWith a α' μ' ρ₁' ρ₂' ∧ |ρ₁' - ρ₁| ≤ ε ∧ |ρ₂' - ρ₂| ≤ ε

/-- A kink has two different densities, both in `[0, R]`, and `W ≥ 0`. -/
def ScalarBasic : Prop := ∀ (a : ℝ → EReal) (R : ℝ), Admissible a R → ∀ α μ ρ₁ ρ₂ : ℝ, KinkWith a α μ ρ₁ ρ₂ →
  0 ≤ ρ₁ ∧ ρ₁ < ρ₂ ∧ ρ₂ ≤ R ∧ ∀ ρ, 0 ≤ Wv a α μ ρ

end VdW
