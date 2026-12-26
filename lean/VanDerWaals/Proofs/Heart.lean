-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.States
public import VanDerWaals.Proofs.Field

/-!
# Blocks and stationary partitions: the statements of the splitting and gluing steps

The space is divided into blocks of side `l`. A stationary partition gives each block one of three values, `0`, `1`, `2`.
This file defines the block quantities and states the entropy inequalities for such a partition. The proofs are in other files.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace VdW

variable {d : ℕ}

/-- The block with index `b`. -/
def blk (l : ℝ) (b : Site d) : Set (Pt d) := cube (corner l b) l

/-- The number of points in a block. -/
noncomputable def num (l : ℝ) (X : Conf d) (b : Site d) : ℝ := ((ptsIn (core X) (blk l b)).card : ℝ)

/-- The coarse density `|X_b| / (l+r)^d`. -/
noncomputable def nn (l r : ℝ) (X : Conf d) (b : Site d) : ℝ := num l X b / (l + r) ^ d

/-- The pair energies between the points of `X` in the block `b` and the points of `Y` in the block `b'`. -/
noncomputable def eb (u : Pt d → ℝ) (l : ℝ) (X Y : Conf d) (b b' : Site d) : ℝ :=
  cross u (core X) (blk l b) (core Y) (blk l b')

/-- The attraction `γ^d J(γ x)`. -/
noncomputable def kac (J : Pt d → ℝ) (γ : ℝ) (x : Pt d) : ℝ := γ ^ d * J (γ • x)

/-- The blocks at distance at most `D` from the block `0`. -/
def near (d D : ℕ) : Finset (Site d) := Fintype.piFinset fun _ => Finset.Icc (-(D : ℤ)) D

/-- `j_k`: the integral of `J` over the cube with side `δ` and center `δ k`. -/
noncomputable def jj (J : Pt d → ℝ) (δ : ℝ) (k : Site d) : ℝ :=
  ∫ x in rect (fun i => δ * k i - δ / 2) (fun _ => δ), J x

/-- A partition of the blocks into three sets that depends on the configuration in a translation invariant way. -/
structure Partition (l : ℝ) (Z : Conf d → Site d → Fin 3) : Prop where
  meas : ∀ b, Measurable fun X => Z X b
  shift : ∀ a b X, Z (X.shift (-(corner l a))) b = Z X (a + b)

/-- The union of the blocks in the cube of `K^d` blocks where the pattern `z` has the value `i`. -/
def blks (l : ℝ) {K : ℕ} (z : (Fin d → Fin K) → Fin 3) (i : Fin 3) : Set (Pt d) :=
  {x | ∃ b, z b = i ∧ x ∈ blk l (boxSite b)}

/-- The event that the partition has the pattern `z` in the cube of `K^d` blocks. -/
def patEvent (Z : Conf d → Site d → Fin 3) {K : ℕ} (z : (Fin d → Fin K) → Fin 3) : Set (Conf d) :=
  {X | ∀ b, Z X (boxSite b) = z b}

/-- The entropy of the configuration in `V`, as a real number. -/
noncomputable def entR (ω : Measure (Conf d)) (V : Set (Pt d)) : ℝ := (volume V).toReal - (relEnt ω V).toReal

/-- The mean entropy of the configuration in the blocks with the value `i`, if the pattern is given. -/
noncomputable def domEnt (ω : Measure (Conf d)) (l : ℝ) (Z : Conf d → Site d → Fin 3) (i : Fin 3) (K : ℕ) : ℝ :=
  ∑ z : (Fin d → Fin K) → Fin 3, ω.real (patEvent Z z) * entR (ProbabilityTheory.cond ω (patEvent Z z)) (blks l z i)

/-! ## Splitting -/

/-- The entropy of a state is at most the entropy of the pattern plus the entropies of the three parts. -/
def SplitEntropy (d : ℕ) : Prop := 1 ≤ d → ∀ (ω : Measure (Conf d)) (l : ℝ) (Z : Conf d → Site d → Fin 3) (K : ℕ),
  IsState ω → relDens ω ≠ ∞ → 0 < l → (∀ b, Measurable fun X => Z X b) →
  (K : ℝ) ^ d * l ^ d * (1 - (relDens ω).toReal) ≤
    patEntropy ω Z K + domEnt ω l Z 0 K + domEnt ω l Z 1 K + domEnt ω l Z 2 K

/-- Lemma 2.2 (a) of the paper, summed over the blocks with the value `i`. -/
def BlockEntropy (d : ℕ) : Prop := 1 ≤ d → ∀ (φ : Pt d → ℝ) (r : ℝ), IsShortForce φ r → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (ω : Measure (Conf d)) (l : ℝ) (Z : Conf d → Site d → Fin 3) (i : Fin 3) (K : ℕ),
  IsState ω → relDens ω ≠ ∞ → 2 ≤ l → r ≤ l → Partition l Z →
  (∀ᵐ X ∂ω, freeEnergy φ (nn l r X 0) < ⊤) ∧
  domEnt ω l Z i K ≤ (K : ℝ) ^ d * ∫ X in {X | Z X 0 = i},
    ((1 / 2) * eb φ l X X 0 0 - (l + r) ^ d * (freeEnergy φ (nn l r X 0)).toReal + C * Real.log l) ∂ω

/-! ## Gluing: `m` independent copies -/

open Classical in
/-- The first copy for which the block `b` has the value `i`. -/
noncomputable def own {m : ℕ} (Z : Conf d → Site d → Fin 3) (i : Fin 3) (X : Fin m → Conf d) (b : Site d) :
    Option (Fin m) :=
  if h : ∃ j, Z (X j) b = i then some (Fin.find (fun j => Z (X j) b = i) h) else none

open Classical in
/-- The energy between two blocks of the glued configuration: the full energy if both come from the same copy, and only the
attraction if they come from different copies. -/
noncomputable def glueE {m : ℕ} (φ J : Pt d → ℝ) (γ l : ℝ) (Z : Conf d → Site d → Fin 3) (i : Fin 3)
    (X : Fin m → Conf d) (b b' : Site d) : ℝ :=
  ∑ j : Fin m, ∑ j' : Fin m, if own Z i X b = some j ∧ own Z i X b' = some j' then
    (if j = j' then eb (pot φ J γ) l (X j) (X j) b b' else -eb (kac J γ) l (X j) (X j') b b') else 0

open Classical in
/-- The number of particles in a block of the glued configuration. -/
noncomputable def glueN {m : ℕ} (l : ℝ) (Z : Conf d → Site d → Fin 3) (i : Fin 3) (X : Fin m → Conf d) (b : Site d) : ℝ :=
  ∑ j : Fin m, if own Z i X b = some j then num l (X j) b else 0

/-- A block has a neighbor in the cube of `K^d` blocks that comes from another copy (or from none). -/
def isCut {m : ℕ} (Z : Conf d → Site d → Fin 3) (i : Fin 3) (K : ℕ) (X : Fin m → Conf d) (b : Site d) : Prop :=
  ∃ b' ∈ latBox d K, Nb b b' ∧ own Z i X b ≠ own Z i X b'

/-- The variational inequality for the glued configuration in the cube of `K^d` blocks, with Shearer's inequality for the
entropy: the parts of a copy that the earlier copies leave free have at least their share of the entropy. -/
def GlueEntropy (d : ℕ) : Prop := 1 ≤ d → ∀ (φ : Pt d → ℝ) (r B M : ℝ), IsShortForce φ r → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (J : Pt d → ℝ) (γ μ l : ℝ) (ω : Measure (Conf d)) (Z : Conf d → Site d → Fin 3) (i : Fin 3) (m K : ℕ),
  IsLongForce J → (∀ x, J x ≤ B) → 0 < γ → γ ≤ 1 → |μ| ≤ M → 2 ≤ l → r ≤ l → l * γ ≤ 1 →
  IsState ω → relDens ω ≠ ∞ → Partition l Z →
  (∑ j ∈ Finset.range m, (1 - ω.real {X | Z X 0 = i}) ^ j) * domEnt ω l Z i K ≤
    pressure (pot φ J γ) μ * (K * l + (r + 1 / γ)) ^ d +
    ∫ X, ((1 / 2) * ∑ b ∈ latBox d K, ∑ b' ∈ latBox d K, glueE φ J γ l Z i X b b'
        - μ * ∑ b ∈ latBox d K, glueN l Z i X b
        + C * l ^ (d - 1) * ∑ b ∈ latBox d K, {X | isCut Z i K X b}.indicator (fun _ => (1:ℝ)) X)
      ∂(Measure.pi fun _ : Fin m => ω)

/-- The residual pair energy after the mean field part with the density `ρ` has been taken out. -/
noncomputable def resid (φ J : Pt d → ℝ) (γ l r ρ : ℝ) (X : Conf d) (k : Site d) : ℝ :=
  eb (pot φ J γ) l X X 0 k +
    l ^ d * jj J (l * γ) k * ((ρ * nn l r X 0 - ρ ^ 2 / 2) + (ρ * nn l r X k - ρ ^ 2 / 2))

/-- The result of the gluing step (Proposition 4.2 of the paper, here with the factor `1/θ³` in the error) for one value `i` of the partition. The numbers `e k` bound
the error of the block approximation of the attraction. -/
def GlueBound (d : ℕ) : Prop := 1 ≤ d → ∀ (φ : Pt d → ℝ) (r B M : ℝ), IsShortForce φ r → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (J : Pt d → ℝ) (γ μ l ρ θ σ v : ℝ) (D : ℕ) (e : Site d → ℝ) (E₁ : ℝ) (ω : Measure (Conf d))
    (Z : Conf d → Site d → Fin 3) (i : Fin 3),
  IsLongForce J → (∀ x, J x ≤ B) → 0 < γ → γ ≤ 1 → |μ| ≤ M → 2 ≤ l → r ≤ l → l * γ ≤ 1 → |ρ| ≤ M →
  1 / (l * γ) + 1 ≤ D → (∀ k, 0 ≤ e k) → ∑ k ∈ near d D, e k ≤ E₁ →
  (∀ X Y : Conf d, ∀ b k : Site d, k ≠ 0 → |eb (kac J γ) l X Y b (b + k)
      - l ^ d * jj J (l * γ) k * nn l r X b * nn l r Y (b + k)| ≤ l ^ d * e k) →
  IsState ω → relDens ω ≠ ∞ → Partition l Z → θ = ω.real {X | Z X 0 = i} → 0 < θ → 0 ≤ σ →
  (∀ k ∈ near d D, ω.real {X | Z X 0 = i ∧ Z X k ≠ i} ≤ σ) →
  0 ≤ v → ∫ X in {X | Z X 0 = i}, (nn l r X 0 - ρ) ^ 2 ∂ω ≤ v ^ 2 →
  ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, domEnt ω l Z i K ≤ (K : ℝ) ^ d * (θ * pressure (pot φ J γ) μ * l ^ d
    - l ^ d * (∫ x, J x) * ∫ X in {X | Z X 0 = i}, (ρ * nn l r X 0 - ρ ^ 2 / 2) ∂ω
    - μ * ∫ X in {X | Z X 0 = i}, num l X 0 ∂ω
    + (1 / 2) * ∑ k ∈ near d D, ∫ X in {X | Z X 0 = i ∧ Z X k = i}, resid φ J γ l r ρ X k ∂ω
    + C * l ^ d * (v + E₁ + 1 / l) * σ / θ ^ 3 + ε)

/-! ## The other interfaces -/

/-- The attraction between two blocks is `l^d j_k n n'` up to an error whose sum over `k` is small, if the blocks are large and small
compared with the range. -/
def BlockApprox (d : ℕ) : Prop := 1 ≤ d → ∀ (J : Pt d → ℝ) (r : ℝ), IsLongForce J → 1 ≤ r → ∀ ε > 0, ∃ δ₀ > 0, ∃ l₀ : ℝ, 1 ≤ l₀ ∧
  ∀ l γ : ℝ, l₀ ≤ l → 0 < γ → l * γ ≤ δ₀ → ∃ e : Site d → ℝ, (∀ k, 0 ≤ e k) ∧ (∀ D, ∑ k ∈ near d D, e k ≤ ε) ∧
    ∀ X Y : Conf d, ∀ b k : Site d, |eb (kac J γ) l X Y b (b + k)
      - l ^ d * jj J (l * γ) k * nn l r X b * nn l r Y (b + k)| ≤ l ^ d * e k

/-- The free energy `a` is what the scalar theory needs. -/
def FreeEnergyAdmissible (d : ℕ) : Prop := 1 ≤ d → ∀ (φ : Pt d → ℝ) (r : ℝ), IsShortForce φ r →
  0 < rhoCP d ∧ Tendsto (fun L : ℝ => (maxCard d L : ℝ) / L ^ d) atTop (𝓝 (rhoCP d)) ∧
  freeEnergy φ 0 = 0 ∧ (∀ ρ, freeEnergy φ ρ ≠ ⊥) ∧ ConvexFn (freeEnergy φ) ∧ LowerSemicontinuous (freeEnergy φ) ∧
  (∀ ρ < 0, freeEnergy φ ρ = ⊤) ∧ (∀ ρ > rhoCP d, freeEnergy φ ρ = ⊤) ∧ (∀ ρ, 0 ≤ ρ → ρ < rhoCP d → freeEnergy φ ρ < ⊤)

/-- The lower bound of Lebowitz and Penrose for the pressure, uniform for the forces `t J` with `t` near `1`. -/
def PressureLower (d : ℕ) : Prop := 1 ≤ d → ∀ (φ J : Pt d → ℝ) (r : ℝ), IsShortForce φ r → IsLongForce J →
  ∀ (ρ M : ℝ), freeEnergy φ ρ < ⊤ → ∀ ε > 0, ∃ s > 0, ∃ γ₀ > 0, ∀ γ t μ : ℝ, 0 < γ → γ ≤ γ₀ → |t - 1| ≤ s → |μ| ≤ M →
    μ * ρ + (∫ x, J x) / 2 * ρ ^ 2 - (freeEnergy φ ρ).toReal - ε ≤ pressure (pot φ (fun x => t * J x) γ) μ

/-- The variational principle, and the existence of ergodic equilibrium states whose densities are the one-sided derivatives. -/
def Variational (d : ℕ) : Prop := 1 ≤ d → ∀ (u : Pt d → ℝ) (R C : ℝ), Tame u R C →
  (∀ (μ : ℝ) (ω : Measure (Conf d)), IsState ω → relDens ω ≠ ∞ →
    -pressure u μ ≤ energyDensity u ω - μ * density ω - (1 - (relDens ω).toReal)) ∧
  (∀ (μ : ℝ) (ω : Measure (Conf d)), IsEquilibrium u μ ω → relDens ω ≠ ∞ ∧
    energyDensity u ω - μ * density ω - (1 - (relDens ω).toReal) = -pressure u μ ∧
    ∀ μ' : ℝ, pressure u μ + (μ' - μ) * density ω ≤ pressure u μ') ∧
  (∀ μ : ℝ, ∃ ω : Measure (Conf d), IsEquilibrium u μ ω ∧ IsErgodic ω ∧
    HasDerivWithinAt (pressure u) (density ω) (Ioi μ) μ) ∧
  (∀ μ : ℝ, ∃ ω : Measure (Conf d), IsEquilibrium u μ ω ∧ IsErgodic ω ∧
    HasDerivWithinAt (pressure u) (density ω) (Iio μ) μ)

end VdW
