<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proof library builds and its mapped declarations use only the standard axioms. | Passed |
| nanoda | An independent checker verified the proofs of the three compared statements. | Passed |
| Comparator | The three compared theorems are exactly the ones stated in `RegistryChallenge.lean`. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_van_der_waals_finite_range/
<!-- LIVE-LINKS-END -->

# Weak Attraction of Long but Finite Range Makes the Density of Hard Spheres Jump, as in the Theory of van der Waals

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_van_der_waals_finite_range).

## What is proved

The particles are points in ℝ^d, d ≥ 2, with mutual Euclidean distances of at least 1. Two particles at the distance vector x have the energy φ(x) - γ^d J(γx). The short force φ is even, Borel measurable, bounded for lengths of at least 1, and zero from a length r ≥ 1 on. The long force J is nonnegative, even, bounded, Borel measurable, continuous almost everywhere, zero outside of [-1,1]^d, and α = ∫J is positive. So the attraction is weak for small γ, and it has the finite range 1/γ, measured with the largest absolute value of a coordinate. The temperature is contained in φ and J. The theory of van der Waals and Maxwell has the pressure p_vdW(μ) = max over ρ of μρ + αρ²/2 - a(ρ), where a is the free energy per volume without the long force. (Lean defines it as a supremum and proves in `exists_mx` that the maximum is attained.) A kink of a function is a point at which it is not differentiable. A kink of p_vdW has two densities ρ₁ < ρ₂, the smallest and the largest density at which the maximum is attained. It is nondegenerate if there is c > 0 such that μρ + αρ²/2 - a(ρ) ≤ p_vdW(μ) - c min(|ρ - ρ₁|², |ρ - ρ₂|²) for all ρ. So the maximum is attained only at ρ₁ and ρ₂.

- **Theorem 1.1** (`theorem_1_1`). Let p_vdW have a nondegenerate kink at μ\*. For each ε > 0 there are γ₀ > 0 and τ₀ > 0 such that the following holds for every fixed γ with 0 < γ ≤ γ₀. (a) If |μ - μ\*| ≤ τ₀, then each ergodic equilibrium state at μ has a density within ε of ρ₁ or within ε of ρ₂. (b) At some μ_γ in [μ\* - τ₀, μ\* + τ₀] the pressure has a kink. Its left derivative is within ε of ρ₁, and its right derivative within ε of ρ₂. These two numbers are different, and they are the densities of two ergodic equilibrium states at μ_γ. The free energy is finite and affine on [ρ₁ + ε, ρ₂ - ε].
- **The claim of the abstract on almost every temperature** (`theorem_1_1_almost_every`), with α in place of the temperature. It joins the kink and the affine free energy of Theorem 1.1 (b) with the first half of Theorem 1.2. Let J = αJ₀ with ∫J₀ = 1, and let α_c be the infimum of all α for which a(ρ) - αρ²/2 is not convex. For almost every α > α_c the pressure p_vdW has a kink, and all its kinks are nondegenerate. For each of them, with the densities ρ₁ < ρ₂, and each ε > 0 there is γ₀ > 0 such that for every fixed γ with 0 < γ ≤ γ₀ the pressure has a kink whose left derivative is within ε of ρ₁ and whose right derivative is within ε of ρ₂, and the free energy is finite and affine on [ρ₁ + ε, ρ₂ - ε].
- **Theorem 1.3** (`theorem_1_3`). Let J = αJ₀ with ∫J₀ = 1, and let α_c < α_a < α_b. For all ε, η > 0 there are γ₀ > 0 and a finite union T of intervals in [α_a, α_b], whose complement in [α_a, α_b] has measure at most η, with the following property. For each α in T there is a kink of p_vdW with densities ρ₁ < ρ₂ such that for every γ with 0 < γ ≤ γ₀ the pressure for J = αJ₀ has a kink whose left derivative is within ε of ρ₁ and whose right derivative is within ε of ρ₂. The number γ₀ is the same for all α in T.

These three declarations are compared with their statements by `lake comparator`. The library also proves, outside of this comparison:

- **Theorem 1.2** (`theorem_1_2`), with both parts. Let J = αJ₀ with ∫J₀ = 1. For almost every α > α_c the pressure p_vdW has a kink, and all its kinks are nondegenerate. For each density ρ strictly between 0 and the density of the closest packing, and all large enough α, there is a kink with ρ₁ < ρ < ρ₂.
- **An example** (`example_squareWell`): for hard spheres with an attraction that is constant on the Euclidean unit ball, the square well, there is an α for which p_vdW has a nondegenerate kink. So the assumptions of Theorem 1.1 hold together for this system.
- **The variational principle** (`variational`), Lemma 2.1 of the paper for states that are invariant under all translations, with ergodic equilibrium states whose densities are the one-sided derivatives of the pressure. The inequality is stated for states with a finite entropy per volume, for all others the free energy is plus infinity. It is stated with the compactness of the next item as a hypothesis.
- **Compactness of states** (`statesCompact`): each sequence of translation invariant states with hard core whose entropies per volume are bounded below by the same number has a subsequence that converges locally to a translation invariant state with hard core. The bound holds for the limit, too (`relDens_le_of_localConv`). The paper cites Georgii and Zessin for the compactness. Here it is proved.

No result of others is assumed. The three compared theorems and Theorem 1.2 have no hypothesis that stands for a cited result or for a step of the proof, and there are no computer calculations taken on trust.

## What to know when you compare Lean and the paper

- The Lean statements speak about α and not about the temperature. "Almost every" and the measure in Theorem 1.3 refer to the Lebesgue measure for α. In these statements φ is fixed and only α varies. For hard spheres with a fixed attraction α is proportional to the inverse temperature 1/T, so the claims for almost every temperature and for the temperatures in a closed and bounded interval follow with T = 1/α, a map that is Lipschitz continuous in both directions on such an interval. This last step is in the paper, and it is not a Lean statement.
- The hard core is a condition on the configurations (`HC`), and not an infinite value of φ. The values of φ at Euclidean lengths below 1 have no influence on the energy. Lean asks that φ is even and Borel measurable there, too, which holds for example if φ is set to zero at these lengths.
- The pressure is the limit of log Ξ / L^d for the cubes [0, L)^d. Lean proves that this limit exists (`pressure_spec`).
- The free energies a and f_γ are defined as the Legendre transforms of the pressures, with values in the extended real numbers. The paper says this for f_γ, and a is the same free energy without the long force.
- The entropy per volume of a state is the limit over cubes. Lean proves that it exists (`entropyDensity_eq`).
- States are invariant under all translations of ℝ^d, and equilibrium states minimize e - μρ - s among these states, as in Section 1.1 of the paper. "Ergodic" refers to all translations of ℝ^d, too.
- The intervals of Theorem 1.3 may be open, closed or half open, single points or empty, and they may overlap.
- Some steps of the proof differ from the paper. [WHAT_TO_READ.md](WHAT_TO_READ.md) names them.

## Not formalized

- The fact, which the paper cites from Georgii and does not use in the proof, that the equilibrium states are the translation invariant Gibbs measures.
- The convergence of p_γ to p_vdW for all μ (part of Lemma 2.2 (b)) as a statement of its own. Lean proves the lower bound for p_γ and, near a kink, the estimates that the proof needs.
- The remarks between and after the theorems in Section 1, and Section 6. Among them are the remarks on the freezing of the hard spheres.
- The discussion of earlier work.

The other lemmas and propositions of the paper are steps of the proof. The library proves what the main theorems need from them, some of them in another or in a weaker form than the paper (Lemmas 3.6 and 3.7 and Propositions 4.1, 4.2 and 5.1). [CLAIM_MAP.tsv](CLAIM_MAP.tsv) lists them with their declarations. Its notes name the main differences, and the Lean statement has all hypotheses. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). The one file with open proofs is `RegistryChallenge.lean`. It states the three compared theorems with all their definitions for the independent check.

## How to verify

Install Lean 4 with [elan](https://github.com/leanprover/elan) and run, in this folder:

```bash
./scripts/check.sh
```

The last line is `PASS Build, source scan and mapped declaration audit.` To print the axioms of the main theorems, run `lake env lean PrintAxioms.lean`. They are `propext`, `Classical.choice` and `Quot.sound`. The independent comparison is `lake comparator --config=comparator.json`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
