-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.AnimalProof
public import VanDerWaals.Proofs.Compact
public import VanDerWaals.Proofs.FieldProof
public import VanDerWaals.Proofs.SplitProof
public import VanDerWaals.Proofs.GlueEntropyProof
public import VanDerWaals.Proofs.GlueBoundProof
public import VanDerWaals.Proofs.PressureProof
public import VanDerWaals.Proofs.JJProof
public import VanDerWaals.Proofs.ErgodicProof
public import VanDerWaals.Proofs.CutProof
public import VanDerWaals.Proofs.GapProof
public import VanDerWaals.Proofs.ExistProof
public import VanDerWaals.Proofs.FinalProof

/-!
# The three main theorems of the paper

The numbers are those of version 1 of the paper. All definitions are in `Defs`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace VdW

variable {d : ℕ}

/-- Proposition 5.1 of the paper for states that are ergodic under all translations, with all its inputs proved. -/
lemma gap (d : ℕ) : GapAll d := by
  intro hd
  have hd1 : 1 ≤ d := by omega
  exact gapAll d (splitEntropy d) (blockEntropy d) (glueBound d (glueEntropy d)) (blockApprox d) (pressureLower d)
    (variational d (statesCompact d hd1)) (jjFacts d) (blockMeans d)
    (cutPartition d (domainField animalCount) (jjFacts d) (meanCont d)) (ergodicLattice d) (freeEnergyAdmissible d) hd

/-- **Theorem 1.1.** Let `d ≥ 2`, let `φ` be a short force with range `r` and `J` a long force. Let the pressure of van der
Waals and Maxwell for `α = ∫ J` have a nondegenerate kink at `μs`, with the densities `ρ₁ < ρ₂`. For each `ε > 0` there are
`γ₀ > 0` and `τ₀ > 0` such that for each `0 < γ ≤ γ₀` the following holds for the pair energy `φ(x) - γ^d J(γ x)`.

(a) If `|μ - μs| ≤ τ₀`, then each ergodic equilibrium state at `μ` has a density within `ε` of `ρ₁` or within `ε` of `ρ₂`.

(b) There is `μγ` with `|μγ - μs| ≤ τ₀` at which the pressure has a kink. Its left derivative `m₁` is within `ε` of `ρ₁`, its
right derivative `m₂` is within `ε` of `ρ₂`, and `m₁ < m₂`. There are ergodic equilibrium states at `μγ` with the densities `m₁`
and `m₂`. The free energy is finite and affine on `[ρ₁ + ε, ρ₂ - ε]`. -/
theorem theorem_1_1 (hd : 2 ≤ d) {φ J : Pt d → ℝ} {r μs ρ₁ ρ₂ : ℝ} (hφ : IsShortForce φ r) (hJ : IsLongForce J)
    (hk : IsNondegenerateKink φ (∫ x, J x) μs ρ₁ ρ₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ₀ > 0, ∃ τ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      (∀ μ : ℝ, |μ - μs| ≤ τ₀ → ∀ ω : Measure (Conf d), IsEquilibrium (pot φ J γ) μ ω → IsErgodic ω →
        |density ω - ρ₁| ≤ ε ∨ |density ω - ρ₂| ≤ ε) ∧
      ∃ μγ ∈ Icc (μs - τ₀) (μs + τ₀), ∃ m₁ m₂ : ℝ,
        HasKinkWithSlopes (pressure (pot φ J γ)) μγ m₁ m₂ ∧ |m₁ - ρ₁| ≤ ε ∧ |m₂ - ρ₂| ≤ ε ∧ m₁ < m₂ ∧
        (∃ ω₁ ω₂ : Measure (Conf d),
          (IsEquilibrium (pot φ J γ) μγ ω₁ ∧ IsErgodic ω₁ ∧ density ω₁ = m₁) ∧
          (IsEquilibrium (pot φ J γ) μγ ω₂ ∧ IsErgodic ω₂ ∧ density ω₂ = m₂)) ∧
        AffineOnIcc (freeEnergy (pot φ J γ)) (ρ₁ + ε) (ρ₂ - ε) := by
  have hd1 : 1 ≤ d := by omega
  have had := admissible hd1 (freeEnergyAdmissible d) hφ
  obtain ⟨-, hlt, -, -⟩ := scalarBasic _ _ had _ _ _ _ ⟨hk.kink, hk.least, hk.greatest⟩
  set ε' := min ε ((ρ₂ - ρ₁) / 8) with hε'
  have h1 : 0 < ε' := lt_min hε (by linarith)
  have h2 : ε' ≤ ε := min_le_left _ _
  have h3 : ε' ≤ (ρ₂ - ρ₁) / 8 := min_le_right _ _
  obtain ⟨τ₀, hτ, H⟩ := gap d hd φ J r μs ρ₁ ρ₂ hφ hJ hk ε' h1
  obtain ⟨s, hs, γ₀, hγ₀, H⟩ := H τ₀ hτ le_rfl
  obtain ⟨Cφ, hC⟩ := hφ.tame
  obtain ⟨B, hB⟩ := hJ.bounded
  refine ⟨min γ₀ 1, lt_min hγ₀ one_pos, τ₀, hτ, fun γ hγ hγ' => ?_⟩
  obtain ⟨H1, H2, H3⟩ := H γ 1 hγ (hγ'.trans (min_le_left _ _)) (by simpa using hs.le)
  simp only [one_mul] at H1 H2 H3
  refine ⟨fun μ hμ ω hω he => ?_, ?_⟩
  · exact (H1 μ hμ ω hω he).imp (fun h => h.trans h2) fun h => h.trans h2
  · obtain ⟨μγ, hμγ, ω₁, ω₂, hω₁, hω₂, hK, hm1, hm2, hm, hf⟩ := kink_of_gap hd1 (variational d (statesCompact d hd1))
      (tame_pot hC hJ hB hγ (hγ'.trans (min_le_right _ _))) (a := μs - τ₀) (b := μs + τ₀) (ρ₁ := ρ₁) (ρ₂ := ρ₂)
      (ε := ε') (by linarith) (by linarith)
      (fun μ hμ => H1 μ (abs_le.2 ⟨by linarith [hμ.1], by linarith [hμ.2]⟩)) H2 H3
    refine ⟨μγ, hμγ, density ω₁, density ω₂, hK, hm1.trans h2, hm2.trans h2, hm,
      ⟨ω₁, ω₂, ⟨hω₁.1, hω₁.2, rfl⟩, ⟨hω₂.1, hω₂.2, rfl⟩⟩, -(pressure (pot φ J γ) μγ), μγ, fun ρ hρ => ?_⟩
    rw [hf ρ ⟨by linarith [hρ.1, (abs_le.1 hm1).2], by linarith [hρ.2, (abs_le.1 hm2).1]⟩]
    congr 1; ring

/-- **Theorem 1.2.** Let `d ≥ 2`, let `φ` be a short force and `J₀` a long force with `∫ J₀ = 1`, and let `J = α J₀`. For almost
every `α > α_c` the pressure of van der Waals and Maxwell has a kink, and all its kinks are nondegenerate. For each density `ρ`
strictly between `0` and the density of the closest packing, and for all large enough `α`, there is a kink with `ρ₁ < ρ < ρ₂`. -/
theorem theorem_1_2 (hd : 2 ≤ d) {φ J₀ : Pt d → ℝ} {r : ℝ} (hφ : IsShortForce φ r) (hJ : IsLongForce J₀)
    (hJ1 : ∫ x, J₀ x = 1) :
    (∀ᵐ α : ℝ, alphaC φ < α →
      (∃ μ, IsKink (pvdW φ (∫ x, α * J₀ x)) μ) ∧
      ∀ μ, IsKink (pvdW φ (∫ x, α * J₀ x)) μ → ∃ ρ₁ ρ₂, IsNondegenerateKink φ (∫ x, α * J₀ x) μ ρ₁ ρ₂) ∧
    ∀ ρ ∈ Ioo 0 (rhoCP d), ∃ A : ℝ, ∀ α ≥ A, ∃ μ ρ₁ ρ₂ : ℝ,
      IsKinkWith φ (∫ x, α * J₀ x) μ ρ₁ ρ₂ ∧ ρ₁ < ρ ∧ ρ < ρ₂ := by
  have had := admissible (by omega) (freeEnergyAdmissible d) hφ
  have e : ∀ α : ℝ, ∫ x, α * J₀ x = α := fun α => by rw [integral_const_mul, hJ1, mul_one]
  simp only [e]
  refine ⟨?_, ?_⟩
  · filter_upwards [scalarAE _ _ had] with α hα hαc
    obtain ⟨h1, h2⟩ := hα hαc
    refine ⟨h1, fun μ hμ => ?_⟩
    obtain ⟨ρ₁, ρ₂, h⟩ := h2 μ hμ
    exact ⟨ρ₁, ρ₂, ⟨⟨h.kink, h.least, h.greatest⟩, h.quad⟩⟩
  · intro ρ hρ
    obtain ⟨A, hA⟩ := scalarLarge _ _ had ρ hρ
    refine ⟨A, fun α hα => ?_⟩
    obtain ⟨μ, ρ₁, ρ₂, h, h1, h2⟩ := hA α hα
    exact ⟨μ, ρ₁, ρ₂, ⟨h.kink, h.least, h.greatest⟩, h1, h2⟩

/-- **The claim of the abstract** with `α` in place of the temperature. It joins the kink and the affine free energy of
Theorem 1.1 (b) with the first half of Theorem 1.2. Part (a) and the equilibrium states of Theorem 1.1, and the second half
of Theorem 1.2 are not a part of it. Let `d ≥ 2`, let `φ` be a short force and `J₀` a long force with
`∫ J₀ = 1`, and let `J = α J₀`. For almost every `α > α_c` the pressure of van der Waals and Maxwell has a kink, and each of its
kinks `μs` is nondegenerate, with two densities `ρ₁ < ρ₂` that have the following property. For each `ε > 0` there is `γ₀ > 0` such that for each
`0 < γ ≤ γ₀` the pressure for the pair energy `φ(x) - γ^d α J₀(γ x)` has a kink, at which the left derivative is within `ε` of `ρ₁`
and the right derivative within `ε` of `ρ₂`, and the free energy is finite and affine on `[ρ₁ + ε, ρ₂ - ε]`. -/
theorem theorem_1_1_almost_every (hd : 2 ≤ d) {φ J₀ : Pt d → ℝ} {r : ℝ} (hφ : IsShortForce φ r) (hJ : IsLongForce J₀)
    (hJ1 : ∫ x, J₀ x = 1) :
    ∀ᵐ α : ℝ, alphaC φ < α →
      (∃ μ, IsKink (pvdW φ (∫ x, α * J₀ x)) μ) ∧
      ∀ μs, IsKink (pvdW φ (∫ x, α * J₀ x)) μs → ∃ ρ₁ ρ₂ : ℝ, IsNondegenerateKink φ (∫ x, α * J₀ x) μs ρ₁ ρ₂ ∧ ρ₁ < ρ₂ ∧
        ∀ ε > 0, ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∃ μγ m₁ m₂ : ℝ,
          HasKinkWithSlopes (pressure (pot φ (fun x => α * J₀ x) γ)) μγ m₁ m₂ ∧ |m₁ - ρ₁| ≤ ε ∧ |m₂ - ρ₂| ≤ ε ∧
          AffineOnIcc (freeEnergy (pot φ (fun x => α * J₀ x) γ)) (ρ₁ + ε) (ρ₂ - ε) := by
  have had := admissible (by omega) (freeEnergyAdmissible d) hφ
  have h0 := alphaC_nonneg had.convex
  filter_upwards [(theorem_1_2 hd hφ hJ hJ1).1] with α hα hαc
  obtain ⟨h1, h2⟩ := hα hαc
  refine ⟨h1, fun μs hμ => ?_⟩
  obtain ⟨ρ₁, ρ₂, hk⟩ := h2 μs hμ
  obtain ⟨-, hlt, -, -⟩ := scalarBasic _ _ had _ _ _ _ ⟨hk.kink, hk.least, hk.greatest⟩
  refine ⟨ρ₁, ρ₂, hk, hlt, fun ε hε => ?_⟩
  obtain ⟨γ₀, hγ₀, τ₀, -, H⟩ := theorem_1_1 hd hφ (hJ.smul (h0.trans_lt hαc)) hk hε
  refine ⟨γ₀, hγ₀, fun γ hγ hγ' => ?_⟩
  obtain ⟨-, μγ, -, m₁, m₂, hK, hm1, hm2, -, -, haff⟩ := H γ hγ hγ'
  exact ⟨μγ, m₁, m₂, hK, hm1, hm2, haff⟩

/-- **Theorem 1.3.** Let `d ≥ 2`, let `φ` be a short force and `J₀` a long force with `∫ J₀ = 1`, and let `α_c < αa < αb`. For
all `ε, η > 0` there are `γ₀ > 0` and a finite union `T ⊆ [αa, αb]` of intervals, whose complement in `[αa, αb]` has measure at
most `η`, with the following property. For each `α ∈ T` the pressure of van der Waals and Maxwell has a kink with densities
`ρ₁ < ρ₂` such that for all `0 < γ ≤ γ₀` the pressure for the pair energy `φ(x) - γ^d α J₀(γ x)` has a kink at which the left
derivative is within `ε` of `ρ₁` and the right derivative within `ε` of `ρ₂`. The number `γ₀` is the same for all `α ∈ T`. -/
theorem theorem_1_3 (hd : 2 ≤ d) {φ J₀ : Pt d → ℝ} {r αa αb : ℝ} (hφ : IsShortForce φ r) (hJ : IsLongForce J₀)
    (hJ1 : ∫ x, J₀ x = 1) (hαa : alphaC φ < αa) (hab : αa < αb) {ε : ℝ} (hε : 0 < ε) {η : ℝ} (hη : 0 < η) :
    ∃ γ₀ > 0, ∃ T : Set ℝ, T ⊆ Icc αa αb ∧
      (∃ I : Finset (Set ℝ), (∀ S ∈ I, S.OrdConnected) ∧ T = ⋃ S ∈ I, S) ∧
      volume (Icc αa αb \ T) ≤ ENNReal.ofReal η ∧
      ∀ α ∈ T, ∃ μs ρ₁ ρ₂ : ℝ, IsKinkWith φ (∫ x, α * J₀ x) μs ρ₁ ρ₂ ∧ ρ₁ < ρ₂ ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∃ μγ m₁ m₂ : ℝ,
          HasKinkWithSlopes (pressure (pot φ (fun x => α * J₀ x) γ)) μγ m₁ m₂ ∧
          |m₁ - ρ₁| ≤ ε ∧ |m₂ - ρ₂| ≤ ε := by
  classical
  have had := admissible (by omega) (freeEnergyAdmissible d) hφ
  have h0 : 0 < αa := (alphaC_nonneg had.convex).trans_lt hαa
  -- the good values of α
  set G : Set ℝ := {α₀ | α₀ ∈ Icc αa αb ∧ ∃ μ ρ₁ ρ₂, NondegKink (freeEnergy φ) α₀ μ ρ₁ ρ₂ ∧ ∀ ε > 0, ∃ s > 0,
    ∀ α' : ℝ, |α' - α₀| < s → ∃ μ' ρ₁' ρ₂', KinkWith (freeEnergy φ) α' μ' ρ₁' ρ₂' ∧ |ρ₁' - ρ₁| ≤ ε ∧ |ρ₂' - ρ₂| ≤ ε}
    with hG
  have hnull : volume (Icc αa αb \ G) = 0 := by
    have h := scalarCont _ _ had
    rw [ae_iff] at h
    refine measure_mono_null ?_ h
    rintro α ⟨hα, hαG⟩ hgood
    exact hαG ⟨hα, hgood (hαa.trans_le hα.1)⟩
  have hloc : ∀ α₀ : ℝ, ∃ s > 0, ∃ γ₀ > 0, α₀ ∈ G → ∀ α ∈ Metric.ball α₀ s,
      ∃ μs ρ₁ ρ₂ : ℝ, IsKinkWith φ (∫ x, α * J₀ x) μs ρ₁ ρ₂ ∧ ρ₁ < ρ₂ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∃ μγ m₁ m₂ : ℝ,
        HasKinkWithSlopes (pressure (pot φ (fun x => α * J₀ x) γ)) μγ m₁ m₂ ∧ |m₁ - ρ₁| ≤ ε ∧ |m₂ - ρ₂| ≤ ε := by
    intro α₀
    by_cases h : α₀ ∈ G
    · obtain ⟨s, hs, γ₀, hγ₀, H⟩ := theorem_1_3_local hd (freeEnergyAdmissible d) (variational d (statesCompact d (by omega))) (gap d) hφ hJ hJ1 (h0.trans_le h.1.1) h.2 hε
      exact ⟨s, hs, γ₀, hγ₀, fun _ => H⟩
    · exact ⟨1, one_pos, 1, one_pos, fun h' => absurd h' h⟩
  choose s hs γ₀ hγ₀ H using hloc
  set U : Set ℝ := ⋃ α₀ ∈ G, Metric.ball α₀ (s α₀) with hU
  have hUo : IsOpen U := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hGU : G ⊆ U := fun α hα => mem_biUnion hα (Metric.mem_ball_self (hs α))
  obtain ⟨K, hKA, hKc, hKm⟩ := (hUo.measurableSet.inter (measurableSet_Icc (a := αa) (b := αb))).exists_isCompact_diff_lt
    (μ := volume) (measure_ne_top_of_subset inter_subset_right (by simp)) (ε := ENNReal.ofReal η) (by simpa using hη)
  obtain ⟨F, hFG, hKF⟩ : ∃ F : Finset ℝ, (∀ α₀ ∈ F, α₀ ∈ G) ∧ K ⊆ ⋃ α₀ ∈ F, Metric.ball α₀ (s α₀) := by
    obtain ⟨b', hb', hfin, hcov⟩ := hKc.elim_finite_subcover_image (b := G) (c := fun α₀ => Metric.ball α₀ (s α₀))
      (fun _ _ => Metric.isOpen_ball) (hKA.trans inter_subset_left)
    exact ⟨hfin.toFinset, fun α₀ h => hb' (hfin.mem_toFinset.1 h), by simpa using hcov⟩
  obtain ⟨γ₁, hγ₁, hγ₁F⟩ : ∃ γ₁ > 0, ∀ α₀ ∈ F, γ₁ ≤ γ₀ α₀ := by
    have h1 : ∀ᶠ γ : ℝ in 𝓝[>] 0, ∀ α₀ ∈ F, γ ≤ γ₀ α₀ := by
      rw [eventually_all_finset]
      intro α₀ _
      filter_upwards [Ioo_mem_nhdsGT (hγ₀ α₀)] with γ hγ using hγ.2.le
    obtain ⟨γ, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨γ, h3, h2⟩
  refine ⟨γ₁, hγ₁, ⋃ α₀ ∈ F, Metric.ball α₀ (s α₀) ∩ Icc αa αb, ?_, ?_, ?_, ?_⟩
  · exact iUnion₂_subset fun _ _ => inter_subset_right
  · refine ⟨F.image fun α₀ => Metric.ball α₀ (s α₀) ∩ Icc αa αb, ?_, ?_⟩
    · intro S hS
      obtain ⟨α₀, -, rfl⟩ := Finset.mem_image.1 hS
      rw [Real.ball_eq_Ioo]
      exact ordConnected_Ioo.inter ordConnected_Icc
    · rw [Finset.set_biUnion_finset_image]
  · have hsub : Icc αa αb \ (⋃ α₀ ∈ F, Metric.ball α₀ (s α₀) ∩ Icc αa αb) ⊆
        (Icc αa αb \ G) ∪ ((U ∩ Icc αa αb) \ K) := by
      rintro α ⟨hα, hn⟩
      by_cases hαU : α ∈ U
      · refine Or.inr ⟨⟨hαU, hα⟩, fun hαK => hn ?_⟩
        obtain ⟨α₀, h1, h2⟩ := mem_iUnion₂.1 (hKF hαK)
        exact mem_iUnion₂.2 ⟨α₀, h1, h2, hα⟩
      · exact Or.inl ⟨hα, fun h => hαU (hGU h)⟩
    calc volume _ ≤ volume ((Icc αa αb \ G) ∪ ((U ∩ Icc αa αb) \ K)) := measure_mono hsub
      _ ≤ volume (Icc αa αb \ G) + volume ((U ∩ Icc αa αb) \ K) := measure_union_le _ _
      _ ≤ 0 + ENNReal.ofReal η := add_le_add hnull.le hKm.le
      _ = _ := zero_add _
  · intro α hα
    obtain ⟨α₀, h1, h2⟩ := mem_iUnion₂.1 hα
    obtain ⟨μs, ρ₁, ρ₂, hk, hlt, h3⟩ := H α₀ (hFG α₀ h1) α h2.1
    exact ⟨μs, ρ₁, ρ₂, hk, hlt, fun γ hγ hγ' => h3 γ hγ (hγ'.trans (hγ₁F α₀ h1))⟩

end VdW
