-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.CutProof1
public import VanDerWaals.Proofs.CutProof2

/-!
# The cut partition for a stationary random field of densities
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace VdW

variable {d : ℕ}

/-- The block `b` is good of the type `i`: the mean `m b` is near `ρ₁` (for `i = 1`) or near `ρ₂`. -/
def gd (ρ₁ ρ₂ : ℝ) (m : Site d → ℝ) (i : ℕ) (b : Site d) : Prop :=
  |m b - (if i = 1 then ρ₁ else ρ₂)| ≤ (ρ₂ - ρ₁) / 8

lemma gd_one {ρ₁ ρ₂ : ℝ} {m : Site d → ℝ} {b : Site d} : gd ρ₁ ρ₂ m 1 b ↔ |m b - ρ₁| ≤ (ρ₂ - ρ₁) / 8 := by
  simp [gd]

lemma gd_two {ρ₁ ρ₂ : ℝ} {m : Site d → ℝ} {b : Site d} : gd ρ₁ ρ₂ m 2 b ↔ |m b - ρ₂| ≤ (ρ₂ - ρ₁) / 8 := by
  simp [gd]

/-- Blocks with nearly the same mean are not good of different types. -/
lemma gd_excl {ρ₁ ρ₂ : ℝ} (h : ρ₁ < ρ₂) {m : Site d → ℝ} {b b' : Site d} (hm : |m b - m b'| ≤ (ρ₂ - ρ₁) / 32) :
    ¬ (gd ρ₁ ρ₂ m 1 b ∧ gd ρ₁ ρ₂ m 2 b') := by
  rintro ⟨h1, h2⟩
  rw [gd_one, abs_le] at h1
  rw [gd_two, abs_le] at h2
  rw [abs_le] at hm
  linarith [h1.1, h1.2, h2.1, h2.2, hm.1, hm.2]

section Field

variable {Ω : Type} [MeasurableSpace Ω]

lemma measurableSet_gd {ρ₁ ρ₂ : ℝ} {m : Ω → Site d → ℝ} (hm : ∀ b, Measurable fun X => m X b) (i : ℕ) (b : Site d) :
    MeasurableSet {X | gd ρ₁ ρ₂ (m X) i b} :=
  measurableSet_le (((hm b).sub measurable_const).abs) measurable_const

lemma measurable_lab {g : Ω → ℕ → Site d → Prop} (hg : ∀ i b, MeasurableSet {X | g X i b}) (R : ℕ) (b : Site d) :
    Measurable fun X => lab R (g X) b := by
  have h : ∀ i, MeasurableSet {X | ∀ k ∈ near d R, g X i (b + k)} := by
    intro i
    have : {X | ∀ k ∈ near d R, g X i (b + k)} = ⋂ k ∈ near d R, {X | g X i (b + k)} := by ext; simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun k _ => hg i _
  unfold lab
  exact Measurable.ite (h 1) measurable_const (Measurable.ite (h 2) measurable_const measurable_const)

lemma lab_shift {g g' : ℕ → Site d → Prop} {a : Site d} (h : ∀ i b, g' i b ↔ g i (a + b)) (R : ℕ) (b : Site d) :
    lab R g' b = lab R g (a + b) := by
  classical
  unfold lab
  exact if_congr (by simp only [h, add_assoc]) rfl (if_congr (by simp only [h, add_assoc]) rfl rfl)

lemma measurable_cutZ {Γ : Ω → Set (Site d)} {τ : Ω → Site d → ℕ} (hΓ : ∀ b, MeasurableSet {X | b ∈ Γ X})
    (hτ : ∀ b, Measurable fun X => τ X b) (n : ℕ) (b : Site d) : Measurable fun X => cutZ n (Γ X) (τ X) b := by
  have h : ∀ i, MeasurableSet {X | ∃ k ∈ near d n, b + k ∉ Γ X ∧ τ X (b + k) = i} := by
    intro i
    have : {X | ∃ k ∈ near d n, b + k ∉ Γ X ∧ τ X (b + k) = i} =
        ⋃ k ∈ near d n, ({X | b + k ∈ Γ X}ᶜ ∩ (fun X => τ X (b + k)) ⁻¹' {i}) := by
      ext X
      simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_compl_iff, mem_preimage, mem_singleton_iff, exists_prop]
    rw [this]
    exact Finset.measurableSet_biUnion _ fun k _ => (hΓ _).compl.inter (hτ _ (measurableSet_singleton i))
  unfold cutZ
  exact Measurable.ite (h 1) measurable_const (Measurable.ite (h 2) measurable_const measurable_const)

lemma cutZ_shift {Γ Γ' : Set (Site d)} {τ τ' : Site d → ℕ} {a : Site d} (hΓ : ∀ b, b ∈ Γ' ↔ a + b ∈ Γ)
    (hτ : ∀ b, τ' b = τ (a + b)) (n : ℕ) (b : Site d) : cutZ n Γ' τ' b = cutZ n Γ τ (a + b) := by
  classical
  unfold cutZ
  exact if_congr (by simp only [hΓ, hτ, add_assoc]) rfl (if_congr (by simp only [hΓ, hτ, add_assoc]) rfl rfl)

/-- The event that all blocks at distance at most `n` from the block `0` lie in `Γ`. -/
def inside (Γ : Ω → Set (Site d)) (n : ℕ) : Set Ω := {X | ∀ c : Site d, (∀ i, |c i| ≤ n) → c ∈ Γ X}

lemma measurableSet_inside {Γ : Ω → Set (Site d)} (hΓ : ∀ b, MeasurableSet {X | b ∈ Γ X}) (n : ℕ) :
    MeasurableSet (inside Γ n) := by
  have : inside Γ n = ⋂ c ∈ near d n, {X | c ∈ Γ X} := by ext; simp [inside, mem_near]
  rw [this]
  exact Finset.measurableSet_biInter _ fun k _ => hΓ _

lemma inside_anti (Γ : Ω → Set (Site d)) {n n' : ℕ} (h : n ≤ n') : inside Γ n' ⊆ inside Γ n :=
  fun _ hX c hc => hX c fun i => (hc i).trans (by exact_mod_cast h)

lemma inside_zero (Γ : Ω → Set (Site d)) : inside Γ 0 = {X | 0 ∈ Γ X} := by
  ext X
  refine ⟨fun h => h 0 fun i => by simp, fun h c hc => ?_⟩
  have : c = 0 := funext fun i => by simpa using hc i
  rwa [this]

lemma card_near_cut (n : ℕ) : (near d n).card = (2 * n + 1) ^ d := by
  rw [near, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1
  omega

variable {P : Measure Ω} {T : Site d → Ω → Ω}

/-- An almost sure inclusion of events. -/
lemma real_mono_ae [IsFiniteMeasure P] {A B : Set Ω} (h : ∀ᵐ X ∂P, X ∈ A → X ∈ B) : P.real A ≤ P.real B :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

/-- The mean value is invariant. -/
lemma Stationary.integral_comp (hS : Stationary P T) {G : Ω → ℝ} (hG : Measurable G) (a : Site d) :
    ∫ X, G (T a X) ∂P = ∫ X, G X ∂P := by
  conv_rhs => rw [← (hS.mp a).map_eq]
  exact (integral_map (hS.mp a).measurable.aemeasurable hG.aestronglyMeasurable).symm

/-- Almost sure properties of the block `0` hold for all blocks. -/
lemma Stationary.ae_all (hS : Stationary P T) {p : Ω → Prop} (h : ∀ᵐ X ∂P, p X) :
    ∀ᵐ X ∂P, ∀ a, p (T a X) :=
  ae_all_iff.2 fun a => (hS.mp a).quasiMeasurePreserving.ae h

/-- Mass transport: each block of `Γ` receives mass from the blocks near a bad block that lie deep inside of `Γ`. -/
lemma mass_transport (hS : Stationary P T) {Γ : Ω → Set (Site d)} (hΓm : ∀ b, MeasurableSet {X | b ∈ Γ X})
    (hΓT : ∀ a X b, b ∈ Γ (T a X) ↔ a + b ∈ Γ X) {w : Ω → Site d → ℝ} (hwm : Measurable fun X => w X 0)
    (hwT : ∀ a X b, w (T a X) b = w X (a + b)) {Cw : ℝ} (hwb : ∀ X, |w X 0| ≤ Cw)
    (hw0 : ∀ᵐ X ∂P, ∀ b, 0 ≤ w X b) {R s q n : ℕ} {c' : ℝ} (hqs : q + s ≤ R) (hn : R + s ≤ n)
    (h : ∀ᵐ X ∂P, 0 ∈ Γ X → ∃ c : Site d, (∀ i, |c i| ≤ R) ∧ (∀ y, (∀ i, |y i - c i| ≤ R) → y ∈ Γ X) ∧
      ∀ y, (∀ i, |y i - c i| ≤ s) → c' ≤ w X y) :
    P.real {X | 0 ∈ Γ X} * ((2 * s + 1) ^ d * c') ≤ (2 * n + 1) ^ d * ∫ X in inside Γ q, w X 0 ∂P := by
  haveI := hS.prob
  have hI := measurableSet_inside hΓm q
  set G : Ω → ℝ := (inside Γ q).indicator fun X => w X 0 with hG
  have hGm : Measurable G := hwm.indicator hI
  have hGb : ∀ X, ‖G X‖ ≤ Cw := fun X =>
    (norm_indicator_le_norm_self _ _).trans (by rw [Real.norm_eq_abs]; exact hwb X)
  have hGi : ∀ b, Integrable (fun X => G (T b X)) P := fun b =>
    Integrable.of_bound (hGm.comp (hS.mp b).measurable).aestronglyMeasurable Cw
      (Eventually.of_forall fun X => hGb _)
  have hpt : ∀ᵐ X ∂P, ({X | 0 ∈ Γ X}.indicator (fun _ => ((2 * s + 1) ^ d * c' : ℝ))) X ≤
      ∑ b ∈ near d n, G (T b X) := by
    filter_upwards [hw0, h] with X hX0 hX
    have hG0 : ∀ b, 0 ≤ G (T b X) := fun b => by
      rw [hG]
      refine indicator_apply_nonneg fun _ => ?_
      rw [hwT]
      exact hX0 _
    by_cases h0 : (0 : Site d) ∈ Γ X
    · rw [indicator_of_mem (show X ∈ {X | 0 ∈ Γ X} from h0)]
      obtain ⟨c, hc, hcΓ, hcw⟩ := hX h0
      have hsub : (near d s).map (addLeftEmbedding c) ⊆ near d n := by
        intro y hy
        obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hy
        rw [mem_near] at hk ⊢
        intro i
        have h1 := abs_le.1 (hc i)
        have h2 := abs_le.1 (hk i)
        rw [addLeftEmbedding_apply, Pi.add_apply, abs_le]
        omega
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => hG0 b)
      have h3 : ∀ b ∈ (near d s).map (addLeftEmbedding c), c' ≤ G (T b X) := by
        intro b hb
        obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hb
        rw [mem_near] at hk
        rw [addLeftEmbedding_apply]
        have hin : T (c + k) X ∈ inside Γ q := by
          intro y hy
          rw [hΓT]
          refine hcΓ _ fun i => ?_
          have h1 := abs_le.1 (hy i)
          have h2 := abs_le.1 (hk i)
          rw [Pi.add_apply, Pi.add_apply, abs_le]
          omega
        rw [hG, indicator_of_mem hin, hwT, add_zero]
        exact hcw _ fun i => by simpa using hk i
      have h4 := Finset.card_nsmul_le_sum _ _ _ h3
      rw [Finset.card_map, card_near_cut, nsmul_eq_mul] at h4
      exact_mod_cast h4
    · rw [indicator_of_notMem (show X ∉ {X | 0 ∈ Γ X} from h0)]
      exact Finset.sum_nonneg fun b _ => hG0 b
  have h1 := integral_mono_ae ((integrable_const _).indicator (hΓm 0))
    (integrable_finsetSum _ fun b _ => hGi b) hpt
  rw [integral_indicator_const _ (hΓm 0), smul_eq_mul, integral_finsetSum _ fun b _ => hGi b] at h1
  simp only [hS.integral_comp hGm] at h1
  rw [Finset.sum_const, card_near_cut, nsmul_eq_mul, hG, integral_indicator hI] at h1
  exact_mod_cast h1

end Field

end VdW
