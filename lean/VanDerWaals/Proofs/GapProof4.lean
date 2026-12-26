-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.GapProof3

/-!
# A state with two types of domains has no walls

If both types have a positive probability, the bound of the gluing step and the main lower bound show that the density `σ` of
the visible walls is zero.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace VdW

variable {d : ℕ}

/-- The partition into domains, with the constants `c₃` and `C`. -/
structure CutData (φ J : Pt d → ℝ) (r μs ρ₁ ρ₂ c₃ C δ l : ℝ) (D : ℕ) (ω : Measure (Conf d))
    (Z : Conf d → Site d → Fin 3) (σ : ℝ) (B : Set (Conf d)) : Prop where
  part : Partition l Z
  σ0 : 0 ≤ σ
  mB : MeasurableSet B
  zero : ω.real {X | Z X 0 = 0} ≤ σ
  no12 : ∀ k ∈ near d D, ∀ᵐ X ∂ω, ¬ (Z X 0 = 1 ∧ Z X k = 2) ∧ ¬ (Z X 0 = 2 ∧ Z X k = 1)
  cut : ∀ k ∈ near d D, ω.real {X | Z X 0 = 1 ∧ Z X k ≠ 1} ≤ σ ∧ ω.real {X | Z X 0 = 2 ∧ Z X k ≠ 2} ≤ σ
  ent : ∀ K : ℕ, 1 ≤ K → patEntropy ω Z K ≤ (c₃ / 16 * l ^ d + C) * σ * (K : ℝ) ^ d + C * (K : ℝ) ^ (d - 1)
  dens1 : ∫ X in {X | Z X 0 = 1}, (nn l r X 0 - ρ₁) ^ 2 ∂ω ≤
      C * ∫ X, wp φ J μs δ l r D X 0 ∂ω + C * Real.exp (-(c₃ / 32) * l ^ d)
  dens2 : ∫ X in {X | Z X 0 = 2}, (nn l r X 0 - ρ₂) ^ 2 ∂ω ≤
      C * ∫ X, wp φ J μs δ l r D X 0 ∂ω + C * Real.exp (-(c₃ / 32) * l ^ d)
  inB : ∀ᵐ X ∂ω, X ∈ B → Z X 0 = 0 ∧ ∀ k ∈ near d D, Z X k = 0
  pay : c₃ * σ ≤ ∫ X in B, wp φ J μs δ l r D X 0 ∂ω
  surf : (∫ x, J x) * (∫ X in {X | Z X 0 = 1 ∧ ∃ k ∈ near d D, Z X k ≠ 1}, (nn l r X 0 - ρ₁) ^ 2 ∂ω +
      ∫ X in {X | Z X 0 = 2 ∧ ∃ k ∈ near d D, Z X k ≠ 2}, (nn l r X 0 - ρ₂) ^ 2 ∂ω) ≤
      (1 / 4) * ∫ X in B, wp φ J μs δ l r D X 0 ∂ω
  one : σ = 0 → ∀ᵐ X ∂ω, Z X 0 ≠ 0 ∧ ∀ b, Z X b = Z X 0

/-- An inequality for all large cubes of `K^d` blocks gives the inequality per block. -/
lemma limit_blocks (hd : 1 ≤ d) {x a b y₀ y₁ y₂ : ℝ}
    (h : ∀ η > 0, ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → 1 ≤ K → (K : ℝ) ^ d * x ≤
      (a * (K : ℝ) ^ d + b * (K : ℝ) ^ (d - 1)) + (K : ℝ) ^ d * y₀ + (K : ℝ) ^ d * (y₁ + η) + (K : ℝ) ^ d * (y₂ + η)) :
    x ≤ a + y₀ + y₁ + y₂ := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨K₀, hK₀⟩ := h (η / 3) (by positivity)
  set K := max (max K₀ 1) ⌈3 * |b| / η⌉₊ with hK
  have h1 : K₀ ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : 1 ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have h3 : 3 * |b| / η ≤ K := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have h4 := hK₀ K h1 h2
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast h2
  have h5 : 0 < (K : ℝ) ^ (d - 1) := by positivity
  have h6 : (K : ℝ) ^ d = (K : ℝ) ^ (d - 1) * K := by rw [← pow_succ, Nat.sub_add_cancel hd]
  have h7 : b * (K : ℝ) ^ (d - 1) ≤ (K : ℝ) ^ d * (η / 3) := by
    have h8 : b ≤ K * (η / 3) := by
      rw [div_le_iff₀ hη] at h3
      linarith [le_abs_self b]
    rw [h6]
    calc b * (K : ℝ) ^ (d - 1) ≤ (K * (η / 3)) * (K : ℝ) ^ (d - 1) := mul_le_mul_of_nonneg_right h8 h5.le
      _ = _ := by ring
  have h9 : 0 < (K : ℝ) ^ d := by positivity
  refine le_of_mul_le_mul_left ?_ h9
  linarith

section

variable {φ J : Pt d → ℝ} {r t γ l μs μ δ E ρ₁ ρ₂ c₃ C : ℝ} {D : ℕ} {e : Site d → ℝ} {ω : Measure (Conf d)}
  {Z : Conf d → Site d → Fin 3} {σ : ℝ} {B : Set (Conf d)}

/-- The inner parts of the walls: the energy of the blocks with the value `0` is at least the integral of `w'` over `B`. -/
lemma inner_lower (h : BlkData φ J r t γ l μ δ D e E ω) (hr : 0 ≤ r) (hj : JData J δ D)
    (hW : ∀ ρ, freeEnergy φ ρ < ⊤ → 0 ≤ wR φ (∫ x, J x) μs ρ)
    (hc : CutData φ J r μs ρ₁ ρ₂ c₃ C δ l D ω Z σ B) :
    ∫ X in B, wp φ J μs δ l r D X 0 ∂ω - |t - 1| * (∫ x, J x) * nmax d ^ 2 / 4 * ω.real {X | Z X 0 = 0}
      ≤ (∫ X, ind Z 0 0 X * wR φ (∫ x, J x) μs (nn l r X 0) ∂ω)
        + ∑ k ∈ near d D, t * jj J δ k * ((1 / 4) * ∫ X, ind Z 0 0 X * ind Z 0 k X * (nn l r X 0 - nn l r X k) ^ 2 ∂ω) := by
  haveI := h.hω.prob
  have hl1 : 1 ≤ l := by linarith [h.hl]
  have ht := h.ht
  have hα := hj.pos
  have hZm := hc.part.meas
  set α := ∫ x, J x with hαdef
  set q := |t - 1| * α * nmax d ^ 2 / 4 with hq
  have hq0 : 0 ≤ q := by positivity
  have bi : ∀ b, BM (ind Z 0 b) := fun b => BM.ind hZm 0 b
  have bw : BM fun X : Conf d => wp φ J μs δ l r D X 0 := BM_wp hl1 μs
  have bW : BM fun X : Conf d => ind Z 0 0 X * wR φ α μs (nn l r X 0) := (bi 0).mul (BM_nn_comp hl1 0 _)
  have bS : ∀ k ∈ near d D, BM fun X : Conf d => t * jj J δ k * ((1 / 4) *
      (ind Z 0 0 X * ind Z 0 k X * (nn l r X 0 - nn l r X k) ^ 2)) := fun k _ =>
    (BM.const _).mul ((BM.const _).mul (((bi 0).mul (bi k)).mul (((BM_nn hl1 0).sub (BM_nn hl1 k)).pow 2)))
  have key : ∀ᵐ X ∂ω, B.indicator (fun X => wp φ J μs δ l r D X 0) X - q * ind Z 0 0 X ≤
      ind Z 0 0 X * wR φ α μs (nn l r X 0) + ∑ k ∈ near d D, t * jj J δ k * ((1 / 4) *
        (ind Z 0 0 X * ind Z 0 k X * (nn l r X 0 - nn l r X k) ^ 2)) := by
    filter_upwards [hc.inB, h.hfin] with X hX hf
    by_cases hB : X ∈ B
    · obtain ⟨h1, h2⟩ := hX hB
      have h3 : ind Z 0 0 X = 1 := by simp [ind, h1]
      have h4 : ∑ k ∈ near d D, t * jj J δ k * ((1 / 4) * (ind Z 0 0 X * ind Z 0 k X * (nn l r X 0 - nn l r X k) ^ 2))
          = ∑ k ∈ near d D, t * jj J δ k * ((1 / 4) * (nn l r X 0 - nn l r X k) ^ 2) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have h5 : ind Z 0 k X = 1 := by simp [ind, h2 k hk]
        rw [h3, h5]; ring
      rw [indicator_of_mem hB, h4, h3]
      have h6 := wp_le (φ := φ) hj hl1 hr μs ht X
      linarith
    · rw [indicator_of_notMem hB]
      have h1 := ind_nonneg Z 0 0 X
      have h2 : 0 ≤ ind Z 0 0 X * wR φ α μs (nn l r X 0) := mul_nonneg h1 (hW _ hf)
      have h3 : 0 ≤ ∑ k ∈ near d D, t * jj J δ k * ((1 / 4) *
          (ind Z 0 0 X * ind Z 0 k X * (nn l r X 0 - nn l r X k) ^ 2)) :=
        Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg ht.le (hj.nonneg k)) (mul_nonneg (by norm_num)
          (mul_nonneg (mul_nonneg h1 (ind_nonneg Z 0 k X)) (sq_nonneg _)))
      have h4 : 0 ≤ q * ind Z 0 0 X := mul_nonneg hq0 h1
      linarith
  have h1 := integral_mono_ae (((bw.indicator hc.mB).sub ((BM.const q).mul (bi 0))).integrable ω)
    ((bW.add (BM.sum _ bS)).integrable ω) key
  rw [integral_sub ((bw.indicator hc.mB).integrable ω) (((BM.const q).mul (bi 0)).integrable ω),
    integral_add (bW.integrable ω) ((BM.sum _ bS).integrable ω),
    integral_finsetSum _ fun k hk => (bS k hk).integrable ω, integral_indicator hc.mB, integral_const_mul,
    integral_ind hZm 0 0] at h1
  simp only [integral_const_mul] at h1
  exact h1

/-- The energies at the surface of the domains are paid by `B`. -/
lemma surface_upper (h : BlkData φ J r t γ l μ δ D e E ω) (hj : JData J δ D)
    (hc : CutData φ J r μs ρ₁ ρ₂ c₃ C δ l D ω Z σ B) :
    ∑ k ∈ near d D, t * jj J δ k * ((1 / 2) * ∫ X, ind Z 1 0 X * ind Z 0 k X * (nn l r X 0 - ρ₁) ^ 2 ∂ω
        + (1 / 2) * ∫ X, ind Z 2 0 X * ind Z 0 k X * (nn l r X 0 - ρ₂) ^ 2 ∂ω)
      ≤ (1 / 4) * ∫ X in B, wp φ J μs δ l r D X 0 ∂ω := by
  haveI := h.hω.prob
  have hl1 : 1 ≤ l := by linarith [h.hl]
  have hZm := hc.part.meas
  have ht := h.ht
  have ht2 := h.ht2
  -- one type
  have one : ∀ (i : Fin 3) (ρ : ℝ), i ≠ 0 → ∀ k ∈ near d D, ∫ X, ind Z i 0 X * ind Z 0 k X * (nn l r X 0 - ρ) ^ 2 ∂ω
      ≤ ∫ X in {X | Z X 0 = i ∧ ∃ k ∈ near d D, Z X k ≠ i}, (nn l r X 0 - ρ) ^ 2 ∂ω := by
    intro i ρ hi k hk
    have hS : MeasurableSet {X | Z X 0 = i ∧ ∃ k ∈ near d D, Z X k ≠ i} := by
      have e1 : {X | Z X 0 = i ∧ ∃ k ∈ near d D, Z X k ≠ i} =
          {X | Z X 0 = i} ∩ ⋃ k ∈ near d D, {X | Z X k = i}ᶜ := by
        ext X; simp
      rw [e1]
      exact (hZm 0 (measurableSet_singleton i)).inter
        (Finset.measurableSet_biUnion _ fun k _ => (hZm k (measurableSet_singleton i)).compl)
    have bg : BM fun X : Conf d => (nn l r X 0 - ρ) ^ 2 := ((BM_nn hl1 0).sub (BM.const ρ)).pow 2
    rw [← integral_indicator hS]
    refine integral_mono ((((BM.ind hZm i 0).mul (BM.ind hZm 0 k)).mul bg).integrable ω)
      ((bg.indicator hS).integrable ω) fun X => ?_
    by_cases h1 : Z X 0 = i
    · by_cases h2 : Z X k = 0
      · have h3 : X ∈ {X | Z X 0 = i ∧ ∃ k ∈ near d D, Z X k ≠ i} := ⟨h1, k, hk, by rw [h2]; exact hi.symm⟩
        rw [indicator_of_mem h3]
        simp [ind, h1, h2]
      · simp only [ind, if_neg h2, mul_zero, zero_mul]
        exact indicator_nonneg (fun X _ => sq_nonneg _) X
    · simp only [ind, if_neg h1, zero_mul]
      exact indicator_nonneg (fun X _ => sq_nonneg _) X
  set S₁ := ∫ X in {X | Z X 0 = 1 ∧ ∃ k ∈ near d D, Z X k ≠ 1}, (nn l r X 0 - ρ₁) ^ 2 ∂ω
  set S₂ := ∫ X in {X | Z X 0 = 2 ∧ ∃ k ∈ near d D, Z X k ≠ 2}, (nn l r X 0 - ρ₂) ^ 2 ∂ω
  have hS1 : 0 ≤ S₁ := integral_nonneg fun X => sq_nonneg _
  have hS2 : 0 ≤ S₂ := integral_nonneg fun X => sq_nonneg _
  refine le_trans ?_ hc.surf
  calc _ ≤ ∑ k ∈ near d D, jj J δ k * (S₁ + S₂) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have a1 := one 1 ρ₁ (by decide) k hk
        have a2 := one 2 ρ₂ (by decide) k hk
        have a3 : t * ((1 / 2) * ∫ X, ind Z 1 0 X * ind Z 0 k X * (nn l r X 0 - ρ₁) ^ 2 ∂ω
          + (1 / 2) * ∫ X, ind Z 2 0 X * ind Z 0 k X * (nn l r X 0 - ρ₂) ^ 2 ∂ω) ≤ t * ((1 / 2) * S₁ + (1 / 2) * S₂) :=
          mul_le_mul_of_nonneg_left (by linarith) ht.le
        have a4 : t * ((1 / 2) * S₁ + (1 / 2) * S₂) ≤ S₁ + S₂ := by nlinarith
        have a5 := mul_le_mul_of_nonneg_left (a3.trans a4) (hj.nonneg k)
        linarith
    _ = (∫ x, J x) * (S₁ + S₂) := by rw [← Finset.sum_mul, hj.sum]

end

/-- The inequality for `σ` from the main lower bound and the bounds for its terms. -/
lemma final_algebra {b lh sf q θ₀ σ p A₁ a₂ er ld c₃ Cz g x₁ x₂ x₃ : ℝ} (hld : 0 < ld) (hθ : θ₀ ≤ σ)
    (hθ0 : 0 ≤ θ₀)
    (h1 : b - q * θ₀ ≤ lh) (h2 : sf ≤ 1 / 4 * b) (hb : c₃ * σ ≤ b)
    (hp : p ≤ x₁) (hm : A₁ ≤ x₂ * θ₀) (hm2 : a₂ ≤ x₃ * θ₀) (hx : 0 ≤ x₁ + x₂ + x₃ + q + er)
    (hmain : ld * (lh - sf) ≤ ld * (p * θ₀ + A₁ + a₂) + ld * er * θ₀ + (c₃ / 16 * ld + Cz) * σ + ld * (g * σ)) :
    3 / 4 * (c₃ * σ) ≤ (c₃ / 16 + (x₁ + x₂ + x₃ + q + er + Cz / ld + g)) * σ := by
  have h3 : (c₃ / 16 * ld + Cz) * σ = ld * ((c₃ / 16 + Cz / ld) * σ) := by field_simp
  rw [h3] at hmain
  have h4 : ld * (lh - sf) ≤ ld * (p * θ₀ + A₁ + a₂ + er * θ₀ + (c₃ / 16 + Cz / ld) * σ + g * σ) := by linarith
  have h5 := le_of_mul_le_mul_left h4 hld
  have h6 : p * θ₀ ≤ x₁ * θ₀ := mul_le_mul_of_nonneg_right hp hθ0
  have h7 : (x₁ + x₂ + x₃ + q + er) * θ₀ ≤ (x₁ + x₂ + x₃ + q + er) * σ := mul_le_mul_of_nonneg_left hθ hx
  linarith

end VdW
