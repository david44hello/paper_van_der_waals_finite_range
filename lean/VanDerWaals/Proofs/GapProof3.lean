-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.GapProof2

/-!
# The function `w'` and the densities at the two ends of the interval of `μ`
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace VdW

variable {d : ℕ}

/-- The properties of the numbers `j_k` that are used below. -/
structure JData (J : Pt d → ℝ) (δ : ℝ) (D : ℕ) : Prop where
  pos : 0 < ∫ x, J x
  nonneg : ∀ k, 0 ≤ jj J δ k
  sum : ∑ k ∈ near d D, jj J δ k = ∫ x, J x

lemma jData (hd : 1 ≤ d) (hJJ : JJFacts d) {J : Pt d → ℝ} (hJ : IsLongForce J) {δ : ℝ} (hδ : 0 < δ) {D : ℕ}
    (hD : 1 / δ + 1 ≤ D) : JData J δ D := by
  obtain ⟨h1, -, h3⟩ := hJJ hd J hJ δ hδ
  exact ⟨hJ.integral_pos, h1, (h3 D hD).2⟩

section

variable {φ J : Pt d → ℝ} {δ l r : ℝ} {D : ℕ}

/-- The mean of the coarse densities lies between `0` and the largest coarse density. -/
lemma mm_bounds (hj : JData J δ D) (hl : 1 ≤ l) (hr : 0 ≤ r) (X : Conf d) (b : Site d) :
    0 ≤ mm J δ l r D X b ∧ mm J δ l r D X b ≤ nmax d := by
  have hl0 : 0 ≤ l := by linarith
  have h1 : 0 ≤ (∫ x, J x)⁻¹ := (inv_pos.2 hj.pos).le
  constructor
  · exact mul_nonneg h1 (Finset.sum_nonneg fun k _ => mul_nonneg (hj.nonneg k) (nn_nonneg hl0 hr X _))
  · have h2 : ∑ k ∈ near d D, jj J δ k * nn l r X (b + k) ≤ (∫ x, J x) * nmax d := by
      rw [← hj.sum, Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (nn_le hl hr X _) (hj.nonneg k)
    calc mm J δ l r D X b ≤ (∫ x, J x)⁻¹ * ((∫ x, J x) * nmax d) := mul_le_mul_of_nonneg_left h2 h1
      _ = nmax d := by have := hj.pos.ne'; field_simp

lemma sq_sub_le_sq {x y N : ℝ} (hx : 0 ≤ x) (hxN : x ≤ N) (hy : 0 ≤ y) (hyN : y ≤ N) : (x - y) ^ 2 ≤ N ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩) 2

/-- `w'` is at most `W` plus the pair energies with the force `t J`, up to an error of the order `|t - 1|`. -/
lemma wp_le (hj : JData J δ D) (hl : 1 ≤ l) (hr : 0 ≤ r) (μs : ℝ) {t : ℝ} (ht : 0 < t) (X : Conf d) :
    wp φ J μs δ l r D X 0 ≤ wR φ (∫ x, J x) μs (nn l r X 0)
      + ∑ k ∈ near d D, t * jj J δ k * ((1 / 4) * (nn l r X 0 - nn l r X k) ^ 2)
      + |t - 1| * (∫ x, J x) * nmax d ^ 2 / 4 := by
  have hl0 : 0 ≤ l := by linarith
  have h1 := sq_sub_mean_le (near d D) (fun k _ => hj.nonneg k) hj.pos hj.sum (nn l r X 0) (fun k => nn l r X k)
  have h2 : (∫ x, J x)⁻¹ * ∑ k ∈ near d D, jj J δ k * nn l r X k = mm J δ l r D X 0 := by
    simp only [mm, zero_add]
  rw [h2] at h1
  obtain ⟨h3, h4⟩ := mm_bounds hj hl hr X 0
  have h5 := sq_sub_le_sq (nn_nonneg hl0 hr X 0) (nn_le hl hr X 0) h3 h4
  set q := (nn l r X 0 - mm J δ l r D X 0) ^ 2 with hq
  have hq0 : 0 ≤ q := sq_nonneg _
  have h6 : ∑ k ∈ near d D, t * jj J δ k * ((1 / 4) * (nn l r X 0 - nn l r X k) ^ 2)
      = t / 4 * ∑ k ∈ near d D, jj J δ k * (nn l r X 0 - nn l r X k) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have h7 : t / 4 * ((∫ x, J x) * q) ≤ t / 4 * ∑ k ∈ near d D, jj J δ k * (nn l r X 0 - nn l r X k) ^ 2 :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h8 : (1 - t) * ((∫ x, J x) * q) ≤ |t - 1| * ((∫ x, J x) * nmax d ^ 2) := by
    have h9 : 1 - t ≤ |t - 1| := by rw [abs_sub_comm]; exact le_abs_self _
    exact mul_le_mul h9 (mul_le_mul_of_nonneg_left h5 hj.pos.le) (mul_nonneg hj.pos.le hq0) (abs_nonneg _)
  rw [h6]
  have h10 : wp φ J μs δ l r D X 0 = wR φ (∫ x, J x) μs (nn l r X 0) + (∫ x, J x) / 4 * q := rfl
  rw [h10]
  linarith

lemma BM_nn (hl : 1 ≤ l) (b : Site d) : BM fun X : Conf d => nn l r X b := BM_nn_comp hl b id

lemma BM_wp (hl : 1 ≤ l) (μs : ℝ) : BM fun X : Conf d => wp φ J μs δ l r D X 0 := by
  have h1 : BM fun X : Conf d => mm J δ l r D X 0 :=
    (BM.const _).mul (BM.sum _ fun k _ => (BM.const _).mul (BM_nn hl _))
  exact (BM_nn_comp hl 0 _).add ((BM.const _).mul (((BM_nn hl 0).sub h1).pow 2))

lemma wp_nonneg (hj : JData J δ D) {μs : ℝ}
    (hW : ∀ ρ, freeEnergy φ ρ < ⊤ → 0 ≤ wR φ (∫ x, J x) μs ρ) {ω : Measure (Conf d)}
    (hfin : ∀ᵐ X ∂ω, freeEnergy φ (nn l r X 0) < ⊤) : ∀ᵐ X ∂ω, 0 ≤ wp φ J μs δ l r D X 0 := by
  filter_upwards [hfin] with X hX
  have h1 := hj.pos
  exact add_nonneg (hW _ hX) (by positivity)

end

/-- In an equilibrium state near the kink the mean value of `w'` is small, and the mean of the coarse density satisfies an
inequality at each of the two ends of the interval of `μ`. -/
theorem means_small {φ J : Pt d → ℝ} {r t γ l μs μ δ E ε' C ρ₁ ρ₂ : ℝ} {D : ℕ} {e : Site d → ℝ} {ω : Measure (Conf d)}
    (h : BlkData φ J r t γ l μ δ D e E ω) (hr : 0 ≤ r) (hj : JData J δ D)
    (hW : ∀ ρ, freeEnergy φ ρ < ⊤ → 0 ≤ wR φ (∫ x, J x) μs ρ) (h0 : 0 ≤ ρ₁) (h12 : ρ₁ < ρ₂)
    (hp1 : pvdW φ (∫ x, J x) μs + (μ - μs) * ρ₁ - ε' ≤ pressure (pot φ (fun x => t * J x) γ) μ)
    (hp2 : pvdW φ (∫ x, J x) μs + (μ - μs) * ρ₂ - ε' ≤ pressure (pot φ (fun x => t * J x) γ) μ)
    (hone : ∫ X, wR φ (∫ x, J x) μs (nn l r X 0) ∂ω
        + ∑ k ∈ near d D, t * jj J δ k * ((1 / 4) * ∫ X, (nn l r X 0 - nn l r X k) ^ 2 ∂ω)
      ≤ pvdW φ (∫ x, J x) μs - pressure (pot φ (fun x => t * J x) γ) μ + (μ - μs) * ∫ X, nn l r X 0 ∂ω
        + (t - 1) * (∫ x, J x) / 2 * ∫ X, nn l r X 0 ^ 2 ∂ω + E + C * ((1 + Real.log l) / l)) :
    (∫ X, wp φ J μs δ l r D X 0 ∂ω ≤ |μ - μs| * (ρ₂ + nmax d)
      + (ε' + |t - 1| * (∫ x, J x) * nmax d ^ 2 + E + C * ((1 + Real.log l) / l))) ∧
    0 ≤ (μ - μs) * (∫ X, nn l r X 0 ∂ω - ρ₁)
      + (ε' + |t - 1| * (∫ x, J x) * nmax d ^ 2 + E + C * ((1 + Real.log l) / l)) ∧
    0 ≤ (μ - μs) * (∫ X, nn l r X 0 ∂ω - ρ₂)
      + (ε' + |t - 1| * (∫ x, J x) * nmax d ^ 2 + E + C * ((1 + Real.log l) / l)) := by
  haveI := h.hω.prob
  have hl1 : 1 ≤ l := by linarith [h.hl]
  have hl0 : 0 ≤ l := by linarith
  have ht := h.ht
  have hα := hj.pos
  set α := ∫ x, J x with hαdef
  set er := C * ((1 + Real.log l) / l)
  have bn := fun b => BM_nn (r := r) hl1 (b : Site d)
  have bW : BM fun X : Conf d => wR φ α μs (nn l r X 0) := BM_nn_comp hl1 0 _
  have bs : ∀ k : Site d, BM fun X : Conf d => (nn l r X 0 - nn l r X k) ^ 2 := fun k => ((bn 0).sub (bn k)).pow 2
  -- mean values
  have hm0 : 0 ≤ ∫ X, nn l r X 0 ∂ω := integral_nonneg fun X => nn_nonneg hl0 hr X 0
  have hmN : ∫ X, nn l r X 0 ∂ω ≤ nmax d := by
    have := integral_mono ((bn 0).integrable ω) ((BM.const (nmax d)).integrable ω) fun X => nn_le hl1 hr X 0
    simpa using this
  have hs0 : 0 ≤ ∫ X, nn l r X 0 ^ 2 ∂ω := integral_nonneg fun X => sq_nonneg _
  have hsN : ∫ X, nn l r X 0 ^ 2 ∂ω ≤ nmax d ^ 2 := by
    have := integral_mono (((bn 0).pow 2).integrable ω) ((BM.const (nmax d ^ 2)).integrable ω)
      fun X => pow_le_pow_left₀ (nn_nonneg hl0 hr X 0) (nn_le hl1 hr X 0) 2
    simpa using this
  have hW0 : 0 ≤ ∫ X, wR φ α μs (nn l r X 0) ∂ω := integral_nonneg_of_ae (h.hfin.mono fun X hX => hW _ hX)
  have hS0 : 0 ≤ ∑ k ∈ near d D, t * jj J δ k * ((1 / 4) * ∫ X, (nn l r X 0 - nn l r X k) ^ 2 ∂ω) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg ht.le (hj.nonneg k))
      (mul_nonneg (by norm_num) (integral_nonneg fun X => sq_nonneg _))
  have ht1 : (t - 1) * α / 2 * ∫ X, nn l r X 0 ^ 2 ∂ω ≤ |t - 1| * α * nmax d ^ 2 / 2 := by
    have h1 : (t - 1) * (α * ∫ X, nn l r X 0 ^ 2 ∂ω) ≤ |t - 1| * (α * nmax d ^ 2) :=
      mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_left hsN hα.le) (mul_nonneg hα.le hs0) (abs_nonneg _)
    linarith
  have hT : 0 ≤ |t - 1| * α * nmax d ^ 2 := by positivity
  refine ⟨?_, by linarith, by linarith⟩
  -- the mean value of `w'`
  have h1 : ∫ X, wp φ J μs δ l r D X 0 ∂ω ≤ ∫ X, wR φ α μs (nn l r X 0) ∂ω
      + ∑ k ∈ near d D, t * jj J δ k * ((1 / 4) * ∫ X, (nn l r X 0 - nn l r X k) ^ 2 ∂ω) + |t - 1| * α * nmax d ^ 2 / 4 := by
    have bS : ∀ k ∈ near d D, BM fun X : Conf d => t * jj J δ k * ((1 / 4) * (nn l r X 0 - nn l r X k) ^ 2) :=
      fun k _ => (BM.const _).mul ((BM.const _).mul (bs k))
    have h2 := integral_mono ((BM_wp (φ := φ) (J := J) (δ := δ) (D := D) (r := r) hl1 μs).integrable ω)
      (((bW.add (BM.sum _ bS)).add (BM.const (|t - 1| * α * nmax d ^ 2 / 4))).integrable ω)
      fun X => wp_le (φ := φ) hj hl1 hr μs ht X
    refine h2.trans (le_of_eq ?_)
    rw [integral_add ((bW.add (BM.sum _ bS)).integrable ω) ((BM.const _).integrable ω),
      integral_add (bW.integrable ω) ((BM.sum _ bS).integrable ω),
      integral_finsetSum _ fun k hk => (bS k hk).integrable ω]
    simp only [integral_const_mul]
    simp
  have h3 : (μ - μs) * (∫ X, nn l r X 0 ∂ω - ρ₂) ≤ |μ - μs| * (ρ₂ + nmax d) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) <;> linarith
  linarith

end VdW
