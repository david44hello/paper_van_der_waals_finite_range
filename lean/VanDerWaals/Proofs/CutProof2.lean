-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Scalar inequalities for the cut partition
-/

@[expose] public section

open Filter Topology

namespace VdW

/-- If the mean `m` is near `ρ`, then `w` controls the square of the distance of `n` from `ρ`. -/
lemma good_bound {c α Δ n m ρ ρ' w : ℝ} (hc : 0 < c) (hα : 0 < α) (hΔ : 0 < Δ) (hρ : Δ ≤ |ρ - ρ'|)
    (hm : |m - ρ| ≤ Δ / 8) (hw : c * min ((n - ρ) ^ 2) ((n - ρ') ^ 2) + α / 4 * (n - m) ^ 2 ≤ w) :
    (n - ρ) ^ 2 ≤ (1 / c + 8 / α) * w := by
  have h0 : 0 ≤ min ((n - ρ) ^ 2) ((n - ρ') ^ 2) := le_min (sq_nonneg _) (sq_nonneg _)
  have hw0 : 0 ≤ w := le_trans (by positivity) hw
  have h1 : 0 ≤ 1 / c * w := by positivity
  have h2 : 0 ≤ 8 / α * w := by positivity
  rw [add_mul]
  rcases le_total |n - ρ| |n - ρ'| with h | h
  · rw [min_eq_left (sq_le_sq.2 h)] at hw
    have h3 : c * (n - ρ) ^ 2 ≤ w := le_trans (le_add_of_nonneg_right (by positivity)) hw
    have h4 : (n - ρ) ^ 2 ≤ 1 / c * w := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc]; linarith
    linarith
  · have h3 : |ρ - ρ'| ≤ |n - ρ| + |n - ρ'| := by
      have := abs_sub_le ρ n ρ'
      rwa [abs_sub_comm ρ n] at this
    have h4 : |n - ρ| ≤ |n - m| + |m - ρ| := abs_sub_le _ _ _
    have h5 : 3 / 4 * |n - ρ| ≤ |n - m| := by linarith
    have h6 : (3 / 4 * |n - ρ|) ^ 2 ≤ |n - m| ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
    rw [mul_pow, sq_abs, sq_abs] at h6
    have h7 : α / 4 * (n - m) ^ 2 ≤ w := le_trans (le_add_of_nonneg_left (by positivity)) hw
    have h8 : α / 8 * (n - ρ) ^ 2 ≤ w := by nlinarith [sq_nonneg (n - ρ)]
    have h9 : (n - ρ) ^ 2 ≤ 8 / α * w := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hα]; linarith
    linarith

/-- If the mean near the block is far from both densities, then `w` is not small. -/
lemma bad_bound {c α Δ n m m' ρ₁ ρ₂ w : ℝ} (hc : 0 < c) (hα : 0 < α) (hΔ : 0 < Δ) (h1 : Δ / 8 < |m' - ρ₁|)
    (h2 : Δ / 8 < |m' - ρ₂|) (hm : |m' - m| ≤ Δ / 32)
    (hw : c * min ((n - ρ₁) ^ 2) ((n - ρ₂) ^ 2) + α / 4 * (n - m) ^ 2 ≤ w) :
    min c (α / 4) * (Δ / 32) ^ 2 ≤ w := by
  have h0 : 0 ≤ min ((n - ρ₁) ^ 2) ((n - ρ₂) ^ 2) := le_min (sq_nonneg _) (sq_nonneg _)
  rcases le_total (Δ / 32) |n - m| with h | h
  · have h3 : (Δ / 32) ^ 2 ≤ (n - m) ^ 2 := by
      rw [← sq_abs (n - m)]; exact pow_le_pow_left₀ (by positivity) h 2
    calc min c (α / 4) * (Δ / 32) ^ 2 ≤ α / 4 * (n - m) ^ 2 :=
          mul_le_mul (min_le_right _ _) h3 (by positivity) (by positivity)
      _ ≤ w := le_trans (le_add_of_nonneg_left (by positivity)) hw
  · have key : ∀ ρ, Δ / 8 < |m' - ρ| → (Δ / 32) ^ 2 ≤ (n - ρ) ^ 2 := by
      intro ρ hρ
      rw [← sq_abs (n - ρ)]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have e1 := abs_sub_le m' m ρ
      have e2 := abs_sub_le m n ρ
      rw [abs_sub_comm m n] at e2
      linarith
    calc min c (α / 4) * (Δ / 32) ^ 2 ≤ c * min ((n - ρ₁) ^ 2) ((n - ρ₂) ^ 2) :=
          mul_le_mul (min_le_left _ _) (le_min (key _ h1) (key _ h2)) (by positivity) hc.le
      _ ≤ w := le_trans (le_add_of_nonneg_right (by positivity)) hw

/-- The choice of the cut: the numbers `a i` cannot decrease fast in all steps, since exponential growth beats the factor `c₃`. -/
lemma exists_cut {a u : ℕ → ℝ} {α C₂ C' c₃ σ : ℝ} {k : ℕ} (hk : 1 ≤ k) (hα : 0 < α) (hC₂ : 0 < C₂)
    (hσ : 0 ≤ σ) (ha0 : a 0 ≤ C' * σ) (ha : ∀ i, 0 ≤ a i) (hanti : ∀ i, a (i + 1) ≤ a i)
    (hau : ∀ i, a i ≤ C₂ * u i) (hu : ∀ i ≤ 2 * k, c₃ * σ ≤ u i)
    (hbig : C' + C₂ * c₃ < (1 + 1 / (8 * α * C₂)) ^ k * (C₂ * c₃)) :
    ∃ j, 1 ≤ j ∧ j + 1 ≤ 2 * k ∧ α * (a (j - 1) - a j) ≤ 1 / 4 * u (j + 1) := by
  by_contra hcon
  push Not at hcon
  have hu0 : ∀ i, 0 ≤ u i := fun i => by
    have := (ha i).trans (hau i)
    exact nonneg_of_mul_nonneg_right this hC₂
  rcases hσ.eq_or_lt with h0 | hσ
  · have h1 := hcon 1 le_rfl (by omega)
    rw [← h0, mul_zero] at ha0
    have h2 := ha 1
    have h3 := hu0 (1 + 1)
    have h4 : a (1 - 1) = a 0 := rfl
    rw [h4] at h1
    nlinarith
  have hlam : 0 < 1 / (8 * α * C₂) := by positivity
  have step : ∀ i, 2 * i + 2 ≤ 2 * k →
      (1 + 1 / (8 * α * C₂)) * (a (2 * i + 2) + C₂ * c₃ * σ) ≤ a (2 * i) + C₂ * c₃ * σ := by
    intro i hi
    have h1 := hcon (2 * i + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at h1
    have h2 := hu (2 * i + 2) hi
    have h3 := hau (2 * i + 2)
    have h4 := hanti (2 * i + 1)
    have h5 : a (2 * i + 2) + C₂ * c₃ * σ ≤ 2 * C₂ * u (2 * i + 2) := by nlinarith
    have h6 : 1 / (8 * α * C₂) * (a (2 * i + 2) + C₂ * c₃ * σ) ≤ a (2 * i) - a (2 * i + 1) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      have h7 : 1 / 4 * u (2 * i + 2) ≤ α * (a (2 * i) - a (2 * i + 1)) := h1.le
      nlinarith
    have h8 : a (2 * i + 2) ≤ a (2 * i + 1) := h4
    linarith
  have key : ∀ i ≤ k, (1 + 1 / (8 * α * C₂)) ^ i * (a (2 * i) + C₂ * c₃ * σ) ≤ a 0 + C₂ * c₃ * σ := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      refine le_trans ?_ (ih (by omega))
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (step i (by omega)) (by positivity)
  have h1 := key k le_rfl
  have h2 : (1 + 1 / (8 * α * C₂)) ^ k * (C₂ * c₃ * σ) ≤
      (1 + 1 / (8 * α * C₂)) ^ k * (a (2 * k) + C₂ * c₃ * σ) :=
    mul_le_mul_of_nonneg_left (by linarith [ha (2 * k)]) (by positivity)
  nlinarith

/-- Exponential growth beats polynomial growth. -/
lemma exists_growth (d : ℕ) {e s q : ℝ} (C' : ℝ) (he : 0 < e) (hs : 0 < s) (hq : 1 < q) :
    ∃ k : ℕ, 1 ≤ k ∧ C' + e * (s / (4 * k + 7)) ^ d < q ^ k * (e * (s / (4 * k + 7)) ^ d) := by
  have hη : 0 < e * s ^ d / (2 * (|C'| + 1) * 11 ^ d) := by positivity
  have h1 := (tendsto_pow_const_div_const_pow_of_one_lt d hq).eventually (gt_mem_nhds hη)
  have h2 := (tendsto_pow_atTop_atTop_of_one_lt hq).eventually_ge_atTop 2
  obtain ⟨k, ⟨h3, h4⟩, h5⟩ := ((h1.and h2).and (eventually_ge_atTop 1)).exists
  refine ⟨k, h5, ?_⟩
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h5
  have hq0 : 0 < q ^ k := by positivity
  have hp : (0 : ℝ) < (4 * k + 7) ^ d := by positivity
  rw [div_lt_iff₀ hq0, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at h3
  have h6 : ((4 : ℝ) * k + 7) ^ d ≤ 11 ^ d * (k : ℝ) ^ d := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have h7 : C' * (4 * k + 7) ^ d ≤ (|C'| + 1) * (11 ^ d * (k : ℝ) ^ d) :=
    mul_le_mul (by linarith [le_abs_self C']) h6 hp.le (by positivity)
  have h8 : 0 < e * s ^ d := by positivity
  have h9 : C' * (4 * k + 7) ^ d + e * s ^ d < q ^ k * (e * s ^ d) := by nlinarith
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, ← sub_pos]
  have h10 : q ^ k * (e * s ^ d) / (4 * k + 7) ^ d - (C' + e * s ^ d / (4 * k + 7) ^ d) =
      (q ^ k * (e * s ^ d) - (C' * (4 * k + 7) ^ d + e * s ^ d)) / (4 * k + 7) ^ d := by
    field_simp
  rw [h10]
  exact div_pos (by linarith) hp

end VdW
