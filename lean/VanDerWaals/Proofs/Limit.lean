-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Superadditive functions of a cube have a limit per volume
-/

@[expose] public section

open Filter Topology Set
open scoped ENNReal NNReal

namespace VdW

/-- If `n^d` copies of the cube with side `L`, with corridors of width `R`, fit into the cube with side `n (L+R)`, then
`g(L) / L^d` converges to `sup_L g(L) / (L+R)^d`. -/
theorem tendsto_div_pow_of_superadd {d : ℕ} {R : ℝ} (hR : 0 ≤ R) {g : ℝ → ℝ≥0∞}
    (hmono : ∀ L L' : ℝ, 0 < L → L ≤ L' → g L ≤ g L')
    (hsup : ∀ (L : ℝ) (n : ℕ), 0 < L → (n : ℝ≥0∞) ^ d * g L ≤ g (n * (L + R))) :
    Tendsto (fun L : ℝ => g L / ENNReal.ofReal (L ^ d)) atTop
      (𝓝 (⨆ (L : ℝ) (_ : 0 < L), g L / ENNReal.ofReal ((L + R) ^ d))) := by
  set S := ⨆ (L : ℝ) (_ : 0 < L), g L / ENNReal.ofReal ((L + R) ^ d) with hS
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · refine iSup₂_le fun L hL => ?_
    have hLR : 0 < L + R := by linarith
    -- the ratio of the volumes converges
    have h1 : Tendsto (fun M : ℝ => ((⌊M / (L + R)⌋₊ : ℝ) / M) ^ d) atTop (𝓝 ((1 / (L + R)) ^ d)) := by
      refine Tendsto.pow ?_ d
      have h2 := (tendsto_nat_floor_div_atTop (R := ℝ)).comp (tendsto_id.atTop_div_const hLR)
      have h3 := h2.mul_const (1 / (L + R))
      rw [one_mul] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with M hM
      simp only [Function.comp, id]
      field_simp
    have h4 : Tendsto (fun M : ℝ => ENNReal.ofReal (((⌊M / (L + R)⌋₊ : ℝ) / M) ^ d) * g L) atTop
        (𝓝 (ENNReal.ofReal ((1 / (L + R)) ^ d) * g L)) := by
      refine ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (Or.inl ?_)
      have : (0:ℝ) < (1 / (L + R)) ^ d := by positivity
      simpa using this
    have h5 : g L / ENNReal.ofReal ((L + R) ^ d) = ENNReal.ofReal ((1 / (L + R)) ^ d) * g L := by
      rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos (by positivity)]
      congr 2; rw [one_div, inv_pow]
    rw [h5, ← h4.liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [eventually_ge_atTop (L + R)] with M hM
    have hM0 : 0 < M := lt_of_lt_of_le hLR hM
    have hn : (⌊M / (L + R)⌋₊ : ℝ) * (L + R) ≤ M := by
      have := Nat.floor_le (div_nonneg hM0.le hLR.le)
      rwa [le_div_iff₀ hLR] at this
    have hn1 : 1 ≤ ⌊M / (L + R)⌋₊ := by
      rw [Nat.one_le_floor_iff, le_div_iff₀ hLR, one_mul]; exact hM
    have h6 := (hsup L ⌊M / (L + R)⌋₊ hL).trans (hmono _ M (by positivity) hn)
    rw [div_pow, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast]
    calc (⌊M / (L + R)⌋₊ : ℝ≥0∞) ^ d / ENNReal.ofReal (M ^ d) * g L
        = ((⌊M / (L + R)⌋₊ : ℝ≥0∞) ^ d * g L) / ENNReal.ofReal (M ^ d) := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_assoc]
      _ ≤ g M / ENNReal.ofReal (M ^ d) := by gcongr
  · rcases eq_or_ne S ∞ with h | h
    · rw [h]; exact le_top
    have h1 : Tendsto (fun L : ℝ => ((L + R) / L) ^ d) atTop (𝓝 1) := by
      have h2 : Tendsto (fun L : ℝ => 1 + R / L) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
      have h3 := h2.pow d
      rw [add_zero, one_pow] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with L hL
      congr 1; field_simp
    have h4 : Tendsto (fun L : ℝ => S * ENNReal.ofReal (((L + R) / L) ^ d)) atTop (𝓝 (S * 1)) := by
      refine ENNReal.Tendsto.const_mul ?_ (Or.inr h)
      have := ENNReal.tendsto_ofReal h1
      rwa [ENNReal.ofReal_one] at this
    rw [mul_one] at h4
    rw [← h4.limsup_eq]
    refine limsup_le_limsup ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    have hLR : 0 < L + R := by linarith
    have h5 : g L / ENNReal.ofReal ((L + R) ^ d) ≤ S := le_iSup₂ (f := fun (L : ℝ) (_ : 0 < L) =>
      g L / ENNReal.ofReal ((L + R) ^ d)) L hL
    calc g L / ENNReal.ofReal (L ^ d)
        = g L / ENNReal.ofReal ((L + R) ^ d) * ENNReal.ofReal (((L + R) / L) ^ d) := by
          rw [div_pow, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.div_eq_inv_mul,
            ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
          have h6 : ENNReal.ofReal ((L + R) ^ d) ≠ 0 := by
            have : 0 < (L + R) ^ d := by positivity
            simpa using this
          calc (ENNReal.ofReal (L ^ d))⁻¹ * g L
              = ((ENNReal.ofReal ((L + R) ^ d))⁻¹ * ENNReal.ofReal ((L + R) ^ d)) *
                  ((ENNReal.ofReal (L ^ d))⁻¹ * g L) := by
                rw [ENNReal.inv_mul_cancel h6 ENNReal.ofReal_ne_top, one_mul]
            _ = _ := by ring
      _ ≤ S * ENNReal.ofReal (((L + R) / L) ^ d) := by gcongr

end VdW
