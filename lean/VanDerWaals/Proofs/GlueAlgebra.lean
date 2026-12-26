-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# The algebra of the gluing step
-/

@[expose] public section

namespace VdW.Glue

/-- The limit of the mean energy of a pair of blocks, multiplied by `θ`. Here `a` is the mean energy for the same copy, `x` and `y` are
the mean densities of a block that is covered without the other one, `N` is the mean density of a covered block, and `j` is `l^d j_k`. -/
lemma pair_algebra {θ s a R j ρ x y N E w v : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hs : 0 ≤ s) (hj : 0 ≤ j) (hw : 0 ≤ w) (hE : 0 ≤ E)
    (ha : a = R - j * ((ρ * (N - x) - ρ ^ 2 / 2 * (θ - s)) + (ρ * (N - y) - ρ ^ 2 / 2 * (θ - s))))
    (hx : |x - ρ * s| ≤ w * s) (hy : |y - ρ * s| ≤ w * s) (hN : |N - ρ * θ| ≤ v) :
    θ * ((a + -(j * x) * (N / θ) + y * (-(j * N) / θ)) / (θ + s)
      + E * ((0 + s * (θ / θ) + s * (θ / θ)) / (θ + s))) ≤
      -(2 * j * (ρ * N - ρ ^ 2 / 2 * θ)) + R + (s * |R| + 2 * j * w * v * s + 2 * E * s) / θ := by
  have h1 : 0 < θ + s := by linarith
  have hv : 0 ≤ v := (abs_nonneg _).trans hN
  have e : θ * ((a + -(j * x) * (N / θ) + y * (-(j * N) / θ)) / (θ + s)
      + E * ((0 + s * (θ / θ) + s * (θ / θ)) / (θ + s))) =
      -(2 * j * (ρ * N - ρ ^ 2 / 2 * θ)) + R +
        (-(s * R) - j * ((x - ρ * s) * (N - ρ * θ)) - j * ((y - ρ * s) * (N - ρ * θ)) + 2 * E * s * θ) / (θ + s) := by
    rw [ha]; field_simp; ring
  rw [e]
  have h2 : ∀ z, |z - ρ * s| ≤ w * s → -((z - ρ * s) * (N - ρ * θ)) ≤ w * s * v := fun z hz =>
    calc -((z - ρ * s) * (N - ρ * θ)) ≤ |(z - ρ * s) * (N - ρ * θ)| := neg_le_abs _
      _ ≤ w * s * v := by rw [abs_mul]; exact mul_le_mul hz hN (abs_nonneg _) (by positivity)
  have h3 := mul_le_mul_of_nonneg_left (h2 x hx) hj
  have h4 := mul_le_mul_of_nonneg_left (h2 y hy) hj
  have h5 : -(s * R) ≤ s * |R| := by nlinarith [neg_abs_le R]
  have h6 : (-(s * R) - j * ((x - ρ * s) * (N - ρ * θ)) - j * ((y - ρ * s) * (N - ρ * θ))) / (θ + s) ≤
      (s * |R| + 2 * j * w * v * s) / θ := by
    have h7 : 0 ≤ s * |R| + 2 * j * w * v * s := by positivity
    refine (div_le_div_of_nonneg_right (c := θ + s) ?_ h1.le).trans (div_le_div_of_nonneg_left h7 hθ (by linarith))
    linarith
  have h8 : 2 * E * s * θ / (θ + s) ≤ 2 * E * s / θ := by
    have h9 : 0 ≤ 2 * E * s := by positivity
    calc 2 * E * s * θ / (θ + s) ≤ 2 * E * s * 1 / (θ + s) := by gcongr
      _ ≤ 2 * E * s / θ := by rw [mul_one]; exact div_le_div_of_nonneg_left h9 hθ (by linarith)
  rw [add_div, add_div _ (2 * E * s) θ]
  linarith

end VdW.Glue
