-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Paper.Statements

/-!
# An example: hard spheres with a square well

The assumptions of the three theorems hold together for hard spheres (`φ = 0`) with an attraction that is constant on the
Euclidean unit ball.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace VdW

variable {d : ℕ}

/-- The Euclidean unit ball. -/
def euclBall (d : ℕ) : Set (Pt d) := {x | eucl x ≤ 1}

open Classical in
/-- The square well: constant on the Euclidean unit ball, zero outside, with integral `1`. -/
noncomputable def squareWell (d : ℕ) (x : Pt d) : ℝ := if x ∈ euclBall d then (volume.real (euclBall d))⁻¹ else 0

lemma isClosed_euclBall : IsClosed (euclBall d) := isClosed_le continuous_eucl continuous_const

lemma convex_euclBall : Convex ℝ (euclBall d) := by
  intro x hx y hy a b ha hb hab
  simp only [euclBall, mem_setOf_eq, eucl_eq_norm] at *
  have e : (WithLp.toLp 2 (a • x + b • y) : EuclideanSpace ℝ (Fin d)) = a • WithLp.toLp 2 x + b • WithLp.toLp 2 y := rfl
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  nlinarith

lemma euclBall_subset : euclBall d ⊆ Set.univ.pi fun _ : Fin d => Icc (-1 : ℝ) 1 := by
  intro x hx i _
  have h1 := (norm_le_pi_norm x i).trans ((norm_le_eucl x).trans hx)
  rw [Real.norm_eq_abs, abs_le] at h1
  exact h1

lemma ball_subset_euclBall : Metric.ball (0 : Pt d) (1 / ((d : ℝ) + 1)) ⊆ euclBall d := by
  intro x hx
  rw [mem_ball_zero_iff] at hx
  refine (eucl_le x).trans ?_
  have h1 : (0:ℝ) < d + 1 := by positivity
  rw [lt_div_iff₀ h1] at hx
  nlinarith [norm_nonneg x]

lemma volume_euclBall_pos : 0 < volume.real (euclBall d) := by
  have h1 : volume (euclBall d) ≠ ∞ := by
    refine measure_ne_top_of_subset euclBall_subset ?_
    rw [volume_pi_pi]; exact ENNReal.prod_ne_top fun k _ => by simp
  refine ENNReal.toReal_pos ?_ h1
  exact ((Metric.measure_ball_pos volume _ (by positivity)).trans_le (measure_mono ball_subset_euclBall)).ne'

lemma integral_squareWell : ∫ x, squareWell d x = 1 := by
  classical
  have h1 : squareWell d = (euclBall d).indicator fun _ => (volume.real (euclBall d))⁻¹ := by
    funext x; simp [squareWell, indicator_apply]
  rw [h1, integral_indicator_const _ isClosed_euclBall.measurableSet, smul_eq_mul, mul_inv_cancel₀ volume_euclBall_pos.ne']

/-- The hard spheres are a short force with range `1`. -/
lemma isShortForce_zero : IsShortForce (0 : Pt d → ℝ) 1 :=
  ⟨le_rfl, fun _ => rfl, measurable_const, ⟨0, fun _ _ => by simp⟩, fun _ _ => rfl⟩

/-- The square well is a long force. -/
lemma isLongForce_squareWell : IsLongForce (squareWell d) := by
  classical
  have h0 : 0 ≤ (volume.real (euclBall d))⁻¹ := inv_nonneg.2 volume_euclBall_pos.le
  refine ⟨fun x => ?_, fun x => ?_, ?_, ⟨(volume.real (euclBall d))⁻¹, fun x => ?_⟩, ?_, fun x hx => ?_, ?_⟩
  · unfold squareWell; split_ifs <;> [exact h0; exact le_rfl]
  · simp only [squareWell, euclBall, mem_setOf_eq, eucl_neg]
  · exact Measurable.ite isClosed_euclBall.measurableSet measurable_const measurable_const
  · unfold squareWell; split_ifs <;> [exact le_rfl; exact h0]
  · have h1 : volume (frontier (euclBall d)) = 0 := convex_euclBall.addHaar_frontier volume
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with x hx
    by_cases hxB : x ∈ euclBall d
    · have hxi : x ∈ interior (euclBall d) := by
        by_contra h; exact hx ⟨subset_closure hxB, h⟩
      refine (continuousAt_const (y := (volume.real (euclBall d))⁻¹)).congr ?_
      filter_upwards [mem_interior_iff_mem_nhds.1 hxi] with y hy
      rw [squareWell, if_pos hy]
    · refine (continuousAt_const (y := (0:ℝ))).congr ?_
      filter_upwards [isClosed_euclBall.isOpen_compl.mem_nhds hxB] with y hy
      rw [squareWell, if_neg hy]
  · rw [squareWell, if_neg fun h => hx (euclBall_subset h)]
  · rw [integral_squareWell]; exact one_pos

/-- For hard spheres with a square well there is `α > 0` for which the theory of van der Waals and Maxwell has a nondegenerate
kink. So all assumptions of Theorem 1.1 hold together for this system. -/
theorem example_squareWell (hd : 2 ≤ d) : ∃ α > 0, IsShortForce (0 : Pt d → ℝ) 1 ∧
    IsLongForce (fun x => α * squareWell d x) ∧ ∃ μ ρ₁ ρ₂ : ℝ,
    IsNondegenerateKink (0 : Pt d → ℝ) (∫ x, α * squareWell d x) μ ρ₁ ρ₂ := by
  have h1 := (theorem_1_2 hd isShortForce_zero isLongForce_squareWell integral_squareWell).1
  have h2 : ∃ᶠ α : ℝ in ae volume, max (alphaC (0 : Pt d → ℝ)) 0 < α := by
    rw [frequently_ae_iff]
    have : {α : ℝ | max (alphaC (0 : Pt d → ℝ)) 0 < α} = Ioi (max (alphaC (0 : Pt d → ℝ)) 0) := rfl
    rw [this, Real.volume_Ioi]; exact ENNReal.top_ne_zero
  obtain ⟨α, hα, h3⟩ := (h2.and_eventually h1).exists
  obtain ⟨⟨μ, hμ⟩, h4⟩ := h3 ((le_max_left _ _).trans_lt hα)
  have hα0 : 0 < α := (le_max_right _ _).trans_lt hα
  obtain ⟨ρ₁, ρ₂, h5⟩ := h4 μ hμ
  exact ⟨α, hα0, isShortForce_zero, isLongForce_squareWell.smul hα0, μ, ρ₁, ρ₂, h5⟩

end VdW
