-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.ExistProof2

/-!
# Equilibrium states, subgradients and one-sided derivatives of the pressure
-/

@[expose] public section

open MeasureTheory Set Filter Topology InformationTheory
open scoped ENNReal NNReal

namespace VdW.Exist

variable {d : ℕ}

lemma gibbs_eq_coe (u : Pt d → ℝ) (μ : ℝ) {ω : Measure (Conf d)} (hω : IsState ω) (h : relDens ω ≠ ∞) :
    gibbs u μ ω = ((energyDensity u ω - μ * density ω - (1 - (relDens ω).toReal) : ℝ) : EReal) := by
  rw [gibbs, entropyDensity_eq hω]
  obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, relDens ω = r := ⟨_, (ENNReal.coe_toNNReal h).symm⟩
  rw [hr]
  have e2 : ((r : ℝ≥0∞) : EReal) = ((r : ℝ) : EReal) := rfl
  rw [e2, ← EReal.coe_one, ← EReal.coe_sub, ← EReal.coe_sub, ENNReal.coe_toReal]

lemma gibbs_eq_top (u : Pt d → ℝ) (μ : ℝ) {ω : Measure (Conf d)} (hω : IsState ω) (h : relDens ω = ∞) :
    gibbs u μ ω = ⊤ := by
  rw [gibbs, entropyDensity_eq hω, h, EReal.coe_ennreal_top, EReal.sub_top, EReal.coe_sub_bot]

section

variable (hd : 1 ≤ d) {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C)

include hd hu

/-- A state with free energy at most `-pressure` has exactly this free energy. -/
lemma FreeLe.eq {μ : ℝ} {ω : Measure (Conf d)} (hω : IsState ω) (h : FreeLe u μ (-pressure u μ) ω) :
    energyDensity u ω - μ * density ω - (1 - (relDens ω).toReal) = -pressure u μ :=
  le_antisymm h.2 (gibbs_ge hd hu μ hω h.1)

/-- The equilibrium states are the states with free energy `-pressure`. -/
theorem isEquilibrium_iff (hex : ∀ μ, ∃ ω : Measure (Conf d), IsState ω ∧ FreeLe u μ (-pressure u μ) ω) (μ : ℝ)
    (ω : Measure (Conf d)) : IsEquilibrium u μ ω ↔ IsState ω ∧ FreeLe u μ (-pressure u μ) ω := by
  constructor
  · intro h
    refine ⟨h.toIsState, ?_⟩
    obtain ⟨ω₀, h1, h2⟩ := hex μ
    have h3 := h.minimal ω₀ h1
    rw [gibbs_eq_coe u μ h1 h2.1, FreeLe.eq hd hu h1 h2] at h3
    have h4 : relDens ω ≠ ∞ := by
      intro h5
      rw [gibbs_eq_top u μ h.toIsState h5] at h3
      exact EReal.coe_ne_top _ (top_le_iff.1 h3)
    rw [gibbs_eq_coe u μ h.toIsState h4, EReal.coe_le_coe_iff] at h3
    exact ⟨h4, h3⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun ω' h' => ?_⟩
    rw [gibbs_eq_coe u μ h1 h2.1, FreeLe.eq hd hu h1 h2]
    rcases eq_or_ne (relDens ω') ∞ with h3 | h3
    · rw [gibbs_eq_top u μ h' h3]; exact le_top
    · rw [gibbs_eq_coe u μ h' h3, EReal.coe_le_coe_iff]
      exact gibbs_ge hd hu μ h' h3

/-- The density of a minimizer is a subgradient of the pressure. -/
theorem subgradient {μ : ℝ} {ω : Measure (Conf d)} (hω : IsState ω) (h : FreeLe u μ (-pressure u μ) ω) (μ' : ℝ) :
    pressure u μ + (μ' - μ) * density ω ≤ pressure u μ' := by
  have h1 := gibbs_ge hd hu μ' hω h.1
  have h2 := h.2
  linarith

theorem convexOn_pressure (hex : ∀ μ, ∃ ω : Measure (Conf d), IsState ω ∧ FreeLe u μ (-pressure u μ) ω) :
    ConvexOn ℝ univ (pressure u) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  obtain ⟨ω, h1, h2⟩ := hex (a • x + b • y)
  have h3 := subgradient hd hu h1 h2 x
  have h4 := subgradient hd hu h1 h2 y
  simp only [smul_eq_mul] at *
  set z := a * x + b * y with hz
  have h5 := mul_le_mul_of_nonneg_left h3 ha
  have h6 := mul_le_mul_of_nonneg_left h4 hb
  have e : a * (pressure u z + (x - z) * density ω) + b * (pressure u z + (y - z) * density ω) = pressure u z := by
    have : b = 1 - a := by linarith
    subst this
    rw [hz]; ring
  linarith

/-- A minimizer whose density is the right derivative. -/
theorem exists_right (hc : StatesCompact d)
    (hex : ∀ μ, ∃ ω : Measure (Conf d), IsState ω ∧ FreeLe u μ (-pressure u μ) ω) (μ : ℝ) :
    ∃ m : ℝ, HasDerivWithinAt (pressure u) m (Ioi μ) μ ∧
      (∀ ω : Measure (Conf d), IsState ω → FreeLe u μ (-pressure u μ) ω → density ω ≤ m) ∧
      ∃ ω : Measure (Conf d), IsState ω ∧ FreeLe u μ (-pressure u μ) ω ∧ density ω = m := by
  have hconv := convexOn_pressure hd hu hex
  have hint : μ ∈ interior (univ : Set ℝ) := by simp
  set m := derivWithin (pressure u) (Ioi μ) μ with hm
  have hderiv : HasDerivWithinAt (pressure u) m (Ioi μ) μ := hconv.hasDerivWithinAt_rightDeriv_of_mem_interior hint
  have hle : ∀ ω : Measure (Conf d), IsState ω → FreeLe u μ (-pressure u μ) ω → density ω ≤ m := by
    intro ω h1 h2
    have h3 := hasDerivWithinAt_iff_tendsto_slope' (s := Ioi μ) (x := μ) (by simp) |>.1 hderiv
    refine ge_of_tendsto h3 ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h4 := subgradient hd hu h1 h2 y
    have h5 : 0 < y - μ := sub_pos.2 hy
    rw [slope_def_field, le_div_iff₀ h5]
    linarith
  refine ⟨m, hderiv, hle, ?_⟩
  choose ω h1 h2 using hex
  let x : ℕ → ℝ := fun n => μ + 1 / ((n:ℝ) + 1)
  have hx : Tendsto x atTop (𝓝 μ) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add μ
    rwa [add_zero] at this
  have hcont : Continuous (pressure u) := by
    rw [← continuousOn_univ]; exact hconv.continuousOn isOpen_univ
  obtain ⟨ω', h3, h4, ψ, -, -, h5⟩ := exists_limit_state hc hu (fun n => h1 (x n)) hx
    ((hcont.tendsto μ).comp hx).neg fun n => h2 (x n)
  refine ⟨ω', h3, h4, le_antisymm (hle ω' h3 h4) (ge_of_tendsto' h5 fun n => ?_)⟩
  have hpos : 0 < 1 / (((ψ n : ℕ) : ℝ) + 1) := by positivity
  have hlt : μ < x (ψ n) := by simp only [x]; linarith
  have h6 := hconv.rightDeriv_le_slope_of_mem_interior hint (mem_univ (x (ψ n))) hlt
  refine h6.trans ?_
  have h7 := subgradient hd hu (h1 (x (ψ n))) (h2 (x (ψ n))) μ
  rw [slope_def_field, div_le_iff₀ (sub_pos.2 hlt)]
  linarith

/-- A minimizer whose density is the left derivative. -/
theorem exists_left (hc : StatesCompact d)
    (hex : ∀ μ, ∃ ω : Measure (Conf d), IsState ω ∧ FreeLe u μ (-pressure u μ) ω) (μ : ℝ) :
    ∃ m : ℝ, HasDerivWithinAt (pressure u) m (Iio μ) μ ∧
      (∀ ω : Measure (Conf d), IsState ω → FreeLe u μ (-pressure u μ) ω → m ≤ density ω) ∧
      ∃ ω : Measure (Conf d), IsState ω ∧ FreeLe u μ (-pressure u μ) ω ∧ density ω = m := by
  have hconv := convexOn_pressure hd hu hex
  have hint : μ ∈ interior (univ : Set ℝ) := by simp
  set m := derivWithin (pressure u) (Iio μ) μ with hm
  have hderiv : HasDerivWithinAt (pressure u) m (Iio μ) μ := hconv.hasDerivWithinAt_leftDeriv_of_mem_interior hint
  have hle : ∀ ω : Measure (Conf d), IsState ω → FreeLe u μ (-pressure u μ) ω → m ≤ density ω := by
    intro ω h1 h2
    have h3 := hasDerivWithinAt_iff_tendsto_slope' (s := Iio μ) (x := μ) (by simp) |>.1 hderiv
    refine le_of_tendsto h3 ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h4 := subgradient hd hu h1 h2 y
    have h5 : 0 < μ - y := sub_pos.2 hy
    rw [slope_comm, slope_def_field, div_le_iff₀ h5]
    linarith
  refine ⟨m, hderiv, hle, ?_⟩
  choose ω h1 h2 using hex
  let x : ℕ → ℝ := fun n => μ - 1 / ((n:ℝ) + 1)
  have hx : Tendsto x atTop (𝓝 μ) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub μ
    rwa [sub_zero] at this
  have hcont : Continuous (pressure u) := by
    rw [← continuousOn_univ]; exact hconv.continuousOn isOpen_univ
  obtain ⟨ω', h3, h4, ψ, -, -, h5⟩ := exists_limit_state hc hu (fun n => h1 (x n)) hx
    ((hcont.tendsto μ).comp hx).neg fun n => h2 (x n)
  refine ⟨ω', h3, h4, le_antisymm (le_of_tendsto' h5 fun n => ?_) (hle ω' h3 h4)⟩
  have hpos : 0 < 1 / (((ψ n : ℕ) : ℝ) + 1) := by positivity
  have hlt : x (ψ n) < μ := by simp only [x]; linarith
  have h6 := hconv.slope_le_leftDeriv_of_mem_interior (mem_univ (x (ψ n))) hint hlt
  refine le_trans ?_ h6
  have h7 := subgradient hd hu (h1 (x (ψ n))) (h2 (x (ψ n))) μ
  rw [slope_def_field, le_div_iff₀ (sub_pos.2 hlt)]
  linarith

end

end VdW.Exist
