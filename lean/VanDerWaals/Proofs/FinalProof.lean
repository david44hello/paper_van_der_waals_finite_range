-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.Core
public import VanDerWaals.Proofs.ScalarProof

/-!
# The three main theorems from the gap proposition, the variational principle and the scalar theory
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace VdW

variable {d : ℕ}

/-! ## A kink from a gap in the derivatives -/

lemma deriv_right_ge {p : ℝ → ℝ} {m z μ b : ℝ} (h : HasDerivWithinAt p m (Ioi μ) μ) (hb : μ < b)
    (hmin : ∀ ν ∈ Icc μ b, p μ - z * μ ≤ p ν - z * ν) : z ≤ m := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 h
  refine ge_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT hb] with ν hν
  have h2 : 0 < ν - μ := sub_pos.2 hν.1
  rw [slope_def_field, le_div_iff₀ h2]
  linarith [hmin ν ⟨hν.1.le, hν.2.le⟩]

lemma deriv_left_le {p : ℝ → ℝ} {m z μ a : ℝ} (h : HasDerivWithinAt p m (Iio μ) μ) (ha : a < μ)
    (hmin : ∀ ν ∈ Icc a μ, p μ - z * μ ≤ p ν - z * ν) : m ≤ z := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 h
  refine le_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT ha] with ν hν
  have h2 : 0 < μ - ν := sub_pos.2 hν.2
  rw [slope_comm, slope_def_field, div_le_iff₀ h2]
  linarith [hmin ν ⟨hν.1.le, hν.2.le⟩]

/-- If the one-sided derivatives of `p` avoid an interval, are below it at the left end and above it at the right end, then
there is a point where the left derivative is below and the right derivative is above the interval. -/
lemma exists_jump {p Ld Rd : ℝ → ℝ} (hR : ∀ μ, HasDerivWithinAt p (Rd μ) (Ioi μ) μ)
    (hL : ∀ μ, HasDerivWithinAt p (Ld μ) (Iio μ) μ) {a b x y : ℝ} (hab : a ≤ b) (hxy : x < y)
    (hgap : ∀ μ ∈ Icc a b, (Ld μ ≤ x ∨ y ≤ Ld μ) ∧ (Rd μ ≤ x ∨ y ≤ Rd μ)) (ha : Ld a ≤ x) (hb : y ≤ Rd b) :
    ∃ μ ∈ Icc a b, Ld μ ≤ x ∧ y ≤ Rd μ := by
  have hc : Continuous p := continuous_iff_continuousAt.2 fun μ =>
    continuousAt_iff_continuous_left'_right'.2 ⟨(hL μ).continuousWithinAt, (hR μ).continuousWithinAt⟩
  obtain ⟨μ, hμ, hmin⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMinOn (nonempty_Icc.2 hab)
    (f := fun ν => p ν - (x + y) / 2 * ν) (by fun_prop)
  have hmin' : ∀ ν ∈ Icc a b, p μ - (x + y) / 2 * μ ≤ p ν - (x + y) / 2 * ν := fun ν hν => hmin hν
  refine ⟨μ, hμ, ?_, ?_⟩
  · rcases hμ.1.eq_or_lt with h | h
    · rwa [← h]
    · have h1 := deriv_left_le (hL μ) h fun ν hν => hmin' ν ⟨hν.1, hν.2.trans hμ.2⟩
      rcases (hgap μ hμ).1 with h2 | h2
      · exact h2
      · linarith
  · rcases hμ.2.eq_or_lt with h | h
    · rwa [h]
    · have h1 := deriv_right_ge (hR μ) h fun ν hν => hmin' ν ⟨hμ.1.trans hν.1, hν.2⟩
      rcases (hgap μ hμ).2 with h2 | h2
      · linarith
      · exact h2

/-- The gap in the densities of the ergodic equilibrium states gives a kink of the pressure. -/
lemma kink_of_gap (hd : 1 ≤ d) (hv : Variational d) {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) {a b ρ₁ ρ₂ ε : ℝ}
    (hab : a ≤ b) (hlt : ρ₁ + ε < ρ₂ - ε)
    (h1 : ∀ μ ∈ Icc a b, ∀ ω : Measure (Conf d), IsEquilibrium u μ ω → IsErgodic ω →
      |density ω - ρ₁| ≤ ε ∨ |density ω - ρ₂| ≤ ε)
    (h2 : ∀ ω : Measure (Conf d), IsEquilibrium u a ω → density ω ≤ ρ₁ + ε)
    (h3 : ∀ ω : Measure (Conf d), IsEquilibrium u b ω → ρ₂ - ε ≤ density ω) :
    ∃ μγ ∈ Icc a b, ∃ ω₁ ω₂ : Measure (Conf d), (IsEquilibrium u μγ ω₁ ∧ IsErgodic ω₁) ∧
      (IsEquilibrium u μγ ω₂ ∧ IsErgodic ω₂) ∧ HasKinkWithSlopes (pressure u) μγ (density ω₁) (density ω₂) ∧
      |density ω₁ - ρ₁| ≤ ε ∧ |density ω₂ - ρ₂| ≤ ε ∧ density ω₁ < density ω₂ ∧
      (∀ ρ ∈ Icc (density ω₁) (density ω₂), freeEnergy u ρ = ((μγ * ρ - pressure u μγ : ℝ) : EReal)) := by
  obtain ⟨-, hsub, hR, hL⟩ := hv hd u R C hu
  choose ωR hR1 hR2 hR3 using hR
  choose ωL hL1 hL2 hL3 using hL
  obtain ⟨μ, hμ, hx, hy⟩ := exists_jump (p := pressure u) hR3 hL3 hab hlt (fun μ hμ => by
    constructor
    · rcases h1 μ hμ _ (hL1 μ) (hL2 μ) with h | h
      · left; linarith [(abs_le.1 h).2]
      · right; linarith [(abs_le.1 h).1]
    · rcases h1 μ hμ _ (hR1 μ) (hR2 μ) with h | h
      · left; linarith [(abs_le.1 h).2]
      · right; linarith [(abs_le.1 h).1]) (h2 _ (hL1 a)) (h3 _ (hR1 b))
  have hlt' : density (ωL μ) < density (ωR μ) := by linarith
  refine ⟨μ, hμ, ωL μ, ωR μ, ⟨hL1 μ, hL2 μ⟩, ⟨hR1 μ, hR2 μ⟩, ⟨?_, hL3 μ, hR3 μ⟩, ?_, ?_, hlt', ?_⟩
  · intro hdiff
    have e1 := (uniqueDiffWithinAt_Iio μ).eq_deriv _ (hL3 μ) hdiff.hasDerivAt.hasDerivWithinAt
    have e2 := (uniqueDiffWithinAt_Ioi μ).eq_deriv _ (hR3 μ) hdiff.hasDerivAt.hasDerivWithinAt
    linarith
  · rcases h1 μ hμ _ (hL1 μ) (hL2 μ) with h | h
    · exact h
    · linarith [(abs_le.1 h).1]
  · rcases h1 μ hμ _ (hR1 μ) (hR2 μ) with h | h
    · linarith [(abs_le.1 h).2]
    · exact h
  · intro ρ hρ
    refine le_antisymm (iSup_le fun ν => ?_) (le_iSup (fun ν : ℝ => ((ν * ρ - pressure u ν : ℝ) : EReal)) μ)
    refine EReal.coe_le_coe_iff.2 ?_
    have s1 := (hsub μ _ (hL1 μ)).2.2 ν
    have s2 := (hsub μ _ (hR1 μ)).2.2 ν
    rcases le_total μ ν with h | h
    · nlinarith [mul_le_mul_of_nonneg_left hρ.2 (sub_nonneg.2 h)]
    · nlinarith [mul_le_mul_of_nonneg_left hρ.1 (sub_nonneg.2 h)]

/-! ## The scalar theory for the free energy of the short force -/

lemma admissible (hd : 1 ≤ d) (ha : FreeEnergyAdmissible d) {φ : Pt d → ℝ} {r : ℝ} (hφ : IsShortForce φ r) :
    Admissible (freeEnergy φ) (rhoCP d) := by
  obtain ⟨h1, -, h2, h3, h4, h5, h6, h7, h8⟩ := ha hd φ r hφ
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

lemma convex_add_sq {a : ℝ → EReal} (hc : ConvexFn a) {β : ℝ} (hβ : 0 ≤ β) :
    ConvexFn fun ρ => a ρ + ((β * ρ ^ 2 : ℝ) : EReal) := by
  intro x y s t hs ht hst
  have hq : β * (s * x + t * y) ^ 2 ≤ s * (β * x ^ 2) + t * (β * y ^ 2) := by
    have e : s * (β * x ^ 2) + t * (β * y ^ 2) - β * (s * x + t * y) ^ 2 = β * (s * t * (x - y) ^ 2) := by
      obtain rfl : t = 1 - s := by linarith
      ring
    have : 0 ≤ β * (s * t * (x - y) ^ 2) := by positivity
    linarith
  have hs' : (0 : EReal) ≤ (s : EReal) := by exact_mod_cast hs
  have ht' : (0 : EReal) ≤ (t : EReal) := by exact_mod_cast ht
  refine (add_le_add (hc x y s t hs ht hst) (EReal.coe_le_coe_iff.2 hq)).trans (le_of_eq ?_)
  simp only [EReal.left_distrib_of_nonneg_of_ne_top hs' (EReal.coe_ne_top s),
    EReal.left_distrib_of_nonneg_of_ne_top ht' (EReal.coe_ne_top t), EReal.coe_add, EReal.coe_mul]
  exact add_add_add_comm _ _ _ _

lemma alphaC_nonneg {φ : Pt d → ℝ} (hc : ConvexFn (freeEnergy φ)) : 0 ≤ alphaC φ := by
  refine Real.sInf_nonneg fun α hα => ?_
  by_contra h
  exact hα (convex_add_sq hc (β := -(α / 2)) (by linarith))

/-! ## Theorem 1.3 near one temperature -/

/-- Theorem 1.3 near one value of `α`. -/
lemma theorem_1_3_local (hd : 2 ≤ d) (ha : FreeEnergyAdmissible d) (hv : Variational d) (hg : GapAll d)
    {φ J₀ : Pt d → ℝ} {r : ℝ} (hφ : IsShortForce φ r) (hJ : IsLongForce J₀) (hJ1 : ∫ x, J₀ x = 1) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hk : ∃ μ ρ₁ ρ₂, NondegKink (freeEnergy φ) α₀ μ ρ₁ ρ₂ ∧ ∀ ε > 0, ∃ s > 0, ∀ α' : ℝ, |α' - α₀| < s →
      ∃ μ' ρ₁' ρ₂', KinkWith (freeEnergy φ) α' μ' ρ₁' ρ₂' ∧ |ρ₁' - ρ₁| ≤ ε ∧ |ρ₂' - ρ₂| ≤ ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ s > 0, ∃ γ₀ > 0, ∀ α ∈ Metric.ball α₀ s, ∃ μs ρ₁ ρ₂ : ℝ, IsKinkWith φ (∫ x, α * J₀ x) μs ρ₁ ρ₂ ∧ ρ₁ < ρ₂ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∃ μγ m₁ m₂ : ℝ,
        HasKinkWithSlopes (pressure (pot φ (fun x => α * J₀ x) γ)) μγ m₁ m₂ ∧
        |m₁ - ρ₁| ≤ ε ∧ |m₂ - ρ₂| ≤ ε := by
  have hd1 : 1 ≤ d := by omega
  have had := admissible hd1 ha hφ
  have e : ∀ α : ℝ, ∫ x, α * J₀ x = α := fun α => by rw [integral_const_mul, hJ1, mul_one]
  obtain ⟨μs, ρ₁, ρ₂, hk, hcont⟩ := hk
  obtain ⟨-, hlt, -, -⟩ := scalarBasic _ _ had _ _ _ _ hk.toKinkWith
  set ε' := min (ε / 2) ((ρ₂ - ρ₁) / 8) with hε'
  have h1 : 0 < ε' := lt_min (by linarith) (by linarith)
  have h2 : ε' ≤ ε / 2 := min_le_left _ _
  have h3 : ε' ≤ (ρ₂ - ρ₁) / 8 := min_le_right _ _
  obtain ⟨τ₀, hτ, H⟩ := hg hd φ (fun x => α₀ * J₀ x) r μs ρ₁ ρ₂ hφ (hJ.smul hα₀)
    (by rw [e]; exact ⟨⟨hk.kink, hk.least, hk.greatest⟩, hk.quad⟩) ε' h1
  obtain ⟨s, hs, γ₀, hγ₀, H⟩ := H τ₀ hτ le_rfl
  obtain ⟨s', hs', hcont⟩ := hcont (ε / 2) (by linarith)
  obtain ⟨Cφ, hC⟩ := hφ.tame
  obtain ⟨B, hB⟩ := hJ.bounded
  refine ⟨min (min (s * α₀) s') α₀, by positivity, min γ₀ 1, lt_min hγ₀ one_pos, fun α hα => ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hα
  have hα1 : |α - α₀| < s * α₀ := hα.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hα2 : |α - α₀| < s' := hα.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hα3 : 0 < α := by linarith [(abs_lt.1 (hα.trans_le (min_le_right _ _))).1]
  have ht : |α / α₀ - 1| ≤ s := by
    rw [div_sub_one hα₀.ne', abs_div, abs_of_pos hα₀, div_le_iff₀ hα₀]; exact hα1.le
  have hfun : (fun x => α / α₀ * (α₀ * J₀ x)) = fun x => α * J₀ x := by
    funext x; field_simp
  obtain ⟨μ', ρ₁', ρ₂', hk', hd1', hd2'⟩ := hcont α hα2
  obtain ⟨-, hlt', -, -⟩ := scalarBasic _ _ had _ _ _ _ hk'
  refine ⟨μ', ρ₁', ρ₂', by rw [e]; exact ⟨hk'.kink, hk'.least, hk'.greatest⟩, hlt', fun γ hγ hγ' => ?_⟩
  obtain ⟨H1, H2, H3⟩ := H γ (α / α₀) hγ (hγ'.trans (min_le_left _ _)) ht
  rw [hfun] at H1 H2 H3
  obtain ⟨μγ, -, ω₁, ω₂, -, -, hK, hm1, hm2, -, -⟩ := kink_of_gap hd1 hv
      (tame_pot hC (hJ.smul hα3) (B := α * B) (fun x => mul_le_mul_of_nonneg_left (hB x) hα3.le) hγ
        (hγ'.trans (min_le_right _ _))) (a := μs - τ₀) (b := μs + τ₀) (ρ₁ := ρ₁) (ρ₂ := ρ₂) (ε := ε') (by linarith)
      (by linarith) (fun μ hμ => H1 μ (abs_le.2 ⟨by linarith [hμ.1], by linarith [hμ.2]⟩)) H2 H3
  refine ⟨μγ, density ω₁, density ω₂, hK, ?_, ?_⟩
  · have := abs_sub_le (density ω₁) ρ₁ ρ₁'
    rw [abs_sub_comm ρ₁ ρ₁'] at this
    linarith
  · have := abs_sub_le (density ω₂) ρ₂ ρ₂'
    rw [abs_sub_comm ρ₂ ρ₂'] at this
    linarith

end VdW
