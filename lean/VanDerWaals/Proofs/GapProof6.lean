-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.GapProof4

/-!
# The density of an equilibrium state from the blocks

The density is close to the mean of the coarse density. If one type of domains is rare, or if there is only one domain, then the
density is close to `ρ₁` or to `ρ₂`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace VdW

variable {d : ℕ}

/-- The constant in the difference of the density and the mean of the coarse density. -/
noncomputable def kd (d : ℕ) (r : ℝ) : ℝ := d * r * (1 + r) ^ (d - 1) * nmax d

section

variable {φ J : Pt d → ℝ} {r t γ l μs μ δ E ρ₁ ρ₂ c₃ C : ℝ} {D : ℕ} {e : Site d → ℝ} {ω : Measure (Conf d)}
  {Z : Conf d → Site d → Fin 3} {σ : ℝ} {B : Set (Conf d)}

/-- The density of a state is close to the mean of the coarse density. -/
lemma density_mean (hd : 1 ≤ d) (hBM : BlockMeans d) (hφ : IsShortForce φ r) (h : BlkData φ J r t γ l μ δ D e E ω) :
    |density ω - ∫ X, nn l r X 0 ∂ω| ≤ kd d r / l := by
  haveI := h.hω.prob
  obtain ⟨Cφ, hφt⟩ := hφ.tame
  have hr : 0 ≤ r := by linarith [hφ.one_le]
  have hl1 : 1 ≤ l := by linarith [h.hl]
  have hl0 : 0 < l := by linarith
  have hD : (1 : ℝ) ≤ D := by
    have h1 := h.hD
    have h2 : 0 < 1 / δ := by have := h.hδ; positivity
    linarith
  have hrD : r ≤ l * D := h.hrl.trans (le_mul_of_one_le_right hl0.le hD)
  obtain ⟨h1, -⟩ := hBM hd φ r Cφ hφt ω l D h.hω hl1 hrD
  have bn := BM_nn (r := r) hl1 (0 : Site d)
  have hm0 : 0 ≤ ∫ X, nn l r X 0 ∂ω := integral_nonneg fun X => nn_nonneg hl0.le hr X 0
  have hmN : ∫ X, nn l r X 0 ∂ω ≤ nmax d := by
    have := integral_mono (bn.integrable ω) ((BM.const (nmax d)).integrable ω) fun X => nn_le hl1 hr X 0
    simpa using this
  refine abs_sub_le_of_mul_pow hd hr hl1 hm0 hmN ?_
  rw [← h1, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun X => num_eq_nn hl0 hr X 0)

/-- If the value `0` and one of the types are rare, the mean of a bounded function is given by the other type. -/
lemma mean_split [IsProbabilityMeasure ω] (hZ : ∀ b, Measurable fun X => Z X b) {g : Conf d → ℝ} (hg : BM g) {K : ℝ}
    (hK : ∀ X, |g X| ≤ K) :
    |∫ X, g X ∂ω| ≤ |∫ X in {X | Z X 0 = 1}, g X ∂ω| + K * (ω.real {X | Z X 0 = 0} + ω.real {X | Z X 0 = 2}) ∧
    |∫ X, g X ∂ω| ≤ |∫ X in {X | Z X 0 = 2}, g X ∂ω| + K * (ω.real {X | Z X 0 = 0} + ω.real {X | Z X 0 = 1}) := by
  have bi : ∀ i, BM fun X => ind Z i 0 X * g X := fun i => (BM.ind hZ i 0).mul hg
  have h1 : ∫ X, g X ∂ω = ∫ X, ind Z 0 0 X * g X ∂ω + ∫ X, ind Z 1 0 X * g X ∂ω + ∫ X, ind Z 2 0 X * g X ∂ω := by
    rw [← integral_add ((bi 0).integrable ω) ((bi 1).integrable ω),
      ← integral_add (((bi 0).add (bi 1)).integrable ω) ((bi 2).integrable ω)]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only
    rw [← add_mul, ← add_mul, ind_sum, one_mul]
  have h2 : ∀ i, |∫ X, ind Z i 0 X * g X ∂ω| ≤ K * ω.real {X | Z X 0 = i} := by
    intro i
    rw [← integral_ind hZ i 0, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono ((bi i).integrable ω).abs
      (((BM.const K).mul (BM.ind hZ i 0)).integrable ω) fun X => ?_)
    simp only
    rw [abs_mul, abs_of_nonneg (ind_nonneg Z i 0 X), mul_comm]
    exact mul_le_mul_of_nonneg_right (hK X) (ind_nonneg Z i 0 X)
  have a0 := h2 0
  have a1 := h2 1
  have a2 := h2 2
  rw [setIntegral_ind hZ, setIntegral_ind hZ, h1]
  have t1 := abs_add_le (∫ X, ind Z 0 0 X * g X ∂ω + ∫ X, ind Z 1 0 X * g X ∂ω) (∫ X, ind Z 2 0 X * g X ∂ω)
  have t2 := abs_add_le (∫ X, ind Z 0 0 X * g X ∂ω) (∫ X, ind Z 1 0 X * g X ∂ω)
  constructor <;> linarith

/-- With only one domain the density of an ergodic state is close to one of the two densities. -/
lemma one_domain (hd : 1 ≤ d) (hEr : ErgodicLattice d) (hφ : IsShortForce φ r) (h : BlkData φ J r t γ l μ δ D e E ω)
    (herg : IsErgodic ω) (hZ : Partition l Z) (hZ1 : ∀ᵐ X ∂ω, Z X 0 ≠ 0 ∧ ∀ b, Z X b = Z X 0) {v : ℝ} (hv : 0 ≤ v)
    (h1 : ∫ X in {X | Z X 0 = 1}, (nn l r X 0 - ρ₁) ^ 2 ∂ω ≤ v ^ 2)
    (h2 : ∫ X in {X | Z X 0 = 2}, (nn l r X 0 - ρ₂) ^ 2 ∂ω ≤ v ^ 2) :
    |density ω - ρ₁| ≤ 2 * (v + kd d r / l) ∨ |density ω - ρ₂| ≤ 2 * (v + kd d r / l) := by
  haveI := h.hω.prob
  have hr : 0 ≤ r := by linarith [hφ.one_le]
  have hl1 : 1 ≤ l := by linarith [h.hl]
  have hl0 : 0 < l := by linarith
  have hZm := hZ.meas
  have bn := BM_nn (r := r) hl1 (0 : Site d)
  -- one type
  have key : ∀ (i : Fin 3) (ρ : ℝ), 1 / 2 ≤ ω.real {X | Z X 0 = i} →
      ∫ X in {X | Z X 0 = i}, (nn l r X 0 - ρ) ^ 2 ∂ω ≤ v ^ 2 → |density ω - ρ| ≤ 2 * (v + kd d r / l) := by
    intro i ρ hθ hsq
    have hS : MeasurableSet {X | Z X 0 = i} := hZm 0 (measurableSet_singleton i)
    let T : Set (Conf d) := {X | ∀ b, Z X b = i}
    have hT : MeasurableSet T := by
      have e1 : T = ⋂ b, {X | Z X b = i} := by ext X; simp [T]
      rw [e1]
      exact MeasurableSet.iInter fun b => hZm b (measurableSet_singleton i)
    have hinv : ∀ a : Site d, Conf.shift (-(corner l a)) ⁻¹' T = T := by
      intro a
      ext X
      simp only [T, mem_preimage, mem_ofPred_eq, hZ.shift]
      exact ⟨fun hX b => by simpa using hX (b - a), fun hX b => hX _⟩
    have hTS : T =ᵐ[ω] {X | Z X 0 = i} := by
      refine Filter.eventuallyEq_set.2 ?_
      filter_upwards [hZ1] with X hX
      have e2 : (∀ b, Z X b = i) ↔ Z X 0 = i := ⟨fun hx => hx 0, fun hx b => (hX.2 b).trans hx⟩
      simpa [T] using e2
    have e2 := hEr hd ω l T h.hω herg hl0 hT hinv
    rw [setIntegral_congr_set hTS, measureReal_congr hTS] at e2
    set θ := ω.real {X | Z X 0 = i} with hθd
    have e3 : ∫ X in {X | Z X 0 = i}, num l X 0 ∂ω = (l + r) ^ d * ∫ X in {X | Z X 0 = i}, nn l r X 0 ∂ω := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun X => num_eq_nn hl0 hr X 0)
    obtain ⟨b1, b2⟩ := setIntegral_bounds (P := ω) bn hS (fun X => nn_nonneg hl0.le hr X 0) (fun X => nn_le hl1 hr X 0)
    have hθ1 : θ ≤ 1 := measureReal_le_one
    have b3 : ∫ X in {X | Z X 0 = i}, nn l r X 0 ∂ω ≤ nmax d :=
      b2.trans (mul_le_of_le_one_right nmax_pos.le hθ1)
    have e4 := abs_sub_le_of_mul_pow (q := density ω * θ) hd hr hl1 b1 b3 (by rw [← e3, e2]; ring)
    have e5 := abs_setIntegral_le (P := ω) (bn.sub (BM.const ρ)) hS hv hsq
    have e6 : ∫ X in {X | Z X 0 = i}, (nn l r X 0 - ρ) ∂ω = ∫ X in {X | Z X 0 = i}, nn l r X 0 ∂ω - ρ * θ := by
      rw [integral_sub (bn.integrable ω).integrableOn ((BM.const ρ).integrable ω).integrableOn, setIntegral_const,
        smul_eq_mul, mul_comm ρ]
    rw [e6] at e5
    have e7 : |density ω - ρ| * θ ≤ v + kd d r / l := by
      rw [← abs_of_nonneg (show 0 ≤ θ by linarith), ← abs_mul]
      have e8 : (density ω - ρ) * θ = (density ω * θ - ∫ X in {X | Z X 0 = i}, nn l r X 0 ∂ω)
        + (∫ X in {X | Z X 0 = i}, nn l r X 0 ∂ω - ρ * θ) := by ring
      rw [e8]
      refine (abs_add_le _ _).trans ?_
      rw [kd]
      linarith
    have e9 := mul_le_mul_of_nonneg_left hθ (abs_nonneg (density ω - ρ))
    linarith
  -- one of the two types has probability at least 1/2
  have h3 : ω.real {X | Z X 0 = 0} = 0 := by
    rw [measureReal_eq_zero_iff]
    refine measure_mono_null (fun X hX => ?_) hZ1
    exact fun hc => hc.1 hX
  have h4 : ω.real {X | Z X 0 = 0} + ω.real {X | Z X 0 = 1} + ω.real {X | Z X 0 = 2} = 1 := by
    have bi : ∀ i, BM (ind Z i 0) := fun i => BM.ind hZm i 0
    rw [← integral_ind hZm 0 0, ← integral_ind hZm 1 0, ← integral_ind hZm 2 0,
      ← integral_add ((bi 0).integrable ω) ((bi 1).integrable ω),
      ← integral_add (((bi 0).add (bi 1)).integrable ω) ((bi 2).integrable ω)]
    simp_rw [ind_sum]; simp
  by_cases h5 : 1 / 2 ≤ ω.real {X | Z X 0 = 1}
  · exact Or.inl (key 1 ρ₁ h5 h1)
  · exact Or.inr (key 2 ρ₂ (by linarith [not_le.1 h5]) h2)

/-- The first claim of the gap proposition from the smallness of the errors. -/
theorem first_claim (hd : 1 ≤ d) (hBM : BlockMeans d) (hEr : ErgodicLattice d) (hφ : IsShortForce φ r)
    (h : BlkData φ J r t γ l μ δ D e E ω) (hj : JData J δ D) (herg : IsErgodic ω)
    (hW : ∀ ρ, freeEnergy φ ρ < ⊤ → 0 ≤ wR φ (∫ x, J x) μs ρ) (h0 : 0 ≤ ρ₁) (h12 : ρ₁ < ρ₂)
    (hc : CutData φ J r μs ρ₁ ρ₂ c₃ C δ l D ω Z σ B) (hc₃ : 0 < c₃) (hC : 0 ≤ C) {ε v q θ : ℝ} (hv : 0 ≤ v)
    (hv8 : v ≤ ε / 8) (hk : kd d r / l ≤ ε / 8) (hq : ∫ X, wp φ J μs δ l r D X 0 ∂ω ≤ q)
    (hq1 : C * q + C * Real.exp (-(c₃ / 32) * l ^ d) ≤ v ^ 2) (hq2 : (nmax d + ρ₂) * q ≤ c₃ * (ε / 8))
    (hθ : (nmax d + ρ₂) * θ ≤ ε / 8)
    (hw : θ ≤ ω.real {X | Z X 0 = 1} → θ ≤ ω.real {X | Z X 0 = 2} → σ = 0) :
    |density ω - ρ₁| ≤ ε ∨ |density ω - ρ₂| ≤ ε := by
  haveI := h.hω.prob
  have hr : 0 ≤ r := by linarith [hφ.one_le]
  have hl1 : 1 ≤ l := by linarith [h.hl]
  have hl0 : 0 < l := by linarith
  have hN := nmax_pos (d := d)
  have hZm := hc.part.meas
  have d1 := hc.dens1.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hq hC) _).trans hq1)
  have d2 := hc.dens2.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hq hC) _).trans hq1)
  have bn := BM_nn (r := r) hl1 (0 : Site d)
  have hdm := density_mean hd hBM hφ h
  -- the density of the walls
  have hσ : (nmax d + ρ₂) * σ ≤ ε / 8 := by
    have bw : BM fun X : Conf d => wp φ J μs δ l r D X 0 := BM_wp hl1 μs
    have h1 : ∫ X in B, wp φ J μs δ l r D X 0 ∂ω ≤ ∫ X, wp φ J μs δ l r D X 0 ∂ω :=
      setIntegral_le_integral (bw.integrable ω) (wp_nonneg hj hW h.hfin)
    have h2 : c₃ * σ ≤ q := hc.pay.trans (h1.trans hq)
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ nmax d + ρ₂ by linarith)
    refine le_of_mul_le_mul_left ?_ hc₃
    linarith
  have hzero := mul_le_mul_of_nonneg_left hc.zero (show 0 ≤ nmax d + ρ₂ by linarith)
  -- the mean of the coarse density
  have hmean : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ ρ₂ → (∀ X : Conf d, |nn l r X 0 - ρ| ≤ nmax d + ρ₂) ∧
      ∫ X, (nn l r X 0 - ρ) ∂ω = ∫ X, nn l r X 0 ∂ω - ρ := by
    intro ρ h1 h2
    refine ⟨fun X => ?_, ?_⟩
    · have h3 := nn_nonneg hl0.le hr X 0
      have h4 := nn_le hl1 hr X 0
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [integral_sub (bn.integrable ω) ((BM.const ρ).integrable ω)]; simp
  have tri : ∀ ρ : ℝ, |density ω - ρ| ≤ |density ω - ∫ X, nn l r X 0 ∂ω| + |∫ X, nn l r X 0 ∂ω - ρ| :=
    fun ρ => abs_sub_le _ _ _
  by_cases h2 : θ ≤ ω.real {X | Z X 0 = 2}
  · by_cases h1 : θ ≤ ω.real {X | Z X 0 = 1}
    · rcases one_domain hd hEr hφ h herg hc.part (hc.one (hw h1 h2)) hv d1 d2 with h3 | h3
      · left; linarith [abs_nonneg (density ω - ρ₁)]
      · right; linarith [abs_nonneg (density ω - ρ₂)]
    · right
      obtain ⟨a1, a2⟩ := hmean ρ₂ (by linarith) le_rfl
      have a3 := (mean_split (ω := ω) hZm (bn.sub (BM.const ρ₂)) a1).2
      have a4 := abs_setIntegral_le (P := ω) (bn.sub (BM.const ρ₂)) (hZm 0 (measurableSet_singleton 2)) hv d2
      have a5 := mul_le_mul_of_nonneg_left (not_le.1 h1).le (show 0 ≤ nmax d + ρ₂ by linarith)
      rw [a2] at a3
      have a6 := tri ρ₂
      have a7 : |∫ X in {X | Z X 0 = 2}, (nn l r X 0 - ρ₂) ∂ω| ≤ v := a4
      linarith
  · left
    obtain ⟨a1, a2⟩ := hmean ρ₁ h0 h12.le
    have a3 := (mean_split (ω := ω) hZm (bn.sub (BM.const ρ₁)) a1).1
    have a4 := abs_setIntegral_le (P := ω) (bn.sub (BM.const ρ₁)) (hZm 0 (measurableSet_singleton 1)) hv d1
    have a5 := mul_le_mul_of_nonneg_left (not_le.1 h2).le (show 0 ≤ nmax d + ρ₂ by linarith)
    rw [a2] at a3
    have a6 := tri ρ₁
    have a7 : |∫ X in {X | Z X 0 = 1}, (nn l r X 0 - ρ₁) ∂ω| ≤ v := a4
    linarith

end

end VdW
