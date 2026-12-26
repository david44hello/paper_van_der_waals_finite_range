-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.MainLower
public import VanDerWaals.Proofs.ScalarProof

/-!
# Preparations for the gap proposition

The function `W` near a nondegenerate kink, the scaling of the attraction, and inequalities for mean values.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace VdW

variable {d : ℕ}

/-! ## The scalar function `W` -/

/-- The free energy is admissible for the scalar theory. -/
lemma admissible_freeEnergy (hd : 1 ≤ d) (ha : FreeEnergyAdmissible d) {φ : Pt d → ℝ} {r : ℝ}
    (hφ : IsShortForce φ r) : Admissible (freeEnergy φ) (rhoCP d) := by
  obtain ⟨h1, -, h3, h4, h5, h6, h7, h8, h9⟩ := ha hd φ r hφ
  exact ⟨h1, h3, h4, h5, h6, h7, h8, h9⟩

/-- `W` is the coercion of `wR` where the free energy is finite. -/
lemma W_coe {φ : Pt d → ℝ} {R : ℝ} (h : Admissible (freeEnergy φ) R) (α μ : ℝ) {ρ : ℝ} (hρ : freeEnergy φ ρ < ⊤) :
    W φ α μ ρ = ((wR φ α μ ρ : ℝ) : EReal) := by
  have h1 := h.Wv_coe α μ hρ
  rw [show W φ α μ ρ = Wv (freeEnergy φ) α μ ρ from rfl, h1, wR,
    show pvdW φ α μ = pv (freeEnergy φ) α μ from rfl]
  congr 1
  ring

/-- The facts on a nondegenerate kink in terms of the real function `wR`. -/
lemma kink_facts {φ : Pt d → ℝ} {R α μs ρ₁ ρ₂ : ℝ} (h : Admissible (freeEnergy φ) R)
    (hk : IsNondegenerateKink φ α μs ρ₁ ρ₂) :
    0 ≤ ρ₁ ∧ ρ₁ < ρ₂ ∧ freeEnergy φ ρ₁ < ⊤ ∧ freeEnergy φ ρ₂ < ⊤ ∧ wR φ α μs ρ₁ = 0 ∧ wR φ α μs ρ₂ = 0 ∧
      ∃ c > 0, ∀ ρ : ℝ, freeEnergy φ ρ < ⊤ → c * min ((ρ - ρ₁) ^ 2) ((ρ - ρ₂) ^ 2) ≤ wR φ α μs ρ := by
  have hk' : KinkWith (freeEnergy φ) α μs ρ₁ ρ₂ := ⟨hk.kink, hk.least, hk.greatest⟩
  obtain ⟨h0, h12, -, -⟩ := scalarBasic _ _ h α μs ρ₁ ρ₂ hk'
  have hz : ∀ ρ, W φ α μs ρ = 0 → freeEnergy φ ρ < ⊤ ∧ wR φ α μs ρ = 0 := by
    intro ρ hρ
    have h1 : freeEnergy φ ρ < ⊤ := by
      by_contra hc
      have h2 : W φ α μs ρ = ⊤ := Admissible.Wv_top (a := freeEnergy φ) hc
      rw [h2] at hρ
      exact absurd hρ (by simp)
    refine ⟨h1, ?_⟩
    rw [W_coe h α μs h1] at hρ
    exact_mod_cast hρ
  obtain ⟨a1, b1⟩ := hz ρ₁ hk.least.1
  obtain ⟨a2, b2⟩ := hz ρ₂ hk.greatest.1
  refine ⟨h0, h12, a1, a2, b1, b2, ?_⟩
  obtain ⟨c, hc, hq⟩ := hk.quad
  refine ⟨c, hc, fun ρ hρ => ?_⟩
  have h3 := hq ρ
  rw [W_coe h α μs hρ, EReal.coe_le_coe_iff, sq_abs, sq_abs] at h3
  exact h3

/-! ## The force `t J` -/

lemma jj_smul (J : Pt d → ℝ) (t δ : ℝ) (k : Site d) : jj (fun x => t * J x) δ k = t * jj J δ k := by
  rw [jj, jj, integral_const_mul]

lemma eb_kac_smul (J : Pt d → ℝ) (t γ l : ℝ) (X Y : Conf d) (b b' : Site d) :
    eb (kac (fun x => t * J x) γ) l X Y b b' = t * eb (kac J γ) l X Y b b' := by
  classical
  simp only [eb, cross, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · simp
  · simp only [kac]; ring

/-! ## Inequalities for mean values -/

/-- The weighted mean value has the smallest mean square distance. -/
lemma sq_sub_mean_le {ι : Type*} (F : Finset ι) {j : ι → ℝ} {α : ℝ} (hj : ∀ k ∈ F, 0 ≤ j k) (hα : 0 < α)
    (hs : ∑ k ∈ F, j k = α) (x : ℝ) (y : ι → ℝ) :
    α * (x - α⁻¹ * ∑ k ∈ F, j k * y k) ^ 2 ≤ ∑ k ∈ F, j k * (x - y k) ^ 2 := by
  set m := α⁻¹ * ∑ k ∈ F, j k * y k with hm
  have h1 : ∑ k ∈ F, j k * y k = α * m := by rw [hm]; field_simp
  have h2 : 0 ≤ ∑ k ∈ F, j k * (y k - m) ^ 2 :=
    Finset.sum_nonneg fun k hk => mul_nonneg (hj k hk) (sq_nonneg _)
  have h3 : ∑ k ∈ F, j k * (x - y k) ^ 2 = ∑ k ∈ F, j k * (y k - m) ^ 2
      + ((x - m) ^ 2 * ∑ k ∈ F, j k - 2 * (x - m) * ((∑ k ∈ F, j k * y k) - m * ∑ k ∈ F, j k)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h3, h1, hs]
  nlinarith

section

variable {Ω : Type} [MeasurableSpace Ω]

lemma BM.indicator {f : Ω → ℝ} (hf : BM f) {T : Set Ω} (hT : MeasurableSet T) : BM (T.indicator f) := by
  obtain ⟨h1, K, hK⟩ := hf
  refine ⟨h1.indicator hT, K, fun w => ?_⟩
  by_cases h : w ∈ T
  · rw [indicator_of_mem h]; exact hK w
  · rw [indicator_of_notMem h, abs_zero]; exact (abs_nonneg _).trans (hK w)

/-- The inequality of Cauchy and Schwarz for the integral over an event. -/
lemma abs_setIntegral_le {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : BM g) {T : Set Ω}
    (hT : MeasurableSet T) {v : ℝ} (hv : 0 ≤ v) (h : ∫ w in T, g w ^ 2 ∂P ≤ v ^ 2) : |∫ w in T, g w ∂P| ≤ v := by
  have h1 : ∫ w, T.indicator g w ∂P = ∫ w in T, g w ∂P := integral_indicator hT
  have h2 : ∫ w, T.indicator g w ^ 2 ∂P = ∫ w in T, g w ^ 2 ∂P := by
    rw [← integral_indicator hT]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ T <;> simp [hw]
  have hb := hg.indicator hT
  set m := ∫ w, T.indicator g w ∂P with hm
  have h3 : 0 ≤ ∫ w, (T.indicator g w - m) ^ 2 ∂P := integral_nonneg fun w => sq_nonneg _
  have h4 : ∫ w, (T.indicator g w - m) ^ 2 ∂P = ∫ w, T.indicator g w ^ 2 ∂P - m ^ 2 := by
    have e : ∀ w, (T.indicator g w - m) ^ 2 = T.indicator g w ^ 2 - 2 * m * T.indicator g w + m ^ 2 := fun w => by ring
    simp_rw [e]
    rw [integral_add (((hb.pow 2).sub ((BM.const (2 * m)).mul hb)).integrable P) ((BM.const (m ^ 2)).integrable P),
      integral_sub ((hb.pow 2).integrable P) (((BM.const (2 * m)).mul hb).integrable P), integral_const_mul, ← hm]
    simp; ring
  rw [← h1]
  exact abs_le_of_sq_le_sq (by linarith) hv

/-- The integral of a function with values in `[0, K]` over an event. -/
lemma setIntegral_bounds {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : BM g) {T : Set Ω}
    (hT : MeasurableSet T) {K : ℝ} (h0 : ∀ w, 0 ≤ g w) (h1 : ∀ w, g w ≤ K) :
    0 ≤ ∫ w in T, g w ∂P ∧ ∫ w in T, g w ∂P ≤ K * P.real T := by
  refine ⟨setIntegral_nonneg hT fun w _ => h0 w, ?_⟩
  have h2 := setIntegral_mono_on (μ := P) (s := T) (hg.integrable P).integrableOn
    ((BM.const K).integrable P).integrableOn hT fun w _ => h1 w
  refine h2.trans (le_of_eq ?_)
  rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- The integral of the product of a function and the indicator functions of two blocks. -/
lemma setIntegral_ind₂ {P : Measure Ω} {z : Ω → Site d → Fin 3} (hz : ∀ b, Measurable fun w => z w b) (i i' : Fin 3)
    (b b' : Site d) (f : Ω → ℝ) :
    ∫ w in {w | z w b = i ∧ z w b' = i'}, f w ∂P = ∫ w, ind z i b w * ind z i' b' w * f w ∂P := by
  have hm : MeasurableSet {w | z w b = i ∧ z w b' = i'} :=
    (hz b (measurableSet_singleton i)).inter (hz b' (measurableSet_singleton i'))
  rw [← integral_indicator hm]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  by_cases h : z w b = i <;> by_cases h' : z w b' = i' <;> simp [ind, indicator_apply, h, h']

lemma ind_sum (z : Ω → Site d → Fin 3) (b : Site d) (w : Ω) : ind z 0 b w + ind z 1 b w + ind z 2 b w = 1 := by
  have h5 : z w b = 0 ∨ z w b = 1 ∨ z w b = 2 := by
    generalize z w b = y; fin_cases y <;> simp
  rcases h5 with h5 | h5 | h5 <;> simp [ind, h5]

end

/-! ## The density and the coarse density -/

/-- The factor `(l+r)^d / l^d` is `1 + O(1/l)`. -/
lemma abs_sub_le_of_mul_pow (hd : 1 ≤ d) {r l N q x : ℝ} (hr : 0 ≤ r) (hl : 1 ≤ l) (hx : 0 ≤ x) (hxN : x ≤ N)
    (h : q * l ^ d = (l + r) ^ d * x) : |q - x| ≤ d * r * (1 + r) ^ (d - 1) * N / l := by
  have hl0 : 0 < l := by linarith
  obtain ⟨h1, h2⟩ := add_pow_sub_le hd hr hl
  have h3 : l ^ d = l ^ (d - 1) * l := by rw [← pow_succ, Nat.sub_add_cancel hd]
  have h4 : 0 < l ^ (d - 1) := by positivity
  have h5 : (q - x) * l ^ d = ((l + r) ^ d - l ^ d) * x := by rw [sub_mul, h]; ring
  have h6 : 0 ≤ q - x := by
    by_contra hc
    have h7 : (q - x) * l ^ d < 0 := mul_neg_of_neg_of_pos (not_le.1 hc) (by positivity)
    rw [h5] at h7
    exact absurd (mul_nonneg h1 hx) (not_le.2 h7)
  rw [abs_of_nonneg h6, le_div_iff₀ hl0]
  have h8 : ((l + r) ^ d - l ^ d) * x ≤ (d * r * (1 + r) ^ (d - 1) * l ^ (d - 1)) * N :=
    mul_le_mul h2 hxN hx (by positivity)
  rw [← h5, h3] at h8
  refine le_of_mul_le_mul_right ?_ h4
  linarith

lemma num_eq_nn {l r : ℝ} (hl : 0 < l) (hr : 0 ≤ r) (X : Conf d) (b : Site d) : num l X b = (l + r) ^ d * nn l r X b := by
  have : (l + r) ^ d ≠ 0 := by positivity
  rw [nn]; field_simp

end VdW
