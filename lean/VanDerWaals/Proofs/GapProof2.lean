-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.GapProof1

/-!
# The energy of all blocks

The main lower bound for the constant partition: in an equilibrium state near the kink the mean value of `w'` is small.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace VdW

variable {d : ℕ}

/-- Blocks of side `l` with `l γ = δ`, the error of the block approximation, and a state with the equation of an equilibrium state. -/
structure BlkData (φ J : Pt d → ℝ) (r t γ l μ δ : ℝ) (D : ℕ) (e : Site d → ℝ) (E : ℝ) (ω : Measure (Conf d)) : Prop where
  ht : 0 < t
  ht2 : t ≤ 2
  hγ : 0 < γ
  hγ1 : γ ≤ 1
  hl : 2 ≤ l
  hrl : r ≤ l
  hδ : 0 < δ
  hδ1 : δ ≤ 1
  hlγ : l * γ = δ
  hD : 1 / δ + 1 ≤ D
  he : ∀ k, 0 ≤ e k
  heE : ∑ k ∈ near d D, e k ≤ E
  hkac : ∀ X Y : Conf d, ∀ b k : Site d, |eb (kac (fun x => t * J x) γ) l X Y b (b + k)
        - l ^ d * jj (fun x => t * J x) (l * γ) k * nn l r X b * nn l r Y (b + k)| ≤ l ^ d * e k
  hω : IsState ω
  hrel : relDens ω ≠ ∞
  heq : energyDensity (pot φ (fun x => t * J x) γ) ω - μ * density ω - (1 - (relDens ω).toReal)
        = -pressure (pot φ (fun x => t * J x) γ) μ
  hfin : ∀ᵐ X ∂ω, freeEnergy φ (nn l r X 0) < ⊤

/-- The partition with the value `0` for all blocks. -/
def Zz : Conf d → Site d → Fin 3 := fun _ _ => 0

lemma partition_Zz (l : ℝ) : Partition l (Zz (d := d)) := ⟨fun _ => measurable_const, fun _ _ _ => rfl⟩

lemma ind_Zz0 (b : Site d) (X : Conf d) : ind Zz 0 b X = 1 := by simp [ind, Zz]
lemma ind_Zz1 (b : Site d) (X : Conf d) : ind Zz 1 b X = 0 := by simp [ind, Zz]
lemma ind_Zz2 (b : Site d) (X : Conf d) : ind Zz 2 b X = 0 := by simp [ind, Zz]

lemma patEntropy_Zz (ω : Measure (Conf d)) [IsProbabilityMeasure ω] (K : ℕ) : patEntropy ω Zz K = 0 := by
  rw [patEntropy]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases h : ∀ b, (0 : Fin 3) = z b
  · have : {w : Conf d | ∀ b, Zz w (boxSite b) = z b} = univ := by ext w; simpa [Zz] using h
    rw [this]; simp
  · have : {w : Conf d | ∀ b, Zz w (boxSite b) = z b} = ∅ := by ext w; simpa [Zz] using h
    rw [this]; simp

/-- The error terms of the order `l^{d-1}` and `log l`, divided by `l^d`. -/
lemma error_div (hd : 1 ≤ d) {l C C₀ : ℝ} (hl : 1 ≤ l) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) :
    C * l ^ (d - 1) + C₀ * Real.log l ≤ l ^ d * ((C + C₀) * ((1 + Real.log l) / l)) := by
  have hl0 : 0 < l := by linarith
  have h3 : l ^ d = l ^ (d - 1) * l := by rw [← pow_succ, Nat.sub_add_cancel hd]
  have h1 : l ^ d * ((C + C₀) * ((1 + Real.log l) / l)) = l ^ (d - 1) * ((C + C₀) * (1 + Real.log l)) := by
    rw [h3]; field_simp
  have h2 : 1 ≤ l ^ (d - 1) := one_le_pow₀ hl
  have h4 := Real.log_nonneg hl
  rw [h1]
  have h5 : C₀ * Real.log l ≤ l ^ (d - 1) * (C₀ * Real.log l) := le_mul_of_one_le_left (by positivity) h2
  have h6 : 0 ≤ l ^ (d - 1) * (C * Real.log l) := by positivity
  have h7 : 0 ≤ l ^ (d - 1) * C₀ := by positivity
  nlinarith

/-- The main lower bound for the constant partition. -/
theorem step_one (hd : 1 ≤ d) (hS : SplitEntropy d) (hB : BlockEntropy d) (hJJ : JJFacts d) (hBM : BlockMeans d)
    {φ J : Pt d → ℝ} {r : ℝ} (hφ : IsShortForce φ r) (hJ : IsLongForce J) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t γ l μs μ δ : ℝ) (D : ℕ) (e : Site d → ℝ) (E : ℝ) (ω : Measure (Conf d)),
      BlkData φ J r t γ l μ δ D e E ω → |μ| ≤ M →
      ∫ X, wR φ (∫ x, J x) μs (nn l r X 0) ∂ω
        + ∑ k ∈ near d D, t * jj J δ k * ((1 / 4) * ∫ X, (nn l r X 0 - nn l r X k) ^ 2 ∂ω)
      ≤ pvdW φ (∫ x, J x) μs - pressure (pot φ (fun x => t * J x) γ) μ + (μ - μs) * ∫ X, nn l r X 0 ∂ω
        + (t - 1) * (∫ x, J x) / 2 * ∫ X, nn l r X 0 ^ 2 ∂ω + E + C * ((1 + Real.log l) / l) := by
  obtain ⟨C₁, hC₁, hmain⟩ := main_lower hd hφ hJ M
  obtain ⟨C₀, hC₀, hblock⟩ := hB hd φ r hφ
  refine ⟨C₁ + C₀, by positivity, ?_⟩
  intro t γ l μs μ δ D e E ω h hμ
  haveI := h.hω.prob
  have hl1 : 1 ≤ l := by linarith [h.hl]
  have hl0 : 0 < l := by linarith
  have hld : 0 < l ^ d := by positivity
  have hZ := partition_Zz (d := d) l
  have hsplit := hS hd ω l Zz 1 h.hω h.hrel hl0 hZ.meas
  have b0 := (hblock ω l Zz 0 1 h.hω h.hrel h.hl h.hrl hZ).2
  have b1 := (hblock ω l Zz 1 1 h.hω h.hrel h.hl h.hrl hZ).2
  have b2 := (hblock ω l Zz 2 1 h.hω h.hrel h.hl h.hrl hZ).2
  have s0 : {X : Conf d | Zz X 0 = 0} = univ := by ext; simp [Zz]
  have s1 : {X : Conf d | Zz X 0 = 1} = ∅ := by ext; simp [Zz]
  have s2 : {X : Conf d | Zz X 0 = 2} = ∅ := by ext; simp [Zz]
  rw [s0] at b0
  rw [s1] at b1
  rw [s2] at b2
  simp only [Nat.cast_one, one_pow, one_mul, Measure.restrict_univ, Measure.restrict_empty, integral_zero_measure] at b0 b1 b2 hsplit
  rw [patEntropy_Zz] at hsplit
  have hno : ∀ k ∈ near d D, ∀ᵐ X ∂ω, ¬ (Zz X 0 = 1 ∧ Zz X k = 2) ∧ ¬ (Zz X 0 = 2 ∧ Zz X k = 1) := fun k _ =>
    Eventually.of_forall fun X => by simp [Zz]
  have hD' : 1 / (l * γ) + 1 ≤ D := by rw [h.hlγ]; exact h.hD
  have key := hmain t γ l μs μ 0 0 C₀ E 0 0 0 D e ω Zz h.ht h.ht2 h.hγ h.hγ1 hl1 h.hrl hμ hC₀ hD' h.he h.heE hJJ hBM
    h.hkac h.hω hZ h.heq hno (by
      rw [s1, s2]
      simp only [ind_Zz0, ind_Zz1, ind_Zz2, one_mul, zero_mul, integral_zero, mul_zero, measureReal_empty,
        Finset.sum_const_zero, sub_zero, add_zero, zero_add]
      linarith)
  rw [s0] at key
  simp only [ind_Zz0, ind_Zz1, ind_Zz2, one_mul, zero_mul, integral_zero, mul_zero, sub_zero, add_zero,
    probReal_univ, mul_one, h.hlγ, jj_smul] at key
  have hE := error_div hd hl1 hC₁ hC₀
  refine le_of_mul_le_mul_left ?_ hld
  refine key.trans ?_
  linarith

end VdW
