-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.GapProof4

/-!
# The density of the walls if both types of domains have a positive probability
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace VdW

variable {d : ℕ}

/-- The bound for the density `σ` of the visible walls if both types of domains have a positive probability. -/
theorem walls_bound (hd : 1 ≤ d) (hS : SplitEntropy d) (hB : BlockEntropy d) (hG : GlueBound d) (hJJ : JJFacts d)
    (hBM : BlockMeans d) {φ J : Pt d → ℝ} {r : ℝ} (hφ : IsShortForce φ r) (hJ : IsLongForce J) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t γ l μs μ δ ρ₁ ρ₂ c₃ Cz σ v θ a : ℝ) (D : ℕ) (e : Site d → ℝ) (E : ℝ) (ω : Measure (Conf d))
      (Z : Conf d → Site d → Fin 3) (B : Set (Conf d)),
      BlkData φ J r t γ l μ δ D e E ω → |μ| ≤ M → |ρ₁| ≤ M → |ρ₂| ≤ M →
      (∀ ρ, freeEnergy φ ρ < ⊤ → 0 ≤ wR φ (∫ x, J x) μs ρ) →
      CutData φ J r μs ρ₁ ρ₂ c₃ Cz δ l D ω Z σ B →
      pvdW φ (∫ x, J x) μs - pressure (pot φ (fun x => t * J x) γ) μ ≤ a → 0 ≤ a →
      0 ≤ v →
      Cz * ∫ X, wp φ J μs δ l r D X 0 ∂ω + Cz * Real.exp (-(c₃ / 32) * l ^ d) ≤ v ^ 2 →
      0 < θ → θ ≤ ω.real {X | Z X 0 = 1} → θ ≤ ω.real {X | Z X 0 = 2} →
      3 / 4 * (c₃ * σ) ≤ (c₃ / 16 + (a + |μ - μs| * nmax d + |t - 1| * (∫ x, J x) * nmax d ^ 2 / 2
        + |t - 1| * (∫ x, J x) * nmax d ^ 2 / 4 + (E + C * ((1 + Real.log l) / l)) + Cz / l ^ d
        + C * (v + E + 1 / l) / θ ^ 3)) * σ := by
  obtain ⟨C₁, hC₁, hmain⟩ := main_lower hd hφ hJ M
  obtain ⟨C₀, hC₀, hblock⟩ := hB hd φ r hφ
  obtain ⟨BJ, hBJ⟩ := hJ.bounded
  have hBJ0 : 0 ≤ BJ := (hJ.nonneg 0).trans (hBJ 0)
  obtain ⟨C₂, hC₂, hglue⟩ := hG hd φ r (2 * BJ) M hφ
  refine ⟨C₁ + C₀ + 2 * C₂, by positivity, ?_⟩
  intro t γ l μs μ δ ρ₁ ρ₂ c₃ Cz σ v θ a D e E ω Z B h hμ hρ₁ hρ₂ hW hc hp ha hv hv2 hθ hθ₁ hθ₂
  haveI := h.hω.prob
  have hr : 0 ≤ r := by linarith [hφ.one_le]
  have hj := jData hd hJJ hJ h.hδ h.hD
  have hα := hj.pos
  have hl1 : 1 ≤ l := by linarith [h.hl]
  have hl0 : 0 < l := by linarith
  have hld : 0 < l ^ d := by positivity
  have hZ := hc.part
  have hZm := hZ.meas
  have hσ0 := hc.σ0
  have hE0 : 0 ≤ E := (Finset.sum_nonneg fun k _ => h.he k).trans h.heE
  have hD' : 1 / (l * γ) + 1 ≤ D := by rw [h.hlγ]; exact h.hD
  set J' : Pt d → ℝ := fun x => t * J x with hJ'
  set P := pressure (pot φ J' γ) μ with hP
  -- the bound of the gluing step for the two types
  have hg : ∀ (i : Fin 3) (ρ : ℝ), |ρ| ≤ M → 0 < ω.real {X | Z X 0 = i} →
      (∀ k ∈ near d D, ω.real {X | Z X 0 = i ∧ Z X k ≠ i} ≤ σ) →
      ∫ X in {X | Z X 0 = i}, (nn l r X 0 - ρ) ^ 2 ∂ω ≤ v ^ 2 → ∀ η > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀,
      domEnt ω l Z i K ≤ (K : ℝ) ^ d * ((ω.real {X | Z X 0 = i} * P * l ^ d
          - l ^ d * (∫ x, J' x) * ∫ X, ind Z i 0 X * (ρ * nn l r X 0 - ρ ^ 2 / 2) ∂ω
          - μ * ∫ X, ind Z i 0 X * num l X 0 ∂ω
          + (1 / 2) * ∑ k ∈ near d D, ∫ X, ind Z i 0 X * ind Z i k X * resid φ J' γ l r ρ X k ∂ω
          + C₂ * l ^ d * (v + E + 1 / l) * σ / ω.real {X | Z X 0 = i} ^ 3) + η) := by
    intro i ρ hρ hθi hcut hsq η hη
    obtain ⟨K₀, hK₀⟩ := hglue J' γ μ l ρ _ σ v D e E ω Z i (hJ.smul h.ht)
      (fun x => mul_le_mul h.ht2 (hBJ x) (hJ.nonneg x) (by norm_num)) h.hγ h.hγ1 hμ h.hl h.hrl (by rw [h.hlγ]; exact h.hδ1)
      hρ hD' h.he h.heE (fun X Y b k _ => h.hkac X Y b k) h.hω h.hrel hZ rfl hθi hσ0 hcut hv hsq η hη
    refine ⟨K₀, fun K hK => (hK₀ K hK).trans (le_of_eq ?_)⟩
    rw [setIntegral_ind hZm, setIntegral_ind hZm]
    simp only [setIntegral_ind₂ hZm]
    rfl
  have hg1 := hg 1 ρ₁ hρ₁ (hθ.trans_le hθ₁) (fun k hk => (hc.cut k hk).1) (hc.dens1.trans hv2)
  have hg2 := hg 2 ρ₂ hρ₂ (hθ.trans_le hθ₂) (fun k hk => (hc.cut k hk).2) (hc.dens2.trans hv2)
  -- the entropy per block
  have hent := limit_blocks hd (x := l ^ d * (1 - (relDens ω).toReal)) (a := (c₃ / 16 * l ^ d + Cz) * σ) (b := Cz)
    (y₀ := ∫ X, ind Z 0 0 X * ((1 / 2) * eb φ l X X 0 0 - (l + r) ^ d * (freeEnergy φ (nn l r X 0)).toReal
            + C₀ * Real.log l) ∂ω)
    (y₁ := _) (y₂ := _) (fun η hη => by
      obtain ⟨K₁, hK₁⟩ := hg1 η hη
      obtain ⟨K₂, hK₂⟩ := hg2 η hη
      refine ⟨max K₁ K₂, fun K hK hK1 => ?_⟩
      have a1 := hS hd ω l Z K h.hω h.hrel hl0 hZm
      have a2 := hc.ent K hK1
      have a3 := (hblock ω l Z 0 K h.hω h.hrel h.hl h.hrl hZ).2
      rw [setIntegral_ind hZm] at a3
      have a4 := hK₁ K ((le_max_left _ _).trans hK)
      have a5 := hK₂ K ((le_max_right _ _).trans hK)
      rw [← mul_assoc]
      exact a1.trans (add_le_add (add_le_add (add_le_add a2 a3) a4) a5))
  have key := hmain t γ l μs μ ρ₁ ρ₂ C₀ E _ _ _ D e ω Z h.ht h.ht2 h.hγ h.hγ1 hl1 h.hrl hμ hC₀ hD' h.he h.heE hJJ hBM
    h.hkac h.hω hZ h.heq hc.no12 hent
  simp only [h.hlγ, hJ', jj_smul] at key
  -- the two sides
  have hL := inner_lower h hr hj hW hc
  have hU := surface_upper h hj hc
  have hsplit : ∑ k ∈ near d D, t * jj J δ k * ((1 / 4) * ∫ X, ind Z 0 0 X * ind Z 0 k X * (nn l r X 0 - nn l r X k) ^ 2 ∂ω
          - (1 / 2) * ∫ X, ind Z 1 0 X * ind Z 0 k X * (nn l r X 0 - ρ₁) ^ 2 ∂ω
          - (1 / 2) * ∫ X, ind Z 2 0 X * ind Z 0 k X * (nn l r X 0 - ρ₂) ^ 2 ∂ω)
      = ∑ k ∈ near d D, t * jj J δ k * ((1 / 4) * ∫ X, ind Z 0 0 X * ind Z 0 k X * (nn l r X 0 - nn l r X k) ^ 2 ∂ω)
        - ∑ k ∈ near d D, t * jj J δ k * ((1 / 2) * ∫ X, ind Z 1 0 X * ind Z 0 k X * (nn l r X 0 - ρ₁) ^ 2 ∂ω
          + (1 / 2) * ∫ X, ind Z 2 0 X * ind Z 0 k X * (nn l r X 0 - ρ₂) ^ 2 ∂ω) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit, ← add_sub_assoc] at key
  set θ₀ := ω.real {X | Z X 0 = 0} with hθ₀
  have hθ0 : 0 ≤ θ₀ := measureReal_nonneg
  have i0 : ∫ X, ind Z 0 0 X ∂ω = θ₀ := integral_ind hZm 0 0
  have bi := BM.ind hZm 0 0
  have bn := BM_nn (r := r) hl1 (0 : Site d)
  have hN := nmax_pos (d := d)
  have m1 : 0 ≤ ∫ X, ind Z 0 0 X * nn l r X 0 ∂ω :=
    integral_nonneg fun X => mul_nonneg (ind_nonneg Z 0 0 X) (nn_nonneg hl0.le hr X 0)
  have m2 : ∫ X, ind Z 0 0 X * nn l r X 0 ∂ω ≤ nmax d * θ₀ := by
    rw [← i0, ← integral_const_mul]
    refine integral_mono ((bi.mul bn).integrable ω) (((BM.const (nmax d)).mul bi).integrable ω) fun X => ?_
    simp only
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (nn_le hl1 hr X 0) (ind_nonneg Z 0 0 X)
  have m3 : 0 ≤ ∫ X, ind Z 0 0 X * nn l r X 0 ^ 2 ∂ω :=
    integral_nonneg fun X => mul_nonneg (ind_nonneg Z 0 0 X) (sq_nonneg _)
  have m4 : ∫ X, ind Z 0 0 X * nn l r X 0 ^ 2 ∂ω ≤ nmax d ^ 2 * θ₀ := by
    rw [← i0, ← integral_const_mul]
    refine integral_mono ((bi.mul (bn.pow 2)).integrable ω) (((BM.const (nmax d ^ 2)).mul bi).integrable ω) fun X => ?_
    simp only
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (nn_nonneg hl0.le hr X 0) (nn_le hl1 hr X 0) 2) (ind_nonneg Z 0 0 X)
  have n1 : (μ - μs) * ∫ X, ind Z 0 0 X * nn l r X 0 ∂ω ≤ |μ - μs| * nmax d * θ₀ := by
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self _) m2 m1 (abs_nonneg _)
  have n2 : (t - 1) * (∫ x, J x) / 2 * ∫ X, ind Z 0 0 X * nn l r X 0 ^ 2 ∂ω
      ≤ |t - 1| * (∫ x, J x) * nmax d ^ 2 / 2 * θ₀ := by
    have n3 : (t - 1) * ((∫ x, J x) * ∫ X, ind Z 0 0 X * nn l r X 0 ^ 2 ∂ω) ≤ |t - 1| * ((∫ x, J x) * (nmax d ^ 2 * θ₀)) :=
      mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_left m4 hα.le) (mul_nonneg hα.le m3) (abs_nonneg _)
    linarith
  -- the errors
  have hlog := Real.log_nonneg hl1
  have herr := mul_le_mul_of_nonneg_right (error_div hd hl1 hC₁ hC₀) hθ0
  have herr' : ((C₁ + C₀) * ((1 + Real.log l) / l)) ≤ (C₁ + C₀ + 2 * C₂) * ((1 + Real.log l) / l) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have herr2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left herr' hld.le) hθ0
  have hgl : ∀ θ' : ℝ, θ ≤ θ' → C₂ * l ^ d * (v + E + 1 / l) * σ / θ' ^ 3 ≤ l ^ d * (C₂ * (v + E + 1 / l) / θ ^ 3 * σ) := by
    intro θ' hθ'
    have h1 : 0 ≤ C₂ * l ^ d * (v + E + 1 / l) * σ := by positivity
    refine (div_le_div_of_nonneg_left h1 (by positivity) (pow_le_pow_left₀ hθ.le hθ' 3)).trans (le_of_eq ?_)
    ring
  have hg1' := hgl _ hθ₁
  have hg2' := hgl _ hθ₂
  have hg3 : 2 * (C₂ * (v + E + 1 / l) / θ ^ 3 * σ) ≤ (C₁ + C₀ + 2 * C₂) * (v + E + 1 / l) / θ ^ 3 * σ := by
    have h1 : 0 ≤ (C₁ + C₀) * (v + E + 1 / l) / θ ^ 3 * σ := by positivity
    have h2 : (C₁ + C₀ + 2 * C₂) * (v + E + 1 / l) / θ ^ 3 * σ = 2 * (C₂ * (v + E + 1 / l) / θ ^ 3 * σ)
      + (C₁ + C₀) * (v + E + 1 / l) / θ ^ 3 * σ := by ring
    linarith
  have hg3' := mul_le_mul_of_nonneg_left hg3 hld.le
  refine final_algebra (ld := l ^ d) (θ₀ := θ₀) (A₁ := (μ - μs) * ∫ X, ind Z 0 0 X * nn l r X 0 ∂ω)
    (a₂ := (t - 1) * (∫ x, J x) / 2 * ∫ X, ind Z 0 0 X * nn l r X 0 ^ 2 ∂ω)
    hld hc.zero hθ0 hL hU hc.pay hp n1 n2 (by positivity) ?_
  refine key.trans ?_
  linarith

end VdW
