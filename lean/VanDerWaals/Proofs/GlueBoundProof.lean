-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.GlueLimit

/-!
# The gluing step: Proposition 4.2 of the paper
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace VdW.Glue

variable {d : ℕ}

/-- The variational inequality with the mean values of the energy, the number of particles and the cut blocks. -/
lemma glue_mean {φ J : Pt d → ℝ} {r γ μ l C₁ σ p t : ℝ} {ω : Measure (Conf d)} {Z : Conf d → Site d → Fin 3} {i : Fin 3}
    {m K : ℕ} (hω : IsState ω) (hφ : IsShortForce φ r) (hJ : IsLongForce J) (hγ : 0 < γ) (hl : 2 ≤ l) (hZ : Partition l Z)
    (hC : 0 ≤ C₁) (h0 : 0 < ω.real (cov Z i 0)) (hσ : ∀ k ∈ near d 1, ω.real (cov Z i 0 \ cov Z i k) ≤ σ)
    (h : t ≤ p + ∫ X, ((1 / 2) * ∑ b ∈ latBox d K, ∑ b' ∈ latBox d K, glueE φ J γ l Z i X b b'
        - μ * ∑ b ∈ latBox d K, glueN l Z i X b
        + C₁ * l ^ (d - 1) * ∑ b ∈ latBox d K, {X | isCut Z i K X b}.indicator (fun _ => (1:ℝ)) X)
      ∂(Measure.pi fun _ : Fin m => ω)) :
    t ≤ p + ((1 / 2) * ∑ b ∈ latBox d K, ∑ b' ∈ latBox d K,
          ∫ X, glueE φ J γ l Z i X 0 (b' - b) ∂(Measure.pi fun _ : Fin m => ω)
        - μ * ((K : ℝ) ^ d * ((∑ j ∈ Finset.range m, (1 - ω.real (cov Z i 0)) ^ j) * ∫ X in cov Z i 0, num l X 0 ∂ω))
        + C₁ * l ^ (d - 1) * ((K : ℝ) ^ d * (3 ^ d * (2 * σ / ω.real (cov Z i 0))))) := by
  haveI := hω.prob
  have hE := fun b b' => BM_glueE (m := m) hφ hJ hγ hl hZ i b b'
  have hN := fun b => BM_glueN (m := m) hl hZ i b
  have hc := fun b => mean_cut (m := m) hω hZ i K b h0 hσ
  have hI := fun b => (BM.const (Ω := Fin m → Conf d) (1:ℝ)).indicator (hc b).1
  have b1 := (BM.const (Ω := Fin m → Conf d) (1 / 2)).mul
    (BM.sum (latBox d K) fun b _ => BM.sum (latBox d K) fun b' _ => hE b b')
  have b2 := (BM.const (Ω := Fin m → Conf d) μ).mul (BM.sum (latBox d K) fun b _ => hN b)
  have b3 := (BM.const (Ω := Fin m → Conf d) (C₁ * l ^ (d - 1))).mul (BM.sum (latBox d K) fun b _ => hI b)
  rw [integral_add ((b1.sub b2).integrable _) (b3.integrable _), integral_sub (b1.integrable _) (b2.integrable _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun b _ => (BM.sum (latBox d K) fun b' _ => hE b b').integrable _,
    integral_finsetSum _ fun b _ => (hN b).integrable _, integral_finsetSum _ fun b _ => (hI b).integrable _] at h
  refine h.trans (add_le_add le_rfl (add_le_add (sub_le_sub (le_of_eq ?_) (le_of_eq ?_)) ?_))
  · congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_finsetSum _ fun b' _ => (hE b b').integrable _]
    exact Finset.sum_congr rfl fun b' _ => mean_glueE_shift hω hφ hJ hγ hl hZ i b b'
  · simp_rw [mean_glueN hω hl hZ i]
    rw [Finset.sum_const, card_latBox, nsmul_eq_mul]; push_cast; ring
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : ∀ b ∈ latBox d K, ∫ X, {X | isCut Z i K X b}.indicator (fun _ => (1:ℝ)) X ∂(Measure.pi fun _ : Fin m => ω) ≤
        3 ^ d * (2 * σ / ω.real (cov Z i 0)) := fun b _ => by
      rw [integral_indicator_one _ (hc b).1]; exact (hc b).2
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
    rw [card_latBox, nsmul_eq_mul]; push_cast; ring

/-- The limit for large cubes and then for many copies. -/
lemma two_limits {D : ℕ} {dom : ℕ → ℝ} {g : ℕ → Site d → ℝ} {a : Site d → ℕ → ℝ} {L : Site d → ℝ} {θ p l R μ n c T : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hg0 : ∀ m, ∀ k ∉ near d D, g m k = 0) (hga : ∀ m k, g m k ≤ a k m)
    (haL : ∀ k, Tendsto (a k) atTop (𝓝 (L k)))
    (h : ∀ m K : ℕ, (∑ j ∈ Finset.range m, (1 - θ) ^ j) * dom K ≤ p * (K * l + R) ^ d +
      ((1 / 2) * ∑ b ∈ latBox d K, ∑ b' ∈ latBox d K, g m (b' - b)
        - μ * ((K : ℝ) ^ d * ((∑ j ∈ Finset.range m, (1 - θ) ^ j) * n)) + (K : ℝ) ^ d * c))
    (hT : θ * p * l ^ d + (1 / 2) * ∑ k ∈ near d D, θ * L k - μ * n + θ * c ≤ T) :
    ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, dom K ≤ (K : ℝ) ^ d * (T + ε) := by
  intro ε hε
  set G : ℕ → ℝ := fun m => ∑ j ∈ Finset.range m, (1 - θ) ^ j with hG
  have hGlim : Tendsto G atTop (𝓝 (1 / θ)) := tendsto_geom hθ hθ1
  -- many copies
  have h1 : Tendsto (fun m => (p * l ^ d + (1 / 2) * ∑ k ∈ near d D, a k m - μ * (G m * n) + c) / G m) atTop
      (𝓝 ((p * l ^ d + (1 / 2) * ∑ k ∈ near d D, L k - μ * (1 / θ * n) + c) / (1 / θ))) :=
    (((tendsto_const_nhds.add ((tendsto_finsetSum _ fun k _ => haL k).const_mul _)).sub
      ((hGlim.mul_const n).const_mul μ)).add_const c).div hGlim (by positivity)
  have h2 : (p * l ^ d + (1 / 2) * ∑ k ∈ near d D, L k - μ * (1 / θ * n) + c) / (1 / θ) < T + ε / 2 := by
    rw [← Finset.mul_sum] at hT
    have : (p * l ^ d + (1 / 2) * ∑ k ∈ near d D, L k - μ * (1 / θ * n) + c) / (1 / θ) =
        θ * p * l ^ d + (1 / 2) * (θ * ∑ k ∈ near d D, L k) - μ * n + θ * c := by field_simp
    rw [this]; linarith
  obtain ⟨m, hm, hm1⟩ := ((h1.eventually (gt_mem_nhds h2)).and (eventually_ge_atTop 1)).exists
  have hG1 : 1 ≤ G m := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm1
    simp only [hG, Finset.sum_range_succ', pow_zero]
    have : 0 ≤ ∑ j ∈ Finset.range m', (1 - θ) ^ (j + 1) := Finset.sum_nonneg fun j _ => pow_nonneg (by linarith) _
    linarith
  have hG0 : 0 < G m := by linarith
  rw [div_lt_iff₀ hG0] at hm
  -- large cubes
  have h3 : Tendsto (fun K : ℕ => p * (l + R / K) ^ d + ((1 / 2) * ((∑ b ∈ latBox d K, ∑ b' ∈ latBox d K, g m (b' - b)) / (K : ℝ) ^ d)
        - μ * (G m * n) + c)) atTop (𝓝 (p * l ^ d + ((1 / 2) * ∑ k ∈ near d D, g m k - μ * (G m * n) + c))) := by
    have h4 : Tendsto (fun K : ℕ => l + R / (K : ℝ)) atTop (𝓝 (l + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h4
    exact ((h4.pow d).const_mul p).add ((((tendsto_sum_pairs D (g m) (hg0 m)).const_mul _).sub_const _).add_const c)
  have h5 : p * l ^ d + ((1 / 2) * ∑ k ∈ near d D, g m k - μ * (G m * n) + c) < (T + ε) * G m := by
    have h6 : ∑ k ∈ near d D, g m k ≤ ∑ k ∈ near d D, a k m := Finset.sum_le_sum fun k _ => hga m k
    nlinarith
  obtain ⟨K₀, hK₀⟩ := ((h3.eventually (gt_mem_nhds h5)).and (eventually_ge_atTop 1)).exists_forall_of_atTop
  refine ⟨K₀, fun K hK => ?_⟩
  obtain ⟨h7, h8⟩ := hK₀ K hK
  have hK0 : (0:ℝ) < K := by exact_mod_cast h8
  have hKd : (0:ℝ) < (K : ℝ) ^ d := by positivity
  have h9 := h m K
  have e1 : (K * l + R) ^ d = (K : ℝ) ^ d * (l + R / K) ^ d := by rw [← mul_pow]; congr 1; field_simp
  have h10 := mul_lt_mul_of_pos_left h7 hKd
  have e2 : (K : ℝ) ^ d * (p * (l + R / K) ^ d + ((1 / 2) * ((∑ b ∈ latBox d K, ∑ b' ∈ latBox d K, g m (b' - b)) / (K : ℝ) ^ d)
        - μ * (G m * n) + c)) = p * (K * l + R) ^ d +
      ((1 / 2) * ∑ b ∈ latBox d K, ∑ b' ∈ latBox d K, g m (b' - b) - μ * ((K : ℝ) ^ d * (G m * n)) + (K : ℝ) ^ d * c) := by
    rw [e1]; field_simp
  rw [e2] at h10
  have h11 : G m * dom K ≤ G m * ((K : ℝ) ^ d * (T + ε)) := by
    refine h9.trans (h10.le.trans (le_of_eq ?_)); ring
  exact le_of_mul_le_mul_left h11 hG0

/-- The sum of the errors of all pairs of blocks. -/
lemma error_sum {J : Pt d → ℝ} (hJ : IsLongForce J) {l γ c w v E₁ : ℝ} {D : ℕ} {e : Site d → ℝ} (hl : 2 ≤ l) (hγ : 0 < γ)
    (hD : 1 / (l * γ) + 1 ≤ D) (he : ∑ k ∈ near d D, e k ≤ E₁) :
    ∑ k ∈ near d D, ((if k ∈ near d 1 then c * l ^ (d - 1) else 0) + 3 * (l ^ d * jj J (l * γ) k) * w * v + 3 * (l ^ d * e k)) ≤
      3 ^ d * (c * l ^ (d - 1)) + 3 * (l ^ d * ∫ x, J x) * w * v + 3 * (l ^ d * E₁) := by
  have hl0 : 0 < l := by linarith
  have hD1 : 1 ≤ D := by
    have : (0:ℝ) < 1 / (l * γ) := by positivity
    have : (1:ℝ) ≤ D := by linarith
    exact_mod_cast this
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine add_le_add (add_le_add (le_of_eq ?_) (le_of_eq ?_)) ?_
  · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (near_mono hD1), Finset.sum_const, nsmul_eq_mul]
    congr 1
    simp [near, Fintype.card_piFinset]
  · rw [← sum_jj hJ (by positivity) hD, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  · rw [← Finset.mul_sum, ← Finset.mul_sum]
    gcongr

end VdW.Glue

namespace VdW

open Glue

/-- The gluing step. -/
theorem glueBound (d : ℕ) (h : GlueEntropy d) : GlueBound d := by
  intro hd φ r B M hφ
  obtain ⟨C₁, hC₁, hglue⟩ := h hd φ r B M hφ
  obtain ⟨c, hc, hsurf⟩ := eb_short_le hφ
  set w : ℝ := (d + 2) ^ d + |M| with hw
  have hw0 : 0 ≤ w := by positivity
  refine ⟨3 ^ d * c + 2 * 3 ^ d * C₁ + 2 * (|B| * 2 ^ d) * w + 2, by positivity, ?_⟩
  intro J γ μ l ρ θ σ v D e E₁ ω Z i hJ hB hγ hγ1 hμ hl hrl hlγ hρ hD he hE happ hω hdens hZ hθ hθ0 hσ0 hσ hv0 hv
  haveI := hω.prob
  have hl0 : 0 < l := by linarith
  have hr := hφ.one_le
  have hρ' : |ρ| ≤ |M| := hρ.trans (le_abs_self M)
  have hθ' : θ = ω.real (cov Z i 0) := hθ
  have hθ1 : θ ≤ 1 := by rw [hθ']; exact measureReal_le_one
  have hcov0 : 0 < ω.real (cov Z i 0) := by rw [← hθ']; exact hθ0
  have hD1 : 1 ≤ D := by
    have : (0:ℝ) < 1 / (l * γ) := by positivity
    have : (1:ℝ) ≤ D := by linarith
    exact_mod_cast this
  have hσ' : ∀ k ∈ near d D, ω.real (cov Z i 0 \ cov Z i k) ≤ σ := hσ
  have happ' : ∀ k ≠ (0 : Site d), ∀ X Y : Conf d,
      |eb (kac J γ) l X Y 0 k - l ^ d * jj J (l * γ) k * nn l r X 0 * nn l r Y k| ≤ l ^ d * e k := fun k hk X Y => by
    simpa using happ X Y 0 k hk
  -- the pairs of blocks
  choose a L ha1 ha2 ha3 using fun k => pair_limit (ρ := ρ) (v := v) hω hφ hJ hγ hl hZ i k (he k) hρ' hcov0 (happ' k) hv0 hv
  set H := ∫ X in cov Z i 0, (ρ * nn l r X 0 - ρ ^ 2 / 2) ∂ω with hH
  set R : Site d → ℝ := fun k => ∫ X in cov Z i 0 ∩ cov Z i k, resid φ J γ l r ρ X k ∂ω with hR
  have hpair : ∀ k ∈ near d D, θ * L k ≤ -(2 * (l ^ d * jj J (l * γ) k) * H) + R k +
      σ / θ * ((if k ∈ near d 1 then c * l ^ (d - 1) else 0) + 3 * (l ^ d * jj J (l * γ) k) * w * v + 3 * (l ^ d * e k)) := by
    intro k hk
    have h1 := ha3 k
    rw [← hθ'] at h1
    refine h1.trans (add_le_add le_rfl ?_)
    set s := ω.real (cov Z i 0 \ cov Z i k) with hs
    have hs0 : 0 ≤ s := measureReal_nonneg
    have hsσ : s ≤ σ := hσ' k hk
    have hj0 : 0 ≤ l ^ d * jj J (l * γ) k := mul_nonneg (by positivity) (jj_nonneg hJ _ _)
    have hek : 0 ≤ l ^ d * e k := mul_nonneg (by positivity) (he k)
    have hif : 0 ≤ (if k ∈ near d 1 then c * l ^ (d - 1) else 0) := by split_ifs <;> positivity
    have h2 : s * |R k| ≤ σ * ((if k ∈ near d 1 then c * l ^ (d - 1) else 0) + l ^ d * jj J (l * γ) k * w * v + l ^ d * e k) := by
      by_cases hk0 : k = 0
      · have : s = 0 := by rw [hs, hk0]; simp
        rw [this, zero_mul]; positivity
      · refine mul_le_mul hsσ ?_ (abs_nonneg _) hσ0
        exact resid_mean_le hω hφ hJ hγ hl hrl hZ i hk0 hc (he k) hρ' (fun X => hsurf l hl hrl X k hk0) (happ' k hk0) hv0 hv
    have h3 : 2 * (l ^ d * jj J (l * γ) k) * w * v * s ≤ 2 * (l ^ d * jj J (l * γ) k) * w * v * σ := by gcongr
    have h4 : 2 * (l ^ d * e k) * s ≤ 2 * (l ^ d * e k) * σ := by gcongr
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hθ0.le
    linarith
  have hsum : ∑ k ∈ near d D, θ * L k ≤ -(2 * (l ^ d * ∫ x, J x) * H) + ∑ k ∈ near d D, R k +
      σ / θ * (3 ^ d * (c * l ^ (d - 1)) + 3 * (l ^ d * ∫ x, J x) * w * v + 3 * (l ^ d * E₁)) := by
    refine (Finset.sum_le_sum hpair).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine add_le_add (add_le_add (le_of_eq ?_) le_rfl) ?_
    · rw [← sum_jj hJ (show 0 < l * γ by positivity) hD, Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (error_sum hJ hl hγ hD hE) (by positivity)
  refine two_limits (D := D) (g := fun m k => ∫ X, glueE φ J γ l Z i X 0 k ∂(Measure.pi fun _ : Fin m => ω)) (a := a) (L := L)
    (p := pressure (pot φ J γ) μ) (l := l) (R := r + 1 / γ) (μ := μ) (n := ∫ X in cov Z i 0, num l X 0 ∂ω)
    (c := C₁ * l ^ (d - 1) * (3 ^ d * (2 * σ / θ))) hθ0 hθ1
    (fun m k hk => mean_glueE_far hφ hJ hγ hl hrl hD i hk) (fun m k => ha1 k m) ha2 (fun m K => ?_) ?_
  · have h1 := glue_mean hω hφ hJ hγ hl hZ hC₁ hcov0 (fun k hk => hσ' k (near_mono hD1 hk))
      (hglue J γ μ l ω Z i m K hJ hB hγ hγ1 hμ hl hrl hlγ hω hdens hZ)
    rw [← hθ'] at h1
    refine (le_of_eq ?_).trans (h1.trans (le_of_eq ?_))
    · rw [hθ']; rfl
    · ring
  · have hα := integral_long_le hJ hB
    have hα0 := hJ.integral_pos
    set α := ∫ x, J x with hαdef
    have hα' : α ≤ |B| * 2 ^ d := hα.trans (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity))
    have hE0 : 0 ≤ E₁ := (Finset.sum_nonneg fun k _ => he k).trans hE
    have hpow : l ^ (d - 1) = l ^ d * (1 / l) := by
      obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
      rw [Nat.add_sub_cancel, pow_succ]; field_simp
    have hθ3 : σ / θ ≤ σ / θ ^ 3 := by
      refine div_le_div_of_nonneg_left hσ0 (by positivity) ?_
      calc θ ^ 3 = θ * (θ * θ) := by ring
        _ ≤ θ * (1 * 1) := by gcongr
        _ = θ := by ring
    have hσ3 : σ ≤ σ / θ ^ 3 := by
      refine le_div_self hσ0 (by positivity) (pow_le_one₀ hθ0.le hθ1)
    set q := σ / θ ^ 3 with hq
    have hq0 : 0 ≤ q := by positivity
    have e1 : θ * (C₁ * l ^ (d - 1) * (3 ^ d * (2 * σ / θ))) = 2 * 3 ^ d * C₁ * (l ^ d * (1 / l)) * σ := by
      rw [hpow]; field_simp
    have h2 : 2 * 3 ^ d * C₁ * (l ^ d * (1 / l)) * σ ≤ 2 * 3 ^ d * C₁ * (l ^ d * (1 / l)) * q := by gcongr
    have h3 : σ / θ * (3 ^ d * (c * l ^ (d - 1)) + 3 * (l ^ d * α) * w * v + 3 * (l ^ d * E₁)) ≤
        q * (3 ^ d * (c * (l ^ d * (1 / l))) + 3 * (l ^ d * (|B| * 2 ^ d)) * w * v + 3 * (l ^ d * E₁)) := by
      rw [hpow]; gcongr
    have hC4 : (1 / 2) * (q * (3 ^ d * (c * (l ^ d * (1 / l))) + 3 * (l ^ d * (|B| * 2 ^ d)) * w * v + 3 * (l ^ d * E₁)))
        + 2 * 3 ^ d * C₁ * (l ^ d * (1 / l)) * q ≤
        (3 ^ d * c + 2 * 3 ^ d * C₁ + 2 * (|B| * 2 ^ d) * w + 2) * l ^ d * (v + E₁ + 1 / l) * q := by
      have n0 : 0 ≤ q * l ^ d := by positivity
      have n1 : 0 ≤ 1 / l := by positivity
      have n2 : 0 ≤ (3:ℝ) ^ d * c := by positivity
      have n3 : 0 ≤ 2 * (3:ℝ) ^ d * C₁ := by positivity
      have n4 : 0 ≤ (|B| * 2 ^ d) * w := by positivity
      have key : (1 / 2) * (3 ^ d * c * (1 / l) + 3 * ((|B| * 2 ^ d) * w) * v + 3 * E₁) + 2 * 3 ^ d * C₁ * (1 / l) ≤
          (3 ^ d * c + 2 * 3 ^ d * C₁ + 2 * ((|B| * 2 ^ d) * w) + 2) * (v + E₁ + 1 / l) := by
        linarith [mul_nonneg n2 n1, mul_nonneg n2 hv0, mul_nonneg n2 hE0, mul_nonneg n3 n1, mul_nonneg n3 hv0,
          mul_nonneg n3 hE0, mul_nonneg n4 n1, mul_nonneg n4 hv0, mul_nonneg n4 hE0]
      have := mul_le_mul_of_nonneg_left key n0
      linarith
    have e5 : (3 ^ d * c + 2 * 3 ^ d * C₁ + 2 * (|B| * 2 ^ d) * w + 2) * l ^ d * (v + E₁ + 1 / l) * σ / θ ^ 3 =
        (3 ^ d * c + 2 * 3 ^ d * C₁ + 2 * (|B| * 2 ^ d) * w + 2) * l ^ d * (v + E₁ + 1 / l) * q := by
      rw [hq]; ring
    rw [e1, e5]
    have h6 := mul_le_mul_of_nonneg_left hsum (show (0:ℝ) ≤ 1 / 2 by norm_num)
    change _ ≤ θ * pressure (pot φ J γ) μ * l ^ d - l ^ d * α * H - μ * ∫ X in cov Z i 0, num l X 0 ∂ω
      + 1 / 2 * ∑ k ∈ near d D, R k + _
    linarith

end VdW
