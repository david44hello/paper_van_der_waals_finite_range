-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.Core
public import VanDerWaals.Proofs.Field
public import VanDerWaals.Proofs.CutProof4

/-!
# The partition with cheap cuts
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace VdW

variable {d : ℕ}

/-! ## The block quantities as a stationary field -/

/-- The shifts by the vectors of the lattice `l ℤ^d` preserve a state. -/
lemma IsState.stationary {ω : Measure (Conf d)} (hω : IsState ω) (l : ℝ) :
    Stationary ω fun a : Site d => Conf.shift (-(corner l a)) :=
  ⟨hω.prob, fun a => ⟨measurable_shift _, hω.invariant _⟩⟩

lemma mm_shift (J : Pt d → ℝ) (δ l r : ℝ) (D : ℕ) (X : Conf d) (a b : Site d) :
    mm J δ l r D (X.shift (-(corner l a))) b = mm J δ l r D X (a + b) := by
  simp only [mm, nn_shift, add_assoc]

lemma wp_shift (φ J : Pt d → ℝ) (μ δ l r : ℝ) (D : ℕ) (X : Conf d) (a b : Site d) :
    wp φ J μ δ l r D (X.shift (-(corner l a))) b = wp φ J μ δ l r D X (a + b) := by
  rw [wp, wp, nn_shift, mm_shift]

lemma measurable_mm (J : Pt d → ℝ) (δ l r : ℝ) (hl : 0 ≤ l) (D : ℕ) (b : Site d) :
    Measurable fun X : Conf d => mm J δ l r D X b := by
  unfold mm
  exact (Finset.measurable_sum _ fun k _ => (measurable_nn l r hl _).const_mul _).const_mul _

/-- Each function of the density of a block is measurable and bounded, since the density has finitely many values. -/
lemma nn_comp (f : ℝ → ℝ) {l : ℝ} (r : ℝ) (hl : 1 ≤ l) (b : Site d) :
    (Measurable fun X : Conf d => f (nn l r X b)) ∧ ∃ C, ∀ X : Conf d, |f (nn l r X b)| ≤ C := by
  have h1 : ∀ X : Conf d, f (nn l r X b) = (fun q : ℕ => f (q / (l + r) ^ d)) ⌊num l X b⌋₊ := by
    intro X
    simp only [nn, num, Nat.floor_natCast]
  constructor
  · simp only [h1]
    exact (measurable_from_nat (f := fun q : ℕ => f (q / (l + r) ^ d))).comp
      (Nat.measurable_floor.comp (measurable_num l (by linarith) b))
  · refine ⟨∑ q ∈ Finset.range (⌊nmax d * l ^ d⌋₊ + 1), |f (q / (l + r) ^ d)|, fun X => ?_⟩
    rw [h1]
    refine Finset.single_le_sum (f := fun q : ℕ => |f (q / (l + r) ^ d)|) (fun _ _ => abs_nonneg _) ?_
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.floor_le_floor (num_le hl X b)

lemma abs_mm_le (J : Pt d → ℝ) (δ : ℝ) {l r : ℝ} (hl : 1 ≤ l) (hr : 0 ≤ r) (D : ℕ) (X : Conf d) (b : Site d) :
    |mm J δ l r D X b| ≤ |(∫ x, J x)⁻¹| * ∑ k ∈ near d D, |jj J δ k| * nmax d := by
  rw [mm, abs_mul]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_))
    (abs_nonneg _)
  rw [abs_mul, abs_of_nonneg (nn_nonneg (by linarith) hr X _)]
  exact mul_le_mul_of_nonneg_left (nn_le hl hr X _) (abs_nonneg _)

lemma measurable_wp (φ J : Pt d → ℝ) (μ δ r : ℝ) {l : ℝ} (hl : 1 ≤ l) (D : ℕ) (b : Site d) :
    Measurable fun X : Conf d => wp φ J μ δ l r D X b := by
  unfold wp
  exact (nn_comp (wR φ (∫ x, J x) μ) r hl b).1.add
    ((((measurable_nn l r (by linarith) b).sub (measurable_mm J δ l r (by linarith) D b)).pow_const 2).const_mul _)

lemma wp_bdd (φ J : Pt d → ℝ) (μ δ : ℝ) {l r : ℝ} (hl : 1 ≤ l) (hr : 0 ≤ r) (D : ℕ) (b : Site d) :
    ∃ C, ∀ X : Conf d, |wp φ J μ δ l r D X b| ≤ C := by
  obtain ⟨C, hC⟩ := (nn_comp (d := d) (wR φ (∫ x, J x) μ) r hl b).2
  refine ⟨C + |(∫ x, J x) / 4| *
    (nmax d + |(∫ x, J x)⁻¹| * ∑ k ∈ near d D, |jj J δ k| * nmax d) ^ 2, fun X => ?_⟩
  refine (abs_add_le _ _).trans (add_le_add (hC X) ?_)
  rw [abs_mul, abs_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ 2) (abs_nonneg _)
  refine (abs_sub _ _).trans (add_le_add ?_ (abs_mm_le J δ hl hr D X b))
  rw [abs_of_nonneg (nn_nonneg (by linarith) hr X _)]
  exact nn_le hl hr X _

/-- The scalar part of the mass transport: the numbers of blocks are compared with powers of `1/δ`. -/
lemma mass_scalar {d : ℕ} {σ e I s K t₀ δ q : ℝ} (hσ : 0 ≤ σ) (he : 0 ≤ e) (hI : 0 ≤ I) (ht₀ : 0 < t₀) (hδ : 0 < δ)
    (hq : 0 < q) (hs : t₀ / δ ≤ 2 * s + 1) (hK0 : 0 ≤ 2 * K + 1) (hK : 2 * K + 1 ≤ q * (4 / δ))
    (h : σ * ((2 * s + 1) ^ d * e) ≤ (2 * K + 1) ^ d * I) : e * (t₀ / 4 / q) ^ d * σ ≤ I := by
  have hP : 0 < (q * (4 / δ)) ^ d := by positivity
  have h1 : (t₀ / 4 / q) ^ d * (q * (4 / δ)) ^ d = (t₀ / δ) ^ d := by
    rw [← mul_pow]; congr 1; field_simp
  refine le_of_mul_le_mul_right ?_ hP
  calc e * (t₀ / 4 / q) ^ d * σ * (q * (4 / δ)) ^ d
      = σ * ((t₀ / 4 / q) ^ d * (q * (4 / δ)) ^ d * e) := by ring
    _ = σ * ((t₀ / δ) ^ d * e) := by rw [h1]
    _ ≤ σ * ((2 * s + 1) ^ d * e) := by gcongr
    _ ≤ (2 * K + 1) ^ d * I := h
    _ ≤ (q * (4 / δ)) ^ d * I := by gcongr
    _ = I * (q * (4 / δ)) ^ d := mul_comm _ _

/-! ## The theorem -/

/-- Section 3 of the paper: the stationary partition into domains with cheap cuts. -/
theorem cutPartition (d : ℕ) (hF : DomainField) (hJ : JJFacts d) (hM : MeanCont d) : CutPartition d := by
  intro hd φ J r μs ρ₁ ρ₂ hφ hJL h0 hρ ⟨c, hc, hW⟩
  have hd1 : 1 ≤ d := by omega
  have hα := hJL.integral_pos
  have hr : 0 ≤ r := by linarith [hφ.one_le]
  have hΔ : 0 < ρ₂ - ρ₁ := sub_pos.2 hρ
  have hN := nmax_pos (d := d)
  obtain ⟨CF, hCF1, hF⟩ := hF d hd
  obtain ⟨t₀, ht₀, ht₁, hM⟩ := hM hd1 J hJL (nmax d) hN.le ((∫ x, J x) * ((ρ₂ - ρ₁) / 32)) (by positivity)
  -- the constants
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = 1 / c + 8 / ∫ x, J x := ⟨_, rfl⟩
  have hC₂0 : 0 < C₂ := by rw [hC₂]; positivity
  obtain ⟨e, he⟩ : ∃ e, e = min c ((∫ x, J x) / 4) * ((ρ₂ - ρ₁) / 32) ^ 2 := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; exact mul_pos (lt_min hc (by positivity)) (by positivity)
  obtain ⟨k, hk, hgrow⟩ := exists_growth d (e := C₂ * e) (s := t₀ / 4) (q := 1 + 1 / (8 * (∫ x, J x) * C₂))
    (2 * (nmax d + ρ₂) ^ 2) (by positivity) (by positivity) (lt_add_of_pos_right _ (by positivity))
  obtain ⟨c₃, hc₃⟩ : ∃ c₃, c₃ = e * (t₀ / 4 / (4 * k + 7)) ^ d := ⟨_, rfl⟩
  have hc₃0 : 0 < c₃ := by rw [hc₃]; positivity
  rw [mul_assoc C₂ e, ← hc₃] at hgrow
  have hC0 : 0 ≤ (nmax d + ρ₂) ^ 2 * CF := by positivity
  refine ⟨c₃, hc₃0, CF + C₂ + (nmax d + ρ₂) ^ 2 * CF, by positivity, t₀, ht₀, ht₁, ?_⟩
  intro δ hδ hδt
  refine ⟨max 1 (16 * CF / c₃), ?_⟩
  intro l hl D hD1 hD2 ω hω hfree
  haveI := hω.prob
  have hl1 : 1 ≤ l := (le_max_left _ _).trans hl
  have hl0 : 0 ≤ l := by linarith
  have hκ : CF ≤ c₃ / 16 * l ^ d := by
    have h1 : 16 * CF / c₃ ≤ l := (le_max_right _ _).trans hl
    rw [div_le_iff₀ hc₃0] at h1
    have h2 : l ≤ l ^ d := le_self_pow₀ hl1 (by omega)
    nlinarith
  -- the scales
  have h1δ : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  have hD0 : 1 ≤ D := by
    have : (1 : ℝ) ≤ D := by linarith
    exact_mod_cast this
  obtain ⟨s, hs⟩ : ∃ s, s = ⌊t₀ / δ⌋₊ := ⟨_, rfl⟩
  have hsle : (s : ℝ) ≤ t₀ / δ := by rw [hs]; exact Nat.floor_le (by positivity)
  have hslt : t₀ / δ < s + 1 := by rw [hs]; exact Nat.lt_floor_add_one _
  have hs1 : 1 ≤ s := by
    rw [hs, Nat.one_le_floor_iff, le_div_iff₀ hδ]; linarith
  have hsD : s ≤ D := by
    have h1 : t₀ / δ ≤ 1 / δ := by gcongr
    have : (s : ℝ) ≤ D := by linarith
    exact_mod_cast this
  -- the means are nearly the same in neighboring blocks
  have hm : ∀ (X : Conf d) (b b' : Site d), (∀ i, |b i - b' i| ≤ (s : ℤ)) →
      |mm J δ l r D X b - mm J δ l r D X b'| ≤ (ρ₂ - ρ₁) / 32 := by
    intro X b b' hb
    have h1 := hM δ hδ D hD1 (fun a => nn l r X a) (fun a => ⟨nn_nonneg hl0 hr X a, nn_le hl1 hr X a⟩) b b'
      (fun i => by
        rw [← le_div_iff₀ hδ, ← Int.cast_abs]
        refine le_trans ?_ hsle
        exact_mod_cast hb i)
    rw [mm, mm, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hα), inv_mul_le_iff₀ hα]
    exact h1
  -- the visible walls
  have hstat := hω.stationary l
  have hgm := measurableSet_gd (ρ₁ := ρ₁) (ρ₂ := ρ₂) (measurable_mm J δ l r hl0 D)
  have hexcl : ∀ (X : Conf d) (b : Site d), ¬ (gd ρ₁ ρ₂ (mm J δ l r D X) 1 b ∧ gd ρ₁ ρ₂ (mm J δ l r D X) 2 b) :=
    fun X b => gd_excl hρ (by rw [sub_self, abs_zero]; positivity)
  obtain ⟨R, hR⟩ : ∃ R, R = 2 * k * D + 2 * D := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by omega
  obtain ⟨Γ, τ, hΓm, hτm, hΓT, hτT, hΓ0, hΓ1, hae, hhid, hent⟩ := hF (Conf d) ω _ hstat
    (fun X b => lab R (gd ρ₁ ρ₂ (mm J δ l r D X)) b) (fun b => measurable_lab hgm R b)
    (fun a X b => lab_shift (fun i b => by rw [gd, gd, mm_shift]) R b)
    (fun X b => by rcases lab_cases R (gd ρ₁ ρ₂ (mm J δ l r D X)) b with h | h | h <;> omega)
    (fun X b b' hb h h' => lab_nb hR1 (hexcl X) hb h h') (c₃ / 16 * l ^ d) hκ
  have S : Setup ω (fun a : Site d => Conf.shift (-(corner l a))) R ρ₁ ρ₂ (nmax d) c (∫ x, J x)
      (nn l r) (mm J δ l r D) (wp φ J μs δ l r D) Γ τ :=
    { stat := hstat
      c_pos := hc
      α_pos := hα
      ρ₁_nonneg := h0
      ρ_lt := hρ
      n_meas := measurable_nn l r hl0 0
      n_nonneg := fun X => nn_nonneg hl0 hr X 0
      n_le := fun X => nn_le hl1 hr X 0
      m_meas := measurable_mm J δ l r hl0 D
      w_meas := measurable_wp φ J μs δ r hl1 D 0
      w_shift := fun a X b => wp_shift φ J μs δ l r D X a b
      w_bdd := wp_bdd φ J μs δ hl1 hr D 0
      w_ge := by
        filter_upwards [hstat.ae_all hfree] with X hX b
        have h1 := hX b
        rw [nn_shift, add_zero] at h1
        exact add_le_add_left (hW _ h1) _
      Γ_meas := hΓm
      Γ_shift := hΓT
      τ_meas := hτm
      walls := by
        filter_upwards [hae] with X hX
        exact ⟨hexcl X, fun b b' hb => gd_excl hρ (hm X b b' fun i => (hb.2 i).trans (by exact_mod_cast hs1)),
          fun b hb => hΓ0 X b hb, fun b b' hb hbb' h => hΓ1 X b b' hb hbb' h, hX.1, hX.2.1, hX.2.2⟩ }
  have hw0 : 0 ≤ ∫ X, wp φ J μs δ l r D X 0 ∂ω :=
    integral_nonneg_of_ae (S.w_nonneg.mono fun X hX => hX 0)
  -- the energy deep inside of the walls
  have hu : ∀ i ≤ 2 * k, c₃ * ω.real {X | 0 ∈ Γ X} ≤ ∫ X in inside Γ (i * D), wp φ J μs δ l r D X 0 ∂ω := by
    intro i hi
    have h1 : i * D ≤ 2 * k * D := Nat.mul_le_mul_right D hi
    have h2 := S.mass (K := R + D) (q := i * D) hm (by omega) (by omega)
    rw [← he] at h2
    rw [hc₃]
    refine mass_scalar measureReal_nonneg he0.le
      (setIntegral_nonneg_of_ae (S.w_nonneg.mono fun X hX => hX 0)) ht₀ hδ (by positivity) ?_ (by positivity) ?_ h2
    · have : (0 : ℝ) ≤ s := Nat.cast_nonneg _
      linarith
    · have h3 : (D : ℝ) ≤ 4 / δ := by
        have : 4 / δ = 1 / δ + 3 * (1 / δ) := by ring
        linarith
      have h4 : (1 : ℝ) ≤ D := by exact_mod_cast hD0
      calc 2 * ((R + D : ℕ) : ℝ) + 1 = (4 * k + 6) * D + 1 := by rw [hR]; push_cast; ring
        _ ≤ (4 * k + 7) * D := by linarith
        _ ≤ (4 * k + 7) * (4 / δ) := by gcongr
  obtain ⟨j, hj1, hj2, hj3⟩ := S.exists_cut hk hu (by rw [← hC₂]; exact hgrow)
  have hjD : j * D + D ≤ 2 * k * D := by
    have := Nat.mul_le_mul_right D hj2
    rwa [add_mul, one_mul] at this
  have hjR : 2 * (j * D) + D ≤ 2 * R := by omega
  have hjR' : j * D ≤ R := by omega
  -- the densities in the domains
  have hhid' : ω.real {X | 0 ∉ Γ X ∧ τ X 0 ≠ lab R (gd ρ₁ ρ₂ (mm J δ l r D X)) 0} ≤
      CF * Real.exp (-(c₃ / 32) * l ^ d) := by
    have h1 := ENNReal.toReal_le_of_le_ofReal (by positivity) hhid
    rwa [show -(c₃ / 16 * l ^ d) / 2 = -(c₃ / 32) * l ^ d by ring] at h1
  have hdens : ∀ A : ℝ, A ≤ (1 / c + 8 / ∫ x, J x) * ∫ X, wp φ J μs δ l r D X 0 ∂ω + (nmax d + ρ₂) ^ 2 *
        ω.real {X | 0 ∉ Γ X ∧ τ X 0 ≠ lab R (gd ρ₁ ρ₂ (mm J δ l r D X)) 0} →
      A ≤ (CF + C₂ + (nmax d + ρ₂) ^ 2 * CF) * ∫ X, wp φ J μs δ l r D X 0 ∂ω +
        (CF + C₂ + (nmax d + ρ₂) ^ 2 * CF) * Real.exp (-(c₃ / 32) * l ^ d) := by
    intro A hA
    rw [← hC₂] at hA
    refine hA.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (by linarith) hw0
    · refine (mul_le_mul_of_nonneg_left hhid' (sq_nonneg _)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
  refine ⟨fun X b => cutZ (j * D) (Γ X) (τ X) b, ω.real {X | 0 ∈ Γ X}, inside Γ ((j + 1) * D),
    ⟨measurable_cutZ hΓm hτm (j * D), fun a b X => cutZ_shift (fun b => hΓT a X b) (fun b => hτT a X b) _ b⟩,
    measureReal_nonneg, measurableSet_inside hΓm _, S.real_zero, ?_, ?_, ?_, ?_, ?_, S.ae_inner, hu _ hj2, ?_,
    S.ae_one hjR'⟩
  · intro i hi
    filter_upwards [S.ae_same hjR hi] with X hX
    constructor
    · rintro ⟨h1, h2⟩
      have := hX (by rw [h1]; decide) (by rw [h2]; decide)
      rw [h1, h2] at this
      exact absurd this (by decide)
    · rintro ⟨h1, h2⟩
      have := hX (by rw [h1]; decide) (by rw [h2]; decide)
      rw [h1, h2] at this
      exact absurd this (by decide)
  · exact fun i hi => ⟨S.real_cut hj1 hjR hi (by decide), S.real_cut hj1 hjR hi (by decide)⟩
  · intro K hK
    refine (hent _ (measurable_cutZ hΓm hτm (j * D)) ?_ K hK).trans ?_
    · filter_upwards [S.walls] with X hX b hb
      exact hX.cutZ_type hjR' hb
    · have h1 : CF ≤ CF + C₂ + (nmax d + ρ₂) ^ 2 * CF := by linarith
      gcongr
  · exact hdens _ (by simpa using S.dens hjR' (i := 1) (by decide))
  · exact hdens _ (by simpa using S.dens hjR' (i := 2) (by decide))
  · exact (mul_le_mul_of_nonneg_left (S.cost hj1 hjR) hα.le).trans hj3

end VdW
