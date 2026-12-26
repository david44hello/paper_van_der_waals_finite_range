-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.Rest

/-!
# The main lower bound for an equilibrium state

The free energy of an equilibrium state, the energy of the blocks and the entropy bounds for the three parts of a partition
give an upper bound for the cost of the blocks with the value `0`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace VdW

variable {d : ℕ}

/-! ## Energies of `φ` between blocks -/

lemma cross_sub {u v : Pt d → ℝ} (X Y : Conf d) (U V : Set (Pt d)) :
    cross (fun x => u x - v x) X U Y V = cross u X U Y V - cross v X U Y V := by
  classical
  simp only [cross, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

lemma eb_pot (φ J : Pt d → ℝ) (γ l : ℝ) (X Y : Conf d) (b b' : Site d) :
    eb (pot φ J γ) l X Y b b' = eb φ l X Y b b' - eb (kac J γ) l X Y b b' := by
  rw [eb, eb, eb, ← cross_sub]; rfl

/-- The energy of `φ` between two different blocks is at most of the order of the surface, and it is zero if the blocks are
not neighbors. -/
lemma exists_phi_bound (hd : 1 ≤ d) {φ : Pt d → ℝ} {r Cφ : ℝ} (hφ : Tame φ r Cφ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ℝ) (X : Conf d) (k : Site d), 1 ≤ l → r ≤ l → k ≠ 0 →
      |eb φ l X X 0 k| ≤ if k ∈ near d 1 then C * l ^ (d - 1) else 0 := by
  classical
  have hr : 0 ≤ r := by linarith [hφ.one_le]
  -- a slab of width `r` at a face of the block
  let sl : Fin d → ℝ → Pt d := fun i l => Function.update (fun _ => l) i (r + 1)
  have hslab : ∀ (i : Fin d) (l : ℝ), 1 ≤ l → cellBound (sl i l) ≤ (((d : ℝ) + 1) * (r + 1) + 2) * (((d : ℝ) + 3) ^ (d - 1) * l ^ (d - 1)) := by
    intro i l hl
    rw [cellBound, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [sl, Function.update_self]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : ∏ k ∈ Finset.univ.erase i, (((d : ℝ) + 1) * Function.update (fun _ : Fin d => l) i (r + 1) k + 2)
        = ∏ _k ∈ Finset.univ.erase i, (((d : ℝ) + 1) * l + 2) :=
      Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [this, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  have hS := siteBound_nonneg hφ
  refine ⟨(((d : ℝ) + 1) * (r + 1) + 2) * ((d : ℝ) + 3) ^ (d - 1) * siteBound d r Cφ, by positivity,
    fun l X k hl hrl hk => ?_⟩
  have hl0 : 0 ≤ l := by linarith
  have hB0 := bdd_cube (corner l (0 : Site d)) hl0
  have hBk := bdd_cube (corner l k) hl0
  split_ifs with hnear
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
    have hi1 := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hnear i)
    simp only [Pi.zero_apply] at hi
    -- only the points in the slab interact
    let v : Pt d := fun j => if j = i then (if k i = 1 then l - r else -1) else 0
    let S : Set (Pt d) := blk l 0 ∩ rect v (sl i l)
    have hSb : Bdd S := hB0.mono inter_subset_left
    have hsupp : ∀ x ∈ ptsIn (core X) (blk l 0), x ∉ ptsIn (core X) S →
        ∑ y ∈ ptsIn (core X) (blk l k), (if x = y then 0 else φ (x - y)) = 0 := by
      intro x hx hxS
      refine Finset.sum_eq_zero fun y hy => ?_
      split_ifs
      · rfl
      · apply hφ.range
        by_contra hle
        rw [not_lt] at hle
        apply hxS
        have hx' := (mem_ptsIn (HC_core X) hB0).1 hx
        have hy' := (mem_ptsIn (HC_core X) hBk).1 hy
        refine (mem_ptsIn (HC_core X) hSb).2 ⟨hx'.1, hx'.2, fun j _ => ?_⟩
        have hxj := hx'.2 j (mem_univ j)
        simp only [corner, Pi.zero_apply, Int.cast_zero, mul_zero, mem_Ico, zero_add] at hxj
        by_cases hj : j = i
        · subst hj
          have hyj := hy'.2 j (mem_univ j)
          simp only [corner, mem_Ico] at hyj
          have h3 := (norm_le_pi_norm (x - y) j).trans hle
          rw [Pi.sub_apply, Real.norm_eq_abs, abs_le] at h3
          simp only [v, sl, if_true, Function.update_self, mem_Ico]
          have h4 : k j = 1 ∨ k j = -1 := by
            have h5 := hi1.1; have h6 := hi1.2
            push_cast at h5 h6
            omega
          rcases h4 with h4 | h4
          · rw [if_pos h4]
            rw [h4] at hyj; push_cast at hyj
            exact ⟨by linarith [hyj.1, h3.1], by linarith [hxj.2]⟩
          · rw [if_neg (by rw [h4]; norm_num)]
            rw [h4] at hyj; push_cast at hyj
            exact ⟨by linarith [hxj.1], by linarith [hyj.2, h3.2]⟩
        · simp only [v, sl, if_neg hj, Function.update_of_ne hj, mem_Ico, zero_add]
          exact hxj
    have hsub : ptsIn (core X) S ⊆ ptsIn (core X) (blk l 0) := ptsIn_mono (HC_core X) hB0 inter_subset_left
    have hEq : eb φ l X X 0 k = cross φ (core X) S (core X) (blk l k) := by
      rw [eb, cross, cross]
      exact (Finset.sum_subset hsub fun x hx hxS => hsupp x hx hxS).symm
    rw [hEq]
    refine (abs_cross_le hφ (HC_core X) hSb hBk).trans ?_
    have hcard : ((ptsIn (core X) S).card : ℝ) ≤ cellBound (sl i l) := by
      have hsl : ∀ j, 0 ≤ sl i l j := by
        intro j
        simp only [sl]
        by_cases hj : j = i
        · subst hj; rw [Function.update_self]; linarith
        · rw [Function.update_of_ne hj]; exact hl0
      refine le_trans ?_ (card_ptsIn_rect (HC_core X) v (sl i l) hsl)
      exact_mod_cast Finset.card_le_card (ptsIn_mono (HC_core X) (bdd_rect _ _ hsl) inter_subset_right)
    calc ((ptsIn (core X) S).card : ℝ) * siteBound d r Cφ
        ≤ ((((d : ℝ) + 1) * (r + 1) + 2) * (((d : ℝ) + 3) ^ (d - 1) * l ^ (d - 1))) * siteBound d r Cφ :=
          mul_le_mul_of_nonneg_right (hcard.trans (hslab i l hl)) hS
      _ = _ := by ring
  · -- blocks that are not neighbors
    rw [abs_nonpos_iff, eb, cross]
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
    split_ifs
    · rfl
    · apply hφ.range
      have hx' := (mem_ptsIn (HC_core X) hB0).1 hx
      have hy' := (mem_ptsIn (HC_core X) hBk).1 hy
      obtain ⟨i, hi⟩ : ∃ i, ¬ (-1 ≤ k i ∧ k i ≤ 1) := by
        by_contra hcon
        push Not at hcon
        exact hnear (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (by exact_mod_cast hcon i))
      have hxi := hx'.2 i (mem_univ i)
      have hyi := hy'.2 i (mem_univ i)
      simp only [corner, Pi.zero_apply, Int.cast_zero, mul_zero, mem_Ico, zero_add] at hxi hyi
      have h3 := norm_le_pi_norm (x - y) i
      rw [Pi.sub_apply, Real.norm_eq_abs] at h3
      refine lt_of_lt_of_le ?_ h3
      have h4 : k i ≤ -2 ∨ 2 ≤ k i := by omega
      rcases h4 with h4 | h4
      · have h5 : (k i : ℝ) ≤ -2 := by exact_mod_cast h4
        refine lt_of_lt_of_le ?_ (le_abs_self _)
        nlinarith [hyi.2, hxi.1]
      · have h5 : (2 : ℝ) ≤ k i := by exact_mod_cast h4
        rw [abs_sub_comm]
        refine lt_of_lt_of_le ?_ (le_abs_self _)
        nlinarith [hyi.1, hxi.2]

/-! ## Functions of the coarse density -/

lemma BM_nn_comp {l r : ℝ} (hl : 1 ≤ l) (b : Site d) (g : ℝ → ℝ) : BM fun X : Conf d => g (nn l r X b) := by
  have hc : Measurable fun X : Conf d => (ptsIn (core X) (blk l b)).card := by
    refine measurable_to_countable' fun m => ?_
    have h1 := measurable_num (d := d) l (by linarith) b (measurableSet_singleton (m : ℝ))
    have h2 : (fun X : Conf d => (ptsIn (core X) (blk l b)).card) ⁻¹' {m}
        = (fun X : Conf d => num l X b) ⁻¹' {(m : ℝ)} := by
      ext X; simp [num]
    rw [h2]; exact h1
  refine ⟨(measurable_from_top (f := fun m : ℕ => g ((m : ℝ) / (l + r) ^ d))).comp hc, ?_⟩
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (nmax d * l ^ d)
  refine ⟨∑ m ∈ Finset.range (m₀ + 1), |g ((m : ℝ) / (l + r) ^ d)|, fun X => ?_⟩
  have h3 : (ptsIn (core X) (blk l b)).card ∈ Finset.range (m₀ + 1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have h4 : ((ptsIn (core X) (blk l b)).card : ℝ) ≤ m₀ := (num_le hl X b).trans hm₀
    exact_mod_cast h4
  exact Finset.single_le_sum (f := fun m : ℕ => |g ((m : ℝ) / (l + r) ^ d)|) (fun _ _ => abs_nonneg _) h3

/-- The lattice shift. -/
noncomputable def Tl (l : ℝ) (a : Site d) (X : Conf d) : Conf d := X.shift (-(corner l a))

lemma mp_Tl {ω : Measure (Conf d)} (hω : IsState ω) (l : ℝ) (a : Site d) : MeasurePreserving (Tl l a) ω ω :=
  ⟨measurable_shift _, hω.invariant _⟩

lemma fieldData {ω : Measure (Conf d)} (hω : IsState ω) {l r : ℝ} (hl : 1 ≤ l) {Z : Conf d → Site d → Fin 3}
    (hZ : Partition l Z) : FieldData ω (Tl l) (fun X b => nn l r X b) Z :=
  ⟨hω.prob, mp_Tl hω l, fun b => BM_nn_comp hl b id, hZ.meas, fun a X b => nn_shift l r X a b,
    fun a X b => hZ.shift a b X⟩

lemma near_neg {D : ℕ} : ∀ k ∈ near d D, -k ∈ near d D := by
  intro k hk
  refine Fintype.mem_piFinset.2 fun i => ?_
  have := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hk i)
  exact Finset.mem_Icc.2 ⟨by simp only [Pi.neg_apply]; linarith [this.2], by simp only [Pi.neg_apply]; linarith [this.1]⟩

lemma zero_mem_near {D : ℕ} : (0 : Site d) ∈ near d D :=
  Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ⟨by simp, by simp⟩

lemma neg_pressure_le (φ : Pt d → ℝ) (h0 : 0 ≤ pressure φ 0) (ρ : ℝ) : -pressure φ 0 ≤ (freeEnergy φ ρ).toReal := by
  have h1 : ((-pressure φ 0 : ℝ) : EReal) ≤ freeEnergy φ ρ := by
    have := le_iSup (fun μ : ℝ => ((μ * ρ - pressure φ μ : ℝ) : EReal)) 0
    simpa [freeEnergy] using this
  rcases eq_or_ne (freeEnergy φ ρ) ⊤ with h | h
  · rw [h]; simpa using h0
  · have h2 : freeEnergy φ ρ ≠ ⊥ := fun hb => by rw [hb] at h1; exact absurd h1 (by simp)
    rw [← EReal.coe_toReal h h2] at h1
    exact_mod_cast h1

lemma pressure_nonneg {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (μ : ℝ) : 0 ≤ pressure u μ := by
  refine ge_of_tendsto (pressure_spec hu μ).1 ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  exact div_nonneg (Real.log_nonneg (one_le_xi hu μ (bdd_box hL.le) (measurableSet_box L))) (by positivity)

private lemma pow_aux {l r : ℝ} (hl0 : 0 ≤ l) (hr : 0 ≤ r) (hl : 1 ≤ l) : ∀ m : ℕ, 1 ≤ m →
    (l + r) ^ m - l ^ m ≤ m * r * (1 + r) ^ (m - 1) * l ^ (m - 1) := by
  intro m hm
  have h2 := (Commute.all (l + r) l).geom_sum₂_mul (n := m)
  rw [← h2]
  have h3 : ∑ i ∈ Finset.range m, (l + r) ^ i * l ^ (m - 1 - i) ≤ ∑ _i ∈ Finset.range m, (1 + r) ^ (m - 1) * l ^ (m - 1) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi1 : i ≤ m - 1 := by have := Finset.mem_range.1 hi; omega
    calc (l + r) ^ i * l ^ (m - 1 - i) ≤ ((1 + r) * l) ^ i * l ^ (m - 1 - i) := by
          gcongr; nlinarith
      _ = (1 + r) ^ i * l ^ (m - 1) := by
          rw [mul_pow, mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ _ := by
          gcongr; linarith
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
  have h4 : l + r - l = r := by ring
  rw [h4]
  calc _ ≤ (m * ((1 + r) ^ (m - 1) * l ^ (m - 1))) * r := mul_le_mul_of_nonneg_right h3 hr
    _ = _ := by ring

lemma add_pow_sub_le (hd : 1 ≤ d) {r : ℝ} (hr : 0 ≤ r) {l : ℝ} (hl : 1 ≤ l) :
    0 ≤ (l + r) ^ d - l ^ d ∧ (l + r) ^ d - l ^ d ≤ d * r * (1 + r) ^ (d - 1) * l ^ (d - 1) := by
  have hl0 : 0 ≤ l := by linarith
  refine ⟨sub_nonneg.2 (pow_le_pow_left₀ hl0 (by linarith) d), ?_⟩
  exact pow_aux hl0 hr hl d hd


private lemma main_algebra {ld lr t α μ μs q I₀ I₂ Ia S₂ B1 B2 R1 R2 SU n1 n2 P θ₀ θ₁ θ₂ H s Err₁ Err₂ serr C0L K c c1 l1 E₁ pv : ℝ}
    (hrest : 1 / 2 * q + (ld * (t * α) * (-(1 / 2) * I₂) + ld * S₂) - serr * θ₀
      ≤ 1 / 2 * SU + ld * (t * α) * B1 + ld * (t * α) * B2 - 1 / 2 * R1 - 1 / 2 * R2)
    (hS : ld * (1 - s) ≤ H + (1 / 2 * q - lr * Ia + C0L * θ₀)
      + (θ₁ * P * ld - ld * (t * α) * B1 - μ * n1 + 1 / 2 * R1 + Err₁)
      + (θ₂ * P * ld - ld * (t * α) * B2 - μ * n2 + 1 / 2 * R2 + Err₂))
    (hE : 1 / 2 * SU - μ * (lr * I₀ + n1 + n2) - ld * (1 - s) = -P * ld)
    (hcorr : (lr - ld) * (-(K * θ₀)) ≤ (lr - ld) * (Ia - μ * I₀))
    (hcorr2 : (lr - ld) * (K * θ₀) ≤ (c * l1) * (K * θ₀))
    (herr2 : serr * θ₀ ≤ (ld * E₁ + c1 * l1) * θ₀) (hθ : θ₁ + θ₂ = 1 - θ₀) :
    ld * ((Ia - α / 2 * I₂ - μs * I₀ + pv * θ₀) + S₂)
      ≤ ld * ((pv - P) * θ₀ + (μ - μs) * I₀ + (t - 1) * α / 2 * I₂) + (ld * E₁ + (c1 + K * c) * l1 + C0L) * θ₀
        + H + Err₁ + Err₂ := by
  have hPP : θ₁ * P * ld + θ₂ * P * ld = P * ld - θ₀ * P * ld := by
    rw [← add_mul, ← add_mul, hθ]; ring
  linarith

set_option maxHeartbeats 1000000 in
/-- **Main lower bound.** `Z` is a partition for which the parts with the values `1` and `2` satisfy the bound of the gluing step
(with errors `Err₁`, `Err₂`) and the entropy of the pattern is at most `H` per block. Then the blocks with the value `0` cost
little. The potential is `φ - γ^d t J(γ ·)`. -/
theorem main_lower (hd : 1 ≤ d) {φ J : Pt d → ℝ} {r : ℝ} (hφ : IsShortForce φ r) (hJ : IsLongForce J) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t γ l μs μ ρ₁ ρ₂ C₀ E₁ H Err₁ Err₂ : ℝ) (D : ℕ) (e : Site d → ℝ) (ω : Measure (Conf d))
      (Z : Conf d → Site d → Fin 3),
      0 < t → t ≤ 2 → 0 < γ → γ ≤ 1 → 1 ≤ l → r ≤ l → |μ| ≤ M → 0 ≤ C₀ →
      1 / (l * γ) + 1 ≤ D → (∀ k, 0 ≤ e k) → ∑ k ∈ near d D, e k ≤ E₁ →
      JJFacts d → BlockMeans d →
      (∀ X Y : Conf d, ∀ b k : Site d, |eb (kac (fun x => t * J x) γ) l X Y b (b + k)
        - l ^ d * jj (fun x => t * J x) (l * γ) k * nn l r X b * nn l r Y (b + k)| ≤ l ^ d * e k) →
      IsState ω → Partition l Z →
      energyDensity (pot φ (fun x => t * J x) γ) ω - μ * density ω - (1 - (relDens ω).toReal)
        = -pressure (pot φ (fun x => t * J x) γ) μ →
      (∀ k ∈ near d D, ∀ᵐ X ∂ω, ¬ (Z X 0 = 1 ∧ Z X k = 2) ∧ ¬ (Z X 0 = 2 ∧ Z X k = 1)) →
      l ^ d * (1 - (relDens ω).toReal) ≤ H
        + ∫ X, ind Z 0 0 X * ((1 / 2) * eb φ l X X 0 0 - (l + r) ^ d * (freeEnergy φ (nn l r X 0)).toReal
            + C₀ * Real.log l) ∂ω
        + (ω.real {X | Z X 0 = 1} * pressure (pot φ (fun x => t * J x) γ) μ * l ^ d
          - l ^ d * (∫ x, t * J x) * ∫ X, ind Z 1 0 X * (ρ₁ * nn l r X 0 - ρ₁ ^ 2 / 2) ∂ω
          - μ * ∫ X, ind Z 1 0 X * num l X 0 ∂ω
          + (1 / 2) * ∑ k ∈ near d D, ∫ X, ind Z 1 0 X * ind Z 1 k X * resid φ (fun x => t * J x) γ l r ρ₁ X k ∂ω
          + Err₁)
        + (ω.real {X | Z X 0 = 2} * pressure (pot φ (fun x => t * J x) γ) μ * l ^ d
          - l ^ d * (∫ x, t * J x) * ∫ X, ind Z 2 0 X * (ρ₂ * nn l r X 0 - ρ₂ ^ 2 / 2) ∂ω
          - μ * ∫ X, ind Z 2 0 X * num l X 0 ∂ω
          + (1 / 2) * ∑ k ∈ near d D, ∫ X, ind Z 2 0 X * ind Z 2 k X * resid φ (fun x => t * J x) γ l r ρ₂ X k ∂ω
          + Err₂) →
      l ^ d * ((∫ X, ind Z 0 0 X * wR φ (∫ x, J x) μs (nn l r X 0) ∂ω)
        + ∑ k ∈ near d D, jj (fun x => t * J x) (l * γ) k *
          ((1 / 4) * ∫ X, ind Z 0 0 X * ind Z 0 k X * (nn l r X 0 - nn l r X k) ^ 2 ∂ω
          - (1 / 2) * ∫ X, ind Z 1 0 X * ind Z 0 k X * (nn l r X 0 - ρ₁) ^ 2 ∂ω
          - (1 / 2) * ∫ X, ind Z 2 0 X * ind Z 0 k X * (nn l r X 0 - ρ₂) ^ 2 ∂ω))
      ≤ l ^ d * ((pvdW φ (∫ x, J x) μs - pressure (pot φ (fun x => t * J x) γ) μ) * ω.real {X | Z X 0 = 0}
          + (μ - μs) * ∫ X, ind Z 0 0 X * nn l r X 0 ∂ω
          + (t - 1) * (∫ x, J x) / 2 * ∫ X, ind Z 0 0 X * nn l r X 0 ^ 2 ∂ω)
        + (l ^ d * E₁ + C * l ^ (d - 1) + C₀ * Real.log l) * ω.real {X | Z X 0 = 0} + H + Err₁ + Err₂ := by
  classical
  obtain ⟨Cφ, hφt⟩ := hφ.tame
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_phi_bound hd hφt
  obtain ⟨B, hB⟩ := hJ.bounded
  have hB0 : 0 ≤ B := (hJ.nonneg 0).trans (hB 0)
  have hr : 0 ≤ r := by linarith [hφ.one_le]
  set p0 := pressure φ 0 with hp0
  have hp0' : 0 ≤ p0 := pressure_nonneg hφt 0
  have hM : 0 ≤ |M| := abs_nonneg M
  refine ⟨((near d 1).card : ℝ) * C₁ + (p0 + |M| * nmax d) * (d * r * (1 + r) ^ (d - 1)), by
    have := nmax_pos (d := d); positivity, ?_⟩
  intro t γ l μs μ ρ₁ ρ₂ C₀ E₁ H Err₁ Err₂ D e ω Z ht ht2 hγ hγ1 hl hrl hμ hC₀ hD he heE hJJ hBM hkac hω hZ heq hno hS
  haveI := hω.prob
  have hl0 : 0 < l := by linarith
  have hld : 0 < l ^ d := by positivity
  set J' : Pt d → ℝ := fun x => t * J x with hJ'
  have hJ't : IsLongForce J' := hJ.smul ht
  have hB' : ∀ x, J' x ≤ 2 * B := fun x => by
    have := hB x; have := hJ.nonneg x
    simp only [hJ']; nlinarith
  set u := pot φ J' γ with hu
  have hut : Tame u (r + 1 / γ) (Cφ + 2 * B) := tame_pot hφt hJ't hB' hγ hγ1
  have hδ : 0 < l * γ := by positivity
  obtain ⟨hj0, hjs, hjD⟩ := hJJ hd J' hJ't (l * γ) hδ
  obtain ⟨-, hjsum⟩ := hjD D hD
  set P := pressure u μ with hP
  set α := ∫ x, J x with hα
  have hα' : ∫ x, J' x = t * α := by rw [hJ', integral_const_mul]
  have hFD := fieldData hω (r := r) hl hZ
  -- means of the blocks
  have hRD : r + 1 / γ ≤ l * D := by
    have h1 : l * (1 / (l * γ) + 1) ≤ l * D := mul_le_mul_of_nonneg_left hD hl0.le
    have h2 : l * (1 / (l * γ) + 1) = 1 / γ + l := by field_simp
    linarith
  obtain ⟨hm1, hm2⟩ := hBM hd u (r + 1 / γ) (Cφ + 2 * B) hut ω l D hω hl hRD
  -- bounded functions
  have bU : ∀ k, BM fun X : Conf d => eb u l X X 0 k := fun k =>
    ⟨measurable_eb hut.measurable l hl0.le 0 k, _, fun X => abs_eb_le hut hl X 0 k⟩
  have bq : BM fun X : Conf d => eb φ l X X 0 0 :=
    ⟨measurable_eb hφt.measurable l hl0.le 0 0, _, fun X => abs_eb_le hφt hl X 0 0⟩
  have bnum : BM fun X : Conf d => num l X 0 :=
    ⟨measurable_num l hl0.le 0, nmax d * l ^ d, fun X => by
      rw [abs_of_nonneg (num_nonneg _ _ _)]; exact num_le hl X 0⟩
  have bi : ∀ i b, BM (ind Z i b) := fun i b => BM.ind hZ.meas i b
  have bg : ∀ g : ℝ → ℝ, BM fun X : Conf d => g (nn l r X 0) := fun g => BM_nn_comp hl 0 g
  -- the lower bound for the pair energies
  let err : Site d → ℝ := fun k => l ^ d * e k + if k ∈ near d 1 then C₁ * l ^ (d - 1) else 0
  have herr0 : ∀ k, 0 ≤ err k := fun k => by
    have := he k
    simp only [err]; split_ifs <;> positivity
  have hlow : ∀ k ∈ near d D, ∀ X : Conf d, (if k = 0 then eb φ l X X 0 0 else 0)
      - l ^ d * jj J' (l * γ) k * nn l r X 0 * nn l r X k - err k ≤ eb u l X X 0 k := by
    intro k _ X
    have h1 := hkac X X 0 k
    rw [zero_add] at h1
    have h2 := (abs_le.1 h1).2
    have h3 : eb u l X X 0 k = eb φ l X X 0 k - eb (kac J' γ) l X X 0 k := eb_pot _ _ _ _ _ _ _ _
    rw [h3]
    by_cases hk : k = 0
    · subst hk
      have h4 : (0:ℝ) ≤ if (0 : Site d) ∈ near d 1 then C₁ * l ^ (d - 1) else 0 := by split_ifs <;> positivity
      simp only [if_true, err]
      linarith
    · have h4 := (abs_le.1 (hC₁ l X k hl hrl hk)).1
      simp only [if_neg hk, err]
      linarith
  have hrest := hFD.rest_lower (near d D) near_neg zero_mem_near bU hj0 hjs herr0 bq hld.le hlow ρ₁ ρ₂ hno
  rw [hjsum, hα'] at hrest
  rw [hα'] at hS
  have herrsum : ∑ k ∈ near d D, err k ≤ l ^ d * E₁ + (near d 1).card * C₁ * l ^ (d - 1) := by
    simp only [err]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add (mul_le_mul_of_nonneg_left heE hld.le) ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Finset.card_le_card fun k hk => (Finset.mem_filter.1 hk).2
  -- the three indicator functions add up to one
  have hone : ∀ X : Conf d, ind Z 0 0 X + ind Z 1 0 X + ind Z 2 0 X = 1 := by
    intro X
    have h5 : Z X 0 = 0 ∨ Z X 0 = 1 ∨ Z X 0 = 2 := by
      generalize Z X 0 = y; fin_cases y <;> simp
    rcases h5 with h5 | h5 | h5 <;> simp [ind, h5]
  set θ₀ := ω.real {X | Z X 0 = 0} with hθ₀
  set θ₁ := ω.real {X | Z X 0 = 1} with hθ₁
  set θ₂ := ω.real {X | Z X 0 = 2} with hθ₂
  have i0 : ∫ X, ind Z 0 0 X ∂ω = θ₀ := integral_ind hZ.meas 0 0
  have i1 : ∫ X, ind Z 1 0 X ∂ω = θ₁ := integral_ind hZ.meas 1 0
  have i2 : ∫ X, ind Z 2 0 X ∂ω = θ₂ := integral_ind hZ.meas 2 0
  have hθ0 : 0 ≤ θ₀ := measureReal_nonneg
  have hθsum : θ₀ + θ₁ + θ₂ = 1 := by
    rw [← i0, ← i1, ← i2, ← integral_add ((bi 0 0).integrable ω) ((bi 1 0).integrable ω),
      ← integral_add (((bi 0 0).add (bi 1 0)).integrable ω) ((bi 2 0).integrable ω)]
    simp_rw [hone]; simp
  have hnumsum : ∫ X, num l X 0 ∂ω = ∫ X, ind Z 0 0 X * num l X 0 ∂ω + ∫ X, ind Z 1 0 X * num l X 0 ∂ω
      + ∫ X, ind Z 2 0 X * num l X 0 ∂ω := by
    rw [← integral_add (((bi 0 0).mul bnum).integrable ω) (((bi 1 0).mul bnum).integrable ω),
      ← integral_add ((((bi 0 0).mul bnum).add ((bi 1 0).mul bnum)).integrable ω) (((bi 2 0).mul bnum).integrable ω)]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only
    rw [← add_mul, ← add_mul, hone, one_mul]
  -- the free energy of the block
  let aR : Conf d → ℝ := fun X => (freeEnergy φ (nn l r X 0)).toReal
  have ba : BM aR := bg fun x => (freeEnergy φ x).toReal
  have hnumnn : ∀ X : Conf d, num l X 0 = (l + r) ^ d * nn l r X 0 := by
    intro X
    have : (l + r) ^ d ≠ 0 := by positivity
    rw [nn]; field_simp
  have e0 : ∫ X, ind Z 0 0 X * ((1 / 2) * eb φ l X X 0 0 - (l + r) ^ d * (freeEnergy φ (nn l r X 0)).toReal
      + C₀ * Real.log l) ∂ω = (1 / 2) * (∫ X, ind Z 0 0 X * eb φ l X X 0 0 ∂ω)
        - (l + r) ^ d * (∫ X, ind Z 0 0 X * aR X ∂ω) + C₀ * Real.log l * θ₀ := by
    rw [← i0, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (((BM.const (1 / 2)).mul ((bi 0 0).mul bq)).integrable ω)
        (((BM.const ((l + r) ^ d)).mul ((bi 0 0).mul ba)).integrable ω),
      ← integral_add ((((BM.const (1 / 2)).mul ((bi 0 0).mul bq)).sub
        ((BM.const ((l + r) ^ d)).mul ((bi 0 0).mul ba))).integrable ω)
        (((BM.const (C₀ * Real.log l)).mul (bi 0 0)).integrable ω)]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [aR]; ring
  have enum : ∫ X, ind Z 0 0 X * num l X 0 ∂ω = (l + r) ^ d * ∫ X, ind Z 0 0 X * nn l r X 0 ∂ω := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [hnumnn X]; ring
  have eW : ∫ X, ind Z 0 0 X * wR φ α μs (nn l r X 0) ∂ω = (∫ X, ind Z 0 0 X * aR X ∂ω)
      - α / 2 * (∫ X, ind Z 0 0 X * nn l r X 0 ^ 2 ∂ω) - μs * (∫ X, ind Z 0 0 X * nn l r X 0 ∂ω)
      + pvdW φ α μs * θ₀ := by
    have b1 := (bi 0 0).mul ba
    have b2 := (BM.const (α / 2)).mul ((bi 0 0).mul (bg fun x => x ^ 2))
    have b3 := (BM.const μs).mul ((bi 0 0).mul (bg fun x => x))
    have b4 := (BM.const (pvdW φ α μs)).mul (bi 0 0)
    rw [← i0, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_sub (b1.integrable ω) (b2.integrable ω),
      ← integral_sub ((b1.sub b2).integrable ω) (b3.integrable ω),
      ← integral_add (((b1.sub b2).sub b3).integrable ω) (b4.integrable ω)]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [wR, aR]; ring
  -- the correction from `(l+r)^d` to `l^d`
  set K := p0 + |M| * nmax d with hK
  have hlow2 : -(K * θ₀) ≤ (∫ X, ind Z 0 0 X * aR X ∂ω) - μ * ∫ X, ind Z 0 0 X * nn l r X 0 ∂ω := by
    have b1 := (bi 0 0).mul ba
    have b3 := (BM.const μ).mul ((bi 0 0).mul (bg fun x => x))
    rw [← i0, ← integral_const_mul, ← integral_neg, ← integral_const_mul,
      ← integral_sub (b1.integrable ω) (b3.integrable ω)]
    refine integral_mono (((BM.const K).mul (bi 0 0)).neg.integrable ω) ((b1.sub b3).integrable ω) fun X => ?_
    have h1 := neg_pressure_le φ hp0' (nn l r X 0)
    have h2 := ind_nonneg Z 0 0 X
    have h3 := nn_nonneg hl0.le hr X 0
    have h4 := nn_le hl hr X 0
    have h5 : μ * nn l r X 0 ≤ |M| * nmax d := by
      have h6 : μ ≤ |M| := (le_abs_self μ).trans (hμ.trans (le_abs_self M))
      calc μ * nn l r X 0 ≤ |M| * nn l r X 0 := mul_le_mul_of_nonneg_right h6 h3
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 hM
    simp only [aR]
    have h7 : 0 ≤ ind Z 0 0 X * ((freeEnergy φ (nn l r X 0)).toReal - μ * nn l r X 0 + K) :=
      mul_nonneg h2 (by rw [hK]; linarith)
    nlinarith
  obtain ⟨hs1, hs2⟩ := add_pow_sub_le hd hr hl
  have hK0 : 0 ≤ K := by have := nmax_pos (d := d); positivity
  have hcorr : ((l + r) ^ d - l ^ d) * (-(K * θ₀)) ≤ ((l + r) ^ d - l ^ d) *
      ((∫ X, ind Z 0 0 X * aR X ∂ω) - μ * ∫ X, ind Z 0 0 X * nn l r X 0 ∂ω) := mul_le_mul_of_nonneg_left hlow2 hs1
  have hcorr2 : ((l + r) ^ d - l ^ d) * (K * θ₀) ≤ (d * r * (1 + r) ^ (d - 1) * l ^ (d - 1)) * (K * θ₀) :=
    mul_le_mul_of_nonneg_right hs2 (by positivity)
  have herr2 := mul_le_mul_of_nonneg_right herrsum hθ0
  -- everything together
  have hE : (1 / 2) * ∑ k ∈ near d D, ∫ X, eb u l X X 0 k ∂ω - μ * ∫ X, num l X 0 ∂ω
      - l ^ d * (1 - (relDens ω).toReal) = -P * l ^ d := by
    rw [hm2, hm1, ← heq]; ring
  rw [e0] at hS
  rw [eW]
  simp only [resid] at hS
  rw [i0] at hrest
  -- the sums over k
  have hsplit : l ^ d * ∑ k ∈ near d D, jj J' (l * γ) k * (-(1 / 2) * ∫ X, ind Z 0 0 X * nn l r X 0 ^ 2 ∂ω
          + (1 / 4) * ∫ X, ind Z 0 0 X * ind Z 0 k X * (nn l r X 0 - nn l r X k) ^ 2 ∂ω
          - (1 / 2) * ∫ X, ind Z 1 0 X * ind Z 0 k X * (nn l r X 0 - ρ₁) ^ 2 ∂ω
          - (1 / 2) * ∫ X, ind Z 2 0 X * ind Z 0 k X * (nn l r X 0 - ρ₂) ^ 2 ∂ω)
      = l ^ d * (t * α) * (-(1 / 2) * ∫ X, ind Z 0 0 X * nn l r X 0 ^ 2 ∂ω)
        + l ^ d * ∑ k ∈ near d D, jj J' (l * γ) k * ((1 / 4) * ∫ X, ind Z 0 0 X * ind Z 0 k X * (nn l r X 0 - nn l r X k) ^ 2 ∂ω
          - (1 / 2) * ∫ X, ind Z 1 0 X * ind Z 0 k X * (nn l r X 0 - ρ₁) ^ 2 ∂ω
          - (1 / 2) * ∫ X, ind Z 2 0 X * ind Z 0 k X * (nn l r X 0 - ρ₂) ^ 2 ∂ω) := by
    rw [← hα', ← hjsum, mul_assoc (l ^ d), Finset.sum_mul, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsplit] at hrest
  rw [hnumsum, enum] at hE
  set S₂ := ∑ k ∈ near d D, jj J' (l * γ) k * ((1 / 4) * ∫ X, ind Z 0 0 X * ind Z 0 k X * (nn l r X 0 - nn l r X k) ^ 2 ∂ω
          - (1 / 2) * ∫ X, ind Z 1 0 X * ind Z 0 k X * (nn l r X 0 - ρ₁) ^ 2 ∂ω
          - (1 / 2) * ∫ X, ind Z 2 0 X * ind Z 0 k X * (nn l r X 0 - ρ₂) ^ 2 ∂ω) with hS₂
  set I₀ := ∫ X, ind Z 0 0 X * nn l r X 0 ∂ω
  set I₂ := ∫ X, ind Z 0 0 X * nn l r X 0 ^ 2 ∂ω
  set Ia := ∫ X, ind Z 0 0 X * aR X ∂ω
  have hθ₁' : θ₁ + θ₂ = 1 - θ₀ := by linarith
  exact main_algebra hrest hS hE hcorr hcorr2 herr2 hθ₁'

end VdW
