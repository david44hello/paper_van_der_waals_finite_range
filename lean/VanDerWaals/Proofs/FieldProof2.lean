-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.FieldProof1

/-!
# The number of connected sets around a block
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace VdW

variable {d : ℕ}

/-! ## The number of connected sets around a block -/

/-- The connected sets with `n` blocks whose hull contains `b`. -/
def around (b : Site d) (n : ℕ) : Set (Finset (Site d)) :=
  {c | IsConn (c : Set (Site d)) ∧ b ∈ hull (c : Set (Site d)) ∧ c.card = n}

/-- The number of the connected sets with `n` blocks whose hull contains `b`. -/
theorem around_card {C0 : ℕ} (hC : ∀ (b : Site d) (n : ℕ),
    {w : Set (Site d) | IsConn w ∧ b ∈ w ∧ w.Finite ∧ w.ncard = n}.Finite ∧
    {w : Set (Site d) | IsConn w ∧ b ∈ w ∧ w.Finite ∧ w.ncard = n}.ncard ≤ C0 ^ n) (b : Site d) (n : ℕ) :
    ∃ s : Finset (Finset (Site d)), (∀ c, c ∈ around b n → c ∈ s) ∧ s.card ≤ (2 * n + 1) ^ d * C0 ^ n := by
  classical
  let Q : Finset (Site d) := Finset.Icc (fun i => b i - n) (fun i => b i + n)
  have hf : ∀ b' : Site d, {c : Finset (Site d) | IsConn (c : Set (Site d)) ∧ b' ∈ c ∧ c.card = n}.Finite ∧
      {c : Finset (Site d) | IsConn (c : Set (Site d)) ∧ b' ∈ c ∧ c.card = n}.ncard ≤ C0 ^ n := by
    intro b'
    have h1 : (fun c : Finset (Site d) => (c : Set (Site d))) ''
        {c : Finset (Site d) | IsConn (c : Set (Site d)) ∧ b' ∈ c ∧ c.card = n} ⊆
        {w : Set (Site d) | IsConn w ∧ b' ∈ w ∧ w.Finite ∧ w.ncard = n} := by
      rintro _ ⟨c, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨h1, h2, c.finite_toSet, by simpa using h3⟩
    refine ⟨Finite.of_finite_image ((hC b' n).1.subset h1) Finset.coe_injective.injOn, ?_⟩
    rw [← ncard_image_of_injective _ Finset.coe_injective]
    exact (ncard_le_ncard h1 (hC b' n).1).trans (hC b' n).2
  refine ⟨Q.biUnion fun b' => (hf b').1.toFinset, ?_, ?_⟩
  · rintro c ⟨h1, h2, h3⟩
    obtain ⟨m, M, h4, h5⟩ := exists_cube h1 c.finite_toSet
    have h6 := hull_sub_Icc h4 h2
    obtain ⟨p, hp⟩ := h1.1
    have h7 := h4 hp
    simp only [Finset.mem_biUnion, Finite.mem_toFinset, mem_setOf_eq]
    refine ⟨p, ?_, h1, hp, h3⟩
    rw [Finset.mem_Icc]
    have key : ∀ i, b i - n ≤ p i ∧ p i ≤ b i + n := by
      intro i
      have e1 := h5 i
      have e2 : m i ≤ b i := h6.1 i
      have e3 : b i ≤ M i := h6.2 i
      have e4 : m i ≤ p i := h7.1 i
      have e5 : p i ≤ M i := h7.2 i
      rw [ncard_coe_finset, h3] at e1
      constructor <;> omega
    exact ⟨fun i => (key i).1, fun i => (key i).2⟩
  · refine (Finset.card_biUnion_le_card_mul Q _ (C0 ^ n) fun b' _ => ?_).trans ?_
    · rw [← ncard_eq_toFinset_card _ (hf b').1]
      exact (hf b').2
    · refine Nat.mul_le_mul_right _ (le_of_eq ?_)
      rw [Pi.card_Icc]
      have : ∀ i : Fin d, (Finset.Icc (b i - n) (b i + n)).card = 2 * n + 1 := fun i => by
        rw [Int.card_Icc]; omega
      simp [this]

/-- The sum of `exp (-κ |c|)` over the connected sets `c` whose hull contains a given block. -/
theorem sum_around (hA : AnimalCount) (d : ℕ) : ∃ A : ℝ, 1 ≤ A ∧ ∀ κ : ℝ, A ≤ κ → ∀ b : Site d,
    ∑' c : Finset (Site d), {c : Finset (Site d) | IsConn (c : Set (Site d)) ∧ b ∈ hull (c : Set (Site d))}.indicator
      (fun c => ENNReal.ofReal (Real.exp (-κ * c.card))) c ≤ ENNReal.ofReal (A * Real.exp (-κ / 2)) := by
  classical
  obtain ⟨C0, hC0, hC⟩ := hA d
  let u : ℕ → ℝ := fun n => (2 * n + 1 : ℝ) ^ d * (1 / 2) ^ n
  have hu0 : ∀ n, 0 ≤ u n := fun n => by positivity
  have hu : Summable u := by
    have h1 : Summable fun n : ℕ => (3 : ℝ) ^ d * ((n : ℝ) ^ d * (1 / 2) ^ n + (1 / 2) ^ n) :=
      ((summable_pow_mul_geometric_of_norm_lt_one d (by norm_num)).add summable_geometric_two).mul_left _
    refine Summable.of_nonneg_of_le hu0 (fun n => ?_) h1
    have h2 : (2 * n + 1 : ℝ) ^ d ≤ 3 ^ d * ((n : ℝ) ^ d + 1) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have h3 : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
        have h4 : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) ^ d := by positivity
        simp only [Nat.cast_zero, mul_zero, zero_add, one_pow] at h4 ⊢
        nlinarith
      · have h3 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have h4 : (2 * n + 1 : ℝ) ^ d ≤ (3 * n) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
        rw [mul_pow] at h4
        have h5 : (0 : ℝ) < 3 ^ d := by positivity
        linarith
    calc u n ≤ 3 ^ d * ((n : ℝ) ^ d + 1) * (1 / 2) ^ n := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 3 ^ d * ((n : ℝ) ^ d * (1 / 2) ^ n + (1 / 2) ^ n) := by ring
  have hC0' : (1 : ℝ) ≤ C0 := by exact_mod_cast hC0
  refine ⟨max 1 (max (∑' n, u n) (2 * Real.log (2 * C0))), le_max_left _ _, fun κ hκ b => ?_⟩
  set A := max 1 (max (∑' n, u n) (2 * Real.log (2 * C0))) with hAdef
  have hA1 : 2 * Real.log (2 * C0) ≤ κ := ((le_max_right _ _).trans (le_max_right _ _)).trans hκ
  have hA2 : ∑' n, u n ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hκ0 : 0 ≤ κ := by
    have : (1 : ℝ) ≤ A := le_max_left _ _
    linarith
  choose s hs1 hs2 using fun n => around_card hC b n
  have hexp : (C0 : ℝ) * Real.exp (-κ / 2) ≤ 1 / 2 := by
    have h1 : Real.exp (-κ / 2) ≤ (2 * C0 : ℝ)⁻¹ := by
      rw [← Real.exp_log (show (0 : ℝ) < 2 * C0 by positivity), ← Real.exp_neg]
      exact Real.exp_le_exp.2 (by linarith)
    calc (C0 : ℝ) * Real.exp (-κ / 2) ≤ C0 * (2 * C0 : ℝ)⁻¹ := by gcongr
      _ = 1 / 2 := by field_simp
  have hterm : ∀ n : ℕ, 1 ≤ n → ((2 * n + 1) ^ d * C0 ^ n : ℝ) * Real.exp (-κ * n) ≤ u n * Real.exp (-κ / 2) := by
    intro n hn
    have h1 : Real.exp (-κ * n) ≤ Real.exp (-κ / 2) ^ n * Real.exp (-κ / 2) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    calc ((2 * n + 1) ^ d * C0 ^ n : ℝ) * Real.exp (-κ * n)
        ≤ ((2 * n + 1) ^ d * C0 ^ n : ℝ) * (Real.exp (-κ / 2) ^ n * Real.exp (-κ / 2)) := by gcongr
      _ = (2 * n + 1) ^ d * (C0 * Real.exp (-κ / 2)) ^ n * Real.exp (-κ / 2) := by rw [mul_pow]; ring
      _ ≤ (2 * n + 1) ^ d * (1 / 2) ^ n * Real.exp (-κ / 2) := by gcongr
  calc ∑' c : Finset (Site d), {c : Finset (Site d) | IsConn (c : Set (Site d)) ∧ b ∈ hull (c : Set (Site d))}.indicator
        (fun c => ENNReal.ofReal (Real.exp (-κ * c.card))) c
      ≤ ∑' c : Finset (Site d), ∑' n : ℕ, (if c ∈ s n ∧ 1 ≤ n then ENNReal.ofReal (Real.exp (-κ * n)) else 0) := by
        refine ENNReal.tsum_le_tsum fun c => ?_
        by_cases hc : c ∈ {c : Finset (Site d) | IsConn (c : Set (Site d)) ∧ b ∈ hull (c : Set (Site d))}
        swap
        · rw [indicator_of_notMem hc]
          exact bot_le
        rw [indicator_of_mem hc]
        refine le_trans (le_of_eq ?_) (ENNReal.le_tsum c.card)
        have h1 : 1 ≤ c.card := Finset.card_pos.2 (by simpa using hc.1.1)
        rw [if_pos ⟨hs1 _ c ⟨hc.1, hc.2, rfl⟩, h1⟩]
    _ = ∑' n : ℕ, ∑' c : Finset (Site d), (if c ∈ s n ∧ 1 ≤ n then ENNReal.ofReal (Real.exp (-κ * n)) else 0) :=
        ENNReal.tsum_comm
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (u n * Real.exp (-κ / 2)) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        rw [tsum_eq_sum (s := s n) (fun c hc => if_neg fun h => hc h.1)]
        by_cases hn : 1 ≤ n
        · rw [Finset.sum_congr rfl fun c hc => if_pos ⟨hc, hn⟩, Finset.sum_const, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hterm n hn))
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact_mod_cast hs2 n
        · rw [Finset.sum_eq_zero fun c _ => if_neg fun h => hn h.2]
          exact bot_le
    _ = ENNReal.ofReal (∑' n, u n * Real.exp (-κ / 2)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (hu0 n) (Real.exp_pos _).le) (hu.mul_right _)).symm
    _ ≤ ENNReal.ofReal (A * Real.exp (-κ / 2)) := by
        rw [tsum_mul_right]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hA2 (Real.exp_pos _).le)

end VdW
