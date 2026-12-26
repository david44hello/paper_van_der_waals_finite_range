-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.FieldProof1
public import VanDerWaals.Proofs.FieldProof4
public import VanDerWaals.Proofs.FieldProof5

/-!
# The entropy of a pattern that is constant outside of a random union of walls
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace VdW

variable {d : ℕ}

/-! ## Connected sets that contain a given block -/

/-- A finite family of connected sets with `n` blocks that contain `b` has at most `C0 ^ n` members. -/
theorem card_animals {C0 : ℕ} (hC : ∀ (b : Site d) (n : ℕ),
    {w : Set (Site d) | IsConn w ∧ b ∈ w ∧ w.Finite ∧ w.ncard = n}.Finite ∧
    {w : Set (Site d) | IsConn w ∧ b ∈ w ∧ w.Finite ∧ w.ncard = n}.ncard ≤ C0 ^ n) {b : Site d} {n : ℕ}
    {F : Finset (Finset (Site d))} (hF : ∀ c ∈ F, IsConn (c : Set (Site d)) ∧ b ∈ c ∧ c.card = n) :
    F.card ≤ C0 ^ n := by
  rw [← ncard_coe_finset F, ← ncard_image_of_injective _ Finset.coe_injective]
  refine (ncard_le_ncard ?_ (hC b n).1).trans (hC b n).2
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨h1, h2, h3⟩ := hF c hc
  exact ⟨h1, h2, c.finite_toSet, by simpa using h3⟩

/-- The partial sums of the geometric series with ratio `1/2`. -/
theorem sum_half (M : ℕ) : ∑ n ∈ Finset.Icc 1 M, (1 / 2 : ℝ) ^ n = 1 - (1 / 2) ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]
    ring

/-- The sum of `(2 C0) ^ (-|c|)` over connected sets that contain `b` is at most `1`. -/
theorem sum_animals {C0 : ℕ} (hC0 : 1 ≤ C0) (hC : ∀ (b : Site d) (n : ℕ),
    {w : Set (Site d) | IsConn w ∧ b ∈ w ∧ w.Finite ∧ w.ncard = n}.Finite ∧
    {w : Set (Site d) | IsConn w ∧ b ∈ w ∧ w.Finite ∧ w.ncard = n}.ncard ≤ C0 ^ n) {b : Site d}
    {F : Finset (Finset (Site d))} (hF : ∀ c ∈ F, IsConn (c : Set (Site d)) ∧ b ∈ c) :
    ∑ c ∈ F, ((2 * C0 : ℝ)⁻¹) ^ c.card ≤ 1 := by
  classical
  have hC0' : (1 : ℝ) ≤ C0 := by exact_mod_cast hC0
  have hmap : ∀ c ∈ F, c.card ∈ Finset.Icc 1 (F.sup Finset.card) := fun c hc =>
    Finset.mem_Icc.2 ⟨Finset.card_pos.2 ⟨b, (hF c hc).2⟩, Finset.le_sup (f := Finset.card) hc⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  calc ∑ n ∈ Finset.Icc 1 (F.sup Finset.card), ∑ c ∈ F with c.card = n, ((2 * C0 : ℝ)⁻¹) ^ c.card
      ≤ ∑ n ∈ Finset.Icc 1 (F.sup Finset.card), (1 / 2 : ℝ) ^ n := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.1 hc).2], Finset.sum_const, nsmul_eq_mul]
        have h1 : ((F.filter fun c => c.card = n).card : ℝ) ≤ (C0 : ℝ) ^ n := by
          have := card_animals hC (b := b) (n := n) (F := F.filter fun c => c.card = n) fun c hc =>
            ⟨(hF c (Finset.mem_filter.1 hc).1).1, (hF c (Finset.mem_filter.1 hc).1).2, (Finset.mem_filter.1 hc).2⟩
          exact_mod_cast this
        calc _ ≤ (C0 : ℝ) ^ n * ((2 * C0 : ℝ)⁻¹) ^ n := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (1 / 2) ^ n := by
            rw [← mul_pow]
            congr 1
            field_simp
    _ = 1 - (1 / 2 : ℝ) ^ (F.sup Finset.card) := sum_half _
    _ ≤ 1 := by
        have : (0 : ℝ) ≤ (1 / 2) ^ (F.sup Finset.card) := by positivity
        linarith

section

variable {Ω : Type} [MeasurableSpace Ω]

open Classical in
/-- The weight of a connected set: the probability that it is a component of `Γ`, and `(2 C0) ^ (-|c|)` if it
meets the boundary of the cube. -/
noncomputable def wt (P : Measure Ω) (Γ : Ω → Set (Site d)) (C0 K : ℕ) (c : Finset (Site d)) : ℝ :=
  P.real {w | IsComp (Γ w) (c : Set (Site d))} +
    if IsConn (c : Set (Site d)) ∧ ∃ b ∈ bdry d K, b ∈ c then ((2 * C0 : ℝ)⁻¹) ^ c.card else 0

/-- The weights are not negative. -/
theorem wt_nonneg (P : Measure Ω) (Γ : Ω → Set (Site d)) (C0 K : ℕ) (c : Finset (Site d)) :
    0 ≤ wt P Γ C0 K c := by
  rw [wt]
  refine add_nonneg measureReal_nonneg ?_
  split_ifs <;> positivity

open Classical in
/-- The part of a random set in the cube. -/
noncomputable def part (Γ : Ω → Set (Site d)) (K : ℕ) (w : Ω) : Finset (Site d) := (blockCube d K).filter fun b => b ∈ Γ w

/-- The members of `part Γ K w` are the blocks of the cube that lie in `Γ w`. -/
theorem mem_part {Γ : Ω → Set (Site d)} {K : ℕ} {w : Ω} {b : Site d} : b ∈ part Γ K w ↔ b ∈ blockCube d K ∧ b ∈ Γ w := by
  classical
  exact Finset.mem_filter

variable {P : Measure Ω} [IsProbabilityMeasure P] {Γ : Ω → Set (Site d)}

/-- The number of blocks of `Γ` in the cube as a sum of indicators. -/
theorem card_part (K : ℕ) (w : Ω) :
    ((part Γ K w).card : ℝ) = ∑ b ∈ blockCube d K, {w | b ∈ Γ w}.indicator (fun _ => (1 : ℝ)) w := by
  classical
  rw [part, Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun b _ => by simp [indicator_apply]

/-- The number of blocks of `Γ` in the cube is integrable. -/
theorem integrable_part (hΓ : ∀ b, Measurable fun w => b ∈ Γ w) (K : ℕ) :
    Integrable (fun w => ((part Γ K w).card : ℝ)) P := by
  simp only [card_part]
  exact integrable_finsetSum _ fun b _ => (integrable_const 1).indicator (measurableSet_setOf.2 (hΓ b))

/-- The mean number of blocks of `Γ` in the cube. -/
theorem integral_part (hΓ : ∀ b, Measurable fun w => b ∈ Γ w) {σ : ℝ} (hσ : ∀ b, P.real {w | b ∈ Γ w} = σ)
    (K : ℕ) : ∫ w, ((part Γ K w).card : ℝ) ∂P = σ * (K : ℝ) ^ d := by
  simp only [card_part]
  rw [integral_finsetSum _ fun b _ => (integrable_const 1).indicator (measurableSet_setOf.2 (hΓ b))]
  have h1 : ∀ b ∈ blockCube d K, ∫ w, {w | b ∈ Γ w}.indicator (fun _ => (1 : ℝ)) w ∂P = σ := by
    intro b _
    rw [integral_indicator_const _ (measurableSet_setOf.2 (hΓ b)), smul_eq_mul, mul_one, hσ b]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, card_box, nsmul_eq_mul]
  push_cast
  ring

/-- A component of `Γ` in the cube is a component of the part of `Γ` in the cube. -/
theorem comp_part {K : ℕ} {w : Ω} {c : Finset (Site d)} (hc : c ⊆ blockCube d K) (h : IsComp (Γ w) (c : Set (Site d))) :
    c ∈ comps (part Γ K w) := by
  refine mem_comps.2 (isComp_iff.2 ⟨h.isConn, fun x hx => ?_, fun x hx y hxy hy => ?_⟩)
  · exact mem_part.2 ⟨hc hx, h.sub hx⟩
  · exact h.nb hx (mem_part.1 hy).2 hxy

/-- A component of the part of `Γ` in the cube that does not meet the boundary is a component of `Γ`. -/
theorem part_comp {K : ℕ} {w : Ω} {c : Finset (Site d)} (h : c ∈ comps (part Γ K w))
    (hb : ¬ ∃ b ∈ bdry d K, b ∈ c) : IsComp (Γ w) (c : Set (Site d)) := by
  have h := mem_comps.1 h
  refine isComp_iff.2 ⟨h.isConn, fun x hx => (mem_part.1 (h.sub hx)).2, fun x hx y hxy hy => ?_⟩
  refine h.nb hx (mem_part.2 ⟨?_, hy⟩) hxy
  exact mem_box_of_nb (mem_part.1 (h.sub hx)).1 (fun hxb => hb ⟨x, hxb, hx⟩) hxy

/-- The sum of the weights. -/
theorem sum_wt (hΓ : ∀ b, Measurable fun w => b ∈ Γ w) {σ : ℝ} (hσ : ∀ b, P.real {w | b ∈ Γ w} = σ)
    {C0 : ℕ} (hC0 : 1 ≤ C0) (hC : ∀ (b : Site d) (n : ℕ),
    {w : Set (Site d) | IsConn w ∧ b ∈ w ∧ w.Finite ∧ w.ncard = n}.Finite ∧
    {w : Set (Site d) | IsConn w ∧ b ∈ w ∧ w.Finite ∧ w.ncard = n}.ncard ≤ C0 ^ n) (K : ℕ) :
    ∑ c ∈ (blockCube d K).powerset, wt P Γ C0 K c ≤ σ * (K : ℝ) ^ d + 2 * d * (K : ℝ) ^ (d - 1) := by
  classical
  simp only [wt]
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · have hm : ∀ c : Finset (Site d), MeasurableSet {w | IsComp (Γ w) (c : Set (Site d))} :=
      fun c => measurableSet_setOf.2 (measurable_isComp hΓ _)
    have hi : ∀ c : Finset (Site d),
        Integrable ({w | IsComp (Γ w) (c : Set (Site d))}.indicator fun _ => (1 : ℝ)) P :=
      fun c => (integrable_const 1).indicator (hm c)
    calc ∑ c ∈ (blockCube d K).powerset, P.real {w | IsComp (Γ w) (c : Set (Site d))}
        = ∫ w, ∑ c ∈ (blockCube d K).powerset, {w | IsComp (Γ w) (c : Set (Site d))}.indicator (fun _ => (1 : ℝ)) w ∂P := by
          rw [integral_finsetSum _ fun c _ => hi c]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [integral_indicator_const _ (hm c), smul_eq_mul, mul_one]
      _ ≤ ∫ w, ((part Γ K w).card : ℝ) ∂P := by
          refine integral_mono (integrable_finsetSum _ fun c _ => hi c) (integrable_part hΓ K) fun w => ?_
          have h1 : ∑ c ∈ (blockCube d K).powerset, {w | IsComp (Γ w) (c : Set (Site d))}.indicator (fun _ => (1 : ℝ)) w =
              (((blockCube d K).powerset.filter fun c : Finset (Site d) => IsComp (Γ w) (c : Set (Site d))).card : ℝ) := by
            rw [Finset.card_filter]
            push_cast
            exact Finset.sum_congr rfl fun c _ => by simp [indicator_apply]
          simp only [h1]
          have h2 : ((blockCube d K).powerset.filter fun c : Finset (Site d) => IsComp (Γ w) (c : Set (Site d))) ⊆ comps (part Γ K w) := by
            intro c hc
            obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hc
            exact comp_part (Finset.mem_powerset.1 h3) h4
          exact_mod_cast (Finset.card_le_card h2).trans (card_comps_le _)
      _ = σ * (K : ℝ) ^ d := integral_part hΓ hσ K
  · have hx0 : (0 : ℝ) ≤ (2 * C0 : ℝ)⁻¹ := by positivity
    calc ∑ c ∈ (blockCube d K).powerset,
          (if IsConn (c : Set (Site d)) ∧ ∃ b ∈ bdry d K, b ∈ c then ((2 * C0 : ℝ)⁻¹) ^ c.card else 0)
        ≤ ∑ c ∈ (blockCube d K).powerset, ∑ b ∈ bdry d K,
            (if IsConn (c : Set (Site d)) ∧ b ∈ c then ((2 * C0 : ℝ)⁻¹) ^ c.card else 0) := by
          refine Finset.sum_le_sum fun c _ => ?_
          have h0 : ∀ b ∈ bdry d K,
              (0 : ℝ) ≤ if IsConn (c : Set (Site d)) ∧ b ∈ c then ((2 * C0 : ℝ)⁻¹) ^ c.card else 0 := by
            intro b _
            split_ifs <;> positivity
          split_ifs with h
          · obtain ⟨h1, b, h2, h3⟩ := h
            refine le_trans (le_of_eq ?_) (Finset.single_le_sum h0 h2)
            rw [if_pos ⟨h1, h3⟩]
          · exact Finset.sum_nonneg h0
      _ = ∑ b ∈ bdry d K, ∑ c ∈ (blockCube d K).powerset.filter fun c : Finset (Site d) => IsConn (c : Set (Site d)) ∧ b ∈ c,
            ((2 * C0 : ℝ)⁻¹) ^ c.card := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => (Finset.sum_filter _ _).symm
      _ ≤ ∑ _b ∈ bdry d K, (1 : ℝ) :=
          Finset.sum_le_sum fun b _ => sum_animals hC0 hC fun c hc => (Finset.mem_filter.1 hc).2
      _ ≤ 2 * d * (K : ℝ) ^ (d - 1) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast card_bdry d K

/-- The entropy of a pattern that is constant on neighbors outside of `Γ`. -/
theorem patEntropy_le (hΓ : ∀ b, Measurable fun w => b ∈ Γ w) {σ κ : ℝ} (hκ : 0 ≤ κ)
    (hσ : ∀ b, P.real {w | b ∈ Γ w} = σ) {C0 : ℕ} (hC0 : 1 ≤ C0) (hC : ∀ (b : Site d) (n : ℕ),
    {w : Set (Site d) | IsConn w ∧ b ∈ w ∧ w.Finite ∧ w.ncard = n}.Finite ∧
    {w : Set (Site d) | IsConn w ∧ b ∈ w ∧ w.Finite ∧ w.ncard = n}.ncard ≤ C0 ^ n)
    (hcomp : ∀ c : Finset (Site d), P {w | IsComp (Γ w) (c : Set (Site d))} = 0 ∨
      Real.exp (-κ * c.card) ≤ P.real {w | IsComp (Γ w) (c : Set (Site d))})
    {Z : Ω → Site d → Fin 3} (hZ : ∀ b, Measurable fun w => Z w b)
    (hZΓ : ∀ᵐ w ∂P, ∀ b b', b ∉ Γ w → b' ∉ Γ w → Nb b b' → Z w b = Z w b') {K : ℕ} (hK : 1 ≤ K) :
    patEntropy P Z K ≤ (κ + (Real.log (2 * C0) + 3 ^ d * Real.log 3 + 1)) * σ * (K : ℝ) ^ d +
      (2 * d + Real.log 3) * (K : ℝ) ^ (d - 1) := by
  classical
  have hC0' : (1 : ℝ) ≤ C0 := by exact_mod_cast hC0
  set L := Real.log (2 * C0) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hexpL : Real.exp (-L) = (2 * C0 : ℝ)⁻¹ := by
    rw [Real.exp_neg, hL, Real.exp_log (by linarith)]
  set R : ℝ := σ * (K : ℝ) ^ d + 2 * d * (K : ℝ) ^ (d - 1) with hR
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let W : Finset (Site d) → ℝ := fun g => (∏ c ∈ comps g, wt P Γ C0 K c) / 3 ^ (3 ^ d * g.card + 1)
  have hW0 : ∀ g, 0 ≤ W g := fun g =>
    div_nonneg (Finset.prod_nonneg fun c _ => wt_nonneg P Γ C0 K c) (by positivity)
  let q : ((Fin d → Fin K) → Fin 3) → ℝ := fun z =>
    Real.exp (-R) * ∑ g ∈ (blockCube d K).powerset, if z ∈ pat d K g then W g else 0
  have hq0 : ∀ z, 0 ≤ q z := fun z => mul_nonneg (Real.exp_pos _).le
    (Finset.sum_nonneg fun g _ => by split_ifs <;> [exact hW0 g; exact le_rfl])
  have hq1 : ∑ z, q z ≤ 1 := by
    simp only [q]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h1 : ∀ g ∈ (blockCube d K).powerset, ∑ z, (if z ∈ pat d K g then W g else 0) ≤ ∏ c ∈ comps g, wt P Γ C0 K c := by
      intro g _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have h2 : ((pat d K g).card : ℝ) ≤ 3 ^ (3 ^ d * g.card + 1) := by exact_mod_cast card_pat hK g
      calc ((pat d K g).card : ℝ) * W g ≤ 3 ^ (3 ^ d * g.card + 1) * W g :=
            mul_le_mul_of_nonneg_right h2 (hW0 g)
        _ = _ := mul_div_cancel₀ _ (by positivity)
    calc Real.exp (-R) * ∑ g ∈ (blockCube d K).powerset, ∑ z, (if z ∈ pat d K g then W g else 0)
        ≤ Real.exp (-R) * Real.exp R := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          refine (Finset.sum_le_sum h1).trans ((sum_prod_comps _ fun c => wt_nonneg P Γ C0 K c).trans ?_)
          exact Real.exp_le_exp.2 (sum_wt hΓ hσ hC0 hC K)
      _ = 1 := by rw [← Real.exp_add]; simp
  let F : Ω → ℝ := fun w => (κ + L + 3 ^ d * Real.log 3) * (part Γ K w).card + (R + Real.log 3)
  have hF : Integrable F P := ((integrable_part hΓ K).const_mul _).add (integrable_const _)
  let X : Ω → (Fin d → Fin K) → Fin 3 := fun w b => Z w (boxSite b)
  have hX : ∀ z, MeasurableSet {w | X w = z} := fun z =>
    (measurable_pi_iff.2 fun b => hZ (boxSite b) : Measurable X) (measurableSet_singleton z)
  have hae : ∀ᵐ w ∂P, ∀ c : Finset (Site d), P {w | IsComp (Γ w) (c : Set (Site d))} = 0 →
      ¬ IsComp (Γ w) (c : Set (Site d)) := by
    rw [ae_all_iff]
    intro c
    by_cases h : P {w | IsComp (Γ w) (c : Set (Site d))} = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with w hw _ using hw
    · exact Eventually.of_forall fun w h' => absurd h' h
  have hmain : ∀ᵐ w ∂P, Real.exp (-F w) ≤ q (X w) := by
    filter_upwards [hae, hZΓ] with w h1 h2
    set g := part Γ K w with hg
    have hgB : g ∈ (blockCube d K).powerset := Finset.mem_powerset.2 fun x hx => (mem_part.1 hx).1
    have hpat : X w ∈ pat d K g := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun b b' hb hb' hbb => ?_⟩
      exact h2 _ _ (fun h => hb (mem_part.2 ⟨boxSite_mem b, h⟩)) (fun h => hb' (mem_part.2 ⟨boxSite_mem b', h⟩)) hbb
    have hwt : ∀ c ∈ comps g, Real.exp (-(κ + L) * c.card) ≤ wt P Γ C0 K c := by
      intro c hc
      have hn : (0 : ℝ) ≤ c.card := Nat.cast_nonneg _
      rw [wt]
      by_cases hb : ∃ b ∈ bdry d K, b ∈ c
      · rw [if_pos ⟨(mem_comps.1 hc).isConn, hb⟩, ← hexpL, ← Real.exp_nat_mul]
        refine le_trans (Real.exp_le_exp.2 ?_) (le_add_of_nonneg_left measureReal_nonneg)
        nlinarith [mul_nonneg hκ hn]
      · rw [if_neg fun h => hb h.2, add_zero]
        rcases hcomp c with h3 | h3
        · exact absurd (part_comp hc hb) (h1 c h3)
        · refine le_trans (Real.exp_le_exp.2 ?_) h3
          nlinarith [mul_nonneg hL0 hn]
    have hprod := exp_le_prod_comps hwt
    have h3 : (3 : ℝ) ^ (3 ^ d * g.card + 1) = Real.exp ((3 ^ d * g.card + 1) * Real.log 3) := by
      rw [← Real.exp_log (show (0 : ℝ) < 3 ^ (3 ^ d * g.card + 1) by positivity), Real.log_pow]
      push_cast
      rfl
    calc Real.exp (-F w) = Real.exp (-R) * (Real.exp (-(κ + L) * g.card) / 3 ^ (3 ^ d * g.card + 1)) := by
          rw [h3, ← Real.exp_sub, ← Real.exp_add]
          congr 1
          simp only [F]
          ring
      _ ≤ Real.exp (-R) * W g := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          exact div_le_div_of_nonneg_right hprod (by positivity)
      _ ≤ q (X w) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          refine le_trans (le_of_eq (if_pos hpat).symm)
            (Finset.single_le_sum (f := fun g => if X w ∈ pat d K g then W g else 0) (fun g _ => ?_) hgB)
          show (0 : ℝ) ≤ if X w ∈ pat d K g then W g else 0
          split_ifs <;> [exact hW0 g; exact le_rfl]
  have h1 := entropy_le hX hq0 hq1 hF hmain
  have h2 : patEntropy P Z K = ∑ z, Real.negMulLog (P.real {w | X w = z}) := by
    rw [patEntropy]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 2
    ext w
    exact funext_iff.symm
  have h3 : ∫ w, F w ∂P = (κ + L + 3 ^ d * Real.log 3) * (σ * (K : ℝ) ^ d) + (R + Real.log 3) := by
    simp only [F]
    rw [integral_add ((integrable_part hΓ K).const_mul _) (integrable_const _), integral_const_mul,
      integral_part hΓ hσ K]
    simp
  have h4 : (1 : ℝ) ≤ (K : ℝ) ^ (d - 1) := one_le_pow₀ (by exact_mod_cast hK)
  rw [h2]
  refine h1.trans ?_
  rw [h3, hR]
  nlinarith [mul_le_mul_of_nonneg_left h4 hl3.le]

end

end VdW
