-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.GlueEntropyProof2

/-!
# Gluing, part 3: the cut blocks and the number of points near a point
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace VdW.Shearer

variable {d : ℕ}

/-! ## The strip that is cut off -/

lemma prod_single {k : Fin d} (a c : ℝ) : ∏ j : Fin d, (if j = k then a else c) = a * c ^ (d - 1) := by
  classical
  rw [Fintype.prod_eq_mul_prod_compl k, if_pos rfl]
  congr 1
  rw [Finset.prod_congr rfl (g := fun _ => c) (fun j hj => if_neg (by simpa using hj)), Finset.prod_const,
    Finset.card_compl, Finset.card_singleton, Fintype.card_fin]

/-- The part of a cube with side `l` whose coordinate `k` is in the last interval of length `r`. -/
def slab (v : Pt d) (l r : ℝ) (k : Fin d) : Set (Pt d) :=
  rect (fun j => if j = k then v j + (l - r) else v j) (fun j => if j = k then r else l)

lemma cube_diff_subset {v : Pt d} {l r : ℝ} : cube v l \ cube v (l - r) ⊆ ⋃ k, slab v l r k := by
  rintro x ⟨h1, h2⟩
  have h3 : ∃ k, ¬ x k < v k + (l - r) := by
    by_contra h
    push Not at h
    exact h2 fun k hk => ⟨(h1 k hk).1, h k⟩
  obtain ⟨k, hk⟩ := h3
  rw [mem_iUnion]
  refine ⟨k, fun j hj => ?_⟩
  have h4 := h1 j hj
  simp only [mem_Ico] at h4 ⊢
  split_ifs with h
  · subst h; exact ⟨not_lt.1 hk, by linarith [h4.2]⟩
  · exact h4

/-- The constant in the bound for the number of points in the strip. -/
noncomputable def cStrip (d : ℕ) (r : ℝ) : ℝ := d * (((d + 1) * r + 2) * (d + 3) ^ (d - 1))

lemma cStrip_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ cStrip d r := by unfold cStrip; positivity

lemma card_strip_le {X : Conf d} (hX : HC X) (v : Pt d) {l r : ℝ} (hl : 1 ≤ l) (hr : 0 ≤ r) :
    ((ptsIn X (cube v l \ cube v (l - r))).card : ℝ) ≤ cStrip d r * l ^ (d - 1) := by
  classical
  have hs : ∀ k j : Fin d, 0 ≤ (if j = k then r else l) := by intro k j; split_ifs <;> linarith
  have hB : ∀ k, Bdd (slab v l r k) := fun k => bdd_rect _ _ (hs k)
  have h1 : ptsIn X (cube v l \ cube v (l - r)) ⊆ Finset.univ.biUnion fun k => ptsIn X (slab v l r k) := by
    intro x hx
    have h2 := mem_of_mem_ptsIn hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 (cube_diff_subset h2.2)
    exact Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, (mem_ptsIn hX (hB k)).2 ⟨h2.1, hk⟩⟩
  have h3 : ∀ k, ((ptsIn X (slab v l r k)).card : ℝ) ≤ ((d + 1) * r + 2) * (d + 3) ^ (d - 1) * l ^ (d - 1) := by
    intro k
    refine (card_ptsIn_rect hX _ _ (hs k)).trans ?_
    rw [cellBound, mul_assoc, ← mul_pow, ← prod_single (k := k)]
    refine Finset.prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_
    · have := hs k j; positivity
    · split_ifs
      · exact le_rfl
      · nlinarith
  calc ((ptsIn X (cube v l \ cube v (l - r))).card : ℝ)
      ≤ ((Finset.univ.biUnion fun k => ptsIn X (slab v l r k)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card h1
    _ ≤ ∑ k, ((ptsIn X (slab v l r k)).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _k : Fin d, ((d + 1) * r + 2) * (d + 3) ^ (d - 1) * l ^ (d - 1) := Finset.sum_le_sum fun k _ => h3 k
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, cStrip]; ring

lemma volume_strip_le (v : Pt d) {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) :
    volume.real (cube v l \ cube v (l - r)) ≤ d * r * l ^ (d - 1) := by
  have hs : ∀ k j : Fin d, 0 ≤ (if j = k then r else l) := by intro k j; split_ifs <;> linarith
  have h1 : ∀ k, volume.real (slab v l r k) = r * l ^ (d - 1) := by
    intro k
    rw [measureReal_def, slab, rect, volume_pi_pi, ENNReal.toReal_prod, ← prod_single (k := k)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Real.volume_Ico, add_sub_cancel_left, ENNReal.toReal_ofReal (hs k j)]
  have h2 : volume (⋃ k, slab v l r k) ≠ ∞ :=
    ((measure_iUnion_fintype_le _ _).trans_lt (ENNReal.sum_lt_top.2 fun k _ =>
      (bdd_rect _ _ (hs k)).volume_ne_top.lt_top)).ne
  calc volume.real (cube v l \ cube v (l - r)) ≤ volume.real (⋃ k, slab v l r k) :=
        measureReal_mono cube_diff_subset h2
    _ ≤ ∑ k, volume.real (slab v l r k) := measureReal_iUnion_fintype_le _
    _ = _ := by simp_rw [h1]; simp [mul_assoc]

/-! ## The number of points in a block and the attraction of a point -/

lemma card_blk_le {X : Conf d} (hX : HC X) (b : Site d) {l : ℝ} (hl : 1 ≤ l) :
    ((ptsIn X (blk l b)).card : ℝ) ≤ (d + 3) ^ d * l ^ d := by
  refine (card_ptsIn_rect hX _ _ fun _ => by linarith).trans ?_
  rw [cellBound, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) d

lemma kac_nonneg {J : Pt d → ℝ} (hJ : IsLongForce J) {γ : ℝ} (hγ : 0 < γ) (x : Pt d) : 0 ≤ kac J γ x :=
  mul_nonneg (by positivity) (hJ.nonneg _)

lemma kac_le {J : Pt d → ℝ} {B : ℝ} (hB : ∀ x, J x ≤ B) {γ : ℝ} (hγ : 0 < γ) (x : Pt d) :
    kac J γ x ≤ γ ^ d * B := mul_le_mul_of_nonneg_left (hB _) (by positivity)

lemma kac_eq_zero {J : Pt d → ℝ} (hJ : IsLongForce J) {γ : ℝ} (hγ : 0 < γ) {x : Pt d} (h : 1 / γ < ‖x‖) :
    kac J γ x = 0 := by
  rw [kac, hJ.support, mul_zero]
  intro h1
  refine absurd h (not_lt.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_))
  have h2 := h1 k (mem_univ k)
  simp only [Pi.smul_apply, smul_eq_mul, mem_Icc] at h2
  have h3 : |γ * x k| ≤ 1 := abs_le.2 h2
  rw [abs_mul, abs_of_pos hγ] at h3
  rw [Real.norm_eq_abs, le_div_iff₀ hγ, mul_comm]; exact h3

/-- The blocks that meet the cube with center `x` and radius `1/γ`. -/
noncomputable def nearBlocks (l γ : ℝ) (x : Pt d) : Finset (Site d) :=
  Fintype.piFinset fun k => Finset.Icc ⌈(x k - 1 / γ - l) / l⌉ ⌊(x k + 1 / γ) / l⌋

lemma mem_nearBlocks {l γ : ℝ} (hl : 0 < l) {x y : Pt d} {b : Site d} (hy : y ∈ blk l b)
    (h : ‖x - y‖ ≤ 1 / γ) : b ∈ nearBlocks l γ x := by
  simp only [nearBlocks, Fintype.mem_piFinset, Finset.mem_Icc]
  intro k
  have h1 := hy k (mem_univ k)
  have h2 := (norm_le_pi_norm (x - y) k).trans h
  simp only [corner, mem_Ico] at h1
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le] at h2
  constructor
  · rw [Int.ceil_le, div_le_iff₀ hl]; nlinarith [h1.2, h2.2]
  · rw [Int.le_floor, le_div_iff₀ hl]; nlinarith [h1.1, h2.1]

lemma card_nearBlocks_le {l γ : ℝ} (hl : 0 < l) (hγ : 0 < γ) (hlγ : l * γ ≤ 1) (x : Pt d) :
    ((nearBlocks l γ x).card : ℝ) ≤ (4 / (l * γ)) ^ d := by
  have hlγ0 : 0 < l * γ := by positivity
  have h0 : 1 ≤ 1 / (l * γ) := by rw [le_div_iff₀ hlγ0]; linarith
  have e4 : 4 / (l * γ) = 4 * (1 / (l * γ)) := by ring
  rw [nearBlocks, Fintype.card_piFinset, Nat.cast_prod]
  calc ∏ k, ((Finset.Icc ⌈(x k - 1 / γ - l) / l⌉ ⌊(x k + 1 / γ) / l⌋).card : ℝ)
      ≤ ∏ _k : Fin d, 4 / (l * γ) := by
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun k _ => ?_
        rw [Int.card_Icc]
        rcases le_total 0 (⌊(x k + 1 / γ) / l⌋ + 1 - ⌈(x k - 1 / γ - l) / l⌉) with h | h
        · have e1 : ((⌊(x k + 1 / γ) / l⌋ + 1 - ⌈(x k - 1 / γ - l) / l⌉).toNat : ℝ)
              = ((⌊(x k + 1 / γ) / l⌋ + 1 - ⌈(x k - 1 / γ - l) / l⌉ : ℤ) : ℝ) := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
          rw [e1]; push_cast
          have h1 := Int.floor_le ((x k + 1 / γ) / l)
          have h2 := Int.le_ceil ((x k - 1 / γ - l) / l)
          have e2 : (x k + 1 / γ) / l - (x k - 1 / γ - l) / l = 2 * (1 / (l * γ)) + 1 := by
            field_simp; ring
          rw [e4]; linarith
        · rw [Int.toNat_of_nonpos h]; simp only [Nat.cast_zero]; positivity
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The attraction between one point and all points of a configuration that has in each block at most as many points as the
hard core condition allows. -/
lemma sum_kac_le {J : Pt d → ℝ} (hJ : IsLongForce J) {B : ℝ} (hB : ∀ x, J x ≤ B) {γ l : ℝ} (hγ : 0 < γ)
    (hl : 1 ≤ l) (hlγ : l * γ ≤ 1) (Λ : Finset (Site d)) (P : Site d → Finset (Pt d))
    (hP : ∀ b ∈ Λ, ∀ y ∈ P b, y ∈ blk l b) (hc : ∀ b ∈ Λ, ((P b).card : ℝ) ≤ (d + 3) ^ d * l ^ d) (x : Pt d) :
    ∑ b ∈ Λ, ∑ y ∈ P b, kac J γ (x - y) ≤ B * 4 ^ d * (d + 3) ^ d := by
  classical
  have hl0 : 0 < l := by linarith
  have hB0 : 0 ≤ B := (hJ.nonneg 0).trans (hB 0)
  have h1 : ∀ b ∈ Λ, b ∉ nearBlocks l γ x → ∑ y ∈ P b, kac J γ (x - y) = 0 := by
    intro b hb hbn
    refine Finset.sum_eq_zero fun y hy => kac_eq_zero hJ hγ ?_
    by_contra h
    exact hbn (mem_nearBlocks hl0 (hP b hb y hy) (not_lt.1 h))
  have h2 : ∀ b ∈ Λ, ∑ y ∈ P b, kac J γ (x - y) ≤ (d + 3) ^ d * l ^ d * (γ ^ d * B) := by
    intro b hb
    calc ∑ y ∈ P b, kac J γ (x - y) ≤ ∑ _y ∈ P b, γ ^ d * B := Finset.sum_le_sum fun y _ => kac_le hB hγ _
      _ = (P b).card * (γ ^ d * B) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (hc b hb) (by positivity)
  have hlγ0 : 0 < l * γ := by positivity
  calc ∑ b ∈ Λ, ∑ y ∈ P b, kac J γ (x - y)
      = ∑ b ∈ Λ.filter (· ∈ nearBlocks l γ x), ∑ y ∈ P b, kac J γ (x - y) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun b hb => ?_
        split_ifs with h
        · rfl
        · exact h1 b hb h
    _ ≤ ∑ _b ∈ Λ.filter (· ∈ nearBlocks l γ x), (d + 3) ^ d * l ^ d * (γ ^ d * B) :=
        Finset.sum_le_sum fun b hb => h2 b (Finset.mem_filter.1 hb).1
    _ = ((Λ.filter (· ∈ nearBlocks l γ x)).card : ℝ) * ((d + 3) ^ d * l ^ d * (γ ^ d * B)) := by simp
    _ ≤ (4 / (l * γ)) ^ d * ((d + 3) ^ d * l ^ d * (γ ^ d * B)) := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ (card_nearBlocks_le hl0 hγ hlγ x)) (by positivity)
        exact_mod_cast Finset.card_le_card fun b hb => (Finset.mem_filter.1 hb).2
    _ = _ := by
        rw [div_pow, mul_pow]
        field_simp

/-! ## The blocks after the cut -/

/-- The block `b` has a neighbor in the cube of `K^d` blocks with another owner. -/
def CutB {m : ℕ} (K : ℕ) (o : Site d → Option (Fin m)) (b : Site d) : Prop :=
  ∃ b' ∈ latBox d K, Nb b b' ∧ o b ≠ o b'

open Classical in
/-- The part of a block that is kept: the whole block, or the cube with side `l - r` if the block is cut. -/
noncomputable def kb {m : ℕ} (l r : ℝ) (K : ℕ) (o : Site d → Option (Fin m)) (b : Site d) : Set (Pt d) :=
  cube (corner l b) (if CutB K o b then l - r else l)

section Cut

variable {m : ℕ} {l r : ℝ} {K : ℕ} {o : Site d → Option (Fin m)}

lemma measurableSet_kb (b : Site d) : MeasurableSet (kb l r K o b) := measurableSet_cube _ _

lemma kb_subset (hr : 0 ≤ r) (b : Site d) : kb l r K o b ⊆ blk l b := by
  intro x hx k hk
  have h := hx k hk
  refine ⟨h.1, h.2.trans_le ?_⟩
  split_ifs <;> simp only <;> linarith

lemma bdd_kb (hl : 0 ≤ l) (hr : 0 ≤ r) (b : Site d) : Bdd (kb l r K o b) := (bdd_blk hl b).mono (kb_subset hr b)

lemma kb_of_not_cut {b : Site d} (h : ¬ CutB K o b) : kb l r K o b = blk l b := by rw [kb, if_neg h]; rfl

/-- Two blocks with different owners have a distance of at least `r` after the cut. -/
lemma kb_gap (hl : 0 < l) (hr : 0 ≤ r) (hrl : r ≤ l) {b b' : Site d} (hb : b ∈ latBox d K) (hb' : b' ∈ latBox d K)
    (h : o b ≠ o b') {x y : Pt d} (hx : x ∈ kb l r K o b) (hy : y ∈ kb l r K o b') : r ≤ ‖x - y‖ := by
  have hne : b ≠ b' := fun e => h (by rw [e])
  by_cases hN : ∀ k, |b k - b' k| ≤ 1
  · have c1 : CutB K o b := ⟨b', hb', ⟨hne, hN⟩, h⟩
    have c2 : CutB K o b' := ⟨b, hb, ⟨hne.symm, fun k => by rw [abs_sub_comm]; exact hN k⟩, h.symm⟩
    rw [kb, if_pos c1] at hx
    rw [kb, if_pos c2] at hy
    have := corner_gap hl hne hx hy
    linarith
  · push Not at hN
    obtain ⟨k, hk⟩ := hN
    have h1 := kb_subset hr b hx k (mem_univ k)
    have h2 := kb_subset hr b' hy k (mem_univ k)
    simp only [corner, mem_Ico] at h1 h2
    have h3 := norm_le_pi_norm (x - y) k
    rw [Pi.sub_apply, Real.norm_eq_abs] at h3
    refine le_trans ?_ h3
    rcases lt_abs.1 hk with h4 | h4
    · have h5 : (b' k : ℝ) + 2 ≤ b k := by
        have : b' k + 2 ≤ b k := by omega
        exact_mod_cast this
      refine le_trans ?_ (le_abs_self _)
      nlinarith [h2.2, h1.1]
    · have h5 : (b k : ℝ) + 2 ≤ b' k := by
        have : b k + 2 ≤ b' k := by omega
        exact_mod_cast this
      rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      nlinarith [h1.2, h2.1]

open Classical in
lemma volume_blk_diff_kb (hl : 0 ≤ l) (hr : 0 ≤ r) (b : Site d) :
    volume.real (blk l b \ kb l r K o b) ≤ if CutB K o b then d * r * l ^ (d - 1) else 0 := by
  split_ifs with h
  · rw [kb, if_pos h]; exact volume_strip_le _ hl hr
  · rw [kb_of_not_cut h]; simp

open Classical in
lemma card_blk_diff_kb {X : Conf d} (hX : HC X) (hl : 1 ≤ l) (hr : 0 ≤ r) (b : Site d) :
    ((ptsIn X (blk l b) \ ptsIn X (kb l r K o b)).card : ℝ) ≤ if CutB K o b then cStrip d r * l ^ (d - 1) else 0 := by
  have hl0 : 0 ≤ l := by linarith
  split_ifs with h
  · refine le_trans ?_ (card_strip_le hX (corner l b) hl hr)
    refine Nat.cast_le.2 (Finset.card_le_card fun x hx => ?_)
    rw [Finset.mem_sdiff, mem_ptsIn hX (bdd_blk hl0 b), mem_ptsIn hX (bdd_kb hl0 hr b), kb, if_pos h] at hx
    refine (mem_ptsIn hX ((bdd_blk hl0 b).mono diff_subset)).2 ⟨hx.1.1, hx.1.2, fun h1 => hx.2 ⟨hx.1.1, h1⟩⟩
  · rw [kb_of_not_cut h]; simp

end Cut

end VdW.Shearer
