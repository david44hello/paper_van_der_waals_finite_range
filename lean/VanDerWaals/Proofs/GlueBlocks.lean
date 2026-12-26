-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.GlueCopies

/-!
# Energies of blocks

Bounds, translations and measurability of the block quantities, the integral of `J` as a sum over blocks, and sums over pairs of blocks
in a large cube.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace VdW.Glue

variable {d : ℕ}

/-! ## Geometry of the blocks -/

lemma bdd_blk {l : ℝ} (hl : 0 ≤ l) (b : Site d) : Bdd (blk l b) := bdd_cube _ hl

lemma measurableSet_blk (l : ℝ) (b : Site d) : MeasurableSet (blk l b) := measurableSet_cube _ _

lemma mem_near {D : ℕ} {k : Site d} : k ∈ near d D ↔ ∀ i, |k i| ≤ D := by
  simp only [near, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

lemma zero_mem_near (D : ℕ) : (0 : Site d) ∈ near d D := mem_near.2 fun i => by simp

lemma near_mono {D D' : ℕ} (h : D ≤ D') : near d D ⊆ near d D' := fun k hk =>
  mem_near.2 fun i => (mem_near.1 hk i).trans (by exact_mod_cast h)

/-- The distance of two blocks. -/
lemma blk_gap {l : ℝ} (hl : 0 < l) {b b' : Site d} {i : Fin d} {n : ℤ} (h : n ≤ |b' i - b i|) {x y : Pt d}
    (hx : x ∈ blk l b) (hy : y ∈ blk l b') : ((n : ℝ) - 1) * l < ‖x - y‖ := by
  have h1 := hx i (mem_univ i)
  have h2 := hy i (mem_univ i)
  simp only [corner, mem_Ico] at h1 h2
  have h3 := norm_le_pi_norm (x - y) i
  rw [Pi.sub_apply, Real.norm_eq_abs] at h3
  refine lt_of_lt_of_le ?_ h3
  rcases le_abs.1 h with h4 | h4
  · have h5 : (n : ℝ) ≤ b' i - b i := by exact_mod_cast h4
    rw [abs_sub_comm]
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    nlinarith [h1.2, h2.1]
  · have h5 : (n : ℝ) ≤ -(b' i - b i) := by exact_mod_cast h4
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    nlinarith [h2.2, h1.1]

/-! ## Translations -/

lemma core_shift (v : Pt d) (X : Conf d) : core (X.shift v) = (core X).shift v := by
  by_cases h : HC X
  · rw [core_eq h, core_eq (h.shift v)]
  · have h' : ¬ HC (X.shift v) := fun hh => h ((HC_shift_iff v).1 hh)
    rw [core, if_neg h', core, if_neg h]
    ext x; simp [emptyConf, Conf.shift]

lemma blk_preimage (l : ℝ) (a b : Site d) : (fun x : Pt d => x + -(corner l a)) ⁻¹' blk l b = blk l (a + b) := by
  rw [blk, cube_preimage, blk]
  congr 1
  ext k; simp [corner]; ring

lemma eb_shift (u : Pt d → ℝ) (l : ℝ) (X Y : Conf d) (a b b' : Site d) :
    eb u l (X.shift (-(corner l a))) (Y.shift (-(corner l a))) b b' = eb u l X Y (a + b) (a + b') := by
  rw [eb, core_shift, core_shift, cross_shift, blk_preimage, blk_preimage, eb]

lemma num_shift (l : ℝ) (X : Conf d) (a b : Site d) : num l (X.shift (-(corner l a))) b = num l X (a + b) := by
  rw [num, core_shift, ptsIn_shift, Finset.card_map, blk_preimage, num]

lemma nn_shift (l r : ℝ) (X : Conf d) (a b : Site d) : nn l r (X.shift (-(corner l a))) b = nn l r X (a + b) := by
  rw [nn, num_shift, nn]

lemma mp_shift {ω : Measure (Conf d)} (hω : IsState ω) (v : Pt d) : MeasurePreserving (Conf.shift v) ω ω :=
  ⟨measurable_shift v, hω.invariant v⟩

/-! ## Bounds and measurability -/

lemma num_nonneg (l : ℝ) (X : Conf d) (b : Site d) : 0 ≤ num l X b := by unfold num; positivity

lemma num_le {l : ℝ} (hl : 2 ≤ l) (X : Conf d) (b : Site d) : num l X b ≤ ((d + 2) * l) ^ d := by
  refine (card_ptsIn_rect (HC_core X) _ _ fun _ => by linarith).trans ?_
  rw [cellBound, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (by positivity) (by linarith) d

lemma nn_nonneg {l r : ℝ} (hl : 2 ≤ l) (hr : 1 ≤ r) (X : Conf d) (b : Site d) : 0 ≤ nn l r X b :=
  div_nonneg (num_nonneg l X b) (by positivity)

lemma nn_le {l r : ℝ} (hl : 2 ≤ l) (hr : 1 ≤ r) (X : Conf d) (b : Site d) : nn l r X b ≤ (d + 2) ^ d := by
  have h0 : 0 < l + r := by linarith
  rw [nn, div_le_iff₀ (by positivity), ← mul_pow]
  refine (num_le hl X b).trans (pow_le_pow_left₀ (by positivity) ?_ d)
  have : (0:ℝ) ≤ d + 2 := by positivity
  nlinarith

lemma BM_num {l : ℝ} (hl : 2 ≤ l) (b : Site d) : BM fun X : Conf d => num l X b := by
  refine ⟨measurable_card measurable_core HC_core (bdd_blk (by linarith) b) (measurableSet_blk l b),
    ((d + 2) * l) ^ d, fun X => ?_⟩
  rw [abs_of_nonneg (num_nonneg l X b)]; exact num_le hl X b

lemma BM_nn {l r : ℝ} (hl : 2 ≤ l) (b : Site d) : BM fun X : Conf d => nn l r X b := by
  unfold nn
  simp only [div_eq_mul_inv]
  exact (BM_num hl b).mul (BM.const _)

lemma abs_cross_le_two {u : Pt d → ℝ} {c : ℝ} (hc : 0 ≤ c) (hu : ∀ x, |u x| ≤ c) (X Y : Conf d) (U V : Set (Pt d)) :
    |cross u X U Y V| ≤ (ptsIn X U).card * ((ptsIn Y V).card * c) := by
  classical
  rw [cross]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun y _ => ?_
  split_ifs
  · simpa using hc
  · exact hu _

lemma measurable_kac {J : Pt d → ℝ} (hJ : IsLongForce J) (γ : ℝ) : Measurable (kac J γ) :=
  (hJ.measurable.comp (measurable_const_smul γ)).const_mul _

lemma BM_eb_kac {J : Pt d → ℝ} (hJ : IsLongForce J) {γ l : ℝ} (hγ : 0 < γ) (hl : 2 ≤ l) (b b' : Site d) :
    BM fun p : Conf d × Conf d => eb (kac J γ) l p.1 p.2 b b' := by
  obtain ⟨c, hc⟩ := hJ.bounded
  have hc0 : 0 ≤ c := (hJ.nonneg 0).trans (hc 0)
  refine ⟨measurable_cross (measurable_kac hJ γ) (measurable_core.comp measurable_fst) (fun _ => HC_core _)
    (measurable_core.comp measurable_snd) (fun _ => HC_core _) (bdd_blk (by linarith) b) (measurableSet_blk l b)
    (bdd_blk (by linarith) b') (measurableSet_blk l b'), ((d + 2) * l) ^ d * (((d + 2) * l) ^ d * (γ ^ d * c)), fun p => ?_⟩
  refine (abs_cross_le_two (c := γ ^ d * c) (by positivity) (fun x => ?_) _ _ _ _).trans ?_
  · rw [kac, abs_of_nonneg (mul_nonneg (by positivity) (hJ.nonneg _))]
    exact mul_le_mul_of_nonneg_left (hc _) (by positivity)
  · have h1 := num_le hl p.1 b
    have h2 := num_le hl p.2 b'
    rw [num] at h1 h2
    gcongr

lemma tame_short {φ : Pt d → ℝ} {r : ℝ} (hφ : IsShortForce φ r) : ∃ c : ℝ, Tame φ r c := by
  obtain ⟨c, hc⟩ := hφ.bounded
  exact ⟨|c|, hφ.one_le, abs_nonneg _, hφ.even, hφ.measurable, fun x hx => (hc x hx).trans (le_abs_self c),
    fun x hx => hφ.range x (hx.le.trans (norm_le_eucl x))⟩

lemma BM_eb_tame {u : Pt d → ℝ} {R c l : ℝ} (hu : Tame u R c) (hl : 2 ≤ l) (b b' : Site d) :
    BM fun X : Conf d => eb u l X X b b' := by
  have hb := bdd_blk (d := d) (l := l) (by linarith)
  refine ⟨measurable_cross hu.measurable measurable_core HC_core measurable_core HC_core (hb b) (measurableSet_blk l b)
    (hb b') (measurableSet_blk l b'), ((d + 2) * l) ^ d * siteBound d R c, fun X => ?_⟩
  refine (abs_cross_le hu (HC_core X) (hb b) (hb b')).trans ?_
  exact mul_le_mul_of_nonneg_right (num_le hl X b) (siteBound_nonneg hu)

lemma cross_sub (u u' : Pt d → ℝ) (X Y : Conf d) (U V : Set (Pt d)) :
    cross (fun x => u x - u' x) X U Y V = cross u X U Y V - cross u' X U Y V := by
  classical
  simp only [cross, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

lemma eb_pot (φ J : Pt d → ℝ) (γ l : ℝ) (X Y : Conf d) (b b' : Site d) :
    eb (pot φ J γ) l X Y b b' = eb φ l X Y b b' - eb (kac J γ) l X Y b b' :=
  cross_sub φ (kac J γ) _ _ _ _

lemma BM_eb_pot {φ J : Pt d → ℝ} {r γ l : ℝ} (hφ : IsShortForce φ r) (hJ : IsLongForce J) (hγ : 0 < γ) (hl : 2 ≤ l)
    (b b' : Site d) : BM fun X : Conf d => eb (pot φ J γ) l X X b b' := by
  obtain ⟨c, hc⟩ := tame_short hφ
  simp only [eb_pot]
  exact (BM_eb_tame hc hl b b').sub
    ((BM_eb_kac hJ hγ hl b b').comp (h := fun X : Conf d => (X, X)) (measurable_id.prodMk measurable_id))

/-! ## Vanishing energies -/

lemma cross_eq_zero {u : Pt d → ℝ} {X Y : Conf d} {U V : Set (Pt d)} (h : ∀ x ∈ U, ∀ y ∈ V, u (x - y) = 0) :
    cross u X U Y V = 0 := by
  classical
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
  split_ifs
  · rfl
  · exact h x (mem_of_mem_ptsIn hx).2 y (mem_of_mem_ptsIn hy).2

lemma kac_eq_zero {J : Pt d → ℝ} (hJ : IsLongForce J) {γ : ℝ} (hγ : 0 < γ) {x : Pt d} (hx : 1 / γ < ‖x‖) : kac J γ x = 0 := by
  rw [kac, hJ.support, mul_zero]
  intro h
  have h1 : ‖γ • x‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    have := h i (mem_univ i)
    rw [Real.norm_eq_abs, abs_le]; exact ⟨this.1, this.2⟩
  rw [norm_smul, Real.norm_of_nonneg hγ.le] at h1
  rw [div_lt_iff₀ hγ] at hx
  linarith

/-- The short force between two blocks that are not neighbors is zero. -/
lemma eb_short_eq_zero {φ : Pt d → ℝ} {r l : ℝ} (hφ : IsShortForce φ r) (hl : 2 ≤ l) (hrl : r ≤ l) (X Y : Conf d) {b k : Site d}
    (hk : k ∉ near d 1) : eb φ l X Y b (b + k) = 0 := by
  rw [mem_near] at hk
  push Not at hk
  obtain ⟨i, hi⟩ := hk
  refine cross_eq_zero fun x hx y hy => hφ.range _ ?_
  have h1 := blk_gap (i := i) (n := 2) (by linarith) (by rw [Pi.add_apply, add_sub_cancel_left]; push_cast at hi; omega) hx hy
  have h2 := norm_le_eucl (x - y)
  push_cast at h1
  linarith

/-- The long force between two blocks at a large distance is zero. -/
lemma eb_kac_eq_zero {J : Pt d → ℝ} (hJ : IsLongForce J) {γ l : ℝ} {D : ℕ} (hγ : 0 < γ) (hl : 2 ≤ l)
    (hD : 1 / (l * γ) + 1 ≤ D) (X Y : Conf d) {b k : Site d} (hk : k ∉ near d D) : eb (kac J γ) l X Y b (b + k) = 0 := by
  rw [mem_near] at hk
  push Not at hk
  obtain ⟨i, hi⟩ := hk
  refine cross_eq_zero fun x hx y hy => kac_eq_zero hJ hγ ?_
  have hl0 : 0 < l := by linarith
  refine lt_of_le_of_lt ?_ (blk_gap (n := D) hl0 (by rw [Pi.add_apply, add_sub_cancel_left]; exact hi.le) hx hy)
  have : 1 / γ = 1 / (l * γ) * l := by field_simp
  rw [this]
  push_cast
  exact mul_le_mul_of_nonneg_right (by linarith) hl0.le

/-! ## The surface energy -/

lemma cross_restrict {u : Pt d → ℝ} {X Y : Conf d} (hX : HC X) {U V W : Set (Pt d)} (hU : Bdd U)
    (h : ∀ x ∈ U, x ∉ W → ∀ y ∈ V, u (x - y) = 0) : cross u X U Y V = cross u X (U ∩ W) Y V := by
  classical
  symm
  refine Finset.sum_subset (ptsIn_mono hX hU inter_subset_left) fun x hx hx' => ?_
  rw [mem_ptsIn hX hU] at hx
  rw [mem_ptsIn hX (hU.mono inter_subset_left)] at hx'
  refine Finset.sum_eq_zero fun y hy => ?_
  split_ifs
  · rfl
  · exact h x hx.2 (fun hW => hx' ⟨hx.1, hx.2, hW⟩) y (mem_of_mem_ptsIn hy).2

/-- The energy of the short force between two different blocks is at most a constant times the surface. -/
lemma eb_short_le {φ : Pt d → ℝ} {r : ℝ} (hφ : IsShortForce φ r) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (l : ℝ), 2 ≤ l → r ≤ l →
    ∀ (X : Conf d) (k : Site d), k ≠ 0 → |eb φ l X X 0 k| ≤ c * l ^ (d - 1) := by
  classical
  obtain ⟨a, ha⟩ := tame_short hφ
  have hr0 : 0 ≤ r := by linarith [hφ.one_le]
  have hS := siteBound_nonneg ha
  refine ⟨((d + 1) * r + 2) * (d + 2) ^ (d - 1) * siteBound d r a, by positivity, fun l hl hrl X k hk => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
  have hl0 : 0 ≤ l := by linarith
  set s : Pt d := fun j => if j = i then r else l with hs
  have hs0 : ∀ j, 0 ≤ s j := fun j => by simp only [hs]; split_ifs <;> assumption
  have hcell : cellBound s ≤ ((d + 1) * r + 2) * ((d + 2) ^ (d - 1) * l ^ (d - 1)) := by
    rw [cellBound, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_pow]
    have h1 : ∏ j ∈ Finset.univ.erase i, (((d : ℝ) + 1) * s j + 2) = (((d : ℝ) + 1) * l + 2) ^ (d - 1) := by
      rw [Finset.prod_congr rfl (g := fun _ => ((d : ℝ) + 1) * l + 2), Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
      intro j hj
      simp [hs, Finset.ne_of_mem_erase hj]
    rw [h1]
    simp only [hs, if_true]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
  obtain ⟨v, hv⟩ : ∃ v : Pt d, ∀ x ∈ blk l (0 : Site d), x ∉ rect v s → ∀ y ∈ blk l k, φ (x - y) = 0 := by
    have hx0 : ∀ x ∈ blk l (0 : Site d), ∀ j, 0 ≤ x j ∧ x j < l := fun x hx j => by
      have := hx j (mem_univ j); simpa [corner] using this
    have hfar : ∀ x y : Pt d, r < |x i - y i| → φ (x - y) = 0 := fun x y h => by
      refine hφ.range _ ((h.le.trans ?_).trans (norm_le_eucl _))
      have := norm_le_pi_norm (x - y) i
      rwa [Pi.sub_apply, Real.norm_eq_abs] at this
    rcases lt_or_gt_of_ne hi with h1 | h1
    · refine ⟨0, fun x hx hxW y hy => hfar x y ?_⟩
      have h2 := hy i (mem_univ i)
      simp only [corner, mem_Ico] at h2
      have h3 : (k i : ℝ) + 1 ≤ 0 := by exact_mod_cast h1
      by_contra h4
      have h5 := (abs_le.1 (not_lt.1 h4)).2
      refine hxW fun j _ => ?_
      simp only [hs, Pi.zero_apply, zero_add, mem_Ico]
      refine ⟨(hx0 x hx j).1, ?_⟩
      split_ifs with h6
      · subst h6; nlinarith [h2.2]
      · exact (hx0 x hx j).2
    · refine ⟨fun j => if j = i then l - r else 0, fun x hx hxW y hy => hfar x y ?_⟩
      have h2 := hy i (mem_univ i)
      simp only [corner, mem_Ico] at h2
      have h3 : (0:ℝ) + 1 ≤ k i := by exact_mod_cast h1
      by_contra h4
      have h5 := (abs_le.1 (not_lt.1 h4)).1
      refine hxW fun j _ => ?_
      simp only [hs, mem_Ico]
      split_ifs with h6
      · subst h6
        exact ⟨by nlinarith [h2.1], by linarith [(hx0 x hx j).2]⟩
      · exact ⟨(hx0 x hx j).1, by linarith [(hx0 x hx j).2]⟩
  have hb := bdd_blk (d := d) (l := l) hl0
  rw [eb, cross_restrict (HC_core X) (hb 0) hv]
  refine (abs_cross_le ha (HC_core X) ((hb 0).mono inter_subset_left) (hb k)).trans ?_
  have h7 : ((ptsIn (core X) (blk l 0 ∩ rect v s)).card : ℝ) ≤ cellBound s := by
    refine le_trans ?_ (card_ptsIn_rect (HC_core X) v s hs0)
    exact_mod_cast Finset.card_le_card (ptsIn_mono (HC_core X) (bdd_rect v s hs0) inter_subset_right)
  calc _ ≤ ((d + 1) * r + 2) * ((d + 2) ^ (d - 1) * l ^ (d - 1)) * siteBound d r a :=
        mul_le_mul_of_nonneg_right (h7.trans hcell) hS
    _ = _ := by ring

/-! ## The integral of the long force -/

lemma integrable_long {J : Pt d → ℝ} (hJ : IsLongForce J) : Integrable J := by
  by_contra h
  have := hJ.integral_pos
  rw [integral_undef h] at this
  exact lt_irrefl _ this

lemma jj_nonneg {J : Pt d → ℝ} (hJ : IsLongForce J) (δ : ℝ) (k : Site d) : 0 ≤ jj J δ k :=
  setIntegral_nonneg (measurableSet_rect _ _) fun x _ => hJ.nonneg x

/-- The integral of `J` is the sum of the `j_k`. -/
lemma sum_jj {J : Pt d → ℝ} (hJ : IsLongForce J) {δ : ℝ} (hδ : 0 < δ) {D : ℕ} (hD : 1 / δ + 1 ≤ D) :
    ∑ k ∈ near d D, jj J δ k = ∫ x, J x := by
  unfold jj
  rw [← integral_biUnion_finset _ (fun k _ => measurableSet_rect _ _) ?_ fun k _ => (integrable_long hJ).integrableOn]
  · refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    by_contra h0
    have h1 : x ∈ Set.univ.pi (fun _ : Fin d => Icc (-1 : ℝ) 1) := by
      by_contra h2; exact h0 (hJ.support x h2)
    refine hx (mem_iUnion₂.2 ⟨fun i => ⌊x i / δ + 1 / 2⌋, ?_, ?_⟩)
    · refine mem_near.2 fun i => abs_le.2 ?_
      have h2 := h1 i (mem_univ i)
      have h3 : x i / δ ≤ 1 / δ := by gcongr; exact h2.2
      have h4 : -(1 / δ) ≤ x i / δ := by rw [← neg_div]; gcongr; exact h2.1
      have h5 := Int.floor_le (x i / δ + 1 / 2)
      have h6 := Int.lt_floor_add_one (x i / δ + 1 / 2)
      constructor
      · have : (-(D : ℤ) : ℝ) < ⌊x i / δ + 1 / 2⌋ + 1 := by push_cast; linarith
        have : -(D : ℤ) < ⌊x i / δ + 1 / 2⌋ + 1 := by exact_mod_cast this
        omega
      · have : (⌊x i / δ + 1 / 2⌋ : ℝ) ≤ (D : ℤ) := by push_cast; linarith
        exact_mod_cast this
    · intro i _
      have h5 := Int.floor_le (x i / δ + 1 / 2)
      have h6 := Int.lt_floor_add_one (x i / δ + 1 / 2)
      have h7 : x i = δ * (x i / δ) := by field_simp
      constructor <;> simp only <;> nlinarith
  · intro k _ k' _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have h1 := hx i (mem_univ i)
    have h2 := hx' i (mem_univ i)
    simp only [mem_Ico] at h1 h2
    rcases lt_or_gt_of_ne hi with h4 | h4
    · have h5 : (k i : ℝ) + 1 ≤ k' i := by exact_mod_cast h4
      nlinarith [h1.2, h2.1]
    · have h5 : (k' i : ℝ) + 1 ≤ k i := by exact_mod_cast h4
      nlinarith [h2.2, h1.1]

lemma integral_long_le {J : Pt d → ℝ} (hJ : IsLongForce J) {B : ℝ} (hB : ∀ x, J x ≤ B) : ∫ x, J x ≤ B * 2 ^ d := by
  have h1 : volume (Set.univ.pi (fun _ : Fin d => Icc (-1 : ℝ) 1)) = ENNReal.ofReal (2 ^ d) := by
    rw [volume_pi_pi]; norm_num [ENNReal.ofReal_pow]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hJ.support x hx]
  have h2 := norm_setIntegral_le_of_norm_le_const (f := J) (C := B) (μ := volume) (by rw [h1]; exact ENNReal.ofReal_lt_top)
    fun x _ => by rw [Real.norm_of_nonneg (hJ.nonneg x)]; exact hB x
  rw [measureReal_def, h1, ENNReal.toReal_ofReal (by positivity)] at h2
  exact (le_abs_self _).trans h2

/-! ## Sums over pairs of blocks in a large cube -/

lemma mem_latBox {K : ℕ} {b : Site d} : b ∈ latBox d K ↔ ∀ i, 0 ≤ b i ∧ b i < K := by
  simp only [latBox, Fintype.mem_piFinset, Finset.mem_Ico]

open Classical in
lemma sum_pairs_eq (K D : ℕ) (G : Site d → ℝ) (hG : ∀ k ∉ near d D, G k = 0) :
    ∑ b ∈ latBox d K, ∑ b' ∈ latBox d K, G (b' - b) =
      ∑ k ∈ near d D, (((latBox d K).filter fun b => b + k ∈ latBox d K).card : ℝ) * G k := by
  have h1 : ∀ b : Site d, ∑ b' ∈ latBox d K, G (b' - b) = ∑ k ∈ near d D, if b + k ∈ latBox d K then G k else 0 := by
    intro b
    rw [← Finset.sum_filter, ← Finset.sum_filter_of_ne (p := fun b' => b' - b ∈ near d D)]
    · refine Finset.sum_nbij' (fun b' => b' - b) (fun k => b + k) ?_ ?_ ?_ ?_ ?_ <;> simp +contextual
    · intro b' _ h; by_contra h2; exact h (hG _ h2)
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

open Classical in
lemma tendsto_count (D : ℕ) {k : Site d} (hk : k ∈ near d D) :
    Tendsto (fun K : ℕ => (((latBox d K).filter fun b => b + k ∈ latBox d K).card : ℝ) / (K : ℝ) ^ d) atTop (𝓝 1) := by
  have h1 : Tendsto (fun K : ℕ => (1 - 2 * (D : ℝ) / K) ^ d) atTop (𝓝 1) := by
    have h2 : Tendsto (fun K : ℕ => 2 * (D : ℝ) / K) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds.sub h2 : Tendsto (fun K : ℕ => 1 - 2 * (D : ℝ) / K) atTop (𝓝 (1 - 0))).pow d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 * D + 1)] with K hK
    have hK0 : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have h3 : (Fintype.piFinset fun _ : Fin d => Finset.Ico (D : ℤ) (K - D)) ⊆
        (latBox d K).filter fun b => b + k ∈ latBox d K := by
      intro b hb
      simp only [Fintype.mem_piFinset, Finset.mem_Ico] at hb
      rw [Finset.mem_filter, mem_latBox, mem_latBox]
      have h4 := fun i => abs_le.1 (mem_near.1 hk i)
      refine ⟨fun i => ?_, fun i => ?_⟩ <;> have := hb i <;> have := h4 i
      · constructor <;> omega
      · rw [Pi.add_apply]; constructor <;> omega
    have h4 := Finset.card_le_card h3
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Ico] at h4
    have h5 : (((K : ℤ) - D - D).toNat : ℝ) = K - 2 * D := by
      have : (((K : ℤ) - D - D).toNat : ℤ) = K - D - D := Int.toNat_of_nonneg (by omega)
      have h6 : ((((K : ℤ) - D - D).toNat : ℤ) : ℝ) = ((K - D - D : ℤ) : ℝ) := by rw [this]
      push_cast at h6 ⊢; linarith
    have h6 : ((K : ℝ) - 2 * D) ^ d ≤ (((latBox d K).filter fun b => b + k ∈ latBox d K).card : ℝ) := by
      rw [← h5]; exact_mod_cast h4
    rw [le_div_iff₀ (by positivity), ← mul_pow]
    convert h6 using 2
    field_simp
  · refine Eventually.of_forall fun K => ?_
    refine div_le_one_of_le₀ ?_ (by positivity)
    have := Finset.card_filter_le (latBox d K) fun b => b + k ∈ latBox d K
    rw [card_latBox] at this
    exact_mod_cast this

/-- The mean over the pairs of blocks in a large cube. -/
lemma tendsto_sum_pairs (D : ℕ) (G : Site d → ℝ) (hG : ∀ k ∉ near d D, G k = 0) :
    Tendsto (fun K : ℕ => (∑ b ∈ latBox d K, ∑ b' ∈ latBox d K, G (b' - b)) / (K : ℝ) ^ d) atTop
      (𝓝 (∑ k ∈ near d D, G k)) := by
  classical
  simp_rw [sum_pairs_eq _ D G hG, Finset.sum_div]
  refine tendsto_finsetSum _ fun k hk => ?_
  have := (tendsto_count D hk).mul_const (G k)
  rw [one_mul] at this
  refine this.congr fun K => ?_
  ring

end VdW.Glue
