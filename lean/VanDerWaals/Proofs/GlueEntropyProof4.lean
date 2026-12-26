-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.GlueEntropyProof3

/-!
# Gluing, part 4: the energy of the glued configuration
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace VdW.Shearer

variable {d : ℕ}

/-- Two double sums over a finite set and over a subset. -/
lemma sum_pairs_diff_le {β : Type*} [DecidableEq β] {P Q : Finset β} (hQP : Q ⊆ P) {w : β → β → ℝ}
    (hsymm : ∀ p ∈ P, ∀ q ∈ P, w p q = w q p) {S : ℝ} (hS : ∀ p ∈ P, ∑ q ∈ P, |w p q| ≤ S) :
    |∑ p ∈ Q, ∑ q ∈ Q, w p q - ∑ p ∈ P, ∑ q ∈ P, w p q| ≤ 2 * S * (P \ Q).card := by
  have e1 := Finset.sum_sdiff hQP (f := fun p => ∑ q ∈ P, w p q)
  have e2 : ∑ p ∈ Q, ∑ q ∈ P, w p q = ∑ p ∈ Q, ∑ q ∈ P \ Q, w p q + ∑ p ∈ Q, ∑ q ∈ Q, w p q := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => (Finset.sum_sdiff hQP).symm
  have b1 : |∑ p ∈ P \ Q, ∑ q ∈ P, w p q| ≤ (P \ Q).card * S := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun p hp => ?_
    exact (Finset.abs_sum_le_sum_abs _ _).trans (hS p (Finset.sdiff_subset hp))
  have b2 : |∑ p ∈ Q, ∑ q ∈ P \ Q, w p q| ≤ (P \ Q).card * S := by
    rw [Finset.sum_comm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun q hq => ?_
    have hq' := Finset.sdiff_subset hq
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (hS q hq'))
    calc ∑ p ∈ Q, |w p q| = ∑ p ∈ Q, |w q p| :=
          Finset.sum_congr rfl fun p hp => by rw [hsymm p (hQP hp) q hq']
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hQP fun _ _ _ => abs_nonneg _
  have e3 : ∑ p ∈ Q, ∑ q ∈ Q, w p q - ∑ p ∈ P, ∑ q ∈ P, w p q
      = -(∑ p ∈ P \ Q, ∑ q ∈ P, w p q) - ∑ p ∈ Q, ∑ q ∈ P \ Q, w p q := by
    rw [← e1, e2]; ring
  rw [e3]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  linarith

/-! ## The points of the blocks, with their owners -/

section Points

variable {m : ℕ}

/-- The points in the part `S b` of the block `b` of the copy that owns the block. -/
noncomputable def pb (S : Site d → Set (Pt d)) (o : Site d → Option (Fin m)) (X : Fin m → Conf d) (b : Site d) :
    Finset (Pt d) := (o b).elim ∅ fun j => ptsIn (core (X j)) (S b)

lemma pb_some {S : Site d → Set (Pt d)} {o : Site d → Option (Fin m)} {X : Fin m → Conf d} {b : Site d} {j : Fin m}
    (h : o b = some j) : pb S o X b = ptsIn (core (X j)) (S b) := by rw [pb, h]; rfl

lemma pb_none {S : Site d → Set (Pt d)} {o : Site d → Option (Fin m)} {X : Fin m → Conf d} {b : Site d}
    (h : o b = none) : pb S o X b = ∅ := by rw [pb, h]; rfl

lemma mem_pb {S : Site d → Set (Pt d)} (hS : ∀ b, Bdd (S b)) {o : Site d → Option (Fin m)} {X : Fin m → Conf d}
    {b : Site d} {x : Pt d} : x ∈ pb S o X b ↔ ∃ j, o b = some j ∧ x ∈ (core (X j)).pts ∧ x ∈ S b := by
  rcases h : o b with _ | j
  · rw [pb_none h]; simp
  · rw [pb_some h, mem_ptsIn (HC_core _) (hS b)]; simp

open Classical in
/-- The pair energy of two points with blocks: the full energy if the blocks have the same owner, and only the attraction
if the owners are different. -/
noncomputable def wb (φ J : Pt d → ℝ) (γ : ℝ) (o : Site d → Option (Fin m)) (p q : (_ : Site d) × Pt d) : ℝ :=
  if p.2 = q.2 then 0 else if o p.1 = o q.1 then pot φ J γ (p.2 - q.2) else -kac J γ (p.2 - q.2)

open Classical in
/-- The energy between two blocks for a given function of owners. -/
noncomputable def gE (φ J : Pt d → ℝ) (γ l : ℝ) (o : Site d → Option (Fin m)) (X : Fin m → Conf d) (b b' : Site d) : ℝ :=
  ∑ j : Fin m, ∑ j' : Fin m, if o b = some j ∧ o b' = some j' then
    (if j = j' then eb (pot φ J γ) l (X j) (X j) b b' else -eb (kac J γ) l (X j) (X j') b b') else 0

open Classical in
/-- The number of points in a block for a given function of owners. -/
noncomputable def gN (l : ℝ) (o : Site d → Option (Fin m)) (X : Fin m → Conf d) (b : Site d) : ℝ :=
  ∑ j : Fin m, if o b = some j then num l (X j) b else 0

lemma gN_eq (l : ℝ) (o : Site d → Option (Fin m)) (X : Fin m → Conf d) (b : Site d) :
    gN l o X b = ((pb (blk l) o X b).card : ℝ) := by
  classical
  rcases h : o b with _ | j
  · rw [pb_none h, gN]; simp [h]
  · rw [pb_some h, gN, Finset.sum_eq_single j]
    · rw [if_pos h]; rfl
    · intro j' _ hne; rw [if_neg]; rw [h]; simpa using hne.symm
    · simp

lemma gE_eq (φ J : Pt d → ℝ) (γ l : ℝ) (o : Site d → Option (Fin m)) (X : Fin m → Conf d) (b b' : Site d) :
    gE φ J γ l o X b b' = ∑ x ∈ pb (blk l) o X b, ∑ y ∈ pb (blk l) o X b', wb φ J γ o ⟨b, x⟩ ⟨b', y⟩ := by
  classical
  rcases h : o b with _ | j
  · rw [pb_none h, gE]; simp [h]
  rcases h' : o b' with _ | j'
  · rw [pb_none h', gE]; simp [h']
  rw [pb_some h, pb_some h', gE, Finset.sum_eq_single j, Finset.sum_eq_single j', if_pos ⟨h, h'⟩]
  · by_cases hj : j = j'
    · subst hj
      rw [if_pos rfl, eb, cross]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp only [wb]
      split_ifs with h1 h2
      · rfl
      · rfl
      · exact absurd (h.trans h'.symm) h2
    · rw [if_neg hj, eb, cross, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hne : o b ≠ o b' := by rw [h, h']; simpa using hj
      simp only [wb]
      split_ifs with h1
      · simp
      · rfl
  · intro j'' _ hne; rw [if_neg]; rw [h']; rintro ⟨_, h2⟩; exact hne (by simpa using h2.symm)
  · simp
  · intro j'' _ hne
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg]; rw [h]; rintro ⟨h2, _⟩; exact hne (by simpa using h2.symm)
  · simp

/-- All points of the blocks, with their blocks. -/
noncomputable def ptsB (K : ℕ) (S : Site d → Set (Pt d)) (o : Site d → Option (Fin m)) (X : Fin m → Conf d) :
    Finset ((_ : Site d) × Pt d) := (latBox d K).sigma (pb S o X)

lemma sum_gE_eq (φ J : Pt d → ℝ) (γ l : ℝ) (K : ℕ) (o : Site d → Option (Fin m)) (X : Fin m → Conf d) :
    ∑ b ∈ latBox d K, ∑ b' ∈ latBox d K, gE φ J γ l o X b b'
      = ∑ p ∈ ptsB K (blk l) o X, ∑ q ∈ ptsB K (blk l) o X, wb φ J γ o p q := by
  rw [ptsB, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp_rw [Finset.sum_sigma, gE_eq]
  rw [Finset.sum_comm]

lemma sum_gN_eq (l : ℝ) (K : ℕ) (o : Site d → Option (Fin m)) (X : Fin m → Conf d) :
    ∑ b ∈ latBox d K, gN l o X b = ((ptsB K (blk l) o X).card : ℝ) := by
  rw [ptsB, Finset.card_sigma, Nat.cast_sum]
  exact Finset.sum_congr rfl fun b _ => gN_eq l o X b

end Points

/-! ## The energy of one point -/

lemma tame_phi {φ : Pt d → ℝ} {r Cφ : ℝ} (hφ : IsShortForce φ r) (hC : 0 ≤ Cφ) (hCφ : ∀ x, 1 ≤ eucl x → |φ x| ≤ Cφ) :
    Tame φ r Cφ where
  one_le := hφ.one_le
  nonneg := hC
  even := hφ.even
  measurable := hφ.measurable
  bounded := hCφ
  range := fun x hx => hφ.range x (hx.le.trans (norm_le_eucl x))

lemma tame_pot {φ J : Pt d → ℝ} {r Cφ B γ : ℝ} (hφ : IsShortForce φ r) (hC : 0 ≤ Cφ)
    (hCφ : ∀ x, 1 ≤ eucl x → |φ x| ≤ Cφ) (hJ : IsLongForce J) (hB : ∀ x, J x ≤ B) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    Tame (pot φ J γ) (r + 1 / γ) (Cφ + B) where
  one_le := by have := hφ.one_le; have : 0 < 1 / γ := by positivity
               linarith
  nonneg := add_nonneg hC ((hJ.nonneg 0).trans (hB 0))
  even := fun x => by simp only [pot, hφ.even, smul_neg, hJ.even]
  measurable := hφ.measurable.sub ((hJ.measurable.comp (measurable_const_smul γ)).const_mul _)
  bounded := fun x hx => by
    have hB0 : 0 ≤ B := (hJ.nonneg 0).trans (hB 0)
    have h1 : |kac J γ x| ≤ B := by
      rw [abs_of_nonneg (kac_nonneg hJ hγ x)]
      refine (kac_le hB hγ x).trans ?_
      have : γ ^ d ≤ 1 := pow_le_one₀ hγ.le hγ1
      nlinarith
    exact (abs_sub _ _).trans (add_le_add (hCφ x hx) h1)
  range := fun x hx => by
    have h0 : 0 < 1 / γ := by positivity
    have hr := hφ.one_le
    have h1 : kac J γ x = 0 := kac_eq_zero hJ hγ (by linarith)
    have h2 : φ x = 0 := hφ.range x (le_trans (by linarith) (norm_le_eucl x))
    change φ x - kac J γ x = 0
    rw [h1, h2, sub_zero]

/-- The bound for the energy of one point of the glued configuration. -/
noncomputable def cSite (d : ℕ) (r Cφ B : ℝ) : ℝ := siteBound d r Cφ + B * 4 ^ d * (d + 3) ^ d

section Energy

variable {m : ℕ} {φ J : Pt d → ℝ} {r Cφ B γ l : ℝ} {K : ℕ} {o : Site d → Option (Fin m)}

lemma wb_symm (hφ : IsShortForce φ r) (hJ : IsLongForce J) (p q : (_ : Site d) × Pt d) :
    wb φ J γ o p q = wb φ J γ o q p := by
  classical
  have e1 : ∀ x y : Pt d, kac J γ (x - y) = kac J γ (y - x) := fun x y => by
    rw [← neg_sub y x]; simp only [kac, smul_neg, hJ.even]
  have e2 : ∀ x y : Pt d, pot φ J γ (x - y) = pot φ J γ (y - x) := fun x y => by
    rw [← neg_sub y x]; simp only [pot, smul_neg, hJ.even, hφ.even]
  simp only [wb, eq_comm (a := p.2), eq_comm (a := o p.1), e1 p.2, e2 p.2]

lemma sum_wb_le (hφ : IsShortForce φ r) (hC : 0 ≤ Cφ) (hCφ : ∀ x, 1 ≤ eucl x → |φ x| ≤ Cφ) (hJ : IsLongForce J)
    (hB : ∀ x, J x ≤ B) (hγ : 0 < γ) (hl : 1 ≤ l) (hlγ : l * γ ≤ 1) (X : Fin m → Conf d)
    {p : (_ : Site d) × Pt d} (hp : p ∈ ptsB K (blk l) o X) :
    ∑ q ∈ ptsB K (blk l) o X, |wb φ J γ o p q| ≤ cSite d r Cφ B := by
  classical
  have hl0 : 0 < l := by linarith
  have hblk : ∀ b : Site d, Bdd (blk l b) := bdd_blk hl0.le
  obtain ⟨b, x⟩ := p
  obtain ⟨hb, hx⟩ := Finset.mem_sigma.1 hp
  obtain ⟨j, hj, hxX, hxb⟩ := (mem_pb hblk).1 hx
  simp only at hb hx hj hxb hxX
  have h1 : ∀ q : (_ : Site d) × Pt d, |wb φ J γ o ⟨b, x⟩ q| ≤
      (if o q.1 = some j then |if x = q.2 then 0 else φ (x - q.2)| else 0) + kac J γ (x - q.2) := by
    intro q
    have h2 := kac_nonneg hJ hγ (x - q.2)
    simp only [wb, hj, eq_comm (a := some j)]
    split_ifs with h3 h4 h4
    · simpa using h2
    · simpa using h2
    · exact (abs_sub _ _).trans (by rw [show γ ^ d * J (γ • (x - q.2)) = kac J γ (x - q.2) from rfl, abs_of_nonneg h2])
    · rw [abs_neg, abs_of_nonneg h2, zero_add]
  refine (Finset.sum_le_sum fun q _ => h1 q).trans ?_
  rw [Finset.sum_add_distrib, cSite]
  refine add_le_add ?_ ?_
  · rw [ptsB, Finset.sum_sigma]
    have e1 : ∑ b' ∈ latBox d K, ∑ y ∈ pb (blk l) o X b', (if o b' = some j then |if x = y then 0 else φ (x - y)| else 0)
        = ∑ b' ∈ (latBox d K).filter (fun b' => o b' = some j), ∑ y ∈ ptsIn (core (X j)) (blk l b'),
          |if x = y then 0 else φ (x - y)| := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b' _ => ?_
      split_ifs with h
      · rw [pb_some h]
      · simp
    simp only
    rw [e1, ← Finset.sum_biUnion]
    · refine sum_abs_le (tame_phi hφ hC hCφ) (HC_core (X j)) _ ?_ ?_
      · intro y hy
        obtain ⟨b', _, hy⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hy)
        exact (mem_of_mem_ptsIn hy).1
      · intro y hy hne
        obtain ⟨b', _, hy⟩ := Finset.mem_biUnion.1 hy
        exact HC_core (X j) hxX (mem_of_mem_ptsIn hy).1 hne
    · intro b₁ _ b₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro y h2 h3
      exact Set.disjoint_left.1 (blk_disjoint hl0 hne) (mem_of_mem_ptsIn h2).2 (mem_of_mem_ptsIn h3).2
  · rw [ptsB, Finset.sum_sigma]
    refine sum_kac_le hJ hB hγ hl hlγ (latBox d K) (pb (blk l) o X) ?_ ?_ x
    · intro b' _ y hy
      obtain ⟨_, _, _, h⟩ := (mem_pb hblk).1 hy; exact h
    · intro b' _
      rcases h : o b' with _ | j'
      · rw [pb_none h, Finset.card_empty, Nat.cast_zero]; positivity
      · rw [pb_some h]; exact card_blk_le (HC_core _) b' hl

/-! ## The glued configuration -/

/-- The region of the copy `j` after the cut. -/
def piece (l r : ℝ) (K : ℕ) (o : Site d → Option (Fin m)) (j : Fin m) : Set (Pt d) :=
  {x | ∃ b ∈ latBox d K, o b = some j ∧ x ∈ kb l r K o b}

lemma mem_glue_piece {X : Fin m → Conf d} {x : Pt d} : x ∈ (glue (piece l r K o) X).pts ↔
    ∃ b ∈ latBox d K, ∃ j, o b = some j ∧ x ∈ (X j).pts ∧ x ∈ kb l r K o b := by
  simp only [glue, piece, mem_iUnion, mem_inter_iff, mem_setOf_eq]
  constructor
  · rintro ⟨j, h1, b, h2, h3, h4⟩; exact ⟨b, h2, j, h3, h1, h4⟩
  · rintro ⟨b, h2, j, h3, h1, h4⟩; exact ⟨j, h1, b, h2, h3, h4⟩

lemma HC_glue (hr : 1 ≤ r) (hrl : r ≤ l) {X : Fin m → Conf d} (hX : ∀ j, HC (X j)) :
    HC (glue (piece l r K o) X) := by
  intro x hx y hy hne
  obtain ⟨b, hb, j, hj, hxX, hxb⟩ := mem_glue_piece.1 hx
  obtain ⟨b', hb', j', hj', hyX, hyb⟩ := mem_glue_piece.1 hy
  by_cases h : j = j'
  · subst h; exact hX j hxX hyX hne
  · have h1 : o b ≠ o b' := by rw [hj, hj']; simpa using h
    exact (hr.trans (kb_gap (by linarith) (by linarith) hrl hb hb' h1 hxb hyb)).trans (norm_le_eucl _)

lemma glue_piece_subset (X : Fin m → Conf d) : (glue (piece l r K o) X).pts ⊆ ⋃ j, piece l r K o j :=
  iUnion_mono fun _ => inter_subset_right

lemma piece_subset (hl : 0 < l) (hr : 0 ≤ r) (j : Fin m) : piece l r K o j ⊆ box d (K * l) := by
  rintro x ⟨b, hb, _, hx⟩; exact blk_subset_box hl hb (kb_subset hr b hx)

lemma bdd_pieces (hl : 0 < l) (hr : 0 ≤ r) : Bdd (⋃ j, piece l r K o j) :=
  (bdd_box (by positivity : 0 ≤ K * l)).mono (iUnion_subset fun j => piece_subset hl hr j)

lemma sum_glue_eq (hr : 1 ≤ r) (hrl : r ≤ l) (X : Fin m → Conf d) (f : Pt d → ℝ) :
    ∑ x ∈ ptsIn (glue (piece l r K o) fun j => core (X j)) (⋃ j, piece l r K o j), f x
      = ∑ p ∈ ptsB K (kb l r K o) o X, f p.2 := by
  classical
  have hl0 : 0 < l := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hY : HC (glue (piece l r K o) fun j => core (X j)) := HC_glue hr hrl fun j => HC_core _
  have hkb : ∀ b, Bdd (kb l r K o b) := bdd_kb hl0.le hr0
  symm
  refine Finset.sum_nbij (fun p => p.2) ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨b, x⟩ hp
    obtain ⟨hb, hx⟩ := Finset.mem_sigma.1 hp
    obtain ⟨j, hj, hxX, hxb⟩ := (mem_pb hkb).1 hx
    have h1 := (mem_glue_piece (X := fun j => core (X j))).2 ⟨b, hb, j, hj, hxX, hxb⟩
    exact (mem_ptsIn hY (bdd_pieces hl0 hr0)).2 ⟨h1, glue_piece_subset _ h1⟩
  · rintro ⟨b, x⟩ hp ⟨b', x'⟩ hp' h
    simp only at h
    subst h
    obtain ⟨_, hx⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hp)
    obtain ⟨_, hx'⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hp')
    obtain ⟨_, _, _, h1⟩ := (mem_pb hkb).1 hx
    obtain ⟨_, _, _, h2⟩ := (mem_pb hkb).1 hx'
    have : b = b' := by
      by_contra hne
      exact Set.disjoint_left.1 (blk_disjoint hl0 hne) (kb_subset hr0 _ h1) (kb_subset hr0 _ h2)
    subst this; rfl
  · intro x hx
    obtain ⟨b, hb, j, hj, hxX, hxb⟩ := mem_glue_piece.1 (mem_of_mem_ptsIn (Finset.mem_coe.1 hx)).1
    exact ⟨⟨b, x⟩, Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨hb, (mem_pb hkb).2 ⟨j, hj, hxX, hxb⟩⟩), rfl⟩

lemma cross_glue_eq (hφ : IsShortForce φ r) (hrl : r ≤ l) (X : Fin m → Conf d) :
    cross (pot φ J γ) (glue (piece l r K o) fun j => core (X j)) (⋃ j, piece l r K o j)
        (glue (piece l r K o) fun j => core (X j)) (⋃ j, piece l r K o j)
      = ∑ p ∈ ptsB K (kb l r K o) o X, ∑ q ∈ ptsB K (kb l r K o) o X, wb φ J γ o p q := by
  classical
  have hr := hφ.one_le
  have hl0 : 0 < l := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hkb : ∀ b, Bdd (kb l r K o b) := bdd_kb hl0.le hr0
  rw [cross, sum_glue_eq hr hrl X]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [sum_glue_eq hr hrl X]
  refine Finset.sum_congr rfl fun q hq => ?_
  simp only [wb]
  split_ifs with h1 h2
  · rfl
  · rfl
  · obtain ⟨hb, hx⟩ := Finset.mem_sigma.1 hp
    obtain ⟨hb', hy⟩ := Finset.mem_sigma.1 hq
    obtain ⟨_, _, _, hx⟩ := (mem_pb hkb).1 hx
    obtain ⟨_, _, _, hy⟩ := (mem_pb hkb).1 hy
    have h3 := kb_gap hl0 hr0 hrl hb hb' h2 hx hy
    rw [pot, hφ.range _ (h3.trans (norm_le_eucl _)), zero_sub]; rfl

open Classical in
/-- The energy of the glued configuration, compared with the energy without the cut. -/
theorem enIn_glue_le (hφ : IsShortForce φ r) (hC : 0 ≤ Cφ) (hCφ : ∀ x, 1 ≤ eucl x → |φ x| ≤ Cφ)
    (hJ : IsLongForce J) (hB : ∀ x, J x ≤ B) (hγ : 0 < γ) (hl : 1 ≤ l) (hrl : r ≤ l) (hlγ : l * γ ≤ 1) (μ : ℝ)
    (X : Fin m → Conf d) :
    enIn (pot φ J γ) μ (⋃ j, piece l r K o j) (glue (piece l r K o) fun j => core (X j)) ≤
      (1 / 2) * ∑ b ∈ latBox d K, ∑ b' ∈ latBox d K, gE φ J γ l o X b b' - μ * ∑ b ∈ latBox d K, gN l o X b
        + (cSite d r Cφ B + |μ|) * ∑ b ∈ latBox d K, if CutB K o b then cStrip d r * l ^ (d - 1) else 0 := by
  have hr := hφ.one_le
  have hl0 : 0 < l := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hkb : ∀ b, Bdd (kb l r K o b) := bdd_kb hl0.le hr0
  have hblk : ∀ b : Site d, Bdd (blk l b) := bdd_blk hl0.le
  have hY : HC (glue (piece l r K o) fun j => core (X j)) := HC_glue hr hrl fun j => HC_core _
  set P := ptsB K (blk l) o X with hP
  set Q := ptsB K (kb l r K o) o X with hQ
  have hQP : Q ⊆ P := by
    rintro ⟨b, x⟩ hp
    obtain ⟨hb, hx⟩ := Finset.mem_sigma.1 hp
    obtain ⟨j, hj, hxX, hxb⟩ := (mem_pb hkb).1 hx
    exact Finset.mem_sigma.2 ⟨hb, (mem_pb hblk).2 ⟨j, hj, hxX, kb_subset hr0 _ hxb⟩⟩
  have hcard : ((P \ Q).card : ℝ) ≤ ∑ b ∈ latBox d K, if CutB K o b then cStrip d r * l ^ (d - 1) else 0 := by
    have e : P \ Q = (latBox d K).sigma fun b => pb (blk l) o X b \ pb (kb l r K o) o X b := by
      ext ⟨b, x⟩
      simp only [hP, hQ, ptsB, Finset.mem_sdiff, Finset.mem_sigma]
      tauto
    rw [e, Finset.card_sigma, Nat.cast_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rcases h : o b with _ | j
    · rw [pb_none h, Finset.empty_sdiff, Finset.card_empty, Nat.cast_zero]
      have := cStrip_nonneg (d := d) hr0
      split_ifs <;> positivity
    · rw [pb_some h, pb_some h]
      exact card_blk_diff_kb (HC_core _) hl hr0 b
  have hS : ∀ p ∈ P, ∑ q ∈ P, |wb φ J γ o p q| ≤ cSite d r Cφ B := fun p hp =>
    sum_wb_le hφ hC hCφ hJ hB hγ hl hlγ X hp
  have h1 := sum_pairs_diff_le hQP (fun p _ q _ => wb_symm (γ := γ) (o := o) hφ hJ p q) hS
  have hc : ((ptsIn (glue (piece l r K o) fun j => core (X j)) (⋃ j, piece l r K o j)).card : ℝ) = Q.card := by
    have := sum_glue_eq (K := K) (o := o) hr hrl X fun _ => 1
    simpa using this
  have h2 : (Q.card : ℝ) = P.card - (P \ Q).card := by
    rw [Finset.card_sdiff_of_subset hQP, Nat.cast_sub (Finset.card_le_card hQP)]; ring
  have hc0 : (0:ℝ) ≤ (P \ Q).card := by positivity
  have hcS : 0 ≤ cSite d r Cφ B := by
    have := siteBound_nonneg (tame_phi hφ hC hCφ)
    have hB0 : 0 ≤ B := (hJ.nonneg 0).trans (hB 0)
    unfold cSite; positivity
  have h3 := le_abs_self (∑ p ∈ Q, ∑ q ∈ Q, wb φ J γ o p q - ∑ p ∈ P, ∑ q ∈ P, wb φ J γ o p q)
  have h4 : μ * (P \ Q).card ≤ |μ| * (P \ Q).card := mul_le_mul_of_nonneg_right (le_abs_self μ) hc0
  have h5 : (cSite d r Cφ B + |μ|) * (P \ Q).card ≤ (cSite d r Cφ B + |μ|) *
      ∑ b ∈ latBox d K, if CutB K o b then cStrip d r * l ^ (d - 1) else 0 :=
    mul_le_mul_of_nonneg_left hcard (by positivity)
  rw [enIn, core_eq hY, cross_glue_eq hφ hrl X, hc, sum_gE_eq, sum_gN_eq, h2]
  linarith

end Energy

end VdW.Shearer
