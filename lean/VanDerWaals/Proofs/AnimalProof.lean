-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.Grid

/-!
# The number of connected sets of blocks

A connected set with `n` blocks is the set of blocks visited by a walk with `2 (n - 1)` steps.
-/

@[expose] public section

namespace VdW

/-- The vector with coordinates in `{-1, 0, 1}` that belongs to a letter. -/
def stepVec {d : ℕ} (s : Fin d → Fin 3) : Site d := fun i => ((s i : ℕ) : ℤ) - 1

/-- Each vector with coordinates in `{-1, 0, 1}` belongs to a letter. -/
theorem exists_stepVec {d : ℕ} (v : Site d) (hv : ∀ i, |v i| ≤ 1) : ∃ s, stepVec s = v := by
  refine ⟨fun i => ⟨(v i + 1).toNat, ?_⟩, ?_⟩
  · have := abs_le.1 (hv i)
    omega
  · funext i
    have := abs_le.1 (hv i)
    simp only [stepVec]
    omega

/-- The blocks visited by the walk that starts at `b` and has the steps `l`. -/
def visited {d : ℕ} : Site d → List (Fin d → Fin 3) → Set (Site d)
  | b, [] => {b}
  | b, s :: l => insert b (visited (b + stepVec s) l)

/-- A walk visits its first block. -/
theorem mem_visited {d : ℕ} (b : Site d) (l : List (Fin d → Fin 3)) : b ∈ visited b l := by
  cases l <;> simp [visited]

/-- A walk visits finitely many blocks. -/
theorem visited_finite {d : ℕ} (l : List (Fin d → Fin 3)) : ∀ b : Site d, (visited b l).Finite := by
  induction l with
  | nil => intro b; exact Set.finite_singleton b
  | cons s l ih => intro b; exact (ih _).insert b

/-- A neighbor `y` of a visited block `x` can be added to the walk with two more steps. -/
theorem exists_visited_insert {d : ℕ} {x y : Site d} (hxy : Nb x y) (l : List (Fin d → Fin 3)) :
    ∀ b : Site d, x ∈ visited b l →
      ∃ l', l'.length = l.length + 2 ∧ visited b l' = insert y (visited b l) := by
  obtain ⟨s, hs⟩ := exists_stepVec (y - x) (fun i => by
    rw [Pi.sub_apply, abs_sub_comm]; exact hxy.2 i)
  obtain ⟨r, hr⟩ := exists_stepVec (x - y) (fun i => by
    rw [Pi.sub_apply]; exact hxy.2 i)
  have detour : ∀ l : List (Fin d → Fin 3), visited x (s :: r :: l) = insert y (visited x l) := by
    intro l
    have h1 : x + stepVec s = y := by rw [hs]; abel
    have h2 : y + stepVec r = x := by rw [hr]; abel
    simp only [visited, h1, h2]
    rw [Set.insert_comm, Set.insert_eq_of_mem (mem_visited x l)]
  induction l with
  | nil =>
    intro b hb
    obtain rfl : x = b := hb
    exact ⟨[s, r], rfl, detour []⟩
  | cons a l ih =>
    intro b hb
    by_cases hxb : x = b
    · subst hxb
      exact ⟨s :: r :: a :: l, rfl, detour (a :: l)⟩
    · obtain ⟨l', hl', hv⟩ := ih (b + stepVec a) (hb.resolve_left hxb)
      refine ⟨a :: l', by simp [hl'], ?_⟩
      simp only [visited, hv]
      rw [Set.insert_comm]

/-- A part `V` of a connected set `w` that contains a block of `w` and is not `w`
has a neighbor in `w` outside of `V`. -/
theorem exists_nb_of_ssubset {d : ℕ} {w V : Set (Site d)} (hw : IsConn w) {b : Site d}
    (hb : b ∈ w) (hbV : b ∈ V) (hV : ¬ w ⊆ V) : ∃ x ∈ V, ∃ y ∈ w, y ∉ V ∧ Nb x y := by
  by_contra hcon
  push Not at hcon
  refine hV fun z hz => ?_
  have hpath := (hw.2 b hb z hz).2
  clear hz
  induction hpath with
  | refl => exact hbV
  | tail _ hstep ih =>
    by_contra hzV
    exact hcon _ ih _ hstep.2 hzV hstep.1

/-- In a finite connected set with more than `k` blocks there is a walk with `2 k` steps
that visits exactly `k + 1` blocks. -/
theorem exists_walk {d : ℕ} {w : Set (Site d)} (hw : IsConn w) {b : Site d} (hb : b ∈ w) (k : ℕ) :
    k + 1 ≤ w.ncard →
      ∃ l, l.length = 2 * k ∧ visited b l ⊆ w ∧ (visited b l).ncard = k + 1 := by
  induction k with
  | zero =>
    intro _
    exact ⟨[], rfl, Set.singleton_subset_iff.2 hb, Set.ncard_singleton b⟩
  | succ k ih =>
    intro hk
    obtain ⟨l, hl, hlw, hcard⟩ := ih (by omega)
    have hne : ¬ w ⊆ visited b l := fun h => by
      have := Set.ncard_le_ncard h (visited_finite l b)
      omega
    obtain ⟨x, hx, y, hy, hyV, hxy⟩ := exists_nb_of_ssubset hw hb (mem_visited b l) hne
    obtain ⟨l', hl', hv⟩ := exists_visited_insert hxy l b hx
    refine ⟨l', by omega, ?_, ?_⟩
    · rw [hv]
      exact Set.insert_subset hy hlw
    · rw [hv, Set.ncard_insert_of_notMem hyV (visited_finite l b), hcard]

/-- A finite connected set that contains `b` is the set of blocks visited by a walk from `b`
with `2 (n - 1)` steps, where `n` is the number of its blocks. -/
theorem exists_walk_eq {d : ℕ} {w : Set (Site d)} (hw : IsConn w) {b : Site d} (hb : b ∈ w)
    (hfin : w.Finite) : ∃ l, l.length = 2 * (w.ncard - 1) ∧ visited b l = w := by
  have hpos : 0 < w.ncard := (Set.ncard_pos hfin).2 ⟨b, hb⟩
  obtain ⟨l, hl, hlw, hcard⟩ := exists_walk hw hb (w.ncard - 1) (by omega)
  exact ⟨l, hl, Set.eq_of_subset_of_ncard_le hlw (by omega) hfin⟩

/-- There are at most `(9 ^ d) ^ n` connected sets with `n` blocks that contain a given block. -/
theorem animalCount : AnimalCount := by
  intro d
  refine ⟨9 ^ d, Nat.one_le_pow _ _ (by norm_num), fun b n => ?_⟩
  let walk : List.Vector (Fin d → Fin 3) (2 * (n - 1)) → Set (Site d) := fun v => visited b v.toList
  have hsub : {w : Set (Site d) | IsConn w ∧ b ∈ w ∧ w.Finite ∧ w.ncard = n} ⊆ Set.range walk := by
    rintro w ⟨hw, hb, hfin, rfl⟩
    obtain ⟨l, hl, hv⟩ := exists_walk_eq hw hb hfin
    exact ⟨⟨l, hl⟩, hv⟩
  refine ⟨(Set.finite_range walk).subset hsub, ?_⟩
  calc _ ≤ (Set.range walk).ncard := Set.ncard_le_ncard hsub (Set.finite_range walk)
    _ ≤ Nat.card (List.Vector (Fin d → Fin 3) (2 * (n - 1))) := Finite.card_range_le walk
    _ = (3 ^ d) ^ (2 * (n - 1)) := by
      rw [Nat.card_eq_fintype_card, card_vector]
      simp
    _ ≤ (3 ^ d) ^ (2 * n) := Nat.pow_le_pow_right (by positivity) (by omega)
    _ = (9 ^ d) ^ n := by
      rw [pow_mul, ← pow_mul 3 d 2, mul_comm d 2, pow_mul 3 2 d]
      norm_num

end VdW
