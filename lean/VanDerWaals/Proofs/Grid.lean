-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Connected sets of blocks, walls and hulls

Definitions for the lattice `ℤ^d`. Two blocks are neighbors if their maximum distance is `1`.
-/

@[expose] public section

open Set

namespace VdW

/-- Blocks. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- Neighbors: different blocks whose coordinates differ by at most `1`. -/
def Nb {d : ℕ} (b b' : Site d) : Prop := b ≠ b' ∧ ∀ i, |b i - b' i| ≤ 1

/-- `b` and `b'` lie in `A` and are connected by a path of neighbors in `A`. -/
def Conn {d : ℕ} (A : Set (Site d)) (b b' : Site d) : Prop :=
  b ∈ A ∧ Relation.ReflTransGen (fun x y => Nb x y ∧ y ∈ A) b b'

/-- `w` is a connected component of `Z`. -/
def IsComp {d : ℕ} (Z w : Set (Site d)) : Prop := ∃ b ∈ Z, w = {b' | Conn Z b b'}

/-- `w` is connected and not empty. -/
def IsConn {d : ℕ} (w : Set (Site d)) : Prop := w.Nonempty ∧ ∀ b ∈ w, ∀ b' ∈ w, Conn w b b'

/-- The hull of `w`: `w` and all finite connected components of its complement. -/
def hull {d : ℕ} (w : Set (Site d)) : Set (Site d) := w ∪ {b | {b' | Conn wᶜ b b'}.Finite}

/-- The union of the hulls of the finite components of `Z` that belong to the family `S`. -/
def hidden {d : ℕ} (Z : Set (Site d)) (S : Set (Set (Site d))) : Set (Site d) :=
  {b | ∃ w, IsComp Z w ∧ w.Finite ∧ w ∈ S ∧ b ∈ hull w}

/-- The types of the domains (Lemma 3.4 (a) of the paper). `t` is the label, `Z = {t = 0}` the union of all walls,
`S` a family of finite sets (the hidden shapes) and `Γ = Z \ hidden Z S` the union of the visible walls. -/
def DomainTypes : Prop := ∀ (d : ℕ), 2 ≤ d → ∀ (t : Site d → ℕ) (S : Set (Set (Site d))),
  (∀ b b', Nb b b' → t b ≠ 0 → t b' ≠ 0 → t b = t b') →
  (∀ b, {w | IsComp {x | t x = 0} w ∧ w.Finite ∧ w ∈ S ∧ b ∈ hull w}.Finite) →
  -- a visible wall is a whole component: the hidden set and a wall that is not contained in it are disjoint
  (∀ w, IsComp {x | t x = 0} w → (w ∩ hidden {x | t x = 0} S).Nonempty → w ⊆ hidden {x | t x = 0} S) ∧
  -- neighbors of the visible walls are not hidden
  (∀ b b', b ∈ {x | t x = 0} \ hidden {x | t x = 0} S → Nb b b' → b' ∉ hidden {x | t x = 0} S) ∧
  ∃ τ : Site d → ℕ,
    (∀ b, b ∉ {x | t x = 0} \ hidden {x | t x = 0} S → τ b ≠ 0) ∧
    (∀ b, b ∉ {x | t x = 0} → b ∉ hidden {x | t x = 0} S → τ b = t b) ∧
    (∀ b b', b ∉ {x | t x = 0} \ hidden {x | t x = 0} S → b' ∉ {x | t x = 0} \ hidden {x | t x = 0} S →
      Nb b b' → τ b = τ b') ∧
    -- each block outside of the visible walls is connected, outside of the visible walls, with one that is not hidden
    (∀ b, b ∉ {x | t x = 0} \ hidden {x | t x = 0} S → ∃ b', b' ∉ {x | t x = 0} ∧ b' ∉ hidden {x | t x = 0} S ∧
      Conn ({x | t x = 0} \ hidden {x | t x = 0} S)ᶜ b b')

/-- The hull of a finite connected set with `n` blocks lies in a cube with side `n`. -/
def HullBound : Prop := ∀ (d : ℕ), 2 ≤ d → ∀ w : Set (Site d), IsConn w → w.Finite →
  (hull w).Finite ∧ (hull w).ncard ≤ w.ncard ^ d

/-- The number of connected sets with `n` blocks that contain a given block. -/
def AnimalCount : Prop := ∀ d : ℕ, ∃ C : ℕ, 1 ≤ C ∧ ∀ (b : Site d) (n : ℕ),
  {w : Set (Site d) | IsConn w ∧ b ∈ w ∧ w.Finite ∧ w.ncard = n}.Finite ∧
  {w : Set (Site d) | IsConn w ∧ b ∈ w ∧ w.Finite ∧ w.ncard = n}.ncard ≤ C ^ n

end VdW
