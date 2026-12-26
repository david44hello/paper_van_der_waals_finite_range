-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.GridProof
public import VanDerWaals.Proofs.Field

/-!
# Translations of walls and measurable events of walls
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace VdW

variable {d : ℕ}

/-! ## Translations -/

/-- The set `A`, seen from the block `a`. -/
def pre (a : Site d) (A : Set (Site d)) : Set (Site d) := {b | a + b ∈ A}

/-- `b` lies in the translated set if and only if `a + b` lies in the set. -/
theorem mem_pre {a b : Site d} {A : Set (Site d)} : b ∈ pre a A ↔ a + b ∈ A := Iff.rfl

/-- The translations by `-a` and `a` cancel. -/
theorem pre_pre_neg (a : Site d) (A : Set (Site d)) : pre a (pre (-a) A) = A := by
  ext b; simp [pre]

/-- The translations by `a` and `-a` cancel. -/
theorem pre_neg_pre (a : Site d) (A : Set (Site d)) : pre (-a) (pre a A) = A := by
  ext b; simp [pre]

/-- Translations commute with the complement. -/
theorem pre_compl (a : Site d) (A : Set (Site d)) : pre a Aᶜ = (pre a A)ᶜ := rfl

/-- The translated set is the image under the translation by `-a`. -/
theorem pre_eq_image (a : Site d) (A : Set (Site d)) : pre a A = (fun b => -a + b) '' A := by
  ext b
  constructor
  · intro h
    exact ⟨a + b, h, by simp⟩
  · rintro ⟨c, hc, rfl⟩
    simpa [pre] using hc

/-- A translated finite set is finite. -/
theorem pre_finite (a : Site d) {A : Set (Site d)} (h : A.Finite) : (pre a A).Finite := by
  rw [pre_eq_image]; exact h.image _

/-- A translated set has the same number of blocks. -/
theorem pre_ncard (a : Site d) (A : Set (Site d)) : (pre a A).ncard = A.ncard := by
  rw [pre_eq_image]; exact ncard_image_of_injective _ (add_right_injective _)

/-- Translations are monotone. -/
theorem pre_mono (a : Site d) {A B : Set (Site d)} (h : A ⊆ B) : pre a A ⊆ pre a B := fun _ hb => h hb

/-- Neighbors are invariant under translations. -/
theorem nb_add (a : Site d) {x y : Site d} : Nb (a + x) (a + y) ↔ Nb x y := by simp [Nb]

/-- A connection in the translated set gives a connection in the set. -/
theorem conn_of_pre {a : Site d} {A : Set (Site d)} {x y : Site d} (h : Conn (pre a A) x y) :
    Conn A (a + x) (a + y) :=
  h.ind (P := fun z => Conn A (a + x) (a + z)) (Conn.refl h.1)
    fun _ _ _ huv hv ih => ih.step ((nb_add a).2 huv) hv

/-- Connection is invariant under translations. -/
theorem conn_pre {a : Site d} {A : Set (Site d)} {x y : Site d} :
    Conn (pre a A) x y ↔ Conn A (a + x) (a + y) := by
  refine ⟨conn_of_pre, fun h => ?_⟩
  have h1 : Conn (pre (-a) (pre a A)) (a + x) (a + y) := by rwa [pre_neg_pre]
  simpa using conn_of_pre h1

/-- The translated hull lies in the hull of the translated set. -/
theorem pre_hull_sub (a : Site d) (w : Set (Site d)) : pre a (hull w) ⊆ hull (pre a w) := by
  intro b hb
  have h1 := mem_hull.1 (mem_pre.1 hb)
  rw [mem_hull, ← pre_compl]
  refine (pre_finite a h1).subset fun z hz => ?_
  exact conn_pre.1 hz

/-- Hulls are invariant under translations. -/
theorem hull_pre (a : Site d) (w : Set (Site d)) : hull (pre a w) = pre a (hull w) := by
  refine Subset.antisymm ?_ (pre_hull_sub a w)
  have h1 := pre_mono a (pre_hull_sub (-a) (pre a w))
  rwa [pre_pre_neg, pre_neg_pre] at h1

/-- A translated component is a component of the translated set. -/
theorem IsComp.pre {Z w : Set (Site d)} (h : IsComp Z w) (a : Site d) : IsComp (pre a Z) (pre a w) := by
  obtain ⟨b, hb, rfl⟩ := h
  refine ⟨-a + b, by simpa [VdW.pre] using hb, ?_⟩
  ext z
  change Conn Z b (a + z) ↔ Conn (VdW.pre a Z) (-a + b) z
  rw [conn_pre, add_neg_cancel_left]

/-- Components are invariant under translations. -/
theorem isComp_pre {Z w : Set (Site d)} (a : Site d) : IsComp (pre a Z) (pre a w) ↔ IsComp Z w := by
  refine ⟨fun h => ?_, fun h => h.pre a⟩
  have := h.pre (-a)
  rwa [pre_neg_pre, pre_neg_pre] at this

/-- A translated connected set is connected. -/
theorem IsConn.pre {w : Set (Site d)} (h : IsConn w) (a : Site d) : IsConn (pre a w) := by
  obtain ⟨⟨p, hp⟩, hc⟩ := h
  exact ⟨⟨-a + p, by simpa [VdW.pre] using hp⟩, fun x hx y hy => conn_pre.2 (hc _ hx _ hy)⟩

/-- The hidden set is invariant under translations if the family is. -/
theorem hidden_pre {S : Set (Set (Site d))} (hS : ∀ a v, v ∈ S → pre a v ∈ S) (a : Site d)
    (Z : Set (Site d)) : hidden (pre a Z) S = pre a (hidden Z S) := by
  ext b
  constructor
  · rintro ⟨v, h1, h2, h3, h4⟩
    refine ⟨pre (-a) v, ?_, pre_finite _ h2, hS _ _ h3, ?_⟩
    · have := h1.pre (-a)
      rwa [pre_neg_pre] at this
    · rw [hull_pre]
      simpa [VdW.pre] using h4
  · rintro ⟨v, h1, h2, h3, h4⟩
    exact ⟨pre a v, h1.pre a, pre_finite _ h2, hS _ _ h3, by rw [hull_pre]; exact h4⟩

/-! ## Components -/

/-- A set is a component of `Z` if it is connected, lies in `Z` and contains its neighbors in `Z`. -/
theorem isComp_iff {Z c : Set (Site d)} :
    IsComp Z c ↔ IsConn c ∧ (∀ x, x ∈ c → x ∈ Z) ∧ ∀ x, x ∈ c → ∀ y, Nb x y → y ∈ Z → y ∈ c := by
  constructor
  · intro h
    exact ⟨h.isConn, fun x hx => h.sub hx, fun x hx y hxy hy => h.nb hx hy hxy⟩
  · rintro ⟨⟨⟨p, hp⟩, hc⟩, h1, h2⟩
    refine ⟨p, h1 p hp, Subset.antisymm (fun y hy => (hc p hp y hy).mono h1) fun y hy => ?_⟩
    exact Conn.ind hy (P := fun z => z ∈ c) hp fun u v _ huv hv hu => h2 u hu v huv hv

/-! ## Measurability -/

section meas

variable {Ω : Type} [MeasurableSpace Ω] {Z : Ω → Set (Site d)}

/-- The event that `c` is a component. -/
theorem measurable_isComp (hZ : ∀ b, Measurable fun w => b ∈ Z w) (c : Set (Site d)) :
    Measurable fun w => IsComp (Z w) c := by
  simp only [isComp_iff]
  fun_prop

/-- The event that a block is hidden. -/
theorem measurable_hidden (hZ : ∀ b, Measurable fun w => b ∈ Z w) (S : Set (Set (Site d))) (b : Site d) :
    Measurable fun w => b ∈ hidden (Z w) S := by
  have h1 : (fun w => b ∈ hidden (Z w) S) = fun w =>
      ∃ v : Finset (Site d), IsComp (Z w) v ∧ (v : Set (Site d)) ∈ S ∧ b ∈ hull (v : Set (Site d)) := by
    funext w
    apply propext
    constructor
    · rintro ⟨v, h1, h2, h3, h4⟩
      exact ⟨h2.toFinset, by simpa using ⟨h1, h3, h4⟩⟩
    · rintro ⟨v, h1, h3, h4⟩
      exact ⟨v, h1, v.finite_toSet, h3, h4⟩
  rw [h1]
  have h2 := fun c : Set (Site d) => measurable_isComp hZ c
  fun_prop

/-- The event that two blocks are connected. -/
theorem measurable_conn (hZ : ∀ b, Measurable fun w => b ∈ Z w) (x y : Site d) :
    Measurable fun w => Conn (Z w) x y := by
  let R : ℕ → Ω → Site d → Prop := fun n w =>
    Nat.rec (fun y => x ∈ Z w ∧ y = x) (fun _ Q y => ∃ u, Q u ∧ Nb u y ∧ y ∈ Z w) n
  have hR : ∀ n y, Measurable fun w => R n w y := by
    intro n
    induction n with
    | zero => intro y; exact (hZ x).and measurable_const
    | succ n ih =>
      intro y
      exact Measurable.exists fun u => (ih u).and (measurable_const.and (hZ y))
  have h1 : (fun w => Conn (Z w) x y) = fun w => ∃ n, R n w y := by
    funext w
    apply propext
    constructor
    · intro h
      refine h.ind (P := fun z => ∃ n, R n w z) ⟨0, h.1, rfl⟩ ?_
      rintro u v _ huv hv ⟨n, hn⟩
      exact ⟨n + 1, u, hn, huv, hv⟩
    · rintro ⟨n, hn⟩
      revert y
      induction n with
      | zero => rintro y ⟨h1, rfl⟩; exact Conn.refl h1
      | succ n ih => rintro y ⟨u, h1, h2, h3⟩; exact (ih u h1).step h2 h3
  rw [h1]
  exact Measurable.exists fun n => hR n y

end meas

end VdW
