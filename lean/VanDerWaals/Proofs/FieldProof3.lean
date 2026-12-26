-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.FieldProof2

/-!
# The family of the hidden shapes

A finite connected set `c` is put into the family if the probability that it is a wall that is not yet hidden is
smaller than `exp (-κ |c|)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace VdW

variable {d : ℕ}

/-! ## Covered walls and visible walls -/

/-- `c` lies in the hull of a finite component of `Z` that belongs to `S`. -/
def Covered (Z : Set (Site d)) (S : Set (Set (Site d))) (c : Set (Site d)) : Prop :=
  ∃ v, IsComp Z v ∧ v.Finite ∧ v ∈ S ∧ c ⊆ hull v

/-- `c` is a component of `Z` that is not covered. -/
def Fresh (Z : Set (Site d)) (S : Set (Set (Site d))) (c : Set (Site d)) : Prop :=
  IsComp Z c ∧ ¬ Covered Z S c

/-- A covered set is covered by each larger family. -/
theorem Covered.mono {Z : Set (Site d)} {S S' : Set (Set (Site d))} (h : S ⊆ S') {c : Set (Site d)}
    (hc : Covered Z S c) : Covered Z S' c := by
  obtain ⟨v, h1, h2, h3, h4⟩ := hc
  exact ⟨v, h1, h2, h h3, h4⟩

/-- Covered sets are invariant under translations if the family is. -/
theorem Covered.pre {Z : Set (Site d)} {S : Set (Set (Site d))} (hS : ∀ a v, v ∈ S → pre a v ∈ S)
    {c : Set (Site d)} (hc : Covered Z S c) (a : Site d) : Covered (pre a Z) S (pre a c) := by
  obtain ⟨v, h1, h2, h3, h4⟩ := hc
  exact ⟨VdW.pre a v, h1.pre a, pre_finite a h2, hS a v h3, by rw [hull_pre]; exact pre_mono a h4⟩

/-- Uncovered components are invariant under translations. -/
theorem fresh_pre {Z : Set (Site d)} {S : Set (Set (Site d))} (hS : ∀ a v, v ∈ S → pre a v ∈ S)
    {c : Set (Site d)} (a : Site d) : Fresh (pre a Z) S (pre a c) ↔ Fresh Z S c := by
  refine and_congr (isComp_pre a) (not_congr ⟨fun h => ?_, fun h => h.pre hS a⟩)
  have := h.pre hS (-a)
  rwa [pre_neg_pre, pre_neg_pre] at this

/-- A block of `Z` that is connected in `Z` with a hidden block is hidden. -/
theorem hidden_of_conn {Z : Set (Site d)} {S : Set (Set (Site d))} {x y : Site d} (h : Conn Z x y)
    (hy : y ∈ hidden Z S) : x ∈ hidden Z S := by
  obtain ⟨v, h1, h2, h3, h4⟩ := hy
  have h5 : IsComp Z {z | Conn Z x z} := ⟨x, h.left, rfl⟩
  exact ⟨v, h1, h2, h3, h1.sub_hull_of_mem h5 h h4 (Conn.refl h.left)⟩

/-- The components of the visible set are the components of `Z` that are not covered. -/
theorem isComp_visible {Z : Set (Site d)} {S : Set (Set (Site d))} {c : Set (Site d)} :
    IsComp (Z \ hidden Z S) c ↔ Fresh Z S c := by
  constructor
  · intro h
    refine ⟨isComp_iff.2 ⟨h.isConn, fun x hx => (h.sub hx).1, fun x hx y hxy hy => ?_⟩, ?_⟩
    · have hx' := h.sub hx
      exact h.nb hx ⟨hy, fun hyh => hx'.2 (hidden_of_conn (Conn.of_nb hx'.1 hy hxy) hyh)⟩ hxy
    · rintro ⟨v, h1, h2, h3, h4⟩
      obtain ⟨x, hx⟩ := h.isConn.1
      exact (h.sub hx).2 ⟨v, h1, h2, h3, h4 hx⟩
  · rintro ⟨h, hc⟩
    refine isComp_iff.2 ⟨h.isConn, fun x hx => ⟨h.sub hx, ?_⟩, fun x hx y hxy hy => h.nb hx hy.1 hxy⟩
    rintro ⟨v, h1, h2, h3, h4⟩
    exact hc ⟨v, h1, h2, h3, h1.sub_hull_of_mem h hx h4⟩

section prob

variable {Ω : Type} [MeasurableSpace Ω]

/-- The event that `c` is an uncovered component. -/
theorem measurable_fresh {Z : Ω → Set (Site d)} (hZ : ∀ b, Measurable fun w => b ∈ Z w)
    (S : Set (Set (Site d))) (c : Set (Site d)) : Measurable fun w => Fresh (Z w) S c := by
  have h1 : (fun w => Fresh (Z w) S c) = fun w => IsComp (Z w) c ∧
      ¬ ∃ v : Finset (Site d), IsComp (Z w) v ∧ (v : Set (Site d)) ∈ S ∧ c ⊆ hull (v : Set (Site d)) := by
    funext w
    refine propext (and_congr Iff.rfl (not_congr ⟨?_, ?_⟩))
    · rintro ⟨v, h1, h2, h3, h4⟩
      exact ⟨h2.toFinset, by simpa using ⟨h1, h3, h4⟩⟩
    · rintro ⟨v, h1, h3, h4⟩
      exact ⟨v, h1, v.finite_toSet, h3, h4⟩
  rw [h1]
  have h2 := fun c : Set (Site d) => measurable_isComp hZ c
  fun_prop

/-- The hidden shapes after `k` steps. -/
noncomputable def shapes (P : Measure Ω) (Z : Ω → Set (Site d)) (κ : ℝ) : ℕ → Set (Set (Site d))
  | 0 => ∅
  | k + 1 => shapes P Z κ k ∪ {c | IsConn c ∧ c.Finite ∧
      P {w | Fresh (Z w) (shapes P Z κ k) c} < ENNReal.ofReal (Real.exp (-κ * c.ncard))}

/-- All hidden shapes. -/
noncomputable def allShapes (P : Measure Ω) (Z : Ω → Set (Site d)) (κ : ℝ) : Set (Set (Site d)) := ⋃ k, shapes P Z κ k

variable {P : Measure Ω} {Z : Ω → Set (Site d)} {κ : ℝ}

/-- The families of hidden shapes increase. -/
theorem shapes_mono : Monotone (shapes P Z κ) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

/-- If `c` is not a hidden shape after `k + 1` steps, it is an uncovered wall after `k` steps with probability
`≥ exp (-κ |c|)`. -/
theorem mem_shapes_succ {k : ℕ} {c : Set (Site d)} (h1 : IsConn c) (h2 : c.Finite)
    (h : c ∉ shapes P Z κ (k + 1)) :
    ENNReal.ofReal (Real.exp (-κ * c.ncard)) ≤ P {w | Fresh (Z w) (shapes P Z κ k) c} := by
  by_contra hcon
  exact h (Or.inr ⟨h1, h2, not_le.1 hcon⟩)

/-- The hidden shapes are invariant under translations. -/
theorem shapes_pre {T : Site d → Ω → Ω} (hP : Stationary P T) (hZ : ∀ b, Measurable fun w => b ∈ Z w)
    (hT : ∀ a w, Z (T a w) = pre a (Z w)) (k : ℕ) :
    ∀ a v, v ∈ shapes P Z κ k → pre a v ∈ shapes P Z κ k := by
  induction k with
  | zero => intro a v hv; exact hv
  | succ k ih =>
    rintro a v (hv | ⟨h1, h2, h3⟩)
    · exact Or.inl (ih a v hv)
    · refine Or.inr ⟨h1.pre a, pre_finite a h2, ?_⟩
      rw [pre_ncard]
      refine lt_of_eq_of_lt ?_ h3
      rw [← (hP.mp a).measure_preimage (measurableSet_setOf.2 (measurable_fresh hZ _ _)).nullMeasurableSet]
      congr 1
      ext w
      simp only [mem_preimage, mem_setOf_eq, hT, fresh_pre ih]

/-- The family of all hidden shapes is invariant under translations. -/
theorem allShapes_pre {T : Site d → Ω → Ω} (hP : Stationary P T) (hZ : ∀ b, Measurable fun w => b ∈ Z w)
    (hT : ∀ a w, Z (T a w) = pre a (Z w)) (a : Site d) (v : Set (Site d)) (hv : v ∈ allShapes P Z κ) :
    pre a v ∈ allShapes P Z κ := by
  obtain ⟨k, hk⟩ := mem_iUnion.1 hv
  exact mem_iUnion.2 ⟨k, shapes_pre hP hZ hT k a v hk⟩

/-- A connected finite set that is not a hidden shape is an uncovered wall with probability `≥ exp (-κ |c|)`. -/
theorem prob_fresh [IsProbabilityMeasure P] (hZ : ∀ b, Measurable fun w => b ∈ Z w) {c : Set (Site d)}
    (h1 : IsConn c) (h2 : c.Finite) (hc : c ∉ allShapes P Z κ) :
    ENNReal.ofReal (Real.exp (-κ * c.ncard)) ≤ P {w | Fresh (Z w) (allShapes P Z κ) c} := by
  have h3 : {w | Fresh (Z w) (allShapes P Z κ) c} = ⋂ k, {w | Fresh (Z w) (shapes P Z κ k) c} := by
    ext w
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · exact fun h k => ⟨h.1, fun h' => h.2 (h'.mono (subset_iUnion _ k))⟩
    · refine fun h => ⟨(h 0).1, ?_⟩
      rintro ⟨v, e1, e2, e3, e4⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 e3
      exact (h k).2 ⟨v, e1, e2, hk, e4⟩
  have h4 : Antitone fun k => {w | Fresh (Z w) (shapes P Z κ k) c} :=
    fun k l hkl w hw => ⟨hw.1, fun h' => hw.2 (h'.mono (shapes_mono hkl))⟩
  rw [h3]
  refine ge_of_tendsto' (tendsto_measure_iInter_atTop
    (fun k => (measurableSet_setOf.2 (measurable_fresh hZ _ _)).nullMeasurableSet) h4
    ⟨0, measure_ne_top _ _⟩) fun k => ?_
  exact mem_shapes_succ h1 h2 fun h => hc (mem_iUnion.2 ⟨k + 1, h⟩)

/-- The probability that a finite set is a component of the visible set is `0` or at least `exp (-κ |c|)`. -/
theorem prob_visible [IsProbabilityMeasure P] (hZ : ∀ b, Measurable fun w => b ∈ Z w) (c : Finset (Site d)) :
    P {w | IsComp (Z w \ hidden (Z w) (allShapes P Z κ)) (c : Set (Site d))} = 0 ∨
      ENNReal.ofReal (Real.exp (-κ * c.card)) ≤
        P {w | IsComp (Z w \ hidden (Z w) (allShapes P Z κ)) (c : Set (Site d))} := by
  simp only [isComp_visible]
  by_cases h1 : IsConn (c : Set (Site d))
  · by_cases h2 : (c : Set (Site d)) ∈ allShapes P Z κ
    · left
      refine measure_mono_null (t := ∅) (fun w h => ?_) measure_empty
      exact absurd ⟨c, h.1, c.finite_toSet, h2, sub_hull _⟩ h.2
    · right
      have := prob_fresh hZ h1 c.finite_toSet h2
      rwa [ncard_coe_finset] at this
  · left
    exact measure_mono_null (t := ∅) (fun w h => absurd h.1.isConn h1) measure_empty

/-! ## Hidden blocks are rare -/

/-- The event that `c` is an uncovered wall in the step in which it becomes a hidden shape. -/
def New (P : Measure Ω) (Z : Ω → Set (Site d)) (κ : ℝ) (c : Set (Site d)) : Set Ω :=
  {w | ∃ k, c ∈ shapes P Z κ (k + 1) ∧ c ∉ shapes P Z κ k ∧ Fresh (Z w) (shapes P Z κ k) c}

/-- Each hidden wall lies in the hull of a new one. -/
theorem exists_new {w : Ω} (k : ℕ) : ∀ v, v ∈ shapes P Z κ k → IsComp (Z w) v → v.Finite →
    ∃ u, IsComp (Z w) u ∧ u.Finite ∧ w ∈ New P Z κ u ∧ v ⊆ hull u := by
  induction k with
  | zero => intro v hv; exact absurd hv (notMem_empty v)
  | succ k ih =>
    intro v hv h1 h2
    by_cases h3 : v ∈ shapes P Z κ k
    · exact ih v h3 h1 h2
    by_cases h4 : Covered (Z w) (shapes P Z κ k) v
    · obtain ⟨u', e1, e2, e3, e4⟩ := h4
      obtain ⟨u, f1, f2, f3, f4⟩ := ih u' e3 e1 e2
      exact ⟨u, f1, f2, f3, e4.trans (hull_sub_hull f4)⟩
    · exact ⟨v, h1, h2, ⟨k, hv, h3, h1, h4⟩, sub_hull v⟩

/-- The probability that `c` is a new wall is at most `exp (-κ |c|)`. -/
theorem prob_new (c : Set (Site d)) : P (New P Z κ c) ≤ ENNReal.ofReal (Real.exp (-κ * c.ncard)) := by
  by_cases h : ∃ k, c ∈ shapes P Z κ (k + 1) ∧ c ∉ shapes P Z κ k
  · obtain ⟨k, h1, h2⟩ := h
    have h3 : New P Z κ c ⊆ {w | Fresh (Z w) (shapes P Z κ k) c} := by
      rintro w ⟨l, e1, e2, e3⟩
      have : l = k := by
        rcases lt_trichotomy l k with h | h | h
        · exact absurd (shapes_mono (show l + 1 ≤ k from h) e1) h2
        · exact h
        · exact absurd (shapes_mono (show k + 1 ≤ l from h) h1) e2
      subst this
      exact e3
    rcases h1 with h1 | h1
    · exact absurd h1 h2
    · exact (measure_mono h3).trans h1.2.2.le
  · have : New P Z κ c = ∅ := by
      ext w
      simp only [mem_empty_iff_false, iff_false]
      rintro ⟨k, e1, e2, _⟩
      exact h ⟨k, e1, e2⟩
    rw [this, measure_empty]
    exact bot_le

/-- The event that `c` is a new wall around `b`. -/
def NewAt (P : Measure Ω) (Z : Ω → Set (Site d)) (κ : ℝ) (b : Site d) (c : Finset (Site d)) : Set Ω :=
  {w | w ∈ New P Z κ (c : Set (Site d)) ∧ IsConn (c : Set (Site d)) ∧ b ∈ hull (c : Set (Site d))}

/-- The mean number of new walls whose hull contains `b`. -/
theorem sum_newAt {A : ℝ} {b : Site d} (hA : ∑' c : Finset (Site d),
    {c : Finset (Site d) | IsConn (c : Set (Site d)) ∧ b ∈ hull (c : Set (Site d))}.indicator
      (fun c => ENNReal.ofReal (Real.exp (-κ * c.card))) c ≤ ENNReal.ofReal (A * Real.exp (-κ / 2))) :
    ∑' c, P (NewAt P Z κ b c) ≤ ENNReal.ofReal (A * Real.exp (-κ / 2)) := by
  refine (ENNReal.tsum_le_tsum fun c => ?_).trans hA
  by_cases h : c ∈ {c : Finset (Site d) | IsConn (c : Set (Site d)) ∧ b ∈ hull (c : Set (Site d))}
  · rw [indicator_of_mem h, ← ncard_coe_finset]
    exact (measure_mono (t := New P Z κ (c : Set (Site d))) fun w (hw : w ∈ NewAt P Z κ b c) => hw.1).trans (prob_new _)
  · have : NewAt P Z κ b c = ∅ := by
      ext w
      simp only [mem_empty_iff_false, iff_false]
      exact fun hw => h hw.2
    rw [this, measure_empty]
    exact bot_le

/-- The probability that a block is hidden. -/
theorem prob_hidden {A : ℝ} {b : Site d} (hA : ∑' c : Finset (Site d),
    {c : Finset (Site d) | IsConn (c : Set (Site d)) ∧ b ∈ hull (c : Set (Site d))}.indicator
      (fun c => ENNReal.ofReal (Real.exp (-κ * c.card))) c ≤ ENNReal.ofReal (A * Real.exp (-κ / 2))) :
    P {w | b ∈ hidden (Z w) (allShapes P Z κ)} ≤ ENNReal.ofReal (A * Real.exp (-κ / 2)) := by
  refine (measure_mono (t := ⋃ c, NewAt P Z κ b c) ?_).trans ((measure_iUnion_le _).trans (sum_newAt hA))
  rintro w ⟨v, h1, h2, h3, h4⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 h3
  obtain ⟨u, e1, e2, e3, e4⟩ := exists_new k v hk h1 h2
  refine mem_iUnion.2 ⟨e2.toFinset, ?_⟩
  have h5 : ((e2.toFinset : Finset (Site d)) : Set (Site d)) = u := e2.coe_toFinset
  simp only [NewAt, mem_setOf_eq, h5]
  exact ⟨e3, e1.isConn, hull_sub_hull e4 h4⟩

/-- Almost surely each block lies in the hulls of finitely many hidden walls. -/
theorem finite_hidden (hd : 2 ≤ d) {A : ℝ} (hA : ∀ b : Site d, ∑' c : Finset (Site d),
    {c : Finset (Site d) | IsConn (c : Set (Site d)) ∧ b ∈ hull (c : Set (Site d))}.indicator
      (fun c => ENNReal.ofReal (Real.exp (-κ * c.card))) c ≤ ENNReal.ofReal (A * Real.exp (-κ / 2))) :
    ∀ᵐ w ∂P, ∀ b, {v | IsComp (Z w) v ∧ v.Finite ∧ v ∈ allShapes P Z κ ∧ b ∈ hull v}.Finite := by
  rw [ae_all_iff]
  intro b
  have h1 : ∀ᵐ w ∂P, {c | w ∈ NewAt P Z κ b c}.Finite :=
    ae_finite_setOf_mem ((sum_newAt (hA b)).trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [h1] with w hw
  refine (hw.biUnion (t := fun c => {v : Set (Site d) | v ⊆ hull (c : Set (Site d))})
    fun c hc => (hullBound d hd _ hc.2.1 c.finite_toSet).1.finite_subsets).subset ?_
  rintro v ⟨h1, h2, h3, h4⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 h3
  obtain ⟨u, e1, e2, e3, e4⟩ := exists_new k v hk h1 h2
  have h5 : ((e2.toFinset : Finset (Site d)) : Set (Site d)) = u := e2.coe_toFinset
  refine mem_biUnion (x := e2.toFinset) ?_ ?_
  · simp only [NewAt, mem_setOf_eq, h5]
    exact ⟨e3, e1.isConn, hull_sub_hull e4 h4⟩
  · simp only [mem_setOf_eq, h5]
    exact e4

end prob

end VdW
