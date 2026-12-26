-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.Conf

/-!
# Sums over the points of a configuration with hard core

In a bounded region a configuration with hard core has finitely many points. This file bounds their number and proves that
sums over points and over pairs of points are measurable functions of the configuration.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace VdW

variable {d : ℕ}

/-- The small cell that contains a point. Its side is `1 / (d+1)`, so its Euclidean diameter is below `1`. -/
noncomputable def fl (x : Pt d) : Fin d → ℤ := fun k => ⌊((d : ℝ) + 1) * x k⌋

lemma measurable_fl : Measurable (fl : Pt d → Fin d → ℤ) :=
  measurable_pi_iff.2 fun k =>
    Int.measurable_floor.comp ((measurable_pi_apply (X := fun _ : Fin d => ℝ) k).const_mul _)

lemma eucl_lt_one_of_fl_eq {x y : Pt d} (h : fl x = fl y) : eucl (x - y) < 1 := by
  have hd : (0:ℝ) < (d:ℝ) + 1 := by positivity
  have h1 : ‖x - y‖ ≤ 1 / ((d:ℝ) + 1) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    have hk : ⌊((d : ℝ) + 1) * x k⌋ = ⌊((d : ℝ) + 1) * y k⌋ := congrFun h k
    have h2 := Int.abs_sub_lt_one_of_floor_eq_floor hk
    rw [← mul_sub, abs_mul, abs_of_pos hd] at h2
    rw [Pi.sub_apply, Real.norm_eq_abs, le_div_iff₀ hd, mul_comm]
    exact h2.le
  calc eucl (x - y) ≤ d * ‖x - y‖ := eucl_le _
    _ ≤ d * (1 / ((d:ℝ) + 1)) := by gcongr
    _ < 1 := by rw [mul_one_div, div_lt_one hd]; linarith

lemma HC.eq_of_fl {X : Conf d} (hX : HC X) {x y : Pt d} (hx : x ∈ X.pts) (hy : y ∈ X.pts)
    (h : fl x = fl y) : x = y := by
  by_contra hne
  exact absurd (hX hx hy hne) (not_le.2 (eucl_lt_one_of_fl_eq h))

lemma HC.restrict {X : Conf d} (hX : HC X) (U : Set (Pt d)) : HC (X.restrict U) :=
  fun _ hx _ hy hne => hX hx.1 hy.1 hne

lemma HC.shift {X : Conf d} (hX : HC X) (v : Pt d) : HC (X.shift v) := by
  intro x hx y hy hne
  have := hX (show x - v ∈ X.pts from hx) (show y - v ∈ X.pts from hy) (fun h => hne (by simpa using h))
  simpa using this

/-- The number of cells that meet a box with sides `s`. -/
noncomputable def cellBound (s : Pt d) : ℝ := ∏ k, (((d : ℝ) + 1) * s k + 2)

/-- The box with lower corner `v` and sides `s`. -/
def rect (v s : Pt d) : Set (Pt d) := Set.univ.pi fun k => Ico (v k) (v k + s k)

lemma measurableSet_rect (v s : Pt d) : MeasurableSet (rect v s) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma HC.finite_and_card {X : Conf d} (hX : HC X) (v s : Pt d) (hs : ∀ k, 0 ≤ s k) :
    (X.pts ∩ rect v s).Finite ∧ ((X.pts ∩ rect v s).ncard : ℝ) ≤ cellBound s := by
  let F : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun k => Finset.Icc ⌊((d : ℝ) + 1) * v k⌋ ⌊((d : ℝ) + 1) * (v k + s k)⌋
  have hd : (0:ℝ) < (d:ℝ) + 1 := by positivity
  have hmaps : MapsTo fl (X.pts ∩ rect v s) (F : Set (Fin d → ℤ)) := by
    intro x hx
    simp only [F, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    intro k
    have hk := hx.2 k (mem_univ k)
    exact ⟨Int.floor_le_floor (by have := hk.1; gcongr), Int.floor_le_floor (by have := hk.2.le; gcongr)⟩
  have hinj : InjOn fl (X.pts ∩ rect v s) := fun x hx y hy h => hX.eq_of_fl hx.1 hy.1 h
  have hfin : (X.pts ∩ rect v s).Finite := Set.Finite.of_injOn hmaps hinj F.finite_toSet
  refine ⟨hfin, ?_⟩
  have h1 : (X.pts ∩ rect v s).ncard ≤ F.card := by
    rw [← Set.ncard_coe_finset F]
    exact Set.ncard_le_ncard_of_injOn fl hmaps hinj F.finite_toSet
  calc ((X.pts ∩ rect v s).ncard : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast h1
    _ = ∏ k, ((Finset.Icc ⌊((d : ℝ) + 1) * v k⌋ ⌊((d : ℝ) + 1) * (v k + s k)⌋).card : ℝ) := by
        simp only [F, Fintype.card_piFinset, Nat.cast_prod]
    _ ≤ cellBound s := by
        refine Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ => ?_
        rw [Int.card_Icc]
        have h2 : ⌊((d : ℝ) + 1) * v k⌋ ≤ ⌊((d : ℝ) + 1) * (v k + s k)⌋ :=
          Int.floor_le_floor (by have := hs k; gcongr; linarith)
        have h3 : ((⌊((d : ℝ) + 1) * (v k + s k)⌋ + 1 - ⌊((d : ℝ) + 1) * v k⌋).toNat : ℝ)
            = ((⌊((d : ℝ) + 1) * (v k + s k)⌋ + 1 - ⌊((d : ℝ) + 1) * v k⌋ : ℤ) : ℝ) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg (by linarith)]
        rw [h3]
        push_cast
        have h4 := Int.floor_le (((d : ℝ) + 1) * (v k + s k))
        have h5 := Int.lt_floor_add_one (((d : ℝ) + 1) * v k)
        nlinarith

/-- A region is bounded if it lies in some box. -/
def Bdd (U : Set (Pt d)) : Prop := ∃ v s : Pt d, (∀ k, 0 ≤ s k) ∧ U ⊆ rect v s

lemma bdd_rect (v s : Pt d) (hs : ∀ k, 0 ≤ s k) : Bdd (rect v s) := ⟨v, s, hs, Subset.rfl⟩

lemma Bdd.mono {U V : Set (Pt d)} (hV : Bdd V) (h : U ⊆ V) : Bdd U := by
  obtain ⟨v, s, hs, hh⟩ := hV; exact ⟨v, s, hs, h.trans hh⟩

lemma Bdd.union {U V : Set (Pt d)} (hU : Bdd U) (hV : Bdd V) : Bdd (U ∪ V) := by
  obtain ⟨v, s, hs, h1⟩ := hU
  obtain ⟨v', s', hs', h2⟩ := hV
  refine ⟨fun k => min (v k) (v' k), fun k => (max (v k + s k) (v' k + s' k)) - min (v k) (v' k), ?_, ?_⟩
  · intro k
    have := hs k
    have h3 := min_le_left (v k) (v' k)
    have h4 := le_max_left (v k + s k) (v' k + s' k)
    linarith
  · rintro x (hx | hx) k hk
    · have := h1 hx k hk
      exact ⟨(min_le_left _ _).trans this.1, by
        have h4 := le_max_left (v k + s k) (v' k + s' k); have := this.2; simp only; linarith⟩
    · have := h2 hx k hk
      exact ⟨(min_le_right _ _).trans this.1, by
        have h4 := le_max_right (v k + s k) (v' k + s' k); have := this.2; simp only; linarith⟩

lemma Bdd.biUnion {ι : Type*} (F : Finset ι) {U : ι → Set (Pt d)} (h : ∀ i ∈ F, Bdd (U i)) :
    Bdd (⋃ i ∈ F, U i) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, 0, fun _ => le_rfl, by simp⟩
  | insert i F hi ih =>
    rw [Finset.set_biUnion_insert]
    exact (h i (Finset.mem_insert_self _ _)).union (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma Bdd.volume_ne_top {U : Set (Pt d)} (hU : Bdd U) : volume U ≠ ∞ := by
  obtain ⟨v, s, -, h⟩ := hU
  refine measure_ne_top_of_subset h ?_
  rw [rect, volume_pi_pi]
  exact ENNReal.prod_ne_top fun k _ => by simp

lemma HC.finite {X : Conf d} (hX : HC X) {U : Set (Pt d)} (hU : Bdd U) : (X.pts ∩ U).Finite := by
  obtain ⟨v, s, hs, h⟩ := hU
  exact (hX.finite_and_card v s hs).1.subset (inter_subset_inter_right _ h)

open Classical in
/-- The points of the configuration in the region `U`, as a finite set. -/
noncomputable def ptsIn (X : Conf d) (U : Set (Pt d)) : Finset (Pt d) :=
  if h : (X.pts ∩ U).Finite then h.toFinset else ∅

lemma mem_ptsIn {X : Conf d} (hX : HC X) {U : Set (Pt d)} (hU : Bdd U) {x : Pt d} :
    x ∈ ptsIn X U ↔ x ∈ X.pts ∧ x ∈ U := by
  rw [ptsIn, dif_pos (hX.finite hU)]; simp

lemma coe_ptsIn {X : Conf d} (hX : HC X) {U : Set (Pt d)} (hU : Bdd U) :
    (ptsIn X U : Set (Pt d)) = X.pts ∩ U := by
  ext x; simp [mem_ptsIn hX hU]

lemma mem_of_mem_ptsIn {X : Conf d} {U : Set (Pt d)} {x : Pt d} (h : x ∈ ptsIn X U) : x ∈ X.pts ∧ x ∈ U := by
  rw [ptsIn] at h
  split_ifs at h with h1
  · simpa using h
  · simp at h

lemma card_ptsIn (X : Conf d) (U : Set (Pt d)) : (ptsIn X U).card = (X.pts ∩ U).ncard := by
  rw [ptsIn]
  split_ifs with h
  · exact (Set.ncard_eq_toFinset_card _ h).symm
  · rw [Set.Infinite.ncard h]; rfl

lemma card_ptsIn_rect {X : Conf d} (hX : HC X) (v s : Pt d) (hs : ∀ k, 0 ≤ s k) :
    ((ptsIn X (rect v s)).card : ℝ) ≤ cellBound s := by
  rw [card_ptsIn]; exact (hX.finite_and_card v s hs).2

lemma ptsIn_mono {X : Conf d} (hX : HC X) {U V : Set (Pt d)} (hV : Bdd V) (h : U ⊆ V) :
    ptsIn X U ⊆ ptsIn X V := by
  intro x hx
  rw [mem_ptsIn hX (hV.mono h)] at hx
  exact (mem_ptsIn hX hV).2 ⟨hx.1, h hx.2⟩

/-! ## Measurability -/

open Classical in
/-- The point of the configuration in a given small cell (or `0`). -/
noncomputable def cellPt (i : Fin d → ℤ) (X : Conf d) : Pt d :=
  if h : HC X ∧ (X.pts ∩ fl ⁻¹' {i}).Nonempty then h.2.choose else 0

lemma measurable_cellPt (i : Fin d → ℤ) : Measurable (cellPt (d := d) i) := by
  classical
  intro B hB
  have hc : MeasurableSet (fl ⁻¹' {i} : Set (Pt d)) := measurable_fl (measurableSet_singleton i)
  have key : cellPt i ⁻¹' B = ({X : Conf d | HC X} ∩ hit (fl ⁻¹' {i} ∩ B)) ∪
      (if (0 : Pt d) ∈ B then ({X : Conf d | HC X} ∩ hit (fl ⁻¹' {i}))ᶜ else ∅) := by
    ext X
    by_cases h : HC X ∧ (X.pts ∩ fl ⁻¹' {i}).Nonempty
    · have hs := h.2.choose_spec
      have hval : cellPt i X = h.2.choose := by rw [cellPt, dif_pos h]
      have h1 : X ∈ {X : Conf d | HC X} ∩ hit (fl ⁻¹' {i}) := ⟨h.1, h.2⟩
      have h2 : X ∉ (if (0 : Pt d) ∈ B then ({X : Conf d | HC X} ∩ hit (fl ⁻¹' {i}))ᶜ else ∅) := by
        split_ifs
        · exact fun h3 => h3 h1
        · exact fun h3 => h3
      rw [mem_union, or_iff_left h2, mem_preimage, hval]
      constructor
      · intro hx; exact ⟨h.1, ⟨_, hs.1, hs.2, hx⟩⟩
      · rintro ⟨_, y, hy, hy2, hy3⟩
        have : h.2.choose = y := h.1.eq_of_fl hs.1 hy (hs.2.trans hy2.symm)
        rwa [this]
    · have hval : cellPt i X = 0 := by rw [cellPt, dif_neg h]
      have h1 : X ∉ {X : Conf d | HC X} ∩ hit (fl ⁻¹' {i} ∩ B) := by
        rintro ⟨h2, y, hy, hy2, _⟩; exact h ⟨h2, ⟨y, hy, hy2⟩⟩
      rw [mem_union, or_iff_right h1, mem_preimage, hval]
      split_ifs with h0
      · simp only [h0, true_iff]; exact fun h3 => h ⟨h3.1, h3.2⟩
      · simp [h0]
  rw [key]
  refine (measurableSet_HC.inter (measurableSet_hit (hc.inter hB))).union ?_
  split_ifs
  · exact (measurableSet_HC.inter (measurableSet_hit hc)).compl
  · exact MeasurableSet.empty

lemma cellPt_eq {X : Conf d} (hX : HC X) {x : Pt d} (hx : x ∈ X.pts) : cellPt (fl x) X = x := by
  have h : HC X ∧ (X.pts ∩ fl ⁻¹' {fl x}).Nonempty := ⟨hX, x, hx, rfl⟩
  rw [cellPt, dif_pos h]
  exact hX.eq_of_fl h.2.choose_spec.1 hx h.2.choose_spec.2

open Classical in
/-- A sum over points, written with cells. -/
lemma sum_ptsIn_eq {X : Conf d} (hX : HC X) {v s : Pt d} {U : Set (Pt d)} (hs : ∀ k, 0 ≤ s k)
    (hU : U ⊆ rect v s) (f : Pt d → ℝ) :
    ∑ x ∈ ptsIn X U, f x =
      ∑ i ∈ Fintype.piFinset fun k => Finset.Icc ⌊((d : ℝ) + 1) * v k⌋ ⌊((d : ℝ) + 1) * (v k + s k)⌋,
        if X ∈ hit (fl ⁻¹' {i} ∩ U) then f (cellPt i X) else 0 := by
  have hUb : Bdd U := ⟨v, s, hs, hU⟩
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun x _ => fl x) ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_ptsIn hX hUb] at hx
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨fun k => ?_, ⟨x, hx.1, rfl, hx.2⟩⟩
    have hk := hU hx.2 k (mem_univ k)
    exact ⟨Int.floor_le_floor (by have := hk.1; gcongr), Int.floor_le_floor (by have := hk.2.le; gcongr)⟩
  · intro x hx y hy h
    rw [mem_ptsIn hX hUb] at hx hy
    exact hX.eq_of_fl hx.1 hy.1 h
  · intro i hi
    obtain ⟨x, hx, hxi, hxU⟩ := (Finset.mem_filter.1 hi).2
    exact ⟨x, (mem_ptsIn hX hUb).2 ⟨hx, hxU⟩, hxi⟩
  · intro x hx
    rw [mem_ptsIn hX hUb] at hx
    rw [cellPt_eq hX hx.1]

section Measurable

variable {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → Conf d}

open Classical in
/-- Sums over one point are measurable. -/
theorem measurable_sum_one (hX : Measurable X) (hXc : ∀ w, HC (X w)) {U : Set (Pt d)} (hU : Bdd U)
    (hUm : MeasurableSet U) {f : Pt d → ℝ} (hf : Measurable f) :
    Measurable fun w => ∑ x ∈ ptsIn (X w) U, f x := by
  obtain ⟨v, s, hs, hh⟩ := hU
  simp_rw [fun w => sum_ptsIn_eq (hXc w) hs hh f]
  refine Finset.measurable_sum _ fun i _ => ?_
  refine Measurable.ite ?_ (hf.comp ((measurable_cellPt i).comp hX)) measurable_const
  exact hX (measurableSet_hit ((measurable_fl (measurableSet_singleton i)).inter hUm))

open Classical in
/-- Sums over two points are measurable. -/
theorem measurable_sum_two (hX : Measurable X) (hXc : ∀ w, HC (X w)) (hY : Measurable Y)
    (hYc : ∀ w, HC (Y w)) {U V : Set (Pt d)} (hU : Bdd U) (hUm : MeasurableSet U) (hV : Bdd V)
    (hVm : MeasurableSet V) {f : Pt d → Pt d → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable fun w => ∑ x ∈ ptsIn (X w) U, ∑ y ∈ ptsIn (Y w) V, f x y := by
  obtain ⟨v, s, hs, hh⟩ := hU
  obtain ⟨v', s', hs', hh'⟩ := hV
  have key : (fun w => ∑ x ∈ ptsIn (X w) U, ∑ y ∈ ptsIn (Y w) V, f x y) = fun w =>
      ∑ i ∈ Fintype.piFinset fun k => Finset.Icc ⌊((d : ℝ) + 1) * v k⌋ ⌊((d : ℝ) + 1) * (v k + s k)⌋,
        if X w ∈ hit (fl ⁻¹' {i} ∩ U) then
          ∑ j ∈ Fintype.piFinset fun k =>
              Finset.Icc ⌊((d : ℝ) + 1) * v' k⌋ ⌊((d : ℝ) + 1) * (v' k + s' k)⌋,
            if Y w ∈ hit (fl ⁻¹' {j} ∩ V) then f (cellPt i (X w)) (cellPt j (Y w)) else 0
        else 0 := by
    funext w
    rw [sum_ptsIn_eq (hXc w) hs hh]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_ptsIn_eq (hYc w) hs' hh']
  rw [key]
  refine Finset.measurable_sum _ fun i _ => ?_
  refine Measurable.ite
    (hX (measurableSet_hit ((measurable_fl (measurableSet_singleton i)).inter hUm))) ?_ measurable_const
  refine Finset.measurable_sum _ fun j _ => ?_
  refine Measurable.ite
    (hY (measurableSet_hit ((measurable_fl (measurableSet_singleton j)).inter hVm))) ?_ measurable_const
  exact hf.comp (((measurable_cellPt i).comp hX).prodMk ((measurable_cellPt j).comp hY))

end Measurable

/-- The empty configuration. -/
def emptyConf (d : ℕ) : Conf d := ⟨∅⟩

lemma HC_empty : HC (emptyConf d) := by intro x hx; exact absurd hx (notMem_empty x)

open Classical in
/-- The configuration itself if it satisfies the hard core condition, and otherwise the empty configuration. -/
noncomputable def core (X : Conf d) : Conf d := if HC X then X else emptyConf d

lemma core_eq {X : Conf d} (h : HC X) : core X = X := if_pos h

lemma HC_core (X : Conf d) : HC (core X) := by
  unfold core; split_ifs with h
  · exact h
  · exact HC_empty

lemma measurable_core : Measurable (core (d := d)) := by
  classical
  exact Measurable.ite measurableSet_HC measurable_id measurable_const

end VdW
