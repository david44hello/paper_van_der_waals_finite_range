-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.GlueEntropyProof1

/-!
# Gluing, part 2: Shearer's inequality for the blocks that the earlier copies leave free
-/

@[expose] public section

open MeasureTheory Set Filter Topology InformationTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VdW.Shearer

variable {d : ℕ}

/-! ## Shearer's inequality -/

/-- Shearer's inequality for a submodular function and sets `T t` with weights `w t` that cover each point of `A` with
the total weight `q`. -/
theorem shearer {α τ : Type*} [DecidableEq α] {f : Finset α → ℝ} (hf0 : f ∅ = 0)
    (hf : ∀ (S S' : Finset α) (a : α), S ⊆ S' → a ∉ S' → f (insert a S') - f S' ≤ f (insert a S) - f S)
    (F : Finset τ) (w : τ → ℝ) (hw : ∀ t ∈ F, 0 ≤ w t) (T : τ → Finset α) (q : ℝ) (A : Finset α)
    (hq : ∀ a ∈ A, ∑ t ∈ F, (if a ∈ T t then w t else 0) = q) :
    q * f A ≤ ∑ t ∈ F, w t * f (T t ∩ A) := by
  induction A using Finset.induction_on with
  | empty => simp [hf0]
  | insert a A ha ih =>
    have h1 := ih fun b hb => hq b (Finset.mem_insert_of_mem hb)
    have h2 := hq a (Finset.mem_insert_self _ _)
    have h3 : ∀ t ∈ F, w t * f (T t ∩ A) + (if a ∈ T t then w t else 0) * (f (insert a A) - f A)
        ≤ w t * f (T t ∩ insert a A) := by
      intro t ht
      by_cases hat : a ∈ T t
      · rw [if_pos hat, Finset.inter_insert_of_mem hat, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (hw t ht)
        have := hf (T t ∩ A) A a Finset.inter_subset_right ha
        linarith
      · rw [if_neg hat, Finset.inter_insert_of_notMem hat, zero_mul, add_zero]
    have h4 := Finset.sum_le_sum h3
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, h2] at h4
    linarith

/-! ## Entropy as a submodular function -/

lemma relEnt_empty (ν : Measure (Conf d)) [IsProbabilityMeasure ν] : relEnt ν (∅ : Set (Pt d)) = 0 := by
  have h := relEnt_superadd (ω := ν) (A := (∅ : Set (Pt d))) (C := (∅ : Set (Pt d))) MeasurableSet.empty
    MeasurableSet.empty (by simp) (by simp) (disjoint_empty _)
  have e : ν.map (fun X : Conf d => X.restrict ∅) = poi (∅ : Set (Pt d)) := by
    haveI := isProb_map (μ := ν) (measurable_restrict (d := d) MeasurableSet.empty)
    haveI := isProbabilityMeasure_poi (d := d) (U := ∅) (by simp)
    refine ext_of_void fun B hB => ?_
    rw [Measure.map_apply (measurable_restrict MeasurableSet.empty) (measurableSet_hit hB).compl,
      poi_apply_void (by simp) MeasurableSet.empty hB]
    have : (fun X : Conf d => X.restrict ∅) ⁻¹' (hit B)ᶜ = univ := by
      ext X; simp [hit, Conf.restrict]
    rw [this]; simp
  haveI := isProbabilityMeasure_poi (d := d) (U := ∅) (by simp)
  rw [relEnt, e, klDiv_self]

lemma entR_submod {ν : Measure (Conf d)} [IsProbabilityMeasure ν] {A B C : Set (Pt d)} (hAm : MeasurableSet A)
    (hBm : MeasurableSet B) (hCm : MeasurableSet C) (hA : volume A ≠ ∞) (hB : volume B ≠ ∞) (hC : volume C ≠ ∞)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) (hfin : relEnt ν (A ∪ B ∪ C) ≠ ∞) :
    entR ν (A ∪ B ∪ C) - entR ν (A ∪ B) ≤ entR ν (B ∪ C) - entR ν B := by
  have hABC : volume (A ∪ B ∪ C) ≠ ∞ := measure_union_ne_top (measure_union_ne_top hA hB) hC
  have hm := (hAm.union hBm).union hCm
  have f1 : relEnt ν (A ∪ B) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (relEnt_mono (hAm.union hBm) hm hABC subset_union_left)
  have f2 : relEnt ν B ≠ ∞ :=
    ne_top_of_le_ne_top f1 (relEnt_mono hBm (hAm.union hBm) (measure_union_ne_top hA hB) subset_union_right)
  have f3 : relEnt ν (B ∪ C) ≠ ∞ := by
    refine ne_top_of_le_ne_top hfin (relEnt_mono (hBm.union hCm) hm hABC ?_)
    rw [union_assoc]; exact subset_union_right
  have h := relEnt_supermodular (ω := ν) hAm hBm hCm hA hB hC hAB hAC hBC
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, f2⟩) h
  rw [ENNReal.toReal_add f1 f3, ENNReal.toReal_add hfin f2] at h1
  have v1 : (volume (A ∪ B ∪ C)).toReal = (volume (A ∪ B)).toReal + (volume C).toReal := by
    rw [measure_union (Disjoint.union_left hAC hBC) hCm, ENNReal.toReal_add (measure_union_ne_top hA hB) hC]
  have v2 : (volume (B ∪ C)).toReal = (volume B).toReal + (volume C).toReal := by
    rw [measure_union hBC hCm, ENNReal.toReal_add hB hC]
  simp only [entR, v1, v2]
  linarith

/-! ## Unions of blocks -/

/-- The union of the blocks with indices in `S`. -/
def blockU (l : ℝ) {K : ℕ} (S : Finset (Fin d → Fin K)) : Set (Pt d) := ⋃ b ∈ S, blk l (boxSite b)

lemma boxSite_injective {K : ℕ} : Function.Injective (boxSite : (Fin d → Fin K) → Site d) := by
  intro b b' h
  funext k
  have := congrFun h k
  simp only [boxSite, Nat.cast_inj] at this
  exact Fin.ext this

lemma boxSite_mem {K : ℕ} (b : Fin d → Fin K) : boxSite b ∈ latBox d K := by
  simp only [latBox, Fintype.mem_piFinset, Finset.mem_Ico, boxSite]
  exact fun k => ⟨by positivity, by exact_mod_cast (b k).2⟩

lemma exists_boxSite {K : ℕ} {s : Site d} (h : s ∈ latBox d K) : ∃ b : Fin d → Fin K, boxSite b = s := by
  simp only [latBox, Fintype.mem_piFinset, Finset.mem_Ico] at h
  refine ⟨fun k => ⟨(s k).toNat, by have := h k; omega⟩, ?_⟩
  funext k
  have := h k
  simp only [boxSite]; omega

lemma measurableSet_blk (l : ℝ) (b : Site d) : MeasurableSet (blk l b) := measurableSet_cube _ _

lemma bdd_blk {l : ℝ} (hl : 0 ≤ l) (b : Site d) : Bdd (blk l b) := bdd_cube _ hl

lemma blk_disjoint {l : ℝ} (hl : 0 < l) {b b' : Site d} (h : b ≠ b') : Disjoint (blk l b) (blk l b') := by
  rw [Set.disjoint_left]
  intro x hx hy
  have := corner_gap hl h hx hy
  simp at this

lemma blk_subset_box {l : ℝ} (hl : 0 < l) {K : ℕ} {b : Site d} (hb : b ∈ latBox d K) : blk l b ⊆ box d (K * l) :=
  cube_corner_subset hl le_rfl hb

lemma measurableSet_blockU (l : ℝ) {K : ℕ} (S : Finset (Fin d → Fin K)) : MeasurableSet (blockU l S) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_blk _ _

lemma bdd_blockU {l : ℝ} (hl : 0 ≤ l) {K : ℕ} (S : Finset (Fin d → Fin K)) : Bdd (blockU l S) :=
  Bdd.biUnion _ fun _ _ => bdd_blk hl _

lemma blockU_subset_box {l : ℝ} (hl : 0 < l) {K : ℕ} (S : Finset (Fin d → Fin K)) : blockU l S ⊆ box d (K * l) :=
  iUnion₂_subset fun b _ => blk_subset_box hl (boxSite_mem b)

lemma blockU_disjoint {l : ℝ} (hl : 0 < l) {K : ℕ} {S S' : Finset (Fin d → Fin K)} (h : Disjoint S S') :
    Disjoint (blockU l S) (blockU l S') := by
  rw [blockU, blockU, Set.disjoint_iUnion₂_left]
  intro b hb
  rw [Set.disjoint_iUnion₂_right]
  intro b' hb'
  exact blk_disjoint hl fun e => Finset.disjoint_left.1 h hb (boxSite_injective e ▸ hb')

open Classical in
lemma blockU_union (l : ℝ) {K : ℕ} (S S' : Finset (Fin d → Fin K)) :
    blockU l (S ∪ S') = blockU l S ∪ blockU l S' := by
  simp only [blockU, Finset.set_biUnion_union]

/-- The entropy of the blocks in `S` is a submodular function of `S`. -/
lemma entR_blockU_submod {ν : Measure (Conf d)} [IsProbabilityMeasure ν] {l : ℝ} (hl : 0 < l) {K : ℕ}
    (hfin : ∀ S : Finset (Fin d → Fin K), relEnt ν (blockU l S) ≠ ∞) (S S' : Finset (Fin d → Fin K))
    (a : Fin d → Fin K) (h : S ⊆ S') (ha : a ∉ S') :
    entR ν (blockU l (insert a S')) - entR ν (blockU l S') ≤ entR ν (blockU l (insert a S)) - entR ν (blockU l S) := by
  classical
  have e1 : blockU l S' = blockU l (S' \ S) ∪ blockU l S := by
    rw [← blockU_union, Finset.sdiff_union_of_subset h]
  have e2 : ∀ S : Finset (Fin d → Fin K), blockU l (insert a S) = blockU l S ∪ blockU l {a} := by
    intro S; rw [← blockU_union, Finset.insert_eq, Finset.union_comm]
  have hv := fun S : Finset (Fin d → Fin K) => (bdd_blockU hl.le S).volume_ne_top
  have hm := fun S : Finset (Fin d → Fin K) => measurableSet_blockU l S
  rw [e2, e2, e1]
  refine entR_submod (hm _) (hm _) (hm _) (hv _) (hv _) (hv _) (blockU_disjoint hl Finset.sdiff_disjoint)
    (blockU_disjoint hl ?_) (blockU_disjoint hl ?_) ?_
  · rw [Finset.disjoint_singleton_right]; exact fun h1 => ha (Finset.sdiff_subset h1)
  · rw [Finset.disjoint_singleton_right]; exact fun h1 => ha (h h1)
  · rw [← e1, ← e2]; exact hfin _

/-! ## Conditional states -/

/-- The relative entropy of a conditional law is finite. -/
lemma relEnt_cond_ne_top {ω : Measure (Conf d)} [IsProbabilityMeasure ω] {E : Set (Conf d)} (hE : MeasurableSet E)
    (h0 : ω E ≠ 0) {V : Set (Pt d)} (hV : volume V ≠ ∞) (hVm : MeasurableSet V) (hfin : relEnt ω V ≠ ∞) :
    relEnt (ProbabilityTheory.cond ω E) V ≠ ∞ := by
  haveI := isProbabilityMeasure_poi hV
  haveI := cond_isProbabilityMeasure h0
  haveI := isProb_map (μ := ω) (measurable_restrict hVm)
  haveI := isProb_map (μ := ProbabilityTheory.cond ω E) (measurable_restrict hVm)
  have hp : 0 < (ω E).toReal := ENNReal.toReal_pos h0 (measure_ne_top _ _)
  refine (klDiv_component hp ?_ hfin).1
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.smul_apply, Measure.map_apply (measurable_restrict hVm) hs, Measure.map_apply (measurable_restrict hVm) hs,
    ProbabilityTheory.cond_apply hE, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]
  exact measure_mono inter_subset_right

/-- The relative entropy of a state in a bounded cube is finite. -/
lemma relEnt_box_ne_top {ω : Measure (Conf d)} (hfin : relDens ω ≠ ∞) {L : ℝ} (hL : 0 < L) :
    relEnt ω (box d L) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top) (relEnt_box_le hL)

lemma relEnt_ne_top_of_subset {ω : Measure (Conf d)} [IsProbabilityMeasure ω] (hfin : relDens ω ≠ ∞) {V : Set (Pt d)}
    (hVm : MeasurableSet V) {L : ℝ} (hL : 0 ≤ L) (h : V ⊆ box d L) : relEnt ω V ≠ ∞ := by
  have h1 : V ⊆ box d (L + 1) := h.trans fun x hx k hk => ⟨(hx k hk).1, (hx k hk).2.trans (by linarith)⟩
  exact ne_top_of_le_ne_top (relEnt_box_ne_top hfin (by linarith : 0 < L + 1))
    (relEnt_mono hVm (measurableSet_box _) (bdd_box (by linarith)).volume_ne_top h1)

/-! ## Patterns -/

variable {ω : Measure (Conf d)} {Z : Conf d → Site d → Fin 3} {l : ℝ}

lemma measurableSet_patEvent (hZ : ∀ b, Measurable fun X => Z X b) {K : ℕ} (z : (Fin d → Fin K) → Fin 3) :
    MeasurableSet (patEvent Z z) := by
  have : patEvent Z z = ⋂ b, (fun X => Z X (boxSite b)) ⁻¹' {z b} := by ext X; simp [patEvent]
  rw [this]
  exact MeasurableSet.iInter fun b => hZ _ (measurableSet_singleton _)

lemma sum_patEvent [IsFiniteMeasure ω] (hZ : ∀ b, Measurable fun X => Z X b) {K : ℕ}
    (T : Finset ((Fin d → Fin K) → Fin 3)) :
    ∑ z ∈ T, ω.real (patEvent Z z) = ω.real {X | (fun b => Z X (boxSite b)) ∈ T} := by
  have e : ∀ z : (Fin d → Fin K) → Fin 3, patEvent Z z = (fun X b => Z X (boxSite b)) ⁻¹' {z} := by
    intro z; ext X; simp [patEvent, funext_iff]
  simp_rw [e]
  rw [sum_measureReal_preimage_singleton T fun z _ => by rw [← e]; exact measurableSet_patEvent hZ z]
  rfl

lemma real_block (hω : IsState ω) (hZ : Partition l Z) (b : Site d) (i : Fin 3) :
    ω.real {X | Z X b = i} = ω.real {X | Z X 0 = i} := by
  have e : {X | Z X b = i} = Conf.shift (-(corner l b)) ⁻¹' {X | Z X 0 = i} := by
    ext X; simp [hZ.shift]
  have hm : MeasurableSet {X | Z X 0 = i} := hZ.meas 0 (measurableSet_singleton i)
  rw [e, measureReal_def, measureReal_def, ← Measure.map_apply (measurable_shift _) hm, hω.invariant]

/-- The probability that a block does not have the value `i`, as a sum over patterns. -/
lemma sum_pat_ne (hω : IsState ω) (hZ : Partition l Z) {K : ℕ} (b : Fin d → Fin K) (i : Fin 3) :
    ∑ z : (Fin d → Fin K) → Fin 3 with z b ≠ i, ω.real (patEvent Z z) = 1 - ω.real {X | Z X 0 = i} := by
  haveI := hω.prob
  have hm : MeasurableSet {X | Z X (boxSite b) = i} := hZ.meas _ (measurableSet_singleton i)
  rw [sum_patEvent hZ.meas, ← real_block hω hZ (boxSite b) i, ← probReal_compl_eq_one_sub hm]
  congr 1; ext X; simp

/-- The probability of a vector of patterns of independent copies. -/
noncomputable def wt (ω : Measure (Conf d)) (Z : Conf d → Site d → Fin 3) {m K : ℕ}
    (zz : Fin m → (Fin d → Fin K) → Fin 3) : ℝ := ∏ k, ω.real (patEvent Z (zz k))

lemma wt_nonneg {m K : ℕ} (zz : Fin m → (Fin d → Fin K) → Fin 3) : 0 ≤ wt ω Z zz :=
  Finset.prod_nonneg fun _ _ => measureReal_nonneg

/-- The blocks of the copy `j`: the value is `i`, and it is not `i` in the earlier copies. -/
def ownS (i : Fin 3) {m K : ℕ} (zz : Fin m → (Fin d → Fin K) → Fin 3) (j : Fin m) : Finset (Fin d → Fin K) :=
  Finset.univ.filter fun b => zz j b = i ∧ ∀ k < j, zz k b ≠ i

lemma sum_wt (hω : IsState ω) (hZ : Partition l Z) (i : Fin 3) {m K : ℕ} (j : Fin m)
    (z : (Fin d → Fin K) → Fin 3) (b : Fin d → Fin K) :
    ∑ zz : Fin m → (Fin d → Fin K) → Fin 3 with zz j = z ∧ ∀ k < j, zz k b ≠ i, wt ω Z zz
      = ω.real (patEvent Z z) * (1 - ω.real {X | Z X 0 = i}) ^ (j : ℕ) := by
  classical
  haveI := hω.prob
  set θ := ω.real {X | Z X 0 = i} with hθ
  let t : Fin m → Finset ((Fin d → Fin K) → Fin 3) := fun k =>
    if k = j then {z} else if k < j then Finset.univ.filter (fun z' => z' b ≠ i) else Finset.univ
  have e : (Finset.univ.filter fun zz : Fin m → (Fin d → Fin K) → Fin 3 => zz j = z ∧ ∀ k < j, zz k b ≠ i)
      = Fintype.piFinset t := by
    ext zz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, t]
    constructor
    · rintro ⟨h1, h2⟩ k
      split_ifs with h3 h4
      · rw [h3, h1]; exact Finset.mem_singleton_self _
      · simpa using h2 k h4
      · exact Finset.mem_univ _
    · intro h
      refine ⟨by simpa using h j, fun k hk => ?_⟩
      have := h k
      rw [if_neg hk.ne, if_pos hk] at this
      simpa using this
  rw [e]
  unfold wt
  rw [← Finset.prod_univ_sum t fun _ z => ω.real (patEvent Z z)]
  have h1 : ∀ k, ∑ z' ∈ t k, ω.real (patEvent Z z') =
      (if k = j then ω.real (patEvent Z z) else 1) * (if k < j then 1 - θ else 1) := by
    intro k
    simp only [t]
    split_ifs with h3 h4 h4
    · exact absurd (h3 ▸ h4) (lt_irrefl _)
    · simp
    · rw [one_mul]; exact sum_pat_ne hω hZ b i
    · rw [sum_patEvent hZ.meas]; simp
  simp_rw [h1]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _)]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1
  rw [← Fin.card_Iio j]
  congr 1; ext k; simp

lemma blks_eq (l : ℝ) {K : ℕ} (z : (Fin d → Fin K) → Fin 3) (i : Fin 3) :
    blks l z i = blockU l (Finset.univ.filter fun b => z b = i) := by
  ext x; simp [blks, blockU]

/-- The entropies of the blocks that the earlier copies leave free, summed over all vectors of patterns. -/
theorem shearer_domEnt (hω : IsState ω) (hfin : relDens ω ≠ ∞) (hl : 0 < l) (hZ : Partition l Z) (i : Fin 3)
    (m K : ℕ) :
    (∑ j ∈ Finset.range m, (1 - ω.real {X | Z X 0 = i}) ^ j) * domEnt ω l Z i K ≤
      ∑ zz : Fin m → (Fin d → Fin K) → Fin 3, wt ω Z zz *
        ∑ j, entR (ProbabilityTheory.cond ω (patEvent Z (zz j))) (blockU l (ownS i zz j)) := by
  classical
  haveI := hω.prob
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [domEnt, Finset.mul_sum, ← Finset.sum_fiberwise Finset.univ (fun zz : Fin m → (Fin d → Fin K) → Fin 3 => zz j)]
  refine Finset.sum_le_sum fun z _ => ?_
  have h1 : ∑ zz : Fin m → (Fin d → Fin K) → Fin 3 with zz j = z, wt ω Z zz *
        entR (ProbabilityTheory.cond ω (patEvent Z (zz j))) (blockU l (ownS i zz j))
      = ∑ zz : Fin m → (Fin d → Fin K) → Fin 3 with zz j = z, wt ω Z zz *
        entR (ProbabilityTheory.cond ω (patEvent Z z))
          (blockU l (ownS i zz j ∩ Finset.univ.filter fun b => z b = i)) := by
    refine Finset.sum_congr rfl fun zz hzz => ?_
    have hz : zz j = z := (Finset.mem_filter.1 hzz).2
    have e : ownS i zz j ∩ (Finset.univ.filter fun b => z b = i) = ownS i zz j := by
      refine Finset.inter_eq_left.2 fun b hb => ?_
      have := (Finset.mem_filter.1 hb).2.1
      rw [hz] at this
      simpa using this
    rw [e, hz]
  rw [h1, blks_eq]
  rcases eq_or_ne (ω (patEvent Z z)) 0 with h0 | h0
  · have h2 : ω.real (patEvent Z z) = 0 := by rw [measureReal_def, h0]; rfl
    rw [h2, zero_mul, mul_zero]
    refine (Finset.sum_eq_zero fun zz hzz => ?_).ge
    have hz : zz j = z := (Finset.mem_filter.1 hzz).2
    rw [wt, Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hz]; exact h2), zero_mul]
  haveI := cond_isProbabilityMeasure h0
  have hEm := measurableSet_patEvent hZ.meas z
  have hf : ∀ S : Finset (Fin d → Fin K), relEnt (ProbabilityTheory.cond ω (patEvent Z z)) (blockU l S) ≠ ∞ :=
    fun S => relEnt_cond_ne_top hEm h0 (bdd_blockU hl.le S).volume_ne_top (measurableSet_blockU l S)
      (relEnt_ne_top_of_subset hfin (measurableSet_blockU l S) (by positivity) (blockU_subset_box hl S))
  rw [← mul_assoc]
  refine shearer (f := fun S => entR (ProbabilityTheory.cond ω (patEvent Z z)) (blockU l S)) ?_
    (entR_blockU_submod hl hf) _ _ (fun _ _ => wt_nonneg _) (fun zz => ownS i zz j) _ _ ?_
  · simp [blockU, entR, relEnt_empty]
  · intro b hb
    have hb' : z b = i := by simpa using hb
    rw [mul_comm, ← sum_wt hω hZ i j z b, ← Finset.sum_filter, Finset.filter_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext zz
    simp only [ownS, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p1, _, p3⟩; exact ⟨p1, p3⟩
    · rintro ⟨p1, p3⟩; exact ⟨p1, by rw [p1, hb'], p3⟩

end VdW.Shearer
