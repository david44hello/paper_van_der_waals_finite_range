-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.DefsPacking

/-!
# Configurations of points in `ℝ^d`: measurability and the Poisson process
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace VdW

variable {d : ℕ}

/-- The union of two configurations. -/
def Conf.union (X Y : Conf d) : Conf d := ⟨X.pts ∪ Y.pts⟩

/-! ## Measurability -/

lemma measurableSet_hit {B : Set (Pt d)} (hB : MeasurableSet B) : MeasurableSet (hit B) :=
  MeasurableSpace.measurableSet_generateFrom ⟨B, hB, rfl⟩

lemma measurable_conf {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Conf d}
    (hf : ∀ B : Set (Pt d), MeasurableSet B → MeasurableSet {w | ((f w).pts ∩ B).Nonempty}) :
    Measurable f := by
  refine measurable_generateFrom ?_
  rintro A ⟨B, hB, rfl⟩
  exact hf B hB

lemma measurable_restrict {U : Set (Pt d)} (hU : MeasurableSet U) :
    Measurable fun X : Conf d => X.restrict U := by
  refine measurable_conf fun B hB => ?_
  have : {X : Conf d | ((X.restrict U).pts ∩ B).Nonempty} = hit (U ∩ B) := by
    ext X; simp [Conf.restrict, hit, Set.inter_assoc]
  rw [this]; exact measurableSet_hit (hU.inter hB)

lemma measurable_shift (v : Pt d) : Measurable (Conf.shift v) := by
  refine measurable_conf fun B hB => ?_
  have : {X : Conf d | ((X.shift v).pts ∩ B).Nonempty} = hit ((fun x => x + v) ⁻¹' B) := by
    ext X
    simp only [Conf.shift, hit, mem_setOf_eq, Set.Nonempty, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨x, hx, hB⟩; exact ⟨x - v, hx, by simpa using hB⟩
    · rintro ⟨x, hx, hB⟩; exact ⟨x + v, by simpa using hx, hB⟩
  rw [this]; exact measurableSet_hit (measurable_id.add_const v hB)

lemma measurable_union : Measurable fun p : Conf d × Conf d => p.1.union p.2 := by
  refine measurable_conf fun B hB => ?_
  have : {p : Conf d × Conf d | ((p.1.union p.2).pts ∩ B).Nonempty}
      = Prod.fst ⁻¹' hit B ∪ Prod.snd ⁻¹' hit B := by
    ext p; simp [Conf.union, hit, Set.union_inter_distrib_right, Set.union_nonempty]
  rw [this]
  exact (measurable_fst (measurableSet_hit hB)).union (measurable_snd (measurableSet_hit hB))

lemma measurable_ofTuple {n : ℕ} : Measurable (Conf.ofTuple : (Fin n → Pt d) → Conf d) := by
  refine measurable_conf fun B hB => ?_
  have : {x : Fin n → Pt d | ((Conf.ofTuple x).pts ∩ B).Nonempty} = ⋃ i, (fun x => x i) ⁻¹' B := by
    ext x
    simp only [Conf.ofTuple, Set.Nonempty, mem_setOf_eq, mem_inter_iff, mem_range, mem_iUnion,
      mem_preimage]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, h⟩; exact ⟨i, h⟩
    · rintro ⟨i, h⟩; exact ⟨_, ⟨i, rfl⟩, h⟩
  rw [this]
  exact MeasurableSet.iUnion fun i => measurable_pi_apply i hB

/-! ## Euclidean length -/

lemma eucl_eq_norm (x : Pt d) : eucl x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ := by
  simp [eucl, EuclideanSpace.norm_eq]

lemma continuous_eucl : Continuous (eucl : Pt d → ℝ) := by
  unfold eucl; fun_prop

lemma eucl_neg (x : Pt d) : eucl (-x) = eucl x := by simp [eucl]

lemma eucl_sub_comm (x y : Pt d) : eucl (x - y) = eucl (y - x) := by
  rw [← eucl_neg, neg_sub]

lemma eucl_nonneg (x : Pt d) : 0 ≤ eucl x := Real.sqrt_nonneg _

lemma norm_le_eucl (x : Pt d) : ‖x‖ ≤ eucl x := by
  refine (pi_norm_le_iff_of_nonneg (eucl_nonneg x)).2 fun i => ?_
  rw [Real.norm_eq_abs, eucl]
  refine Real.abs_le_sqrt ?_
  exact Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma eucl_le (x : Pt d) : eucl x ≤ d * ‖x‖ := by
  rw [eucl]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc ∑ i, x i ^ 2 ≤ ∑ _i : Fin d, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x i) 2
    _ = d * ‖x‖ ^ 2 := by simp
    _ ≤ (d * ‖x‖) ^ 2 := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rcases Nat.eq_zero_or_pos d with h | h
        · simp [h]
        · have : (1:ℝ) ≤ d := by exact_mod_cast h
          nlinarith

lemma measurableSet_HC : MeasurableSet {X : Conf d | HC X} := by
  -- the complement is a countable union of events `hit B ∩ hit C`
  let O : Set (Pt d × Pt d) := {p | p.1 ≠ p.2} ∩ {p | eucl (p.1 - p.2) < 1}
  have hO : IsOpen O := by
    have h1 : IsOpen {p : Pt d × Pt d | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
    have h2 : IsOpen {p : Pt d × Pt d | eucl (p.1 - p.2) < 1} :=
      isOpen_lt (continuous_eucl.comp (continuous_fst.sub continuous_snd)) continuous_const
    exact h1.inter h2
  let b := TopologicalSpace.countableBasis (Pt d)
  have hb := TopologicalSpace.isBasis_countableBasis (Pt d)
  have hbc : b.Countable := TopologicalSpace.countable_countableBasis (Pt d)
  let I : Set (Set (Pt d) × Set (Pt d)) := {q | q ∈ b ×ˢ b ∧ q.1 ×ˢ q.2 ⊆ O}
  have hI : I.Countable := (hbc.prod hbc).mono fun q hq => hq.1
  have key : {X : Conf d | HC X}ᶜ = ⋃ q ∈ I, hit q.1 ∩ hit q.2 := by
    ext X
    simp only [mem_compl_iff, mem_setOf_eq, HC, Set.Pairwise, not_forall, mem_iUnion, mem_inter_iff,
      exists_prop, not_le]
    constructor
    · rintro ⟨x, hx, y, hy, hne, hlt⟩
      have hmem : (x, y) ∈ O := ⟨hne, hlt⟩
      obtain ⟨V, hV, W, hW, hsub⟩ : ∃ V ∈ b, ∃ W ∈ b, (x ∈ V ∧ y ∈ W) ∧ V ×ˢ W ⊆ O := by
        obtain ⟨s, ⟨V, hV, W, hW, rfl⟩, hxs, hs⟩ := (hb.prod hb).exists_subset_of_mem_open hmem hO
        exact ⟨V, hV, W, hW, ⟨hxs.1, hxs.2⟩, hs⟩
      exact ⟨(V, W), ⟨⟨hV, hW⟩, hsub.2⟩, ⟨x, hx, hsub.1.1⟩, ⟨y, hy, hsub.1.2⟩⟩
    · rintro ⟨q, ⟨_, hq⟩, ⟨x, hx, hxq⟩, ⟨y, hy, hyq⟩⟩
      have := hq (⟨hxq, hyq⟩ : (x, y) ∈ q.1 ×ˢ q.2)
      exact ⟨x, hx, y, hy, this.1, this.2⟩
  have : MeasurableSet ({X : Conf d | HC X}ᶜ) := by
    rw [key]
    refine MeasurableSet.biUnion hI fun q hq => ?_
    exact (measurableSet_hit (hb.isOpen hq.1.1).measurableSet).inter
      (measurableSet_hit (hb.isOpen hq.1.2).measurableSet)
  simpa using this.compl

/-! ## Void events determine a finite measure -/

/-- A finite measure on configurations is determined by its values on the events "no point in `B`". -/
theorem ext_of_void {μ ν : Measure (Conf d)} [IsFiniteMeasure μ]
    (h : ∀ B : Set (Pt d), MeasurableSet B → μ (hit B)ᶜ = ν (hit B)ᶜ) : μ = ν := by
  have huniv : (hit (∅ : Set (Pt d)))ᶜ = univ := by ext X; simp [hit]
  refine ext_of_generate_finite {A | ∃ B : Set (Pt d), MeasurableSet B ∧ A = (hit B)ᶜ} ?_ ?_ ?_ ?_
  · refine le_antisymm (MeasurableSpace.generateFrom_le ?_) (MeasurableSpace.generateFrom_le ?_)
    · rintro A ⟨B, hB, rfl⟩
      rw [← compl_compl (hit B)]
      refine MeasurableSet.compl (MeasurableSpace.measurableSet_generateFrom ?_)
      exact ⟨B, hB, rfl⟩
    · rintro A ⟨B, hB, rfl⟩
      exact (measurableSet_hit hB).compl
  · intro A hA A' hA' _
    obtain ⟨B, hB, rfl⟩ := hA
    obtain ⟨B', hB', rfl⟩ := hA'
    refine ⟨B ∪ B', hB.union hB', ?_⟩
    ext X
    simp [hit, Set.inter_union_distrib_left, Set.union_nonempty, not_or]
  · rintro A ⟨B, hB, rfl⟩
    exact h B hB
  · rw [← huniv]; exact h ∅ MeasurableSet.empty

/-! ## The Lebesgue--Poisson measure -/

lemma lam_apply_void {U B : Set (Pt d)} (hU : volume U ≠ ∞) (hB : MeasurableSet B) :
    lam U (hit B)ᶜ = ENNReal.ofReal (Real.exp (volume (U \ B)).toReal) := by
  have hfin : volume (U \ B) ≠ ∞ := measure_ne_top_of_subset diff_subset hU
  have hterm : ∀ n : ℕ, (((n.factorial : ℝ≥0∞)⁻¹) •
      (Measure.pi fun _ : Fin n => (volume : Measure (Pt d)).restrict U).map Conf.ofTuple) (hit B)ᶜ
      = ENNReal.ofReal ((volume (U \ B)).toReal ^ n / n.factorial) := by
    intro n
    have hpre : (Conf.ofTuple : (Fin n → Pt d) → Conf d) ⁻¹' (hit B)ᶜ = Set.univ.pi fun _ => Bᶜ := by
      ext x
      simp only [mem_preimage, mem_compl_iff, hit, Conf.ofTuple, mem_setOf_eq, Set.Nonempty,
        mem_inter_iff, mem_range, not_exists, not_and, Set.mem_pi, mem_univ, forall_true_left]
      constructor
      · intro h i hi; exact h (x i) ⟨i, rfl⟩ hi
      · rintro h _ ⟨i, rfl⟩ hi; exact h i hi
    haveI : IsFiniteMeasure ((volume : Measure (Pt d)).restrict U) :=
      ⟨by simpa using hU.lt_top⟩
    rw [Measure.smul_apply, Measure.map_apply measurable_ofTuple (measurableSet_hit hB).compl, hpre,
      Measure.pi_pi]
    simp only [Measure.restrict_apply hB.compl, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    rw [show Bᶜ ∩ U = U \ B by rw [Set.inter_comm]; rfl]
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hfin, ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul]
  rw [lam, Measure.sum_apply _ (measurableSet_hit hB).compl]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
    (Real.summable_pow_div_factorial _)]
  congr 1
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

lemma lam_univ {U : Set (Pt d)} (hU : volume U ≠ ∞) :
    lam U univ = ENNReal.ofReal (Real.exp (volume U).toReal) := by
  have := lam_apply_void hU (B := ∅) MeasurableSet.empty
  have huniv : (hit (∅ : Set (Pt d)))ᶜ = univ := by ext X; simp [hit]
  rwa [huniv, diff_empty] at this

lemma isFiniteMeasure_lam {U : Set (Pt d)} (hU : volume U ≠ ∞) : IsFiniteMeasure (lam U) :=
  by
  constructor
  rw [lam_univ hU]; exact ENNReal.ofReal_lt_top

lemma isProbabilityMeasure_poi {U : Set (Pt d)} (hU : volume U ≠ ∞) :
    IsProbabilityMeasure (poi U) :=
  by
  constructor
  rw [poi, Measure.smul_apply, lam_univ hU, smul_eq_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add]
  simp

lemma poi_apply_void {U B : Set (Pt d)} (hU : volume U ≠ ∞) (hUm : MeasurableSet U)
    (hB : MeasurableSet B) :
    poi U (hit B)ᶜ = ENNReal.ofReal (Real.exp (-(volume (U ∩ B)).toReal)) := by
  rw [poi, Measure.smul_apply, lam_apply_void hU hB, smul_eq_mul,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  have h1 : volume (U ∩ B) ≠ ∞ := measure_ne_top_of_subset inter_subset_left hU
  have h2 : volume (U \ B) ≠ ∞ := measure_ne_top_of_subset diff_subset hU
  have := measure_inter_add_diff (μ := (volume : Measure (Pt d))) U hB
  rw [← this, ENNReal.toReal_add h1 h2]; ring

/-- Independent Poisson processes in disjoint regions form a Poisson process in the union. -/
theorem poi_union {U V : Set (Pt d)} (hU : volume U ≠ ∞) (hV : volume V ≠ ∞) (hUm : MeasurableSet U)
    (hVm : MeasurableSet V) (hd : Disjoint U V) :
    ((poi U).prod (poi V)).map (fun p => p.1.union p.2) = poi (U ∪ V) := by
  haveI := isProbabilityMeasure_poi hU
  haveI := isProbabilityMeasure_poi hV
  haveI : IsProbabilityMeasure (((poi U).prod (poi V)).map (fun p => p.1.union p.2)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_union.aemeasurable).2 inferInstance
  refine ext_of_void fun B hB => ?_
  have hUV : volume (U ∪ V) ≠ ∞ := measure_union_ne_top hU hV
  rw [Measure.map_apply measurable_union (measurableSet_hit hB).compl]
  have : (fun p : Conf d × Conf d => p.1.union p.2) ⁻¹' (hit B)ᶜ = (hit B)ᶜ ×ˢ (hit B)ᶜ := by
    ext p; simp [hit, Conf.union, Set.union_inter_distrib_right, Set.union_nonempty, not_or]
  rw [this, Measure.prod_prod, poi_apply_void hU hUm hB, poi_apply_void hV hVm hB,
    poi_apply_void hUV (hUm.union hVm) hB, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  have h1 : volume (U ∩ B) ≠ ∞ := measure_ne_top_of_subset inter_subset_left hU
  have h2 : volume (V ∩ B) ≠ ∞ := measure_ne_top_of_subset inter_subset_left hV
  rw [Set.union_inter_distrib_right,
    measure_union (hd.mono inter_subset_left inter_subset_left) (hVm.inter hB), ENNReal.toReal_add h1 h2]
  ring

/-- The restriction of a Poisson process to a smaller region. -/
theorem poi_restrict {U V : Set (Pt d)} (hV : volume V ≠ ∞) (hUm : MeasurableSet U)
    (hVm : MeasurableSet V) (hUV : U ⊆ V) :
    (poi V).map (fun X => X.restrict U) = poi U := by
  haveI := isProbabilityMeasure_poi hV
  have hU : volume U ≠ ∞ := measure_ne_top_of_subset hUV hV
  haveI : IsProbabilityMeasure ((poi V).map (fun X => X.restrict U)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_restrict hUm).aemeasurable).2 inferInstance
  refine ext_of_void fun B hB => ?_
  rw [Measure.map_apply (measurable_restrict hUm) (measurableSet_hit hB).compl]
  have : (fun X : Conf d => X.restrict U) ⁻¹' (hit B)ᶜ = (hit (U ∩ B))ᶜ := by
    ext X; simp [hit, Conf.restrict, Set.inter_assoc]
  rw [this, poi_apply_void hV hVm (hUm.inter hB), poi_apply_void hU hUm hB]
  congr 4
  rw [← Set.inter_assoc, Set.inter_eq_right.2 hUV]

/-- Translations of a Poisson process. -/
theorem poi_shift {U : Set (Pt d)} (hU : volume U ≠ ∞) (hUm : MeasurableSet U) (v : Pt d) :
    (poi U).map (Conf.shift v) = poi ((fun x => x - v) ⁻¹' U) := by
  have hpre : volume ((fun x : Pt d => x - v) ⁻¹' U) = volume U := by
    simpa only [sub_eq_add_neg] using measure_preimage_add_right (volume : Measure (Pt d)) (-v) U
  have hU' : volume ((fun x : Pt d => x - v) ⁻¹' U) ≠ ∞ := by rwa [hpre]
  have hUm' : MeasurableSet ((fun x : Pt d => x - v) ⁻¹' U) := measurable_id.sub_const v hUm
  haveI := isProbabilityMeasure_poi hU
  haveI : IsProbabilityMeasure ((poi U).map (Conf.shift v)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_shift v).aemeasurable).2 inferInstance
  refine ext_of_void fun B hB => ?_
  rw [Measure.map_apply (measurable_shift v) (measurableSet_hit hB).compl]
  have hB' : MeasurableSet ((fun x : Pt d => x + v) ⁻¹' B) := measurable_id.add_const v hB
  have : Conf.shift v ⁻¹' (hit B)ᶜ = (hit ((fun x : Pt d => x + v) ⁻¹' B))ᶜ := by
    ext X
    simp only [mem_preimage, mem_compl_iff, hit, Conf.shift, mem_setOf_eq, not_iff_not, Set.Nonempty,
      mem_inter_iff]
    constructor
    · rintro ⟨x, hx, hB⟩; exact ⟨x - v, hx, by simpa using hB⟩
    · rintro ⟨x, hx, hB⟩; exact ⟨x + v, by simpa using hx, hB⟩
  rw [this, poi_apply_void hU hUm hB', poi_apply_void hU' hUm' hB]
  congr 4
  have : U ∩ (fun x : Pt d => x + v) ⁻¹' B
      = (fun x : Pt d => x + v) ⁻¹' ((fun x : Pt d => x - v) ⁻¹' U ∩ B) := by
    ext x; simp
  rw [this, measure_preimage_add_right]

end VdW
