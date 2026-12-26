-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.Heart

/-!
# Proofs of the splitting inequality and of the block entropy inequality

* `splitEntropy`: the statement `SplitEntropy`.
* `blockEntropy`: the statement `BlockEntropy`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InformationTheory
open scoped ENNReal NNReal

namespace VdW

variable {d : ℕ}

/-! ## Relative entropy of a state and of its conditional laws -/

/-- The relative entropy of a state in a bounded region is finite if its relative entropy per volume is finite. -/
lemma relEnt_ne_top {ω : Measure (Conf d)} (hω : IsState ω) (h : relDens ω ≠ ∞) {U : Set (Pt d)}
    (hUm : MeasurableSet U) {L : ℝ} (hL : 0 < L) (hU : U ⊆ box d L) : relEnt ω U ≠ ∞ := by
  haveI := hω.prob
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top h ENNReal.ofReal_ne_top)
    ((relEnt_mono hUm (measurableSet_box L) (bdd_box hL.le).volume_ne_top hU).trans (relEnt_box_le hL))

/-- The relative entropy in the empty region is zero. -/
lemma relEnt_empty {ω : Measure (Conf d)} (hω : IsState ω) (h : relDens ω ≠ ∞) :
    relEnt ω (∅ : Set (Pt d)) = 0 := by
  haveI := hω.prob
  have h1 := relEnt_superadd (ω := ω) (A := ∅) (C := ∅) MeasurableSet.empty MeasurableSet.empty
    (by simp) (by simp) (disjoint_empty _)
  rw [union_empty] at h1
  have h2 : relEnt ω (∅ : Set (Pt d)) ≠ ∞ :=
    relEnt_ne_top hω h MeasurableSet.empty one_pos (empty_subset _)
  have h3 := ENNReal.toReal_mono h2 h1
  rw [ENNReal.toReal_add h2 h2] at h3
  have h4 : 0 ≤ (relEnt ω (∅ : Set (Pt d))).toReal := ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).1 (by linarith)).resolve_right h2

/-- The relative entropy is superadditive for finitely many disjoint regions. -/
lemma sum_relEnt_le_prob {ω : Measure (Conf d)} [IsProbabilityMeasure ω] {ι : Type*} (F : Finset ι)
    (U : ι → Set (Pt d)) (hU : ∀ i ∈ F, Bdd (U i) ∧ MeasurableSet (U i))
    (hd : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (U i) (U j)) :
    ∑ i ∈ F, relEnt ω (U i) ≤ relEnt ω (⋃ i ∈ F, U i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert i F hi ih =>
    rw [Finset.sum_insert hi, Finset.set_biUnion_insert]
    have hF : ∀ j ∈ F, Bdd (U j) ∧ MeasurableSet (U j) := fun j hj => hU j (Finset.mem_insert_of_mem hj)
    have hB : Bdd (⋃ j ∈ F, U j) := Bdd.biUnion F fun j hj => (hF j hj).1
    have hBm : MeasurableSet (⋃ j ∈ F, U j) := Finset.measurableSet_biUnion F fun j hj => (hF j hj).2
    have h1 := hU i (Finset.mem_insert_self _ _)
    refine le_trans (add_le_add le_rfl (ih hF fun j hj k hk =>
      hd j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))) ?_
    refine relEnt_superadd h1.2 hBm h1.1.volume_ne_top hB.volume_ne_top ?_
    rw [Set.disjoint_iUnion₂_right]
    exact fun j hj => hd i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
      (fun h => hi (h ▸ hj))

/-- The same inequality for real numbers. -/
lemma sum_toReal_relEnt_le {ω : Measure (Conf d)} [IsProbabilityMeasure ω] {ι : Type*} (F : Finset ι)
    (U : ι → Set (Pt d)) (hU : ∀ i ∈ F, Bdd (U i) ∧ MeasurableSet (U i))
    (hd : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (U i) (U j)) (h : relEnt ω (⋃ i ∈ F, U i) ≠ ∞) :
    ∑ i ∈ F, (relEnt ω (U i)).toReal ≤ (relEnt ω (⋃ i ∈ F, U i)).toReal := by
  have h1 := sum_relEnt_le_prob (ω := ω) F U hU hd
  have h2 := ne_top_of_le_ne_top h h1
  rw [← ENNReal.toReal_sum fun i hi => ne_top_of_le_ne_top h2
    (Finset.single_le_sum (f := fun i => relEnt ω (U i)) (fun _ _ => bot_le) hi)]
  exact ENNReal.toReal_mono h h1

/-- The integral over the conditional law, times the probability of the event, is the integral over the event. -/
lemma real_mul_integral_cond {ω : Measure (Conf d)} [IsFiniteMeasure ω] (A : Set (Conf d)) (f : Conf d → ℝ) :
    ω.real A * ∫ X, f X ∂(ProbabilityTheory.cond ω A) = ∫ X in A, f X ∂ω := by
  rcases eq_or_ne (ω A) 0 with h | h
  · rw [setIntegral_measure_zero _ h, measureReal_def, h]; simp
  · rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, measureReal_def,
      ← mul_assoc, mul_inv_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨h, measure_ne_top _ _⟩), one_mul]

/-- The relative entropy of the conditional law, given an event with positive probability. -/
lemma relEnt_cond {ω : Measure (Conf d)} [IsProbabilityMeasure ω] {A : Set (Conf d)} (hp : 0 < ω.real A)
    {U : Set (Pt d)} (hUm : MeasurableSet U) (hU : volume U ≠ ∞) (h : relEnt ω U ≠ ∞) :
    relEnt (ProbabilityTheory.cond ω A) U ≠ ∞ ∧
    ω.real A * (relEnt (ProbabilityTheory.cond ω A) U).toReal ≤ Real.negMulLog (ω.real A) +
      ∫ X in A, llr (ω.map fun X => X.restrict U) (poi U) (X.restrict U) ∂ω := by
  have h0 : ω A ≠ 0 := fun h0 => by rw [measureReal_def, h0] at hp; simp at hp
  haveI := ProbabilityTheory.cond_isProbabilityMeasure (μ := ω) h0
  haveI := isProbabilityMeasure_poi hU
  haveI := isProb_map (μ := ω) (measurable_restrict hUm)
  haveI := isProb_map (μ := ProbabilityTheory.cond ω A) (measurable_restrict hUm)
  have hle : ENNReal.ofReal (ω.real A) • ((ProbabilityTheory.cond ω A).map fun X => X.restrict U)
      ≤ ω.map fun X => X.restrict U := by
    rw [ofReal_measureReal, ← Measure.map_smul _ (measurable_restrict hUm).aemeasurable, ProbabilityTheory.cond, smul_smul,
      ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_smul]
    exact Measure.map_mono Measure.restrict_le_self (measurable_restrict hUm)
  obtain ⟨h1, h2⟩ := klDiv_component hp hle h
  refine ⟨h1, ?_⟩
  rw [integral_map (measurable_restrict hUm).aemeasurable (measurable_llr _ _).aestronglyMeasurable] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hp.le
  rw [mul_add, real_mul_integral_cond] at h3
  rw [Real.negMulLog]
  refine h3.trans (le_of_eq ?_)
  ring

/-! ## Blocks and patterns -/

lemma boxSite_injective_split {K : ℕ} : Function.Injective (boxSite : (Fin d → Fin K) → Site d) := by
  intro b b' h
  funext i
  have := congrFun h i
  simp only [boxSite] at this
  exact Fin.ext (by exact_mod_cast this)

lemma boxSite_mem_split {K : ℕ} (b : Fin d → Fin K) : boxSite b ∈ latBox d K := by
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ⟨by simp [boxSite], ?_⟩
  simp only [boxSite]
  exact_mod_cast (b i).2

/-- Blocks are bounded and measurable. -/
lemma blk_props {l : ℝ} (hl : 0 < l) (b : Site d) : Bdd (blk l b) ∧ MeasurableSet (blk l b) :=
  ⟨bdd_cube _ hl.le, measurableSet_cube _ _⟩

/-- Different blocks are disjoint. -/
lemma blk_disjoint {l : ℝ} (hl : 0 < l) {b b' : Site d} (h : b ≠ b') : Disjoint (blk l b) (blk l b') := by
  rw [Set.disjoint_left]
  intro x hx hy
  have := corner_gap hl h hx hy
  simp at this

lemma blk_subset {l : ℝ} (hl : 0 < l) {K : ℕ} (b : Fin d → Fin K) : blk l (boxSite b) ⊆ box d (K * l) :=
  cube_corner_subset hl le_rfl (boxSite_mem_split b)

lemma volume_blk {l : ℝ} (hl : 0 < l) (b : Site d) : (volume (blk l b)).toReal = l ^ d := by
  rw [blk, volume_cube _ hl.le, ENNReal.toReal_ofReal (by positivity)]

/-- The region with the value `i` is a finite union of blocks. -/
lemma blks_eq (l : ℝ) {K : ℕ} (z : (Fin d → Fin K) → Fin 3) (i : Fin 3) :
    blks l z i = ⋃ b ∈ Finset.univ.filter fun b => z b = i, blk l (boxSite b) := by
  ext x; simp [blks]

/-- The region with the value `i` is bounded and measurable. -/
lemma blks_props {l : ℝ} (hl : 0 < l) {K : ℕ} (z : (Fin d → Fin K) → Fin 3) (i : Fin 3) :
    Bdd (blks l z i) ∧ MeasurableSet (blks l z i) := by
  rw [blks_eq]
  exact ⟨Bdd.biUnion _ fun b _ => (blk_props hl _).1, Finset.measurableSet_biUnion _ fun b _ => (blk_props hl _).2⟩

/-- The regions with different values are disjoint. -/
lemma blks_disjoint {l : ℝ} (hl : 0 < l) {K : ℕ} (z : (Fin d → Fin K) → Fin 3) {i j : Fin 3} (h : i ≠ j) :
    Disjoint (blks l z i) (blks l z j) := by
  rw [Set.disjoint_left]
  rintro x ⟨b, hb, hx⟩ ⟨b', hb', hx'⟩
  have : b ≠ b' := fun hh => h (by rw [← hb, ← hb', hh])
  exact Set.disjoint_left.1 (blk_disjoint hl (boxSite_injective_split.ne this)) hx hx'

lemma blks_subset {l : ℝ} (hl : 0 < l) {K : ℕ} (z : (Fin d → Fin K) → Fin 3) (i : Fin 3) :
    blks l z i ⊆ box d (K * l) := by
  rintro x ⟨b, _, hx⟩; exact blk_subset hl b hx

/-- The volume of the region with the value `i` is the sum of the volumes of its blocks. -/
lemma volume_blks {l : ℝ} (hl : 0 < l) {K : ℕ} (z : (Fin d → Fin K) → Fin 3) (i : Fin 3) :
    (volume (blks l z i)).toReal = ∑ b ∈ Finset.univ.filter fun b => z b = i, (volume (blk l (boxSite b))).toReal := by
  have h := measureReal_biUnion_finset (μ := (volume : Measure (Pt d)))
    (s := Finset.univ.filter fun b => z b = i) (f := fun b => blk l (boxSite b))
    (fun b _ b' _ hne => blk_disjoint hl (boxSite_injective_split.ne hne)) (fun b _ => (blk_props hl _).2)
    (fun b _ => (blk_props hl _).1.volume_ne_top)
  rw [← blks_eq] at h
  exact h

/-- The volumes of the three regions add up to `K^d l^d`. -/
lemma sum_volume_blks {l : ℝ} (hl : 0 < l) {K : ℕ} (z : (Fin d → Fin K) → Fin 3) :
    ∑ i, (volume (blks l z i)).toReal = (K : ℝ) ^ d * l ^ d := by
  simp_rw [volume_blks hl, volume_blk hl]
  rw [Finset.sum_fiberwise (s := Finset.univ) (g := z) (f := fun _ => l ^ d)]
  simp

lemma patEvent_eq (Z : Conf d → Site d → Fin 3) {K : ℕ} (z : (Fin d → Fin K) → Fin 3) :
    patEvent Z z = ⋂ b, (fun X => Z X (boxSite b)) ⁻¹' {z b} := by
  ext X; simp [patEvent]

lemma measurableSet_patEvent {Z : Conf d → Site d → Fin 3} (hZ : ∀ b, Measurable fun X => Z X b) {K : ℕ}
    (z : (Fin d → Fin K) → Fin 3) : MeasurableSet (patEvent Z z) := by
  rw [patEvent_eq]
  exact MeasurableSet.iInter fun b => hZ _ (measurableSet_singleton _)

/-- An integral is the sum over the patterns. -/
lemma sum_setIntegral_patEvent {ω : Measure (Conf d)} {Z : Conf d → Site d → Fin 3}
    (hZ : ∀ b, Measurable fun X => Z X b) (K : ℕ) {f : Conf d → ℝ} (hf : Integrable f ω) :
    ∑ z : (Fin d → Fin K) → Fin 3, ∫ X in patEvent Z z, f X ∂ω = ∫ X, f X ∂ω := by
  rw [← integral_iUnion_fintype (measurableSet_patEvent hZ) ?_ fun _ => hf.integrableOn]
  · have : ⋃ z : (Fin d → Fin K) → Fin 3, patEvent Z z = univ := by
      ext X; simp only [mem_iUnion, mem_univ, iff_true]; exact ⟨fun b => Z X (boxSite b), fun _ => rfl⟩
    rw [this, setIntegral_univ]
  · intro z z' hne
    rw [Function.onFun, Set.disjoint_left]
    intro X hX hX'
    exact hne (funext fun b => (hX b).symm.trans (hX' b))

/-- The probabilities of the patterns add up to one. -/
lemma sum_real_patEvent {ω : Measure (Conf d)} [IsProbabilityMeasure ω] {Z : Conf d → Site d → Fin 3}
    (hZ : ∀ b, Measurable fun X => Z X b) (K : ℕ) :
    ∑ z : (Fin d → Fin K) → Fin 3, ω.real (patEvent Z z) = 1 := by
  have := sum_setIntegral_patEvent (ω := ω) hZ K (integrable_const (1 : ℝ))
  simpa using this

/-! ## Splitting -/

/-- The entropy of a state is at most the entropy of the pattern plus the entropies of the three parts. -/
theorem splitEntropy (d : ℕ) : SplitEntropy d := by
  intro hd ω l Z K hω hfin hl hZ
  haveI := hω.prob
  set Λ : Set (Pt d) := ⋃ b ∈ (Finset.univ : Finset (Fin d → Fin K)), blk l (boxSite b) with hΛ
  have hΛb : Bdd Λ := Bdd.biUnion _ fun b _ => (blk_props hl _).1
  have hΛm : MeasurableSet Λ := Finset.measurableSet_biUnion _ fun b _ => (blk_props hl _).2
  have hΛs : Λ ⊆ box d (K * l) := iUnion₂_subset fun b _ => blk_subset hl b
  have hblks : ∀ z : (Fin d → Fin K) → Fin 3, ⋃ i ∈ (Finset.univ : Finset (Fin 3)), blks l z i = Λ := by
    intro z; ext x; simp [hΛ, blks]
  -- the relative entropy in the large cube
  have hΛe : relEnt ω Λ ≤ relDens ω * ENNReal.ofReal ((K : ℝ) ^ d * l ^ d) := by
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · have : Λ = ∅ := by
        rw [← subset_empty_iff]
        refine hΛs.trans ?_
        intro x hx
        have := hx ⟨0, hd⟩ (mem_univ _)
        simp [h0] at this
      rw [this, relEnt_empty hω hfin]; exact bot_le
    · have hKl : 0 < (K : ℝ) * l := by positivity
      rw [← mul_pow]
      exact (relEnt_mono hΛm (measurableSet_box _) (bdd_box hKl.le).volume_ne_top hΛs).trans (relEnt_box_le hKl)
  have hΛt : relEnt ω Λ ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top) hΛe
  have hΛr : (relEnt ω Λ).toReal ≤ (relDens ω).toReal * ((K : ℝ) ^ d * l ^ d) := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top) hΛe
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  haveI := isProbabilityMeasure_poi hΛb.volume_ne_top
  haveI := isProb_map (μ := ω) (measurable_restrict hΛm)
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 hΛt
  set f : Conf d → ℝ := fun X => llr (ω.map fun X => X.restrict Λ) (poi Λ) (X.restrict Λ) with hf
  have hfi : Integrable f ω := hint.comp_measurable (measurable_restrict hΛm)
  have hfe : ∫ X, f X ∂ω = (relEnt ω Λ).toReal := by
    rw [relEnt, toReal_klDiv_of_measure_eq hac (by simp),
      integral_map (measurable_restrict hΛm).aemeasurable (measurable_llr _ _).aestronglyMeasurable]
  -- one pattern
  have key : ∀ z : (Fin d → Fin K) → Fin 3,
      ω.real (patEvent Z z) * ((K : ℝ) ^ d * l ^ d) - Real.negMulLog (ω.real (patEvent Z z))
        - ∫ X in patEvent Z z, f X ∂ω
      ≤ ∑ i, ω.real (patEvent Z z) * entR (ProbabilityTheory.cond ω (patEvent Z z)) (blks l z i) := by
    intro z
    rcases (measureReal_nonneg (μ := ω) (s := patEvent Z z)).eq_or_lt with h0 | hp
    · have h1 : ω (patEvent Z z) = 0 := (measureReal_eq_zero_iff).1 h0.symm
      rw [← h0, setIntegral_measure_zero _ h1]; simp
    · obtain ⟨h1, h2⟩ := relEnt_cond hp hΛm hΛb.volume_ne_top hΛt
      haveI := ProbabilityTheory.cond_isProbabilityMeasure (μ := ω) (s := patEvent Z z)
        (fun h0 => by rw [measureReal_def, h0] at hp; simp at hp)
      have h3 := sum_toReal_relEnt_le (ω := ProbabilityTheory.cond ω (patEvent Z z)) Finset.univ (blks l z)
        (fun i _ => blks_props hl z i) (fun i _ j _ h => blks_disjoint hl z h) (by rw [hblks]; exact h1)
      rw [hblks] at h3
      rw [← Finset.mul_sum]
      simp only [entR]
      rw [Finset.sum_sub_distrib, sum_volume_blks hl]
      have h4 := mul_le_mul_of_nonneg_left h3 hp.le
      rw [mul_sub]
      linarith
  have hsum := Finset.sum_le_sum fun z (_ : z ∈ (Finset.univ : Finset ((Fin d → Fin K) → Fin 3))) => key z
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_real_patEvent hZ,
    sum_setIntegral_patEvent hZ K hfi, hfe, Finset.sum_comm, Fin.sum_univ_three] at hsum
  have e : patEntropy ω Z K = ∑ z : (Fin d → Fin K) → Fin 3, Real.negMulLog (ω.real (patEvent Z z)) := rfl
  rw [e]
  simp only [domEnt]
  nlinarith

/-! ## The free energy bounds the partition function with a fixed number of points -/

/-- A short force satisfies the conditions of the finite volume estimates. -/
lemma tame_of_short {φ : Pt d → ℝ} {r : ℝ} (h : IsShortForce φ r) : ∃ C, Tame φ r C := by
  obtain ⟨C, hC⟩ := h.bounded
  exact ⟨max C 0, h.one_le, le_max_right _ _, h.even, h.measurable,
    fun x hx => (hC x hx).trans (le_max_left _ _), fun x hx => h.range x (hx.le.trans (norm_le_eucl x))⟩

/-- The number of points of a configuration in a region. -/
noncomputable def cnt (Q : Set (Pt d)) (X : Conf d) : ℕ := (ptsIn (core X) Q).card

lemma measurable_cnt {Q : Set (Pt d)} (hQ : Bdd Q) (hQm : MeasurableSet Q) : Measurable (cnt Q) := by
  refine measurable_to_countable' fun n => ?_
  have h := measurable_card (d := d) measurable_core HC_core hQ hQm (measurableSet_singleton (n : ℝ))
  convert h using 1
  ext X; simp [cnt]

/-- The configurations with hard core and with `n` points in `Q`. -/
noncomputable def cntEvent (Q : Set (Pt d)) (n : ℕ) : Set (Conf d) := {X | HC X} ∩ cnt Q ⁻¹' {n}

lemma measurableSet_cntEvent {Q : Set (Pt d)} (hQ : Bdd Q) (hQm : MeasurableSet Q) (n : ℕ) :
    MeasurableSet (cntEvent Q n) := measurableSet_HC.inter (measurable_cnt hQ hQm (measurableSet_singleton n))

/-- The partition function with `n` points. -/
noncomputable def zn (u : Pt d → ℝ) (Q : Set (Pt d)) (n : ℕ) : ℝ :=
  ∫ X in cntEvent Q n, Real.exp (-((1 / 2) * cross u (core X) Q (core X) Q)) ∂(lam Q)

lemma zn_nonneg (u : Pt d → ℝ) (Q : Set (Pt d)) (n : ℕ) : 0 ≤ zn u Q n :=
  integral_nonneg fun _ => (Real.exp_pos _).le

/-- The partition function with `n` points, times `exp (μ n)`, is at most the grand canonical partition function. -/
lemma zn_mul_le {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (μ : ℝ) {Q : Set (Pt d)} (hQ : Bdd Q)
    (hQm : MeasurableSet Q) (n : ℕ) : zn u Q n * Real.exp (μ * n) ≤ xi u μ Q := by
  classical
  have h1 : zn u Q n * Real.exp (μ * n) = ∫ X in cntEvent Q n, weight u μ X ∂(lam Q) := by
    rw [zn, ← integral_mul_const]
    refine setIntegral_congr_ae (measurableSet_cntEvent hQ hQm n) ?_
    filter_upwards [weight_ae_eq (u := u) (μ := μ) hQ hQm] with X hX hXn
    have hn : (ptsIn (core X) Q).card = n := hXn.2
    have hc : HC X := hXn.1
    rw [hX, if_pos hc, weightIn, hn, Real.exp_add]
  rw [h1, xi]
  exact setIntegral_le_integral (integrable_weight hu μ hQ hQm) (Eventually.of_forall fun X => weight_nonneg u μ X)

/-- If the partition function with `n` points is positive, then it is at most `exp (-V a(n/V))`. -/
lemma zn_mul_exp_le {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (v : Pt d) {l : ℝ} (hl : 0 < l) (n : ℕ)
    (hn : 0 < zn u (cube v l) n) :
    freeEnergy u (n / (l + R) ^ d) < ⊤ ∧
    zn u (cube v l) n * Real.exp ((l + R) ^ d * (freeEnergy u (n / (l + R) ^ d)).toReal) ≤ 1 := by
  have hR := hu.one_le
  have hV : 0 < (l + R) ^ d := by positivity
  set V := (l + R) ^ d with hVdef
  set A := -(Real.log (zn u (cube v l) n)) / V with hA
  have h1 : ∀ μ : ℝ, μ * (n / V) - pressure u μ ≤ A := by
    intro μ
    have h2 := zn_mul_le hu μ (bdd_cube v hl.le) (measurableSet_cube v l) n
    rw [xi_cube hu μ v hl.le] at h2
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_mul hn.ne' (Real.exp_pos _).ne', Real.log_exp] at h3
    have h4 := h3.trans ((pressure_spec hu μ).2 l hl)
    rw [hA, le_div_iff₀ hV, sub_mul]
    have h5 : μ * (n / V) * V = μ * n := by field_simp
    rw [h5]; linarith
  have h2 : freeEnergy u (n / V) ≤ (A : EReal) := iSup_le fun μ => EReal.coe_le_coe_iff.2 (h1 μ)
  have h3 : freeEnergy u (n / V) < ⊤ := h2.trans_lt (EReal.coe_lt_top A)
  have h4 : freeEnergy u (n / V) ≠ ⊥ := by
    have h5 : ((0 * (n / V) - pressure u 0 : ℝ) : EReal) ≤ freeEnergy u (n / V) :=
      le_iSup (fun μ : ℝ => ((μ * (n / V) - pressure u μ : ℝ) : EReal)) 0
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h5
  refine ⟨h3, ?_⟩
  have h5 : (freeEnergy u (n / V)).toReal ≤ A := by
    have := EReal.toReal_le_toReal h2 h4 (EReal.coe_ne_top A)
    simpa using this
  have h6 : V * (freeEnergy u (n / V)).toReal ≤ -Real.log (zn u (cube v l) n) := by
    rw [hA, le_div_iff₀ hV] at h5; linarith
  calc _ ≤ zn u (cube v l) n * Real.exp (-Real.log (zn u (cube v l) n)) := by gcongr
    _ = 1 := by rw [Real.exp_neg, Real.exp_log hn, mul_inv_cancel₀ hn.ne']

lemma integrable_exp_cross {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) {Q : Set (Pt d)} (hQ : Bdd Q)
    (hQm : MeasurableSet Q) :
    Integrable (fun X => Real.exp (-((1 / 2) * cross u (core X) Q (core X) Q))) (lam Q) := by
  haveI := isFiniteMeasure_lam hQ.volume_ne_top
  have hm := measurable_weightIn hu.measurable 0 hQ hQm
  obtain ⟨v, s, hs, hh⟩ := hQ
  have e : (fun X => Real.exp (-((1 / 2) * cross u (core X) Q (core X) Q))) = weightIn u 0 Q := by
    funext X; simp [weightIn]
  rw [e]
  refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp ((siteBound d R C + |0|) * cellBound s)) ?_
  refine Eventually.of_forall fun X => ?_
  rw [Real.norm_of_nonneg (show 0 ≤ weightIn u 0 Q X from (Real.exp_pos _).le)]
  exact weightIn_le hu 0 hs hh X

/-- If the free energy is infinite, then the event with `n` points is a null set. -/
lemma cntEvent_null {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (v : Pt d) {l : ℝ} (hl : 0 < l) (n : ℕ)
    (hn : ¬ freeEnergy u (n / (l + R) ^ d) < ⊤) : lam (cube v l) (cntEvent (cube v l) n) = 0 := by
  have hz : zn u (cube v l) n = 0 := by
    by_contra h
    exact hn (zn_mul_exp_le hu v hl n (lt_of_le_of_ne (zn_nonneg _ _ _) (Ne.symm h))).1
  by_contra h
  have h1 : 0 < zn u (cube v l) n := by
    rw [zn, setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x => (Real.exp_pos _).le)
      (integrable_exp_cross hu (bdd_cube v hl.le) (measurableSet_cube v l)).integrableOn]
    have : Function.support (fun X : Conf d =>
        Real.exp (-((1 / 2) * cross u (core X) (cube v l) (core X) (cube v l)))) = univ := by
      ext x; simp [Real.exp_ne_zero]
    rw [this, univ_inter]
    exact pos_iff_ne_zero.2 h
  exact h1.ne' hz

/-! ## One block -/

/-- The energy in `Q` minus the free energy at the coarse density. -/
noncomputable def blockF (u : Pt d → ℝ) (Q : Set (Pt d)) (V : ℝ) (X : Conf d) : ℝ :=
  (1 / 2) * cross u (core X) Q (core X) Q - V * (freeEnergy u (cnt Q X / V)).toReal

lemma measurable_blockF {u : Pt d → ℝ} (hu : Measurable u) {Q : Set (Pt d)} (hQ : Bdd Q)
    (hQm : MeasurableSet Q) (V : ℝ) : Measurable (blockF u Q V) := by
  refine ((measurable_cross hu measurable_core HC_core measurable_core HC_core hQ hQm hQ hQm).const_mul _).sub ?_
  exact ((measurable_from_nat (f := fun n : ℕ => (freeEnergy u (n / V)).toReal)).comp
    (measurable_cnt hQ hQm)).const_mul V

/-- The number of points in a cube is bounded. -/
lemma cnt_le (v : Pt d) {l : ℝ} (hl : 0 ≤ l) (X : Conf d) :
    (cnt (cube v l) X : ℝ) ≤ cellBound (fun _ : Fin d => l) :=
  card_ptsIn_rect (HC_core X) v (fun _ => l) fun _ => hl

/-- `blockF` is bounded on a cube. -/
lemma blockF_bound {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (v : Pt d) {l : ℝ} (hl : 0 ≤ l) (V : ℝ) :
    ∃ B, ∀ X, |blockF u (cube v l) V X| ≤ B := by
  set M := ⌊cellBound (fun _ : Fin d => l)⌋₊ with hM
  refine ⟨(1 / 2) * (cellBound (fun _ : Fin d => l) * siteBound d R C) +
    |V| * ∑ n ∈ Finset.range (M + 1), |(freeEnergy u (n / V)).toReal|, fun X => ?_⟩
  have h1 := abs_cross_le hu (HC_core X) (bdd_cube v hl) (bdd_cube v hl)
  have h2 : |cross u (core X) (cube v l) (core X) (cube v l)| ≤ cellBound (fun _ : Fin d => l) * siteBound d R C :=
    h1.trans (mul_le_mul_of_nonneg_right (cnt_le v hl X) (siteBound_nonneg hu))
  have h3 : cnt (cube v l) X ∈ Finset.range (M + 1) :=
    Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor (cnt_le v hl X)))
  have h4 := Finset.single_le_sum (f := fun n : ℕ => |(freeEnergy u (n / V)).toReal|) (fun _ _ => abs_nonneg _) h3
  rw [blockF]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]; gcongr
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)

/-- The event that the free energy at the coarse density is finite. -/
def finEvent (u : Pt d → ℝ) (Q : Set (Pt d)) (V : ℝ) : Set (Conf d) :=
  {X | HC X} ∩ {X | freeEnergy u (cnt Q X / V) < ⊤}

lemma measurableSet_finEvent (u : Pt d → ℝ) {Q : Set (Pt d)} (hQ : Bdd Q) (hQm : MeasurableSet Q) (V : ℝ) :
    MeasurableSet (finEvent u Q V) :=
  measurableSet_HC.inter (measurable_cnt hQ hQm
    (MeasurableSet.of_discrete (s := {n : ℕ | freeEnergy u (n / V) < ⊤})))

/-- The integral over the configurations in one block is at most the number of possible values of the number of points. -/
lemma integral_exp_blockF_le {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (v : Pt d) {l : ℝ} (hl : 0 < l) :
    ∫ X in finEvent u (cube v l) ((l + R) ^ d), Real.exp (-blockF u (cube v l) ((l + R) ^ d) X) ∂(lam (cube v l))
      ≤ cellBound (fun _ : Fin d => l) + 1 := by
  classical
  have hQ := bdd_cube v hl.le
  have hQm := measurableSet_cube v l
  set Q := cube v l with hQdef
  set V := (l + R) ^ d with hV
  set M := ⌊cellBound (fun _ : Fin d => l)⌋₊ with hM
  haveI := isFiniteMeasure_lam hQ.volume_ne_top
  set S := (Finset.range (M + 1)).filter fun n : ℕ => freeEnergy u (n / V) < ⊤ with hS
  have e : finEvent u Q V = ⋃ n ∈ S, cntEvent Q n := by
    ext X
    simp only [finEvent, cntEvent, mem_inter_iff, mem_setOf_eq, mem_iUnion, mem_preimage, mem_singleton_iff,
      exists_prop, hS, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨cnt Q X, ⟨Nat.lt_succ_of_le (Nat.le_floor (cnt_le v hl.le X)), h2⟩, h1, rfl⟩
    · rintro ⟨n, ⟨_, h2⟩, h1, h3⟩
      exact ⟨h1, by rw [h3]; exact h2⟩
  obtain ⟨B, hB⟩ := blockF_bound hu v hl.le V
  have hi : Integrable (fun X => Real.exp (-blockF u Q V X)) (lam Q) := by
    refine Integrable.of_bound (measurable_blockF hu.measurable hQ hQm V).neg.exp.aestronglyMeasurable
      (Real.exp B) (Eventually.of_forall fun X => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 ((neg_le_abs _).trans (hB X))
  rw [e, integral_biUnion_finset S (fun n _ => measurableSet_cntEvent hQ hQm n) ?_ fun _ _ => hi.integrableOn]
  swap
  · intro n _ m _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro X h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have h1 : ∀ n ∈ S, ∫ X in cntEvent Q n, Real.exp (-blockF u Q V X) ∂(lam Q) ≤ 1 := by
    intro n _
    have h2 : ∫ X in cntEvent Q n, Real.exp (-blockF u Q V X) ∂(lam Q)
        = zn u Q n * Real.exp (V * (freeEnergy u (n / V)).toReal) := by
      rw [zn, ← integral_mul_const]
      refine setIntegral_congr_fun (measurableSet_cntEvent hQ hQm n) fun X hX => ?_
      have h3 : cnt Q X = n := hX.2
      simp only [blockF, h3]
      rw [← Real.exp_add]; congr 1; ring
    rw [h2]
    rcases (zn_nonneg u Q n).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · exact (zn_mul_exp_le hu v hl n h0).2
  calc _ ≤ ∑ _n ∈ S, (1:ℝ) := Finset.sum_le_sum h1
    _ = S.card := by simp
    _ ≤ (M + 1 : ℕ) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range _).le
    _ ≤ _ := by
        push_cast
        have := Nat.floor_le (cellBound_nonneg (d := d) (s := fun _ => l) fun _ => hl.le)
        linarith

/-- The points in `Q` depend only on the restriction of the configuration to `Q`. -/
lemma ptsIn_core_restrict {X : Conf d} (hX : HC X) {Q : Set (Pt d)} (hQ : Bdd Q) :
    ptsIn (core (X.restrict Q)) Q = ptsIn (core X) Q := by
  rw [core_eq hX, core_eq (hX.restrict Q)]
  ext x
  rw [mem_ptsIn (hX.restrict Q) hQ, mem_ptsIn hX hQ]
  simp [Conf.restrict]

lemma cnt_restrict {X : Conf d} (hX : HC X) {Q : Set (Pt d)} (hQ : Bdd Q) : cnt Q (X.restrict Q) = cnt Q X := by
  rw [cnt, cnt, ptsIn_core_restrict hX hQ]

lemma blockF_restrict (u : Pt d → ℝ) (V : ℝ) {X : Conf d} (hX : HC X) {Q : Set (Pt d)} (hQ : Bdd Q) :
    blockF u Q V (X.restrict Q) = blockF u Q V X := by
  rw [blockF, blockF, cnt_restrict hX hQ, cross, cross, ptsIn_core_restrict hX hQ]

/-- The Gibbs variational inequality in one block. -/
theorem block_gibbs {ω : Measure (Conf d)} [IsProbabilityMeasure ω] (hHC : ∀ᵐ X ∂ω, HC X) {u : Pt d → ℝ}
    {R C : ℝ} (hu : Tame u R C) (v : Pt d) {l : ℝ} (hl : 0 < l) (h : relEnt ω (cube v l) ≠ ∞) :
    (∀ᵐ X ∂ω, freeEnergy u (cnt (cube v l) X / (l + R) ^ d) < ⊤) ∧
    entR ω (cube v l) ≤ ∫ X, blockF u (cube v l) ((l + R) ^ d) X ∂ω +
      Real.log (cellBound (fun _ : Fin d => l) + 1) := by
  have hQ := bdd_cube v hl.le
  have hQm := measurableSet_cube v l
  have hZ := integral_exp_blockF_le hu v hl
  have hnull := cntEvent_null hu v hl
  obtain ⟨B, hB⟩ := blockF_bound hu v hl.le ((l + R) ^ d)
  set Q := cube v l with hQdef
  set V := (l + R) ^ d with hV
  haveI := isFiniteMeasure_lam hQ.volume_ne_top
  haveI := isProbabilityMeasure_poi hQ.volume_ne_top
  haveI := isProb_map (μ := ω) (measurable_restrict hQm)
  have hac : (ω.map fun X => X.restrict Q) ≪ poi Q := (klDiv_ne_top_iff.1 h).1
  have hF := measurable_blockF hu.measurable hQ hQm V
  have hfin : ∀ᵐ X ∂ω, freeEnergy u (cnt Q X / V) < ⊤ := by
    have h1 : ∀ n : ℕ, ¬ freeEnergy u (n / V) < ⊤ → ∀ᵐ X ∂ω, X.restrict Q ∉ cntEvent Q n := by
      intro n hn
      have h2 : poi Q (cntEvent Q n) = 0 := by rw [poi, Measure.smul_apply, hnull n hn, smul_zero]
      have h3 := hac h2
      rw [Measure.map_apply (measurable_restrict hQm) (measurableSet_cntEvent hQ hQm n)] at h3
      rw [ae_iff]
      simp only [not_not]
      exact h3
    have h2 : ∀ᵐ X ∂ω, ∀ n : ℕ, ¬ freeEnergy u (n / V) < ⊤ → X.restrict Q ∉ cntEvent Q n := by
      rw [ae_all_iff]
      intro n
      by_cases hn : freeEnergy u (n / V) < ⊤
      · exact Eventually.of_forall fun X hX => absurd hn hX
      · filter_upwards [h1 n hn] with X hX _ using hX
    filter_upwards [h2, hHC] with X hX hXc
    by_contra h3
    exact hX _ h3 ⟨hXc.restrict Q, cnt_restrict hXc hQ⟩
  refine ⟨hfin, ?_⟩
  have hE := measurableSet_finEvent u hQ hQm V
  have hEc : (ω.map fun X => X.restrict Q) (finEvent u Q V)ᶜ = 0 := by
    rw [Measure.map_apply (measurable_restrict hQm) hE.compl]
    have : ∀ᵐ X ∂ω, X.restrict Q ∈ finEvent u Q V := by
      filter_upwards [hfin, hHC] with X h1 h2
      refine ⟨h2.restrict Q, ?_⟩
      rw [mem_setOf_eq, cnt_restrict h2 hQ]; exact h1
    rw [ae_iff] at this
    exact this
  have hiF : ∀ (m : Measure (Conf d)) [IsFiniteMeasure m], Integrable (fun X => -blockF u Q V X) m := by
    intro m _
    refine Integrable.of_bound hF.neg.aestronglyMeasurable B (Eventually.of_forall fun X => ?_)
    rw [norm_neg, Real.norm_eq_abs]; exact hB X
  have hie : ∀ (m : Measure (Conf d)) [IsFiniteMeasure m], Integrable (fun X => Real.exp (-blockF u Q V X)) m := by
    intro m _
    refine Integrable.of_bound hF.neg.exp.aestronglyMeasurable (Real.exp B) (Eventually.of_forall fun X => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 ((neg_le_abs _).trans (hB X))
  have hG := integral_le_klDiv_add_log (μ := ω.map fun X => X.restrict Q) (π := poi Q)
    (g := fun X => -blockF u Q V X) hE hEc hF.neg h (hiF _) (hie _).integrableOn
  -- the left side
  have e1 : ∫ X, -blockF u Q V X ∂(ω.map fun X => X.restrict Q) = -∫ X, blockF u Q V X ∂ω := by
    rw [integral_map (f := fun X => -blockF u Q V X) (measurable_restrict hQm).aemeasurable
      hF.neg.aestronglyMeasurable, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hHC] with X hX
    rw [blockF_restrict u V hX hQ]
  -- the right side
  have hpos : 0 < ∫ X in finEvent u Q V, Real.exp (-blockF u Q V X) ∂(poi Q) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x => (Real.exp_pos _).le)
      (hie _).integrableOn]
    have h1 : Function.support (fun X : Conf d => Real.exp (-blockF u Q V X)) = univ := by
      ext x; simp [Real.exp_ne_zero]
    rw [h1, univ_inter]
    refine pos_iff_ne_zero.2 fun h0 => ?_
    have h2 := hac h0
    have h3 : (ω.map fun X => X.restrict Q) univ = 0 := by
      rw [← union_compl_self (finEvent u Q V)]; exact measure_union_null h2 hEc
    simp at h3
  have e2 : ∫ X in finEvent u Q V, Real.exp (-blockF u Q V X) ∂(poi Q)
      = Real.exp (-(volume Q).toReal) * ∫ X in finEvent u Q V, Real.exp (-blockF u Q V X) ∂(lam Q) := by
    rw [poi, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  have h5 : Real.log (∫ X in finEvent u Q V, Real.exp (-blockF u Q V X) ∂(poi Q))
      ≤ -(volume Q).toReal + Real.log (cellBound (fun _ : Fin d => l) + 1) := by
    have hc := cellBound_nonneg (d := d) (s := fun _ => l) fun _ => hl.le
    rw [← Real.log_exp (-(volume Q).toReal), ← Real.log_mul (Real.exp_pos _).ne' (by positivity)]
    refine Real.log_le_log hpos ?_
    rw [e2]
    exact mul_le_mul_of_nonneg_left hZ (Real.exp_pos _).le
  rw [e1] at hG
  have e3 : (relEnt ω Q).toReal = (klDiv (ω.map fun X => X.restrict Q) (poi Q)).toReal := rfl
  rw [entR, e3]
  linarith

/-- The number of values is a power of the side. -/
lemma log_cellBound_le (d : ℕ) {l : ℝ} (hl : 2 ≤ l) :
    Real.log (cellBound (fun _ : Fin d => l) + 1) ≤ (1 + d * (Real.log (d + 2) / Real.log 2 + 1)) * Real.log l := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl0 : 0 < l := by linarith
  have hll : Real.log 2 ≤ Real.log l := Real.log_le_log (by norm_num) hl
  have h1 : cellBound (fun _ : Fin d => l) ≤ ((d + 2) * l) ^ d := by
    rw [cellBound, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) d
  have h3 : (1:ℝ) ≤ ((d + 2) * l) ^ d := by
    refine one_le_pow₀ ?_
    have : (0:ℝ) ≤ d := by positivity
    nlinarith
  have hc := cellBound_nonneg (d := d) (s := fun _ => l) fun _ => hl0.le
  have h4 : Real.log (cellBound (fun _ : Fin d => l) + 1) ≤ Real.log (2 * ((d + 2) * l) ^ d) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_mul (by positivity) hl0.ne'] at h4
  have h5 : Real.log (d + 2) ≤ Real.log (d + 2) / Real.log 2 * Real.log l := by
    have h6 : 0 ≤ Real.log ((d:ℝ) + 2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)])
    calc Real.log ((d:ℝ) + 2) = Real.log (d + 2) / Real.log 2 * Real.log 2 := by field_simp
      _ ≤ _ := by gcongr
  have h7 : (d:ℝ) * Real.log (d + 2) ≤ d * (Real.log (d + 2) / Real.log 2 * Real.log l) := by gcongr
  calc _ ≤ _ := h4
    _ ≤ _ := by nlinarith

/-! ## All blocks -/

/-- `core` commutes with translations. -/
lemma core_shift_split (X : Conf d) (v : Pt d) : core (X.shift v) = (core X).shift v := by
  by_cases h : HC X
  · rw [core_eq h, core_eq (h.shift v)]
  · rw [core, if_neg fun hh => h ((HC_shift_iff v).1 hh), core, if_neg h]
    ext x; simp [emptyConf, Conf.shift]

/-- `blockF` of a shifted configuration is `blockF` in the shifted region. -/
lemma blockF_shift (u : Pt d → ℝ) (Q : Set (Pt d)) (V : ℝ) (X : Conf d) (v : Pt d) :
    blockF u Q V (X.shift v) = blockF u ((fun x => x + v) ⁻¹' Q) V X := by
  rw [blockF, blockF, cnt, cnt, core_shift_split, cross_shift, ptsIn_shift, Finset.card_map]

lemma blk_zero_preimage (l : ℝ) (b : Site d) :
    (fun x : Pt d => x + -(corner l b)) ⁻¹' blk l 0 = blk l b := by
  rw [blk, blk, cube_preimage]
  congr 1
  funext k; simp [corner]

/-- All blocks have the same mean value. -/
lemma setIntegral_block_eq {ω : Measure (Conf d)} (hω : IsState ω) {u : Pt d → ℝ} (hu : Measurable u) {l : ℝ}
    (hl : 0 < l) (V c : ℝ) {Z : Conf d → Site d → Fin 3} (hZ : Partition l Z) (i : Fin 3) (b : Site d) :
    ∫ X in {X | Z X b = i}, (blockF u (blk l b) V X + c) ∂ω = ∫ X in {X | Z X 0 = i}, (blockF u (blk l 0) V X + c) ∂ω := by
  have hS : MeasurableSet {X | Z X 0 = i} := hZ.meas 0 (measurableSet_singleton i)
  have hm : Measurable fun X => blockF u (blk l 0) V X + c :=
    (measurable_blockF hu (blk_props hl 0).1 (blk_props hl 0).2 V).add_const c
  conv_rhs => rw [← hω.invariant (-(corner l b))]
  rw [setIntegral_map hS hm.aestronglyMeasurable (measurable_shift _).aemeasurable]
  have e : Conf.shift (-(corner l b)) ⁻¹' {X | Z X 0 = i} = {X | Z X b = i} := by
    ext X; simp [hZ.shift]
  rw [e]
  simp_rw [blockF_shift, blk_zero_preimage]

/-- The free energy at the coarse density is finite almost surely, and the mean entropy of the blocks with the value `i` is at
most their mean energy minus their free energy, up to `C log l` for each block. -/
theorem blockEntropy (d : ℕ) : BlockEntropy d := by
  intro hd φ r hφ
  obtain ⟨C₀, hu⟩ := tame_of_short hφ
  have hC : 0 ≤ 1 + d * (Real.log (d + 2) / Real.log 2 + 1) := by
    have h1 : 0 ≤ Real.log ((d:ℝ) + 2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)])
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  refine ⟨1 + d * (Real.log (d + 2) / Real.log 2 + 1), hC, ?_⟩
  intro ω l Z i K hω hfin hl hrl hZ
  haveI := hω.prob
  have hl0 : 0 < l := by linarith
  have hlog := log_cellBound_le d hl
  set c := (1 + d * (Real.log (d + 2) / Real.log 2 + 1)) * Real.log l with hc
  set V := (l + r) ^ d with hV
  have hblk : ∀ b : Site d, relEnt ω (blk l b) ≠ ∞ := fun b => by
    rw [blk, relEnt_cube hω _ hl0.le]
    exact relEnt_ne_top hω hfin (measurableSet_box l) hl0 Subset.rfl
  refine ⟨(block_gibbs hω.hardcore hu (corner l 0) hl0 (hblk 0)).1, ?_⟩
  set G : Site d → Conf d → ℝ := fun b X => blockF φ (blk l b) V X + c with hG
  have hFi : ∀ (m : Measure (Conf d)) [IsFiniteMeasure m] (b : Site d), Integrable (blockF φ (blk l b) V) m := by
    intro m _ b
    obtain ⟨B, hB⟩ := blockF_bound hu (corner l b) hl0.le V
    exact Integrable.of_bound (measurable_blockF hu.measurable (blk_props hl0 b).1 (blk_props hl0 b).2 V).aestronglyMeasurable
      B (Eventually.of_forall hB)
  have hGi : ∀ (m : Measure (Conf d)) [IsFiniteMeasure m] (b : Site d), Integrable (G b) m := fun m _ b =>
    (hFi m b).add (integrable_const c)
  -- one pattern
  have key : ∀ z : (Fin d → Fin K) → Fin 3,
      ω.real (patEvent Z z) * entR (ProbabilityTheory.cond ω (patEvent Z z)) (blks l z i)
      ≤ ∑ b, if z b = i then ∫ X in patEvent Z z, G (boxSite b) X ∂ω else 0 := by
    intro z
    rw [← Finset.sum_filter]
    rcases (measureReal_nonneg (μ := ω) (s := patEvent Z z)).eq_or_lt with h0 | hp
    · have h1 : ω (patEvent Z z) = 0 := (measureReal_eq_zero_iff).1 h0.symm
      rw [← h0, zero_mul]
      exact Finset.sum_nonneg fun b _ => by rw [setIntegral_measure_zero _ h1]
    · haveI := ProbabilityTheory.cond_isProbabilityMeasure (μ := ω) (s := patEvent Z z)
        (fun h0 => by rw [measureReal_def, h0] at hp; simp at hp)
      have hHC : ∀ᵐ X ∂(ProbabilityTheory.cond ω (patEvent Z z)), HC X :=
        ProbabilityTheory.cond_absolutelyContinuous.ae_le hω.hardcore
      have hP := blks_props hl0 z i
      have h1 : relEnt (ProbabilityTheory.cond ω (patEvent Z z)) (blks l z i) ≠ ∞ := by
        refine (relEnt_cond hp hP.2 hP.1.volume_ne_top ?_).1
        refine relEnt_ne_top hω hfin hP.2 (L := ((K + 1 : ℕ) : ℝ) * l) (by positivity) ?_
        refine (blks_subset hl0 z i).trans fun x hx k hk => ⟨(hx k hk).1, (hx k hk).2.trans_le ?_⟩
        push_cast; nlinarith
      have h2 := sum_toReal_relEnt_le (ω := ProbabilityTheory.cond ω (patEvent Z z))
        (Finset.univ.filter fun b => z b = i) (fun b => blk l (boxSite b)) (fun b _ => blk_props hl0 _)
        (fun b _ b' _ h => blk_disjoint hl0 (boxSite_injective_split.ne h)) (by rw [← blks_eq]; exact h1)
      rw [← blks_eq] at h2
      have h3 : entR (ProbabilityTheory.cond ω (patEvent Z z)) (blks l z i)
          ≤ ∑ b ∈ Finset.univ.filter (fun b => z b = i), entR (ProbabilityTheory.cond ω (patEvent Z z)) (blk l (boxSite b)) := by
        simp only [entR]
        rw [volume_blks hl0, Finset.sum_sub_distrib]
        linarith
      refine (mul_le_mul_of_nonneg_left h3 hp.le).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [← real_mul_integral_cond]
      refine mul_le_mul_of_nonneg_left ?_ hp.le
      have h4 := (block_gibbs hHC hu (corner l (boxSite b)) hl0
        (relEnt_cond hp (blk_props hl0 _).2 (blk_props hl0 _).1.volume_ne_top (hblk (boxSite b))).1).2
      have h5 : ∫ X, G (boxSite b) X ∂(ProbabilityTheory.cond ω (patEvent Z z))
          = ∫ X, blockF φ (blk l (boxSite b)) V X ∂(ProbabilityTheory.cond ω (patEvent Z z)) + c := by
        simp only [hG]
        rw [integral_add (hFi _ _) (integrable_const c)]; simp
      rw [h5]
      exact h4.trans (add_le_add le_rfl hlog)
  -- the sum over the patterns
  have hsum : ∀ b : Fin d → Fin K, ∑ z : (Fin d → Fin K) → Fin 3,
      (if z b = i then ∫ X in patEvent Z z, G (boxSite b) X ∂ω else 0) = ∫ X in {X | Z X 0 = i}, G 0 X ∂ω := by
    intro b
    have hS : MeasurableSet {X | Z X (boxSite b) = i} := hZ.meas _ (measurableSet_singleton i)
    have h1 := sum_setIntegral_patEvent (ω := ω) hZ.meas K ((hGi ω (boxSite b)).indicator hS)
    rw [integral_indicator hS, setIntegral_block_eq hω hu.measurable hl0 V c hZ i (boxSite b)] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z b = i
    · rw [if_pos hz]
      refine setIntegral_congr_fun (measurableSet_patEvent hZ.meas z) fun X hX => ?_
      have : X ∈ {X | Z X (boxSite b) = i} := (hX b).trans hz
      simp only [indicator_of_mem this]
    · rw [if_neg hz]
      symm
      refine (setIntegral_congr_fun (g := fun _ => (0:ℝ)) (measurableSet_patEvent hZ.meas z) fun X hX => ?_).trans (by simp)
      have : X ∉ {X | Z X (boxSite b) = i} := fun h => hz ((hX b).symm.trans h)
      simp only [indicator_of_notMem this]
  calc domEnt ω l Z i K ≤ ∑ z : (Fin d → Fin K) → Fin 3, ∑ b, if z b = i then ∫ X in patEvent Z z, G (boxSite b) X ∂ω else 0 :=
        Finset.sum_le_sum fun z _ => key z
    _ = ∑ _b : Fin d → Fin K, ∫ X in {X | Z X 0 = i}, G 0 X ∂ω := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => hsum b
    _ = (K : ℝ) ^ d * ∫ X in {X | Z X 0 = i}, G 0 X ∂ω := by simp
    _ = _ := rfl

end VdW
