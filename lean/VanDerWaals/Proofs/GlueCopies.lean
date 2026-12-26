-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.Heart

/-!
# Mean values for independent copies

For `m` independent copies of a random element the first copy that lies in a set `S` is considered. This file computes mean values
of functions of the first copies for two sets `S` and `T`, and their limits for `m → ∞`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace VdW.Glue

/-! ## Bounded measurable functions -/

/-- A bounded measurable function. -/
structure BM {Ω : Type*} [MeasurableSpace Ω] (f : Ω → ℝ) : Prop where
  meas : Measurable f
  bdd : ∃ c : ℝ, ∀ x, |f x| ≤ c

section BM

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {f g : Ω → ℝ}

lemma BM.integrable (hf : BM f) (P : Measure Ω) [IsFiniteMeasure P] : Integrable f P := by
  obtain ⟨c, hc⟩ := hf.bdd
  exact Integrable.of_bound hf.meas.aestronglyMeasurable c (Eventually.of_forall hc)

lemma BM.const (c : ℝ) : BM fun _ : Ω => c := ⟨measurable_const, |c|, fun _ => le_rfl⟩

lemma BM.add (hf : BM f) (hg : BM g) : BM fun x => f x + g x := by
  obtain ⟨c, hc⟩ := hf.bdd
  obtain ⟨c', hc'⟩ := hg.bdd
  exact ⟨hf.meas.add hg.meas, c + c', fun x => (abs_add_le _ _).trans (add_le_add (hc x) (hc' x))⟩

lemma BM.mul (hf : BM f) (hg : BM g) : BM fun x => f x * g x := by
  obtain ⟨c, hc⟩ := hf.bdd
  obtain ⟨c', hc'⟩ := hg.bdd
  refine ⟨hf.meas.mul hg.meas, c * c', fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hc x) (hc' x) (abs_nonneg _) ((abs_nonneg _).trans (hc x))

lemma BM.neg (hf : BM f) : BM fun x => -f x := by
  obtain ⟨c, hc⟩ := hf.bdd
  exact ⟨hf.meas.neg, c, fun x => by rw [abs_neg]; exact hc x⟩

lemma BM.sub (hf : BM f) (hg : BM g) : BM fun x => f x - g x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma BM.sum {ι : Type*} (s : Finset ι) {F : ι → Ω → ℝ} (h : ∀ i ∈ s, BM (F i)) :
    BM fun x => ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using BM.const (Ω := Ω) 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

open Classical in
lemma BM.ite {p : Ω → Prop} {hd : DecidablePred p} (hp : MeasurableSet {x | p x}) (hf : BM f) (hg : BM g) :
    BM fun x => if p x then f x else g x := by
  obtain ⟨c, hc⟩ := hf.bdd
  obtain ⟨c', hc'⟩ := hg.bdd
  refine ⟨Measurable.ite hp hf.meas hg.meas, max c c', fun x => ?_⟩
  split_ifs
  · exact (hc x).trans (le_max_left _ _)
  · exact (hc' x).trans (le_max_right _ _)

lemma BM.indicator {S : Set Ω} (hS : MeasurableSet S) (hf : BM f) : BM (S.indicator f) := by
  classical
  have := BM.ite (p := fun x => x ∈ S) (hd := Classical.decPred _) hS hf (BM.const 0)
  refine cast (congrArg BM (funext fun x => ?_)) this
  simp [Set.indicator_apply]

lemma BM.comp (hf : BM f) {h : Ω' → Ω} (hh : Measurable h) : BM fun x => f (h x) := by
  obtain ⟨c, hc⟩ := hf.bdd
  exact ⟨hf.meas.comp hh, c, fun x => hc _⟩

end BM

/-! ## The first copy in a set -/

section Copies

variable {Ω : Type*} {m : ℕ}

/-- The copy `j` is the first one that lies in `S`. -/
def first (S : Set Ω) (X : Fin m → Ω) (j : Fin m) : Prop := X j ∈ S ∧ ∀ j' < j, X j' ∉ S

lemma first_cons_zero (S : Set Ω) (x : Ω) (X : Fin m → Ω) :
    first S (Fin.cons x X : Fin (m + 1) → Ω) 0 ↔ x ∈ S := by
  simp [first]

lemma first_cons_succ (S : Set Ω) (x : Ω) (X : Fin m → Ω) (j : Fin m) :
    first S (Fin.cons x X : Fin (m + 1) → Ω) j.succ ↔ x ∉ S ∧ first S X j := by
  simp only [first, Fin.cons_succ]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h2 0 (Fin.succ_pos j), h1, fun j' hj' => ?_⟩
    simpa using h2 j'.succ (Fin.succ_lt_succ_iff.2 hj')
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h1, fun j' => ?_⟩
    refine Fin.cases (fun _ => by simpa using h0) (fun j'' hj'' => ?_) j'
    simpa using h2 j'' (Fin.succ_lt_succ_iff.1 hj'')

lemma first_unique {S : Set Ω} {X : Fin m → Ω} {j j' : Fin m} (h : first S X j) (h' : first S X j') : j = j' := by
  rcases lt_trichotomy j j' with h1 | h1 | h1
  · exact absurd h.1 (h'.2 j h1)
  · exact h1
  · exact absurd h'.1 (h.2 j' h1)

open Classical in
/-- The value of `f` at the first copy in `S`. -/
noncomputable def gOne (S : Set Ω) (f : Ω → ℝ) (X : Fin m → Ω) : ℝ := ∑ j, if first S X j then f (X j) else 0

open Classical in
/-- The value of `F` at the first copy in `S`, if it is also the first copy in `T`, and otherwise the value of `H` at the two first
copies. -/
noncomputable def gTwo (S T : Set Ω) (F : Ω → ℝ) (H : Ω → Ω → ℝ) (X : Fin m → Ω) : ℝ :=
  ∑ j, ∑ j', if first S X j ∧ first T X j' then (if j = j' then F (X j) else H (X j) (X j')) else 0

lemma gOne_cons (S : Set Ω) (f : Ω → ℝ) (x : Ω) (X : Fin m → Ω) :
    gOne S f (Fin.cons x X : Fin (m + 1) → Ω) = S.indicator f x + Sᶜ.indicator (fun _ => 1) x * gOne S f X := by
  classical
  rw [gOne, Fin.sum_univ_succ, gOne]
  simp only [first_cons_zero, first_cons_succ, Fin.cons_zero, Fin.cons_succ]
  by_cases h : x ∈ S <;> simp [h]

lemma gTwo_cons (S T : Set Ω) (F f g : Ω → ℝ) (x : Ω) (X : Fin m → Ω) :
    gTwo S T F (fun x y => f x * g y) (Fin.cons x X : Fin (m + 1) → Ω) =
      (S ∩ T).indicator F x + (S \ T).indicator f x * gOne T g X + (T \ S).indicator g x * gOne S f X
        + (S ∪ T)ᶜ.indicator (fun _ => 1) x * gTwo S T F (fun x y => f x * g y) X := by
  classical
  rw [gTwo, Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ, gTwo, gOne]
  simp only [first_cons_zero, first_cons_succ, Fin.cons_zero, Fin.cons_succ, Fin.succ_inj, Fin.succ_ne_zero,
    (Fin.succ_ne_zero _).symm, if_false, if_true]
  by_cases h : x ∈ S <;> by_cases h' : x ∈ T <;> simp [h, h', Finset.mul_sum, mul_comm]

lemma differ_cons (S T : Set Ω) (x : Ω) (X : Fin m → Ω)
    (h : ∃ j, ¬ (first S (Fin.cons x X : Fin (m + 1) → Ω) j ↔ first T (Fin.cons x X : Fin (m + 1) → Ω) j)) :
    (x ∈ S \ T ∪ T \ S) ∨ (x ∉ S ∧ ∃ j, ¬ (first S X j ↔ first T X j)) := by
  obtain ⟨j, hj⟩ := h
  revert hj
  refine Fin.cases ?_ (fun j => ?_) j
  · rw [first_cons_zero, first_cons_zero]
    simp only [mem_union, mem_diff]; tauto
  · rw [first_cons_succ, first_cons_succ]
    intro hj
    by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ T
    · exact absurd hj (by simp [h1, h2])
    · exact Or.inl (Or.inl ⟨h1, h2⟩)
    · exact Or.inl (Or.inr ⟨h2, h1⟩)
    · refine Or.inr ⟨h1, j, ?_⟩
      simpa [h1, h2] using hj

variable [MeasurableSpace Ω]

lemma measurableSet_first {S : Set Ω} (hS : MeasurableSet S) (j : Fin m) :
    MeasurableSet {X : Fin m → Ω | first S X j} := by
  have : {X : Fin m → Ω | first S X j} = (fun X => X j) ⁻¹' S ∩ ⋂ j' : Fin m, ⋂ _ : j' < j, (fun X => X j') ⁻¹' Sᶜ := by
    ext X; simp [first]
  rw [this]
  refine (measurable_pi_apply j hS).inter (MeasurableSet.iInter fun j' => MeasurableSet.iInter fun _ => ?_)
  exact measurable_pi_apply j' hS.compl

lemma measurableSet_differ {S T : Set Ω} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    MeasurableSet {X : Fin m → Ω | ∃ j, ¬ (first S X j ↔ first T X j)} := by
  have : {X : Fin m → Ω | ∃ j, ¬ (first S X j ↔ first T X j)} =
      ⋃ j, ({X | first S X j} \ {X | first T X j}) ∪ ({X | first T X j} \ {X | first S X j}) := by
    ext X; simp only [mem_setOf_eq, mem_iUnion, mem_union, mem_diff]
    exact exists_congr fun j => by tauto
  rw [this]
  exact MeasurableSet.iUnion fun j => ((measurableSet_first hS j).diff (measurableSet_first hT j)).union
    ((measurableSet_first hT j).diff (measurableSet_first hS j))

lemma BM.gOne {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ} (hf : BM f) : BM fun X : Fin m → Ω => gOne S f X := by
  classical
  refine BM.sum _ fun j _ => ?_
  exact BM.ite (measurableSet_first hS j) (hf.comp (measurable_pi_apply j)) (BM.const 0)

lemma BM.gTwo {S T : Set Ω} (hS : MeasurableSet S) (hT : MeasurableSet T) {F : Ω → ℝ} (hF : BM F)
    {H : Ω → Ω → ℝ} (hH : BM fun p : Ω × Ω => H p.1 p.2) : BM fun X : Fin m → Ω => gTwo S T F H X := by
  classical
  refine BM.sum _ fun j _ => BM.sum _ fun j' _ => ?_
  refine BM.ite (p := fun X : Fin m → Ω => first S X j ∧ first T X j')
    ((measurableSet_first hS j).inter (measurableSet_first hT j')) ?_ (BM.const 0)
  by_cases h : j = j'
  · simpa [h] using hF.comp (measurable_pi_apply j')
  · simp only [h, if_false]
    exact BM.comp (h := fun X : Fin m → Ω => (X j, X j')) hH
      ((measurable_pi_apply j).prodMk (measurable_pi_apply j'))

/-! ## Mean values -/

variable (P : Measure Ω) [IsProbabilityMeasure P]

/-- The mean value for `m + 1` copies is a mean value for one copy and `m` copies. -/
lemma integral_pi_succ (G : (Fin (m + 1) → Ω) → ℝ) :
    ∫ X, G X ∂(Measure.pi fun _ : Fin (m + 1) => P) =
      ∫ p, G (Fin.cons p.1 p.2) ∂(P.prod (Measure.pi fun _ : Fin m => P)) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => P) 0).symm
  rw [← h.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

lemma integral_indicator_one {S : Set Ω} (hS : MeasurableSet S) :
    ∫ x, S.indicator (fun _ => (1:ℝ)) x ∂P = P.real S := by
  rw [integral_indicator hS]; simp

lemma mean_gOne_succ {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ} (hf : BM f) :
    ∫ X, gOne S f X ∂(Measure.pi fun _ : Fin (m + 1) => P) =
      ∫ x in S, f x ∂P + P.real Sᶜ * ∫ X, gOne S f X ∂(Measure.pi fun _ : Fin m => P) := by
  rw [integral_pi_succ]
  simp_rw [gOne_cons]
  have h1 : BM fun p : Ω × (Fin m → Ω) => S.indicator f p.1 := (hf.indicator hS).comp measurable_fst
  have h2 : BM fun p : Ω × (Fin m → Ω) => Sᶜ.indicator (fun _ => (1:ℝ)) p.1 * gOne S f p.2 :=
    (((BM.const 1).indicator hS.compl).comp measurable_fst).mul ((BM.gOne hS hf).comp measurable_snd)
  rw [integral_add (h1.integrable _) (h2.integrable _), integral_prod_mul, integral_indicator_one P hS.compl]
  congr 1
  rw [integral_fun_fst (fun x => S.indicator f x), integral_indicator hS]
  simp

lemma mean_gOne {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ} (hf : BM f) :
    ∫ X, gOne S f X ∂(Measure.pi fun _ : Fin m => P) = (∑ j ∈ Finset.range m, (1 - P.real S) ^ j) * ∫ x in S, f x ∂P := by
  induction m with
  | zero => simp [gOne]
  | succ m ih =>
    rw [mean_gOne_succ P hS hf, ih, Finset.sum_range_succ', probReal_compl_eq_one_sub hS]
    simp only [pow_succ, ← Finset.sum_mul, pow_zero]
    ring

lemma mean_gTwo_succ {S T : Set Ω} (hS : MeasurableSet S) (hT : MeasurableSet T) {F f g : Ω → ℝ} (hF : BM F) (hf : BM f)
    (hg : BM g) :
    ∫ X, gTwo S T F (fun x y => f x * g y) X ∂(Measure.pi fun _ : Fin (m + 1) => P) =
      ∫ x in S ∩ T, F x ∂P + (∫ x in S \ T, f x ∂P) * ∫ X, gOne T g X ∂(Measure.pi fun _ : Fin m => P)
        + (∫ x in T \ S, g x ∂P) * ∫ X, gOne S f X ∂(Measure.pi fun _ : Fin m => P)
        + P.real (S ∪ T)ᶜ * ∫ X, gTwo S T F (fun x y => f x * g y) X ∂(Measure.pi fun _ : Fin m => P) := by
  rw [integral_pi_succ]
  simp_rw [gTwo_cons]
  have hH : BM fun p : Ω × Ω => f p.1 * g p.2 := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have h1 : BM fun p : Ω × (Fin m → Ω) => (S ∩ T).indicator F p.1 := (hF.indicator (hS.inter hT)).comp measurable_fst
  have h2 : BM fun p : Ω × (Fin m → Ω) => (S \ T).indicator f p.1 * gOne T g p.2 :=
    ((hf.indicator (hS.diff hT)).comp measurable_fst).mul ((BM.gOne hT hg).comp measurable_snd)
  have h3 : BM fun p : Ω × (Fin m → Ω) => (T \ S).indicator g p.1 * gOne S f p.2 :=
    ((hg.indicator (hT.diff hS)).comp measurable_fst).mul ((BM.gOne hS hf).comp measurable_snd)
  have h4 : BM fun p : Ω × (Fin m → Ω) => (S ∪ T)ᶜ.indicator (fun _ => (1:ℝ)) p.1 *
      gTwo S T F (fun x y => f x * g y) p.2 :=
    (((BM.const 1).indicator (hS.union hT).compl).comp measurable_fst).mul ((BM.gTwo hS hT hF hH).comp measurable_snd)
  rw [integral_add (((h1.add h2).add h3).integrable _) (h4.integrable _),
    integral_add ((h1.add h2).integrable _) (h3.integrable _),
    integral_add (h1.integrable _) (h2.integrable _), integral_prod_mul, integral_prod_mul, integral_prod_mul,
    integral_indicator_one P (hS.union hT).compl, integral_indicator (hS.diff hT), integral_indicator (hT.diff hS),
    integral_fun_fst (fun x => (S ∩ T).indicator F x), integral_indicator (hS.inter hT)]
  simp

/-- The limit of a sequence with `x (m+1) = y m + q * x m`. -/
lemma tendsto_of_rec {x y : ℕ → ℝ} {q z : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) (h : ∀ m, x (m + 1) = y m + q * x m)
    (hy : Tendsto y atTop (𝓝 z)) : Tendsto x atTop (𝓝 (z / (1 - q))) := by
  have hq1 : 0 < 1 - q := by linarith
  rw [Metric.tendsto_atTop] at hy ⊢
  intro ε hε
  set c := z / (1 - q) with hc
  have hcz : c = z + q * c := by rw [hc]; field_simp; ring
  obtain ⟨N, hN⟩ := hy (ε * (1 - q) / 2) (by positivity)
  have hb : ∀ n, |x (N + n) - c| ≤ ε / 2 + q ^ n * |x N - c| := by
    intro n
    induction n with
    | zero => simp; positivity
    | succ n ih =>
      have h1 := hN (N + n) (by omega)
      rw [Real.dist_eq] at h1
      have h2 : x (N + (n + 1)) - c = (y (N + n) - z) + q * (x (N + n) - c) := by
        rw [← add_assoc, h]; linear_combination -hcz
      rw [h2]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hq0, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left ih hq0]
  have h3 : Tendsto (fun n : ℕ => q ^ n * |x N - c|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).mul_const |x N - c|
  obtain ⟨n₀, hn₀⟩ := (h3.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity))).exists_forall_of_atTop
  refine ⟨N + n₀, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
  rw [Real.dist_eq]
  have := hb k
  have h5 := hn₀ k (by omega)
  linarith

lemma tendsto_geom {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    Tendsto (fun m : ℕ => ∑ j ∈ Finset.range m, (1 - t) ^ j) atTop (𝓝 (1 / t)) := by
  have := (hasSum_geometric_of_lt_one (r := 1 - t) (by linarith) (by linarith)).tendsto_sum_nat
  simpa using this

lemma tendsto_mean_gOne {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ} (hf : BM f) (h0 : 0 < P.real S) :
    Tendsto (fun m : ℕ => ∫ X, gOne S f X ∂(Measure.pi fun _ : Fin m => P)) atTop
      (𝓝 ((∫ x in S, f x ∂P) / P.real S)) := by
  simp_rw [mean_gOne P hS hf]
  have := (tendsto_geom h0 measureReal_le_one).mul_const (∫ x in S, f x ∂P)
  convert this using 2
  ring

/-- The limit of the mean value for two sets. -/
lemma tendsto_mean_gTwo {S T : Set Ω} (hS : MeasurableSet S) (hT : MeasurableSet T) {F f g : Ω → ℝ} (hF : BM F) (hf : BM f)
    (hg : BM g) (h0 : 0 < P.real S) (h0' : 0 < P.real T) :
    Tendsto (fun m : ℕ => ∫ X, gTwo S T F (fun x y => f x * g y) X ∂(Measure.pi fun _ : Fin m => P)) atTop
      (𝓝 ((∫ x in S ∩ T, F x ∂P + (∫ x in S \ T, f x ∂P) * ((∫ x in T, g x ∂P) / P.real T)
        + (∫ x in T \ S, g x ∂P) * ((∫ x in S, f x ∂P) / P.real S)) / P.real (S ∪ T))) := by
  have h1 : P.real (S ∪ T)ᶜ = 1 - P.real (S ∪ T) := probReal_compl_eq_one_sub (hS.union hT)
  have h2 : 0 < P.real (S ∪ T) := h0.trans_le (measureReal_mono subset_union_left)
  have := tendsto_of_rec (q := P.real (S ∪ T)ᶜ)
    (x := fun m : ℕ => ∫ X, gTwo S T F (fun x y => f x * g y) X ∂(Measure.pi fun _ : Fin m => P))
    (y := fun m : ℕ => ∫ x in S ∩ T, F x ∂P + (∫ x in S \ T, f x ∂P) * ∫ X, gOne T g X ∂(Measure.pi fun _ : Fin m => P)
        + (∫ x in T \ S, g x ∂P) * ∫ X, gOne S f X ∂(Measure.pi fun _ : Fin m => P))
    measureReal_nonneg (by rw [h1]; linarith)
    (fun m => mean_gTwo_succ P (m := m) hS hT hF hf hg)
    ((tendsto_const_nhds.add ((tendsto_mean_gOne P hT hg h0').const_mul (∫ x in S \ T, f x ∂P))).add
      ((tendsto_mean_gOne P hS hf h0).const_mul (∫ x in T \ S, g x ∂P)))
  rw [h1, sub_sub_cancel] at this
  exact this

/-- The probability that the first copies in `S` and in `T` are different. -/
lemma differ_le {S T : Set Ω} (hS : MeasurableSet S) (hT : MeasurableSet T) (h0 : 0 < P.real S) {c : ℝ}
    (hc : P.real (S \ T) + P.real (T \ S) ≤ c) :
    (Measure.pi fun _ : Fin m => P).real {X | ∃ j, ¬ (first S X j ↔ first T X j)} ≤ c / P.real S := by
  have hc0 : 0 ≤ c := le_trans (by positivity) hc
  induction m with
  | zero => simp; positivity
  | succ m ih =>
    have h1 : (Measure.pi fun _ : Fin (m + 1) => P).real {X | ∃ j, ¬ (first S X j ↔ first T X j)} ≤
        P.real (S \ T ∪ T \ S) + P.real Sᶜ * (Measure.pi fun _ : Fin m => P).real {X | ∃ j, ¬ (first S X j ↔ first T X j)} := by
      rw [← integral_indicator_one _ (measurableSet_differ hS hT), integral_pi_succ,
        ← integral_indicator_one _ (measurableSet_differ hS hT), ← integral_indicator_one P hS.compl,
        ← integral_indicator_one P ((hS.diff hT).union (hT.diff hS)), ← integral_prod_mul]
      have b1 : BM fun p : Ω × (Fin m → Ω) => (S \ T ∪ T \ S).indicator (fun _ => (1:ℝ)) p.1 :=
        ((BM.const 1).indicator ((hS.diff hT).union (hT.diff hS))).comp measurable_fst
      have b2 : BM fun p : Ω × (Fin m → Ω) => Sᶜ.indicator (fun _ => (1:ℝ)) p.1 *
          {X : Fin m → Ω | ∃ j, ¬ (first S X j ↔ first T X j)}.indicator (fun _ => (1:ℝ)) p.2 :=
        (((BM.const 1).indicator hS.compl).comp measurable_fst).mul
          (((BM.const 1).indicator (measurableSet_differ hS hT)).comp measurable_snd)
      have e1 : ∫ x, (S \ T ∪ T \ S).indicator (fun _ => (1:ℝ)) x ∂P =
          ∫ p : Ω × (Fin m → Ω), (S \ T ∪ T \ S).indicator (fun _ => (1:ℝ)) p.1 ∂(P.prod (Measure.pi fun _ : Fin m => P)) := by
        rw [integral_fun_fst (fun x => (S \ T ∪ T \ S).indicator (fun _ => (1:ℝ)) x)]; simp
      rw [e1, ← integral_add (b1.integrable _) (b2.integrable _)]
      have hcons : Measurable fun p : Ω × (Fin m → Ω) => (Fin.cons p.1 p.2 : Fin (m + 1) → Ω) := by
        refine measurable_pi_iff.2 fun j => ?_
        refine Fin.cases ?_ (fun j => ?_) j
        · simpa using measurable_fst
        · simpa [Function.comp_def] using (measurable_pi_apply (X := fun _ : Fin m => Ω) j).comp (measurable_snd (α := Ω))
      refine integral_mono ((((BM.const 1).indicator (measurableSet_differ hS hT)).comp hcons).integrable _)
        ((b1.add b2).integrable _) fun p => ?_
      have n1 : ∀ x, 0 ≤ (S \ T ∪ T \ S).indicator (fun _ => (1:ℝ)) x := fun x =>
        indicator_nonneg (fun _ _ => zero_le_one) x
      have n2 : ∀ x, 0 ≤ Sᶜ.indicator (fun _ => (1:ℝ)) x := fun x => indicator_nonneg (fun _ _ => zero_le_one) x
      have n3 : ∀ X, 0 ≤ {X : Fin m → Ω | ∃ j, ¬ (first S X j ↔ first T X j)}.indicator (fun _ => (1:ℝ)) X := fun X =>
        indicator_nonneg (fun _ _ => zero_le_one) X
      by_cases h : ∃ j, ¬ (first S (Fin.cons p.1 p.2 : Fin (m + 1) → Ω) j ↔ first T (Fin.cons p.1 p.2 : Fin (m + 1) → Ω) j)
      · simp only
        rw [indicator_of_mem (show _ ∈ {X : Fin (m + 1) → Ω | ∃ j, ¬ (first S X j ↔ first T X j)} from h)]
        rcases differ_cons S T p.1 p.2 h with h2 | ⟨h2, h3⟩
        · rw [indicator_of_mem h2]
          have := mul_nonneg (n2 p.1) (n3 p.2)
          linarith
        · rw [indicator_of_mem (show p.1 ∈ Sᶜ from h2),
            indicator_of_mem (show p.2 ∈ {X : Fin m → Ω | ∃ j, ¬ (first S X j ↔ first T X j)} from h3)]
          have := n1 p.1
          linarith
      · simp only
        rw [indicator_of_notMem (show _ ∉ {X : Fin (m + 1) → Ω | ∃ j, ¬ (first S X j ↔ first T X j)} from h)]
        have := mul_nonneg (n2 p.1) (n3 p.2)
        have := n1 p.1
        linarith
    have h2 : P.real (S \ T ∪ T \ S) ≤ c := (measureReal_union_le _ _).trans hc
    have h3 : 0 ≤ P.real Sᶜ := measureReal_nonneg
    calc _ ≤ c + P.real Sᶜ * (c / P.real S) := h1.trans (add_le_add h2 (mul_le_mul_of_nonneg_left ih h3))
      _ = c / P.real S := by rw [probReal_compl_eq_one_sub hS]; field_simp; ring

end Copies

end VdW.Glue
