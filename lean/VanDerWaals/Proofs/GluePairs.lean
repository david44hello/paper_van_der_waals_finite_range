-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.GlueBlocks

/-!
# Mean energies of pairs of blocks in the glued configuration
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace VdW.Glue

variable {d : ℕ}

/-- The event that the block `b` has the value `i`. -/
def cov (Z : Conf d → Site d → Fin 3) (i : Fin 3) (b : Site d) : Set (Conf d) := {X | Z X b = i}

lemma measurableSet_cov {l : ℝ} {Z : Conf d → Site d → Fin 3} (hZ : Partition l Z) (i : Fin 3) (b : Site d) :
    MeasurableSet (cov Z i b) := hZ.meas b (measurableSet_singleton i)

/-! ## The block quantities in terms of the first copies -/

section First

variable {m : ℕ} (Z : Conf d → Site d → Fin 3) (i : Fin 3) (X : Fin m → Conf d)

lemma own_eq_some (b : Site d) (j : Fin m) : own Z i X b = some j ↔ first (cov Z i b) X j := by
  classical
  unfold own first
  split_ifs with h
  · rw [Option.some_inj, Fin.find_eq_iff]; rfl
  · simp only [reduceCtorEq, false_iff]
    exact fun h1 => h ⟨j, h1.1⟩

lemma glueE_eq (φ J : Pt d → ℝ) (γ l : ℝ) (b b' : Site d) : glueE φ J γ l Z i X b b' =
    gTwo (cov Z i b) (cov Z i b') (fun x => eb (pot φ J γ) l x x b b') (fun x y => -eb (kac J γ) l x y b b') X := by
  classical
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  by_cases h : first (cov Z i b) X j ∧ first (cov Z i b') X j'
  · rw [if_pos h, if_pos (by rwa [own_eq_some, own_eq_some])]
  · rw [if_neg h, if_neg (by rwa [own_eq_some, own_eq_some])]

lemma glueN_eq (l : ℝ) (b : Site d) : glueN l Z i X b = gOne (cov Z i b) (fun x => num l x b) X := by
  classical
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : first (cov Z i b) X j
  · rw [if_pos h, if_pos (by rwa [own_eq_some])]
  · rw [if_neg h, if_neg (by rwa [own_eq_some])]

lemma own_ne_iff (b b' : Site d) :
    own Z i X b ≠ own Z i X b' ↔ ∃ j, ¬ (first (cov Z i b) X j ↔ first (cov Z i b') X j) := by
  rw [ne_eq, Option.ext_iff, not_forall]
  simp only [← own_eq_some]

end First

/-! ## Stationarity -/

section Shift

variable {ω : Measure (Conf d)} {l : ℝ} {Z : Conf d → Site d → Fin 3}

lemma cov_shift (hZ : Partition l Z) (i : Fin 3) (a b : Site d) :
    Conf.shift (-(corner l a)) ⁻¹' cov Z i b = cov Z i (a + b) := by
  ext X; simp only [cov, mem_preimage, mem_setOf_eq, hZ.shift]

lemma setIntegral_shift (hω : IsState ω) (v : Pt d) {A : Set (Conf d)} (hA : MeasurableSet A) {f : Conf d → ℝ} (hf : BM f) :
    ∫ X in Conf.shift v ⁻¹' A, f (X.shift v) ∂ω = ∫ X in A, f X ∂ω := by
  conv_rhs => rw [← hω.invariant v]
  rw [setIntegral_map hA hf.meas.aestronglyMeasurable (measurable_shift v).aemeasurable]

lemma real_shift (hω : IsState ω) (v : Pt d) {A : Set (Conf d)} (hA : MeasurableSet A) :
    ω.real (Conf.shift v ⁻¹' A) = ω.real A := by
  rw [measureReal_def, measureReal_def, (mp_shift hω v).measure_preimage hA.nullMeasurableSet]

lemma real_cov (hω : IsState ω) (hZ : Partition l Z) (i : Fin 3) (b : Site d) : ω.real (cov Z i b) = ω.real (cov Z i 0) := by
  have := cov_shift hZ i b 0
  rw [add_zero] at this
  rw [← this, real_shift hω _ (measurableSet_cov hZ i 0)]

lemma real_cov_diff (hω : IsState ω) (hZ : Partition l Z) (i : Fin 3) (b k : Site d) :
    ω.real (cov Z i b \ cov Z i (b + k)) = ω.real (cov Z i 0 \ cov Z i k) := by
  rw [← real_shift hω (-(corner l b)) ((measurableSet_cov hZ i 0).diff (measurableSet_cov hZ i k)), preimage_diff,
    cov_shift hZ, cov_shift hZ, add_zero]

lemma real_cov_inter (hω : IsState ω) (hZ : Partition l Z) (i : Fin 3) (b b' : Site d) :
    ω.real (cov Z i b ∩ cov Z i b') = ω.real (cov Z i 0) - ω.real (cov Z i b \ cov Z i b') := by
  haveI := hω.prob
  have := measureReal_inter_add_diff (μ := ω) (s := cov Z i b) (measurableSet_cov hZ i b')
  rw [real_cov hω hZ i b] at this
  linarith

lemma real_cov_diff' (hω : IsState ω) (hZ : Partition l Z) (i : Fin 3) (b b' : Site d) :
    ω.real (cov Z i b' \ cov Z i b) = ω.real (cov Z i b \ cov Z i b') := by
  have h1 := real_cov_inter hω hZ i b b'
  have h2 := real_cov_inter hω hZ i b' b
  rw [inter_comm] at h2
  linarith

lemma real_cov_union (hω : IsState ω) (hZ : Partition l Z) (i : Fin 3) (b b' : Site d) :
    ω.real (cov Z i b ∪ cov Z i b') = ω.real (cov Z i 0) + ω.real (cov Z i b \ cov Z i b') := by
  haveI := hω.prob
  have h1 : ω.real (cov Z i b' ∪ cov Z i b \ cov Z i b') = ω.real (cov Z i b') + ω.real (cov Z i b \ cov Z i b') :=
    measureReal_union disjoint_sdiff_right ((measurableSet_cov hZ i b).diff (measurableSet_cov hZ i b'))
  rw [union_diff_self, union_comm, real_cov hω hZ i b'] at h1
  exact h1

variable {m : ℕ}

lemma integral_pi_shift (hω : IsState ω) (v : Pt d) {G : (Fin m → Conf d) → ℝ} (hG : BM G) :
    ∫ X, G (fun j => (X j).shift v) ∂(Measure.pi fun _ : Fin m => ω) = ∫ X, G X ∂(Measure.pi fun _ : Fin m => ω) := by
  haveI := hω.prob
  have h := measurePreserving_pi (fun _ : Fin m => ω) (fun _ : Fin m => ω) (fun _ => mp_shift hω v)
  conv_rhs => rw [← h.map_eq]
  rw [integral_map h.measurable.aemeasurable hG.meas.aestronglyMeasurable]

variable {φ J : Pt d → ℝ} {r γ : ℝ}

lemma BM_glueE (hφ : IsShortForce φ r) (hJ : IsLongForce J) (hγ : 0 < γ) (hl : 2 ≤ l) (hZ : Partition l Z) (i : Fin 3)
    (b b' : Site d) : BM fun X : Fin m → Conf d => glueE φ J γ l Z i X b b' := by
  simp only [glueE_eq]
  exact BM.gTwo (measurableSet_cov hZ i b) (measurableSet_cov hZ i b') (BM_eb_pot hφ hJ hγ hl b b')
    (BM_eb_kac hJ hγ hl b b').neg

lemma BM_glueN (hl : 2 ≤ l) (hZ : Partition l Z) (i : Fin 3) (b : Site d) :
    BM fun X : Fin m → Conf d => glueN l Z i X b := by
  simp only [glueN_eq]
  exact BM.gOne (measurableSet_cov hZ i b) (BM_num hl b)

/-- The mean energy of a pair of blocks depends only on the difference of the blocks. -/
lemma mean_glueE_shift (hω : IsState ω) (hφ : IsShortForce φ r) (hJ : IsLongForce J) (hγ : 0 < γ) (hl : 2 ≤ l)
    (hZ : Partition l Z) (i : Fin 3) (b b' : Site d) :
    ∫ X, glueE φ J γ l Z i X b b' ∂(Measure.pi fun _ : Fin m => ω) =
      ∫ X, glueE φ J γ l Z i X 0 (b' - b) ∂(Measure.pi fun _ : Fin m => ω) := by
  rw [← integral_pi_shift hω (-(corner l b)) (BM_glueE hφ hJ hγ hl hZ i 0 (b' - b))]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  have h1 : ∀ c, own Z i (fun j => (X j).shift (-(corner l b))) c = own Z i X (b + c) := fun c => by
    simp only [own, hZ.shift]
  simp only [glueE, h1, eb_shift, add_zero, add_sub_cancel]

lemma mean_glueN (hω : IsState ω) (hl : 2 ≤ l) (hZ : Partition l Z) (i : Fin 3) (b : Site d) :
    ∫ X, glueN l Z i X b ∂(Measure.pi fun _ : Fin m => ω) =
      (∑ j ∈ Finset.range m, (1 - ω.real (cov Z i 0)) ^ j) * ∫ X in cov Z i 0, num l X 0 ∂ω := by
  haveI := hω.prob
  simp only [glueN_eq]
  rw [mean_gOne ω (measurableSet_cov hZ i b) (BM_num hl b), real_cov hω hZ i b,
    ← setIntegral_shift hω (-(corner l b)) (measurableSet_cov hZ i 0) (BM_num hl 0), cov_shift hZ]
  simp only [num_shift, add_zero]

/-- The mean energy of two blocks at a large distance is zero. -/
lemma mean_glueE_far (hφ : IsShortForce φ r) (hJ : IsLongForce J) (hγ : 0 < γ) (hl : 2 ≤ l) (hrl : r ≤ l) {D : ℕ}
    (hD : 1 / (l * γ) + 1 ≤ D) (i : Fin 3) {k : Site d} (hk : k ∉ near d D) :
    ∫ X, glueE φ J γ l Z i X 0 k ∂(Measure.pi fun _ : Fin m => ω) = 0 := by
  have h0 : ∀ X Y : Conf d, eb (kac J γ) l X Y 0 k = 0 := fun X Y => by
    simpa using eb_kac_eq_zero hJ hγ hl hD X Y (b := 0) hk
  have hD1 : 1 ≤ D := by
    have : (0:ℝ) < 1 / (l * γ) := by positivity
    have : (1:ℝ) ≤ D := by linarith
    exact_mod_cast this
  have h1 : ∀ X Y : Conf d, eb φ l X Y 0 k = 0 := fun X Y => by
    simpa using eb_short_eq_zero hφ hl hrl X Y (b := 0) (fun h => hk (near_mono hD1 h))
  simp only [glueE, eb_pot, h0, h1]
  simp

/-- The probability that a block has a neighbor from another copy. -/
lemma mean_cut (hω : IsState ω) (hZ : Partition l Z) (i : Fin 3) (K : ℕ) (b : Site d) {σ : ℝ} (h0 : 0 < ω.real (cov Z i 0))
    (hσ : ∀ k ∈ near d 1, ω.real (cov Z i 0 \ cov Z i k) ≤ σ) :
    MeasurableSet {X : Fin m → Conf d | isCut Z i K X b} ∧
    (Measure.pi fun _ : Fin m => ω).real {X | isCut Z i K X b} ≤ 3 ^ d * (2 * σ / ω.real (cov Z i 0)) := by
  classical
  haveI := hω.prob
  have hm := measurableSet_cov hZ i
  constructor
  · have : {X : Fin m → Conf d | isCut Z i K X b} = ⋃ b' ∈ (latBox d K).filter (Nb b),
        {X | ∃ j, ¬ (first (cov Z i b) X j ↔ first (cov Z i b') X j)} := by
      ext X; simp only [isCut, own_ne_iff, mem_setOf_eq, mem_iUnion, Finset.mem_filter, exists_prop, and_assoc]
    rw [this]
    exact Finset.measurableSet_biUnion _ fun b' _ => measurableSet_differ (hm b) (hm b')
  · have hsub : {X : Fin m → Conf d | isCut Z i K X b} ⊆ ⋃ k ∈ near d 1,
        {X | ∃ j, ¬ (first (cov Z i b) X j ↔ first (cov Z i (b + k)) X j)} := by
      rintro X ⟨b', -, hn, h⟩
      refine mem_iUnion₂.2 ⟨b' - b, mem_near.2 fun a => ?_, ?_⟩
      · have := hn.2 a
        rw [abs_sub_comm] at this
        simpa using this
      · simpa [own_ne_iff] using h
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
    have h1 : ∀ k ∈ near d 1, (Measure.pi fun _ : Fin m => ω).real
        {X | ∃ j, ¬ (first (cov Z i b) X j ↔ first (cov Z i (b + k)) X j)} ≤ 2 * σ / ω.real (cov Z i 0) := by
      intro k hk
      rw [← real_cov hω hZ i b]
      refine differ_le ω (hm b) (hm (b + k)) (by rw [real_cov hω hZ i b]; exact h0) ?_
      rw [real_cov_diff' hω hZ i b (b + k), real_cov_diff hω hZ]
      linarith [hσ k hk]
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
    rw [nsmul_eq_mul]
    congr 1
    simp [near, Fintype.card_piFinset]

end Shift

/-! ## An upper bound by products -/

/-- The energy of a pair of blocks with the block approximation of the attraction between different copies. -/
lemma glueE_le {m : ℕ} {φ J : Pt d → ℝ} {γ l r : ℝ} {Z : Conf d → Site d → Fin 3} (i : Fin 3) {k : Site d} {e : ℝ} (he : 0 ≤ e)
    (h : k ≠ 0 → ∀ X Y : Conf d, |eb (kac J γ) l X Y 0 k - l ^ d * jj J (l * γ) k * nn l r X 0 * nn l r Y k| ≤ l ^ d * e)
    (X : Fin m → Conf d) :
    glueE φ J γ l Z i X 0 k ≤
      gTwo (cov Z i 0) (cov Z i k) (fun x => eb (pot φ J γ) l x x 0 k)
        (fun x y => -(l ^ d * jj J (l * γ) k * nn l r x 0) * nn l r y k) X
      + l ^ d * e * gTwo (cov Z i 0) (cov Z i k) (fun _ => 0) (fun _ _ => 1 * 1) X := by
  classical
  rw [glueE_eq]
  simp only [gTwo, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => ?_
  by_cases h1 : first (cov Z i 0) X j ∧ first (cov Z i k) X j'
  · simp only [if_pos h1]
    by_cases h2 : j = j'
    · simp [h2]
    · simp only [if_neg h2]
      have hk : k ≠ 0 := by
        rintro rfl; exact h2 (first_unique h1.1 h1.2)
      have := (abs_le.1 (h hk (X j) (X j'))).1
      linarith
  · simp [if_neg h1]

end VdW.Glue
