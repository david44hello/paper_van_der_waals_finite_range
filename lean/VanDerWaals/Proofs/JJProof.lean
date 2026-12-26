-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.Core
public import VanDerWaals.Proofs.GlueBlocks

/-!
# The numbers `j_k` and the mean values with these weights
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace VdW

variable {d : ℕ}

/-- The index of the cube with side `δ` and center in `δ ℤ^d` that contains `x`. -/
noncomputable def idx (δ : ℝ) (x : Pt d) : Site d := fun i => ⌊x i / δ + 1 / 2⌋

lemma measurable_idx (δ : ℝ) : Measurable (idx (d := d) δ) :=
  measurable_pi_iff.2 fun k =>
    Int.measurable_floor.comp (((measurable_pi_apply (X := fun _ : Fin d => ℝ) k).div_const _).add_const _)

lemma mem_rect_iff {δ : ℝ} (hδ : 0 < δ) (k : Site d) (x : Pt d) :
    x ∈ rect (fun i => δ * k i - δ / 2) (fun _ => δ) ↔ idx δ x = k := by
  have h7 : ∀ i, x i = δ * (x i / δ) := fun i => by field_simp
  constructor
  · intro h
    funext i
    have h1 := h i (mem_univ i)
    simp only [mem_Ico] at h1
    refine Int.floor_eq_iff.2 ⟨?_, ?_⟩
    · by_contra h2; rw [not_le] at h2; nlinarith [h7 i]
    · by_contra h2; rw [not_lt] at h2; nlinarith [h7 i]
  · rintro rfl i _
    have h5 := Int.floor_le (x i / δ + 1 / 2)
    have h6 := Int.lt_floor_add_one (x i / δ + 1 / 2)
    have := h7 i
    simp only [idx, mem_Ico]
    constructor <;> nlinarith

lemma idx_add {δ : ℝ} (hδ : 0 < δ) (x : Pt d) (a : Site d) : idx δ (x + corner δ a) = idx δ x + a := by
  funext i
  simp only [idx, corner, Pi.add_apply]
  rw [← Int.floor_add_intCast]
  congr 1
  field_simp
  ring

/-- Points in the support of `J` have a small index. -/
lemma idx_mem_near {δ : ℝ} (hδ : 0 < δ) {D : ℕ} (hD : 1 / δ + 1 ≤ D) {x : Pt d}
    (h1 : x ∈ Set.univ.pi (fun _ : Fin d => Icc (-1 : ℝ) 1)) : idx δ x ∈ near d D := by
  refine Glue.mem_near.2 fun i => abs_le.2 ?_
  have h2 := h1 i (mem_univ i)
  have h3 : x i / δ ≤ 1 / δ := by gcongr; exact h2.2
  have h4 : -(1 / δ) ≤ x i / δ := by rw [← neg_div]; gcongr; exact h2.1
  have h5 := Int.floor_le (x i / δ + 1 / 2)
  have h6 := Int.lt_floor_add_one (x i / δ + 1 / 2)
  simp only [idx]
  constructor
  · have : (-(D : ℤ) : ℝ) < ⌊x i / δ + 1 / 2⌋ + 1 := by push_cast; linarith
    have : -(D : ℤ) < ⌊x i / δ + 1 / 2⌋ + 1 := by exact_mod_cast this
    omega
  · have : (⌊x i / δ + 1 / 2⌋ : ℝ) ≤ (D : ℤ) := by push_cast; linarith
    exact_mod_cast this

/-- The mean value as an integral. -/
lemma sum_jj_mul {J : Pt d → ℝ} (hJ : IsLongForce J) {δ : ℝ} (hδ : 0 < δ) {D : ℕ} (hD : 1 / δ + 1 ≤ D) {N : ℝ}
    {n : Site d → ℝ} (hn : ∀ b, 0 ≤ n b ∧ n b ≤ N) (b : Site d) :
    ∑ k ∈ near d D, jj J δ k * n (b + k) = ∫ x, J x * n (b + idx δ x) := by
  have hm : Measurable fun x : Pt d => n (b + idx δ x) := (measurable_of_countable fun k : Site d => n (b + k)).comp (measurable_idx δ)
  have hi : Integrable fun x => J x * n (b + idx δ x) := by
    refine hJ.integrable.mul_bdd (c := N) hm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hn _).1]; exact (hn _).2
  have e : ∀ k : Site d, jj J δ k * n (b + k)
      = ∫ x in rect (fun i => δ * k i - δ / 2) (fun _ => δ), J x * n (b + idx δ x) := by
    intro k
    rw [jj, ← integral_mul_const]
    refine setIntegral_congr_fun (measurableSet_rect _ _) fun x hx => ?_
    simp only [(mem_rect_iff hδ k x).1 hx]
  simp_rw [e]
  rw [← integral_biUnion_finset _ (fun k _ => measurableSet_rect _ _) ?_ fun k _ => hi.integrableOn]
  · refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    by_contra h0
    have h1 : x ∈ Set.univ.pi (fun _ : Fin d => Icc (-1 : ℝ) 1) := by
      by_contra h2; exact h0 (by rw [hJ.support x h2, zero_mul])
    exact hx (mem_iUnion₂.2 ⟨idx δ x, idx_mem_near hδ hD h1, (mem_rect_iff hδ _ x).2 rfl⟩)
  · intro k _ k' _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    exact hne (((mem_rect_iff hδ k x).1 hx).symm.trans ((mem_rect_iff hδ k' x).1 hx'))

/-- The numbers `j_k` are nonnegative and even, and their sum is the integral of `J`. -/
theorem jjFacts (d : ℕ) : JJFacts d := by
  intro hd J hJ δ hδ
  refine ⟨Glue.jj_nonneg hJ δ, fun k => ?_, fun D hD => ⟨fun k hk => ?_, Glue.sum_jj hJ hδ hD⟩⟩
  · -- reflection
    have h1 := (Measure.measurePreserving_neg (volume : Measure (Pt d))).setIntegral_preimage_emb
      (MeasurableEquiv.neg (Pt d)).measurableEmbedding J (rect (fun i => δ * ((-k) i : ℤ) - δ / 2) (fun _ => δ))
    rw [jj, ← h1, jj]
    simp only [hJ.even]
    refine setIntegral_congr_set ?_
    have h2 : (fun x : Pt d => -x) ⁻¹' rect (fun i => δ * ((-k) i : ℤ) - δ / 2) (fun _ => δ)
        = Set.univ.pi fun i => Ioc (δ * k i - δ / 2) (δ * k i + δ / 2) := by
      ext x
      simp only [rect, mem_preimage, Set.mem_pi, mem_univ, forall_true_left, mem_Ico, Pi.neg_apply, mem_Ioc, Int.cast_neg]
      constructor <;> intro h i <;> have := h i <;> constructor <;> linarith [this.1, this.2]
    have h3 : rect (fun i => δ * (k i : ℝ) - δ / 2) (fun _ => δ)
        = Set.univ.pi fun i => Ico (δ * k i - δ / 2) (δ * k i + δ / 2) := by
      rw [rect]; congr 1; funext i; congr 1; ring
    rw [h2, h3]
    exact (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin d => (volume : Measure ℝ))).trans
      (Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : Fin d => (volume : Measure ℝ))).symm
  · refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    refine hJ.support x fun h => hk ?_
    rw [← (mem_rect_iff hδ k x).1 hx]
    exact idx_mem_near hδ hD h

/-- Translations are continuous in the mean for the long force. -/
lemma tendsto_translation {J : Pt d → ℝ} (hJ : IsLongForce J) :
    Tendsto (fun w : Pt d => ∫ y, |J y - J (y + w)|) (𝓝 0) (𝓝 0) := by
  obtain ⟨B, hB⟩ := hJ.bounded
  have hB0 : 0 ≤ B := (hJ.nonneg 0).trans (hB 0)
  set S : Set (Pt d) := Set.univ.pi fun _ : Fin d => Icc (-2 : ℝ) 2 with hS
  have hSm : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hSv : volume S ≠ ∞ := by rw [hS, volume_pi_pi]; exact ENNReal.prod_ne_top fun k _ => by simp
  have h0 : ∫ _y : Pt d, (0 : ℝ) = 0 := by simp
  rw [← h0]
  refine tendsto_integral_filter_of_dominated_convergence (S.indicator fun _ => B) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun w =>
      ((hJ.measurable.sub (hJ.measurable.comp (measurable_id.add_const w))).abs).aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds (0 : Pt d) one_pos] with w hw
    refine Eventually.of_forall fun y => ?_
    rw [mem_closedBall_zero_iff] at hw
    have h1 : |J y - J (y + w)| ≤ B := abs_sub_le_iff.2
      ⟨by linarith [hB y, hJ.nonneg (y + w)], by linarith [hB (y + w), hJ.nonneg y]⟩
    rw [Real.norm_eq_abs, abs_abs]
    by_cases hy : y ∈ S
    · rwa [indicator_of_mem hy]
    · rw [indicator_of_notMem hy]
      have h2 : ∀ i, |w i| ≤ 1 := fun i => (norm_le_pi_norm w i).trans hw
      have h3 : J y = 0 := hJ.support y fun h => hy fun i hi => by
        have := h i hi; exact ⟨by linarith [this.1], by linarith [this.2]⟩
      have h4 : J (y + w) = 0 := hJ.support _ fun h => hy fun i hi => by
        have h5 := h i hi
        have h6 := abs_le.1 (h2 i)
        rw [Pi.add_apply] at h5
        exact ⟨by linarith [h5.1], by linarith [h5.2]⟩
      rw [h3, h4]; simp
  · exact (integrableOn_const hSv).integrable_indicator hSm
  · filter_upwards [hJ.continuous_ae] with y hy
    have h1 : Tendsto (fun w : Pt d => J (y + w)) (𝓝 0) (𝓝 (J y)) := by
      have : Tendsto (fun w : Pt d => y + w) (𝓝 0) (𝓝 y) := by
        simpa using (tendsto_const_nhds (x := y)).add (tendsto_id (x := 𝓝 (0 : Pt d)))
      exact hy.tendsto.comp this
    simpa using ((tendsto_const_nhds (x := J y)).sub h1).abs

/-- The mean values with the weights `j_k` depend continuously on the block. -/
theorem meanCont (d : ℕ) : MeanCont d := by
  intro hd J hJ N hN ζ hζ
  have h1 := (tendsto_translation hJ).eventually (gt_mem_nhds (show 0 < ζ / (N + 1) by positivity))
  obtain ⟨t, ht, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨min (t / 2) 1, by positivity, min_le_right _ _, fun δ hδ D hD n hn b b' hbb => ?_⟩
  rw [sum_jj_mul hJ hδ hD hn, sum_jj_mul hJ hδ hD hn]
  set w : Pt d := corner δ (b - b') with hw
  have hwt : ‖w‖ < t := by
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_) (half_lt_self ht)
    have := (hbb i).trans (min_le_left _ _)
    rw [hw, corner, Real.norm_eq_abs, abs_mul, abs_of_pos hδ, mul_comm]
    simpa using this
  have hsub : ∫ x, J x * n (b' + idx δ x) = ∫ x, J (x + w) * n (b + idx δ x) := by
    rw [← integral_add_right_eq_self (fun x => J x * n (b' + idx δ x)) w]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hw, idx_add hδ]
    congr 2
    abel
  have hm : Measurable fun x : Pt d => n (b + idx δ x) := (measurable_of_countable fun k : Site d => n (b + k)).comp (measurable_idx δ)
  have hbd : ∀ᵐ x : Pt d, ‖n (b + idx δ x)‖ ≤ N := Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (hn _).1]; exact (hn _).2
  have hiw : Integrable fun x => J (x + w) := hJ.integrable.comp_add_right w
  rw [hsub, ← integral_sub (hJ.integrable.mul_bdd hm.aestronglyMeasurable hbd) (hiw.mul_bdd hm.aestronglyMeasurable hbd)]
  calc |∫ x, (J x * n (b + idx δ x) - J (x + w) * n (b + idx δ x))|
      ≤ ∫ x, |J x * n (b + idx δ x) - J (x + w) * n (b + idx δ x)| := abs_integral_le_integral_abs
    _ ≤ ∫ x, |J x - J (x + w)| * N := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
          ((hJ.integrable.sub hiw).abs.mul_const N) (Eventually.of_forall fun x => ?_)
        simp only [← sub_mul, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_of_nonneg (hn _).1]; exact (hn _).2
    _ = (∫ x, |J x - J (x + w)|) * N := integral_mul_const _ _
    _ ≤ ζ / (N + 1) * N := mul_le_mul_of_nonneg_right (h2 (by simpa using hwt)).le hN
    _ ≤ ζ := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith

end VdW
