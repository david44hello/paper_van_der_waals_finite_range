-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.Pots

/-!
# The attraction between two blocks in terms of the numbers of points
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace VdW.Lower

variable {d : ℕ}

/-! ## The oscillation of `J` on small cubes -/

/-- The half open cube with side `δ` and center `δ k`. -/
noncomputable def mcube (δ : ℝ) (k : Site d) : Set (Pt d) := rect (fun i => δ * k i - δ / 2) (fun _ => δ)

/-- The closed cube with center `δ k` and half side `δ`. -/
def clCube (δ : ℝ) (k : Site d) : Set (Pt d) := {x | ∀ i, |x i - δ * k i| ≤ δ}

/-- The oscillation of `J` on the closed cube with center `δ k` and half side `δ`. -/
noncomputable def osc (J : Pt d → ℝ) (δ : ℝ) (k : Site d) : ℝ :=
  sSup (J '' clCube δ k) - sInf (J '' clCube δ k)

/-- The index of the half open cube that contains `x`. -/
noncomputable def idx (δ : ℝ) (x : Pt d) : Site d := fun i => ⌊x i / δ + 1 / 2⌋

lemma measurableSet_mcube (δ : ℝ) (k : Site d) : MeasurableSet (mcube δ k) := measurableSet_rect _ _

lemma mem_mcube {δ : ℝ} (hδ : 0 < δ) {k : Site d} {x : Pt d} : x ∈ mcube δ k ↔ idx δ x = k := by
  simp only [mcube, rect, Set.mem_pi, mem_univ, forall_true_left, mem_Ico, funext_iff, idx, Int.floor_eq_iff]
  refine forall_congr' fun i => ?_
  have e : x i = x i / δ * δ := by field_simp
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · rw [← sub_le_iff_le_add, le_div_iff₀ hδ]; nlinarith
    · have : x i / δ < k i + 1 / 2 := by rw [div_lt_iff₀ hδ]; nlinarith
      linarith
  · rintro ⟨h1, h2⟩
    rw [e]
    constructor <;> nlinarith

lemma volume_mcube {δ : ℝ} (hδ : 0 < δ) (k : Site d) : volume (mcube δ k) = ENNReal.ofReal (δ ^ d) := by
  have := volume_cube (d := d) (fun i => δ * k i - δ / 2) hδ.le
  exact this

lemma measureReal_mcube {δ : ℝ} (hδ : 0 < δ) (k : Site d) : volume.real (mcube δ k) = δ ^ d := by
  rw [measureReal_def, volume_mcube hδ, ENNReal.toReal_ofReal (by positivity)]

lemma mcube_subset {δ : ℝ} (hδ : 0 < δ) (k : Site d) : mcube δ k ⊆ clCube δ k := by
  intro x hx i
  have := hx i (mem_univ i)
  simp only [mem_Ico] at this
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

lemma measurable_idx (δ : ℝ) : Measurable (idx δ : Pt d → Site d) :=
  measurable_pi_iff.2 fun i => Int.measurable_floor.comp
    (((measurable_pi_apply (X := fun _ : Fin d => ℝ) i).div_const _).add_const _)

lemma sum_mcube_le {δ : ℝ} (hδ : 0 < δ) {f : Pt d → ℝ} (hf : Integrable f) (hf0 : ∀ x, 0 ≤ f x)
    (F : Finset (Site d)) : ∑ k ∈ F, ∫ x in mcube δ k, f x ≤ ∫ x, f x := by
  rw [← integral_biUnion_finset F (fun k _ => measurableSet_mcube δ k) ?_ fun k _ => hf.integrableOn]
  · exact setIntegral_le_integral hf (Eventually.of_forall hf0)
  · intro k _ k' _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    exact hne (((mem_mcube hδ).1 hx).symm.trans ((mem_mcube hδ).1 hx'))

section Osc

variable {J : Pt d → ℝ} {B : ℝ}

lemma center_mem {δ : ℝ} (hδ : 0 < δ) (k : Site d) : (fun i => δ * k i : Pt d) ∈ clCube δ k := by
  intro i; simp [hδ.le]

lemma bddAbove_img (hB : ∀ x, J x ≤ B) (S : Set (Pt d)) : BddAbove (J '' S) :=
  ⟨B, by rintro _ ⟨x, _, rfl⟩; exact hB x⟩

lemma bddBelow_img (h0 : ∀ x, 0 ≤ J x) (S : Set (Pt d)) : BddBelow (J '' S) :=
  ⟨0, by rintro _ ⟨x, _, rfl⟩; exact h0 x⟩

lemma osc_nonneg (h0 : ∀ x, 0 ≤ J x) (hB : ∀ x, J x ≤ B) {δ : ℝ} (hδ : 0 < δ) (k : Site d) :
    0 ≤ osc J δ k := by
  have h1 := le_csSup (bddAbove_img hB _) (mem_image_of_mem J (center_mem hδ k))
  have h2 := csInf_le (bddBelow_img h0 _) (mem_image_of_mem J (center_mem hδ k))
  unfold osc; linarith

/-- If `J` differs from `c` by at most `η` on the cube, then the oscillation is at most `2 η`. -/
lemma osc_le {δ : ℝ} (hδ : 0 < δ) (k : Site d) {c η : ℝ} (h : ∀ x ∈ clCube δ k, |J x - c| ≤ η) :
    osc J δ k ≤ 2 * η := by
  have hne : (J '' clCube δ k).Nonempty := ⟨_, mem_image_of_mem J (center_mem hδ k)⟩
  have h1 : sSup (J '' clCube δ k) ≤ c + η := by
    refine csSup_le hne ?_
    rintro _ ⟨x, hx, rfl⟩
    linarith [(abs_le.1 (h x hx)).2]
  have h2 : c - η ≤ sInf (J '' clCube δ k) := by
    refine le_csInf hne ?_
    rintro _ ⟨x, hx, rfl⟩
    linarith [(abs_le.1 (h x hx)).1]
  unfold osc; linarith

/-- The mean value of `J` in a cube differs from the values of `J` at most by the oscillation. -/
lemma abs_sub_mean_le (hJ : Integrable J) (h0 : ∀ x, 0 ≤ J x) (hB : ∀ x, J x ≤ B) {δ : ℝ} (hδ : 0 < δ)
    (k : Site d) {x : Pt d} (hx : x ∈ clCube δ k) : |J x - jj J δ k / δ ^ d| ≤ osc J δ k := by
  have hpos : 0 < δ ^ d := by positivity
  have hfin : volume (mcube δ k) ≠ ∞ := by rw [volume_mcube hδ]; exact ENNReal.ofReal_ne_top
  have h1 : jj J δ k ≤ sSup (J '' clCube δ k) * δ ^ d := by
    calc jj J δ k ≤ ∫ _x in mcube δ k, sSup (J '' clCube δ k) :=
          setIntegral_mono_on hJ.integrableOn (integrableOn_const hfin) (measurableSet_mcube δ k)
            fun y hy => le_csSup (bddAbove_img hB _) (mem_image_of_mem J (mcube_subset hδ k hy))
      _ = _ := by rw [setIntegral_const, measureReal_mcube hδ, smul_eq_mul, mul_comm]
  have h2 : sInf (J '' clCube δ k) * δ ^ d ≤ jj J δ k := by
    calc sInf (J '' clCube δ k) * δ ^ d = ∫ _x in mcube δ k, sInf (J '' clCube δ k) := by
          rw [setIntegral_const, measureReal_mcube hδ, smul_eq_mul, mul_comm]
      _ ≤ jj J δ k :=
          setIntegral_mono_on (integrableOn_const hfin) hJ.integrableOn (measurableSet_mcube δ k)
            fun y hy => csInf_le (bddBelow_img h0 _) (mem_image_of_mem J (mcube_subset hδ k hy))
  rw [← div_le_iff₀ hpos] at h1
  rw [← le_div_iff₀ hpos] at h2
  have h3 := le_csSup (bddAbove_img hB _) (mem_image_of_mem J hx)
  have h4 := csInf_le (bddBelow_img h0 _) (mem_image_of_mem J hx)
  rw [abs_le]; unfold osc; constructor <;> linarith

lemma jj_nonneg (h0 : ∀ x, 0 ≤ J x) (δ : ℝ) (k : Site d) : 0 ≤ jj J δ k :=
  integral_nonneg fun x => h0 x

lemma jj_le (hJ : Integrable J) (hB : ∀ x, J x ≤ B) {δ : ℝ} (hδ : 0 < δ) (k : Site d) :
    jj J δ k ≤ B * δ ^ d := by
  have hfin : volume (mcube δ k) ≠ ∞ := by rw [volume_mcube hδ]; exact ENNReal.ofReal_ne_top
  calc jj J δ k ≤ ∫ _x in mcube δ k, B :=
        setIntegral_mono_on hJ.integrableOn (integrableOn_const hfin) (measurableSet_mcube δ k)
          fun y _ => hB y
    _ = _ := by rw [setIntegral_const, measureReal_mcube hδ, smul_eq_mul, mul_comm]

end Osc

/-- The sum of the oscillations, as an integral, tends to zero. -/
lemma tendsto_osc {J : Pt d → ℝ} (hJ : IsLongForce J) :
    Tendsto (fun δ : ℝ => ∫ x : Pt d, osc J δ (idx δ x)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B, hB⟩ := hJ.bounded
  have hB0 : 0 ≤ B := (hJ.nonneg 0).trans (hB 0)
  have h0 : (0:ℝ) = ∫ _x : Pt d, (0:ℝ) := by simp
  conv => arg 3; rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence
    ((Set.univ.pi fun _ : Fin d => Icc (-3 : ℝ) 3).indicator fun _ => 2 * B) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun δ => ?_
    exact ((measurable_of_countable (osc J δ)).comp (measurable_idx δ)).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with δ hδ
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (osc_nonneg hJ.nonneg hB hδ.1 _)]
    by_cases hx : x ∈ Set.univ.pi fun _ : Fin d => Icc (-3 : ℝ) 3
    · rw [indicator_of_mem hx]
      refine osc_le hδ.1 _ (c := 0) fun y _ => ?_
      rw [sub_zero, abs_of_nonneg (hJ.nonneg y)]; exact hB y
    · rw [indicator_of_notMem hx]
      have := osc_le (J := J) hδ.1 (idx δ x) (c := 0) (η := 0) fun y hy => ?_
      · simpa using this
      rw [sub_zero, hJ.support y, abs_zero]
      intro hy1
      apply hx
      intro i _
      have h2 := hy1 i (mem_univ i)
      have h3 := abs_le.1 (hy i)
      have h4 := ((mem_mcube hδ.1).2 rfl : x ∈ mcube δ (idx δ x)) i (mem_univ i)
      simp only [mem_Ico, mem_Icc] at h2 h4 ⊢
      constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, hδ.1, hδ.2]
  · refine (integrable_indicator_iff (MeasurableSet.univ_pi fun _ => measurableSet_Icc)).2 ?_
    exact integrableOn_const (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top.ne
  · filter_upwards [hJ.continuous_ae] with x hx
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨ρ, hρ, hc⟩ := Metric.continuousAt_iff.1 hx (η / 3) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < ρ / 2 by positivity)] with δ hδ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (osc_nonneg hJ.nonneg hB hδ.1 _)]
    refine lt_of_le_of_lt (osc_le hδ.1 _ (c := J x) (η := η / 3) fun y hy => ?_) (by linarith)
    rw [← Real.dist_eq]
    refine (hc ?_).le
    refine (dist_pi_lt_iff hρ).2 fun i => ?_
    have h3 := abs_le.1 (hy i)
    have h4 := ((mem_mcube hδ.1).2 rfl : x ∈ mcube δ (idx δ x)) i (mem_univ i)
    simp only [mem_Ico] at h4
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, hδ.1, hδ.2]

lemma sum_osc_le {J : Pt d → ℝ} (hJ : IsLongForce J) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (F : Finset (Site d)) :
    ∑ k ∈ F, δ ^ d * osc J δ k ≤ ∫ x : Pt d, osc J δ (idx δ x) := by
  obtain ⟨B, hB⟩ := hJ.bounded
  have hint : Integrable fun x : Pt d => osc J δ (idx δ x) := by
    have hm : Measurable fun x : Pt d => osc J δ (idx δ x) :=
      (measurable_of_countable (osc J δ)).comp (measurable_idx δ)
    have h1 : IntegrableOn (fun x : Pt d => osc J δ (idx δ x)) (Set.univ.pi fun _ : Fin d => Icc (-3 : ℝ) 3) := by
      refine Measure.integrableOn_of_bounded (M := 2 * B) ?_ hm.aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      · exact (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top.ne
      · rw [Real.norm_of_nonneg (osc_nonneg hJ.nonneg hB hδ _)]
        refine osc_le hδ _ (c := 0) fun y _ => ?_
        rw [sub_zero, abs_of_nonneg (hJ.nonneg y)]; exact hB y
    refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 h1
    by_contra hx3
    apply hx
    refine le_antisymm ?_ (osc_nonneg hJ.nonneg hB hδ _)
    have := osc_le (J := J) hδ (idx δ x) (c := 0) (η := 0) fun y hy => ?_
    · simpa using this
    rw [sub_zero, hJ.support y, abs_zero]
    intro hy1
    apply hx3
    intro i _
    have h2 := hy1 i (mem_univ i)
    have h3 := abs_le.1 (hy i)
    have h4 := ((mem_mcube hδ).2 rfl : x ∈ mcube δ (idx δ x)) i (mem_univ i)
    simp only [mem_Ico, mem_Icc] at h2 h4 ⊢
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  refine le_trans (le_of_eq ?_) (sum_mcube_le hδ hint (fun x => osc_nonneg hJ.nonneg hB hδ _) F)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [setIntegral_congr_fun (g := fun _ => osc J δ k) (measurableSet_mcube δ k), setIntegral_const,
    measureReal_mcube hδ, smul_eq_mul]
  intro x hx
  simp only [(mem_mcube hδ).1 hx]

/-! ## The energy between two blocks -/

/-- A block with side `l ≥ 1` has at most `(d+3)^d l^d` points. -/
lemma num_le {l : ℝ} (hl : 1 ≤ l) (X : Conf d) (b : Site d) : num l X b ≤ ((d:ℝ) + 3) ^ d * l ^ d := by
  refine (card_ptsIn_rect (HC_core X) (corner l b) (fun _ => l) fun _ => by linarith).trans ?_
  rw [cellBound, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) d

lemma num_nonneg (l : ℝ) (X : Conf d) (b : Site d) : 0 ≤ num l X b := Nat.cast_nonneg _

/-- The error of the block approximation. -/
lemma block_err {J : Pt d → ℝ} (hJ : IsLongForce J) {B : ℝ} (hB : ∀ x, J x ≤ B) {l r γ : ℝ} (hl : 1 ≤ l)
    (hr : 1 ≤ r) (hγ : 0 < γ) (X Y : Conf d) (b k : Site d) :
    |eb (kac J γ) l X Y b (b + k) - l ^ d * jj J (l * γ) k * nn l r X b * nn l r Y (b + k)| ≤
      l ^ d * ((((d:ℝ) + 3) ^ d) ^ 2 * ((l * γ) ^ d * osc J (l * γ) k)
        + (((d:ℝ) + 3) ^ d) ^ 2 * (2 * d * r / l) * jj J (l * γ) k
        + if k = 0 then ((d:ℝ) + 3) ^ d * B * γ ^ d else 0) := by
  classical
  have hl0 : 0 < l := by linarith
  have hB0 : 0 ≤ B := (hJ.nonneg 0).trans (hB 0)
  set δ := l * γ with hδd
  have hδ : 0 < δ := by positivity
  set A : ℝ := ((d:ℝ) + 3) ^ d with hA
  have hA0 : 0 ≤ A := by positivity
  set S := ptsIn (core X) (blk l b) with hS
  set S' := ptsIn (core Y) (blk l (b + k)) with hS'
  have hN : num l X b = (S.card : ℝ) := rfl
  have hN' : num l Y (b + k) = (S'.card : ℝ) := rfl
  have hNA := num_le hl X b
  have hNA' := num_le hl Y (b + k)
  have hN0 := num_nonneg l X b
  have hN0' := num_nonneg l Y (b + k)
  have hosc := osc_nonneg hJ.nonneg hB hδ k
  have hj0 := jj_nonneg hJ.nonneg δ k
  have hjB := jj_le hJ.integrable hB hδ k
  set m := jj J δ k / δ ^ d with hm
  have hm0 : 0 ≤ m := by positivity
  have hmB : m ≤ B := by rw [hm, div_le_iff₀ (by positivity)]; exact hjB
  have hγd : 0 < γ ^ d := by positivity
  have hld : 0 < l ^ d := by positivity
  -- each pair
  have hpair : ∀ x ∈ S, ∀ y ∈ S', |(if x = y then 0 else kac J γ (x - y)) - γ ^ d * m|
      ≤ γ ^ d * osc J δ k + if x = y then γ ^ d * B else 0 := by
    intro x hx y hy
    split_ifs with hxy
    · rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      have : γ ^ d * m ≤ γ ^ d * B := by gcongr
      have : 0 ≤ γ ^ d * osc J δ k := by positivity
      linarith
    · rw [add_zero, kac, ← mul_sub, abs_mul, abs_of_pos hγd]
      refine mul_le_mul_of_nonneg_left ?_ hγd.le
      have e : J (γ • (x - y)) = J (γ • (y - x)) := by rw [← hJ.even, ← smul_neg, neg_sub]
      rw [e]
      refine abs_sub_mean_le hJ.integrable hJ.nonneg hB hδ k fun i => ?_
      have h1 := (mem_of_mem_ptsIn hx).2 i (mem_univ i)
      have h2 := (mem_of_mem_ptsIn hy).2 i (mem_univ i)
      simp only [corner, mem_Ico, Pi.add_apply, Int.cast_add] at h1 h2
      have e2 : (γ • (y - x)) i - δ * k i = γ * (y i - x i - l * k i) := by
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hδd]; ring
      rw [e2, abs_mul, abs_of_pos hγ, hδd, mul_comm l γ]
      refine mul_le_mul_of_nonneg_left ?_ hγ.le
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hsum : |eb (kac J γ) l X Y b (b + k) - S.card * S'.card * (γ ^ d * m)| ≤
      S.card * S'.card * (γ ^ d * osc J δ k) + if k = 0 then S.card * (γ ^ d * B) else 0 := by
    have e1 : eb (kac J γ) l X Y b (b + k) - S.card * S'.card * (γ ^ d * m)
        = ∑ x ∈ S, ∑ y ∈ S', ((if x = y then 0 else kac J γ (x - y)) - γ ^ d * m) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [eb, cross, ← hS, ← hS']
      ring
    rw [e1]
    calc |∑ x ∈ S, ∑ y ∈ S', ((if x = y then 0 else kac J γ (x - y)) - γ ^ d * m)|
        ≤ ∑ x ∈ S, ∑ y ∈ S', (γ ^ d * osc J δ k + if x = y then γ ^ d * B else 0) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => hpair x hx y hy)
      _ = S.card * S'.card * (γ ^ d * osc J δ k) + ∑ x ∈ S, if x ∈ S' then γ ^ d * B else 0 := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq]
          ring
      _ ≤ _ := by
          refine add_le_add le_rfl ?_
          split_ifs with hk
          · calc ∑ x ∈ S, (if x ∈ S' then γ ^ d * B else 0) ≤ ∑ _x ∈ S, γ ^ d * B := by
                  refine Finset.sum_le_sum fun x _ => ?_
                  split_ifs
                  · exact le_rfl
                  · positivity
              _ = _ := by simp
          · refine le_of_eq (Finset.sum_eq_zero fun x hx => if_neg fun hx' => ?_)
            have := corner_gap (l := l) hl0 (b := b) (b' := b + k) (by simpa using hk)
              (mem_of_mem_ptsIn hx).2 (mem_of_mem_ptsIn hx').2
            simp at this
  -- the volume factor
  set N := num l X b with hNd
  set N' := num l Y (b + k) with hNd'
  rw [← hN, ← hN'] at hsum
  have hδl : δ ^ d = l ^ d * γ ^ d := by rw [hδd, mul_pow]
  have e3 : γ ^ d * m = jj J δ k / l ^ d := by rw [hm, hδl]; field_simp
  have hNN : N * N' ≤ A ^ 2 * (l ^ d) ^ 2 := by
    calc N * N' ≤ (A * l ^ d) * (A * l ^ d) := by gcongr
      _ = _ := by ring
  set q : ℝ := (l / (l + r)) ^ (2 * d) with hq
  have hlr : 0 < l + r := by linarith
  have hq1 : 1 - q ≤ 2 * d * r / l := by
    have h1 : -2 ≤ l / (l + r) - 1 := by
      have : 0 ≤ l / (l + r) := by positivity
      linarith
    have h2 := one_add_mul_le_pow h1 (2 * d)
    rw [add_sub_cancel] at h2
    have h3 : l / (l + r) - 1 = -(r / (l + r)) := by field_simp; ring
    have h4 : r / (l + r) ≤ r / l := by gcongr; linarith
    rw [h3] at h2
    push_cast at h2
    have h5 : 2 * (d:ℝ) * (r / (l + r)) ≤ 2 * d * (r / l) := by gcongr
    have h6 : 2 * (d:ℝ) * r / l = 2 * d * (r / l) := by ring
    rw [h6]; linarith
  have hq2 : 0 ≤ 1 - q := by
    have : q ≤ 1 := pow_le_one₀ (by positivity) (by rw [div_le_one hlr]; linarith)
    linarith
  have e4 : l ^ d * jj J δ k * nn l r X b * nn l r Y (b + k) = N * N' * (jj J δ k / l ^ d) * q := by
    rw [nn, nn, ← hNd, ← hNd', hq, div_pow, pow_mul, pow_mul, ← pow_mul (l + r), ← pow_mul l, mul_comm 2 d, pow_mul, pow_mul]
    field_simp
  rw [e4]
  rw [e3] at hsum
  have h7 : |N * N' * (jj J δ k / l ^ d) - N * N' * (jj J δ k / l ^ d) * q|
      ≤ l ^ d * (A ^ 2 * (2 * d * r / l) * jj J δ k) := by
    have e5 : N * N' * (jj J δ k / l ^ d) - N * N' * (jj J δ k / l ^ d) * q
        = N * N' * (jj J δ k / l ^ d) * (1 - q) := by ring
    rw [e5, abs_of_nonneg (by positivity)]
    calc N * N' * (jj J δ k / l ^ d) * (1 - q)
        ≤ A ^ 2 * (l ^ d) ^ 2 * (jj J δ k / l ^ d) * (2 * d * r / l) := by gcongr
      _ = _ := by field_simp
  have h8 : N * N' * (γ ^ d * osc J δ k) ≤ l ^ d * (A ^ 2 * (δ ^ d * osc J δ k)) := by
    calc N * N' * (γ ^ d * osc J δ k) ≤ A ^ 2 * (l ^ d) ^ 2 * (γ ^ d * osc J δ k) := by gcongr
      _ = _ := by rw [hδl]; ring
  have h9 : (if k = 0 then N * (γ ^ d * B) else 0) ≤ l ^ d * (if k = 0 then A * B * γ ^ d else 0) := by
    split_ifs
    · calc N * (γ ^ d * B) ≤ A * l ^ d * (γ ^ d * B) := by gcongr
        _ = _ := by ring
    · simp
  have h10 := abs_sub_le (eb (kac J γ) l X Y b (b + k)) (N * N' * (jj J δ k / l ^ d))
    (N * N' * (jj J δ k / l ^ d) * q)
  calc _ ≤ _ := h10
    _ ≤ _ := add_le_add hsum h7
    _ ≤ l ^ d * (A ^ 2 * (δ ^ d * osc J δ k)) + l ^ d * (if k = 0 then A * B * γ ^ d else 0)
        + l ^ d * (A ^ 2 * (2 * d * r / l) * jj J δ k) := by gcongr
    _ = _ := by ring

end VdW.Lower

namespace VdW

open Lower

/-- The attraction between two blocks is `l^d j_k n n'` up to an error whose sum over `k` is small. -/
theorem blockApprox (d : ℕ) : BlockApprox d := by
  intro hd J r hJ hr ε hε
  obtain ⟨B, hB⟩ := hJ.bounded
  have hB0 : 0 ≤ B := (hJ.nonneg 0).trans (hB 0)
  set A : ℝ := ((d:ℝ) + 3) ^ d with hA
  have hA0 : 0 < A := by positivity
  set α := ∫ x, J x with hα
  have hα0 : 0 < α := hJ.integral_pos
  have h1 := (Metric.tendsto_nhds.1 (tendsto_osc hJ)) (ε / (3 * A ^ 2)) (by positivity)
  obtain ⟨δ₁, hδ₁, h2⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1 h1
  have hδ₁' : 0 < δ₁ := hδ₁
  set δ₀ := min (min δ₁ 1) (ε / (3 * (A * B + 1))) with hδ₀
  have hAB : 0 ≤ A * B := by positivity
  have hδ₀pos : 0 < δ₀ := lt_min (lt_min hδ₁' one_pos) (by positivity)
  set l₀ := max 1 (A ^ 2 * (2 * d * r) * α * 3 / ε) with hl₀
  refine ⟨δ₀, hδ₀pos, l₀, le_max_left _ _, fun l γ hl hγ hlγ => ?_⟩
  have hl1 : 1 ≤ l := (le_max_left _ _).trans hl
  have hl0 : 0 < l := by linarith
  have hδpos : 0 < l * γ := by positivity
  have hδ1 : l * γ ≤ δ₁ := hlγ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ2 : l * γ ≤ 1 := hlγ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγδ : γ ≤ l * γ := by nlinarith
  have hγ3 : γ ≤ ε / (3 * (A * B + 1)) := hγδ.trans (hlγ.trans (min_le_right _ _))
  refine ⟨_, fun k => ?_, fun D => ?_, fun X Y b k => block_err hJ hB hl1 hr hγ X Y b k⟩
  · have h3 := osc_nonneg hJ.nonneg hB hδpos k
    have h4 := jj_nonneg hJ.nonneg (l * γ) k
    have : 0 ≤ if k = 0 then ((d:ℝ) + 3) ^ d * B * γ ^ d else 0 := by split_ifs <;> positivity
    positivity
  · have h3 : ∑ k ∈ near d D, (l * γ) ^ d * osc J (l * γ) k ≤ ε / (3 * A ^ 2) := by
      refine (sum_osc_le hJ hδpos hδ2 _).trans ?_
      have := h2 ⟨hδpos, hδ1⟩
      simp only [mem_setOf_eq, Real.dist_eq, sub_zero] at this
      exact (le_abs_self _).trans this.le
    have h4 : ∑ k ∈ near d D, jj J (l * γ) k ≤ α := sum_mcube_le hδpos hJ.integrable hJ.nonneg _
    have h5 : ∑ k ∈ near d D, (if k = 0 then A * B * γ ^ d else 0) ≤ ε / 3 := by
      rw [Finset.sum_ite_eq']
      have h6 : A * B * γ ^ d ≤ ε / 3 := by
        have h7 : γ ^ d ≤ γ := by
          calc γ ^ d ≤ γ ^ 1 := pow_le_pow_of_le_one hγ.le (hγδ.trans hδ2) hd
            _ = γ := pow_one γ
        calc A * B * γ ^ d ≤ (A * B + 1) * γ := by
              have : 0 ≤ γ ^ d := by positivity
              nlinarith
          _ ≤ (A * B + 1) * (ε / (3 * (A * B + 1))) := by gcongr
          _ = ε / 3 := by field_simp
      split_ifs
      · exact h6
      · positivity
    have h6 : A ^ 2 * (2 * d * r / l) * α ≤ ε / 3 := by
      have h7 : A ^ 2 * (2 * d * r) * α * 3 / ε ≤ l := (le_max_right _ _).trans hl
      rw [div_le_iff₀ hε] at h7
      have e : A ^ 2 * (2 * d * r / l) * α = A ^ 2 * (2 * d * r) * α / l := by ring
      rw [e, div_le_iff₀ hl0]; linarith
    have h7 : A ^ 2 * ∑ k ∈ near d D, (l * γ) ^ d * osc J (l * γ) k ≤ ε / 3 := by
      calc _ ≤ A ^ 2 * (ε / (3 * A ^ 2)) := by gcongr
        _ = ε / 3 := by field_simp
    have h8 : A ^ 2 * (2 * d * r / l) * ∑ k ∈ near d D, jj J (l * γ) k ≤ ε / 3 := by
      refine le_trans ?_ h6
      gcongr
    refine le_trans (le_of_eq ?_) ((add_le_add (add_le_add h7 h8) h5).trans (by linarith))
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

end VdW
