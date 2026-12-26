-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.MeansProof

/-!
# Events that are invariant under a lattice, for a state that is ergodic under all translations
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace VdW

variable {d : ℕ}

/-- The shifted configuration depends measurably on the vector and the configuration. -/
lemma measurable_shift_joint : Measurable fun p : Pt d × Conf d => (core p.2).shift p.1 := by
  refine measurable_conf fun B hB => ?_
  have h1 : {p : Pt d × Conf d | (((core p.2).shift p.1).pts ∩ B).Nonempty}
      = ⋃ i : Fin d → ℤ, {p | core p.2 ∈ hit (fl ⁻¹' {i})} ∩ {p | cellPt i (core p.2) + p.1 ∈ B} := by
    ext p
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨x, hx, hxB⟩
      have hx' : x - p.1 ∈ (core p.2).pts := hx
      refine ⟨fl (x - p.1), ⟨x - p.1, hx', rfl⟩, ?_⟩
      rw [cellPt_eq (HC_core _) hx']; simpa using hxB
    · rintro ⟨i, ⟨y, hy, hyi⟩, h⟩
      have hyi' : fl y = i := hyi
      rw [← hyi', cellPt_eq (HC_core _) hy] at h
      exact ⟨y + p.1, by simpa [Conf.shift] using hy, h⟩
  rw [h1]
  refine MeasurableSet.iUnion fun i => MeasurableSet.inter ?_ ?_
  · exact (measurable_core.comp measurable_snd) (measurableSet_hit (measurable_fl (measurableSet_singleton i)))
  · exact (((measurable_cellPt i).comp (measurable_core.comp measurable_snd)).add measurable_fst) hB

/-- A set that is invariant under the lattice `l ℤ^d` has the same volume in all cubes of side `l`. -/
lemma volume_periodic {l : ℝ} (hl : 0 < l) {E : Set (Pt d)} (hE : MeasurableSet E)
    (hper : ∀ (a : Site d) (w : Pt d), w + corner l a ∈ E ↔ w ∈ E) (v : Pt d) :
    volume (E ∩ cube v l) = volume (E ∩ box d l) := by
  have hmem : ∀ (b : Site d) (x : Pt d), x ∈ cube (v - corner l b) l ↔ (fun i => ⌊(x - v) i / l⌋) = -b := by
    intro b x
    rw [← mem_cube_iff_idx hl (-b) (x - v)]
    simp only [cube, rect, Set.mem_pi, mem_univ, forall_true_left, mem_Ico, corner, Pi.sub_apply, Pi.neg_apply, Int.cast_neg]
    constructor <;> intro h i <;> have := h i <;> constructor <;> linarith [this.1, this.2]
  have h1 : E ∩ cube v l = ⋃ b : Site d, (E ∩ cube v l) ∩ cube (corner l b) l := by
    ext x
    simp only [mem_iUnion, mem_inter_iff]
    exact ⟨fun h => ⟨_, h, (mem_cube_iff_idx hl _ x).2 rfl⟩, fun ⟨_, h, _⟩ => h⟩
  have h2 : E ∩ box d l = ⋃ b : Site d, (E ∩ box d l) ∩ cube (v - corner l b) l := by
    ext x
    simp only [mem_iUnion, mem_inter_iff]
    exact ⟨fun h => ⟨-(fun i => ⌊(x - v) i / l⌋), h, (hmem _ x).2 (neg_neg _).symm⟩, fun ⟨_, h, _⟩ => h⟩
  rw [h1, h2, measure_iUnion ?_ ?_, measure_iUnion ?_ ?_]
  · refine tsum_congr fun b => ?_
    rw [← measure_preimage_add_right volume (corner l b) ((E ∩ cube v l) ∩ cube (corner l b) l)]
    congr 1
    ext x
    have e1 : x + corner l b ∈ cube v l ↔ x ∈ cube (v - corner l b) l := by rw [← cube_preimage]; rfl
    have e2 : x + corner l b ∈ cube (corner l b) l ↔ x ∈ box d l := by
      rw [box_eq_cube, ← sub_self (corner l b), ← cube_preimage]; rfl
    simp only [mem_preimage, mem_inter_iff, hper, e1, e2]
    tauto
  · intro b b' hb
    refine Disjoint.mono inter_subset_right inter_subset_right ?_
    rw [Set.disjoint_left]
    intro x hx hx'
    exact hb (neg_injective (((hmem b x).1 hx).symm.trans ((hmem b' x).1 hx')))
  · exact fun b => (hE.inter (measurableSet_box l)).inter (measurableSet_cube _ _)
  · intro b b' hb
    exact Disjoint.mono inter_subset_right inter_subset_right (cube_corner_disjoint hl hb)
  · exact fun b => (hE.inter (measurableSet_cube _ _)).inter (measurableSet_cube _ _)

/-- An event that is invariant under a lattice is not correlated with the number of particles. -/
theorem ergodicLattice (d : ℕ) : ErgodicLattice d := by
  classical
  intro hd ω l T hω he hl hT hinv
  haveI := hω.prob
  have hcore : ∀ᵐ X ∂ω, core X = X := by filter_upwards [hω.hardcore] with X hX using core_eq hX
  have hcomp : ∀ (v : Pt d) (F : Conf d → ℝ), Measurable F → ∫ X, F (X.shift v) ∂ω = ∫ X, F X ∂ω := by
    intro v F hF
    have h1 : AEStronglyMeasurable F (ω.map (Conf.shift v)) := hF.aestronglyMeasurable
    rw [← integral_map (measurable_shift v).aemeasurable h1, hω.invariant v]
  have hinv' : ∀ (a : Site d) (Y : Conf d), Y.shift (-(corner l a)) ∈ T ↔ Y ∈ T := fun a Y => by
    conv_rhs => rw [← hinv a]
    rfl
  -- the indicator function of the event for the shifted configuration
  set G : Pt d → Conf d → ℝ := fun u X => T.indicator (fun _ => (1:ℝ)) ((core X).shift u) with hG
  have hGm : Measurable (Function.uncurry G) := (measurable_const.indicator hT).comp measurable_shift_joint
  have hGu : ∀ u, Measurable (G u) := fun u => hGm.comp measurable_prodMk_left
  have hG0 : ∀ u X, 0 ≤ G u X := fun u X => indicator_nonneg (fun _ _ => zero_le_one) _
  have hG1 : ∀ u X, G u X ≤ 1 := fun u X => indicator_le_self' (fun _ _ => zero_le_one) _
  -- the numbers of points in cubes
  set N : Pt d → ℝ → Conf d → ℝ := fun v s X => ((ptsIn (core X) (cube v s)).card : ℝ) with hN
  have hNm : ∀ v s, 0 ≤ s → Measurable (N v s) := fun v s hs =>
    measurable_card measurable_core HC_core (bdd_cube v hs) (measurableSet_cube v s)
  have hNb : ∀ v s, 0 ≤ s → ∀ X, N v s X ≤ cellBound (fun _ : Fin d => s) := fun v s hs X =>
    card_ptsIn_rect (HC_core X) _ _ fun _ => hs
  have hN0 : ∀ v s X, 0 ≤ N v s X := fun v s X => by positivity
  have hNi : ∀ v s, 0 ≤ s → Integrable (N v s) ω := fun v s hs =>
    Integrable.of_bound (hNm v s hs).aestronglyMeasurable (cellBound (fun _ : Fin d => s)) (Eventually.of_forall fun X => by
      rw [Real.norm_of_nonneg (hN0 v s X)]; exact hNb v s hs X)
  have hNs : ∀ v w s X, N v s (X.shift w) = N (v - w) s X := fun v w s X => by
    simp only [hN, core_shift, ptsIn_shift, Finset.card_map, cube_preimage]
  have hNmono : ∀ v s v' s' X, 0 ≤ s' → cube v s ⊆ cube v' s' → N v s X ≤ N v' s' X := fun v s v' s' X hs' h => by
    have := Finset.card_le_card (ptsIn_mono (HC_core X) (bdd_cube v' hs') h)
    simp only [hN]; exact_mod_cast this
  have hmean : ∀ v s, 0 < s → ∫ X, N v s X ∂ω = density ω * s ^ d := by
    intro v s hs
    have h1 : ∫ X, N v s X ∂ω = ∫ X, N 0 s X ∂ω := by
      rw [← hcomp (-v) (N 0 s) (hNm 0 s hs.le)]
      refine integral_congr_ae (Eventually.of_forall fun X => ?_)
      simp only [hNs, zero_sub, neg_neg]
    have h2 := mean_cube hω (fun _ _ => 1) (fun _ _ _ => rfl) (fun _ _ _ _ => zero_le_one)
      (fun s hs => by simpa [box_eq_cube] using hNi 0 s hs.le) hs
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, box_eq_cube] at h2
    have h3 : ∫ X, N 0 1 X ∂ω = density ω := by
      refine integral_congr_ae ?_
      filter_upwards [hcore] with X hX
      simp only [hN, hX, card_ptsIn, box_eq_cube]
    rw [h1]
    show ∫ X, ((ptsIn (core X) (cube 0 s)).card : ℝ) ∂ω = _
    rw [h2, ← h3, mul_comm]
  set c := density ω with hc
  -- the mean over the shifts is constant
  set I : Set (Pt d) := box d l with hI
  have hIv : volume I = ENNReal.ofReal (l ^ d) := by rw [hI, box_eq_cube]; exact volume_cube _ hl.le
  have hIr : volume.real I = l ^ d := by rw [measureReal_def, hIv, ENNReal.toReal_ofReal (by positivity)]
  haveI : IsFiniteMeasure ((volume : Measure (Pt d)).restrict I) := ⟨by simp [hIv]⟩
  set h : Conf d → ℝ := fun X => ∫ u in I, G u X with hh
  have hhm : Measurable h := (hGm.stronglyMeasurable.integral_prod_left (μ := volume.restrict I)).measurable
  have hEm : ∀ X, MeasurableSet {u : Pt d | (core X).shift u ∈ T} := fun X =>
    (measurable_shift_joint.comp (measurable_id.prodMk measurable_const : Measurable fun u : Pt d => (u, X))) hT
  have hhval : ∀ X, h X = volume.real ({u : Pt d | (core X).shift u ∈ T} ∩ I) := by
    intro X
    have e : (fun u => G u X) = {u : Pt d | (core X).shift u ∈ T}.indicator (fun _ => (1:ℝ)) := by
      funext u; simp [hG, indicator_apply]
    simp only [hh]
    rw [e, integral_indicator_const _ (hEm X), smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply (hEm X),
      measureReal_def]
  have hhinv : ∀ v X, h (X.shift v) = h X := by
    intro v X
    rw [hhval, hhval, measureReal_def, measureReal_def]
    congr 1
    have e : {u : Pt d | (core (X.shift v)).shift u ∈ T} ∩ I
        = (fun u => u + v) ⁻¹' ({u : Pt d | (core X).shift u ∈ T} ∩ cube v l) := by
      ext u
      have e1 : u + v ∈ cube v l ↔ u ∈ I := by
        rw [hI, box_eq_cube, ← sub_self v, ← cube_preimage]; rfl
      simp only [mem_inter_iff, mem_setOf_eq, mem_preimage, core_shift, shift_shift, e1, add_comm v u]
    rw [e, measure_preimage_add_right]
    refine volume_periodic hl (hEm X) (fun a w => ?_) v
    simp only [mem_setOf_eq]
    rw [← hinv' a, shift_shift, add_neg_cancel_right]
  obtain ⟨κ, hκ⟩ : ∃ κ, h =ᵐ[ω] fun _ => κ := by
    refine exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU => ?_
    rcases he (h ⁻¹' U) (hhm hU) (fun v => by ext X; simp only [mem_preimage, hhinv]) with h1 | h1
    · right
      exact measure_eq_zero_iff_ae_notMem.1 h1
    · left
      have := (prob_compl_eq_zero_iff (μ := ω) (hhm hU)).2 h1
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with X hX
      simpa using hX
  have hGmean : ∀ u, ∫ X, G u X ∂ω = ω.real T := by
    intro u
    have h1 : ∫ X, G u X ∂ω = ∫ X, T.indicator (fun _ => (1:ℝ)) (X.shift u) ∂ω := by
      refine integral_congr_ae ?_
      filter_upwards [hcore] with X hX
      simp only [hG, hX]
    rw [h1, hcomp u _ (measurable_const.indicator hT), integral_indicator_const _ hT, smul_eq_mul, mul_one]
  -- exchange of the integrals
  have hswap : ∀ (F : Conf d → ℝ) (K : ℝ), Measurable F → (∀ X, 0 ≤ F X ∧ F X ≤ K) →
      ∫ u in I, ∫ X, F X * G u X ∂ω = κ * ∫ X, F X ∂ω := by
    intro F K hF hK
    rw [integral_integral_swap]
    · rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hκ] with X hX
      rw [integral_const_mul, mul_comm κ]
      congr 1
    · refine Integrable.of_bound ((hF.comp measurable_snd).mul hGm).aestronglyMeasurable K (Eventually.of_forall fun p => ?_)
      simp only [Function.uncurry]
      rw [Real.norm_of_nonneg (mul_nonneg (hK _).1 (hG0 _ _))]
      exact (mul_le_of_le_one_right (hK _).1 (hG1 _ _)).trans (hK _).2
  have hκv : κ = l ^ d * ω.real T := by
    have h1 := hswap (fun _ => 1) 1 measurable_const fun _ => ⟨zero_le_one, le_rfl⟩
    simp only [one_mul, hGmean, integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
    rw [← h1, measureReal_restrict_apply_univ, hIr]
  -- the event and the number of points in a large cube
  have hGN : ∀ u v s, 0 ≤ s → Integrable (fun X => N v s X * G u X) ω := fun u v s hs =>
    Integrable.of_bound ((hNm v s hs).mul (hGu u)).aestronglyMeasurable (cellBound (fun _ : Fin d => s))
      (Eventually.of_forall fun X => by
        rw [Real.norm_of_nonneg (mul_nonneg (hN0 _ _ _) (hG0 _ _))]
        exact (mul_le_of_le_one_right (hN0 _ _ _) (hG1 _ _)).trans (hNb v s hs X))
  set A := ∫ X, N 0 l X * G 0 X ∂ω with hA
  have hbig : ∀ n : ℕ, ∫ X, N 0 (n * l) X * G 0 X ∂ω = (n : ℝ) ^ d * A := by
    intro n
    have h1 : ∀ X, N 0 (n * l) X * G 0 X = ∑ b ∈ latBox d n, N (corner l b) l X * G 0 X := by
      intro X
      rw [← Finset.sum_mul]
      congr 1
      have h2 := sum_ptsIn_biUnion (HC_core X) (latBox d n) (fun b _ => bdd_cube (corner l b) hl.le)
        (fun b _ b' _ h => cube_corner_disjoint hl h) (fun _ => (1:ℝ))
      rw [← box_eq_biUnion hl n, box_eq_cube] at h2
      simpa using h2
    simp only [h1]
    rw [integral_finsetSum _ fun b _ => hGN 0 _ l hl.le]
    have h3 : ∀ b ∈ latBox d n, ∫ X, N (corner l b) l X * G 0 X ∂ω = A := by
      intro b _
      rw [hA, ← hcomp (-(corner l b)) (fun X => N 0 l X * G 0 X) ((hNm 0 l hl.le).mul (hGu 0))]
      refine integral_congr_ae (Eventually.of_forall fun X => ?_)
      simp only [hNs, zero_sub, neg_neg]
      congr 1
      simp only [hG, core_shift, shift_zero, indicator_apply, hinv']
    rw [Finset.sum_congr rfl h3, Finset.sum_const, card_latBox, nsmul_eq_mul, Nat.cast_pow]
  have hdiff : ∀ n : ℕ, 2 ≤ n → ∀ u ∈ I, |∫ X, N 0 (n * l) X * G 0 X ∂ω - ∫ X, N 0 (n * l) X * G u X ∂ω|
      ≤ c * ((n + 1) * l) ^ d - c * ((n - 1) * l) ^ d := by
    intro n hn u hu
    have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hu' : ∀ i, 0 ≤ u i ∧ u i < l := fun i => hu i (mem_univ i)
    have p0 : 0 < (n:ℝ) * l := by positivity
    have p1 : 0 < ((n:ℝ) + 1) * l := by positivity
    have p2 : 0 < ((n:ℝ) - 1) * l := mul_pos (by linarith) hl
    have h1 : ∫ X, N 0 (n * l) X * G 0 X ∂ω = ∫ X, N (0 - u) (n * l) X * G u X ∂ω := by
      rw [← hcomp u (fun X => N 0 (n * l) X * G 0 X) ((hNm 0 _ p0.le).mul (hGu 0))]
      refine integral_congr_ae (Eventually.of_forall fun X => ?_)
      simp only [hNs]
      congr 1
      simp only [hG, core_shift, shift_shift, add_zero]
    set v : Pt d := fun _ => -l with hv
    have s1 : cube (0 : Pt d) ((n - 1) * l) ⊆ cube (0 - u) (n * l) := fun x hx i hi => by
      have h2 := hx i hi
      have h3 := hu' i
      simp only [mem_Ico, Pi.zero_apply, Pi.sub_apply] at h2 ⊢
      constructor <;> nlinarith
    have s2 : cube (0 : Pt d) ((n - 1) * l) ⊆ cube 0 (n * l) := fun x hx i hi => by
      have h2 := hx i hi
      simp only [mem_Ico, Pi.zero_apply] at h2 ⊢
      constructor <;> nlinarith
    have s3 : cube (0 - u) (n * l) ⊆ cube v ((n + 1) * l) := fun x hx i hi => by
      have h2 := hx i hi
      have h3 := hu' i
      simp only [mem_Ico, Pi.zero_apply, Pi.sub_apply, hv] at h2 ⊢
      constructor <;> nlinarith
    have s4 : cube (0 : Pt d) (n * l) ⊆ cube v ((n + 1) * l) := fun x hx i hi => by
      have h2 := hx i hi
      simp only [mem_Ico, Pi.zero_apply, hv] at h2 ⊢
      constructor <;> nlinarith
    rw [h1, ← integral_sub (hGN u _ _ p0.le) (hGN u _ _ p0.le), ← hmean v _ p1, ← hmean 0 _ p2,
      ← integral_sub (hNi _ _ p1.le) (hNi _ _ p2.le)]
    refine abs_integral_le_integral_abs.trans ?_
    refine integral_mono ((hGN u _ _ p0.le).sub (hGN u _ _ p0.le)).abs ((hNi _ _ p1.le).sub (hNi _ _ p2.le)) fun X => ?_
    simp only
    rw [← sub_mul, abs_mul, abs_of_nonneg (hG0 u X)]
    refine (mul_le_of_le_one_right (abs_nonneg _) (hG1 u X)).trans ?_
    have := hNmono _ _ _ _ X p0.le s1
    have := hNmono _ _ _ _ X p0.le s2
    have := hNmono _ _ _ _ X p1.le s3
    have := hNmono _ _ _ _ X p1.le s4
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have hld : 0 < l ^ d := by positivity
  have hmain : ∀ n : ℕ, 2 ≤ n → |A - c * l ^ d * ω.real T|
      ≤ c * l ^ d * ((1 + 1 / (n:ℝ)) ^ d - (1 - 1 / (n:ℝ)) ^ d) := by
    intro n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have p0 : 0 < (n:ℝ) * l := by positivity
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure (Pt d))) (s := I)
      (f := fun u => ∫ X, N 0 (n * l) X * G 0 X ∂ω - ∫ X, N 0 (n * l) X * G u X ∂ω)
      (C := c * ((n + 1) * l) ^ d - c * ((n - 1) * l) ^ d) (by rw [hIv]; exact ENNReal.ofReal_lt_top) (hdiff n hn)
    have hint : Integrable (fun u => ∫ X, N 0 (n * l) X * G u X ∂ω) (volume.restrict I) := by
      have h3 : StronglyMeasurable fun u => ∫ X, N 0 (n * l) X * G u X ∂ω := by
        have : Measurable (Function.uncurry fun (u : Pt d) (X : Conf d) => N 0 (n * l) X * G u X) :=
          ((hNm 0 _ p0.le).comp measurable_snd).mul hGm
        exact this.stronglyMeasurable.integral_prod_right
      refine Integrable.of_bound h3.aestronglyMeasurable (cellBound (fun _ : Fin d => (n:ℝ) * l))
        (Eventually.of_forall fun u => ?_)
      refine (norm_integral_le_of_norm_le_const (C := cellBound (fun _ : Fin d => (n:ℝ) * l))
        (Eventually.of_forall fun X => ?_)).trans (by simp)
      rw [Real.norm_of_nonneg (mul_nonneg (hN0 _ _ _) (hG0 _ _))]
      exact (mul_le_of_le_one_right (hN0 _ _ _) (hG1 _ _)).trans (hNb _ _ p0.le X)
    rw [integral_sub (integrable_const _) hint, hswap (N 0 (n * l)) _ (hNm _ _ p0.le) (fun X => ⟨hN0 _ _ X, hNb _ _ p0.le X⟩),
      hmean _ _ p0, hbig n, setIntegral_const, hIr, hκv, smul_eq_mul, Real.norm_eq_abs] at h1
    have e1 : l ^ d * ((n:ℝ) ^ d * A) - l ^ d * ω.real T * (c * (n * l) ^ d)
        = (l ^ d * (n:ℝ) ^ d) * (A - c * l ^ d * ω.real T) := by rw [mul_pow]; ring
    have e2 : (c * ((n + 1) * l) ^ d - c * ((n - 1) * l) ^ d) * l ^ d
        = (l ^ d * (n:ℝ) ^ d) * (c * l ^ d * ((1 + 1 / (n:ℝ)) ^ d - (1 - 1 / (n:ℝ)) ^ d)) := by
      have e3 : (n:ℝ) + 1 = n * (1 + 1 / n) := by field_simp
      have e4 : (n:ℝ) - 1 = n * (1 - 1 / n) := by field_simp
      rw [e3, e4]; simp only [mul_pow]; ring
    rw [e1, e2, abs_mul, abs_of_pos (by positivity)] at h1
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hlim : Tendsto (fun n : ℕ => c * l ^ d * ((1 + 1 / (n:ℝ)) ^ d - (1 - 1 / (n:ℝ)) ^ d)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / (n:ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 1
    have h2 := (((h1.const_add 1).pow d).sub ((h1.const_sub 1).pow d)).const_mul (c * l ^ d)
    simpa using h2
  have hfin : |A - c * l ^ d * ω.real T| ≤ 0 :=
    ge_of_tendsto hlim (by filter_upwards [eventually_ge_atTop 2] with n hn using hmain n hn)
  have hA2 : ∫ X in T, num l X 0 ∂ω = A := by
    rw [← integral_indicator hT]
    refine integral_congr_ae ?_
    filter_upwards [hcore] with X hX
    have e : corner l (0 : Site d) = 0 := by funext i; simp [corner]
    simp only [hN, hG, num, blk, e, shift_zero, hX, indicator_apply]
    split_ifs <;> simp
  rw [hA2]
  have := abs_nonpos_iff.1 hfin
  linarith

end VdW
