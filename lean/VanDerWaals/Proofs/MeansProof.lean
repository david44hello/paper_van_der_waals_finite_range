-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.Core
public import VanDerWaals.Proofs.GlueBlocks

/-!
# Mean values in cubes: density and energy per volume from the blocks
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace VdW

variable {d : ℕ}

/-! ## Sums over the points of a cube that is divided into smaller cubes -/

lemma mem_cube_iff_idx {s : ℝ} (hs : 0 < s) (b : Site d) (x : Pt d) :
    x ∈ cube (corner s b) s ↔ (fun i => ⌊x i / s⌋) = b := by
  have h7 : ∀ i, x i = s * (x i / s) := fun i => by field_simp
  constructor
  · intro h
    funext i
    have h1 := h i (mem_univ i)
    simp only [corner, mem_Ico] at h1
    refine Int.floor_eq_iff.2 ⟨?_, ?_⟩
    · by_contra h2; rw [not_le] at h2; nlinarith [h7 i]
    · by_contra h2; rw [not_lt] at h2; nlinarith [h7 i]
  · rintro rfl i _
    have h5 := Int.floor_le (x i / s)
    have h6 := Int.lt_floor_add_one (x i / s)
    have := h7 i
    simp only [corner, mem_Ico]
    constructor <;> nlinarith

lemma cube_corner_disjoint {s : ℝ} (hs : 0 < s) {b b' : Site d} (h : b ≠ b') :
    Disjoint (cube (corner s b) s) (cube (corner s b') s) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  exact h (((mem_cube_iff_idx hs b x).1 hx).symm.trans ((mem_cube_iff_idx hs b' x).1 hx'))

lemma box_eq_biUnion {s : ℝ} (hs : 0 < s) (n : ℕ) : box d (n * s) = ⋃ b ∈ latBox d n, cube (corner s b) s := by
  ext x
  constructor
  · intro hx
    refine mem_iUnion₂.2 ⟨fun i => ⌊x i / s⌋, Glue.mem_latBox.2 fun i => ?_, (mem_cube_iff_idx hs _ x).2 rfl⟩
    have h := hx i (mem_univ i)
    refine ⟨Int.floor_nonneg.2 (div_nonneg h.1 hs.le), Int.floor_lt.2 ?_⟩
    rw [div_lt_iff₀ hs]; exact_mod_cast h.2
  · intro hx
    obtain ⟨b, hb, hx⟩ := mem_iUnion₂.1 hx
    exact cube_corner_subset hs le_rfl hb hx

lemma sum_ptsIn_biUnion {ι : Type*} {X : Conf d} (hX : HC X) (F : Finset ι) {U : ι → Set (Pt d)} (hU : ∀ i ∈ F, Bdd (U i))
    (hdis : (F : Set ι).PairwiseDisjoint U) (f : Pt d → ℝ) :
    ∑ x ∈ ptsIn X (⋃ i ∈ F, U i), f x = ∑ i ∈ F, ∑ x ∈ ptsIn X (U i), f x := by
  classical
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    rw [mem_ptsIn hX (Bdd.biUnion F hU), Finset.mem_biUnion]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨i, hi, h3⟩ := mem_iUnion₂.1 h2
      exact ⟨i, hi, (mem_ptsIn hX (hU i hi)).2 ⟨h1, h3⟩⟩
    · rintro ⟨i, hi, h3⟩
      rw [mem_ptsIn hX (hU i hi)] at h3
      exact ⟨h3.1, mem_iUnion₂.2 ⟨i, hi, h3.2⟩⟩
  · intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    exact Set.disjoint_left.1 (hdis hi hj hij) (mem_of_mem_ptsIn hx).2 (mem_of_mem_ptsIn hx').2

/-! ## The mean of a sum over the points in a cube is a constant times the volume -/

/-- A sum of nonnegative marks of the points, for marks that move with the configuration, has a mean value proportional to
the volume of the cube. -/
theorem mean_cube {ω : Measure (Conf d)} (hω : IsState ω) (m : Conf d → Pt d → ℝ)
    (hshift : ∀ X v x, m (X.shift v) (x + v) = m X x) (h0 : ∀ X, HC X → ∀ x ∈ X.pts, 0 ≤ m X x)
    (hint : ∀ l : ℝ, 0 < l → Integrable (fun X => ∑ x ∈ ptsIn (core X) (box d l), m (core X) x) ω) {l : ℝ} (hl : 0 < l) :
    ∫ X, ∑ x ∈ ptsIn (core X) (box d l), m (core X) x ∂ω
      = l ^ d * ∫ X, ∑ x ∈ ptsIn (core X) (box d 1), m (core X) x ∂ω := by
  classical
  haveI := hω.prob
  set S : Set (Pt d) → Conf d → ℝ := fun U X => ∑ x ∈ ptsIn (core X) U, m (core X) x with hS
  set f : ℝ → ℝ := fun l => ∫ X, S (box d l) X ∂ω with hf
  have hSshift : ∀ (U : Set (Pt d)) (v : Pt d) (X : Conf d), S U (X.shift v) = S ((fun x => x + v) ⁻¹' U) X := by
    intro U v X
    simp only [hS, core_shift, ptsIn_shift, Finset.sum_map, addRightEmbedding_apply, hshift]
  have hcomp : ∀ (v : Pt d) (F : Conf d → ℝ), Integrable F ω → Integrable (fun X => F (X.shift v)) ω ∧
      ∫ X, F (X.shift v) ∂ω = ∫ X, F X ∂ω := by
    intro v F hF
    have hmp : MeasurePreserving (Conf.shift v) ω ω := ⟨measurable_shift v, hω.invariant v⟩
    refine ⟨hmp.integrable_comp_of_integrable hF, ?_⟩
    have h1 : AEStronglyMeasurable F (ω.map (Conf.shift v)) := by rw [hω.invariant v]; exact hF.1
    rw [← integral_map (measurable_shift v).aemeasurable h1, hω.invariant v]
  have hcorner : ∀ (s : ℝ) (b : Site d), S (cube (corner s b) s) = fun X => S (box d s) (X.shift (-(corner s b))) := by
    intro s b
    funext X
    rw [hSshift, box_eq_cube, cube_preimage]
    congr 2
    simp
  have hmul : ∀ (s : ℝ) (n : ℕ), 0 < s → f (n * s) = (n : ℝ) ^ d * f s := by
    intro s n hs
    have h1 : S (box d (n * s)) = fun X => ∑ b ∈ latBox d n, S (cube (corner s b) s) X := by
      funext X
      simp only [hS]
      rw [box_eq_biUnion hs n]
      exact sum_ptsIn_biUnion (HC_core X) _ (fun b _ => bdd_cube _ hs.le)
        (fun b _ b' _ h => cube_corner_disjoint hs h) _
    simp only [hf]
    rw [h1, integral_finsetSum]
    · rw [Finset.sum_congr rfl fun b _ => by rw [hcorner, (hcomp _ _ (hint s hs)).2], Finset.sum_const, card_latBox,
        nsmul_eq_mul, Nat.cast_pow]
    · intro b _
      rw [hcorner]; exact (hcomp _ _ (hint s hs)).1
  have hmono : ∀ s s' : ℝ, 0 < s → s ≤ s' → f s ≤ f s' := by
    intro s s' hs hss
    refine integral_mono (hint s hs) (hint s' (hs.trans_le hss)) fun X => ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (ptsIn_mono (HC_core X) (bdd_box (hs.le.trans hss)) fun x hx k hk =>
      ⟨(hx k hk).1, (hx k hk).2.trans_le hss⟩) fun x hx _ => h0 _ (HC_core X) x (mem_of_mem_ptsIn hx).1
  have hone : ∀ n : ℕ, f n = (n : ℝ) ^ d * f 1 := fun n => by have := hmul 1 n one_pos; rwa [mul_one] at this
  have hfl : Tendsto (fun n : ℕ => (⌊l * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 l) :=
    (tendsto_nat_floor_mul_div_atTop hl.le).comp tendsto_natCast_atTop_atTop
  have hfl' : Tendsto (fun n : ℕ => ((⌊l * (n : ℝ)⌋₊ : ℝ) + 1) / (n : ℝ)) atTop (𝓝 l) := by
    have := hfl.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    rw [add_zero] at this
    exact this.congr fun n => by ring
  show f l = l ^ d * f 1
  refine le_antisymm ?_ ?_
  · refine ge_of_tendsto ((hfl'.pow d).mul_const (f 1)) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have h1 : f (n * l) ≤ f ((⌊l * (n : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by
      refine hmono _ _ (by positivity) ?_
      push_cast
      rw [mul_comm]; exact (Nat.lt_floor_add_one _).le
    rw [hmul l n hl, hone] at h1
    push_cast at h1
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  · refine le_of_tendsto ((hfl.pow d).mul_const (f 1)) ?_
    filter_upwards [eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / l)] with n hn hn'
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have h2 : 1 ≤ ⌊l * (n : ℝ)⌋₊ := Nat.le_floor (by rw [div_le_iff₀ hl] at hn'; push_cast; linarith)
    have h1 : f ((⌊l * (n : ℝ)⌋₊ : ℕ) : ℝ) ≤ f (n * l) := by
      refine hmono _ _ (by exact_mod_cast h2) ?_
      rw [mul_comm (n : ℝ)]; exact Nat.floor_le (by positivity)
    rw [hmul l n hl, hone] at h1
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith

/-! ## The energy of one point -/

/-- The sum of `u (x - y)` over the other points `y` of the configuration. -/
noncomputable def ptE (u : Pt d → ℝ) (X : Conf d) (x : Pt d) : ℝ := ∑ᶠ (y) (_ : y ∈ X.pts \ {x}), u (x - y)

lemma ptE_shift (u : Pt d → ℝ) (X : Conf d) (v x : Pt d) : ptE u (X.shift v) (x + v) = ptE u X x := by
  unfold ptE
  rw [← finsum_comp_equiv (Equiv.addRight v)]
  refine finsum_congr fun y => ?_
  have h1 : (Equiv.addRight v) y ∈ (X.shift v).pts \ {x + v} ↔ y ∈ X.pts \ {x} := by
    simp [Conf.shift]
  simp only [h1]
  simp [Equiv.coe_addRight]

lemma pairSum_eq_sum_ptE {u : Pt d → ℝ} {X : Conf d} (hX : HC X) {U : Set (Pt d)} (hU : Bdd U) :
    pairSum u (X.pts ∩ U) X = ∑ x ∈ ptsIn X U, ptE u X x := by
  rw [pairSum, finsum_mem_eq_finite_toFinset_sum _ (hX.finite hU)]
  have e : (hX.finite hU).toFinset = ptsIn X U := by rw [ptsIn, dif_pos (hX.finite hU)]
  rw [e]; rfl

lemma abs_ptE_le {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) {X : Conf d} (hX : HC X) {x : Pt d} (hx : x ∈ X.pts) :
    |ptE u X x| ≤ siteBound d R C := by
  classical
  have hR : 0 ≤ 2 * R + 1 := by linarith [hu.one_le]
  set V := rect (fun k => x k - R) (fun _ : Fin d => 2 * R + 1) with hV
  have hVb : Bdd V := bdd_rect _ _ fun _ => hR
  have hUb : Bdd ({x} : Set (Pt d)) := hVb.mono (by
    rintro y rfl k _; exact ⟨by linarith [hu.one_le], by linarith [hu.one_le]⟩)
  have h1 : X.pts ∩ {x} = {x} := inter_eq_right.2 (singleton_subset_iff.2 hx)
  have h2 : pairSum u (X.pts ∩ {x}) X = ptE u X x := by rw [h1, pairSum, finsum_mem_singleton]; rfl
  have h3 := pairSum_eq_cross (u := u) hX hUb hVb (by
    rintro z ⟨-, rfl⟩ y _ hyV
    refine hu.range _ ?_
    by_contra h4
    rw [not_lt] at h4
    refine hyV fun k _ => ?_
    have := (norm_le_pi_norm (z - y) k).trans h4
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le] at this
    exact ⟨by linarith [this.2], by linarith [this.1]⟩)
  rw [← h2, h3]
  refine (abs_cross_le hu hX hUb hVb).trans ?_
  have h5 : ((ptsIn X {x}).card : ℝ) ≤ 1 := by
    rw [card_ptsIn, h1, ncard_singleton]; simp
  calc _ ≤ 1 * siteBound d R C := mul_le_mul_of_nonneg_right h5 (siteBound_nonneg hu)
    _ = _ := one_mul _

/-- The blocks near the block `0` contain all partners of its points. -/
lemma pairSum_block {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) {l : ℝ} (hl : 1 ≤ l) {D : ℕ} (hD : R ≤ l * D) (X : Conf d) :
    ∑ k ∈ near d D, eb u l X X 0 k = pairSum u ((core X).pts ∩ blk l 0) (core X) := by
  classical
  have hl0 : 0 < l := by linarith
  have hb : ∀ k ∈ near d D, Bdd (blk l k) := fun k _ => bdd_cube _ hl0.le
  rw [pairSum_eq_cross (V := ⋃ k ∈ near d D, blk l k) (HC_core X) (show Bdd (blk l (0 : Site d)) from bdd_cube _ hl0.le) (Bdd.biUnion _ hb)]
  · simp only [eb, cross]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact (sum_ptsIn_biUnion (HC_core X) _ hb (fun k _ k' _ h => cube_corner_disjoint hl0 h) _).symm
  · rintro x ⟨-, hx⟩ y - hy
    refine hu.range _ (lt_of_le_of_lt hD ?_)
    set k : Site d := fun i => ⌊y i / l⌋ with hk
    have hyk : y ∈ blk l k := (mem_cube_iff_idx hl0 k y).2 rfl
    have hkn : k ∉ near d D := fun h => hy (mem_iUnion₂.2 ⟨k, h, hyk⟩)
    rw [Glue.mem_near] at hkn
    push Not at hkn
    obtain ⟨i, hi⟩ := hkn
    have h1 := Glue.blk_gap (i := i) (n := (D : ℤ) + 1) hl0 (by simpa using hi) hx hyk
    push_cast at h1
    linarith

/-- Density and energy per volume from the blocks. -/
theorem blockMeans (d : ℕ) : BlockMeans d := by
  classical
  intro hd u R C hu ω l D hω hl hD
  haveI := hω.prob
  have hl0 : 0 < l := by linarith
  have hS := siteBound_nonneg (d := d) hu
  have hcore : ∀ᵐ X ∂ω, core X = X := by filter_upwards [hω.hardcore] with X hX using core_eq hX
  have hblk : blk l (0 : Site d) = box d l := by
    rw [blk, box_eq_cube]; congr 1; funext i; simp [corner]
  -- numbers of points
  have hcardm : ∀ s : ℝ, 0 < s → Measurable fun X : Conf d => ((ptsIn (core X) (box d s)).card : ℝ) := fun s hs =>
    measurable_card measurable_core HC_core (bdd_box hs.le) (measurableSet_box s)
  have hcardb : ∀ s : ℝ, 0 < s → ∀ X : Conf d, ((ptsIn (core X) (box d s)).card : ℝ) ≤ cellBound (fun _ : Fin d => s) :=
    fun s hs X => by
      rw [box_eq_cube]; exact card_ptsIn_rect (HC_core X) _ _ fun _ => hs.le
  have hcardi : ∀ s : ℝ, 0 < s → Integrable (fun X : Conf d => ((ptsIn (core X) (box d s)).card : ℝ)) ω := fun s hs =>
    Integrable.of_bound (hcardm s hs).aestronglyMeasurable (cellBound (fun _ : Fin d => s)) (Eventually.of_forall fun X => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hcardb s hs X)
  have hN := mean_cube hω (fun _ _ => 1) (fun _ _ _ => rfl) (fun _ _ _ _ => zero_le_one)
    (fun s hs => by simpa using hcardi s hs) hl0
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hN
  have hdens : ∫ X, ((ptsIn (core X) (box d 1)).card : ℝ) ∂ω = density ω := by
    refine integral_congr_ae ?_
    filter_upwards [hcore] with X hX
    simp only [hX, card_ptsIn]
  -- energies
  have hrange : ∀ s : ℝ, 0 < s → ∀ X : Conf d, HC X → pairSum u (X.pts ∩ box d s) X
      = cross u X (box d s) X (cube (fun _ => -R) (s + 2 * R + 1)) := by
    intro s hs X hX
    refine pairSum_eq_cross hX (bdd_box hs.le) (bdd_cube _ (by linarith [hu.one_le])) ?_
    rintro x ⟨-, hx⟩ y - hy
    refine hu.range _ ?_
    by_contra h4
    rw [not_lt] at h4
    refine hy fun k _ => ?_
    have h5 := (norm_le_pi_norm (x - y) k).trans h4
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le] at h5
    have h6 := hx k (mem_univ k)
    exact ⟨by linarith [h5.2, h6.1], by linarith [h5.1, h6.2]⟩
  have hEm : ∀ s : ℝ, 0 < s → Measurable fun X : Conf d => pairSum u ((core X).pts ∩ box d s) (core X) := by
    intro s hs
    simp only [hrange s hs _ (HC_core _)]
    exact measurable_cross hu.measurable measurable_core HC_core measurable_core HC_core (bdd_box hs.le) (measurableSet_box s)
      (bdd_cube _ (by linarith [hu.one_le])) (measurableSet_cube _ _)
  have hEi : ∀ s : ℝ, 0 < s → Integrable (fun X : Conf d => pairSum u ((core X).pts ∩ box d s) (core X)) ω := by
    intro s hs
    refine Integrable.of_bound (hEm s hs).aestronglyMeasurable (cellBound (fun _ : Fin d => s) * siteBound d R C)
      (Eventually.of_forall fun X => ?_)
    rw [hrange s hs _ (HC_core X), Real.norm_eq_abs]
    exact (abs_cross_le hu (HC_core X) (bdd_box hs.le) (bdd_cube _ (by linarith [hu.one_le]))).trans
      (mul_le_mul_of_nonneg_right (hcardb s hs X) hS)
  have hmark : ∀ (s : ℝ), 0 < s → ∀ X : Conf d, ∑ x ∈ ptsIn (core X) (box d s), (siteBound d R C + ptE u (core X) x)
      = siteBound d R C * (ptsIn (core X) (box d s)).card + pairSum u ((core X).pts ∩ box d s) (core X) := by
    intro s hs X
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, pairSum_eq_sum_ptE (HC_core X) (bdd_box hs.le), mul_comm]
  have hE := mean_cube hω (fun X x => siteBound d R C + ptE u X x) (fun X v x => by rw [ptE_shift])
    (fun X hX x hx => by linarith [(abs_le.1 (abs_ptE_le hu hX hx)).1])
    (fun s hs => by
      simp only [hmark s hs]
      exact ((hcardi s hs).const_mul _).add (hEi s hs)) hl0
  simp only [hmark l hl0, hmark 1 one_pos] at hE
  rw [integral_add ((hcardi l hl0).const_mul _) (hEi l hl0), integral_add ((hcardi 1 one_pos).const_mul _) (hEi 1 one_pos),
    integral_const_mul, integral_const_mul, hN] at hE
  have hE' : ∫ X, pairSum u ((core X).pts ∩ box d l) (core X) ∂ω
      = l ^ d * ∫ X, pairSum u ((core X).pts ∩ box d 1) (core X) ∂ω := by linarith
  have hen : ∫ X, pairSum u ((core X).pts ∩ box d 1) (core X) ∂ω = 2 * energyDensity u ω := by
    rw [energyDensity, integral_const_mul, ← mul_assoc]
    norm_num
    refine integral_congr_ae ?_
    filter_upwards [hcore] with X hX
    simp only [hX]
  refine ⟨?_, ?_⟩
  · simp only [num, hblk]
    rw [hN, hdens]; ring
  · rw [← integral_finsetSum]
    · simp only [pairSum_block hu hl hD, hblk]
      rw [hE', hen]; ring
    · intro k _
      refine Integrable.of_bound (measurable_eb hu.measurable l hl0.le 0 k).aestronglyMeasurable
        (nmax d * l ^ d * siteBound d R C) (Eventually.of_forall fun X => ?_)
      rw [Real.norm_eq_abs]; exact abs_eb_le hu hl X 0 k

end VdW
