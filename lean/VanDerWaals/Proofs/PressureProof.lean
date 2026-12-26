-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.BlockApproxProof
public import VanDerWaals.Proofs.AdmissibleProof

/-!
# The lower bound for the pressure with the long force

The trial law consists of independent copies of the grand canonical law of the short force in cells that are separated by
corridors. The mean number of particles in a cell is fixed by the choice of the chemical potential.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace VdW.Lower

variable {d : ℕ}

/-! ## Copies in the cells of a lattice -/

section Glue

variable {ι : Type*} [Fintype ι]

/-- The union of the configurations `X i`, shifted into the cells with the indices `c i`. -/
def glue (s : ℝ) (c : ι → Site d) (X : ι → Conf d) : Conf d := ⟨⋃ i, ((X i).shift (corner s (c i))).pts⟩

/-- The union of the cells. -/
def cells (s l : ℝ) (c : ι → Site d) : Set (Pt d) := ⋃ i, cube (corner s (c i)) l

lemma bdd_cells (s : ℝ) {l : ℝ} (hl : 0 ≤ l) (c : ι → Site d) : Bdd (cells s l c) := by
  classical
  have := Bdd.biUnion Finset.univ (U := fun i => cube (corner s (c i)) l) fun i _ => bdd_cube _ hl
  simpa [cells] using this

lemma measurableSet_cells (s l : ℝ) (c : ι → Site d) : MeasurableSet (cells s l c) :=
  MeasurableSet.iUnion fun _ => measurableSet_cube _ _

lemma measurable_glue (s : ℝ) (c : ι → Site d) : Measurable (glue s c) := by
  refine measurable_conf fun B hB => ?_
  have : {X : ι → Conf d | ((glue s c X).pts ∩ B).Nonempty}
      = ⋃ i, (fun X : ι → Conf d => (X i).shift (corner s (c i))) ⁻¹' hit B := by
    ext X
    simp only [glue, mem_setOf_eq, iUnion_inter, nonempty_iUnion, mem_iUnion, mem_preimage, hit]
  rw [this]
  exact MeasurableSet.iUnion fun i =>
    ((measurable_shift _).comp (measurable_pi_apply i)) (measurableSet_hit hB)

/-- Independent copies of the Lebesgue--Poisson measure of a cell form the one of the union of the cells. -/
theorem lam_glue {s l : ℝ} (hs : 0 < s) (hl : 0 ≤ l) (hls : l ≤ s) {c : ι → Site d} (hc : Function.Injective c) :
    (Measure.pi fun _ : ι => lam (box d l)).map (glue s c) = lam (cells s l c) := by
  classical
  have hB := bdd_box (d := d) hl
  have hBm := measurableSet_box (d := d) l
  haveI := isFiniteMeasure_lam hB.volume_ne_top
  haveI : IsFiniteMeasure ((Measure.pi fun _ : ι => lam (box d l)).map (glue s c)) :=
    Measure.isFiniteMeasure_map _ _
  refine ext_of_void fun B hBB => ?_
  rw [Measure.map_apply (measurable_glue s c) (measurableSet_hit hBB).compl]
  have hpre : glue s c ⁻¹' (hit B)ᶜ = Set.univ.pi fun i => (hit ((fun x => x + corner s (c i)) ⁻¹' B))ᶜ := by
    ext X
    simp only [glue, mem_preimage, mem_compl_iff, hit, mem_setOf_eq, Set.mem_pi, mem_univ, forall_true_left,
      iUnion_inter, nonempty_iUnion, not_exists]
    refine forall_congr' fun i => not_congr ?_
    constructor
    · rintro ⟨x, hx, hxB⟩; exact ⟨x - corner s (c i), hx, by simpa using hxB⟩
    · rintro ⟨x, hx, hxB⟩; exact ⟨x + corner s (c i), by simpa [Conf.shift] using hx, hxB⟩
  have hBi : ∀ i, MeasurableSet ((fun x : Pt d => x + corner s (c i)) ⁻¹' B) := fun i =>
    measurable_id.add_const _ hBB
  have hvol : ∀ i, volume (box d l \ (fun x : Pt d => x + corner s (c i)) ⁻¹' B)
      = volume (cube (corner s (c i)) l \ B) := by
    intro i
    have e : box d l \ (fun x : Pt d => x + corner s (c i)) ⁻¹' B
        = (fun x : Pt d => x + corner s (c i)) ⁻¹' (cube (corner s (c i)) l \ B) := by
      rw [preimage_diff, cube_preimage, sub_self, box_eq_cube]
    rw [e, measure_preimage_add_right]
  have hfin : ∀ i, volume (cube (corner s (c i)) l \ B) ≠ ∞ := fun i =>
    measure_ne_top_of_subset diff_subset (bdd_cube _ hl).volume_ne_top
  rw [hpre, Measure.pi_pi]
  simp_rw [fun i => lam_apply_void hB.volume_ne_top (hBi i), hvol]
  rw [lam_apply_void (bdd_cells s hl c).volume_ne_top hBB,
    ← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum]
  congr 2
  rw [cells, iUnion_diff, measure_iUnion, tsum_fintype, ENNReal.toReal_sum fun i _ => hfin i]
  · intro i j hij
    refine Disjoint.mono diff_subset diff_subset ?_
    rw [Set.disjoint_left]
    intro x hx hy
    have := corner_gap hs (fun h => hij (hc h)) hx hy
    simp at this; linarith
  · exact fun i => (measurableSet_cube _ _).diff hBB

variable {φ J : Pt d → ℝ} {r s l γ t : ℝ} {c : ι → Site d} {X : ι → Conf d}

lemma shift_subset {Y : Conf d} (hY : Y.pts ⊆ box d l) (b : Site d) :
    (Y.shift (corner s b)).pts ⊆ cube (corner s b) l := by
  intro x hx k _
  have := hY hx k (mem_univ k)
  simp only [mem_Ico, Pi.sub_apply] at this ⊢
  constructor <;> linarith [this.1, this.2]

lemma glue_subset (hXl : ∀ i, (X i).pts ⊆ box d l) : (glue s c X).pts ⊆ cells s l c :=
  iUnion_mono fun i => shift_subset (hXl i) _

lemma cube_subset_blk (hls : l ≤ s) (b : Site d) : cube (corner s b) l ⊆ blk s b := by
  intro x hx k hk
  exact ⟨(hx k hk).1, (hx k hk).2.trans_le (by linarith)⟩

lemma glue_gap (hr : 1 ≤ r) (hls : l + r ≤ s) (hl : 0 ≤ l) (hc : Function.Injective c)
    (hXl : ∀ i, (X i).pts ⊆ box d l) {i j : ι} (hij : i ≠ j) {x y : Pt d}
    (hx : x ∈ ((X i).shift (corner s (c i))).pts) (hy : y ∈ ((X j).shift (corner s (c j))).pts) : r < ‖x - y‖ := by
  have := corner_gap (by linarith) (fun h => hij (hc h)) (shift_subset (hXl i) _ hx) (shift_subset (hXl j) _ hy)
  linarith

lemma glue_HC (hr : 1 ≤ r) (hls : l + r ≤ s) (hl : 0 ≤ l) (hc : Function.Injective c)
    (hXl : ∀ i, (X i).pts ⊆ box d l) (hX : ∀ i, HC (X i)) : HC (glue s c X) := by
  intro x hx y hy hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  obtain ⟨j, hj⟩ := mem_iUnion.1 hy
  by_cases hij : i = j
  · subst hij; exact (hX i).shift _ hi hj hne
  · exact (hr.trans (glue_gap hr hls hl hc hXl hij hi hj).le).trans (norm_le_eucl _)

/-- The number of points of a configuration in a cell. -/
noncomputable def cnt (l : ℝ) (Y : Conf d) : ℝ := ((ptsIn (core Y) (box d l)).card : ℝ)

lemma cnt_eq {Y : Conf d} (hY : HC Y) (hYl : Y.pts ⊆ box d l) : cnt l Y = Y.pts.ncard := by
  rw [cnt, core_eq hY, ncard_eq_card hYl]

lemma num_shift {Y : Conf d} (hY : HC Y) (hYl : Y.pts ⊆ box d l) (hls : l ≤ s) (b : Site d) :
    num s (Y.shift (corner s b)) b = cnt l Y := by
  rw [cnt_eq hY hYl, num, core_eq (hY.shift _), ← ncard_eq_card ((shift_subset hYl b).trans (cube_subset_blk hls b))]
  have e : (Y.shift (corner s b)).pts = (fun x => x + corner s b) '' Y.pts := by
    ext x
    simp only [Conf.shift, mem_setOf_eq, mem_image]
    constructor
    · intro h; exact ⟨_, h, by simp⟩
    · rintro ⟨y, hy, rfl⟩; simpa using hy
  rw [e, Set.ncard_image_of_injective _ (add_left_injective _)]

open Classical in
/-- The points of the glued configuration, cell by cell. -/
lemma glue_ptsIn (hr : 1 ≤ r) (hls : l + r ≤ s) (hl : 0 ≤ l) (hc : Function.Injective c)
    (hXl : ∀ i, (X i).pts ⊆ box d l) (hX : ∀ i, HC (X i)) :
    ptsIn (glue s c X) (cells s l c) =
      Finset.univ.biUnion fun i => ptsIn ((X i).shift (corner s (c i))) (blk s (c i)) := by
  have hs : 0 ≤ s := by linarith
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  rw [mem_ptsIn (glue_HC hr hls hl hc hXl hX) (bdd_cells s hl c)]
  constructor
  · rintro ⟨h, -⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact ⟨i, (mem_ptsIn ((hX i).shift _) (bdd_cube _ hs)).2
      ⟨hi, cube_subset_blk (by linarith) _ (shift_subset (hXl i) _ hi)⟩⟩
  · rintro ⟨i, hi⟩
    have h1 : x ∈ (glue s c X).pts := mem_iUnion.2 ⟨i, (mem_of_mem_ptsIn hi).1⟩
    exact ⟨h1, glue_subset hXl h1⟩

lemma glue_disj (hr : 1 ≤ r) (hls : l + r ≤ s) (hl : 0 ≤ l) (hc : Function.Injective c)
    (hXl : ∀ i, (X i).pts ⊆ box d l) : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι))
      fun i => ptsIn ((X i).shift (corner s (c i))) (blk s (c i)) := by
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx hy
  have := glue_gap hr hls hl hc hXl hij (mem_of_mem_ptsIn hx).1 (mem_of_mem_ptsIn hy).1
  simp at this; linarith

lemma glue_ncard (hr : 1 ≤ r) (hls : l + r ≤ s) (hl : 0 ≤ l) (hc : Function.Injective c)
    (hXl : ∀ i, (X i).pts ⊆ box d l) (hX : ∀ i, HC (X i)) :
    ((glue s c X).pts.ncard : ℝ) = ∑ i, cnt l (X i) := by
  classical
  rw [ncard_eq_card (glue_subset hXl), glue_ptsIn hr hls hl hc hXl hX,
    Finset.card_biUnion fun i _ j _ hij => glue_disj hr hls hl hc hXl (Finset.mem_coe.2 (Finset.mem_univ i))
      (Finset.mem_coe.2 (Finset.mem_univ j)) hij]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← num_shift (hX i) (hXl i) (show l ≤ s by linarith) (c i), num, core_eq ((hX i).shift _)]

open Classical in
/-- The energy of the glued configuration. The attraction inside of a cell is left out. -/
lemma glue_energy (hφ : IsShortForce φ r) (hJ : ∀ x, 0 ≤ J x) (hγ : 0 ≤ γ) (ht : 0 ≤ t) (hls : l + r ≤ s) (hl : 0 ≤ l)
    (hc : Function.Injective c) (hXl : ∀ i, (X i).pts ⊆ box d l) (hX : ∀ i, HC (X i)) :
    energy (pot φ (fun x => t * J x) γ) (glue s c X) ≤ ∑ i, energy φ (X i)
      - t / 2 * ∑ i, ∑ j, if i = j then 0 else
          eb (kac J γ) s ((X i).shift (corner s (c i))) ((X j).shift (corner s (c j))) (c i) (c j) := by
  have hr := hφ.one_le
  have hs : 0 ≤ s := by linarith
  set u := pot φ (fun x => t * J x) γ with hu
  set Y : ι → Conf d := fun i => (X i).shift (corner s (c i)) with hY
  have hYc : ∀ i, HC (Y i) := fun i => (hX i).shift _
  have hE : energy u (glue s c X)
      = (1 / 2) * ∑ i, ∑ j, cross u (Y i) (blk s (c i)) (Y j) (blk s (c j)) := by
    rw [energy_eq_cross (glue_HC hr hls hl hc hXl hX) (bdd_cells s hl c) (glue_subset hXl), cross,
      glue_ptsIn hr hls hl hc hXl hX, Finset.sum_biUnion (glue_disj hr hls hl hc hXl)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_biUnion (glue_disj hr hls hl hc hXl), Finset.sum_comm]
    rfl
  have hEi : ∀ i, energy φ (X i) = (1 / 2) * cross φ (Y i) (blk s (c i)) (Y i) (blk s (c i)) := by
    intro i
    rw [hY, cross_shift]
    have e : (fun x : Pt d => x + corner s (c i)) ⁻¹' blk s (c i) = cube 0 s := by
      rw [blk, cube_preimage, sub_self]
    rw [e]
    refine energy_eq_cross (hX i) (bdd_cube _ hs) ((hXl i).trans ?_)
    rw [← box_eq_cube]; exact box_mono (by linarith)
  have hdiag : ∀ i, cross u (Y i) (blk s (c i)) (Y i) (blk s (c i))
      ≤ cross φ (Y i) (blk s (c i)) (Y i) (blk s (c i)) := by
    intro i
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    split_ifs
    · exact le_rfl
    · have : 0 ≤ γ ^ d * (t * J (γ • (x - y))) := mul_nonneg (by positivity) (mul_nonneg ht (hJ _))
      simp only [hu, pot]; linarith
  have hoff : ∀ i j, i ≠ j → cross u (Y i) (blk s (c i)) (Y j) (blk s (c j))
      = -t * eb (kac J γ) s (Y i) (Y j) (c i) (c j) := by
    intro i j hij
    rw [eb, core_eq (hYc i), core_eq (hYc j), cross, cross, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    split_ifs
    · simp
    · have h1 := glue_gap hr hls hl hc hXl hij (mem_of_mem_ptsIn hx).1 (mem_of_mem_ptsIn hy).1
      simp only [hu, pot, kac]
      rw [hφ.range _ (h1.le.trans (norm_le_eucl _))]
      ring
  rw [hE]
  have h1 : ∀ i, ∑ j, cross u (Y i) (blk s (c i)) (Y j) (blk s (c j)) ≤
      2 * energy φ (X i) - t * ∑ j, if i = j then 0 else eb (kac J γ) s (Y i) (Y j) (c i) (c j) := by
    intro i
    calc ∑ j, cross u (Y i) (blk s (c i)) (Y j) (blk s (c j))
        ≤ ∑ j, ((if i = j then 2 * energy φ (X i) else 0)
            + -t * if i = j then 0 else eb (kac J γ) s (Y i) (Y j) (c i) (c j)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with hij
          · subst hij; rw [hEi i]; have := hdiag i; linarith
          · rw [hoff i j hij, zero_add]
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]; ring
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) => h1 i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  linarith

end Glue

/-! ## Moments of a product law -/

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [SigmaFinite ν] {ι : Type*} [Fintype ι]
  {w N : Ω → ℝ} {Ξ m : ℝ}

open Classical in
/-- The first moments of the product law with the density `∏ w`. -/
lemma moment_one (hw : Integrable w ν) (hwN : Integrable (fun x => w x * N x) ν) (hΞ : ∫ x, w x ∂ν = Ξ)
    (hm : ∫ x, w x * N x ∂ν = m * Ξ) (i : ι) :
    Integrable (fun x : ι → Ω => (∏ k, w (x k)) * N (x i)) (Measure.pi fun _ : ι => ν) ∧
    ∫ x : ι → Ω, (∏ k, w (x k)) * N (x i) ∂(Measure.pi fun _ : ι => ν) = Ξ ^ Fintype.card ι * m := by
  have e : (fun x : ι → Ω => (∏ k, w (x k)) * N (x i))
      = fun x => ∏ k, (fun k y => w y * if k = i then N y else 1) k (x k) := by
    funext x
    simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  have h1 : ∀ k, Integrable ((fun k y => w y * if k = i then N y else 1) k) ν := by
    intro k
    by_cases h : k = i
    · simpa [h] using hwN
    · simpa [h] using hw
  have h2 : ∀ k, ∫ y, (fun k y => w y * if k = i then N y else 1) k y ∂ν = Ξ * if k = i then m else 1 := by
    intro k
    by_cases h : k = i
    · simp [h, hm, mul_comm]
    · simp [h, hΞ]
  rw [e]
  refine ⟨Integrable.fintype_prod h1, ?_⟩
  refine (integral_fintype_prod_eq_prod (μ := fun _ : ι => ν) (fun k y => w y * if k = i then N y else 1)).trans ?_
  rw [Finset.prod_congr rfl fun k _ => h2 k, Finset.prod_mul_distrib,
    Finset.prod_ite_eq', if_pos (Finset.mem_univ i), Finset.prod_const, Finset.card_univ]

open Classical in
/-- The mixed second moments of the product law with the density `∏ w`. -/
lemma moment_two (hw : Integrable w ν) (hwN : Integrable (fun x => w x * N x) ν) (hΞ : ∫ x, w x ∂ν = Ξ)
    (hm : ∫ x, w x * N x ∂ν = m * Ξ) {i j : ι} (hij : i ≠ j) :
    Integrable (fun x : ι → Ω => (∏ k, w (x k)) * (N (x i) * N (x j))) (Measure.pi fun _ : ι => ν) ∧
    ∫ x : ι → Ω, (∏ k, w (x k)) * (N (x i) * N (x j)) ∂(Measure.pi fun _ : ι => ν)
      = Ξ ^ Fintype.card ι * (m * m) := by
  have e : (fun x : ι → Ω => (∏ k, w (x k)) * (N (x i) * N (x j)))
      = fun x => ∏ k, (fun k y => w y * ((if k = i then N y else 1) * if k = j then N y else 1)) k (x k) := by
    funext x
    simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  have h1 : ∀ k, Integrable ((fun k y => w y * ((if k = i then N y else 1) * if k = j then N y else 1)) k) ν := by
    intro k
    by_cases h : k = i
    · have h' : k ≠ j := fun h' => hij (h.symm.trans h')
      simpa [h, hij] using hwN
    · by_cases h' : k = j
      · simpa [h', hij.symm] using hwN
      · simpa [h, h'] using hw
  have h2 : ∀ k, ∫ y, (fun k y => w y * ((if k = i then N y else 1) * if k = j then N y else 1)) k y ∂ν
      = Ξ * ((if k = i then m else 1) * if k = j then m else 1) := by
    intro k
    by_cases h : k = i
    · simp [h, hij, hm, mul_comm]
    · by_cases h' : k = j
      · simp [h', hij.symm, hm, mul_comm]
      · simp [h, h', hΞ]
  rw [e]
  refine ⟨Integrable.fintype_prod h1, ?_⟩
  refine (integral_fintype_prod_eq_prod (μ := fun _ : ι => ν)
    (fun k y => w y * ((if k = i then N y else 1) * if k = j then N y else 1))).trans ?_
  rw [Finset.prod_congr rfl fun k _ => h2 k, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ i), Finset.prod_ite_eq',
    if_pos (Finset.mem_univ j), Finset.prod_const, Finset.card_univ]

open Classical in
/-- Jensen's inequality for the exponential of a quadratic function of independent numbers with the mean `m`. -/
lemma jensen_pair (hw0 : ∀ x, 0 ≤ w x) (hw : Integrable w ν) (hwN : Integrable (fun x => w x * N x) ν)
    (hΞ : ∫ x, w x ∂ν = Ξ) (hm : ∫ x, w x * N x ∂ν = m * Ξ) (a : ι → ι → ℝ) (β κ : ℝ) {f : (ι → Ω) → ℝ}
    (hf : Integrable f (Measure.pi fun _ : ι => ν))
    (hle : ∀ᵐ x ∂(Measure.pi fun _ : ι => ν), (∏ k, w (x k)) *
      Real.exp (β * ∑ i, N (x i) + ∑ i, ∑ j, (if i = j then 0 else a i j * (N (x i) * N (x j))) + κ) ≤ f x) :
    Ξ ^ Fintype.card ι * Real.exp (β * (Fintype.card ι * m) + ∑ i, ∑ j, (if i = j then 0 else a i j * (m * m)) + κ)
      ≤ ∫ x, f x ∂(Measure.pi fun _ : ι => ν) := by
  set P := Measure.pi fun _ : ι => ν with hP
  set n := Fintype.card ι with hn
  set G : (ι → Ω) → ℝ := fun x =>
    β * ∑ i, N (x i) + ∑ i, ∑ j, (if i = j then 0 else a i j * (N (x i) * N (x j))) + κ with hG
  set g : ℝ := β * (n * m) + ∑ i, ∑ j, (if i = j then 0 else a i j * (m * m)) + κ with hg
  -- the mean value of `G`
  have h0 : Integrable (fun x : ι → Ω => ∏ k, w (x k)) P ∧ ∫ x : ι → Ω, ∏ k, w (x k) ∂P = Ξ ^ n := by
    refine ⟨Integrable.fintype_prod (f := fun _ => w) fun _ => hw, ?_⟩
    rw [hP, integral_fintype_prod_eq_pow w, hΞ]
  have hL : Integrable (fun x : ι → Ω => ∑ i, (∏ k, w (x k)) * N (x i)) P ∧
      ∫ x : ι → Ω, ∑ i, (∏ k, w (x k)) * N (x i) ∂P = n * (Ξ ^ n * m) := by
    refine ⟨integrable_finsetSum _ fun i _ => (moment_one hw hwN hΞ hm i).1, ?_⟩
    rw [integral_finsetSum _ fun i _ => (moment_one hw hwN hΞ hm i).1,
      Finset.sum_congr rfl fun i _ => (moment_one hw hwN hΞ hm i).2]
    simp [hn]
  have hQ1 : ∀ i j, Integrable (fun x : ι → Ω =>
      if i = j then 0 else a i j * ((∏ k, w (x k)) * (N (x i) * N (x j)))) P ∧
      ∫ x : ι → Ω, (if i = j then 0 else a i j * ((∏ k, w (x k)) * (N (x i) * N (x j)))) ∂P
        = Ξ ^ n * if i = j then 0 else a i j * (m * m) := by
    intro i j
    split_ifs with h
    · simp
    · refine ⟨(moment_two hw hwN hΞ hm h).1.const_mul _, ?_⟩
      rw [integral_const_mul, (moment_two hw hwN hΞ hm h).2]; ring
  have hQ : Integrable (fun x : ι → Ω => ∑ i, ∑ j,
      if i = j then 0 else a i j * ((∏ k, w (x k)) * (N (x i) * N (x j)))) P ∧
      ∫ x : ι → Ω, ∑ i, ∑ j, (if i = j then 0 else a i j * ((∏ k, w (x k)) * (N (x i) * N (x j)))) ∂P
        = Ξ ^ n * ∑ i, ∑ j, if i = j then 0 else a i j * (m * m) := by
    have h1 : ∀ i, Integrable (fun x : ι → Ω => ∑ j,
      if i = j then 0 else a i j * ((∏ k, w (x k)) * (N (x i) * N (x j)))) P := fun i =>
        integrable_finsetSum _ fun j _ => (hQ1 i j).1
    refine ⟨integrable_finsetSum _ fun i _ => h1 i, ?_⟩
    rw [integral_finsetSum _ fun i _ => h1 i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hQ1 i j).1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (hQ1 i j).2
  have hGw : ∀ x : ι → Ω, (∏ k, w (x k)) * G x = β * ∑ i, (∏ k, w (x k)) * N (x i)
      + ∑ i, ∑ j, (if i = j then 0 else a i j * ((∏ k, w (x k)) * (N (x i) * N (x j)))) + κ * ∏ k, w (x k) := by
    intro x
    simp only [hG, mul_add, Finset.mul_sum]
    refine congrArg₂ _ (congrArg₂ _ ?_ ?_) (mul_comm _ _)
    · exact Finset.sum_congr rfl fun i _ => by ring
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · simp
      · ring
  have hGi : Integrable (fun x : ι → Ω => (∏ k, w (x k)) * G x) P ∧
      ∫ x : ι → Ω, (∏ k, w (x k)) * G x ∂P = Ξ ^ n * g := by
    simp_rw [hGw]
    have h5 : Integrable (fun x : ι → Ω => β * ∑ i, (∏ k, w (x k)) * N (x i)
      + ∑ i, ∑ j, (if i = j then 0 else a i j * ((∏ k, w (x k)) * (N (x i) * N (x j))))) P :=
        (hL.1.const_mul β).add hQ.1
    refine ⟨h5.add (h0.1.const_mul κ), ?_⟩
    rw [integral_add h5 (h0.1.const_mul κ), integral_add (hL.1.const_mul β) hQ.1,
      integral_const_mul, integral_const_mul, hL.2, hQ.2, h0.2, hg]
    ring
  have hlin : Integrable (fun x : ι → Ω => Real.exp g * ((∏ k, w (x k)) * G x + (1 - g) * ∏ k, w (x k))) P :=
    (hGi.1.add (h0.1.const_mul _)).const_mul _
  calc Ξ ^ n * Real.exp g = ∫ x : ι → Ω, Real.exp g * ((∏ k, w (x k)) * G x + (1 - g) * ∏ k, w (x k)) ∂P := by
        rw [integral_const_mul, integral_add hGi.1 (h0.1.const_mul _), integral_const_mul, hGi.2, h0.2]; ring
    _ ≤ ∫ x, f x ∂P := by
        refine integral_mono_ae hlin hf ?_
        filter_upwards [hle] with x hx
        refine le_trans ?_ hx
        have h1 : 0 ≤ ∏ k, w (x k) := Finset.prod_nonneg fun k _ => hw0 _
        have h2 := Real.add_one_le_exp (G x - g)
        have h3 : Real.exp (G x) = Real.exp g * Real.exp (G x - g) := by rw [← Real.exp_add]; ring_nf
        change _ ≤ (∏ k, w (x k)) * Real.exp (G x)
        rw [h3]
        have h4 : 0 ≤ Real.exp g * ∏ k, w (x k) := mul_nonneg (Real.exp_pos _).le h1
        calc Real.exp g * ((∏ k, w (x k)) * G x + (1 - g) * ∏ k, w (x k))
            = (Real.exp g * ∏ k, w (x k)) * (G x - g + 1) := by ring
          _ ≤ (Real.exp g * ∏ k, w (x k)) * Real.exp (G x - g) := mul_le_mul_of_nonneg_left h2 h4
          _ = _ := by ring

end Moments

/-! ## The trial law -/

/-- The pair energy with the long force is tame. -/
lemma tame_pot {φ J : Pt d → ℝ} {r γ t : ℝ} (hφ : IsShortForce φ r) (hJ : IsLongForce J) (hγ : 0 < γ) (ht : 0 ≤ t) :
    ∃ C, Tame (pot φ (fun x => t * J x) γ) (r + 1 / γ) C := by
  obtain ⟨C, hu⟩ := hφ.tame
  obtain ⟨B, hB⟩ := hJ.bounded
  have hB0 : 0 ≤ B := (hJ.nonneg 0).trans (hB 0)
  have hγ1 : 0 < 1 / γ := by positivity
  have hC := hu.nonneg
  refine ⟨C + γ ^ d * (t * B), by linarith [hφ.one_le], by positivity, fun x => ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [pot, smul_neg, hφ.even, hJ.even]
  · unfold pot
    exact hφ.measurable.sub (((hJ.measurable.comp (measurable_const_smul γ)).const_mul t).const_mul _)
  · have h1 := abs_le.1 (hu.bounded x hx)
    have h2 : 0 ≤ γ ^ d * (t * J (γ • x)) := mul_nonneg (by positivity) (mul_nonneg ht (hJ.nonneg _))
    have h3 : γ ^ d * (t * J (γ • x)) ≤ γ ^ d * (t * B) := by have := hB (γ • x); gcongr
    simp only [pot]
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  · have h1 : φ x = 0 := hu.range x (by linarith)
    have h2 : J (γ • x) = 0 := by
      refine hJ.support _ fun h => ?_
      have h3 : ‖x‖ ≤ 1 / γ := by
        refine (pi_norm_le_iff_of_nonneg hγ1.le).2 fun k => ?_
        have h4 := h k (mem_univ k)
        simp only [Pi.smul_apply, smul_eq_mul, mem_Icc] at h4
        have h5 : |x k| * γ = |γ * x k| := by rw [abs_mul, abs_of_pos hγ, mul_comm]
        rw [Real.norm_eq_abs, le_div_iff₀ hγ, h5, abs_le]
        exact h4
      linarith [hφ.one_le]
    simp only [pot, h1, h2]; ring

lemma measurable_cnt {l : ℝ} (hl : 0 ≤ l) : Measurable (cnt l : Conf d → ℝ) :=
  measurable_card measurable_core HC_core (bdd_box hl) (measurableSet_box l)

lemma cnt_nonneg (l : ℝ) (Y : Conf d) : 0 ≤ cnt l Y := Nat.cast_nonneg _

lemma cnt_le {l : ℝ} (hl : 0 ≤ l) (Y : Conf d) : cnt l Y ≤ cellBound (fun _ : Fin d => l) := by
  have := card_ptsIn_rect (HC_core Y) (0 : Pt d) (fun _ => l) fun _ => hl
  rw [cnt, box_eq_cube]; exact this

lemma integrable_weight_cnt {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (μ : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    Integrable (fun X => weight u μ X * cnt l X) (lam (box d l)) := by
  refine (integrable_weight hu μ (bdd_box hl) (measurableSet_box l)).mul_bdd (c := cellBound (fun _ : Fin d => l))
    (measurable_cnt hl).aestronglyMeasurable (Eventually.of_forall fun X => ?_)
  rw [Real.norm_of_nonneg (cnt_nonneg _ _)]; exact cnt_le hl X

/-- Each finite set of sites lies in a cube. -/
lemma exists_near (F : Finset (Site d)) : ∃ D : ℕ, F ⊆ near d D := by
  classical
  refine ⟨F.sup fun k => Finset.univ.sup fun i => (k i).natAbs, fun k hk => ?_⟩
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
  have h1 : (k i).natAbs ≤ Finset.univ.sup fun i => (k i).natAbs :=
    Finset.le_sup (f := fun i => (k i).natAbs) (Finset.mem_univ i)
  have h2 : (Finset.univ.sup fun i => (k i).natAbs) ≤ F.sup fun k => Finset.univ.sup fun i => (k i).natAbs :=
    Finset.le_sup (f := fun k : Site d => Finset.univ.sup fun i => (k i).natAbs) hk
  have h3 := h1.trans h2
  omega

open Classical in
/-- The lower bound for the partition function of finitely many cells. -/
lemma trial_bound {φ J : Pt d → ℝ} {r γ t l μ μ₀ m ε : ℝ} (hφ : IsShortForce φ r) (hJ : IsLongForce J) (hγ : 0 < γ)
    (ht : 0 ≤ t) (hl : 0 < l) {ι : Type*} [Fintype ι] {c : ι → Site d} (hc : Function.Injective c)
    {e : Site d → ℝ} (he0 : ∀ k, 0 ≤ e k) (he : ∀ D, ∑ k ∈ near d D, e k ≤ ε)
    (hE : ∀ X Y : Conf d, ∀ b k : Site d, |eb (kac J γ) (l + r) X Y b (b + k)
      - (l + r) ^ d * jj J ((l + r) * γ) k * nn (l + r) r X b * nn (l + r) r Y (b + k)| ≤ (l + r) ^ d * e k)
    (hm : ∫ X, weight φ μ₀ X * cnt l X ∂(lam (box d l)) = m * xi φ μ₀ (box d l)) :
    Fintype.card ι * Real.log (xi φ μ₀ (box d l)) + (μ - μ₀) * (Fintype.card ι * m)
      + t / 2 * ((l + r) ^ d / ((l + r + r) ^ d) ^ 2 * (m * m) *
          ∑ i, ∑ j, if i = j then 0 else jj J ((l + r) * γ) (c j - c i))
      - t / 2 * (Fintype.card ι * ((l + r) ^ d * ε))
      ≤ Real.log (xi (pot φ (fun x => t * J x) γ) μ (cells (l + r) l c)) := by
  have hr := hφ.one_le
  obtain ⟨C, hu⟩ := hφ.tame
  obtain ⟨C', hu'⟩ := tame_pot hφ hJ hγ ht
  set s := l + r with hs
  have hs0 : 0 < s := by linarith
  have hls : l ≤ s := by linarith
  have hB := bdd_box (d := d) hl.le
  have hBm := measurableSet_box (d := d) l
  haveI := isFiniteMeasure_lam hB.volume_ne_top
  set u := pot φ (fun x => t * J x) γ with hud
  set Ξ := xi φ μ₀ (box d l) with hΞ
  have hΞ0 : 0 < Ξ := xi_pos hu μ₀ hB hBm
  set n := Fintype.card ι with hn
  have hcB := bdd_cells s hl.le c
  have hcm := measurableSet_cells s l c
  have hglue := lam_glue (d := d) hs0 hl.le hls hc
  have hfi : Integrable (fun X : ι → Conf d => weight u μ (glue s c X)) (Measure.pi fun _ : ι => lam (box d l)) := by
    have h1 := integrable_weight hu' μ hcB hcm
    rw [← hglue] at h1
    exact h1.comp_measurable (measurable_glue s c)
  have hxi : xi u μ (cells s l c) = ∫ X : ι → Conf d, weight u μ (glue s c X) ∂(Measure.pi fun _ : ι => lam (box d l)) := by
    have h1 := integrable_weight hu' μ hcB hcm
    rw [← hglue] at h1
    rw [xi, ← hglue, integral_map (measurable_glue s c).aemeasurable h1.1]
  set a : ι → ι → ℝ := fun i j => t / 2 * (s ^ d * jj J (s * γ) (c j - c i) / ((s + r) ^ d) ^ 2) with ha
  have hsubset : ∀ᵐ X ∂(Measure.pi fun _ : ι => lam (box d l)), ∀ i, (X i).pts ⊆ box d l := by
    rw [ae_all_iff]
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : ι => lam (box d l)) (i := i)).eventually
      (ae_lam_subset hBm hB.volume_ne_top)
  have hsum_e : ∀ i, ∑ j, e (c j - c i) ≤ ε := by
    intro i
    obtain ⟨D, hD⟩ := exists_near (Finset.univ.image fun j => c j - c i)
    refine le_trans ?_ ((Finset.sum_le_sum_of_subset_of_nonneg hD fun k _ _ => he0 k).trans (he D))
    rw [Finset.sum_image fun j _ j' _ h => hc (sub_left_injective h)]
  have key := jensen_pair (ν := lam (box d l)) (weight_nonneg φ μ₀) (integrable_weight hu μ₀ hB hBm)
    (integrable_weight_cnt hu μ₀ hl.le) hΞ.symm hm a (μ - μ₀) (-(t / 2 * (n * (s ^ d * ε)))) hfi ?_
  · rw [← hxi] at key
    have h1 := Real.log_le_log (by positivity) key
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at h1
    refine le_trans (le_of_eq ?_) h1
    have h2 : ∑ i, ∑ j, (if i = j then 0 else a i j * (m * m))
        = t / 2 * (s ^ d / ((s + r) ^ d) ^ 2 * (m * m) * ∑ i, ∑ j, if i = j then 0 else jj J (s * γ) (c j - c i)) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · simp
      · simp only [ha]; ring
    rw [h2]; ring
  · filter_upwards [hsubset] with X hXl
    by_cases hX : ∀ i, HC (X i)
    swap
    · rw [not_forall] at hX
      obtain ⟨i, hi⟩ := hX
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [weight, if_neg hi]), zero_mul]
      exact weight_nonneg _ _ _
    have hN : ∀ i, (X i).pts.ncard = cnt l (X i) := fun i => (cnt_eq (hX i) (hXl i)).symm
    have hen := glue_energy (s := s) (c := c) hφ hJ.nonneg hγ.le ht (le_of_eq hs.symm) hl.le hc hXl hX
    have hw : ∀ i, weight φ μ₀ (X i) = Real.exp (-(energy φ (X i)) + μ₀ * cnt l (X i)) := fun i => by
      rw [weight, if_pos (hX i), hN i]
    rw [weight, if_pos (glue_HC hr (le_of_eq hs.symm) hl.le hc hXl hX),
      glue_ncard hr (le_of_eq hs.symm) hl.le hc hXl hX, Finset.prod_congr rfl fun i _ => hw i, ← Real.exp_sum,
      ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    -- the block approximation
    have hpair : ∀ i j, (if i = j then 0 else s ^ d * jj J (s * γ) (c j - c i) / ((s + r) ^ d) ^ 2 *
        (cnt l (X i) * cnt l (X j))) - s ^ d * e (c j - c i) ≤
        if i = j then 0 else
          eb (kac J γ) s ((X i).shift (corner s (c i))) ((X j).shift (corner s (c j))) (c i) (c j) := by
      intro i j
      have h0 : 0 ≤ s ^ d * e (c j - c i) := mul_nonneg (by positivity) (he0 _)
      split_ifs with hij
      · linarith
      · have h1 := (abs_le.1 (hE ((X i).shift (corner s (c i))) ((X j).shift (corner s (c j))) (c i) (c j - c i))).1
        rw [add_sub_cancel, nn, nn, num_shift (hX i) (hXl i) hls, num_shift (hX j) (hXl j) hls] at h1
        have e1 : s ^ d * jj J (s * γ) (c j - c i) / ((s + r) ^ d) ^ 2 * (cnt l (X i) * cnt l (X j))
            = s ^ d * jj J (s * γ) (c j - c i) * (cnt l (X i) / (s + r) ^ d) * (cnt l (X j) / (s + r) ^ d) := by
          field_simp
        rw [e1]; linarith
    have hsum : ∑ i, ∑ j, (if i = j then 0 else s ^ d * jj J (s * γ) (c j - c i) / ((s + r) ^ d) ^ 2 *
        (cnt l (X i) * cnt l (X j))) - n * (s ^ d * ε) ≤
        ∑ i, ∑ j, if i = j then 0 else
          eb (kac J γ) s ((X i).shift (corner s (c i))) ((X j).shift (corner s (c j))) (c i) (c j) := by
      have h1 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
        Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset ι)) => hpair i j
      simp only [Finset.sum_sub_distrib] at h1
      have h2 : ∑ i : ι, ∑ j : ι, s ^ d * e (c j - c i) ≤ n * (s ^ d * ε) := by
        calc ∑ i : ι, ∑ j : ι, s ^ d * e (c j - c i) ≤ ∑ _i : ι, s ^ d * ε := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left (hsum_e i) (by positivity)
          _ = _ := by simp [hn]
      linarith
    have ht2 : 0 ≤ t / 2 := by linarith
    have h3 := mul_le_mul_of_nonneg_left hsum ht2
    have h4 : ∑ i, ∑ j, (if i = j then 0 else a i j * (cnt l (X i) * cnt l (X j)))
        = t / 2 * ∑ i, ∑ j, (if i = j then 0 else s ^ d * jj J (s * γ) (c j - c i) / ((s + r) ^ d) ^ 2 *
        (cnt l (X i) * cnt l (X j))) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · simp
      · simp only [ha]; ring
    rw [h4, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [mul_sub] at h3
    linarith

/-! ## Many cells -/

/-- The cubes near the origin carry the whole integral of `J`. -/
lemma integral_le_sum_jj {J : Pt d → ℝ} (hJ : IsLongForce J) {δ : ℝ} (hδ : 0 < δ) {D : ℕ} (hD : 1 / δ + 1 ≤ D) :
    ∫ x, J x ≤ ∑ k ∈ near d D, jj J δ k := by
  have h1 : ∑ k ∈ near d D, jj J δ k = ∫ x in ⋃ k ∈ near d D, mcube δ k, J x := by
    rw [integral_biUnion_finset _ (fun k _ => measurableSet_mcube δ k) ?_ fun k _ => hJ.integrable.integrableOn]
    · rfl
    · intro k _ k' _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx hx'
      exact hne (((mem_mcube hδ).1 hx).symm.trans ((mem_mcube hδ).1 hx'))
  rw [h1, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro x hx
  refine hJ.support x fun hx1 => hx ?_
  refine mem_iUnion₂.2 ⟨idx δ x, ?_, (mem_mcube hδ).2 rfl⟩
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
  have h2 := hx1 i (mem_univ i)
  simp only [mem_Icc] at h2
  have h3 : -(1 / δ) ≤ x i / δ := by rw [← neg_div]; gcongr; exact h2.1
  have h4 : x i / δ ≤ 1 / δ := by gcongr; exact h2.2
  constructor
  · refine Int.le_floor.2 ?_
    push_cast; linarith
  · have h5 := Int.floor_le (x i / δ + 1 / 2)
    have h6 : ((idx δ x i : ℤ) : ℝ) ≤ D := by simp only [idx]; linarith
    exact_mod_cast h6

/-- The sum over the pairs of cells in a large cube. -/
lemma lattice_sum {J : Pt d → ℝ} (hJ : IsLongForce J) {δ : ℝ} (hδ : 0 < δ) {D K : ℕ} (hD : 1 / δ + 1 ≤ D)
    (hK : 2 * D ≤ K) : ((K:ℝ) - 2 * D) ^ d * ((∫ x, J x) - jj J δ 0) ≤
      ∑ a ∈ latBox d K, ∑ b ∈ latBox d K, if a = b then 0 else jj J δ (b - a) := by
  classical
  set f : Site d → ℝ := fun k => if k = 0 then 0 else jj J δ k with hf
  have hf0 : ∀ k, 0 ≤ f k := fun k => by
    simp only [hf]; split_ifs
    · exact le_rfl
    · exact jj_nonneg hJ.nonneg δ k
  have hF : ∀ a b : Site d, (if a = b then 0 else jj J δ (b - a)) = f (b - a) := by
    intro a b
    simp only [hf, sub_eq_zero, eq_comm (a := a)]
  simp_rw [hF]
  have h0 : (0 : Site d) ∈ near d D := Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ⟨by simp, by simp⟩
  have h1 : (∫ x, J x) - jj J δ 0 ≤ ∑ k ∈ near d D, f k := by
    have h2 := integral_le_sum_jj hJ hδ hD
    rw [← Finset.add_sum_erase _ _ h0] at h2
    rw [← Finset.add_sum_erase _ _ h0]
    have h3 : ∑ k ∈ (near d D).erase 0, f k = ∑ k ∈ (near d D).erase 0, jj J δ k :=
      Finset.sum_congr rfl fun k hk => if_neg (Finset.ne_of_mem_erase hk)
    rw [h3, show f 0 = 0 from if_pos rfl]
    linarith
  set I : Finset (Site d) := Fintype.piFinset fun _ => Finset.Ico (D : ℤ) (K - D) with hI
  have hIc : (I.card : ℝ) = ((K:ℝ) - 2 * D) ^ d := by
    rw [hI, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Ico]
    have : (((K:ℤ) - D - D).toNat : ℝ) = (K:ℝ) - 2 * D := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; ring
    push_cast
    rw [this]
  have hIs : I ⊆ latBox d K := by
    intro a ha
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ?_
    have := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 ha i)
    omega
  have h4 : ∀ a ∈ I, ∑ k ∈ near d D, f k ≤ ∑ b ∈ latBox d K, f (b - a) := by
    intro a ha
    have h5 : ∑ k ∈ near d D, f k = ∑ b ∈ (near d D).image (fun k => a + k), f (b - a) := by
      rw [Finset.sum_image fun k _ k' _ h => add_right_injective a h]
      simp
    rw [h5]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun b _ _ => hf0 _
    intro b hb
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hb
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ?_
    have h6 := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 ha i)
    have h7 := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hk i)
    simp only [Pi.add_apply]
    omega
  calc ((K:ℝ) - 2 * D) ^ d * ((∫ x, J x) - jj J δ 0) ≤ I.card * ∑ k ∈ near d D, f k := by
        rw [hIc]
        refine mul_le_mul_of_nonneg_left h1 (pow_nonneg ?_ _)
        have : ((2 * D : ℕ) : ℝ) ≤ K := by exact_mod_cast hK
        push_cast at this; linarith
    _ = ∑ _a ∈ I, ∑ k ∈ near d D, f k := by simp
    _ ≤ ∑ a ∈ I, ∑ b ∈ latBox d K, f (b - a) := Finset.sum_le_sum h4
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hIs fun a _ _ => Finset.sum_nonneg fun b _ => hf0 _

/-- The lower bound for the pressure from the trial law, per volume. -/
lemma trial_pressure {φ J : Pt d → ℝ} {r γ t l μ μ₀ m ε : ℝ} (hφ : IsShortForce φ r) (hJ : IsLongForce J) (hγ : 0 < γ)
    (ht : 0 ≤ t) (hl : 0 < l) {e : Site d → ℝ} (he0 : ∀ k, 0 ≤ e k) (he : ∀ D, ∑ k ∈ near d D, e k ≤ ε)
    (hE : ∀ X Y : Conf d, ∀ b k : Site d, |eb (kac J γ) (l + r) X Y b (b + k)
      - (l + r) ^ d * jj J ((l + r) * γ) k * nn (l + r) r X b * nn (l + r) r Y (b + k)| ≤ (l + r) ^ d * e k)
    (hm : ∫ X, weight φ μ₀ X * cnt l X ∂(lam (box d l)) = m * xi φ μ₀ (box d l)) :
    (Real.log (xi φ μ₀ (box d l)) + (μ - μ₀) * m) / (l + r) ^ d
      + t / 2 * (((∫ x, J x) - jj J ((l + r) * γ) 0) * (m / (l + r + r) ^ d) ^ 2 - ε)
      ≤ pressure (pot φ (fun x => t * J x) γ) μ := by
  classical
  have hr := hφ.one_le
  obtain ⟨C', hu'⟩ := tame_pot hφ hJ hγ ht
  set s := l + r with hs
  have hs0 : 0 < s := by linarith
  have hls : l ≤ s := by linarith
  set u := pot φ (fun x => t * J x) γ with hud
  set Λ := Real.log (xi φ μ₀ (box d l)) with hΛ
  set P := (Λ + (μ - μ₀) * m) / s ^ d with hP
  set A := (∫ x, J x) - jj J (s * γ) 0 with hA
  set Q := A * (m / (s + r) ^ d) ^ 2 with hQ
  have hδ : 0 < s * γ := by positivity
  obtain ⟨D, hD⟩ := exists_nat_ge (1 / (s * γ) + 1)
  have hup : Tendsto (fun K : ℕ => Real.log (xi u μ (box d (K * s))) / ((K:ℝ) * s) ^ d) atTop (𝓝 (pressure u μ)) :=
    (pressure_spec hu' μ).1.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hs0)
  have hlow : Tendsto (fun K : ℕ => P + t / 2 * ((1 - (2 * D : ℝ) / K) ^ d * Q - ε)) atTop
      (𝓝 (P + t / 2 * ((1 - 0) ^ d * Q - ε))) := by
    have h1 : Tendsto (fun K : ℕ => (2 * D : ℝ) / K) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    exact ((((((tendsto_const_nhds (x := (1:ℝ))).sub h1).pow d).mul_const Q).sub_const ε).const_mul (t / 2)).const_add P
  rw [sub_zero, one_pow, one_mul] at hlow
  refine le_of_tendsto_of_tendsto hlow hup ?_
  filter_upwards [eventually_ge_atTop (2 * D), eventually_gt_atTop 0] with K hK hK0
  have hKr : (0:ℝ) < K := by exact_mod_cast hK0
  rw [le_div_iff₀ (by positivity)]
  have h1 := trial_bound (μ := μ) hφ hJ hγ ht hl (c := fun b : latBox d K => (b : Site d)) Subtype.val_injective
    he0 he hE hm
  have h2 : xi u μ (cells s l fun b : latBox d K => (b : Site d)) ≤ xi u μ (box d (K * s)) :=
    xi_mono hu' μ (bdd_box (by positivity)) (measurableSet_cells _ _ _) (measurableSet_box _)
      (iUnion_subset fun b => cube_corner_subset hs0 hls b.2)
  have h3 := h1.trans (Real.log_le_log (xi_pos hu' μ (bdd_cells _ hl.le _) (measurableSet_cells _ _ _)) h2)
  have h4 : (∑ i : latBox d K, ∑ j : latBox d K, if i = j then 0 else jj J (s * γ) ((j : Site d) - (i : Site d)))
      = ∑ a ∈ latBox d K, ∑ b ∈ latBox d K, if a = b then 0 else jj J (s * γ) (b - a) := by
    rw [← Finset.sum_coe_sort (latBox d K)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_coe_sort (latBox d K)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Subtype.ext_iff]
  have h5 := lattice_sum hJ hδ hD hK
  rw [Fintype.card_coe, card_latBox] at h3
  have hKD : (1 - (2 * D : ℝ) / K) ^ d * (K:ℝ) ^ d = ((K:ℝ) - 2 * D) ^ d := by
    rw [← mul_pow]; congr 1; field_simp
  have hc0 : 0 ≤ t / 2 * (s ^ d / ((s + r) ^ d) ^ 2 * (m * m)) := by
    have : 0 ≤ m * m := mul_self_nonneg m
    have : 0 < s + r := by linarith
    positivity
  have h6 := mul_le_mul_of_nonneg_left h5 hc0
  have e1 : (P + t / 2 * ((1 - (2 * D : ℝ) / K) ^ d * Q - ε)) * ((K:ℝ) * s) ^ d
      = (K:ℝ) ^ d * (P * s ^ d) + t / 2 * (s ^ d / ((s + r) ^ d) ^ 2 * (m * m)) *
        (((1 - (2 * D : ℝ) / K) ^ d * (K:ℝ) ^ d) * A) - t / 2 * ((K:ℝ) ^ d * (s ^ d * ε)) := by
    rw [mul_pow, hQ, div_pow]; ring
  have e2 : P * s ^ d = Λ + (μ - μ₀) * m := div_mul_cancel₀ _ (by positivity)
  rw [e1, e2, hKD]
  refine le_trans ?_ h3
  push_cast
  have h7 : ∑ a ∈ latBox d K, ∑ b ∈ latBox d K, (if a = b then 0 else jj J (s * γ) (b - a))
      = ∑ i : latBox d K, ∑ j : latBox d K, if i = j then 0 else jj J (s * γ) ((j : Site d) - (i : Site d)) := h4.symm
  rw [h7] at h6
  have h8 : ∑ i : latBox d K, ∑ j : latBox d K, (if i = j then 0 else jj J (s * γ) ((j : Site d) - (i : Site d)))
      = ∑ i : latBox d K, ∑ j : latBox d K,
        @ite _ (i = j) (Classical.propDecidable _) 0 (jj J (s * γ) ((j : Site d) - (i : Site d))) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr
  rw [h8] at h6
  linarith

/-! ## The choice of the chemical potential -/

section Choice

variable {u : Pt d → ℝ} {R C l : ℝ}

lemma weight_change (μ μ' : ℝ) (hl : 0 ≤ l) :
    ∀ᵐ X ∂(lam (box d l)), weight u μ' X = weight u μ X * Real.exp ((μ' - μ) * cnt l X) := by
  filter_upwards [ae_lam_subset (measurableSet_box (d := d) l) (bdd_box hl).volume_ne_top] with X hX
  by_cases h : HC X
  · rw [weight, if_pos h, weight, if_pos h, cnt_eq h hX, ← Real.exp_add]
    congr 1; ring
  · rw [weight, if_neg h, weight, if_neg h, zero_mul]

/-- The logarithm of the partition function is Lipschitz continuous in the chemical potential. -/
lemma log_xi_lip (hu : Tame u R C) (hl : 0 ≤ l) (μ μ' : ℝ) :
    Real.log (xi u μ' (box d l)) ≤ Real.log (xi u μ (box d l)) + |μ' - μ| * cellBound (fun _ : Fin d => l) := by
  have hB := bdd_box (d := d) hl
  have hBm := measurableSet_box (d := d) l
  have h1 : xi u μ' (box d l) ≤ xi u μ (box d l) * Real.exp (|μ' - μ| * cellBound (fun _ : Fin d => l)) := by
    rw [xi, xi, ← integral_mul_const]
    refine integral_mono_ae (integrable_weight hu μ' hB hBm) ((integrable_weight hu μ hB hBm).mul_const _) ?_
    filter_upwards [weight_change (u := u) μ μ' hl] with X hX
    rw [hX]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (weight_nonneg _ _ _)
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (cnt_nonneg l X)).trans
      (mul_le_mul_of_nonneg_left (cnt_le hl X) (abs_nonneg _))
  have h2 := Real.log_le_log (xi_pos hu μ' hB hBm) h1
  rwa [Real.log_mul (xi_pos hu μ hB hBm).ne' (Real.exp_pos _).ne', Real.log_exp] at h2

/-- There is a chemical potential for which the mean number of particles is `m`. -/
lemma exists_mu (hu : Tame u R C) (hl : 0 ≤ l) {m M : ℝ} (hM : 0 < M)
    (h1 : Real.log (xi u 0 (box d l)) < Real.log (xi u M (box d l)) - M * m)
    (h2 : Real.log (xi u 0 (box d l)) < Real.log (xi u (-M) (box d l)) + M * m) :
    ∃ μ₀ ∈ Icc (-M) M, ∫ X, weight u μ₀ X * cnt l X ∂(lam (box d l)) = m * xi u μ₀ (box d l) := by
  have hB := bdd_box (d := d) hl
  have hBm := measurableSet_box (d := d) l
  haveI := isFiniteMeasure_lam hB.volume_ne_top
  set F : ℝ → ℝ := fun μ => Real.log (xi u μ (box d l)) - μ * m with hF
  have hcont : Continuous F := by
    have h3 : LipschitzWith (Real.toNNReal (cellBound (fun _ : Fin d => l))) fun μ => Real.log (xi u μ (box d l)) := by
      refine LipschitzWith.of_dist_le' fun μ μ' => ?_
      have h4 := log_xi_lip hu hl μ μ'
      have h5 := log_xi_lip hu hl μ' μ
      rw [abs_sub_comm] at h4
      rw [Real.dist_eq, Real.dist_eq, abs_le]
      constructor <;> linarith
    exact h3.continuous.sub (continuous_id.mul continuous_const)
  obtain ⟨μ₀, hμ₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by linarith : -M ≤ M)) hcont.continuousOn
  have h0 : F μ₀ ≤ F 0 := hmin ⟨by linarith, hM.le⟩
  have hF0 : F 0 = Real.log (xi u 0 (box d l)) := by simp [hF]
  have hne1 : μ₀ ≠ M := by
    rintro rfl
    rw [hF0] at h0; simp only [hF] at h0; linarith
  have hne2 : μ₀ ≠ -M := by
    rintro rfl
    rw [hF0] at h0; simp only [hF] at h0; linarith
  have hlt1 : μ₀ < M := lt_of_le_of_ne hμ₀.2 hne1
  have hlt2 : -M < μ₀ := lt_of_le_of_ne hμ₀.1 (Ne.symm hne2)
  refine ⟨μ₀, hμ₀, ?_⟩
  set Ξ := xi u μ₀ (box d l) with hΞ
  have hΞ0 : 0 < Ξ := xi_pos hu μ₀ hB hBm
  have hwi := integrable_weight hu μ₀ hB hBm
  have hwc := integrable_weight_cnt hu μ₀ hl
  set I := ∫ X, weight u μ₀ X * cnt l X ∂(lam (box d l)) with hI
  set b := cellBound (fun _ : Fin d => l) + |m| + 1 with hb
  have hcb : 0 ≤ cellBound (fun _ : Fin d => l) := cellBound_nonneg fun _ => hl
  have hb0 : 0 < b := by have := abs_nonneg m; linarith
  have hbd : ∀ X : Conf d, |cnt l X - m| ≤ b := by
    intro X
    have h3 := cnt_le hl X
    have h4 := cnt_nonneg l X
    have h5 := le_abs_self m
    have h6 := neg_abs_le m
    rw [abs_le]; constructor <;> linarith
  -- the second order expansion
  have key : ∀ h : ℝ, |h| * b ≤ 1 → μ₀ + h ∈ Icc (-M) M → 0 ≤ h * (I - m * Ξ) + h ^ 2 * b ^ 2 * Ξ := by
    intro h hh hmem
    have h3 : F μ₀ ≤ F (μ₀ + h) := hmin hmem
    have hpos := xi_pos hu (μ₀ + h) hB hBm
    have h4 : Ξ ≤ xi u (μ₀ + h) (box d l) * Real.exp (-(h * m)) := by
      rw [← Real.log_le_log_iff hΞ0 (by positivity), Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp]
      simp only [hF] at h3; linarith
    have h5 : xi u (μ₀ + h) (box d l) * Real.exp (-(h * m)) ≤
        ∫ X, (weight u μ₀ X + (h * (weight u μ₀ X * cnt l X) - h * m * weight u μ₀ X)
          + h ^ 2 * b ^ 2 * weight u μ₀ X) ∂(lam (box d l)) := by
      rw [xi, ← integral_mul_const]
      refine integral_mono_ae ((integrable_weight hu _ hB hBm).mul_const _)
        ((hwi.add ((hwc.const_mul h).sub (hwi.const_mul (h * m)))).add (hwi.const_mul _)) ?_
      filter_upwards [weight_change (u := u) μ₀ (μ₀ + h) hl] with X hX
      rw [hX, add_sub_cancel_left, mul_assoc, ← Real.exp_add]
      have h6 : |h * (cnt l X - m)| ≤ 1 := by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hbd X) (abs_nonneg h)).trans hh
      have h7 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h6)).2
      have h8 : (h * (cnt l X - m)) ^ 2 ≤ h ^ 2 * b ^ 2 := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg h)
        rw [← sq_abs (cnt l X - m)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbd X) 2
      have h9 : h * cnt l X + -(h * m) = h * (cnt l X - m) := by ring
      rw [h9]
      have h10 : Real.exp (h * (cnt l X - m)) ≤ 1 + h * (cnt l X - m) + h ^ 2 * b ^ 2 := by linarith
      calc weight u μ₀ X * Real.exp (h * (cnt l X - m))
          ≤ weight u μ₀ X * (1 + h * (cnt l X - m) + h ^ 2 * b ^ 2) :=
            mul_le_mul_of_nonneg_left h10 (weight_nonneg _ _ _)
        _ = _ := by ring
    have h6 : ∫ X, (weight u μ₀ X + (h * (weight u μ₀ X * cnt l X) - h * m * weight u μ₀ X)
          + h ^ 2 * b ^ 2 * weight u μ₀ X) ∂(lam (box d l)) = Ξ + (h * I - h * m * Ξ) + h ^ 2 * b ^ 2 * Ξ := by
      have i1 : Integrable (fun X => h * (weight u μ₀ X * cnt l X) - h * m * weight u μ₀ X) (lam (box d l)) :=
        (hwc.const_mul h).sub (hwi.const_mul (h * m))
      have i2 : Integrable (fun X => weight u μ₀ X + (h * (weight u μ₀ X * cnt l X) - h * m * weight u μ₀ X))
        (lam (box d l)) := hwi.add i1
      rw [integral_add i2 (hwi.const_mul _), integral_add hwi i1,
        integral_sub (hwc.const_mul h) (hwi.const_mul (h * m)), integral_const_mul, integral_const_mul,
        integral_const_mul]
      rfl
    rw [h6] at h5
    linarith
  -- both signs of `h`
  by_contra hne
  set A := I - m * Ξ with hA
  have hA0 : 0 < |A| := abs_pos.2 (sub_ne_zero.2 hne)
  set η := min (min (1 / b) (|A| / (2 * b ^ 2 * Ξ))) (min (M - μ₀) (μ₀ + M)) with hη
  have hη0 : 0 < η := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by linarith) (by linarith))
  have hη1 : η * b ≤ 1 := by
    have : η ≤ 1 / b := (min_le_left _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ hb0] at this
  have hη2 : η * (2 * b ^ 2 * Ξ) ≤ |A| := by
    have : η ≤ |A| / (2 * b ^ 2 * Ξ) := (min_le_left _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have hη3 : η ≤ M - μ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hη4 : η ≤ μ₀ + M := (min_le_right _ _).trans (min_le_right _ _)
  have hfin : 0 ≤ -(η * |A|) + η ^ 2 * b ^ 2 * Ξ := by
    rcases le_total 0 A with h | h
    · have := key (-η) (by rwa [abs_neg, abs_of_pos hη0]) ⟨by linarith, by linarith⟩
      rw [abs_of_nonneg h]; linarith [neg_sq η, this]
    · have := key η (by rwa [abs_of_pos hη0]) ⟨by linarith, by linarith⟩
      rw [abs_of_nonpos h]; linarith
  have h10 := mul_le_mul_of_nonneg_left hη2 hη0.le
  have h11 : 0 < η * |A| := by positivity
  nlinarith

end Choice

/-! ## The lower bound -/

/-- `μ ρ - p(μ)` is at most the free energy. -/
lemma le_toReal_freeEnergy {u : Pt d → ℝ} {ρ : ℝ} (h : freeEnergy u ρ < ⊤) (μ : ℝ) :
    μ * ρ - pressure u μ ≤ (freeEnergy u ρ).toReal := by
  have h1 := le_freeEnergy u ρ μ
  rw [← EReal.coe_toReal h.ne (freeEnergy_ne_bot u ρ)] at h1
  exact_mod_cast h1

/-- The pressure is also the limit if the corridor is counted. -/
lemma pressure_lim {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) {r : ℝ} (hr : 0 ≤ r) (μ : ℝ) :
    Tendsto (fun l : ℝ => Real.log (xi u μ (box d l)) / (l + r) ^ d) atTop (𝓝 (pressure u μ)) := by
  have h2 : Tendsto (fun L : ℝ => 1 + r / L) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have h3 := (pressure_spec hu μ).1.div (h2.pow d) (by simp)
  rw [add_zero, one_pow, div_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have e : L + r = L * (1 + r / L) := by field_simp
  simp only [Pi.div_apply]
  rw [e, mul_pow, div_div]

/-- In a large cell the grand canonical law with the density `ρ` has nearly the free energy `a(ρ)`. -/
lemma cell_free_energy {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) {r : ℝ} (hr : 0 ≤ r) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ < rhoCP d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l : ℝ in atTop, ∃ μ₀ : ℝ,
      ∫ X, weight u μ₀ X * cnt l X ∂(lam (box d l)) = ρ * (l + r) ^ d * xi u μ₀ (box d l) ∧
      -(freeEnergy u ρ).toReal - ε ≤ Real.log (xi u μ₀ (box d l)) / (l + r) ^ d - μ₀ * ρ := by
  have hfin := freeEnergy_lt_top hu hρ0.le hρ
  obtain ⟨ρ', hρ', c, hc⟩ := pressure_ge hu hρ
  have hp0 := pressure_nonneg hu 0
  set M := max ((|c| + 2 + pressure u 0) / (ρ' - ρ)) ((1 + pressure u 0) / ρ) with hM
  have hd1 : 0 < ρ' - ρ := by linarith
  have hM1 : |c| + 2 + pressure u 0 ≤ M * (ρ' - ρ) := by
    rw [← div_le_iff₀ hd1]; exact le_max_left _ _
  have hM2 : 1 + pressure u 0 ≤ M * ρ := by
    rw [← div_le_iff₀ hρ0]; exact le_max_right _ _
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  set A : ℝ := ((d:ℝ) + 3) ^ d with hA
  have hA0 : 0 < A := by positivity
  set η := ε / (2 * (A + ρ)) with hη
  have hη0 : 0 < η := by positivity
  have hηA : η * (A + ρ) = ε / 2 := by rw [hη]; field_simp
  obtain ⟨T, -, hTf, hT⟩ := (isCompact_Icc (a := -M) (b := M)).finite_cover_balls hη0
  have hgrid : ∀ᶠ l : ℝ in atTop, ∀ g ∈ T, pressure u g - ε / 2 < Real.log (xi u g (box d l)) / (l + r) ^ d :=
    (eventually_all_finite hTf).2 fun g _ => (pressure_lim hu hr g).eventually_const_lt (by linarith)
  have hend : ∀ᶠ l : ℝ in atTop, pressure u M - 1 < Real.log (xi u M (box d l)) / (l + r) ^ d :=
    (pressure_lim hu hr M).eventually_const_lt (by linarith)
  have hzero : ∀ᶠ l : ℝ in atTop, Real.log (xi u 0 (box d l)) / (l + r) ^ d < pressure u 0 + 1 / 2 :=
    (pressure_lim hu hr 0).eventually_lt_const (by linarith)
  filter_upwards [hgrid, hend, hzero, eventually_ge_atTop 1] with l h1 h2 h3 hl
  have hl0 : 0 ≤ l := by linarith
  have hB := bdd_box (d := d) hl0
  have hBm := measurableSet_box (d := d) l
  have hV : 0 < (l + r) ^ d := by positivity
  rw [lt_div_iff₀ hV] at h2
  rw [div_lt_iff₀ hV] at h3
  have hcM := hc M
  have habs := le_abs_self c
  have hlog : 0 ≤ Real.log (xi u (-M) (box d l)) := Real.log_nonneg (one_le_xi hu _ hB hBm)
  obtain ⟨μ₀, hμ₀, hm⟩ := exists_mu hu hl0 (m := ρ * (l + r) ^ d) hM0 (by
      have h4 : pressure u 0 + 1 / 2 ≤ pressure u M - 1 - M * ρ := by linarith
      have h5 := mul_le_mul_of_nonneg_right h4 hV.le
      linarith) (by
      have h4 : pressure u 0 + 1 / 2 ≤ M * ρ := by linarith
      have h5 := mul_le_mul_of_nonneg_right h4 hV.le
      linarith)
  refine ⟨μ₀, hm, ?_⟩
  obtain ⟨g, hg, hgμ⟩ := mem_iUnion₂.1 (hT hμ₀)
  rw [Metric.mem_ball, Real.dist_eq] at hgμ
  have h6 := h1 g hg
  have h7 := log_xi_lip hu hl0 μ₀ g
  rw [abs_sub_comm] at h7
  have h8 : cellBound (fun _ : Fin d => l) ≤ A * (l + r) ^ d := (cellBound_cube hl).trans (by gcongr; linarith)
  have h9 : |μ₀ - g| * cellBound (fun _ : Fin d => l) ≤ η * (A * (l + r) ^ d) :=
    mul_le_mul hgμ.le h8 (cellBound_nonneg fun _ => hl0) hη0.le
  have h10 : Real.log (xi u g (box d l)) / (l + r) ^ d ≤ Real.log (xi u μ₀ (box d l)) / (l + r) ^ d + η * A := by
    rw [div_le_iff₀ hV, add_mul, div_mul_cancel₀ _ hV.ne']
    linarith
  have h11 := le_toReal_freeEnergy hfin g
  have h12 : μ₀ * ρ ≤ g * ρ + η * ρ := by
    have := (abs_lt.1 hgμ).2
    nlinarith
  linarith

/-- The volume factor of the corridors. -/
lemma vol_ratio (d : ℕ) {S r l : ℝ} (hl0 : 0 < l) (hl : l ≤ S) (hr : 0 ≤ r) :
    1 - (S ^ d / (S + r) ^ d) ^ 2 ≤ 2 * d * r / l := by
  have hS0 : 0 < S := by linarith
  have h1 : -2 ≤ S / (S + r) - 1 := by
    have : 0 ≤ S / (S + r) := by positivity
    linarith
  have h2 := one_add_mul_le_pow h1 (d * 2)
  rw [add_sub_cancel, pow_mul, div_pow] at h2
  have h3 : S / (S + r) - 1 = -(r / (S + r)) := by field_simp; ring
  have h4 : r / (S + r) ≤ r / l := by gcongr; linarith
  rw [h3] at h2
  push_cast at h2
  have h5 : 2 * (d:ℝ) * (r / (S + r)) ≤ 2 * d * (r / l) := by gcongr
  have h6 : 2 * (d:ℝ) * r / l = 2 * d * (r / l) := by ring
  rw [h6]; linarith

/-- The mean field energy with all errors. -/
lemma mean_field_arith {α ρ ε t q j : ℝ} (hα : 0 ≤ α) (ht0 : 0 ≤ t) (ht : t ≤ 2) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hj0 : 0 ≤ j) (hq : α * ρ ^ 2 * (1 - q) ≤ ε / 8) (hj : ρ ^ 2 * j ≤ ε / 8)
    (ht1 : α * ρ ^ 2 / 2 * |t - 1| ≤ ε / 8) :
    α / 2 * ρ ^ 2 - ε / 2 ≤ t / 2 * ((α - j) * (ρ ^ 2 * q) - ε / 8) := by
  have hu : t / 2 ≤ 1 := by linarith
  have hu0 : 0 ≤ t / 2 := by linarith
  have hj2 : 0 ≤ ρ ^ 2 * j := by positivity
  have hε : 0 ≤ ε / 8 := hj2.trans hj
  have h2 : t / 2 * (ε / 8) ≤ ε / 8 := mul_le_of_le_one_left hε hu
  have h3 : t / 2 * (ρ ^ 2 * j * q) ≤ ε / 8 :=
    (mul_le_of_le_one_left (by positivity) hu).trans ((mul_le_of_le_one_right hj2 hq1).trans hj)
  have h6 : 1 - t ≤ |t - 1| := by rw [abs_sub_comm]; exact le_abs_self _
  have h7 : α * ρ ^ 2 / 2 * (1 - t) ≤ α * ρ ^ 2 / 2 * |t - 1| := by gcongr
  have h8 : 0 ≤ α * ρ ^ 2 * (1 - q) := mul_nonneg (by positivity) (by linarith)
  have h9 : t / 2 * (α * ρ ^ 2 * (1 - q)) ≤ ε / 8 := (mul_le_of_le_one_left h8 hu).trans hq
  have e : t / 2 * ((α - j) * (ρ ^ 2 * q) - ε / 8) = α / 2 * ρ ^ 2 - α * ρ ^ 2 / 2 * (1 - t)
      - t / 2 * (α * ρ ^ 2 * (1 - q)) - t / 2 * (ρ ^ 2 * j * q) - t / 2 * (ε / 8) := by ring
  rw [e]; linarith

/-- The lower bound for densities below the closest packing density, uniform in the chemical potential. -/
lemma pressure_lower_lt (hd : 1 ≤ d) {φ J : Pt d → ℝ} {r : ℝ} (hφ : IsShortForce φ r) (hJ : IsLongForce J)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < rhoCP d) {ε : ℝ} (hε : 0 < ε) :
    ∃ s > 0, ∃ γ₀ > 0, ∀ γ t μ : ℝ, 0 < γ → γ ≤ γ₀ → |t - 1| ≤ s →
      μ * ρ + (∫ x, J x) / 2 * ρ ^ 2 - (freeEnergy φ ρ).toReal - ε ≤ pressure (pot φ (fun x => t * J x) γ) μ := by
  obtain ⟨C, hu⟩ := hφ.tame
  obtain ⟨B, hB⟩ := hJ.bounded
  have hr := hφ.one_le
  have hB0 : 0 ≤ B := (hJ.nonneg 0).trans (hB 0)
  set α := ∫ x, J x with hα
  have hα0 : 0 < α := hJ.integral_pos
  obtain ⟨δ₀, hδ₀, l₀, hl₀, happ⟩ := blockApprox d hd J r hJ hr (ε / 8) (by positivity)
  obtain ⟨l, ⟨μ₀, hm, hμ₀⟩, hl1, hl2, hl3⟩ := ((cell_free_energy hu (by linarith : 0 ≤ r) hρ0 hρ
    (show 0 < ε / 4 by positivity)).and ((eventually_ge_atTop 1).and ((eventually_ge_atTop l₀).and
      (eventually_ge_atTop (2 * d * r * (α * ρ ^ 2) * 8 / ε))))).exists
  set S := l + r with hS
  have hl0 : 0 < l := by linarith
  have hS0 : 0 < S := by linarith
  refine ⟨min 1 (ε / (4 * (α * ρ ^ 2 + 1))), lt_min one_pos (by positivity),
    min (min δ₀ 1) (ε / (8 * (ρ ^ 2 * B + 1))) / S, div_pos (lt_min (lt_min hδ₀ one_pos) (by positivity)) hS0,
    fun γ t μ hγ hγ₀ hts => ?_⟩
  rw [le_div_iff₀ hS0, mul_comm] at hγ₀
  have hδ1 : S * γ ≤ δ₀ := hγ₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ2 : S * γ ≤ 1 := hγ₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ3 : S * γ ≤ ε / (8 * (ρ ^ 2 * B + 1)) := hγ₀.trans (min_le_right _ _)
  have hδ0 : 0 < S * γ := by positivity
  have ht1 : |t - 1| ≤ 1 := hts.trans (min_le_left _ _)
  have ht2 : |t - 1| ≤ ε / (4 * (α * ρ ^ 2 + 1)) := hts.trans (min_le_right _ _)
  have ht0 : 0 ≤ t := by linarith [(abs_le.1 ht1).1]
  have ht3 : t ≤ 2 := by linarith [(abs_le.1 ht1).2]
  obtain ⟨e, he0, he, hE⟩ := happ S γ (by linarith) hγ hδ1
  have key := trial_pressure (μ := μ) hφ hJ hγ ht0 hl0 he0 he hE hm
  refine le_trans ?_ key
  -- the volume factor
  set q := (S ^ d / (S + r) ^ d) ^ 2 with hq
  have hSr : 0 < S + r := by linarith
  have hq1 : q ≤ 1 := pow_le_one₀ (by positivity) (by
    rw [div_le_one (by positivity)]; exact pow_le_pow_left₀ hS0.le (by linarith) d)
  have hq0 : 0 ≤ q := by positivity
  have hq2 : 1 - q ≤ 2 * d * r / l := vol_ratio d hl0 (by linarith) (by linarith)
  have hq3 : α * ρ ^ 2 * (1 - q) ≤ ε / 8 := by
    rw [div_le_iff₀ hε] at hl3
    calc α * ρ ^ 2 * (1 - q) ≤ α * ρ ^ 2 * (2 * d * r / l) := by gcongr
      _ = 2 * d * r * (α * ρ ^ 2) / l := by ring
      _ ≤ ε / 8 := by rw [div_le_iff₀ hl0]; linarith
  -- the block at the origin
  set j := jj J (S * γ) 0 with hj
  have hj0 : 0 ≤ j := jj_nonneg hJ.nonneg _ _
  have hj1 : ρ ^ 2 * j ≤ ε / 8 := by
    have h1 : (S * γ) ^ d ≤ S * γ := by
      calc (S * γ) ^ d ≤ (S * γ) ^ 1 := pow_le_pow_of_le_one hδ0.le hδ2 hd
        _ = S * γ := pow_one _
    have h2 : j ≤ B * (S * γ) := (jj_le hJ.integrable hB hδ0 0).trans (by gcongr)
    calc ρ ^ 2 * j ≤ ρ ^ 2 * (B * (S * γ)) := by gcongr
      _ ≤ (ρ ^ 2 * B + 1) * (S * γ) := by nlinarith
      _ ≤ (ρ ^ 2 * B + 1) * (ε / (8 * (ρ ^ 2 * B + 1))) := by gcongr
      _ = ε / 8 := by field_simp
  have ht4 : α * ρ ^ 2 / 2 * |t - 1| ≤ ε / 8 := by
    calc α * ρ ^ 2 / 2 * |t - 1| ≤ (α * ρ ^ 2 + 1) / 2 * (ε / (4 * (α * ρ ^ 2 + 1))) := by gcongr; linarith
      _ = ε / 8 := by field_simp; norm_num
  have hSd : 0 < S ^ d := by positivity
  have e1 : (Real.log (xi φ μ₀ (box d l)) + (μ - μ₀) * (ρ * S ^ d)) / S ^ d
      = (Real.log (xi φ μ₀ (box d l)) / S ^ d - μ₀ * ρ) + μ * ρ := by field_simp; ring
  have e2 : (ρ * S ^ d / (S + r) ^ d) ^ 2 = ρ ^ 2 * q := by rw [hq]; ring
  rw [e1, e2]
  have h1 := mean_field_arith hα0.le ht0 ht3 hq0 hq1 hj0 hq3 hj1 ht4
  linarith

end VdW.Lower

namespace VdW

open Lower

/-- The lower bound of Lebowitz and Penrose for the pressure, uniform for the forces `t J` with `t` near `1`. -/
theorem pressureLower (d : ℕ) : PressureLower d := by
  intro hd φ J r hφ hJ ρ M hfin ε hε
  obtain ⟨C, hu⟩ := hφ.tame
  have hρ0 : 0 ≤ ρ := by
    by_contra h
    rw [freeEnergy_neg hu (not_le.1 h)] at hfin
    exact lt_irrefl _ hfin
  have hρ1 : ρ ≤ rhoCP d := by
    by_contra h
    rw [freeEnergy_gt hu (not_le.1 h)] at hfin
    exact lt_irrefl _ hfin
  rcases hρ0.eq_or_lt with h0 | h0
  · refine ⟨1, one_pos, 1, one_pos, fun γ t μ hγ _ ht _ => ?_⟩
    obtain ⟨C', hu'⟩ := Lower.tame_pot (t := t) hφ hJ hγ (by linarith [(abs_le.1 ht).1])
    have h1 := pressure_nonneg hu' μ
    rw [← h0, freeEnergy_zero hu]
    simp only [mul_zero, EReal.toReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    linarith
  · set α := ∫ x, J x with hα
    have hα0 : 0 < α := hJ.integral_pos
    set a := (freeEnergy φ ρ).toReal with ha
    set K := |M| * ρ + α * ρ ^ 2 + |a| + 1 with hK
    have hK0 : 0 < K := by positivity
    set x := min (1 / 2) (ε / (2 * K)) with hx
    have hx0 : 0 < x := lt_min (by norm_num) (by positivity)
    have hx1 : x ≤ 1 / 2 := min_le_left _ _
    have hx2 : x * K ≤ ε / 2 := by
      have : x ≤ ε / (2 * K) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    set ρ₁ := (1 - x) * ρ with hρ₁
    have h1 : 0 < ρ₁ := mul_pos (by linarith) h0
    have h2 : ρ₁ < rhoCP d := by nlinarith
    have hfin₁ := freeEnergy_lt_top hu h1.le h2
    have h3 : (freeEnergy φ ρ₁).toReal ≤ (1 - x) * a := by
      have h4 := freeEnergy_convex φ ρ 0 (1 - x) x (by linarith) hx0.le (by ring)
      rw [mul_zero, add_zero, freeEnergy_zero hu, mul_zero, add_zero, ← hρ₁,
        ← EReal.coe_toReal hfin.ne (freeEnergy_ne_bot φ ρ), ← EReal.coe_toReal hfin₁.ne (freeEnergy_ne_bot φ ρ₁),
        ← EReal.coe_mul, EReal.coe_le_coe_iff] at h4
      exact h4
    obtain ⟨s, hs, γ₀, hγ₀, H⟩ := pressure_lower_lt hd hφ hJ h1 h2 (half_pos hε)
    refine ⟨s, hs, γ₀, hγ₀, fun γ t μ hγ hγ' ht hμ => le_trans ?_ (H γ t μ hγ hγ' ht)⟩
    have h5 : μ * ρ ≤ |M| * ρ := mul_le_mul_of_nonneg_right ((le_abs_self μ).trans (hμ.trans (le_abs_self M))) hρ0
    have h6 : x * (μ * ρ + α * ρ ^ 2 - a) ≤ x * K :=
      mul_le_mul_of_nonneg_left (by linarith [neg_abs_le a]) hx0.le
    have e1 : μ * ρ₁ + α / 2 * ρ₁ ^ 2 = μ * ρ + α / 2 * ρ ^ 2 - x * (μ * ρ + α * ρ ^ 2) + α / 2 * (x ^ 2 * ρ ^ 2) := by
      rw [hρ₁]; ring
    have h7 : 0 ≤ α / 2 * (x ^ 2 * ρ ^ 2) := by positivity
    rw [e1]
    linarith

end VdW
