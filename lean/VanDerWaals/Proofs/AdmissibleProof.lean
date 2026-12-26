-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.Pots

/-!
# The free energy of the short force

The closest packing density is a limit, the pressure lies between two affine functions with this slope, and the free energy
is convex, lower semicontinuous and finite exactly up to the closest packing density.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace VdW.Lower

variable {d : ℕ}

/-! ## Packings -/

/-- The numbers of particles of the packings in a cube. -/
def packs (d : ℕ) (L : ℝ) : Set ℕ :=
  {n : ℕ | ∃ X : Conf d, HC X ∧ X.pts ⊆ box d L ∧ X.pts.Finite ∧ X.pts.ncard = n}

lemma cellBound_cube {L : ℝ} (hL : 1 ≤ L) : cellBound (fun _ : Fin d => L) ≤ ((d:ℝ) + 3) ^ d * L ^ d := by
  rw [cellBound, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) d

lemma packs_le {L : ℝ} (hL : 0 ≤ L) {n : ℕ} (hn : n ∈ packs d L) : (n : ℝ) ≤ cellBound (fun _ : Fin d => L) := by
  obtain ⟨X, hX, hXL, -, rfl⟩ := hn
  have h := (hX.finite_and_card 0 (fun _ => L) fun _ => hL).2
  have e : X.pts ∩ rect 0 (fun _ => L) = X.pts := inter_eq_left.2 (by
    have := box_eq_cube (d := d) L; rw [cube] at this; rw [← this]; exact hXL)
  rwa [e] at h

lemma packs_bdd {L : ℝ} (hL : 0 ≤ L) : BddAbove (packs d L) :=
  ⟨⌈cellBound (fun _ : Fin d => L)⌉₊, fun n hn => by
    exact_mod_cast (packs_le hL hn).trans (Nat.le_ceil _)⟩

lemma maxCard_mem {L : ℝ} (hL : 0 ≤ L) : maxCard d L ∈ packs d L :=
  Nat.sSup_mem ⟨0, emptyConf d, HC_empty, by simp [emptyConf], by simp [emptyConf], by simp [emptyConf]⟩
    (packs_bdd hL)

lemma le_maxCard {L : ℝ} (hL : 0 ≤ L) {X : Conf d} (hX : HC X) (hXL : X.pts ⊆ box d L) :
    X.pts.ncard ≤ maxCard d L := by
  refine le_csSup (packs_bdd hL) ⟨X, hX, hXL, ?_, rfl⟩
  have := hX.finite (bdd_box hL)
  rwa [inter_eq_left.2 hXL] at this

lemma maxCard_le {L : ℝ} (hL : 1 ≤ L) : (maxCard d L : ℝ) ≤ ((d:ℝ) + 3) ^ d * L ^ d :=
  (packs_le (by linarith) (maxCard_mem (by linarith))).trans (cellBound_cube hL)

lemma box_mono {L L' : ℝ} (h : L ≤ L') : box d L ⊆ box d L' :=
  fun _ hx k hk => ⟨(hx k hk).1, (hx k hk).2.trans_le h⟩

lemma maxCard_mono {L L' : ℝ} (hL : 0 ≤ L) (h : L ≤ L') : maxCard d L ≤ maxCard d L' := by
  obtain ⟨X, hX, hXL, -, hn⟩ := maxCard_mem (d := d) hL
  rw [← hn]
  exact le_maxCard (hL.trans h) hX (hXL.trans (box_mono h))

/-- `n^d` copies of a packing with corridors of width `1`. -/
lemma maxCard_super {L : ℝ} (hL : 0 < L) (n : ℕ) : n ^ d * maxCard d L ≤ maxCard d (n * (L + 1)) := by
  classical
  obtain ⟨X, hX, hXL, hfin, hn⟩ := maxCard_mem (d := d) hL.le
  have hs : 0 < L + 1 := by linarith
  let f : (Fin d → ℤ) × Pt d → Pt d := fun p => p.2 + corner (L + 1) p.1
  have hcube : ∀ b, ∀ x ∈ X.pts, x + corner (L + 1) b ∈ cube (corner (L + 1) b) L := by
    intro b x hx k _
    have := hXL hx k (mem_univ k)
    simp only [mem_Ico, Pi.add_apply] at this ⊢
    constructor <;> linarith [this.1, this.2]
  let Y : Conf d := ⟨f '' ((latBox d n : Set (Fin d → ℤ)) ×ˢ X.pts)⟩
  have hdist : ∀ p ∈ (latBox d n : Set (Fin d → ℤ)) ×ˢ X.pts, ∀ q ∈ (latBox d n : Set (Fin d → ℤ)) ×ˢ X.pts,
      p ≠ q → 1 ≤ eucl (f p - f q) := by
    rintro ⟨b, x⟩ ⟨hb, hx⟩ ⟨b', x'⟩ ⟨hb', hx'⟩ hne
    by_cases hbb : b = b'
    · subst hbb
      have hxx : x ≠ x' := fun h => hne (by rw [h])
      have := hX hx hx' hxx
      simpa [f] using this
    · have := corner_gap hs hbb (hcube b x hx) (hcube b' x' hx')
      rw [add_sub_cancel_left] at this
      exact this.le.trans (norm_le_eucl _)
  have hinj : InjOn f ((latBox d n : Set (Fin d → ℤ)) ×ˢ X.pts) := by
    intro p hp q hq h
    by_contra hne
    have := hdist p hp q hq hne
    rw [h, sub_self] at this
    simp [eucl] at this
    linarith
  have hY : HC Y := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
    exact hdist p hp q hq fun h => hne (by rw [h])
  have hYL : Y.pts ⊆ box d (n * (L + 1)) := by
    rintro _ ⟨⟨b, x⟩, ⟨hb, hx⟩, rfl⟩
    exact cube_corner_subset hs (by linarith) hb (hcube b x hx)
  have := le_maxCard (by positivity) hY hYL
  rwa [hinj.ncard_image, Set.ncard_prod, hn, Set.ncard_coe_finset, card_latBox] at this

/-- The closest packing density is a limit and positive. -/
lemma rhoCP_spec (d : ℕ) : 0 < rhoCP d ∧ Tendsto (fun L : ℝ => (maxCard d L : ℝ) / L ^ d) atTop (𝓝 (rhoCP d)) := by
  set g : ℝ → ℝ≥0∞ := fun L => (maxCard d L : ℝ≥0∞) with hg
  have hlim := tendsto_div_pow_of_superadd (d := d) (R := 1) zero_le_one (g := g)
    (fun L L' hL h => by simp only [hg]; exact_mod_cast maxCard_mono hL.le h)
    (fun L n hL => by simp only [hg]; exact_mod_cast maxCard_super hL n)
  set S := ⨆ (L : ℝ) (_ : 0 < L), g L / ENNReal.ofReal ((L + 1) ^ d) with hS
  have hSfin : S ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ((d:ℝ) + 3) ^ d)) (le_of_tendsto hlim ?_)
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hL0 : 0 < L := by linarith
    simp only [hg]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (by positivity)]
    exact maxCard_le hL
  have hlim2 : Tendsto (fun L : ℝ => (maxCard d L : ℝ) / L ^ d) atTop (𝓝 S.toReal) := by
    refine ((ENNReal.tendsto_toReal hSfin).comp hlim).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    simp only [Function.comp, hg]
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)]
  have hp : rhoCP d = S.toReal := hlim2.limUnder_eq
  refine ⟨?_, hp ▸ hlim2⟩
  rw [hp]
  refine ENNReal.toReal_pos ?_ hSfin
  have h1 : g 1 / ENNReal.ofReal ((1 + 1) ^ d) ≤ S :=
    le_iSup₂ (f := fun (L : ℝ) (_ : 0 < L) => g L / ENNReal.ofReal ((L + 1) ^ d)) 1 one_pos
  have h2 : 1 ≤ maxCard d 1 := by
    have := le_maxCard (d := d) (L := 1) zero_le_one (X := ⟨{0}⟩)
      (by intro x hx y hy hne; exact absurd (hx.trans hy.symm) hne)
      (by rintro x rfl k _; simp)
    simpa using this
  refine (lt_of_lt_of_le ?_ h1).ne'
  refine ENNReal.div_pos ?_ ENNReal.ofReal_ne_top
  simp only [hg]
  have : maxCard d 1 ≠ 0 := by omega
  exact_mod_cast this

/-! ## Bounds for the pressure -/

section Pressure

variable {u : Pt d → ℝ} {R C : ℝ}

lemma pressure_nonneg (hu : Tame u R C) (μ : ℝ) : 0 ≤ pressure u μ := by
  refine ge_of_tendsto (pressure_spec hu μ).1 ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  exact div_nonneg (Real.log_nonneg (one_le_xi hu μ (bdd_box hL.le) (measurableSet_box L))) (by positivity)

lemma xi_pos (hu : Tame u R C) (μ : ℝ) {V : Set (Pt d)} (hV : Bdd V) (hVm : MeasurableSet V) : 0 < xi u μ V :=
  lt_of_lt_of_le one_pos (one_le_xi hu μ hV hVm)

/-- The pressure is increasing in the chemical potential. -/
lemma pressure_mono (hu : Tame u R C) {μ μ' : ℝ} (h : μ ≤ μ') : pressure u μ ≤ pressure u μ' := by
  refine le_of_tendsto_of_tendsto (pressure_spec hu μ).1 (pressure_spec hu μ').1 ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hB := bdd_box (d := d) hL.le
  have hBm := measurableSet_box (d := d) L
  refine div_le_div_of_nonneg_right (Real.log_le_log (xi_pos hu μ hB hBm) ?_) (by positivity)
  refine integral_mono (integrable_weight hu μ hB hBm) (integrable_weight hu μ' hB hBm) fun X => ?_
  simp only [weight]
  split_ifs
  · refine Real.exp_le_exp.2 ?_
    have : (0:ℝ) ≤ X.pts.ncard := Nat.cast_nonneg _
    nlinarith
  · exact le_rfl

/-- The energy lies between `-c N` and `c N`. -/
lemma energy_ge (hu : Tame u R C) {X : Conf d} (hX : HC X) {U : Set (Pt d)} (hU : Bdd U) (hXU : X.pts ⊆ U) :
    |energy u X| ≤ siteBound d R C * X.pts.ncard := by
  have h1 := abs_cross_le hu hX hU hU
  have h2 := siteBound_nonneg hu
  have h3 : (0:ℝ) ≤ (ptsIn X U).card := Nat.cast_nonneg _
  rw [energy_eq_cross hX hU hXU, ncard_eq_card hXU, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2)]
  nlinarith [mul_nonneg h2 h3]

/-- The upper bound with the closest packing density. -/
lemma pressure_le (hu : Tame u R C) {μ : ℝ} (hμ : 0 ≤ μ) :
    pressure u μ ≤ (siteBound d R C + μ) * rhoCP d + 1 := by
  have h0 := siteBound_nonneg hu
  refine le_of_tendsto_of_tendsto (pressure_spec hu μ).1
    (((rhoCP_spec d).2.const_mul (siteBound d R C + μ)).add_const 1) ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hB := bdd_box (d := d) hL.le
  have hBm := measurableSet_box (d := d) L
  haveI := isFiniteMeasure_lam hB.volume_ne_top
  have h1 : xi u μ (box d L) ≤ Real.exp ((siteBound d R C + μ) * maxCard d L) * Real.exp (L ^ d) := by
    calc xi u μ (box d L) ≤ ∫ _X, Real.exp ((siteBound d R C + μ) * maxCard d L) ∂lam (box d L) := by
          refine integral_mono_ae (integrable_weight hu μ hB hBm) (integrable_const _) ?_
          filter_upwards [ae_lam_subset hBm hB.volume_ne_top] with X hX
          simp only [weight]
          split_ifs with h
          · refine Real.exp_le_exp.2 ?_
            have h2 := (abs_le.1 (energy_ge hu h hB hX)).1
            have h3 : (X.pts.ncard : ℝ) ≤ maxCard d L := by exact_mod_cast le_maxCard hL.le h hX
            have h4 : (siteBound d R C + μ) * X.pts.ncard ≤ (siteBound d R C + μ) * maxCard d L :=
              mul_le_mul_of_nonneg_left h3 (by linarith)
            linarith
          · positivity
      _ = _ := by
          rw [integral_const, smul_eq_mul, mul_comm, measureReal_def, lam_univ hB.volume_ne_top,
            ENNReal.toReal_ofReal (Real.exp_pos _).le, box_eq_cube, volume_cube _ hL.le,
            ENNReal.toReal_ofReal (by positivity)]
  have h2 := Real.log_le_log (xi_pos hu μ hB hBm) h1
  rw [← Real.exp_add, Real.log_exp] at h2
  rw [div_le_iff₀ (by positivity)]
  have e : ((siteBound d R C + μ) * ((maxCard d L : ℝ) / L ^ d) + 1) * L ^ d
      = (siteBound d R C + μ) * maxCard d L + L ^ d := by field_simp
  rw [e]; exact h2

/-- The number of points is at least the number of unit cubes that contain a point. -/
lemma pow_le_prod_cubes {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {X : Conf d} (hfin : X.pts.Finite) (n : ℕ) :
    q ^ X.pts.ncard ≤ ∏ b ∈ latBox d n, ((1 - q) * (hit (cube (corner 1 b) 1))ᶜ.indicator (fun _ => (1:ℝ)) X + q) := by
  classical
  set F := (latBox d n).filter fun b => X ∈ hit (cube (corner 1 b) 1) with hF
  have h1 : F.card ≤ X.pts.ncard := by
    rw [Set.ncard_eq_toFinset_card _ hfin]
    refine le_trans (Finset.card_le_card (t := hfin.toFinset.image fun x => fun k => ⌊x k⌋) ?_) Finset.card_image_le
    intro b hb
    obtain ⟨x, hx, hxb⟩ := (Finset.mem_filter.1 hb).2
    refine Finset.mem_image.2 ⟨x, hfin.mem_toFinset.2 hx, ?_⟩
    funext k
    have := hxb k (mem_univ k)
    simp only [corner, one_mul, mem_Ico] at this
    exact Int.floor_eq_iff.2 this
  have h2 : ∏ b ∈ latBox d n, ((1 - q) * (hit (cube (corner 1 b) 1))ᶜ.indicator (fun _ => (1:ℝ)) X + q)
      = q ^ F.card := by
    rw [hF, ← Finset.prod_const, Finset.prod_filter]
    refine Finset.prod_congr rfl fun b _ => ?_
    split_ifs with h
    · rw [indicator_of_notMem (by simpa using h)]; ring
    · rw [indicator_of_mem (by simpa using h)]; ring
  rw [h2]
  exact pow_le_pow_of_le_one hq0 hq1 h1

lemma volume_real_cube (v : Pt d) {l : ℝ} (hl : 0 ≤ l) : (volume (cube v l)).toReal = l ^ d := by
  rw [volume_cube v hl, ENNReal.toReal_ofReal (by positivity)]

lemma disjoint_cubes {s : ℝ} (hs : 0 < s) {b b' : Fin d → ℤ} (h : b ≠ b') :
    Disjoint (cube (corner s b) s) (cube (corner s b') s) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have := corner_gap hs h hx hy
  simp at this

/-- The Laplace transform of the number of occupied unit cubes. -/
lemma integral_prod_cubes (q : ℝ) (n : ℕ) :
    ∫ X, ∏ b ∈ latBox d n, ((1 - q) * (hit (cube (corner 1 b) 1))ᶜ.indicator (fun _ => (1:ℝ)) X + q)
      ∂(lam (box d n)) = ((1 - q) + q * Real.exp 1) ^ (n ^ d) := by
  classical
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hB := bdd_box (d := d) hn
  haveI := isFiniteMeasure_lam hB.volume_ne_top
  have hcm : ∀ b : Fin d → ℤ, MeasurableSet (cube (corner 1 b) 1 : Set (Pt d)) := fun b => measurableSet_cube _ _
  have hsub : ∀ b ∈ latBox d n, (cube (corner 1 b) 1 : Set (Pt d)) ⊆ box d n := fun b hb => by
    have := cube_corner_subset (d := d) one_pos le_rfl hb
    rwa [mul_one] at this
  have hterm : ∀ T ∈ (latBox d n).powerset, ∀ X : Conf d,
      (∏ b ∈ T, (1 - q) * (hit (cube (corner 1 b) 1))ᶜ.indicator (fun _ => (1:ℝ)) X) * ∏ _b ∈ latBox d n \ T, q
      = ((1 - q) ^ T.card * q ^ (n ^ d - T.card)) *
        (hit (⋃ b ∈ T, cube (corner 1 b) 1))ᶜ.indicator (fun _ => (1:ℝ)) X := by
    intro T hT X
    have hT' := Finset.mem_powerset.1 hT
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset hT', card_latBox]
    have : ∏ b ∈ T, (hit (cube (corner 1 b) 1))ᶜ.indicator (fun _ => (1:ℝ)) X
        = (hit (⋃ b ∈ T, cube (corner 1 b) 1))ᶜ.indicator (fun _ => (1:ℝ)) X := by
      by_cases h : X ∈ (hit (⋃ b ∈ T, cube (corner 1 b) 1))ᶜ
      · rw [indicator_of_mem h]
        refine Finset.prod_eq_one fun b hb => indicator_of_mem ?_ _
        rintro ⟨x, hx, hxb⟩
        exact h ⟨x, hx, mem_iUnion₂.2 ⟨b, hb, hxb⟩⟩
      · rw [indicator_of_notMem h]
        rw [notMem_compl_iff] at h
        obtain ⟨x, hx, hxb⟩ := h
        obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 hxb
        refine Finset.prod_eq_zero hb (indicator_of_notMem ?_ _)
        rw [notMem_compl_iff]
        exact ⟨x, hx, hxb⟩
    rw [this]; ring
  have hUm : ∀ T : Finset (Fin d → ℤ), MeasurableSet (⋃ b ∈ T, cube (corner 1 b) 1 : Set (Pt d)) :=
    fun T => Finset.measurableSet_biUnion _ fun b _ => hcm b
  have hvol : ∀ T ∈ (latBox d n).powerset,
      (lam (box d n)).real (hit (⋃ b ∈ T, cube (corner 1 b) 1))ᶜ = Real.exp 1 ^ (n ^ d - T.card) := by
    intro T hT
    have hT' := Finset.mem_powerset.1 hT
    have hs : (⋃ b ∈ T, cube (corner 1 b) 1 : Set (Pt d)) ⊆ box d n := iUnion₂_subset fun b hb => hsub b (hT' hb)
    have h1 : volume (⋃ b ∈ T, cube (corner 1 b) 1 : Set (Pt d)) = T.card := by
      rw [measure_biUnion_finset (fun b _ b' _ h => disjoint_cubes one_pos h) fun b _ => hcm b]
      simp [volume_cube]
    have hcard : T.card ≤ n ^ d := by rw [← card_latBox d n]; exact Finset.card_le_card hT'
    rw [measureReal_def, lam_apply_void hB.volume_ne_top (hUm T), ENNReal.toReal_ofReal (Real.exp_pos _).le,
      measure_diff hs (hUm T).nullMeasurableSet (by rw [h1]; exact ENNReal.natCast_ne_top _), h1, box_eq_cube,
      volume_cube _ hn, ← Real.exp_nat_mul, mul_one, ENNReal.toReal_sub_of_le _ ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_natCast]
    · push_cast [hcard]; rfl
    · rw [← h1, ← volume_cube (0 : Pt d) hn, ← box_eq_cube]; exact measure_mono hs
  simp_rw [Finset.prod_add]
  rw [integral_congr_ae (Eventually.of_forall fun X => Finset.sum_congr rfl fun T hT => hterm T hT X),
    integral_finsetSum]
  · rw [← card_latBox d n, ← Finset.sum_pow_mul_eq_add_pow]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [integral_const_mul, integral_indicator_const _ (measurableSet_hit (hUm T)).compl, hvol T hT, smul_eq_mul,
      mul_one, mul_pow, card_latBox]
    ring
  · intro T _
    exact ((integrable_const (1:ℝ)).indicator (measurableSet_hit (hUm T)).compl).const_mul _

/-- At small chemical potential the pressure is small. -/
lemma pressure_small (hu : Tame u R C) {μ : ℝ} (hμ : siteBound d R C + μ ≤ 0) :
    pressure u μ ≤ 2 * Real.exp (siteBound d R C + μ) := by
  set q := Real.exp (siteBound d R C + μ) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.2 hμ
  refine le_of_tendsto ((pressure_spec hu μ).1.comp tendsto_natCast_atTop_atTop) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hB := bdd_box (d := d) hn0.le
  have hBm := measurableSet_box (d := d) n
  haveI := isFiniteMeasure_lam hB.volume_ne_top
  have hint : Integrable (fun X : Conf d => ∏ b ∈ latBox d n,
      ((1 - q) * (hit (cube (corner 1 b) 1))ᶜ.indicator (fun _ => (1:ℝ)) X + q)) (lam (box d n)) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1 (Eventually.of_forall fun X => ?_)
    · refine Finset.measurable_prod _ fun b _ => ?_
      exact ((measurable_const.indicator (measurableSet_hit (measurableSet_cube _ _)).compl).const_mul _).add_const _
    · rw [Real.norm_eq_abs, Finset.abs_prod]
      refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun b _ => ?_
      by_cases h : X ∈ (hit (cube (corner 1 b) 1))ᶜ
      · rw [indicator_of_mem h]; simp
      · rw [indicator_of_notMem h, mul_zero, zero_add, abs_of_pos hq0]; exact hq1
  have h1 : xi u μ (box d n) ≤ ((1 - q) + q * Real.exp 1) ^ (n ^ d) := by
    rw [← integral_prod_cubes q n]
    refine integral_mono_ae (integrable_weight hu μ hB hBm) hint ?_
    filter_upwards [ae_lam_subset hBm hB.volume_ne_top] with X hX
    have hpos : 0 ≤ ∏ b ∈ latBox d n, ((1 - q) * (hit (cube (corner 1 b) 1))ᶜ.indicator (fun _ => (1:ℝ)) X + q) :=
      Finset.prod_nonneg fun b _ => by
        have : 0 ≤ (hit (cube (corner 1 b) 1))ᶜ.indicator (fun _ => (1:ℝ)) X :=
          indicator_nonneg (fun _ _ => zero_le_one) X
        have : 0 ≤ 1 - q := by linarith
        positivity
    simp only [weight]
    split_ifs with h
    · have hfin : X.pts.Finite := by
        have := h.finite hB
        rwa [inter_eq_left.2 hX] at this
      refine le_trans ?_ (pow_le_prod_cubes hq0.le hq1 hfin n)
      rw [hq, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have h2 := (abs_le.1 (energy_ge hu h hB hX)).1
      linarith
    · exact hpos
  have h2 := Real.log_le_log (xi_pos hu μ hB hBm) h1
  rw [Real.log_pow] at h2
  have h3 : Real.log ((1 - q) + q * Real.exp 1) ≤ 2 * q := by
    have he : (1:ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
    refine (Real.log_le_sub_one_of_pos (by nlinarith)).trans (by nlinarith)
  simp only [Function.comp]
  rw [div_le_iff₀ (by positivity)]
  refine h2.trans ?_
  push_cast
  have : (0:ℝ) < (n:ℝ) ^ d := by positivity
  nlinarith

lemma eucl_add_le (x y : Pt d) : eucl (x + y) ≤ eucl x + eucl y := by
  simp only [eucl_eq_norm]
  exact norm_add_le (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 y)

lemma eucl_smul {c : ℝ} (hc : 0 ≤ c) (x : Pt d) : eucl (c • x) = c * eucl x := by
  simp only [eucl_eq_norm]
  have := norm_smul c (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))
  rw [Real.norm_of_nonneg hc] at this
  exact this

/-- A packing in a cube gives a lower bound for the partition function in a slightly larger cube. -/
lemma pack_lower (hu : Tame u R C) {L : ℝ} (hL : 0 < L) :
    ∃ c : ℝ, ∀ μ : ℝ, μ * maxCard d L - c ≤ Real.log (xi u μ (box d (L + 2))) := by
  classical
  obtain ⟨X, hX, hXL, hfin, hn⟩ := maxCard_mem (d := d) hL.le
  set N := maxCard d L with hN
  have hB := bdd_box (d := d) (show 0 ≤ L + 2 by linarith)
  have hBm := measurableSet_box (d := d) (L + 2)
  haveI := isFiniteMeasure_lam hB.volume_ne_top
  -- enumeration of the points
  obtain ⟨x, hxinj, hxr⟩ : ∃ x : Fin N → Pt d, Function.Injective x ∧ ∀ i, x i ∈ X.pts := by
    have hc : hfin.toFinset.card = N := by rw [← hn, Set.ncard_eq_toFinset_card _ hfin]
    let e := (hfin.toFinset.equivFinOfCardEq hc).symm
    exact ⟨fun i => (e i : Pt d), fun i j h => e.injective (Subtype.ext h), fun i =>
      hfin.mem_toFinset.1 (e i).2⟩
  set θ : ℝ := 1 + 1 / L with hθ
  have hθ1 : 1 < θ := by rw [hθ]; have : 0 < 1 / L := by positivity
                         linarith
  have hθL : θ * L = L + 1 := by rw [hθ]; field_simp
  set η : ℝ := min 1 ((θ - 1) / (d + 1)) with hη
  have hη0 : 0 < η := lt_min one_pos (div_pos (by linarith) (by positivity))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : d * η ≤ θ - 1 := by
    have h1 : η ≤ (θ - 1) / (d + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  let B : Fin N → Set (Pt d) := fun i => cube (θ • x i) η
  set T : Set (Conf d) := {Y | HC Y ∧ Y.pts ⊆ box d (L + 2) ∧ Y.pts.ncard = N} with hT
  have hsub : Set.univ.pi B ⊆ Conf.ofTuple ⁻¹' T := by
    intro y hy
    have hyi : ∀ i k, θ * x i k ≤ y i k ∧ y i k < θ * x i k + η := fun i k => hy i (mem_univ i) k (mem_univ k)
    have hdist : ∀ i j, i ≠ j → 1 ≤ eucl (y i - y j) := by
      intro i j hij
      have h1 : 1 ≤ eucl (x i - x j) := hX (hxr i) (hxr j) fun h => hij (hxinj h)
      set w : Pt d := θ • (x i - x j) - (y i - y j) with hw
      have hwn : ‖w‖ ≤ η := by
        refine (pi_norm_le_iff_of_nonneg hη0.le).2 fun k => ?_
        have h2 := hyi i k
        have h3 := hyi j k
        simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
        rw [abs_le]
        constructor <;> nlinarith [h2.1, h2.2, h3.1, h3.2]
      have h4 : eucl w ≤ θ - 1 := (eucl_le w).trans (le_trans (by gcongr) hη2)
      have h5 : eucl (θ • (x i - x j)) ≤ eucl w + eucl (y i - y j) := by
        have := eucl_add_le w (y i - y j)
        rwa [hw, sub_add_cancel] at this
      rw [eucl_smul (by linarith)] at h5
      nlinarith
    have hyinj : Function.Injective y := by
      intro i j h
      by_contra hij
      have := hdist i j hij
      rw [h, sub_self] at this
      simp [eucl] at this
      linarith
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      exact hdist i j fun h => hne (by rw [h])
    · rintro _ ⟨i, rfl⟩ k _
      have h2 := hyi i k
      have h3 := hXL (hxr i) k (mem_univ k)
      simp only [mem_Ico] at h3 ⊢
      have h4 : θ * x i k ≤ L + 1 := by rw [← hθL]; exact mul_le_mul_of_nonneg_left h3.2.le (by linarith)
      have h5 : 0 ≤ θ * x i k := mul_nonneg (by linarith) h3.1
      constructor <;> linarith [h2.1, h2.2]
    · change (Set.range y).ncard = N
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hyinj, Set.ncard_univ, Nat.card_eq_fintype_card,
        Fintype.card_fin]
  have hBi : ∀ i, B i ⊆ box d (L + 2) := by
    intro i z hz k _
    have h2 := hz k (mem_univ k)
    have h3 := hXL (hxr i) k (mem_univ k)
    simp only [mem_Ico, Pi.smul_apply, smul_eq_mul] at h2 h3 ⊢
    have h4 : θ * x i k ≤ L + 1 := by rw [← hθL]; exact mul_le_mul_of_nonneg_left h3.2.le (by linarith)
    have h5 : 0 ≤ θ * x i k := mul_nonneg (by linarith) h3.1
    constructor <;> linarith [h2.1, h2.2]
  have hTpos : lam (box d (L + 2)) T ≠ 0 := by
    haveI : IsFiniteMeasure ((volume : Measure (Pt d)).restrict (box d (L + 2))) :=
      ⟨by simpa using hB.volume_ne_top.lt_top⟩
    have h1 : (((N.factorial : ℝ≥0∞)⁻¹) •
      (Measure.pi fun _ : Fin N => (volume : Measure (Pt d)).restrict (box d (L + 2))).map Conf.ofTuple) T
        ≤ lam (box d (L + 2)) T := by
      rw [lam]
      exact Measure.le_sum (fun n : ℕ => ((n.factorial : ℝ≥0∞)⁻¹) •
        (Measure.pi fun _ : Fin n => (volume : Measure (Pt d)).restrict (box d (L + 2))).map Conf.ofTuple) N T
    refine (lt_of_lt_of_le ?_ h1).ne'
    rw [Measure.smul_apply, smul_eq_mul]
    refine ENNReal.mul_pos (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)) (ne_of_gt ?_)
    refine lt_of_lt_of_le ?_ (Measure.le_map_apply measurable_ofTuple.aemeasurable T)
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Measure.pi_pi]
    refine pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
    rw [Measure.restrict_apply (measurableSet_cube _ _), inter_eq_left.2 (hBi i), volume_cube _ hη0.le]
    have : 0 < η ^ d := by positivity
    simpa using this
  set v := (lam (box d (L + 2))).real T with hv
  have hv0 : 0 < v := ENNReal.toReal_pos hTpos (measure_ne_top _ _)
  refine ⟨siteBound d R C * N - Real.log v, fun μ => ?_⟩
  have h1 : Real.exp (-(siteBound d R C * N) + μ * N) * v ≤ xi u μ (box d (L + 2)) := by
    refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun X => weight_nonneg u μ X)
      (integrable_weight hu μ hB hBm) (Real.exp (-(siteBound d R C * N) + μ * N)))
    refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.exp_pos _).le
    rintro Y ⟨h1, h2, h3⟩
    simp only [mem_setOf_eq, weight, if_pos h1]
    refine Real.exp_le_exp.2 ?_
    have h4 := (abs_le.1 (energy_ge hu h1 hB h2)).2
    rw [h3] at h4 ⊢
    linarith
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (Real.exp_pos _).ne' hv0.ne', Real.log_exp] at h2
  linarith

/-- The lower bound with a slope near the closest packing density. -/
lemma pressure_ge (hu : Tame u R C) {ρ : ℝ} (hρ : ρ < rhoCP d) :
    ∃ ρ' > ρ, ∃ c : ℝ, ∀ μ : ℝ, μ * ρ' - c ≤ pressure u μ := by
  have hR := hu.one_le
  have h1 : Tendsto (fun L : ℝ => (maxCard d L : ℝ) / (L + 2 + R) ^ d) atTop (𝓝 (rhoCP d)) := by
    have h2 : Tendsto (fun L : ℝ => 1 + (2 + R) / L) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    have h3 := (rhoCP_spec d).2.div (h2.pow d) (by simp)
    rw [add_zero, one_pow, div_one] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    have e : L + 2 + R = L * (1 + (2 + R) / L) := by field_simp; ring
    simp only [Pi.div_apply]
    rw [e, mul_pow, div_div]
  obtain ⟨L, hL, hL0⟩ := ((h1.eventually_const_lt hρ).and (eventually_gt_atTop 0)).exists
  obtain ⟨c, hc⟩ := pack_lower hu hL0
  have hV : 0 < (L + 2 + R) ^ d := by positivity
  refine ⟨_, hL, c / (L + 2 + R) ^ d, fun μ => ?_⟩
  have h2 := (hc μ).trans ((pressure_spec hu μ).2 (L + 2) (by linarith))
  have e : μ * ((maxCard d L : ℝ) / (L + 2 + R) ^ d) - c / (L + 2 + R) ^ d
      = (μ * maxCard d L - c) / (L + 2 + R) ^ d := by ring
  rw [e, div_le_iff₀ hV]; exact h2

/-! ## The free energy -/

lemma le_freeEnergy (u : Pt d → ℝ) (ρ μ : ℝ) : ((μ * ρ - pressure u μ : ℝ) : EReal) ≤ freeEnergy u ρ :=
  le_iSup (fun μ : ℝ => ((μ * ρ - pressure u μ : ℝ) : EReal)) μ

lemma freeEnergy_ne_bot (u : Pt d → ℝ) (ρ : ℝ) : freeEnergy u ρ ≠ ⊥ :=
  ((EReal.bot_lt_coe _).trans_le (le_freeEnergy u ρ 0)).ne'

lemma freeEnergy_convex (u : Pt d → ℝ) : ConvexFn (freeEnergy u) := by
  intro x y s t hs ht hst
  refine iSup_le fun μ => ?_
  have e : μ * (s * x + t * y) - pressure u μ = s * (μ * x - pressure u μ) + t * (μ * y - pressure u μ) := by
    linear_combination (pressure u μ) * hst
  rw [e, EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_freeEnergy u x μ) (by exact_mod_cast hs))
    (mul_le_mul_of_nonneg_left (le_freeEnergy u y μ) (by exact_mod_cast ht))

lemma freeEnergy_lsc (u : Pt d → ℝ) : LowerSemicontinuous (freeEnergy u) := by
  refine lowerSemicontinuous_iSup fun μ => Continuous.lowerSemicontinuous ?_
  exact continuous_coe_real_ereal.comp (by fun_prop)

lemma freeEnergy_zero (hu : Tame u R C) : freeEnergy u 0 = 0 := by
  refine le_antisymm (iSup_le fun μ => ?_) ?_
  · rw [mul_zero, zero_sub]
    exact_mod_cast neg_nonpos.2 (pressure_nonneg hu μ)
  · by_contra h
    rw [not_le] at h
    obtain ⟨z, hz1, hz2⟩ := EReal.lt_iff_exists_real_btwn.1 h
    have hz0 : z < 0 := by exact_mod_cast hz2
    set μ := min 0 (Real.log (-z / 2)) - siteBound d R C with hμ
    have h1 := pressure_small hu (μ := μ) (by rw [hμ]; linarith [min_le_left 0 (Real.log (-z / 2))])
    have h2 : Real.exp (siteBound d R C + μ) ≤ -z / 2 := by
      rw [← Real.le_log_iff_exp_le (by linarith), hμ]
      linarith [min_le_right 0 (Real.log (-z / 2))]
    have h3 := (le_freeEnergy u 0 μ).trans_lt hz1
    have h4 : μ * 0 - pressure u μ < z := by exact_mod_cast h3
    linarith

lemma freeEnergy_neg (hu : Tame u R C) {ρ : ℝ} (hρ : ρ < 0) : freeEnergy u ρ = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  have h0 := pressure_nonneg hu 0
  set z := |y| + pressure u 0 + 1 with hz
  have hz0 : 0 < z := by have := abs_nonneg y; linarith
  refine lt_of_lt_of_le ?_ (le_freeEnergy u ρ (z / ρ))
  have h1 : z / ρ * ρ = z := div_mul_cancel₀ _ hρ.ne
  have h2 := pressure_mono hu (div_nonpos_of_nonneg_of_nonpos hz0.le hρ.le)
  rw [h1]
  exact_mod_cast (by linarith [le_abs_self y] : y < z - pressure u (z / ρ))

lemma freeEnergy_gt (hu : Tame u R C) {ρ : ℝ} (hρ : rhoCP d < ρ) : freeEnergy u ρ = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  have h0 := siteBound_nonneg hu
  have h1 := (rhoCP_spec d).1
  have h2 : 0 < ρ - rhoCP d := by linarith
  set z := |y| + siteBound d R C * rhoCP d + 2 with hz
  have hz0 : 0 < z := by have := abs_nonneg y; positivity
  set μ := z / (ρ - rhoCP d) with hμ
  refine lt_of_lt_of_le ?_ (le_freeEnergy u ρ μ)
  have h3 := pressure_le hu (μ := μ) (by positivity)
  have h4 : μ * (ρ - rhoCP d) = z := div_mul_cancel₀ _ h2.ne'
  exact_mod_cast (by nlinarith [le_abs_self y] : y < μ * ρ - pressure u μ)

lemma freeEnergy_lt_top (hu : Tame u R C) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < rhoCP d) : freeEnergy u ρ < ⊤ := by
  obtain ⟨ρ', hρ', c, hc⟩ := pressure_ge hu hρ
  refine lt_of_le_of_lt (iSup_le fun μ => ?_) (EReal.coe_lt_top (max c 0))
  rw [EReal.coe_le_coe_iff]
  rcases le_total 0 μ with h | h
  · refine le_trans ?_ (le_max_left _ _)
    have := hc μ
    nlinarith
  · refine le_trans ?_ (le_max_right _ _)
    have := pressure_nonneg hu μ
    nlinarith

end Pressure

end VdW.Lower

namespace VdW

open Lower

/-- The free energy of the short force has the properties that the scalar theory needs. -/
theorem freeEnergyAdmissible (d : ℕ) : FreeEnergyAdmissible d := by
  intro _ φ r hφ
  obtain ⟨C, hu⟩ := hφ.tame
  exact ⟨(rhoCP_spec d).1, (rhoCP_spec d).2, freeEnergy_zero hu, freeEnergy_ne_bot φ, freeEnergy_convex φ,
    freeEnergy_lsc φ, fun ρ hρ => freeEnergy_neg hu hρ, fun ρ hρ => freeEnergy_gt hu hρ,
    fun ρ h0 hρ => freeEnergy_lt_top hu h0 hρ⟩

end VdW
