-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.Heart
public import VanDerWaals.Proofs.Local

/-!
# Mean values in a cube and the Gibbs inequality for states
-/

@[expose] public section

open MeasureTheory Set Filter Topology InformationTheory
open scoped ENNReal NNReal

namespace VdW.Exist

variable {d : ℕ}

/-! ## The energy of a union of regions -/

open Classical in
lemma ptsIn_union_region {X : Conf d} (hX : HC X) {U V : Set (Pt d)} (hU : Bdd U) (hV : Bdd V) :
    ptsIn X (U ∪ V) = ptsIn X U ∪ ptsIn X V := by
  ext x
  rw [Finset.mem_union, mem_ptsIn hX (hU.union hV), mem_ptsIn hX hU, mem_ptsIn hX hV, mem_union]
  tauto

lemma disjoint_ptsIn {X : Conf d} {U V : Set (Pt d)} (h : Disjoint U V) :
    Disjoint (ptsIn X U) (ptsIn X V) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  exact Set.disjoint_left.1 h (mem_of_mem_ptsIn hx).2 (mem_of_mem_ptsIn hy).2

lemma cross_union_left (u : Pt d → ℝ) {X Y : Conf d} (hX : HC X) {U V : Set (Pt d)} (W : Set (Pt d)) (hU : Bdd U)
    (hV : Bdd V) (h : Disjoint U V) :
    cross u X (U ∪ V) Y W = cross u X U Y W + cross u X V Y W := by
  classical
  rw [cross, ptsIn_union_region hX hU hV, Finset.sum_union (disjoint_ptsIn h)]
  rfl

lemma cross_comm {u : Pt d → ℝ} (hu : ∀ x, u (-x) = u x) (X Y : Conf d) (U V : Set (Pt d)) :
    cross u X U Y V = cross u Y V X U := by
  classical
  rw [cross, cross, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x = y
  · simp [h]
  · rw [if_neg h, if_neg (Ne.symm h), ← hu, neg_sub]

lemma cross_union_right {u : Pt d → ℝ} (hu : ∀ x, u (-x) = u x) {X Y : Conf d} (hY : HC Y) {U V : Set (Pt d)}
    (W : Set (Pt d)) (hU : Bdd U) (hV : Bdd V) (h : Disjoint U V) :
    cross u X W Y (U ∪ V) = cross u X W Y U + cross u X W Y V := by
  rw [cross_comm hu, cross_union_left u hY W hU hV h, cross_comm hu Y X, cross_comm hu Y X]

/-- The energy across the boundary of `U` is bounded by the number of points outside of `U`. -/
lemma abs_cross_out_le {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) {X : Conf d} (hX : HC X) {U V : Set (Pt d)}
    (hV : Bdd V) (h : U ⊆ V) :
    |cross u X U X V - cross u X U X U| ≤ (ptsIn X (V \ U)).card * siteBound d R C := by
  have hU := hV.mono h
  have hD : Bdd (V \ U) := hV.mono diff_subset
  have e : cross u X U X V = cross u X U X U + cross u X U X (V \ U) := by
    conv_lhs => rw [← union_diff_cancel h]
    exact cross_union_right hu.even hX U hU hD disjoint_sdiff_right
  rw [e, add_sub_cancel_left, cross_comm hu.even]
  exact abs_cross_le hu hX hD hU

/-- The energies in two regions differ at most by a multiple of the number of points in the difference. -/
lemma abs_cross_sub_le {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) {X : Conf d} (hX : HC X) {U V : Set (Pt d)}
    (hV : Bdd V) (h : U ⊆ V) :
    |cross u X V X V - cross u X U X U| ≤ 2 * ((ptsIn X (V \ U)).card * siteBound d R C) := by
  have hU := hV.mono h
  have hD : Bdd (V \ U) := hV.mono diff_subset
  have e : cross u X V X V = cross u X U X V + cross u X (V \ U) X V := by
    conv_lhs => rw [← union_diff_cancel h]
    rw [cross_union_left u hX _ hU hD disjoint_sdiff_right, union_diff_cancel h]
  have h1 := abs_cross_out_le hu hX hV h
  have h2 := abs_cross_le hu hX hD hV
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma pairSum_cube {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) {X : Conf d} (hX : HC X) (v : Pt d) {l : ℝ}
    (hl : 0 ≤ l) :
    pairSum u (X.pts ∩ cube v l) X = cross u X (cube v l) X (cube (fun k => v k - R) (l + 2 * R)) := by
  have hR := hu.one_le
  refine pairSum_eq_cross hX (bdd_cube v hl) (bdd_cube _ (by linarith)) fun x hx y _ hyV => ?_
  apply hu.range
  by_contra h
  rw [not_lt] at h
  apply hyV
  intro k _
  have h1 := (norm_le_pi_norm (x - y) k).trans h
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le] at h1
  have h2 := hx.2 k (mem_univ k)
  simp only [mem_Ico] at h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ## The number of points near the boundary of a cube -/

/-- The constant in the bound of the number of points in a layer of width `a`. -/
noncomputable def layerC (d : ℕ) (a : ℝ) : ℝ := 2 * d * (((d + 1) * a + 2) * (d + 3) ^ (d - 1))

lemma layerC_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ layerC d a := by unfold layerC; positivity

lemma cellBound_layer_le {a m : ℝ} (ha : 0 ≤ a) (hm : 1 ≤ m) (k : Fin d) :
    cellBound (Function.update (fun _ : Fin d => m) k a) ≤ ((d + 1) * a + 2) * (d + 3) ^ (d - 1) * m ^ (d - 1) := by
  classical
  rw [cellBound, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← mul_pow]
  have : ∏ x ∈ Finset.univ.erase k, (((d : ℝ) + 1) * Function.update (fun _ : Fin d => m) k a x + 2)
      = ∏ x ∈ Finset.univ.erase k, (((d : ℝ) + 1) * m + 2) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _

/-- The number of points between two cubes. -/
lemma card_layer_le {X : Conf d} (hX : HC X) {v w : Pt d} {l m a : ℝ} (ha : 0 ≤ a) (hm : 1 ≤ m)
    (h1 : ∀ k, w k ≤ v k + a) (h2 : ∀ k, v k + m - a ≤ w k + l) :
    ((ptsIn X (cube v m \ cube w l)).card : ℝ) ≤ layerC d a * m ^ (d - 1) := by
  classical
  have hm0 : 0 ≤ m := by linarith
  have hs : ∀ k : Fin d, ∀ j, 0 ≤ Function.update (fun _ : Fin d => m) k a j := by
    intro k j
    rcases eq_or_ne j k with rfl | h
    · simpa using ha
    · rw [Function.update_of_ne h]; exact hm0
  let A : Fin d → Finset (Pt d) := fun k => ptsIn X (rect v (Function.update (fun _ => m) k a))
  let B : Fin d → Finset (Pt d) := fun k =>
    ptsIn X (rect (Function.update v k (v k + m - a)) (Function.update (fun _ => m) k a))
  have hsub : ptsIn X (cube v m \ cube w l) ⊆ Finset.univ.biUnion fun k => A k ∪ B k := by
    intro x hx
    rw [mem_ptsIn hX ((bdd_cube v hm0).mono diff_subset)] at hx
    obtain ⟨hxX, hxv, hxw⟩ := hx
    obtain ⟨k, hk⟩ : ∃ k, x k ∉ Ico (w k) (w k + l) := by
      by_contra hcon
      push Not at hcon
      exact hxw fun k _ => hcon k
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, A, B]
    refine ⟨k, ?_⟩
    rw [mem_ptsIn hX (bdd_rect _ _ (hs k)), mem_ptsIn hX (bdd_rect _ _ (hs k))]
    have hxk := hxv k (mem_univ k)
    simp only [mem_Ico] at hxk hk
    by_cases h3 : w k ≤ x k
    · right
      refine ⟨hxX, fun j _ => ?_⟩
      have hxj := hxv j (mem_univ j)
      rcases eq_or_ne j k with rfl | h
      · simp only [Function.update_self, mem_Ico]
        have h4 : w j + l ≤ x j := by
          by_contra h5; exact hk ⟨h3, not_le.1 h5⟩
        constructor <;> linarith [h2 j, hxk.2]
      · simp only [Function.update_of_ne h]; exact hxj
    · left
      refine ⟨hxX, fun j _ => ?_⟩
      have hxj := hxv j (mem_univ j)
      rcases eq_or_ne j k with rfl | h
      · simp only [Function.update_self, mem_Ico]
        constructor <;> linarith [h1 j, hxk.1]
      · simp only [Function.update_of_ne h]; exact hxj
  have hc : ∀ k, ((A k ∪ B k).card : ℝ) ≤ 2 * (((d + 1) * a + 2) * (d + 3) ^ (d - 1) * m ^ (d - 1)) := by
    intro k
    have h3 := (card_ptsIn_rect hX v _ (hs k)).trans (cellBound_layer_le ha hm k)
    have h4 := (card_ptsIn_rect hX (Function.update v k (v k + m - a)) _ (hs k)).trans (cellBound_layer_le ha hm k)
    have h5 : ((A k ∪ B k).card : ℝ) ≤ (A k).card + (B k).card := by exact_mod_cast Finset.card_union_le _ _
    simp only [A, B] at *
    linarith
  calc ((ptsIn X (cube v m \ cube w l)).card : ℝ)
      ≤ ((Finset.univ.biUnion fun k => A k ∪ B k).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ k, ((A k ∪ B k).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _k : Fin d, 2 * (((d + 1) * a + 2) * (d + 3) ^ (d - 1) * m ^ (d - 1)) := Finset.sum_le_sum fun k _ => hc k
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, layerC]; ring

/-! ## Functions that scale like a volume -/

/-- A monotone function of the side of a cube that is additive for the division into `n^d` cubes is a multiple of the
volume. -/
lemma eq_mul_pow_of_additive {h : ℝ → ℝ} (hmono : ∀ L L' : ℝ, 0 < L → L ≤ L' → h L ≤ h L')
    (hadd : ∀ (n : ℕ) (l : ℝ), 0 < n → 0 < l → h (n * l) = n ^ d * h l) {L : ℝ} (hL : 0 < L) :
    h L = h 1 * L ^ d := by
  have hq : ∀ m n : ℕ, 0 < m → 0 < n → h (m / n) = h 1 * ((m : ℝ) / n) ^ d := by
    intro m n hm hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have e1 := hadd n (1 / n) hn (by positivity)
    have e2 := hadd m (1 / n) hm (by positivity)
    rw [mul_one_div, div_self hn'.ne'] at e1
    rw [mul_one_div] at e2
    rw [e2, e1, div_pow]; field_simp
  have hlim : Tendsto (fun n : ℕ => ((⌊L * n⌋₊ : ℝ) / n)) atTop (𝓝 L) :=
    (tendsto_nat_floor_mul_div_atTop hL.le).comp tendsto_natCast_atTop_atTop
  have hlim2 : Tendsto (fun n : ℕ => (((⌊L * n⌋₊ + 1 : ℕ) : ℝ) / n)) atTop (𝓝 L) := by
    have := hlim.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at this
    refine this.congr fun n => ?_
    push_cast; ring
  have hev : ∀ᶠ n : ℕ in atTop, 0 < n ∧ 0 < ⌊L * n⌋₊ := by
    have h1 : Tendsto (fun n : ℕ => L * n) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hL
    filter_upwards [eventually_gt_atTop 0, h1.eventually_ge_atTop 1] with n h2 h3
    exact ⟨h2, Nat.floor_pos.2 h3⟩
  refine le_antisymm ?_ ?_
  · refine ge_of_tendsto ((hlim2.pow d).const_mul (h 1)) ?_
    filter_upwards [hev] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn.1
    rw [← hq _ _ (Nat.succ_pos _) hn.1]
    refine hmono _ _ hL ?_
    rw [le_div_iff₀ hn']
    push_cast
    exact (Nat.lt_floor_add_one _).le
  · refine le_of_tendsto ((hlim.pow d).const_mul (h 1)) ?_
    filter_upwards [hev] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn.1
    have hm' : (0:ℝ) < (⌊L * n⌋₊ : ℝ) := by exact_mod_cast hn.2
    rw [← hq _ _ hn.2 hn.1]
    refine hmono _ _ (by positivity) ?_
    rw [div_le_iff₀ hn']
    exact Nat.floor_le (by positivity)

/-! ## Mean values in a cube -/

variable {ω : Measure (Conf d)}

open Classical in
lemma ptsIn_box_eq {X : Conf d} (hX : HC X) {l : ℝ} (hl : 0 < l) (n : ℕ) :
    ptsIn X (box d (n * l)) = (latBox d n).biUnion fun b => ptsIn X (cube (corner l b) l) := by
  ext x
  rw [mem_ptsIn hX (bdd_box (by positivity)), Finset.mem_biUnion]
  constructor
  · rintro ⟨hx, hxB⟩
    refine ⟨fun k => ⌊x k / l⌋, ?_, (mem_ptsIn hX (bdd_cube _ hl.le)).2 ⟨hx, fun k _ => ?_⟩⟩
    · refine Fintype.mem_piFinset.2 fun k => Finset.mem_Ico.2 ?_
      have h := hxB k (mem_univ k)
      refine ⟨Int.floor_nonneg.2 (div_nonneg h.1 hl.le), ?_⟩
      rw [Int.floor_lt, div_lt_iff₀ hl]
      push_cast; exact h.2
    · have h1 := Int.floor_le (x k / l)
      have h2 := Int.lt_floor_add_one (x k / l)
      rw [le_div_iff₀ hl] at h1
      rw [div_lt_iff₀ hl] at h2
      simp only [corner, mem_Ico]
      constructor <;> nlinarith
  · rintro ⟨b, hb, hx⟩
    rw [mem_ptsIn hX (bdd_cube _ hl.le)] at hx
    exact ⟨hx.1, cube_corner_subset hl le_rfl hb hx.2⟩

/-- The mean of a sum over the points in a cube, for terms that are nonnegative and depend on the configuration in a
translation invariant way, is a multiple of the volume. -/
theorem mean_cube (hω : IsState ω) {F : Pt d → Conf d → ℝ} (hF0 : ∀ X, HC X → ∀ x ∈ X.pts, 0 ≤ F x X)
    (hFs : ∀ X v x, F (x + v) (X.shift v) = F x X)
    (hint : ∀ v l, 0 ≤ l → Integrable (fun X => ∑ x ∈ ptsIn X (cube v l), F x X) ω) (v : Pt d) {L : ℝ} (hL : 0 < L) :
    ∫ X, ∑ x ∈ ptsIn X (cube v L), F x X ∂ω = (∫ X, ∑ x ∈ ptsIn X (box d 1), F x X ∂ω) * L ^ d := by
  classical
  haveI := hω.prob
  have hshift : ∀ (v : Pt d) (l : ℝ), 0 ≤ l →
      ∫ X, ∑ x ∈ ptsIn X (cube v l), F x X ∂ω = ∫ X, ∑ x ∈ ptsIn X (box d l), F x X ∂ω := by
    intro v l hl
    conv_lhs => rw [← hω.invariant v]
    rw [integral_map (measurable_shift v).aemeasurable]
    · refine integral_congr_ae (Eventually.of_forall fun X => ?_)
      simp only
      rw [ptsIn_shift, cube_preimage, sub_self, ← box_eq_cube, Finset.sum_map]
      exact Finset.sum_congr rfl fun x _ => hFs X v x
    · rw [hω.invariant v]; exact (hint v l hl).1
  rw [hshift v L hL.le]
  refine eq_mul_pow_of_additive (h := fun L => ∫ X, ∑ x ∈ ptsIn X (box d L), F x X ∂ω) ?_ ?_ hL
  · intro L L' hL hLL'
    simp only [box_eq_cube]
    refine integral_mono_ae (hint 0 L hL.le) (hint 0 L' (hL.le.trans hLL')) ?_
    filter_upwards [hω.hardcore] with X hX
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x hx _ => hF0 X hX x (mem_of_mem_ptsIn hx).1
    refine ptsIn_mono hX (bdd_cube _ (hL.le.trans hLL')) fun x hx k hk => ?_
    exact ⟨(hx k hk).1, (hx k hk).2.trans_le (by simpa using hLL')⟩
  · intro n l hn hl
    have h1 : ∀ᵐ X ∂ω, ∑ x ∈ ptsIn X (box d (n * l)), F x X
        = ∑ b ∈ latBox d n, ∑ x ∈ ptsIn X (cube (corner l b) l), F x X := by
      filter_upwards [hω.hardcore] with X hX
      rw [ptsIn_box_eq hX hl n, Finset.sum_biUnion]
      intro b _ b' _ hne
      refine disjoint_ptsIn ?_
      rw [Set.disjoint_left]
      intro x hx hy
      have := corner_gap hl hne hx hy
      simp at this
    rw [integral_congr_ae h1, integral_finsetSum _ fun b _ => hint _ l hl.le,
      Finset.sum_congr rfl fun b _ => hshift (corner l b) l hl.le, Finset.sum_const, card_latBox, nsmul_eq_mul,
      Nat.cast_pow]

/-- The number of points in a bounded region is an integrable function. -/
lemma integrable_card (hω : IsState ω) {U : Set (Pt d)} (hU : Bdd U) (hUm : MeasurableSet U) :
    Integrable (fun X => ((ptsIn X U).card : ℝ)) ω := by
  haveI := hω.prob
  obtain ⟨v, s, hs, h⟩ := hU
  have hU : Bdd U := ⟨v, s, hs, h⟩
  refine Integrable.of_bound (C := cellBound s) ?_ ?_
  · refine ⟨fun X => ((ptsIn (core X) U).card : ℝ), (measurable_card measurable_core HC_core hU hUm).stronglyMeasurable, ?_⟩
    filter_upwards [hω.hardcore] with X hX
    rw [core_eq hX]
  · filter_upwards [hω.hardcore] with X hX
    rw [Real.norm_of_nonneg (by positivity)]
    refine le_trans ?_ (card_ptsIn_rect hX v s hs)
    exact_mod_cast Finset.card_le_card (ptsIn_mono hX (bdd_rect v s hs) h)

/-- The energy between two bounded regions is an integrable function. -/
lemma integrable_cross {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (hω : IsState ω) {U V : Set (Pt d)} (hU : Bdd U)
    (hUm : MeasurableSet U) (hV : Bdd V) (hVm : MeasurableSet V) :
    Integrable (fun X => cross u X U X V) ω := by
  haveI := hω.prob
  refine Integrable.mono' ((integrable_card hω hU hUm).mul_const (siteBound d R C)) ?_ ?_
  · refine ⟨fun X => cross u (core X) U (core X) V, (measurable_cross hu.measurable measurable_core HC_core measurable_core
      HC_core hU hUm hV hVm).stronglyMeasurable, ?_⟩
    filter_upwards [hω.hardcore] with X hX
    rw [core_eq hX]
  · filter_upwards [hω.hardcore] with X hX
    exact abs_cross_le hu hX hU hV

/-- The mean number of points in a cube with side `L` is `density ω * L^d`. -/
theorem density_cube (hω : IsState ω) (v : Pt d) {L : ℝ} (hL : 0 < L) :
    ∫ X, ((X.pts ∩ cube v L).ncard : ℝ) ∂ω = density ω * L ^ d := by
  have h := mean_cube hω (F := fun _ _ => 1) (fun _ _ _ _ => zero_le_one) (fun _ _ _ => rfl)
    (fun v l hl => by simpa using integrable_card hω (bdd_cube v hl) (measurableSet_cube v l)) v hL
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card_ptsIn] at h
  exact h

/-- The energy of the point `x` with all other points. -/
noncomputable def siteE (u : Pt d → ℝ) (x : Pt d) (X : Conf d) : ℝ := ∑ᶠ (y) (_ : y ∈ X.pts \ {x}), u (x - y)

lemma siteE_shift (u : Pt d → ℝ) (X : Conf d) (v x : Pt d) : siteE u (x + v) (X.shift v) = siteE u x X := by
  rw [siteE, siteE, ← finsum_comp_equiv (Equiv.addRight v)]
  refine finsum_congr fun y => ?_
  have e : (y + v ∈ (X.shift v).pts \ {x + v}) = (y ∈ X.pts \ {x}) := by simp [Conf.shift]
  simp only [Equiv.coe_addRight, add_sub_add_right_eq_sub, e]

lemma sum_siteE {u : Pt d → ℝ} {X : Conf d} (hX : HC X) {U : Set (Pt d)} (hU : Bdd U) :
    ∑ x ∈ ptsIn X U, siteE u x X = pairSum u (X.pts ∩ U) X := by
  rw [pairSum, finsum_mem_eq_finite_toFinset_sum _ (hX.finite hU)]
  have e : (hX.finite hU).toFinset = ptsIn X U := by rw [ptsIn, dif_pos (hX.finite hU)]
  rw [e]; rfl

lemma abs_siteE_le {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) {X : Conf d} (hX : HC X) {x : Pt d} (hx : x ∈ X.pts) :
    |siteE u x X| ≤ siteBound d R C := by
  classical
  have hR := hu.one_le
  have hB : Bdd (cube (fun k => x k - R) (1 + 2 * R)) := bdd_cube _ (by linarith)
  have e : siteE u x X = ∑ y ∈ ptsIn X (cube (fun k => x k - R) (1 + 2 * R)), if x = y then 0 else u (x - y) := by
    rw [siteE, finsum_eq_sum_of_support_subset (s := ptsIn X (cube (fun k => x k - R) (1 + 2 * R)))]
    · refine Finset.sum_congr rfl fun y hy => ?_
      rw [mem_ptsIn hX hB] at hy
      rw [finsum_eq_if]
      by_cases hxy : x = y
      · simp [hxy]
      · rw [if_neg hxy, if_pos ⟨hy.1, fun h => hxy (by simpa using h.symm)⟩]
    · intro y hy
      rw [Function.mem_support, finsum_eq_if] at hy
      have h1 : y ∈ X.pts \ {x} := by
        by_contra h1; rw [if_neg h1] at hy; exact hy rfl
      rw [if_pos h1] at hy
      rw [Finset.mem_coe, mem_ptsIn hX hB]
      refine ⟨h1.1, fun k _ => ?_⟩
      have h2 : ‖x - y‖ ≤ R := by
        by_contra h3; exact hy (hu.range _ (not_le.1 h3))
      have h1 := (norm_le_pi_norm (x - y) k).trans h2
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_le] at h1
      simp only [mem_Ico]
      constructor <;> linarith [h1.1, h1.2]
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine sum_abs_le hu hX _ (fun y hy => ((mem_ptsIn hX hB).1 hy).1) fun y hy hne => ?_
  exact hX hx ((mem_ptsIn hX hB).1 hy).1 hne

lemma integrable_pairSum {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (hω : IsState ω) (v : Pt d) {l : ℝ} (hl : 0 ≤ l) :
    Integrable (fun X => pairSum u (X.pts ∩ cube v l) X) ω := by
  have hR := hu.one_le
  refine (integrable_cross hu hω (bdd_cube v hl) (measurableSet_cube v l) (bdd_cube (fun k => v k - R)
    (show 0 ≤ l + 2 * R by linarith)) (measurableSet_cube _ _)).congr ?_
  filter_upwards [hω.hardcore] with X hX
  rw [pairSum_cube hu hX v hl]

/-- The mean energy of the points in a cube with side `L` is `energyDensity u ω * L^d`. -/
theorem energy_cube {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (hω : IsState ω) (v : Pt d) {L : ℝ} (hL : 0 < L) :
    ∫ X, (1 / 2) * pairSum u (X.pts ∩ cube v L) X ∂ω = energyDensity u ω * L ^ d := by
  set B := siteBound d R C with hB
  have key : ∀ (v : Pt d) (l : ℝ), 0 ≤ l → (fun X => ∑ x ∈ ptsIn X (cube v l), (1 / 2 * siteE u x X + B)) =ᵐ[ω]
      fun X => 1 / 2 * pairSum u (X.pts ∩ cube v l) X + B * ((ptsIn X (cube v l)).card : ℝ) := by
    intro v l hl
    filter_upwards [hω.hardcore] with X hX
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_siteE hX (bdd_cube v hl), Finset.sum_const, nsmul_eq_mul,
      mul_comm B]
  have hi : ∀ (v : Pt d) (l : ℝ), 0 ≤ l → Integrable (fun X => 1 / 2 * pairSum u (X.pts ∩ cube v l) X
      + B * ((ptsIn X (cube v l)).card : ℝ)) ω := fun v l hl =>
    ((integrable_pairSum hu hω v hl).const_mul _).add
      ((integrable_card hω (bdd_cube v hl) (measurableSet_cube v l)).const_mul _)
  have h := mean_cube hω (F := fun x X => 1 / 2 * siteE u x X + B) (fun X hX x hx => by
      have h1 := abs_siteE_le hu hX hx
      have h2 := (abs_nonneg _).trans h1
      rw [abs_le] at h1
      linarith [h1.1])
    (fun X v x => by simp only [siteE_shift]) (fun v l hl => (hi v l hl).congr (key v l hl).symm) v hL
  have hs : ∀ (v : Pt d) (l : ℝ), 0 < l → ∫ X, ∑ x ∈ ptsIn X (cube v l), (1 / 2 * siteE u x X + B) ∂ω
      = ∫ X, 1 / 2 * pairSum u (X.pts ∩ cube v l) X ∂ω + B * (density ω * l ^ d) := by
    intro v l hl
    rw [integral_congr_ae (key v l hl.le), integral_add ((integrable_pairSum hu hω v hl.le).const_mul _)
      ((integrable_card hω (bdd_cube v hl.le) (measurableSet_cube v l)).const_mul _), integral_const_mul B]
    simp_rw [card_ptsIn]
    rw [density_cube hω v hl]
  rw [hs v L hL, box_eq_cube, hs 0 1 one_pos] at h
  have e : energyDensity u ω = ∫ X, 1 / 2 * pairSum u (X.pts ∩ cube 0 1) X ∂ω := by
    rw [energyDensity]; simp_rw [box_eq_cube]
  rw [e]
  rw [one_pow, mul_one] at h
  linarith

/-! ## The Gibbs inequality -/

/-- The exponent of the Boltzmann weight in a region. -/
noncomputable def expo (u : Pt d → ℝ) (μ : ℝ) (U : Set (Pt d)) (X : Conf d) : ℝ :=
  -((1 / 2) * cross u (core X) U (core X) U) + μ * (ptsIn (core X) U).card

lemma measurable_expo {u : Pt d → ℝ} (hu : Measurable u) (μ : ℝ) {U : Set (Pt d)} (hU : Bdd U)
    (hUm : MeasurableSet U) : Measurable (expo u μ U) :=
  ((measurable_cross hu measurable_core HC_core measurable_core HC_core hU hUm hU hUm).const_mul _).neg.add
    ((measurable_card measurable_core HC_core hU hUm).const_mul _)

lemma ptsIn_restrict (X : Conf d) {U V : Set (Pt d)} (h : V ⊆ U) : ptsIn (X.restrict U) V = ptsIn X V := by
  have e : (X.restrict U).pts ∩ V = X.pts ∩ V := by
    ext x; simp only [Conf.restrict, mem_inter_iff]; exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, h hx.2⟩, hx.2⟩⟩
  unfold ptsIn; rw [e]

lemma cross_restrict (u : Pt d → ℝ) (X : Conf d) {U V W : Set (Pt d)} (hV : V ⊆ U) (hW : W ⊆ U) :
    cross u (X.restrict U) V (X.restrict U) W = cross u X V X W := by
  unfold cross; rw [ptsIn_restrict X hV, ptsIn_restrict X hW]

lemma expo_restrict (u : Pt d → ℝ) (μ : ℝ) {X : Conf d} (hX : HC X) {U V : Set (Pt d)} (hV : V ⊆ U) :
    expo u μ V (X.restrict U) = expo u μ V X := by
  rw [expo, expo, core_eq hX, core_eq (hX.restrict U), cross_restrict u X hV hV, ptsIn_restrict X hV]

lemma abs_expo_le {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (μ : ℝ) {v s : Pt d} (hs : ∀ k, 0 ≤ s k)
    {U : Set (Pt d)} (hU : U ⊆ rect v s) (X : Conf d) :
    |expo u μ U X| ≤ (siteBound d R C + |μ|) * cellBound s := by
  have hUb : Bdd U := ⟨v, s, hs, hU⟩
  have h1 := abs_cross_le hu (HC_core X) hUb hUb
  have h2 : ((ptsIn (core X) U).card : ℝ) ≤ cellBound s := by
    refine le_trans ?_ (card_ptsIn_rect (HC_core X) v s hs)
    exact_mod_cast Finset.card_le_card (ptsIn_mono (HC_core X) (bdd_rect v s hs) hU)
  have h3 := siteBound_nonneg hu
  have h5 : (0:ℝ) ≤ (ptsIn (core X) U).card := by positivity
  have h6 : |μ * (ptsIn (core X) U).card| ≤ |μ| * cellBound s := by
    rw [abs_mul, abs_of_nonneg h5]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have h7 : ((ptsIn (core X) U).card : ℝ) * siteBound d R C ≤ cellBound s * siteBound d R C :=
    mul_le_mul_of_nonneg_right h2 h3
  have h8 : 0 ≤ ((ptsIn (core X) U).card : ℝ) * siteBound d R C := mul_nonneg h5 h3
  rw [expo]
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h6.1, h6.2]

/-- The partition function as an integral with respect to the Poisson process. -/
lemma integral_expo_poi (u : Pt d → ℝ) (μ : ℝ) {U : Set (Pt d)} (hU : Bdd U) (hUm : MeasurableSet U) :
    ∫ X in {X : Conf d | HC X}, Real.exp (expo u μ U X) ∂(poi U) = Real.exp (-(volume U).toReal) * xi u μ U := by
  classical
  rw [← integral_indicator measurableSet_HC, poi, integral_smul_measure,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, xi, integral_congr_ae (weight_ae_eq hU hUm), smul_eq_mul]
  congr 1

/-- The Gibbs inequality in a bounded region. -/
lemma integral_expo_le {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (μ : ℝ) (hω : IsState ω) {U : Set (Pt d)}
    (hU : Bdd U) (hUm : MeasurableSet U) (h : relEnt ω U ≠ ∞) :
    ∫ X, expo u μ U X ∂ω ≤ (relEnt ω U).toReal - (volume U).toReal + Real.log (xi u μ U) := by
  haveI := hω.prob
  haveI := isProbabilityMeasure_poi hU.volume_ne_top
  haveI := isProb_map (μ := ω) (measurable_restrict hUm)
  obtain ⟨v, s, hs, hh⟩ := hU
  have hU : Bdd U := ⟨v, s, hs, hh⟩
  have hb := abs_expo_le hu μ hs hh
  have hm := measurable_expo hu.measurable μ hU hUm
  have hE : (ω.map fun X => X.restrict U) {X : Conf d | HC X}ᶜ = 0 := by
    rw [Measure.map_apply (measurable_restrict hUm) measurableSet_HC.compl]
    refine measure_mono_null ?_ (ae_iff.1 hω.hardcore)
    intro X hX hc
    exact hX (hc.restrict U)
  have h1 := integral_le_klDiv_add_log (μ := ω.map fun X : Conf d => X.restrict U) (π := poi U) measurableSet_HC hE hm h
    (Integrable.of_bound hm.aestronglyMeasurable _ (Eventually.of_forall hb))
    (Integrable.of_bound (C := Real.exp ((siteBound d R C + |μ|) * cellBound s))
      (Real.measurable_exp.comp hm).aestronglyMeasurable (Eventually.of_forall fun X => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.2 ((le_abs_self _).trans (hb X))))
  rw [integral_expo_poi u μ hU hUm, Real.log_mul (Real.exp_pos _).ne'
    (lt_of_lt_of_le one_pos (one_le_xi hu μ hU hUm)).ne', Real.log_exp,
    integral_map (measurable_restrict hUm).aemeasurable hm.aestronglyMeasurable] at h1
  have h2 : ∫ X, expo u μ U (X.restrict U) ∂ω = ∫ X, expo u μ U X ∂ω := by
    refine integral_congr_ae ?_
    filter_upwards [hω.hardcore] with X hX
    exact expo_restrict u μ hX Subset.rfl
  rw [h2] at h1
  simp only [relEnt]
  linarith

/-- The exponent in a cube and the free energy per volume differ by a boundary term. -/
lemma abs_integral_expo_sub_le {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (μ : ℝ) (hω : IsState ω) (v : Pt d) {L : ℝ}
    (hL : 1 ≤ L) :
    |∫ X, expo u μ (cube v L) X ∂ω - (μ * density ω - energyDensity u ω) * L ^ d|
      ≤ siteBound d R C * (layerC d (2 * R) * (L + 2 * R) ^ (d - 1)) := by
  haveI := hω.prob
  have hR := hu.one_le
  have hL0 : 0 < L := by linarith
  have h1 : (μ * density ω - energyDensity u ω) * L ^ d
      = ∫ X, (μ * ((X.pts ∩ cube v L).ncard : ℝ) - 1 / 2 * pairSum u (X.pts ∩ cube v L) X) ∂ω := by
    rw [integral_sub, integral_const_mul, density_cube hω v hL0, energy_cube hu hω v hL0]
    · ring
    · have := integrable_card hω (bdd_cube v hL0.le) (measurableSet_cube v L)
      simp_rw [card_ptsIn] at this
      exact this.const_mul μ
    · exact (integrable_pairSum hu hω v hL0.le).const_mul _
  have hi1 : Integrable (expo u μ (cube v L)) ω :=
    Integrable.of_bound (measurable_expo hu.measurable μ (bdd_cube v hL0.le)
      (measurableSet_cube v L)).aestronglyMeasurable _ (Eventually.of_forall
        (abs_expo_le hu μ (v := v) (s := fun _ => L) (fun _ => hL0.le) Subset.rfl))
  have hi2 : Integrable (fun X => μ * ((X.pts ∩ cube v L).ncard : ℝ) - 1 / 2 * pairSum u (X.pts ∩ cube v L) X) ω := by
    have := integrable_card hω (bdd_cube v hL0.le) (measurableSet_cube v L)
    simp_rw [card_ptsIn] at this
    exact (this.const_mul μ).sub ((integrable_pairSum hu hω v hL0.le).const_mul _)
  rw [h1, ← integral_sub hi1 hi2]
  have hb : ∀ᵐ X ∂ω, ‖expo u μ (cube v L) X - (μ * ((X.pts ∩ cube v L).ncard : ℝ)
      - 1 / 2 * pairSum u (X.pts ∩ cube v L) X)‖ ≤ siteBound d R C * (layerC d (2 * R) * (L + 2 * R) ^ (d - 1)) := by
    filter_upwards [hω.hardcore] with X hX
    have hV : Bdd (cube (fun k : Fin d => v k - R) (L + 2 * R)) := bdd_cube _ (by linarith)
    have hsub : cube v L ⊆ cube (fun k : Fin d => v k - R) (L + 2 * R) := by
      intro x hx k hk
      have := hx k hk
      simp only [mem_Ico] at this ⊢
      constructor <;> linarith [this.1, this.2]
    have h2 := abs_cross_out_le hu hX hV hsub
    have h3 := card_layer_le hX (v := fun k : Fin d => v k - R) (w := v) (l := L) (m := L + 2 * R)
      (a := 2 * R) (by linarith) (by linarith) (fun k => by linarith) (fun k => by linarith)
    have h4 := mul_le_mul_of_nonneg_right h3 (siteBound_nonneg (d := d) hu)
    have h5 := (abs_nonneg _).trans h2
    rw [expo, core_eq hX, card_ptsIn, pairSum_cube hu hX v hL0.le, Real.norm_eq_abs]
    rw [abs_le] at *
    constructor <;> linarith [h2.1, h2.2]
  have := norm_integral_le_of_norm_le_const hb
  simpa using this

/-- Terms of the order of the surface vanish per volume. -/
lemma tendsto_surface (hd : 1 ≤ d) (K a : ℝ) :
    Tendsto (fun L : ℝ => K * (L + a) ^ (d - 1) / L ^ d) atTop (𝓝 0) := by
  have h1 : Tendsto (fun L : ℝ => 1 + a / L) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have h2 : Tendsto (fun L : ℝ => K * (1 + a / L) ^ (d - 1) * L⁻¹) atTop (𝓝 (K * (1 + 0) ^ (d - 1) * 0)) :=
    ((h1.pow (d - 1)).const_mul K).mul tendsto_inv_atTop_zero
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have e1 : 1 + a / L = (L + a) / L := by field_simp
  rw [e1, div_pow, Nat.add_sub_cancel]
  field_simp
  ring

/-- The Gibbs inequality per volume: the free energy of a state is at least `-pressure`. -/
theorem gibbs_ge (hd : 1 ≤ d) {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (μ : ℝ) (hω : IsState ω)
    (h : relDens ω ≠ ∞) :
    -pressure u μ ≤ energyDensity u ω - μ * density ω - (1 - (relDens ω).toReal) := by
  set K := siteBound d R C * layerC d (2 * R) with hK
  have hlim1 := tendsto_surface hd K (2 * R)
  have hlim2 := (pressure_spec hu μ).1
  have hlim3 : Tendsto (fun L : ℝ => (relEnt ω (box d L)).toReal / L ^ d) atTop (𝓝 (relDens ω).toReal) := by
    refine ((ENNReal.tendsto_toReal h).comp (tendsto_relEnt hω)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    rw [Function.comp, ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity)]
  have hlim := ((hlim3.sub_const 1).add hlim2).add hlim1
  have h1 : μ * density ω - energyDensity u ω ≤ (relDens ω).toReal - 1 + pressure u μ + 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hL0 : 0 < L := by linarith
    have hLd : 0 < L ^ d := by positivity
    have hfin : relEnt ω (box d L) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top h ENNReal.ofReal_ne_top) (relEnt_box_le hL0)
    have h2 := integral_expo_le hu μ hω (bdd_box hL0.le) (measurableSet_box L) hfin
    have h3 := abs_integral_expo_sub_le hu μ hω 0 hL
    rw [← box_eq_cube, abs_le] at h3
    have hv : (volume (box d L)).toReal = L ^ d := by
      rw [box_eq_cube, volume_cube _ hL0.le, ENNReal.toReal_ofReal hLd.le]
    rw [hv] at h2
    have h4 : (μ * density ω - energyDensity u ω) * L ^ d
        ≤ (relEnt ω (box d L)).toReal - L ^ d + Real.log (xi u μ (box d L)) + K * (L + 2 * R) ^ (d - 1) := by
      rw [hK]; linarith [h3.1]
    have e : (relEnt ω (box d L)).toReal / L ^ d - 1 + Real.log (xi u μ (box d L)) / L ^ d
        + K * (L + 2 * R) ^ (d - 1) / L ^ d
        = ((relEnt ω (box d L)).toReal - L ^ d + Real.log (xi u μ (box d L)) + K * (L + 2 * R) ^ (d - 1)) / L ^ d := by
      field_simp
    rw [e, le_div_iff₀ hLd]
    exact h4
  linarith

end VdW.Exist
