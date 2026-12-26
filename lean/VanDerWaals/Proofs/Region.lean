-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.Sums
public import VanDerWaals.Proofs.Limit

/-!
# The energy and the partition function in a bounded region
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace VdW

variable {d : ℕ}

/-- What the finite volume estimates use of a pair energy `u`: even, measurable, bounded by `C` outside of the core, and
zero for vectors with maximum norm above `R`. -/
structure Tame (u : Pt d → ℝ) (R C : ℝ) : Prop where
  one_le : 1 ≤ R
  nonneg : 0 ≤ C
  even : ∀ x, u (-x) = u x
  measurable : Measurable u
  bounded : ∀ x, 1 ≤ eucl x → |u x| ≤ C
  range : ∀ x, R < ‖x‖ → u x = 0

open Classical in
/-- The sum of the pair energies between the points of `X` in `U` and the points of `Y` in `V`, equal points left out. -/
noncomputable def cross (u : Pt d → ℝ) (X : Conf d) (U : Set (Pt d)) (Y : Conf d) (V : Set (Pt d)) : ℝ :=
  ∑ x ∈ ptsIn X U, ∑ y ∈ ptsIn Y V, if x = y then 0 else u (x - y)

lemma pairSum_eq_cross {u : Pt d → ℝ} {X : Conf d} (hX : HC X) {U V : Set (Pt d)} (hU : Bdd U) (hV : Bdd V)
    (h : ∀ x ∈ X.pts ∩ U, ∀ y ∈ X.pts, y ∉ V → u (x - y) = 0) :
    pairSum u (X.pts ∩ U) X = cross u X U X V := by
  classical
  rw [pairSum, finsum_mem_eq_finite_toFinset_sum _ (hX.finite hU), cross]
  have e : (hX.finite hU).toFinset = ptsIn X U := by rw [ptsIn, dif_pos (hX.finite hU)]
  rw [e]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [mem_ptsIn hX hU] at hx
  rw [finsum_eq_sum_of_support_subset (s := ptsIn X V)]
  · refine Finset.sum_congr rfl fun y hy => ?_
    rw [mem_ptsIn hX hV] at hy
    rw [finsum_eq_if]
    by_cases hxy : x = y
    · simp [hxy]
    · rw [if_neg hxy, if_pos ⟨hy.1, fun h => hxy (by simpa using h.symm)⟩]
  · intro y hy
    rw [Function.mem_support, finsum_eq_if] at hy
    have h1 : y ∈ X.pts \ {x} := by
      by_contra h1; rw [if_neg h1] at hy; exact hy rfl
    rw [if_pos h1] at hy
    rw [Finset.mem_coe, mem_ptsIn hX hV]
    refine ⟨h1.1, ?_⟩
    by_contra h2
    exact hy (h x hx y h1.1 h2)

lemma energy_eq_cross {u : Pt d → ℝ} {X : Conf d} (hX : HC X) {U : Set (Pt d)} (hU : Bdd U)
    (hXU : X.pts ⊆ U) : energy u X = (1 / 2) * cross u X U X U := by
  have h1 : X.pts ∩ U = X.pts := inter_eq_left.2 hXU
  rw [energy, ← pairSum_eq_cross hX hU hU (fun x _ y hy hyU => absurd (hXU hy) hyU), h1]

lemma ncard_eq_card {X : Conf d} {U : Set (Pt d)} (hXU : X.pts ⊆ U) :
    X.pts.ncard = (ptsIn X U).card := by
  rw [card_ptsIn, inter_eq_left.2 hXU]

/-- The number of points at maximum distance at most `R` from a given point. -/
lemma sum_abs_le {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) {X : Conf d} (hX : HC X) (F : Finset (Pt d))
    (hF : (F : Set (Pt d)) ⊆ X.pts) {x : Pt d} (hx : ∀ y ∈ F, x ≠ y → 1 ≤ eucl (x - y)) :
    ∑ y ∈ F, |if x = y then 0 else u (x - y)| ≤ C * cellBound (fun _ : Fin d => 2 * R + 1) := by
  classical
  have hR : 0 ≤ 2 * R + 1 := by linarith [hu.one_le]
  set B := rect (fun k => x k - R) (fun _ : Fin d => 2 * R + 1) with hB
  have hBb : Bdd B := bdd_rect _ _ fun _ => hR
  have h1 : ∑ y ∈ F, |if x = y then 0 else u (x - y)|
      = ∑ y ∈ F.filter (· ∈ B), |if x = y then 0 else u (x - y)| := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with h2 h3 h3 <;> try simp
    apply hu.range
    by_contra h4
    rw [not_lt] at h4
    apply h3
    intro k _
    have := (norm_le_pi_norm (x - y) k).trans h4
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le] at this
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  have h2 : F.filter (· ∈ B) ⊆ ptsIn X B := by
    intro y hy
    rw [Finset.mem_filter] at hy
    exact (mem_ptsIn hX hBb).2 ⟨hF hy.1, hy.2⟩
  rw [h1]
  calc ∑ y ∈ F.filter (· ∈ B), |if x = y then 0 else u (x - y)|
      ≤ ∑ _y ∈ F.filter (· ∈ B), C := by
        refine Finset.sum_le_sum fun y hy => ?_
        split_ifs with h
        · simpa using hu.nonneg
        · exact hu.bounded _ (hx y (Finset.mem_filter.1 hy).1 h)
    _ = (F.filter (· ∈ B)).card * C := by simp
    _ ≤ cellBound (fun _ : Fin d => 2 * R + 1) * C := by
        refine mul_le_mul_of_nonneg_right ?_ hu.nonneg
        refine le_trans ?_ (card_ptsIn_rect hX (fun k => x k - R) (fun _ => 2 * R + 1) fun _ => hR)
        exact_mod_cast Finset.card_le_card h2
    _ = _ := mul_comm _ _

/-- The energy of a particle in a configuration with hard core is bounded. -/
noncomputable def siteBound (d : ℕ) (R C : ℝ) : ℝ := C * cellBound (fun _ : Fin d => 2 * R + 1)

lemma abs_cross_le {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) {X : Conf d} (hX : HC X)
    {U V : Set (Pt d)} (hU : Bdd U) (hV : Bdd V) :
    |cross u X U X V| ≤ (ptsIn X U).card * siteBound d R C := by
  classical
  rw [cross]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ x ∈ ptsIn X U, |∑ y ∈ ptsIn X V, if x = y then 0 else u (x - y)|
      ≤ ∑ _x ∈ ptsIn X U, siteBound d R C := by
        refine Finset.sum_le_sum fun x hx => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine sum_abs_le hu hX _ (fun y hy => ((mem_ptsIn hX hV).1 hy).1) fun y hy hne => ?_
        exact hX ((mem_ptsIn hX hU).1 hx).1 ((mem_ptsIn hX hV).1 hy).1 hne
    _ = _ := by simp

lemma cellBound_nonneg {s : Pt d} (hs : ∀ k, 0 ≤ s k) : 0 ≤ cellBound s :=
  Finset.prod_nonneg fun k _ => by have := hs k; positivity

lemma siteBound_nonneg {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) : 0 ≤ siteBound d R C :=
  mul_nonneg hu.nonneg (cellBound_nonneg fun _ => by linarith [hu.one_le])

/-! ## The Boltzmann weight -/

open Classical in
/-- The Boltzmann weight, zero if the hard core condition is violated. -/
noncomputable def weight (u : Pt d → ℝ) (μ : ℝ) (X : Conf d) : ℝ :=
  if HC X then Real.exp (-(energy u X) + μ * X.pts.ncard) else 0

/-- The partition function in a region. -/
noncomputable def xi (u : Pt d → ℝ) (μ : ℝ) (V : Set (Pt d)) : ℝ := ∫ X, weight u μ X ∂(lam V)

lemma partitionFn_eq (u : Pt d → ℝ) (L μ : ℝ) : partitionFn u L μ = xi u μ (box d L) := by
  classical
  rw [partitionFn, xi, ← integral_indicator measurableSet_HC]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [weight, indicator_apply, mem_setOf_eq]

lemma weight_nonneg (u : Pt d → ℝ) (μ : ℝ) (X : Conf d) : 0 ≤ weight u μ X := by
  unfold weight; split_ifs <;> positivity

lemma ae_lam_subset {U : Set (Pt d)} (hUm : MeasurableSet U) (hU : volume U ≠ ∞) :
    ∀ᵐ X ∂(lam U), X.pts ⊆ U := by
  have h : lam U (hit Uᶜ) = 0 := by
    haveI := isFiniteMeasure_lam hU
    have h1 := measure_compl (measurableSet_hit hUm.compl).compl (measure_ne_top (lam U) (hit Uᶜ)ᶜ)
    rw [compl_compl] at h1
    rw [h1, lam_univ hU, lam_apply_void hU hUm.compl]
    simp
  have h2 : ∀ᵐ X ∂(lam U), X ∉ hit Uᶜ := by rw [ae_iff]; simpa using h
  filter_upwards [h2] with X hX x hx
  by_contra hxU
  exact hX ⟨x, hx, hxU⟩

/-- The weight as a function of the points in a bounded region. -/
noncomputable def weightIn (u : Pt d → ℝ) (μ : ℝ) (U : Set (Pt d)) (X : Conf d) : ℝ :=
  Real.exp (-((1 / 2) * cross u (core X) U (core X) U) + μ * (ptsIn (core X) U).card)

lemma measurable_cross {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → Conf d} {u : Pt d → ℝ} (hu : Measurable u)
    (hX : Measurable X) (hXc : ∀ w, HC (X w)) (hY : Measurable Y) (hYc : ∀ w, HC (Y w)) {U V : Set (Pt d)}
    (hU : Bdd U) (hUm : MeasurableSet U) (hV : Bdd V) (hVm : MeasurableSet V) :
    Measurable fun w => cross u (X w) U (Y w) V := by
  classical
  unfold cross
  refine measurable_sum_two hX hXc hY hYc hU hUm hV hVm (f := fun x y => if x = y then 0 else u (x - y)) ?_
  refine Measurable.ite ?_ measurable_const (hu.comp (measurable_fst.sub measurable_snd))
  exact measurableSet_eq_fun measurable_fst measurable_snd

lemma measurable_card {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Conf d} (hX : Measurable X)
    (hXc : ∀ w, HC (X w)) {U : Set (Pt d)} (hU : Bdd U) (hUm : MeasurableSet U) :
    Measurable fun w => ((ptsIn (X w) U).card : ℝ) := by
  have := measurable_sum_one hX hXc hU hUm (f := fun _ => 1) measurable_const
  simpa using this

lemma measurable_weightIn {u : Pt d → ℝ} (hu : Measurable u) (μ : ℝ) {U : Set (Pt d)} (hU : Bdd U)
    (hUm : MeasurableSet U) : Measurable (weightIn u μ U) := by
  unfold weightIn
  refine Real.measurable_exp.comp (Measurable.add ?_ ?_)
  · exact ((measurable_cross hu measurable_core HC_core measurable_core HC_core hU hUm hU hUm).const_mul _).neg
  · exact (measurable_card measurable_core HC_core hU hUm).const_mul _

lemma weight_eq_weightIn {u : Pt d → ℝ} {μ : ℝ} {U : Set (Pt d)} (hU : Bdd U) {X : Conf d} (hX : HC X)
    (hXU : X.pts ⊆ U) : weight u μ X = weightIn u μ U X := by
  rw [weight, if_pos hX, weightIn, core_eq hX, energy_eq_cross hX hU hXU, ncard_eq_card hXU]

open Classical in
lemma weight_ae_eq {u : Pt d → ℝ} {μ : ℝ} {U : Set (Pt d)} (hU : Bdd U) (hUm : MeasurableSet U) :
    weight u μ =ᵐ[lam U] fun X => if HC X then weightIn u μ U X else 0 := by
  filter_upwards [ae_lam_subset hUm hU.volume_ne_top] with X hX
  by_cases h : HC X
  · rw [if_pos h, weight_eq_weightIn hU h hX]
  · rw [if_neg h, weight, if_neg h]

lemma weightIn_le {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (μ : ℝ) {v s : Pt d} (hs : ∀ k, 0 ≤ s k)
    {U : Set (Pt d)} (hU : U ⊆ rect v s) (X : Conf d) :
    weightIn u μ U X ≤ Real.exp ((siteBound d R C + |μ|) * cellBound s) := by
  have hUb : Bdd U := ⟨v, s, hs, hU⟩
  have h1 := abs_cross_le hu (HC_core X) hUb hUb
  have h2 : ((ptsIn (core X) U).card : ℝ) ≤ cellBound s := by
    refine le_trans ?_ (card_ptsIn_rect (HC_core X) v s hs)
    exact_mod_cast Finset.card_le_card (ptsIn_mono (HC_core X) (bdd_rect v s hs) hU)
  have h3 := siteBound_nonneg hu
  have h4 := neg_abs_le (cross u (core X) U (core X) U)
  have h5 : (0:ℝ) ≤ (ptsIn (core X) U).card := by positivity
  refine Real.exp_le_exp.2 ?_
  have h6 : μ * (ptsIn (core X) U).card ≤ |μ| * cellBound s :=
    (mul_le_mul_of_nonneg_right (le_abs_self μ) h5).trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  have h7 : ((ptsIn (core X) U).card : ℝ) * siteBound d R C ≤ cellBound s * siteBound d R C :=
    mul_le_mul_of_nonneg_right h2 h3
  nlinarith [mul_nonneg h5 h3]

lemma integrable_weight {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (μ : ℝ) {U : Set (Pt d)} (hU : Bdd U)
    (hUm : MeasurableSet U) : Integrable (weight u μ) (lam U) := by
  classical
  haveI := isFiniteMeasure_lam hU.volume_ne_top
  refine Integrable.congr ?_ (weight_ae_eq hU hUm).symm
  obtain ⟨v, s, hs, hh⟩ := hU
  have hUb : Bdd U := ⟨v, s, hs, hh⟩
  refine Integrable.of_bound (Measurable.ite measurableSet_HC (measurable_weightIn hu.measurable μ hUb hUm)
    measurable_const).aestronglyMeasurable (Real.exp ((siteBound d R C + |μ|) * cellBound s)) ?_
  refine Eventually.of_forall fun X => ?_
  split_ifs
  · rw [Real.norm_of_nonneg (show 0 ≤ weightIn u μ U X from (Real.exp_pos _).le)]
    exact weightIn_le hu μ hs hh X
  · simp only [norm_zero]; positivity

/-! ## Subregions and separated regions -/

/-- The Lebesgue--Poisson measure in a smaller region is a restriction. -/
theorem lam_restrict {U V : Set (Pt d)} (hV : volume V ≠ ∞) (hUm : MeasurableSet U) (hVm : MeasurableSet V)
    (h : U ⊆ V) : (lam V).restrict (hit (V \ U))ᶜ = lam U := by
  have hU : volume U ≠ ∞ := measure_ne_top_of_subset h hV
  haveI := isFiniteMeasure_lam hV
  refine ext_of_void fun B hB => ?_
  rw [Measure.restrict_apply (measurableSet_hit hB).compl]
  have : (hit B)ᶜ ∩ (hit (V \ U))ᶜ = (hit (B ∪ V \ U) : Set (Conf d))ᶜ := by
    ext X; simp [hit, Set.inter_union_distrib_left, Set.union_nonempty, not_or]
  rw [this, lam_apply_void hV (hB.union (hVm.diff hUm)), lam_apply_void hU hB]
  congr 4
  ext x
  simp only [mem_diff, mem_union, not_or, not_and, not_not]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h3 h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h h1, h2, fun _ => h1⟩

theorem lam_union {U V : Set (Pt d)} (hU : volume U ≠ ∞) (hV : volume V ≠ ∞) (hUm : MeasurableSet U)
    (hVm : MeasurableSet V) (hd : Disjoint U V) :
    ((lam U).prod (lam V)).map (fun p => p.1.union p.2) = lam (U ∪ V) := by
  haveI := isFiniteMeasure_lam hU
  haveI := isFiniteMeasure_lam hV
  haveI : IsFiniteMeasure (((lam U).prod (lam V)).map (fun p : Conf d × Conf d => p.1.union p.2)) :=
    Measure.isFiniteMeasure_map _ _
  refine ext_of_void fun B hB => ?_
  have hUV : volume (U ∪ V) ≠ ∞ := measure_union_ne_top hU hV
  rw [Measure.map_apply measurable_union (measurableSet_hit hB).compl]
  have : (fun p : Conf d × Conf d => p.1.union p.2) ⁻¹' (hit B)ᶜ = (hit B)ᶜ ×ˢ (hit B)ᶜ := by
    ext p; simp [hit, Conf.union, Set.union_inter_distrib_right, Set.union_nonempty, not_or]
  rw [this, Measure.prod_prod, lam_apply_void hU hB, lam_apply_void hV hB, lam_apply_void hUV hB,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  have h1 : volume (U \ B) ≠ ∞ := measure_ne_top_of_subset diff_subset hU
  have h2 : volume (V \ B) ≠ ∞ := measure_ne_top_of_subset diff_subset hV
  rw [Set.union_diff_distrib, measure_union (hd.mono diff_subset diff_subset) (hVm.diff hB),
    ENNReal.toReal_add h1 h2]

theorem lam_shift {U : Set (Pt d)} (hU : volume U ≠ ∞) (hUm : MeasurableSet U) (v : Pt d) :
    (lam U).map (Conf.shift v) = lam ((fun x => x - v) ⁻¹' U) := by
  have hpre : volume ((fun x : Pt d => x - v) ⁻¹' U) = volume U := by
    simpa only [sub_eq_add_neg] using measure_preimage_add_right (volume : Measure (Pt d)) (-v) U
  have h := poi_shift hU hUm v
  rw [poi, poi, Measure.map_smul, hpre] at h
  swap
  · exact (measurable_shift v).aemeasurable
  have h0 : ENNReal.ofReal (Real.exp (-(volume U).toReal)) ≠ 0 := by simp [Real.exp_pos]
  ext s hs
  have h1 := congrArg (fun m => m s) h
  simp only [Measure.smul_apply, smul_eq_mul] at h1
  exact (ENNReal.mul_right_inj h0 ENNReal.ofReal_ne_top).1 h1

lemma xi_mono {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (μ : ℝ) {U V : Set (Pt d)} (hV : Bdd V)
    (hUm : MeasurableSet U) (hVm : MeasurableSet V) (h : U ⊆ V) : xi u μ U ≤ xi u μ V := by
  rw [xi, xi, ← lam_restrict hV.volume_ne_top hUm hVm h]
  exact setIntegral_le_integral (integrable_weight hu μ hV hVm)
    (Eventually.of_forall fun X => weight_nonneg u μ X)

lemma one_le_xi {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (μ : ℝ) {V : Set (Pt d)} (hV : Bdd V)
    (hVm : MeasurableSet V) : 1 ≤ xi u μ V := by
  refine le_trans ?_ (xi_mono hu μ hV MeasurableSet.empty hVm (empty_subset V))
  have h0 : ∀ᵐ X ∂(lam (∅ : Set (Pt d))), weight u μ X = 1 := by
    filter_upwards [ae_lam_subset MeasurableSet.empty (by simp)] with X hX
    have hX' : X.pts = ∅ := subset_empty_iff.1 hX
    have hc : HC X := by intro x hx; rw [hX'] at hx; exact absurd hx (notMem_empty x)
    rw [weight, if_pos hc, energy, pairSum, hX']
    simp
  rw [xi, integral_congr_ae h0]
  haveI := isFiniteMeasure_lam (d := d) (U := ∅) (by simp)
  simp [measureReal_def, lam_univ (d := d) (U := ∅) (by simp)]

/-- Regions at distance larger than the range. -/
def Separated (R : ℝ) (U V : Set (Pt d)) : Prop := ∀ x ∈ U, ∀ y ∈ V, R < ‖x - y‖

lemma Separated.disjoint {R : ℝ} (hR : 0 ≤ R) {U V : Set (Pt d)} (h : Separated R U V) : Disjoint U V := by
  rw [Set.disjoint_left]
  intro x hx hy
  have := h x hx x hy
  simp at this; linarith

lemma HC_union {R : ℝ} (hR : 1 ≤ R) {U V : Set (Pt d)} (h : Separated R U V) {X Y : Conf d} (hX : HC X)
    (hY : HC Y) (hXU : X.pts ⊆ U) (hYV : Y.pts ⊆ V) : HC (X.union Y) := by
  have key : ∀ x ∈ X.pts, ∀ y ∈ Y.pts, 1 ≤ eucl (x - y) := fun x hx y hy =>
    (hR.trans (h x (hXU hx) y (hYV hy)).le).trans (norm_le_eucl _)
  rintro x (hx | hx) y (hy | hy) hne
  · exact hX hx hy hne
  · exact key x hx y hy
  · rw [eucl_sub_comm]; exact key y hy x hx
  · exact hY hx hy hne

lemma ptsIn_union {X Y : Conf d} {U V : Set (Pt d)} (hX : HC X) (hY : HC Y) (hXY : HC (X.union Y))
    (hU : Bdd U) (hV : Bdd V) (hXU : X.pts ⊆ U) (hYV : Y.pts ⊆ V) :
    ptsIn (X.union Y) (U ∪ V) = ptsIn X U ∪ ptsIn Y V := by
  classical
  ext x
  rw [Finset.mem_union, mem_ptsIn hXY (hU.union hV), mem_ptsIn hX hU, mem_ptsIn hY hV]
  constructor
  · rintro ⟨h | h, _⟩
    · exact Or.inl ⟨h, hXU h⟩
    · exact Or.inr ⟨h, hYV h⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨Or.inl h1, Or.inl h2⟩
    · exact ⟨Or.inr h1, Or.inr h2⟩

lemma weight_union {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (μ : ℝ) {U V : Set (Pt d)} (hU : Bdd U)
    (hV : Bdd V) (h : Separated R U V) {X Y : Conf d} (hXU : X.pts ⊆ U) (hYV : Y.pts ⊆ V) :
    weight u μ X * weight u μ Y ≤ weight u μ (X.union Y) := by
  classical
  by_cases hX : HC X
  swap
  · rw [weight, if_neg hX, zero_mul]; exact weight_nonneg _ _ _
  by_cases hY : HC Y
  swap
  · rw [weight.eq_def u μ Y, if_neg hY, mul_zero]; exact weight_nonneg _ _ _
  have hXY := HC_union hu.one_le h hX hY hXU hYV
  have hsub : (X.union Y).pts ⊆ U ∪ V := union_subset_union hXU hYV
  have hd : Disjoint (ptsIn X U) (ptsIn Y V) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact Set.disjoint_left.1 (h.disjoint (by linarith [hu.one_le])) ((mem_ptsIn hX hU).1 hx).2
      ((mem_ptsIn hY hV).1 hy).2
  have hz1 : ∀ x ∈ ptsIn X U, ∀ y ∈ ptsIn Y V, u (x - y) = 0 := fun x hx y hy =>
    hu.range _ (h x ((mem_ptsIn hX hU).1 hx).2 y ((mem_ptsIn hY hV).1 hy).2)
  have hz2 : ∀ x ∈ ptsIn Y V, ∀ y ∈ ptsIn X U, u (x - y) = 0 := fun x hx y hy => by
    rw [← hu.even, neg_sub]; exact hz1 y hy x hx
  have hE : cross u (X.union Y) (U ∪ V) (X.union Y) (U ∪ V) = cross u X U X U + cross u Y V Y V := by
    rw [cross, ptsIn_union hX hY hXY hU hV hXU hYV, Finset.sum_union hd]
    congr 1
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.sum_union hd]
      convert add_zero _ using 2
      refine Finset.sum_eq_zero fun y hy => ?_
      split_ifs
      · rfl
      · exact hz1 x hx y hy
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.sum_union hd]
      convert zero_add _ using 2
      refine Finset.sum_eq_zero fun y hy => ?_
      split_ifs
      · rfl
      · exact hz2 x hx y hy
  rw [weight, if_pos hX, weight, if_pos hY, weight, if_pos hXY, ← Real.exp_add,
    energy_eq_cross hXY (hU.union hV) hsub, energy_eq_cross hX hU hXU, energy_eq_cross hY hV hYV, hE,
    ncard_eq_card hsub, ncard_eq_card hXU, ncard_eq_card hYV,
    ptsIn_union hX hY hXY hU hV hXU hYV, Finset.card_union_of_disjoint hd]
  refine le_of_eq (congrArg Real.exp ?_)
  push_cast; ring

/-- The partition function is supermultiplicative for separated regions. -/
theorem xi_mul_le {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (μ : ℝ) {U V : Set (Pt d)} (hU : Bdd U)
    (hV : Bdd V) (hUm : MeasurableSet U) (hVm : MeasurableSet V) (h : Separated R U V) :
    xi u μ U * xi u μ V ≤ xi u μ (U ∪ V) := by
  haveI := isFiniteMeasure_lam hU.volume_ne_top
  haveI := isFiniteMeasure_lam hV.volume_ne_top
  have hd := h.disjoint (by linarith [hu.one_le])
  have hi := integrable_weight hu μ (hU.union hV) (hUm.union hVm)
  rw [← lam_union hU.volume_ne_top hV.volume_ne_top hUm hVm hd] at hi
  rw [xi, xi, xi, ← integral_prod_mul, ← lam_union hU.volume_ne_top hV.volume_ne_top hUm hVm hd,
    integral_map measurable_union.aemeasurable hi.1]
  refine integral_mono_ae ?_ (hi.comp_measurable measurable_union) ?_
  · exact (integrable_weight hu μ hU hUm).mul_prod (integrable_weight hu μ hV hVm)
  · have h1 : ∀ᵐ p ∂((lam U).prod (lam V)), p.1.pts ⊆ U :=
      Measure.quasiMeasurePreserving_fst.ae (ae_lam_subset hUm hU.volume_ne_top)
    have h2 : ∀ᵐ p ∂((lam U).prod (lam V)), p.2.pts ⊆ V :=
      Measure.quasiMeasurePreserving_snd.ae (ae_lam_subset hVm hV.volume_ne_top)
    filter_upwards [h1, h2] with p p1 p2
    exact weight_union hu μ hU hV h p1 p2

end VdW
