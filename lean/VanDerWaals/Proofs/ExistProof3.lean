-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.ExistProof2

/-!
# The law of one cell and independent copies in the cells of a lattice
-/

@[expose] public section

open MeasureTheory Set Filter Topology InformationTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VdW.Exist

variable {d : ℕ}

/-! ## The Boltzmann weight, translated and for separated regions -/

lemma weight_shift (u : Pt d → ℝ) (μ : ℝ) {X : Conf d} {U : Set (Pt d)} (hU : Bdd U) (hX : X.pts ⊆ U) (v : Pt d)
    (hU' : Bdd ((fun x => x - v) ⁻¹' U)) : weight u μ (X.shift v) = weight u μ X := by
  by_cases h : HC X
  · have h1 : (X.shift v).pts ⊆ (fun x => x - v) ⁻¹' U := fun x hx => hX hx
    have e : (fun x : Pt d => x + v) ⁻¹' ((fun x => x - v) ⁻¹' U) = U := by ext x; simp
    rw [weight, if_pos ((HC_shift_iff v).2 h), weight, if_pos h, energy_eq_cross (h.shift v) hU' h1,
      energy_eq_cross h hU hX, cross_shift, ncard_eq_card h1, ncard_eq_card hX, ptsIn_shift, e, Finset.card_map]
  · rw [weight, if_neg (fun hh => h ((HC_shift_iff v).1 hh)), weight, if_neg h]

lemma weight_eq_exp {u : Pt d → ℝ} (μ : ℝ) {U : Set (Pt d)} (hU : Bdd U) {X : Conf d} (hX : HC X) (hXU : X.pts ⊆ U) :
    weight u μ X = Real.exp (expo u μ U X) := weight_eq_weightIn hU hX hXU

/-! ## The law of one cell -/

/-- The density of the law of one cell with respect to the Lebesgue--Poisson measure. -/
noncomputable def cellDens (u : Pt d → ℝ) (μ L : ℝ) : Conf d → ℝ≥0∞ :=
  {X : Conf d | HC X}.indicator fun X => ENNReal.ofReal (Real.exp (expo u μ (box d L) X) / xi u μ (box d L))

/-- The Gibbs measure in the cube with side `L` and empty surroundings. -/
noncomputable def cellLaw (u : Pt d → ℝ) (μ L : ℝ) : Measure (Conf d) :=
  (lam (box d L)).withDensity (cellDens u μ L)

section Cell

variable {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (μ : ℝ) {L : ℝ} (hL : 0 < L)

include hu hL

lemma xi_box_pos : 0 < xi u μ (box d L) :=
  lt_of_lt_of_le one_pos (one_le_xi hu μ (bdd_box hL.le) (measurableSet_box L))

lemma measurable_cellDens : Measurable (cellDens u μ L) := by
  refine Measurable.indicator ?_ measurableSet_HC
  exact ((Real.measurable_exp.comp (measurable_expo hu.measurable μ (bdd_box hL.le) (measurableSet_box L))).div_const _).ennreal_ofReal

lemma isProb_cellLaw : IsProbabilityMeasure (cellLaw u μ L) := by
  classical
  have hZ := xi_box_pos (d := d) hu μ hL
  constructor
  rw [cellLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h1 : cellDens u μ L =ᵐ[lam (box d L)] fun X => ENNReal.ofReal (weight u μ X / xi u μ (box d L)) := by
    filter_upwards [ae_lam_subset (measurableSet_box L) (bdd_box (d := d) hL.le).volume_ne_top] with X hX
    by_cases h : HC X
    · rw [cellDens, indicator_of_mem (show X ∈ {X : Conf d | HC X} from h), weight_eq_exp μ (bdd_box hL.le) h hX]
    · rw [cellDens, indicator_of_notMem (show X ∉ {X : Conf d | HC X} from h), weight, if_neg h]; simp
  rw [lintegral_congr_ae h1, ← ofReal_integral_eq_lintegral_ofReal
    ((integrable_weight hu μ (bdd_box hL.le) (measurableSet_box L)).div_const _)
    (Eventually.of_forall fun X => div_nonneg (weight_nonneg _ _ _) hZ.le), integral_div, ← xi, div_self hZ.ne',
    ENNReal.ofReal_one]

omit hu in
lemma ae_cellLaw_subset : ∀ᵐ X ∂(cellLaw u μ L), X.pts ⊆ box d L :=
  (withDensity_absolutelyContinuous _ _).ae_le
    (ae_lam_subset (measurableSet_box L) (bdd_box (d := d) hL.le).volume_ne_top)

lemma ae_cellLaw_HC : ∀ᵐ X ∂(cellLaw u μ L), HC X := by
  rw [cellLaw, ae_withDensity_iff (measurable_cellDens hu μ hL)]
  refine Eventually.of_forall fun X h => ?_
  by_contra hc
  exact h (indicator_of_notMem (show X ∉ {X : Conf d | HC X} from hc) _)

/-- The relative entropy of the law of one cell in the larger cube with side `s`. -/
theorem klDiv_cellLaw {s : ℝ} (hs : L ≤ s) :
    klDiv (cellLaw u μ L) (poi (box d s)) ≠ ∞ ∧ (klDiv (cellLaw u μ L) (poi (box d s))).toReal
      = ∫ X, expo u μ (box d L) X ∂(cellLaw u μ L) - Real.log (xi u μ (box d L)) + s ^ d := by
  have hZ := xi_box_pos (d := d) hu μ hL
  have hs0 : 0 < s := hL.trans_le hs
  have hsd : 0 < s ^ d := by positivity
  have hv := (bdd_box (d := d) hs0.le).volume_ne_top
  have hvol : (volume (box d s)).toReal = s ^ d := by
    rw [box_eq_cube, volume_cube _ hs0.le, ENNReal.toReal_ofReal hsd.le]
  have hsub : box d L ⊆ box d s := fun x hx k hk => ⟨(hx k hk).1, (hx k hk).2.trans_le hs⟩
  haveI := isProb_cellLaw (d := d) hu μ hL
  haveI := isProbabilityMeasure_poi hv
  set E : Set (Conf d) := (hit (box d s \ box d L))ᶜ with hE
  have hEm : MeasurableSet E := (measurableSet_hit ((measurableSet_box s).diff (measurableSet_box L))).compl
  set D : Conf d → ℝ≥0∞ := ENNReal.ofReal (Real.exp (s ^ d)) • E.indicator (cellDens u μ L) with hD
  have hDm : Measurable D := ((measurable_cellDens hu μ hL).indicator hEm).const_smul _
  have e1 : cellLaw u μ L = (poi (box d s)).withDensity D := by
    rw [hD, withDensity_smul _ ((measurable_cellDens hu μ hL).indicator hEm), withDensity_indicator hEm, poi,
      Measure.restrict_smul, lam_restrict hv (measurableSet_box L) (measurableSet_box s) hsub,
      withDensity_smul_measure, smul_smul, hvol, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_smul, cellLaw]
  have hac : cellLaw u μ L ≪ poi (box d s) := by rw [e1]; exact withDensity_absolutelyContinuous _ _
  have hllr : llr (cellLaw u μ L) (poi (box d s)) =ᵐ[cellLaw u μ L]
      fun X => expo u μ (box d L) X - Real.log (xi u μ (box d L)) + s ^ d := by
    have h1 : (cellLaw u μ L).rnDeriv (poi (box d s)) =ᵐ[poi (box d s)] D := by
      conv_lhs => rw [e1]
      exact Measure.rnDeriv_withDensity _ hDm
    filter_upwards [hac.ae_le h1, ae_cellLaw_subset (u := u) μ hL, ae_cellLaw_HC hu μ hL] with X p1 p2 p3
    have hXE : X ∈ E := by
      rintro ⟨x, hx, hx2⟩; exact hx2.2 (p2 hx)
    rw [llr, p1, hD, Pi.smul_apply, indicator_of_mem hXE, cellDens,
      indicator_of_mem (show X ∈ {X : Conf d | HC X} from p3), smul_eq_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.toReal_ofReal (by positivity),
      Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_div (Real.exp_pos _).ne' hZ.ne',
      Real.log_exp]
    ring
  have hi : Integrable (expo u μ (box d L)) (cellLaw u μ L) := by
    refine Integrable.of_bound (measurable_expo hu.measurable μ (bdd_box hL.le)
      (measurableSet_box L)).aestronglyMeasurable _ (Eventually.of_forall
        (abs_expo_le hu μ (v := 0) (s := fun _ => L) (fun _ => hL.le) ?_))
    rw [box_eq_cube]; exact Subset.rfl
  have hi3 : Integrable (fun X => expo u μ (box d L) X - Real.log (xi u μ (box d L))) (cellLaw u μ L) :=
    hi.sub (integrable_const _)
  have hi2 : Integrable (fun X => expo u μ (box d L) X - Real.log (xi u μ (box d L)) + s ^ d) (cellLaw u μ L) :=
    hi3.add (integrable_const _)
  refine ⟨klDiv_ne_top hac (hi2.congr hllr.symm), ?_⟩
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hllr,
    integral_add hi3 (integrable_const _), integral_sub hi (integrable_const _)]
  simp

end Cell

/-! ## Independent copies in the cells -/

/-- The union over `b` in `F` of the configurations `Y b`, translated to the cells of the lattice with step `s`. -/
def lay (s : ℝ) (F : Set (Fin d → ℤ)) (Y : (Fin d → ℤ) → Conf d) : Conf d :=
  ⟨{x | ∃ b ∈ F, x ∈ ((Y b).shift (corner s b)).pts}⟩

lemma measurable_lay (s : ℝ) (F : Set (Fin d → ℤ)) : Measurable (lay (d := d) s F) := by
  refine measurable_conf fun B hB => ?_
  have : {Y : (Fin d → ℤ) → Conf d | ((lay s F Y).pts ∩ B).Nonempty}
      = ⋃ b ∈ F, (fun Y => (Y b).shift (corner s b)) ⁻¹' hit B := by
    ext Y
    simp only [lay, Set.Nonempty, mem_setOf_eq, mem_inter_iff, mem_iUnion, mem_preimage, hit, exists_prop]
    constructor
    · rintro ⟨x, ⟨b, hb, hx⟩, hxB⟩; exact ⟨b, hb, x, hx, hxB⟩
    · rintro ⟨b, hb, x, hx, hxB⟩; exact ⟨x, ⟨b, hb, hx⟩, hxB⟩
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable F) fun b _ =>
    ((measurable_shift _).comp (measurable_pi_apply b)) (measurableSet_hit hB)

/-- All cells satisfy the hard core condition and have their points in the cube with side `L`. -/
def Good (L : ℝ) (Y : (Fin d → ℤ) → Conf d) : Prop := ∀ b, HC (Y b) ∧ (Y b).pts ⊆ box d L

lemma shift_subset_cube {X : Conf d} {L : ℝ} (hX : X.pts ⊆ box d L) (v : Pt d) : (X.shift v).pts ⊆ cube v L := by
  intro x hx
  have h : x - v ∈ box d L := hX hx
  have := cube_preimage (0 : Pt d) (-v) L
  rw [box_eq_cube] at h
  have h2 : x ∈ (fun x : Pt d => x + -v) ⁻¹' cube 0 L := by simpa [sub_eq_add_neg] using h
  rw [this] at h2
  simpa using h2

lemma HC_lay {R L s : ℝ} (hR : 1 ≤ R) (hL : 0 < L) (hs : s = L + R) (F : Set (Fin d → ℤ))
    {Y : (Fin d → ℤ) → Conf d} (hY : Good L Y) : HC (lay s F Y) := by
  rintro x ⟨b, _, hx⟩ y ⟨b', _, hy⟩ hne
  rcases eq_or_ne b b' with rfl | h
  · exact (hY b).1.shift _ hx hy hne
  · have h1 := corner_gap (show 0 < s by linarith) h (shift_subset_cube (hY b).2 _ hx) (shift_subset_cube (hY b').2 _ hy)
    exact (by linarith : (1:ℝ) ≤ ‖x - y‖).trans (norm_le_eucl _)

/-- The union of the cells with index in `F`. -/
def cells (s : ℝ) (F : Set (Fin d → ℤ)) : Set (Pt d) := ⋃ b ∈ F, cube (corner s b) s

lemma lay_subset {L s : ℝ} (hLs : L ≤ s) (F : Set (Fin d → ℤ)) {Y : (Fin d → ℤ) → Conf d} (hY : Good L Y) :
    (lay s F Y).pts ⊆ ⋃ b ∈ F, cube (corner s b) L := by
  rintro x ⟨b, hb, hx⟩
  exact mem_biUnion hb (shift_subset_cube (hY b).2 _ hx)

lemma cube_mono (v : Pt d) {l l' : ℝ} (h : l ≤ l') : cube v l ⊆ cube v l' := fun x hx k hk =>
  ⟨(hx k hk).1, (hx k hk).2.trans_le (by simpa using h)⟩

lemma restrict_lay {L s : ℝ} (hs : 0 < s) (hLs : L ≤ s) (F : Set (Fin d → ℤ)) {Y : (Fin d → ℤ) → Conf d}
    (hY : Good L Y) : (lay s univ Y).restrict (cells s F) = lay s F Y := by
  ext x
  simp only [Conf.restrict, cells, mem_inter_iff, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨⟨b, -, hx⟩, b', hb', hx'⟩
    have h1 := cube_mono (corner s b) hLs (shift_subset_cube (hY b).2 _ hx)
    have : b = b' := by
      by_contra hne
      have := corner_gap hs hne h1 hx'
      simp at this
    exact ⟨b, this ▸ hb', hx⟩
  · rintro ⟨b, hb, hx⟩
    exact ⟨⟨b, mem_univ b, hx⟩, b, hb, cube_mono (corner s b) hLs (shift_subset_cube (hY b).2 _ hx)⟩

end VdW.Exist
