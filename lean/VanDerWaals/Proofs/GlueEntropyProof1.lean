-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.Heart

/-!
# Gluing, part 1: independent pieces and the Gibbs variational inequality in a region
-/

@[expose] public section

open MeasureTheory Set Filter Topology InformationTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VdW.Shearer

variable {d : ℕ}

/-! ## Relative entropy of finite products -/

lemma klDiv_map_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (e : α ≃ᵐ β)
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le (μ := μ) (ν := ν) e.measurable) ?_
  have h := klDiv_map_le (μ := μ.map e) (ν := ν.map e) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable, Measure.map_map e.symm.measurable e.measurable,
    e.symm_comp_self, Measure.map_id, Measure.map_id] at h

/-- The relative entropy of a finite product of probability measures is the sum of the relative entropies. -/
theorem klDiv_pi {α : Type*} [MeasurableSpace α] (m : ℕ) : ∀ (μ ν : Fin m → Measure α)
    [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (ν j)],
    klDiv (Measure.pi μ) (Measure.pi ν) = ∑ j, klDiv (μ j) (ν j) := by
  induction m with
  | zero =>
    intro μ ν _ _
    rw [Finset.univ_eq_empty, Finset.sum_empty, Measure.pi_of_empty μ, Measure.pi_of_empty ν, klDiv_self]
  | succ m ih =>
    intro μ ν _ _
    have h1 := (measurePreserving_piFinSuccAbove μ 0).map_eq
    have h2 := (measurePreserving_piFinSuccAbove ν 0).map_eq
    rw [← klDiv_map_equiv (MeasurableEquiv.piFinSuccAbove (fun _ => α) 0), h1, h2, klDiv_prod_prod,
      ih, Fin.sum_univ_succ]
    rfl

/-! ## Gluing of independent configurations -/

/-- The union of the parts of the configurations `X j` in the regions `V j`. -/
def glue {m : ℕ} (V : Fin m → Set (Pt d)) (X : Fin m → Conf d) : Conf d := ⟨⋃ j, (X j).pts ∩ V j⟩

lemma measurable_glue {m : ℕ} {V : Fin m → Set (Pt d)} (hV : ∀ j, MeasurableSet (V j)) :
    Measurable (glue V) := by
  refine measurable_conf fun B hB => ?_
  have : {X : Fin m → Conf d | ((glue V X).pts ∩ B).Nonempty} = ⋃ j, (fun X => X j) ⁻¹' hit (V j ∩ B) := by
    ext X
    simp only [glue, hit, Set.Nonempty, mem_setOf_eq, mem_inter_iff, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨x, ⟨j, h1, h2⟩, h3⟩; exact ⟨j, x, h1, h2, h3⟩
    · rintro ⟨j, x, h1, h2, h3⟩; exact ⟨x, ⟨j, h1, h2⟩, h3⟩
  rw [this]
  exact MeasurableSet.iUnion fun j => measurable_pi_apply j (measurableSet_hit ((hV j).inter hB))

/-- Independent Poisson processes in disjoint regions form a Poisson process in the union. -/
theorem poi_glue {m : ℕ} {V : Fin m → Set (Pt d)} (hVm : ∀ j, MeasurableSet (V j)) (hV : ∀ j, volume (V j) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint V)) :
    (Measure.pi fun j => poi (V j)).map (glue V) = poi (⋃ j, V j) := by
  haveI := fun j => isProbabilityMeasure_poi (hV j)
  haveI : IsProbabilityMeasure ((Measure.pi fun j => poi (V j)).map (glue V)) :=
    isProb_map (measurable_glue hVm)
  have hU : volume (⋃ j, V j) ≠ ∞ :=
    ((measure_iUnion_fintype_le _ _).trans_lt (ENNReal.sum_lt_top.2 fun j _ => (hV j).lt_top)).ne
  refine ext_of_void fun B hB => ?_
  rw [Measure.map_apply (measurable_glue hVm) (measurableSet_hit hB).compl]
  have : glue V ⁻¹' (hit B)ᶜ = Set.univ.pi fun j => (hit (V j ∩ B))ᶜ := by
    ext X
    simp only [glue, hit, mem_preimage, mem_compl_iff, mem_setOf_eq, Set.not_nonempty_iff_eq_empty,
      Set.mem_pi, mem_univ, forall_true_left, iUnion_inter, iUnion_eq_empty, inter_assoc]
  rw [this, Measure.pi_pi, poi_apply_void hU (MeasurableSet.iUnion hVm) hB]
  have h1 : ∀ j, poi (V j) (hit (V j ∩ B))ᶜ = ENNReal.ofReal (Real.exp (-(volume (V j ∩ B)).toReal)) := by
    intro j
    rw [poi_apply_void (hV j) (hVm j) ((hVm j).inter hB), ← inter_assoc, inter_self]
  simp_rw [h1]
  rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => (Real.exp_pos _).le, ← Real.exp_sum, Finset.sum_neg_distrib,
    iUnion_inter, measure_iUnion (fun i j hij => (hd hij).mono inter_subset_left inter_subset_left)
      (fun j => (hVm j).inter hB), tsum_fintype, ENNReal.toReal_sum]
  exact fun j _ => measure_ne_top_of_subset inter_subset_left (hV j)

/-- The relative entropy of a glued configuration is at most the sum of the relative entropies of the parts. -/
theorem klDiv_glue_le {m : ℕ} {V : Fin m → Set (Pt d)} (hVm : ∀ j, MeasurableSet (V j))
    (hV : ∀ j, volume (V j) ≠ ∞) (hd : Pairwise (Function.onFun Disjoint V)) (ν : Fin m → Measure (Conf d))
    [∀ j, IsProbabilityMeasure (ν j)] :
    klDiv ((Measure.pi ν).map (glue V)) (poi (⋃ j, V j)) ≤ ∑ j, relEnt (ν j) (V j) := by
  haveI := fun j => isProbabilityMeasure_poi (hV j)
  haveI := fun j => isProb_map (μ := ν j) (measurable_restrict (hVm j))
  have h1 := klDiv_map_le (μ := Measure.pi fun j => (ν j).map fun X => X.restrict (V j))
    (ν := Measure.pi fun j => poi (V j)) (measurable_glue hVm)
  have hm : Measurable fun (X : Fin m → Conf d) j => (X j).restrict (V j) :=
    measurable_pi_iff.2 fun j => (measurable_restrict (hVm j)).comp (measurable_pi_apply j)
  rw [poi_glue hVm hV hd, klDiv_pi, ← Measure.pi_map_pi fun j => (measurable_restrict (hVm j)).aemeasurable,
    Measure.map_map (measurable_glue hVm) hm] at h1
  have h2 : (glue V ∘ fun (X : Fin m → Conf d) j => (X j).restrict (V j)) = glue V := by
    funext X; ext x; simp [glue, Conf.restrict]
  rw [h2] at h1
  exact h1

/-! ## The Gibbs variational inequality in a region -/

/-- The energy minus `μ` times the number of points of a configuration in `V`. -/
noncomputable def enIn (u : Pt d → ℝ) (μ : ℝ) (V : Set (Pt d)) (X : Conf d) : ℝ :=
  (1 / 2) * cross u (core X) V (core X) V - μ * (ptsIn (core X) V).card

lemma measurable_enIn {u : Pt d → ℝ} (hu : Measurable u) (μ : ℝ) {V : Set (Pt d)} (hV : Bdd V)
    (hVm : MeasurableSet V) : Measurable (enIn u μ V) :=
  ((measurable_cross hu measurable_core HC_core measurable_core HC_core hV hVm hV hVm).const_mul _).sub
    ((measurable_card measurable_core HC_core hV hVm).const_mul _)

lemma card_ptsIn_bdd {V : Set (Pt d)} (hV : Bdd V) : ∃ B : ℝ, 0 ≤ B ∧ ∀ X : Conf d, HC X → ((ptsIn X V).card : ℝ) ≤ B := by
  obtain ⟨v, s, hs, hh⟩ := hV
  refine ⟨cellBound s, cellBound_nonneg hs, fun X hX => le_trans ?_ (card_ptsIn_rect hX v s hs)⟩
  exact_mod_cast Finset.card_le_card (ptsIn_mono hX (bdd_rect v s hs) hh)

lemma enIn_bdd {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (μ : ℝ) {V : Set (Pt d)} (hV : Bdd V) :
    ∃ B : ℝ, ∀ X, |enIn u μ V X| ≤ B := by
  obtain ⟨B, hB0, hB⟩ := card_ptsIn_bdd hV
  refine ⟨B * siteBound d R C + |μ| * B, fun X => ?_⟩
  have h1 := abs_cross_le hu (HC_core X) hV hV
  have h2 := hB (core X) (HC_core X)
  have h3 := siteBound_nonneg hu
  have h4 : ((ptsIn (core X) V).card : ℝ) * siteBound d R C ≤ B * siteBound d R C := by gcongr
  have h5 : |μ * (ptsIn (core X) V).card| ≤ |μ| * B := by
    rw [abs_mul, Nat.abs_cast]; gcongr
  have h6 : |(1 / 2) * cross u (core X) V (core X) V| ≤ B * siteBound d R C := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    linarith [abs_nonneg (cross u (core X) V (core X) V)]
  exact (abs_sub _ _).trans (add_le_add h6 h5)

lemma integrable_enIn {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (μ : ℝ) {V : Set (Pt d)} (hV : Bdd V)
    (hVm : MeasurableSet V) (η : Measure (Conf d)) [IsFiniteMeasure η] : Integrable (enIn u μ V) η := by
  obtain ⟨B, hB⟩ := enIn_bdd hu μ hV
  exact Integrable.of_bound (measurable_enIn hu.measurable μ hV hVm).aestronglyMeasurable B
    (Eventually.of_forall hB)

/-- The Gibbs variational inequality for a random configuration in `V` with hard core. -/
theorem gibbs_region {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (μ : ℝ) {V : Set (Pt d)} (hV : Bdd V)
    (hVm : MeasurableSet V) {η : Measure (Conf d)} [IsProbabilityMeasure η] (hHC : ∀ᵐ X ∂η, HC X)
    (hfin : klDiv η (poi V) ≠ ∞) :
    (volume V).toReal - (klDiv η (poi V)).toReal ≤ Real.log (xi u μ V) + ∫ X, enIn u μ V X ∂η := by
  classical
  haveI := isProbabilityMeasure_poi hV.volume_ne_top
  haveI := isFiniteMeasure_lam hV.volume_ne_top
  have hexp : (fun X => Real.exp (-enIn u μ V X)) = weightIn u μ V := by
    funext X; rw [weightIn, enIn]; congr 1; ring
  have hint : Integrable (weightIn u μ V) (lam V) := by
    obtain ⟨B, hB⟩ := enIn_bdd hu μ hV
    refine Integrable.of_bound (measurable_weightIn hu.measurable μ hV hVm).aestronglyMeasurable (Real.exp B)
      (Eventually.of_forall fun X => ?_)
    rw [← hexp, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (by linarith [neg_abs_le (enIn u μ V X), hB X])
  have h1 := integral_le_klDiv_add_log (μ := η) (π := poi V) (g := fun X => -enIn u μ V X)
    measurableSet_HC (ae_iff.1 hHC) (measurable_enIn hu.measurable μ hV hVm).neg hfin
    (integrable_enIn hu μ hV hVm η).neg
    (by rw [hexp, poi]; exact (hint.smul_measure ENNReal.ofReal_ne_top).integrableOn)
  have hxi : 0 < xi u μ V := lt_of_lt_of_le one_pos (one_le_xi hu μ hV hVm)
  have h2 : ∫ X in {X : Conf d | HC X}, Real.exp (-enIn u μ V X) ∂(poi V)
      = Real.exp (-(volume V).toReal) * xi u μ V := by
    rw [hexp, poi, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      smul_eq_mul, xi, integral_congr_ae (weight_ae_eq hV hVm), ← integral_indicator measurableSet_HC]
    congr 1
  rw [h2, Real.log_mul (Real.exp_pos _).ne' hxi.ne', Real.log_exp, integral_neg] at h1
  linarith

end VdW.Shearer
