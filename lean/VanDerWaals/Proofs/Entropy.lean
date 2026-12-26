-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.Conf
public import VanDerWaals.Proofs.KL

/-!
# Entropy of a random configuration in a region

`relEnt ω U` is monotone and supermodular in `U`, it is additive for independent pieces, and it satisfies the
Gibbs variational inequality.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InformationTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VdW

variable {d : ℕ}

lemma restrict_restrict (X : Conf d) (U V : Set (Pt d)) :
    (X.restrict V).restrict U = X.restrict (V ∩ U) := by
  ext x; simp [Conf.restrict, and_assoc]

lemma isProb_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance

section

variable {ω : Measure (Conf d)} [IsProbabilityMeasure ω]

/-- The relative entropy increases with the region. -/
theorem relEnt_mono {U V : Set (Pt d)} (hUm : MeasurableSet U) (hVm : MeasurableSet V)
    (hV : volume V ≠ ∞) (h : U ⊆ V) : relEnt ω U ≤ relEnt ω V := by
  haveI := isProb_map (μ := ω) (measurable_restrict hVm)
  haveI := isProbabilityMeasure_poi hV
  have h1 := klDiv_map_le (μ := ω.map fun X => X.restrict V) (ν := poi V) (measurable_restrict hUm)
  rw [poi_restrict hV hUm hVm h, Measure.map_map (measurable_restrict hUm) (measurable_restrict hVm)] at h1
  have : (fun X : Conf d => X.restrict U) ∘ (fun X : Conf d => X.restrict V) = fun X => X.restrict U := by
    funext X; simp [restrict_restrict, Set.inter_eq_right.2 h]
  rwa [this] at h1

lemma ae_poi_subset {U : Set (Pt d)} (hUm : MeasurableSet U) (hU : volume U ≠ ∞) :
    ∀ᵐ X ∂(poi U), X.restrict U = X := by
  haveI := isProbabilityMeasure_poi hU
  have h1 : poi U (hit Uᶜ)ᶜ = 1 := by
    rw [poi_apply_void hU hUm hUm.compl]; simp
  have h2 : ∀ᵐ X ∂(poi U), X ∈ (hit Uᶜ)ᶜ :=
    (prob_compl_eq_zero_iff (measurableSet_hit hUm.compl).compl).2 h1
  filter_upwards [h2] with X hX
  ext x
  simp only [Conf.restrict, mem_inter_iff, and_iff_left_iff_imp]
  intro hx
  by_contra hxU
  exact hX ⟨x, hx, hxU⟩

/-- The pair of the configurations in two regions. -/
lemma measurable_pair {U V : Set (Pt d)} (hUm : MeasurableSet U) (hVm : MeasurableSet V) :
    Measurable fun X : Conf d => (X.restrict U, X.restrict V) :=
  (measurable_restrict hUm).prodMk (measurable_restrict hVm)

lemma poi_map_pair {U V : Set (Pt d)} (hUm : MeasurableSet U) (hVm : MeasurableSet V)
    (hU : volume U ≠ ∞) (hV : volume V ≠ ∞) (hd : Disjoint U V) :
    (poi (U ∪ V)).map (fun X => (X.restrict U, X.restrict V)) = (poi U).prod (poi V) := by
  haveI := isProbabilityMeasure_poi hU
  haveI := isProbabilityMeasure_poi hV
  rw [← poi_union hU hV hUm hVm hd, Measure.map_map (measurable_pair hUm hVm) measurable_union]
  conv_rhs => rw [← Measure.map_id (μ := (poi U).prod (poi V))]
  refine Measure.map_congr ?_
  have h1 : ∀ᵐ p ∂((poi U).prod (poi V)), p.1.restrict U = p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_poi_subset hUm hU)
  have h2 : ∀ᵐ p ∂((poi U).prod (poi V)), p.2.restrict V = p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_poi_subset hVm hV)
  filter_upwards [h1, h2] with p p1 p2
  have q1 : p.1.pts ⊆ U := by
    intro x hx; rw [← p1] at hx; exact hx.2
  have q2 : p.2.pts ⊆ V := by
    intro x hx; rw [← p2] at hx; exact hx.2
  have hUV : ∀ x, x ∈ U → x ∉ V := fun x h1 h2 => Set.disjoint_left.1 hd h1 h2
  refine Prod.ext ?_ ?_
  · ext x
    simp only [Function.comp, Conf.restrict, Conf.union, mem_inter_iff, mem_union, id]
    constructor
    · rintro ⟨h | h, hx⟩
      · exact h
      · exact absurd (q2 h) (hUV x hx)
    · intro h; exact ⟨Or.inl h, q1 h⟩
  · ext x
    simp only [Function.comp, Conf.restrict, Conf.union, mem_inter_iff, mem_union, id]
    constructor
    · rintro ⟨h | h, hx⟩
      · exact absurd hx (hUV x (q1 h))
      · exact h
    · intro h; exact ⟨Or.inr h, q2 h⟩

/-- The relative entropy in a union, by the pair of the configurations in the two parts. -/
theorem relEnt_union_eq {U V : Set (Pt d)} (hUm : MeasurableSet U) (hVm : MeasurableSet V)
    (hU : volume U ≠ ∞) (hV : volume V ≠ ∞) (hd : Disjoint U V) :
    relEnt ω (U ∪ V) = klDiv (ω.map fun X => (X.restrict U, X.restrict V)) ((poi U).prod (poi V)) := by
  haveI := isProbabilityMeasure_poi hU
  haveI := isProbabilityMeasure_poi hV
  have hUV : volume (U ∪ V) ≠ ∞ := measure_union_ne_top hU hV
  haveI := isProbabilityMeasure_poi hUV
  haveI := isProb_map (μ := ω) (measurable_restrict (hUm.union hVm))
  haveI := isProb_map (μ := ω) (measurable_pair hUm hVm)
  refine le_antisymm ?_ ?_
  · have h1 := klDiv_map_le (μ := ω.map fun X => (X.restrict U, X.restrict V))
      (ν := (poi U).prod (poi V)) (measurable_union (d := d))
    rw [poi_union hU hV hUm hVm hd, Measure.map_map measurable_union (measurable_pair hUm hVm)] at h1
    have : (fun p : Conf d × Conf d => p.1.union p.2) ∘ (fun X : Conf d => (X.restrict U, X.restrict V))
        = fun X => X.restrict (U ∪ V) := by
      funext X; ext x; simp [Conf.restrict, Conf.union, and_or_left]
    rwa [this] at h1
  · have h1 := klDiv_map_le (μ := ω.map fun X => X.restrict (U ∪ V)) (ν := poi (U ∪ V))
      (measurable_pair hUm hVm)
    rw [poi_map_pair hUm hVm hU hV hd,
      Measure.map_map (measurable_pair hUm hVm) (measurable_restrict (hUm.union hVm))] at h1
    have : (fun X : Conf d => (X.restrict U, X.restrict V)) ∘ (fun X : Conf d => X.restrict (U ∪ V))
        = fun X => (X.restrict U, X.restrict V) := by
      funext X
      simp [restrict_restrict]
    rwa [this] at h1

/-- Supermodularity for three disjoint regions. -/
theorem relEnt_supermodular {A B C : Set (Pt d)} (hAm : MeasurableSet A) (hBm : MeasurableSet B)
    (hCm : MeasurableSet C) (hA : volume A ≠ ∞) (hB : volume B ≠ ∞) (hC : volume C ≠ ∞)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    relEnt ω (A ∪ B) + relEnt ω (B ∪ C) ≤ relEnt ω (A ∪ B ∪ C) + relEnt ω B := by
  haveI := isProbabilityMeasure_poi hA
  haveI := isProbabilityMeasure_poi hB
  haveI := isProbabilityMeasure_poi hC
  have hABv : volume (A ∪ B) ≠ ∞ := measure_union_ne_top hA hB
  haveI := isProbabilityMeasure_poi hABv
  have hABC : Disjoint (A ∪ B) C := Disjoint.union_left hAC hBC
  haveI := isProb_map (μ := ω) (measurable_pair (hAm.union hBm) hCm)
  haveI := isProb_map (μ := ω) (measurable_pair hBm hCm)
  haveI := isProb_map (μ := ω) (measurable_restrict (hAm.union hBm))
  haveI := isProb_map (μ := ω) (measurable_restrict hBm)
  rw [relEnt_union_eq (hAm.union hBm) hCm hABv hC hABC, relEnt_union_eq hBm hCm hB hC hBC,
    klDiv_prod_right_eq_add (ν := poi (A ∪ B)), klDiv_prod_right_eq_add (ν := poi B)]
  have e1 : (ω.map fun X => (X.restrict (A ∪ B), X.restrict C)).map Prod.fst
      = ω.map fun X => X.restrict (A ∪ B) := by
    rw [Measure.map_map measurable_fst (measurable_pair (hAm.union hBm) hCm)]; rfl
  have e2 : (ω.map fun X => (X.restrict B, X.restrict C)).map Prod.fst = ω.map fun X => X.restrict B := by
    rw [Measure.map_map measurable_fst (measurable_pair hBm hCm)]; rfl
  rw [e1, e2]
  have hproj : Measurable fun p : Conf d × Conf d => (p.1.restrict B, p.2) :=
    ((measurable_restrict hBm).comp measurable_fst).prodMk measurable_snd
  have key : klDiv (ω.map fun X => (X.restrict B, X.restrict C)) ((ω.map fun X => X.restrict B).prod (poi C))
      ≤ klDiv (ω.map fun X => (X.restrict (A ∪ B), X.restrict C))
          ((ω.map fun X => X.restrict (A ∪ B)).prod (poi C)) := by
    have h1 := klDiv_map_le (μ := ω.map fun X => (X.restrict (A ∪ B), X.restrict C))
      (ν := (ω.map fun X => X.restrict (A ∪ B)).prod (poi C)) hproj
    have c1 : (fun p : Conf d × Conf d => (p.1.restrict B, p.2)) ∘
        (fun X : Conf d => (X.restrict (A ∪ B), X.restrict C)) = fun X => (X.restrict B, X.restrict C) := by
      funext X; simp [restrict_restrict]
    rw [Measure.map_map hproj (measurable_pair (hAm.union hBm) hCm), c1] at h1
    have c2 : ((ω.map fun X => X.restrict (A ∪ B)).prod (poi C)).map
        (fun p : Conf d × Conf d => (p.1.restrict B, p.2)) = (ω.map fun X => X.restrict B).prod (poi C) := by
      have := Measure.map_prod_map (ω.map fun X => X.restrict (A ∪ B)) (poi C)
        (measurable_restrict hBm) (measurable_id (α := Conf d))
      rw [Measure.map_id, Measure.map_map (measurable_restrict hBm) (measurable_restrict (hAm.union hBm))] at this
      have c3 : (fun X : Conf d => X.restrict B) ∘ (fun X : Conf d => X.restrict (A ∪ B))
          = fun X => X.restrict B := by
        funext X; simp [restrict_restrict]
      rw [c3] at this
      rw [this]; rfl
    rwa [c2] at h1
  have h5 := add_le_add (le_refl (relEnt ω (A ∪ B) + relEnt ω B)) key
  calc _ = relEnt ω (A ∪ B) + relEnt ω B + klDiv (ω.map fun X => (X.restrict B, X.restrict C))
        ((ω.map fun X => X.restrict B).prod (poi C)) := by rw [add_assoc]; rfl
    _ ≤ _ := h5
    _ = _ := by rw [add_right_comm]; rfl

/-- Superadditivity. -/
theorem relEnt_superadd {A C : Set (Pt d)} (hAm : MeasurableSet A) (hCm : MeasurableSet C)
    (hA : volume A ≠ ∞) (hC : volume C ≠ ∞) (hAC : Disjoint A C) :
    relEnt ω A + relEnt ω C ≤ relEnt ω (A ∪ C) := by
  have h := relEnt_supermodular (ω := ω) hAm MeasurableSet.empty hCm hA (by simp) hC
    (disjoint_empty A) hAC (empty_disjoint C)
  have h0 : relEnt ω (∅ : Set (Pt d)) = 0 := by
    have e : ω.map (fun X : Conf d => X.restrict ∅) = poi (∅ : Set (Pt d)) := by
      haveI := isProb_map (μ := ω) (measurable_restrict (d := d) MeasurableSet.empty)
      haveI := isProbabilityMeasure_poi (d := d) (U := ∅) (by simp)
      refine ext_of_void fun B hB => ?_
      rw [Measure.map_apply (measurable_restrict MeasurableSet.empty) (measurableSet_hit hB).compl,
        poi_apply_void (by simp) MeasurableSet.empty hB]
      have : (fun X : Conf d => X.restrict ∅) ⁻¹' (hit B)ᶜ = univ := by
        ext X; simp [hit, Conf.restrict]
      rw [this]; simp
    haveI := isProbabilityMeasure_poi (d := d) (U := ∅) (by simp)
    rw [relEnt, e, klDiv_self]
  simpa [h0] using h

/-- Translation of a random configuration. -/
theorem relEnt_shift {U : Set (Pt d)} (hUm : MeasurableSet U) (hU : volume U ≠ ∞) (v : Pt d) :
    relEnt (ω.map (Conf.shift v)) U = relEnt ω ((fun x => x + v) ⁻¹' U) := by
  have main : ∀ (ω : Measure (Conf d)) [IsProbabilityMeasure ω] {U : Set (Pt d)} (_ : MeasurableSet U)
      (_ : volume U ≠ ∞) (v : Pt d),
      relEnt (ω.map (Conf.shift v)) U ≤ relEnt ω ((fun x => x + v) ⁻¹' U) := by
    intro ω _ U hUm hU v
    have hUm' : MeasurableSet ((fun x : Pt d => x + v) ⁻¹' U) := measurable_id.add_const v hUm
    have hU' : volume ((fun x : Pt d => x + v) ⁻¹' U) ≠ ∞ := by rwa [measure_preimage_add_right]
    haveI := isProb_map (μ := ω) (measurable_restrict hUm')
    haveI := isProbabilityMeasure_poi hU'
    have h1 := klDiv_map_le (μ := ω.map fun X => X.restrict ((fun x : Pt d => x + v) ⁻¹' U))
      (ν := poi ((fun x : Pt d => x + v) ⁻¹' U)) (measurable_shift v)
    rw [poi_shift hU' hUm' v, Measure.map_map (measurable_shift v) (measurable_restrict hUm')] at h1
    have e1 : (fun x : Pt d => x - v) ⁻¹' ((fun x : Pt d => x + v) ⁻¹' U) = U := by ext x; simp
    have e2 : Conf.shift v ∘ (fun X : Conf d => X.restrict ((fun x : Pt d => x + v) ⁻¹' U))
        = (fun X : Conf d => X.restrict U) ∘ Conf.shift v := by
      funext X; ext x; simp [Conf.shift, Conf.restrict]
    rw [e1, e2, ← Measure.map_map (measurable_restrict hUm) (measurable_shift v)] at h1
    exact h1
  refine le_antisymm (main ω hUm hU v) ?_
  haveI := isProb_map (μ := ω) (measurable_shift v)
  have hUm' : MeasurableSet ((fun x : Pt d => x + v) ⁻¹' U) := measurable_id.add_const v hUm
  have hU' : volume ((fun x : Pt d => x + v) ⁻¹' U) ≠ ∞ := by rwa [measure_preimage_add_right]
  have h2 := main (ω.map (Conf.shift v)) hUm' hU' (-v)
  rw [Measure.map_map (measurable_shift (-v)) (measurable_shift v)] at h2
  have e3 : Conf.shift (-v) ∘ Conf.shift v = (id : Conf d → Conf d) := by
    funext X; ext x; simp [Conf.shift]
  have e4 : (fun x : Pt d => x + -v) ⁻¹' ((fun x : Pt d => x + v) ⁻¹' U) = U := by ext x; simp
  rwa [e3, Measure.map_id, e4] at h2

end

/-! ## Independent pieces -/

/-- The union of the parts of two independent random configurations in two regions. -/
noncomputable def glue2 (ω₁ : Measure (Conf d)) (U : Set (Pt d)) (ω₂ : Measure (Conf d)) (V : Set (Pt d)) :
    Measure (Conf d) :=
  (ω₁.prod ω₂).map fun p => (p.1.restrict U).union (p.2.restrict V)

lemma measurable_glue2 {U V : Set (Pt d)} (hUm : MeasurableSet U) (hVm : MeasurableSet V) :
    Measurable fun p : Conf d × Conf d => (p.1.restrict U).union (p.2.restrict V) :=
  measurable_union.comp (((measurable_restrict hUm).comp measurable_fst).prodMk
    ((measurable_restrict hVm).comp measurable_snd))

theorem relEnt_glue2_le {ω₁ ω₂ : Measure (Conf d)} [IsProbabilityMeasure ω₁] [IsProbabilityMeasure ω₂]
    {U V : Set (Pt d)} (hUm : MeasurableSet U) (hVm : MeasurableSet V) (hU : volume U ≠ ∞)
    (hV : volume V ≠ ∞) (hd : Disjoint U V) :
    relEnt (glue2 ω₁ U ω₂ V) (U ∪ V) ≤ relEnt ω₁ U + relEnt ω₂ V := by
  haveI := isProbabilityMeasure_poi hU
  haveI := isProbabilityMeasure_poi hV
  haveI := isProb_map (μ := ω₁) (measurable_restrict hUm)
  haveI := isProb_map (μ := ω₂) (measurable_restrict hVm)
  rw [relEnt, relEnt, relEnt, ← klDiv_prod_prod]
  have h1 := klDiv_map_le (μ := (ω₁.map fun X => X.restrict U).prod (ω₂.map fun X => X.restrict V))
    (ν := (poi U).prod (poi V)) (measurable_union (d := d))
  rw [poi_union hU hV hUm hVm hd, Measure.map_prod_map ω₁ ω₂ (measurable_restrict hUm)
    (measurable_restrict hVm), Measure.map_map measurable_union
      ((measurable_restrict hUm).prodMap (measurable_restrict hVm))] at h1
  rw [glue2, Measure.map_map (measurable_restrict (hUm.union hVm)) (measurable_glue2 hUm hVm)]
  have : (fun X : Conf d => X.restrict (U ∪ V)) ∘
      (fun p : Conf d × Conf d => (p.1.restrict U).union (p.2.restrict V))
      = (fun p : Conf d × Conf d => p.1.union p.2) ∘
        Prod.map (fun X : Conf d => X.restrict U) (fun X : Conf d => X.restrict V) := by
    funext p; ext x
    simp only [Function.comp, Conf.restrict, Conf.union, Prod.map, mem_inter_iff, mem_union]
    tauto
  rwa [this, Measure.map_prod_map ω₁ ω₂ (measurable_restrict hUm) (measurable_restrict hVm)]

end VdW
