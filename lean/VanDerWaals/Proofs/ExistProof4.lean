-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.ExistProof3

/-!
# Entropy and energy of independent copies in finitely many cells
-/

@[expose] public section

open MeasureTheory Set Filter Topology InformationTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VdW.Exist

variable {d : ℕ}

/-- Independent copies of the law of one cell. -/
noncomputable def copies (u : Pt d → ℝ) (μ L : ℝ) : Measure ((Fin d → ℤ) → Conf d) :=
  Measure.infinitePi fun _ => cellLaw u μ L

lemma lay_insert (s : ℝ) (b : Fin d → ℤ) (F : Set (Fin d → ℤ)) (Y : (Fin d → ℤ) → Conf d) :
    lay s (insert b F) Y = ((Y b).shift (corner s b)).union (lay s F Y) := by
  ext x
  simp only [lay, Conf.union, mem_setOf_eq, mem_union, mem_insert_iff]
  constructor
  · rintro ⟨b', rfl | hb, hx⟩
    · exact Or.inl hx
    · exact Or.inr ⟨b', hb, hx⟩
  · rintro (hx | ⟨b', hb, hx⟩)
    · exact ⟨b, Or.inl rfl, hx⟩
    · exact ⟨b', Or.inr hb, hx⟩

lemma cells_insert (s : ℝ) (b : Fin d → ℤ) (F : Set (Fin d → ℤ)) :
    cells s (insert b F) = cube (corner s b) s ∪ cells s F := by
  simp [cells, Set.biUnion_insert]

lemma cells_subset {s : ℝ} (hs : 0 < s) (F : Finset (Fin d → ℤ)) :
    Bdd (cells s (F : Set (Fin d → ℤ))) ∧ MeasurableSet (cells s (F : Set (Fin d → ℤ))) :=
  ⟨Bdd.biUnion F fun b _ => bdd_cube _ hs.le, Finset.measurableSet_biUnion F fun b _ => measurableSet_cube _ _⟩

lemma box_preimage_eq (v : Pt d) (l : ℝ) : (fun x : Pt d => x - v) ⁻¹' box d l = cube v l := by
  rw [box_eq_cube]
  have := cube_preimage (0 : Pt d) (-v) l
  simpa [sub_eq_add_neg] using this

/-- The large cube is the union of the cells. -/
lemma cells_latBox {s : ℝ} (hs : 0 < s) (n : ℕ) : cells s (latBox d n : Set (Fin d → ℤ)) = box d (n * s) := by
  refine Subset.antisymm (iUnion₂_subset fun b hb => cube_corner_subset hs le_rfl hb) ?_
  intro x hx
  refine mem_biUnion (x := fun k => ⌊x k / s⌋) ?_ fun k _ => ?_
  · refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun k => Finset.mem_Ico.2 ?_)
    have h := hx k (mem_univ k)
    refine ⟨Int.floor_nonneg.2 (div_nonneg h.1 hs.le), ?_⟩
    rw [Int.floor_lt, div_lt_iff₀ hs]
    push_cast; exact h.2
  · have h1 := Int.floor_le (x k / s)
    have h2 := Int.lt_floor_add_one (x k / s)
    rw [le_div_iff₀ hs] at h1
    rw [div_lt_iff₀ hs] at h2
    simp only [corner, mem_Ico]
    constructor <;> nlinarith

section Copies

variable {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (μ : ℝ) {L : ℝ} (hL : 0 < L)

include hu hL

lemma isProb_copies : IsProbabilityMeasure (copies u μ L) := by
  haveI := isProb_cellLaw (d := d) hu μ hL
  unfold copies; infer_instance

lemma copies_eval (b : Fin d → ℤ) : MeasurePreserving (fun Y : (Fin d → ℤ) → Conf d => Y b) (copies u μ L)
    (cellLaw u μ L) := by
  haveI := isProb_cellLaw (d := d) hu μ hL
  exact measurePreserving_eval_infinitePi (fun _ : Fin d → ℤ => cellLaw u μ L) b

lemma ae_good : ∀ᵐ Y ∂(copies u μ L), Good L Y := by
  unfold Good
  rw [ae_all_iff]
  intro b
  exact (copies_eval hu μ hL b).quasiMeasurePreserving.ae
    ((ae_cellLaw_HC hu μ hL).and (ae_cellLaw_subset (u := u) μ hL))

lemma indep_lay (s : ℝ) {b : Fin d → ℤ} {F : Finset (Fin d → ℤ)} (hb : b ∉ F) :
    IndepFun (fun Y : (Fin d → ℤ) → Conf d => (Y b).shift (corner s b)) (lay s (F : Set (Fin d → ℤ)))
      (copies u μ L) := by
  classical
  haveI := isProb_cellLaw (d := d) hu μ hL
  have h1 : iIndepFun (fun (b : Fin d → ℤ) (Y : (Fin d → ℤ) → Conf d) => Y b) (copies u μ L) :=
    iIndepFun_infinitePi (P := fun _ : Fin d → ℤ => cellLaw u μ L) (X := fun _ X => X) fun _ => measurable_id
  have h2 := h1.indepFun_finset {b} F (by simpa using hb) fun i => measurable_pi_apply i
  let f : (({b} : Finset (Fin d → ℤ)) → Conf d) → Conf d := fun z => (z ⟨b, by simp⟩).shift (corner s b)
  let g : (F → Conf d) → Conf d := fun z => ⟨{x | ∃ i : F, x ∈ ((z i).shift (corner s i)).pts}⟩
  have hf : Measurable f := (measurable_shift _).comp (measurable_pi_apply _)
  have hg : Measurable g := by
    refine measurable_conf fun B hB => ?_
    have : {z : F → Conf d | ((g z).pts ∩ B).Nonempty} = ⋃ i : F, (fun z => (z i).shift (corner s i)) ⁻¹' hit B := by
      ext z
      simp only [g, Set.Nonempty, mem_setOf_eq, mem_inter_iff, mem_iUnion, mem_preimage, hit]
      constructor
      · rintro ⟨x, ⟨i, hx⟩, hxB⟩; exact ⟨i, x, hx, hxB⟩
      · rintro ⟨i, x, hx, hxB⟩; exact ⟨x, ⟨i, hx⟩, hxB⟩
    rw [this]
    exact MeasurableSet.iUnion fun i => ((measurable_shift _).comp (measurable_pi_apply i)) (measurableSet_hit hB)
  have h3 := h2.comp hf hg
  have e2 : g ∘ (fun (Y : (Fin d → ℤ) → Conf d) (i : F) => Y i) = lay s (F : Set (Fin d → ℤ)) := by
    funext Y; ext x
    simp only [Function.comp, g, lay, mem_setOf_eq]
    constructor
    · rintro ⟨i, hx⟩; exact ⟨i, i.2, hx⟩
    · rintro ⟨i, hi, hx⟩; exact ⟨⟨i, hi⟩, hx⟩
  rw [e2] at h3
  exact h3

/-- The relative entropy of independent copies is at most the sum. -/
theorem klDiv_lay_le {s : ℝ} (hs : 0 < s) (F : Finset (Fin d → ℤ)) :
    klDiv ((copies u μ L).map (lay s (F : Set (Fin d → ℤ)))) (poi (cells s (F : Set (Fin d → ℤ))))
      ≤ F.card * klDiv (cellLaw u μ L) (poi (box d s)) := by
  classical
  haveI := isProb_cellLaw (d := d) hu μ hL
  haveI := isProb_copies (d := d) hu μ hL
  induction F using Finset.induction_on with
  | empty =>
    have hc : cells s ((∅ : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) = ∅ := by simp [cells]
    haveI := isProbabilityMeasure_poi (d := d) (U := ∅) (by simp)
    haveI := isProb_map (μ := copies u μ L) (measurable_lay (d := d) s ((∅ : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)))
    have e : (copies u μ L).map (lay s ((∅ : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))) = poi (∅ : Set (Pt d)) := by
      refine ext_of_void fun B hB => ?_
      rw [Measure.map_apply (measurable_lay _ _) (measurableSet_hit hB).compl,
        poi_apply_void (by simp) MeasurableSet.empty hB]
      have : lay (d := d) s ((∅ : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) ⁻¹' (hit B)ᶜ = univ := by
        ext X; simp [hit, lay]
      rw [this]; simp
    rw [hc, e, klDiv_self]; simp
  | insert b F hb ih =>
    obtain ⟨hB, hBm⟩ := cells_subset (d := d) hs F
    have hB1 : Bdd (cube (corner s b) s) := bdd_cube _ hs.le
    haveI := isProbabilityMeasure_poi hB.volume_ne_top
    haveI := isProbabilityMeasure_poi hB1.volume_ne_top
    haveI := isProbabilityMeasure_poi (bdd_box (d := d) hs.le).volume_ne_top
    have hm1 : Measurable fun Y : (Fin d → ℤ) → Conf d => (Y b).shift (corner s b) :=
      (measurable_shift _).comp (measurable_pi_apply b)
    have hm2 := measurable_lay (d := d) s (F : Set (Fin d → ℤ))
    haveI := isProb_map (μ := copies u μ L) hm1
    haveI := isProb_map (μ := copies u μ L) hm2
    have hd : Disjoint (cube (corner s b) s) (cells s (F : Set (Fin d → ℤ))) := by
      rw [cells, Set.disjoint_iUnion₂_right]
      intro b' hb'
      rw [Set.disjoint_left]
      intro x hx hy
      have := corner_gap hs (fun h : b = b' => hb (by rw [h]; exact hb')) hx hy
      simp at this
    have hind := (indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable).1
      (indep_lay hu μ hL s hb)
    have h1 := klDiv_map_le (μ := ((copies u μ L).map fun Y => (Y b).shift (corner s b)).prod
      ((copies u μ L).map (lay s (F : Set (Fin d → ℤ)))))
      (ν := (poi (cube (corner s b) s)).prod (poi (cells s (F : Set (Fin d → ℤ))))) (measurable_union (d := d))
    rw [klDiv_prod_prod, poi_union hB1.volume_ne_top hB.volume_ne_top (measurableSet_cube _ _) hBm hd, ← hind,
      Measure.map_map measurable_union (hm1.prodMk hm2)] at h1
    have e : (fun p : Conf d × Conf d => p.1.union p.2) ∘ (fun Y : (Fin d → ℤ) → Conf d =>
        ((Y b).shift (corner s b), lay s (F : Set (Fin d → ℤ)) Y)) = lay s ((insert b F : Finset (Fin d → ℤ)) : Set _) := by
      funext Y
      rw [Finset.coe_insert, lay_insert]; rfl
    rw [e] at h1
    have h2 : klDiv ((copies u μ L).map fun Y => (Y b).shift (corner s b)) (poi (cube (corner s b) s))
        ≤ klDiv (cellLaw u μ L) (poi (box d s)) := by
      have h3 := klDiv_map_le (μ := cellLaw u μ L) (ν := poi (box d s)) (measurable_shift (corner s b))
      rw [poi_shift (bdd_box hs.le).volume_ne_top (measurableSet_box s), box_preimage_eq,
        ← (copies_eval hu μ hL b).map_eq, Measure.map_map (measurable_shift _) (measurable_pi_apply b)] at h3
      exact h3.trans (by rw [(copies_eval hu μ hL b).map_eq])
    rw [Finset.coe_insert, cells_insert, ← Finset.coe_insert, Finset.card_insert_of_notMem hb]
    refine h1.trans ((add_le_add h2 ih).trans (le_of_eq ?_))
    push_cast; ring

omit hL in
lemma prod_weight_le (hL : 0 < L) (F : Finset (Fin d → ℤ)) {Y : (Fin d → ℤ) → Conf d} (hY : Good L Y) :
    ∏ b ∈ F, weight u μ (Y b) ≤ weight u μ (lay (L + R) (F : Set (Fin d → ℤ)) Y) := by
  classical
  have hR := hu.one_le
  have hs : 0 < L + R := by linarith
  induction F using Finset.induction_on with
  | empty =>
    have hX : (lay (L + R) ((∅ : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) Y).pts = ∅ := by ext x; simp [lay]
    have hc : HC (lay (L + R) ((∅ : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) Y) := by
      intro x hx; rw [hX] at hx; exact absurd hx (notMem_empty x)
    rw [Finset.prod_empty, weight, if_pos hc, energy, pairSum, hX]
    simp
  | insert b F hb ih =>
    rw [Finset.prod_insert hb, Finset.coe_insert, lay_insert]
    have hB : Bdd (⋃ b ∈ (F : Set (Fin d → ℤ)), cube (corner (L + R) b) L) := Bdd.biUnion F fun b _ => bdd_cube _ hL.le
    have hsep : Separated R (cube (corner (L + R) b) L) (⋃ b ∈ (F : Set (Fin d → ℤ)), cube (corner (L + R) b) L) := by
      intro x hx y hy
      simp only [mem_iUnion] at hy
      obtain ⟨b', hb', hy⟩ := hy
      have := corner_gap hs (fun h : b = b' => hb (by rw [h]; exact hb')) hx hy
      linarith
    refine le_trans ?_ (weight_union hu μ (bdd_cube _ hL.le) hB hsep (shift_subset_cube (hY b).2 _)
      (lay_subset (by linarith) _ hY))
    rw [weight_shift u μ (bdd_box hL.le) (hY b).2 _ (by rw [box_preimage_eq]; exact bdd_cube _ hL.le)]
    exact mul_le_mul_of_nonneg_left ih (weight_nonneg _ _ _)

omit hL in
/-- The exponents of the cells add up to at most the exponent of the union. -/
lemma sum_expo_le (hL : 0 < L) (F : Finset (Fin d → ℤ)) {Y : (Fin d → ℤ) → Conf d} (hY : Good L Y) :
    ∑ b ∈ F, expo u μ (box d L) (Y b)
      ≤ expo u μ (cells (L + R) (F : Set (Fin d → ℤ))) (lay (L + R) univ Y) := by
  have hR := hu.one_le
  have hs : 0 < L + R := by linarith
  obtain ⟨hB, hBm⟩ := cells_subset (d := d) hs F
  have h1 := prod_weight_le hu μ hL F hY
  have hc := HC_lay hR hL rfl (F : Set (Fin d → ℤ)) hY
  have hsub : (lay (L + R) (F : Set (Fin d → ℤ)) Y).pts ⊆ cells (L + R) (F : Set (Fin d → ℤ)) :=
    (lay_subset (by linarith) _ hY).trans (iUnion₂_mono fun b _ => cube_mono _ (by linarith))
  rw [weight_eq_exp μ hB hc hsub, Finset.prod_congr rfl fun b _ => weight_eq_exp (u := u) μ (bdd_box hL.le) (hY b).1 (hY b).2,
    ← Real.exp_sum, Real.exp_le_exp, ← restrict_lay hs (by linarith) _ hY,
    expo_restrict u μ (HC_lay hR hL rfl univ hY) Subset.rfl] at h1
  exact h1

omit hL in
/-- The random configuration made of independent copies in all cells. -/
theorem relEnt_lay (hL : 0 < L) (F : Finset (Fin d → ℤ)) :
    relEnt ((copies u μ L).map (lay (L + R) univ)) (cells (L + R) (F : Set (Fin d → ℤ))) ≠ ∞ ∧
    (relEnt ((copies u μ L).map (lay (L + R) univ)) (cells (L + R) (F : Set (Fin d → ℤ)))).toReal
      ≤ ∫ X, expo u μ (cells (L + R) (F : Set (Fin d → ℤ))) X ∂((copies u μ L).map (lay (L + R) univ))
        + F.card * ((L + R) ^ d - Real.log (xi u μ (box d L))) := by
  have hR := hu.one_le
  have hs : 0 < L + R := by linarith
  haveI := isProb_cellLaw (d := d) hu μ hL
  haveI := isProb_copies (d := d) hu μ hL
  obtain ⟨hB, hBm⟩ := cells_subset (d := d) hs F
  have hml := measurable_lay (d := d) (L + R) univ
  have e1 : ((copies u μ L).map (lay (L + R) univ)).map (fun X => X.restrict (cells (L + R) (F : Set (Fin d → ℤ))))
      = (copies u μ L).map (lay (L + R) (F : Set (Fin d → ℤ))) := by
    rw [Measure.map_map (measurable_restrict hBm) hml]
    refine Measure.map_congr ?_
    filter_upwards [ae_good hu μ hL] with Y hY
    exact restrict_lay hs (by linarith) _ hY
  obtain ⟨h1, h2⟩ := klDiv_cellLaw (d := d) hu μ hL (s := L + R) (by linarith)
  have h3 := klDiv_lay_le (d := d) hu μ hL hs F
  have htop : (F.card : ℝ≥0∞) * klDiv (cellLaw u μ L) (poi (box d (L + R))) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) h1
  rw [relEnt, e1]
  refine ⟨ne_top_of_le_ne_top htop h3, (ENNReal.toReal_mono htop h3).trans ?_⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, h2]
  have hbL : box d L ⊆ rect 0 (fun _ => L) := by rw [box_eq_cube]; exact Subset.rfl
  have hme := measurable_expo hu.measurable μ (bdd_box (d := d) hL.le) (measurableSet_box L)
  have hme2 := measurable_expo hu.measurable μ hB hBm
  have hi : ∀ b : Fin d → ℤ, Integrable (fun Y : (Fin d → ℤ) → Conf d => expo u μ (box d L) (Y b)) (copies u μ L) := fun b =>
    Integrable.of_bound (hme.comp (measurable_pi_apply b)).aestronglyMeasurable _
      (Eventually.of_forall fun Y => abs_expo_le hu μ (fun _ => hL.le) hbL (Y b))
  have h4 : (F.card : ℝ) * ∫ X, expo u μ (box d L) X ∂(cellLaw u μ L)
      = ∫ Y, ∑ b ∈ F, expo u μ (box d L) (Y b) ∂(copies u μ L) := by
    rw [integral_finsetSum _ fun b _ => hi b]
    have : ∀ b ∈ F, ∫ Y, expo u μ (box d L) (Y b) ∂(copies u μ L) = ∫ X, expo u μ (box d L) X ∂(cellLaw u μ L) := by
      intro b _
      rw [← (copies_eval hu μ hL b).map_eq, integral_map (measurable_pi_apply b).aemeasurable hme.aestronglyMeasurable]
    rw [Finset.sum_congr rfl this]; simp
  have h5 : ∫ Y, ∑ b ∈ F, expo u μ (box d L) (Y b) ∂(copies u μ L)
      ≤ ∫ X, expo u μ (cells (L + R) (F : Set (Fin d → ℤ))) X ∂((copies u μ L).map (lay (L + R) univ)) := by
    rw [integral_map hml.aemeasurable hme2.aestronglyMeasurable]
    obtain ⟨v, s, hs', hh⟩ := hB
    refine integral_mono_ae (integrable_finsetSum _ fun b _ => hi b)
      (Integrable.of_bound (hme2.comp hml).aestronglyMeasurable _
        (Eventually.of_forall fun Y => abs_expo_le hu μ hs' hh _)) ?_
    filter_upwards [ae_good hu μ hL] with Y hY
    exact sum_expo_le hu μ hL F hY
  have : (F.card : ℝ) * (∫ X, expo u μ (box d L) X ∂(cellLaw u μ L) - Real.log (xi u μ (box d L)) + (L + R) ^ d)
      = (F.card : ℝ) * ∫ X, expo u μ (box d L) X ∂(cellLaw u μ L)
        + F.card * ((L + R) ^ d - Real.log (xi u μ (box d L))) := by ring
  rw [this, h4]
  linarith

lemma ae_lay_HC : ∀ᵐ X ∂((copies u μ L).map (lay (L + R) univ)), HC X := by
  rw [ae_map_iff (measurable_lay _ _).aemeasurable measurableSet_HC]
  filter_upwards [ae_good hu μ hL] with Y hY
  exact HC_lay hu.one_le hL rfl univ hY

/-- The random configuration is periodic. -/
theorem lay_periodic (s : ℝ) (a : Fin d → ℤ) :
    ((copies u μ L).map (lay s univ)).map (Conf.shift (corner s a)) = (copies u μ L).map (lay s univ) := by
  haveI := isProb_cellLaw (d := d) hu μ hL
  have h1 : (copies u μ L).map (fun Y b => Y (b - a)) = copies u μ L :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Fin d → ℤ => cellLaw u μ L)
      (f := fun b : Fin d → ℤ => b - a) (sub_left_injective)
  have hm : Measurable fun (Y : (Fin d → ℤ) → Conf d) (b : Fin d → ℤ) => Y (b - a) :=
    measurable_pi_iff.2 fun b => measurable_pi_apply (b - a)
  conv_rhs => rw [← h1]
  rw [Measure.map_map (measurable_shift _) (measurable_lay _ _), Measure.map_map (measurable_lay _ _) hm]
  congr 1
  funext Y; ext x
  simp only [Function.comp, lay, Conf.shift, mem_setOf_eq, mem_univ, true_and]
  have e : ∀ b : Fin d → ℤ, corner s (b + a) = corner s a + corner s b := by
    intro b; funext k; simp only [corner, Pi.add_apply]; push_cast; ring
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b + a, ?_⟩
    rw [e, ← sub_sub, add_sub_cancel_right]; exact hb
  · rintro ⟨b, hb⟩
    refine ⟨b - a, ?_⟩
    have := e (b - a)
    rw [sub_add_cancel] at this
    rw [sub_sub, ← this]; exact hb

end Copies

end VdW.Exist
