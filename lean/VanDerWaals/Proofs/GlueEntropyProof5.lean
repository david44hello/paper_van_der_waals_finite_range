-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.GlueEntropyProof4

/-!
# Gluing, part 5: the variational inequality for a given function of owners
-/

@[expose] public section

open MeasureTheory Set Filter Topology InformationTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VdW.Shearer

variable {d m : ℕ} {φ J : Pt d → ℝ} {r Cφ B γ l μ : ℝ} {K : ℕ} {o : Site d → Option (Fin m)}

/-! ## The regions -/

/-- The union of the blocks of the copy `j`. -/
def full (l : ℝ) (K : ℕ) (o : Site d → Option (Fin m)) (j : Fin m) : Set (Pt d) :=
  {x | ∃ b ∈ latBox d K, o b = some j ∧ x ∈ blk l b}

lemma full_eq (l : ℝ) (K : ℕ) (o : Site d → Option (Fin m)) (j : Fin m) :
    full l K o j = ⋃ b ∈ (latBox d K).filter (fun b => o b = some j), blk l b := by
  ext x; simp [full, and_assoc]

lemma piece_eq (l r : ℝ) (K : ℕ) (o : Site d → Option (Fin m)) (j : Fin m) :
    piece l r K o j = ⋃ b ∈ (latBox d K).filter (fun b => o b = some j), kb l r K o b := by
  ext x; simp [piece, and_assoc]

lemma measurableSet_full (j : Fin m) : MeasurableSet (full l K o j) := by
  rw [full_eq]; exact Finset.measurableSet_biUnion _ fun _ _ => measurableSet_blk _ _

lemma measurableSet_piece (j : Fin m) : MeasurableSet (piece l r K o j) := by
  rw [piece_eq]; exact Finset.measurableSet_biUnion _ fun _ _ => measurableSet_kb _

lemma bdd_full (hl : 0 < l) (j : Fin m) : Bdd (full l K o j) := by
  rw [full_eq]; exact Bdd.biUnion _ fun b _ => bdd_blk hl.le b

lemma piece_subset_full (hr : 0 ≤ r) (j : Fin m) : piece l r K o j ⊆ full l K o j := by
  rintro x ⟨b, hb, hj, hx⟩; exact ⟨b, hb, hj, kb_subset hr b hx⟩

lemma piece_disjoint (hl : 0 < l) (hr : 0 ≤ r) :
    Pairwise (Function.onFun Disjoint (piece l r K o)) := by
  intro j j' hne
  rw [Function.onFun, Set.disjoint_left]
  rintro x ⟨b, _, hj, hx⟩ ⟨b', _, hj', hx'⟩
  have : b = b' := by
    by_contra h
    exact Set.disjoint_left.1 (blk_disjoint hl h) (kb_subset hr b hx) (kb_subset hr b' hx')
  subst this
  exact hne (by rw [hj] at hj'; simpa using hj')

open Classical in
lemma volume_full_le (hl : 0 < l) (hr : 0 ≤ r) (j : Fin m) :
    volume.real (full l K o j) ≤ volume.real (piece l r K o j) +
      ∑ b ∈ latBox d K, if o b = some j then (if CutB K o b then d * r * l ^ (d - 1) else 0) else 0 := by
  set F := (latBox d K).filter (fun b => o b = some j) with hF
  have hB : Bdd (⋃ b ∈ F, blk l b \ kb l r K o b) := Bdd.biUnion _ fun b _ => (bdd_blk hl.le b).mono diff_subset
  have h1 : full l K o j ⊆ piece l r K o j ∪ ⋃ b ∈ F, blk l b \ kb l r K o b := by
    rintro x ⟨b, hb, hj, hx⟩
    by_cases h : x ∈ kb l r K o b
    · exact Or.inl ⟨b, hb, hj, h⟩
    · exact Or.inr (mem_iUnion₂.2 ⟨b, Finset.mem_filter.2 ⟨hb, hj⟩, hx, h⟩)
  have hP : Bdd (piece l r K o j) := (bdd_full hl j).mono (piece_subset_full hr j)
  calc volume.real (full l K o j) ≤ volume.real (piece l r K o j ∪ ⋃ b ∈ F, blk l b \ kb l r K o b) :=
        measureReal_mono h1 (hP.union hB).volume_ne_top
    _ ≤ volume.real (piece l r K o j) + volume.real (⋃ b ∈ F, blk l b \ kb l r K o b) := measureReal_union_le _ _
    _ ≤ volume.real (piece l r K o j) + ∑ b ∈ F, volume.real (blk l b \ kb l r K o b) := by
        gcongr; exact measureReal_biUnion_finset_le _ _
    _ ≤ volume.real (piece l r K o j) + ∑ b ∈ F, if CutB K o b then d * r * l ^ (d - 1) else 0 := by
        gcongr with b _; exact volume_blk_diff_kb hl.le hr b
    _ = _ := by rw [hF, Finset.sum_filter]

open Classical in
/-- The entropy that is lost by the cut. -/
lemma sum_entR_full_le (hl : 0 < l) (hr : 0 ≤ r) (ν : Fin m → Measure (Conf d)) [∀ j, IsProbabilityMeasure (ν j)]
    (hfin : ∀ j, relEnt (ν j) (full l K o j) ≠ ∞) :
    ∑ j, entR (ν j) (full l K o j) ≤ ∑ j, entR (ν j) (piece l r K o j) +
      ∑ b ∈ latBox d K, if CutB K o b then d * r * l ^ (d - 1) else 0 := by
  have h1 : ∀ j, entR (ν j) (full l K o j) ≤ entR (ν j) (piece l r K o j) +
      ∑ b ∈ latBox d K, if o b = some j then (if CutB K o b then d * r * l ^ (d - 1) else 0) else 0 := by
    intro j
    have h2 := ENNReal.toReal_mono (hfin j) (relEnt_mono (ω := ν j) (measurableSet_piece (r := r) j)
      (measurableSet_full j) (bdd_full hl j).volume_ne_top (piece_subset_full hr j))
    have h3 := volume_full_le (K := K) (o := o) hl hr j
    simp only [measureReal_def] at h3
    simp only [entR]
    linarith
  refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  gcongr with b _
  have h0 : 0 ≤ (if CutB K o b then d * r * l ^ (d - 1) else 0) := by split_ifs <;> positivity
  rcases h : o b with _ | j
  · simpa using h0
  · simp

/-! ## The bound for the glued configuration as a function of the copies -/

open Classical in
/-- The right side of the variational inequality for a given function of owners. -/
noncomputable def Fo (φ J : Pt d → ℝ) (γ μ l : ℝ) (K : ℕ) (C : ℝ) (o : Site d → Option (Fin m)) (X : Fin m → Conf d) : ℝ :=
  (1 / 2) * ∑ b ∈ latBox d K, ∑ b' ∈ latBox d K, gE φ J γ l o X b b' - μ * ∑ b ∈ latBox d K, gN l o X b
    + C * l ^ (d - 1) * ∑ b ∈ latBox d K, if CutB K o b then 1 else 0

lemma measurable_eb {u : Pt d → ℝ} (hu : Measurable u) (hl : 0 ≤ l) (j j' : Fin m) (b b' : Site d) :
    Measurable fun X : Fin m → Conf d => eb u l (X j) (X j') b b' :=
  measurable_cross hu (measurable_core.comp (measurable_pi_apply j)) (fun _ => HC_core _)
    (measurable_core.comp (measurable_pi_apply j')) (fun _ => HC_core _) (bdd_blk hl b) (measurableSet_blk _ _)
    (bdd_blk hl b') (measurableSet_blk _ _)

lemma measurable_Fo (hφ : IsShortForce φ r) (hJ : IsLongForce J) (hl : 0 ≤ l) (C : ℝ) :
    Measurable (Fo φ J γ μ l K C o) := by
  classical
  have hk : Measurable (kac J γ) := (hJ.measurable.comp (measurable_const_smul γ)).const_mul _
  have hp : Measurable (pot φ J γ) := hφ.measurable.sub hk
  refine (Measurable.sub (Measurable.const_mul ?_ _) (Measurable.const_mul ?_ _)).add_const _
  · refine Finset.measurable_sum _ fun b _ => Finset.measurable_sum _ fun b' _ => ?_
    refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun j' _ => ?_
    split_ifs
    · exact measurable_eb hp hl _ _ _ _
    · exact (measurable_eb hk hl _ _ _ _).neg
    · exact measurable_const
  · refine Finset.measurable_sum _ fun b _ => Finset.measurable_sum _ fun j _ => ?_
    split_ifs
    · exact measurable_card (measurable_core.comp (measurable_pi_apply j)) (fun _ => HC_core _) (bdd_blk hl b)
        (measurableSet_blk _ _)
    · exact measurable_const

lemma Fo_bdd (hφ : IsShortForce φ r) (hC : 0 ≤ Cφ) (hCφ : ∀ x, 1 ≤ eucl x → |φ x| ≤ Cφ)
    (hJ : IsLongForce J) (hB : ∀ x, J x ≤ B) (hγ : 0 < γ) (hl : 1 ≤ l) (hlγ : l * γ ≤ 1) (C : ℝ) :
    ∃ D : ℝ, ∀ X, |Fo φ J γ μ l K C o X| ≤ D := by
  classical
  set N : ℝ := (latBox d K).card * ((d + 3) ^ d * l ^ d) with hN
  set c := C * l ^ (d - 1) * ∑ b ∈ latBox d K, (if CutB K o b then (1:ℝ) else 0) with hc
  refine ⟨N * cSite d r Cφ B + |μ| * N + |c|, fun X => ?_⟩
  have hl0 : 0 < l := by linarith
  have hcS : 0 ≤ cSite d r Cφ B := by
    have := siteBound_nonneg (tame_phi hφ hC hCφ)
    have hB0 : 0 ≤ B := (hJ.nonneg 0).trans (hB 0)
    unfold cSite; positivity
  have h1 : ((ptsB K (blk l) o X).card : ℝ) ≤ N := by
    rw [ptsB, Finset.card_sigma, Nat.cast_sum, hN, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun b _ => ?_
    rcases h : o b with _ | j'
    · rw [pb_none h, Finset.card_empty, Nat.cast_zero]; positivity
    · rw [pb_some h]; exact card_blk_le (HC_core _) b hl
  have h2 : |∑ b ∈ latBox d K, ∑ b' ∈ latBox d K, gE φ J γ l o X b b'| ≤ N * cSite d r Cφ B := by
    rw [sum_gE_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (cSite d r Cφ B) fun p hp =>
      (Finset.abs_sum_le_sum_abs _ _).trans (sum_wb_le hφ hC hCφ hJ hB hγ hl hlγ X hp)).trans ?_
    rw [nsmul_eq_mul]; gcongr
  have h3 : |μ * ∑ b ∈ latBox d K, gN l o X b| ≤ |μ| * N := by
    rw [sum_gN_eq, abs_mul, Nat.abs_cast]; gcongr
  have h4 : |(1 / 2) * ∑ b ∈ latBox d K, ∑ b' ∈ latBox d K, gE φ J γ l o X b b'| ≤ N * cSite d r Cφ B := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    linarith [abs_nonneg (∑ b ∈ latBox d K, ∑ b' ∈ latBox d K, gE φ J γ l o X b b')]
  rw [Fo, ← hc]
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h4 h3)) le_rfl)

lemma integrable_Fo (hφ : IsShortForce φ r) (hC : 0 ≤ Cφ) (hCφ : ∀ x, 1 ≤ eucl x → |φ x| ≤ Cφ)
    (hJ : IsLongForce J) (hB : ∀ x, J x ≤ B) (hγ : 0 < γ) (hl : 1 ≤ l) (hlγ : l * γ ≤ 1) (C : ℝ)
    (P : Measure (Fin m → Conf d)) [IsFiniteMeasure P] : Integrable (Fo φ J γ μ l K C o) P := by
  obtain ⟨D, hD⟩ := Fo_bdd (μ := μ) (K := K) (o := o) hφ hC hCφ hJ hB hγ hl hlγ C
  exact Integrable.of_bound (measurable_Fo hφ hJ (by linarith) C).aestronglyMeasurable D (Eventually.of_forall hD)

/-- The variational inequality for the glued configuration, for a given function of owners and independent copies. -/
theorem glue_region (hφ : IsShortForce φ r) (hC : 0 ≤ Cφ) (hCφ : ∀ x, 1 ≤ eucl x → |φ x| ≤ Cφ)
    (hJ : IsLongForce J) (hB : ∀ x, J x ≤ B) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hl : 1 ≤ l) (hrl : r ≤ l)
    (hlγ : l * γ ≤ 1) {C : ℝ} (hCC : (cSite d r Cφ B + |μ|) * cStrip d r + d * r ≤ C)
    (ν : Fin m → Measure (Conf d)) [∀ j, IsProbabilityMeasure (ν j)] (hHC : ∀ j, ∀ᵐ X ∂(ν j), HC X)
    (hfin : ∀ j, relEnt (ν j) (full l K o j) ≠ ∞) :
    ∑ j, entR (ν j) (full l K o j) ≤ Real.log (xi (pot φ J γ) μ (box d (K * l))) +
      ∫ X, Fo φ J γ μ l K C o X ∂(Measure.pi ν) := by
  classical
  have hr := hφ.one_le
  have hl0 : 0 < l := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hu := tame_pot hφ hC hCφ hJ hB hγ hγ1
  set V := ⋃ j, piece l r K o j with hV
  have hVm : MeasurableSet V := MeasurableSet.iUnion fun j => measurableSet_piece j
  have hVb : Bdd V := bdd_pieces hl0 hr0
  have hPm : ∀ j, MeasurableSet (piece l r K o j) := fun j => measurableSet_piece j
  have hPv : ∀ j, volume (piece l r K o j) ≠ ∞ := fun j =>
    ((bdd_full hl0 j).mono (piece_subset_full hr0 j)).volume_ne_top
  have hd := piece_disjoint (K := K) (o := o) hl0 hr0
  have hgm := measurable_glue hPm
  haveI := isProb_map (μ := Measure.pi ν) hgm
  have hfin' : ∀ j, relEnt (ν j) (piece l r K o j) ≠ ∞ := fun j =>
    ne_top_of_le_ne_top (hfin j) (relEnt_mono (hPm j) (measurableSet_full j) (bdd_full hl0 j).volume_ne_top
      (piece_subset_full hr0 j))
  have hsum : ∑ j, relEnt (ν j) (piece l r K o j) ≠ ∞ := ENNReal.sum_ne_top.2 fun j _ => hfin' j
  have hkl := klDiv_glue_le hPm hPv hd ν
  have hkl' : (klDiv ((Measure.pi ν).map (glue (piece l r K o))) (poi V)).toReal
      ≤ ∑ j, (relEnt (ν j) (piece l r K o j)).toReal := by
    rw [← ENNReal.toReal_sum fun j _ => hfin' j]
    exact ENNReal.toReal_mono hsum hkl
  -- the hard core condition for the copies
  have hX : ∀ᵐ X ∂(Measure.pi ν), ∀ j, HC (X j) :=
    ae_all_iff.2 fun j => (Measure.quasiMeasurePreserving_eval ν j).ae (hHC j)
  have hY : ∀ᵐ Y ∂((Measure.pi ν).map (glue (piece l r K o))), HC Y := by
    rw [ae_map_iff hgm.aemeasurable measurableSet_HC]
    filter_upwards [hX] with X h using HC_glue hr hrl h
  have h1 := gibbs_region hu μ hVb hVm hY (ne_top_of_le_ne_top hsum hkl)
  rw [integral_map hgm.aemeasurable (measurable_enIn hu.measurable μ hVb hVm).aestronglyMeasurable] at h1
  -- the volume
  have h2 : (volume V).toReal = ∑ j, (volume (piece l r K o j)).toReal := by
    rw [hV, measure_iUnion hd hPm, tsum_fintype, ENNReal.toReal_sum fun j _ => hPv j]
  -- the partition function
  have h3 : Real.log (xi (pot φ J γ) μ V) ≤ Real.log (xi (pot φ J γ) μ (box d (K * l))) := by
    refine Real.log_le_log (lt_of_lt_of_le one_pos (one_le_xi hu μ hVb hVm)) ?_
    exact xi_mono hu μ (bdd_box (by positivity)) hVm (measurableSet_box _)
      (iUnion_subset fun j => piece_subset hl0 hr0 j)
  -- the energy
  set cc := ∑ b ∈ latBox d K, (if CutB K o b then (1:ℝ) else 0) with hcc
  have hcc0 : 0 ≤ cc := Finset.sum_nonneg fun b _ => by split_ifs <;> norm_num
  have hs : ∀ a : ℝ, (∑ b ∈ latBox d K, if CutB K o b then a else 0) = a * cc := by
    intro a
    rw [hcc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
  have h4 : ∫ X, enIn (pot φ J γ) μ V (glue (piece l r K o) X) ∂(Measure.pi ν) ≤
      ∫ X, (Fo φ J γ μ l K C o X - d * r * l ^ (d - 1) * cc) ∂(Measure.pi ν) := by
    refine integral_mono_ae ((integrable_enIn hu μ hVb hVm _).comp_measurable hgm)
      ((integrable_Fo hφ hC hCφ hJ hB hγ hl hlγ C _).sub (integrable_const _)) ?_
    filter_upwards [hX] with X h
    have e : (fun j => core (X j)) = X := funext fun j => core_eq (h j)
    have h5 := enIn_glue_le (K := K) (o := o) hφ hC hCφ hJ hB hγ hl hrl hlγ μ X
    rw [e, hs] at h5
    refine h5.trans ?_
    rw [Fo, ← hcc]
    have h6 : 0 ≤ l ^ (d - 1) * cc := by positivity
    have h7 := mul_le_mul_of_nonneg_right hCC h6
    linarith
  rw [integral_sub (integrable_Fo hφ hC hCφ hJ hB hγ hl hlγ C _) (integrable_const _)] at h4
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h4
  -- the entropy that is lost
  have h5 := sum_entR_full_le (r := r) hl0 hr0 ν hfin
  rw [hs] at h5
  have h6 : ∑ j, entR (ν j) (piece l r K o j) = (volume V).toReal - ∑ j, (relEnt (ν j) (piece l r K o j)).toReal := by
    rw [h2, ← Finset.sum_sub_distrib]; rfl
  linarith

end VdW.Shearer
