-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.Entropy
public import VanDerWaals.Proofs.Region

/-!
# Limits per volume: the pressure and the entropy of a state
-/

@[expose] public section

open MeasureTheory Set Filter Topology InformationTheory
open scoped ENNReal NNReal

namespace VdW

variable {d : ℕ}

/-! ## Cubes -/

/-- The cube with side `l` and lower corner `v`. -/
def cube (v : Pt d) (l : ℝ) : Set (Pt d) := rect v fun _ => l

lemma measurableSet_cube (v : Pt d) (l : ℝ) : MeasurableSet (cube v l) := measurableSet_rect _ _

lemma bdd_cube (v : Pt d) {l : ℝ} (hl : 0 ≤ l) : Bdd (cube v l) := bdd_rect _ _ fun _ => hl

lemma box_eq_cube (L : ℝ) : box d L = cube 0 L := by
  ext x; simp [box, cube, rect]

lemma measurableSet_box (L : ℝ) : MeasurableSet (box d L) := by
  rw [box_eq_cube]; exact measurableSet_cube _ _

lemma bdd_box {L : ℝ} (hL : 0 ≤ L) : Bdd (box d L) := by
  rw [box_eq_cube]; exact bdd_cube _ hL

lemma volume_cube (v : Pt d) {l : ℝ} (hl : 0 ≤ l) : volume (cube v l) = ENNReal.ofReal (l ^ d) := by
  rw [cube, rect, volume_pi_pi]
  simp [ENNReal.ofReal_pow hl]

lemma cube_preimage (v w : Pt d) (l : ℝ) : (fun x : Pt d => x + w) ⁻¹' cube v l = cube (v - w) l := by
  ext x
  simp only [cube, rect, mem_preimage, Set.mem_pi, mem_univ, forall_true_left, mem_Ico, Pi.add_apply,
    Pi.sub_apply]
  constructor <;> intro h k <;> have := h k <;> constructor <;> linarith [this.1, this.2]

/-- The corner of the block with index `b` in a lattice with step `s`. -/
def corner (s : ℝ) (b : Fin d → ℤ) : Pt d := fun k => s * b k

/-- Two different blocks have a gap. -/
lemma corner_gap {s l : ℝ} (hs : 0 < s) {b b' : Fin d → ℤ} (h : b ≠ b') {x y : Pt d}
    (hx : x ∈ cube (corner s b) l) (hy : y ∈ cube (corner s b') l) : s - l < ‖x - y‖ := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h
  have h1 := hx k (mem_univ k)
  have h2 := hy k (mem_univ k)
  simp only [corner, mem_Ico] at h1 h2
  have h3 := norm_le_pi_norm (x - y) k
  rw [Pi.sub_apply, Real.norm_eq_abs] at h3
  refine lt_of_lt_of_le ?_ h3
  rcases lt_or_gt_of_ne hk with h4 | h4
  · have h5 : (b k : ℝ) + 1 ≤ b' k := by exact_mod_cast h4
    rw [abs_sub_comm]
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    nlinarith [h1.2, h2.1]
  · have h5 : (b' k : ℝ) + 1 ≤ b k := by exact_mod_cast h4
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    nlinarith [h2.2, h1.1]

/-- The `n^d` lattice points with coordinates in `{0, …, n-1}`. -/
def latBox (d n : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) n

lemma card_latBox (d n : ℕ) : (latBox d n).card = n ^ d := by
  simp [latBox, Fintype.card_piFinset]

lemma cube_corner_subset {s l : ℝ} (hs : 0 < s) (hl : l ≤ s) {n : ℕ} {b : Fin d → ℤ} (hb : b ∈ latBox d n) :
    cube (corner s b) l ⊆ box d (n * s) := by
  intro x hx k _
  have h1 := hx k (mem_univ k)
  simp only [corner, mem_Ico] at h1
  have h2 := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hb k)
  have h3 : (0:ℝ) ≤ b k := by exact_mod_cast h2.1
  have h4 : (b k : ℝ) + 1 ≤ n := by exact_mod_cast h2.2
  exact ⟨by nlinarith [h1.1], by nlinarith [h1.2]⟩

/-! ## The pressure -/

lemma shift_shift (v w : Pt d) (X : Conf d) : (X.shift v).shift w = X.shift (v + w) := by
  ext x; simp [Conf.shift, sub_sub, add_comm]

lemma shift_zero (X : Conf d) : X.shift 0 = X := by ext x; simp [Conf.shift]

lemma HC_shift_iff {X : Conf d} (v : Pt d) : HC (X.shift v) ↔ HC X := by
  refine ⟨fun h => ?_, fun h => h.shift v⟩
  have := h.shift (-v)
  rwa [shift_shift, add_neg_cancel, shift_zero] at this

lemma ptsIn_shift {X : Conf d} (v : Pt d) (U : Set (Pt d)) :
    ptsIn (X.shift v) U = (ptsIn X ((fun x => x + v) ⁻¹' U)).map (addRightEmbedding v) := by
  classical
  have h : (X.shift v).pts ∩ U = (fun x => x + v) '' (X.pts ∩ (fun x => x + v) ⁻¹' U) := by
    ext x
    simp only [Conf.shift, mem_inter_iff, mem_setOf_eq, mem_image, mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨x - v, ⟨h1, by simpa using h2⟩, by simp⟩
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩; exact ⟨by simpa using h1, h2⟩
  by_cases hf : (X.pts ∩ (fun x => x + v) ⁻¹' U).Finite
  · have hf' : ((X.shift v).pts ∩ U).Finite := by rw [h]; exact hf.image _
    rw [ptsIn, dif_pos hf', ptsIn, dif_pos hf]
    ext x
    rw [Set.Finite.mem_toFinset, h]
    simp only [mem_image, mem_inter_iff, mem_preimage, Finset.mem_map, Set.Finite.mem_toFinset,
      addRightEmbedding_apply]
  · have hf' : ¬ ((X.shift v).pts ∩ U).Finite := by
      rw [h]; exact fun hh => hf (Set.Finite.of_finite_image hh ((add_left_injective v).injOn))
    rw [ptsIn, dif_neg hf', ptsIn, dif_neg hf]; simp

lemma cross_shift (u : Pt d → ℝ) (X Y : Conf d) (v : Pt d) (U V : Set (Pt d)) :
    cross u (X.shift v) U (Y.shift v) V
      = cross u X ((fun x => x + v) ⁻¹' U) Y ((fun x => x + v) ⁻¹' V) := by
  classical
  rw [cross, cross, ptsIn_shift, ptsIn_shift, Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [addRightEmbedding]

lemma xi_shift {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (μ : ℝ) {U : Set (Pt d)} (hU : Bdd U)
    (hUm : MeasurableSet U) (v : Pt d) (hU' : Bdd ((fun x => x - v) ⁻¹' U)) :
    xi u μ ((fun x => x - v) ⁻¹' U) = xi u μ U := by
  have hUm' : MeasurableSet ((fun x : Pt d => x - v) ⁻¹' U) := measurable_id.sub_const v hUm
  have hi := integrable_weight hu μ hU' hUm'
  rw [← lam_shift hU.volume_ne_top hUm v] at hi
  rw [xi, xi, ← lam_shift hU.volume_ne_top hUm v,
    integral_map (measurable_shift v).aemeasurable hi.1]
  refine integral_congr_ae ?_
  filter_upwards [ae_lam_subset hUm hU.volume_ne_top] with X hX
  by_cases h : HC X
  · have h1 : (X.shift v).pts ⊆ (fun x => x - v) ⁻¹' U := fun x hx => hX hx
    have e : (fun x : Pt d => x + v) ⁻¹' ((fun x => x - v) ⁻¹' U) = U := by ext x; simp
    rw [weight, if_pos ((HC_shift_iff v).2 h), weight, if_pos h, energy_eq_cross (h.shift v) hU' h1,
      energy_eq_cross h hU hX, cross_shift, ncard_eq_card h1, ncard_eq_card hX, ptsIn_shift, e,
      Finset.card_map]
  · rw [weight, if_neg (fun hh => h ((HC_shift_iff v).1 hh)), weight, if_neg h]

lemma xi_cube {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (μ : ℝ) (v : Pt d) {l : ℝ} (hl : 0 ≤ l) :
    xi u μ (cube v l) = xi u μ (box d l) := by
  have e : (fun x : Pt d => x - v) ⁻¹' box d l = cube v l := by
    rw [box_eq_cube]
    have := cube_preimage (0 : Pt d) (-v) l
    simpa [sub_eq_add_neg] using this
  rw [← e]
  exact xi_shift hu μ (bdd_box hl) (measurableSet_box l) v (by rw [e]; exact bdd_cube _ hl)

/-- Many cubes with corridors. -/
lemma prod_xi_le {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (μ : ℝ) {l s : ℝ} (hl : 0 < l) (hs : l + R ≤ s)
    (F : Finset (Fin d → ℤ)) :
    xi u μ (box d l) ^ F.card ≤ xi u μ (⋃ b ∈ F, cube (corner s b) l) := by
  classical
  have hs0 : 0 < s := by linarith [hu.one_le]
  induction F using Finset.induction_on with
  | empty => simpa using one_le_xi hu μ (V := ∅) ⟨0, 0, fun _ => le_rfl, empty_subset _⟩ MeasurableSet.empty
  | insert b F hb ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hb, pow_succ, mul_comm]
    have hB : Bdd (⋃ b ∈ F, cube (corner s b) l) := Bdd.biUnion F fun b _ => bdd_cube _ hl.le
    have hBm : MeasurableSet (⋃ b ∈ F, cube (corner s b) l) :=
      Finset.measurableSet_biUnion F fun b _ => measurableSet_cube _ _
    have hsep : Separated R (cube (corner s b) l) (⋃ b ∈ F, cube (corner s b) l) := by
      intro x hx y hy
      simp only [mem_iUnion] at hy
      obtain ⟨b', hb', hy⟩ := hy
      have := corner_gap hs0 (fun h : b = b' => hb (by rw [h]; exact hb')) hx hy
      linarith
    refine le_trans ?_ (xi_mul_le hu μ (bdd_cube _ hl.le) hB (measurableSet_cube _ _) hBm hsep)
    rw [xi_cube hu μ _ hl.le]
    refine mul_le_mul_of_nonneg_left ih ?_
    exact zero_le_one.trans (one_le_xi hu μ (bdd_box hl.le) (measurableSet_box l))

/-- An upper bound for the partition function. -/
lemma log_xi_le {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (μ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 1 ≤ L → Real.log (xi u μ (box d L)) ≤ K * L ^ d := by
  classical
  refine ⟨(siteBound d R C + |μ|) * (d + 3) ^ d + 1, ?_, fun L hL => ?_⟩
  · have := siteBound_nonneg hu; positivity
  have hL0 : 0 ≤ L := by linarith
  have hB : Bdd (box d L) := bdd_box hL0
  haveI := isFiniteMeasure_lam hB.volume_ne_top
  have h1 : xi u μ (box d L) ≤ Real.exp ((siteBound d R C + |μ|) * cellBound (fun _ : Fin d => L)) *
      Real.exp (L ^ d) := by
    calc xi u μ (box d L) ≤ ∫ _X, Real.exp ((siteBound d R C + |μ|) * cellBound (fun _ : Fin d => L)) ∂lam (box d L) := by
          refine integral_mono_ae (integrable_weight hu μ hB (measurableSet_box L)) (integrable_const _) ?_
          filter_upwards [weight_ae_eq (u := u) (μ := μ) hB (measurableSet_box L)] with X hX
          rw [hX]
          split_ifs
          · refine weightIn_le hu μ (v := 0) (s := fun _ => L) (fun _ => hL0) ?_ X
            rw [box_eq_cube]; exact Subset.rfl
          · positivity
      _ = _ := by
          rw [integral_const, smul_eq_mul, mul_comm, measureReal_def, lam_univ hB.volume_ne_top,
            ENNReal.toReal_ofReal (Real.exp_pos _).le, box_eq_cube, volume_cube _ hL0,
            ENNReal.toReal_ofReal (by positivity)]
  have h2 : cellBound (fun _ : Fin d => L) ≤ (d + 3) ^ d * L ^ d := by
    rw [cellBound, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) d
  have h3 : 0 < xi u μ (box d L) := lt_of_lt_of_le one_pos (one_le_xi hu μ hB (measurableSet_box L))
  calc Real.log (xi u μ (box d L))
      ≤ Real.log (Real.exp ((siteBound d R C + |μ|) * cellBound (fun _ : Fin d => L)) * Real.exp (L ^ d)) :=
        Real.log_le_log h3 h1
    _ = (siteBound d R C + |μ|) * cellBound (fun _ : Fin d => L) + L ^ d := by
        rw [← Real.exp_add, Real.log_exp]
    _ ≤ (siteBound d R C + |μ|) * ((d + 3) ^ d * L ^ d) + L ^ d := by
        have := siteBound_nonneg hu; gcongr
    _ = _ := by ring

/-- The pressure is the limit of the finite volume pressures, and each finite cube gives a lower bound. -/
theorem pressure_spec {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (μ : ℝ) :
    Tendsto (fun L : ℝ => Real.log (xi u μ (box d L)) / L ^ d) atTop (𝓝 (pressure u μ)) ∧
    ∀ L : ℝ, 0 < L → Real.log (xi u μ (box d L)) ≤ pressure u μ * (L + R) ^ d := by
  have hR : 0 ≤ R := by linarith [hu.one_le]
  have hlog0 : ∀ L : ℝ, 0 ≤ L → 0 ≤ Real.log (xi u μ (box d L)) := fun L hL =>
    Real.log_nonneg (one_le_xi hu μ (bdd_box hL) (measurableSet_box L))
  set g : ℝ → ℝ≥0∞ := fun L => ENNReal.ofReal (Real.log (xi u μ (box d L))) with hg
  have hmono : ∀ L L' : ℝ, 0 < L → L ≤ L' → g L ≤ g L' := by
    intro L L' hL hLL'
    refine ENNReal.ofReal_le_ofReal (Real.log_le_log ?_ ?_)
    · exact lt_of_lt_of_le one_pos (one_le_xi hu μ (bdd_box hL.le) (measurableSet_box L))
    · refine xi_mono hu μ (bdd_box (hL.le.trans hLL')) (measurableSet_box L) (measurableSet_box L') ?_
      intro x hx k hk
      exact ⟨(hx k hk).1, (hx k hk).2.trans_le hLL'⟩
  have hsup : ∀ (L : ℝ) (n : ℕ), 0 < L → (n : ℝ≥0∞) ^ d * g L ≤ g (n * (L + R)) := by
    intro L n hL
    have h1 := prod_xi_le hu μ hL (le_refl (L + R)) (latBox d n)
    have hLR : 0 < L + R := by linarith
    have h2 : xi u μ (⋃ b ∈ latBox d n, cube (corner (L + R) b) L) ≤ xi u μ (box d (n * (L + R))) := by
      refine xi_mono hu μ (bdd_box (by positivity)) (Finset.measurableSet_biUnion _ fun b _ => measurableSet_cube _ _)
        (measurableSet_box _) ?_
      exact iUnion₂_subset fun b hb => cube_corner_subset hLR (by linarith) hb
    rw [card_latBox] at h1
    have h3 : 0 < xi u μ (box d L) := lt_of_lt_of_le one_pos (one_le_xi hu μ (bdd_box hL.le) (measurableSet_box L))
    have h4 := Real.log_le_log (pow_pos h3 _) (h1.trans h2)
    rw [Real.log_pow] at h4
    simp only [hg]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast at h4; exact h4
  have hlim := tendsto_div_pow_of_superadd hR hmono hsup
  set S := ⨆ (L : ℝ) (_ : 0 < L), g L / ENNReal.ofReal ((L + R) ^ d) with hS
  obtain ⟨K, hK0, hK⟩ := log_xi_le hu μ
  have hSfin : S ≠ ∞ := by
    have : S ≤ ENNReal.ofReal K := by
      refine le_of_tendsto hlim ?_
      filter_upwards [eventually_ge_atTop 1] with L hL
      have hL0 : 0 < L := by linarith
      rw [← ENNReal.ofReal_div_of_pos (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ (by positivity)]
      exact hK L hL
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this
  have hlim2 : Tendsto (fun L : ℝ => Real.log (xi u μ (box d L)) / L ^ d) atTop (𝓝 S.toReal) := by
    refine ((ENNReal.tendsto_toReal hSfin).comp hlim).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    simp only [Function.comp, hg]
    rw [← ENNReal.ofReal_div_of_pos (by positivity), ENNReal.toReal_ofReal]
    exact div_nonneg (hlog0 L hL.le) (by positivity)
  have hp : pressure u μ = S.toReal := by
    rw [pressure]
    simp_rw [partitionFn_eq]
    exact hlim2.limUnder_eq
  refine ⟨by rw [hp]; exact hlim2, fun L hL => ?_⟩
  have h5 : g L / ENNReal.ofReal ((L + R) ^ d) ≤ S := le_iSup₂ (f := fun (L : ℝ) (_ : 0 < L) =>
    g L / ENNReal.ofReal ((L + R) ^ d)) L hL
  have hLR : 0 < (L + R) ^ d := by positivity
  simp only [hg] at h5
  rw [← ENNReal.ofReal_div_of_pos hLR, ENNReal.ofReal_le_iff_le_toReal hSfin, div_le_iff₀ hLR] at h5
  rw [hp]; exact h5

/-! ## The entropy per volume -/

variable {ω : Measure (Conf d)}

lemma relEnt_cube (hω : IsState ω) (v : Pt d) {l : ℝ} (hl : 0 ≤ l) :
    relEnt ω (cube v l) = relEnt ω (box d l) := by
  haveI := hω.prob
  have h := relEnt_shift (ω := ω) (measurableSet_cube v l) (bdd_cube v hl).volume_ne_top v
  rw [hω.invariant v, cube_preimage, sub_self, ← box_eq_cube] at h
  exact h

lemma sum_relEnt_le (hω : IsState ω) {ι : Type*} (F : Finset ι) (U : ι → Set (Pt d))
    (hU : ∀ i ∈ F, Bdd (U i) ∧ MeasurableSet (U i))
    (hd : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (U i) (U j)) :
    ∑ i ∈ F, relEnt ω (U i) ≤ relEnt ω (⋃ i ∈ F, U i) := by
  classical
  haveI := hω.prob
  induction F using Finset.induction_on with
  | empty => simp
  | insert i F hi ih =>
    rw [Finset.sum_insert hi, Finset.set_biUnion_insert]
    have hF : ∀ j ∈ F, Bdd (U j) ∧ MeasurableSet (U j) := fun j hj => hU j (Finset.mem_insert_of_mem hj)
    have hB : Bdd (⋃ j ∈ F, U j) := Bdd.biUnion F fun j hj => (hF j hj).1
    have hBm : MeasurableSet (⋃ j ∈ F, U j) := Finset.measurableSet_biUnion F fun j hj => (hF j hj).2
    have h1 := hU i (Finset.mem_insert_self _ _)
    refine le_trans (add_le_add le_rfl (ih hF fun j hj k hk =>
      hd j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))) ?_
    refine relEnt_superadd h1.2 hBm h1.1.volume_ne_top hB.volume_ne_top ?_
    rw [Set.disjoint_iUnion₂_right]
    exact fun j hj => hd i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
      (fun h => hi (h ▸ hj))

/-- The relative entropy per volume. -/
noncomputable def relDens (ω : Measure (Conf d)) : ℝ≥0∞ :=
  ⨆ (L : ℝ) (_ : 0 < L), relEnt ω (box d L) / ENNReal.ofReal (L ^ d)

theorem tendsto_relEnt (hω : IsState ω) :
    Tendsto (fun L : ℝ => relEnt ω (box d L) / ENNReal.ofReal (L ^ d)) atTop (𝓝 (relDens ω)) := by
  haveI := hω.prob
  have h := tendsto_div_pow_of_superadd (d := d) (R := 0) le_rfl (g := fun L => relEnt ω (box d L)) ?_ ?_
  · simp only [add_zero] at h
    exact h
  · intro L L' hL hLL'
    refine relEnt_mono (measurableSet_box L) (measurableSet_box L')
      (bdd_box (hL.le.trans hLL')).volume_ne_top ?_
    intro x hx k hk
    exact ⟨(hx k hk).1, (hx k hk).2.trans_le hLL'⟩
  · intro L n hL
    rw [add_zero]
    have h1 := sum_relEnt_le hω (latBox d n) (fun b => cube (corner L b) L)
      (fun b _ => ⟨bdd_cube _ hL.le, measurableSet_cube _ _⟩) (by
        intro b _ b' _ hne
        rw [Set.disjoint_left]
        intro x hx hy
        have := corner_gap hL hne hx hy
        simp at this)
    simp_rw [relEnt_cube hω _ hL.le] at h1
    rw [Finset.sum_const, card_latBox, nsmul_eq_mul, Nat.cast_pow] at h1
    refine h1.trans (relEnt_mono (Finset.measurableSet_biUnion _ fun b _ => measurableSet_cube _ _)
      (measurableSet_box _) (bdd_box (by positivity)).volume_ne_top ?_)
    exact iUnion₂_subset fun b hb => cube_corner_subset hL le_rfl hb

lemma relEnt_box_le {L : ℝ} (hL : 0 < L) :
    relEnt ω (box d L) ≤ relDens ω * ENNReal.ofReal (L ^ d) := by
  have h : relEnt ω (box d L) / ENNReal.ofReal (L ^ d) ≤ relDens ω :=
    le_iSup₂ (f := fun (L : ℝ) (_ : 0 < L) => relEnt ω (box d L) / ENNReal.ofReal (L ^ d)) L hL
  refine (ENNReal.div_le_iff_le_mul (Or.inl ?_) (Or.inl ENNReal.ofReal_ne_top)).1 h
  have : 0 < L ^ d := by positivity
  simpa using this

/-- The entropy per volume is `1` minus the relative entropy per volume, and it is a limit. -/
theorem entropyDensity_eq (hω : IsState ω) : entropyDensity ω = 1 - (relDens ω : EReal) := by
  refine Tendsto.limUnder_eq ?_
  have h1 : Tendsto (fun L : ℝ => (1 : EReal) - ((relEnt ω (box d L) / ENNReal.ofReal (L ^ d) : ℝ≥0∞) : EReal))
      atTop (𝓝 (1 - (relDens ω : EReal))) := by
    have h2 : Tendsto (fun L : ℝ => ((relEnt ω (box d L) / ENNReal.ofReal (L ^ d) : ℝ≥0∞) : EReal)) atTop
        (𝓝 (relDens ω : EReal)) := (continuous_coe_ennreal_ereal.tendsto _).comp (tendsto_relEnt hω)
    have h3 := (continuous_neg.tendsto (relDens ω : EReal)).comp h2
    have h4 := (EReal.continuousAt_add (p := ((1 : EReal), -(relDens ω : EReal))) (Or.inl (by
      exact EReal.coe_ne_top 1)) (Or.inl (by exact EReal.coe_ne_bot 1))).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds h3)
    simp only [sub_eq_add_neg]
    exact h4
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hLd : 0 < L ^ d := by positivity
  rw [entropy, box_eq_cube, volume_cube _ hL.le, ENNReal.toReal_ofReal hLd.le, ← box_eq_cube]
  rcases eq_or_ne (relEnt ω (box d L)) ∞ with h | h
  · rw [h, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    simp only [EReal.coe_ennreal_top]
    rw [EReal.sub_top, EReal.sub_top, EReal.bot_mul_coe_of_pos (by positivity)]
  · obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, relEnt ω (box d L) = r := ⟨_, (ENNReal.coe_toNNReal h).symm⟩
    have e1 : (r : ℝ≥0∞) / ENNReal.ofReal (L ^ d) = ENNReal.ofReal ((r : ℝ) / L ^ d) := by
      rw [ENNReal.ofReal_div_of_pos hLd, ENNReal.ofReal_coe_nnreal]
    rw [hr, e1, EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
    have e2 : ((r : ℝ≥0∞) : EReal) = ((r : ℝ) : EReal) := rfl
    rw [e2, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_one, ← EReal.coe_sub]
    congr 1
    field_simp

end VdW
