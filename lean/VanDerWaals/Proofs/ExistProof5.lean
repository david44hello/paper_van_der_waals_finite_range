-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.ExistProof4

/-!
# The average over a uniform translation is a state with small free energy
-/

@[expose] public section

open MeasureTheory Set Filter Topology InformationTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VdW.Exist

variable {d : ℕ}

/-! ## Measurability of translations by random vectors -/

lemma measurable_core_shift : Measurable fun p : Pt d × Conf d => (core p.2).shift p.1 := by
  refine measurable_conf fun B hB => ?_
  have : {p : Pt d × Conf d | (((core p.2).shift p.1).pts ∩ B).Nonempty}
      = ⋃ i : Fin d → ℤ, {p | core p.2 ∈ hit (fl ⁻¹' {i}) ∧ cellPt i (core p.2) + p.1 ∈ B} := by
    ext ⟨t, X⟩
    simp only [Conf.shift, Set.Nonempty, mem_setOf_eq, mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨x, hx, hxB⟩
      refine ⟨fl (x - t), ⟨x - t, hx, rfl⟩, ?_⟩
      rw [cellPt_eq (HC_core X) hx, sub_add_cancel]; exact hxB
    · rintro ⟨i, ⟨y, hy, hyi⟩, hB⟩
      have hyi' : fl y = i := hyi
      rw [← hyi', cellPt_eq (HC_core X) hy] at hB
      exact ⟨y + t, by simpa using hy, hB⟩
  rw [this]
  refine MeasurableSet.iUnion fun i => ?_
  have h1 : Measurable fun p : Pt d × Conf d => core p.2 := measurable_core.comp measurable_snd
  exact (h1 (measurableSet_hit (measurable_fl (measurableSet_singleton i)))).inter
    ((((measurable_cellPt i).comp h1).add measurable_fst) hB)

lemma core_shift (X : Conf d) (v : Pt d) : core (X.shift v) = (core X).shift v := by
  by_cases h : HC X
  · rw [core_eq h, core_eq (h.shift v)]
  · rw [core, if_neg (fun hh => h ((HC_shift_iff v).1 hh)), core, if_neg h]
    ext x; simp [Conf.shift, emptyConf]

/-! ## Periodic functions -/

lemma box_one_eq : box d 1 = ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin d)) := by
  rw [ZSpan.fundamentalDomain_pi_basisFun]; rfl

/-- The integral of a periodic function over a translated cell. -/
lemma setLIntegral_periodic {G : Pt d → ℝ≥0∞} (hG : ∀ (k : Fin d → ℤ) x, G (x + fun i => (k i : ℝ)) = G x) (w : Pt d) :
    ∫⁻ t in box d 1, G (t + w) = ∫⁻ t in box d 1, G t := by
  have h1 := ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ (Fin d)) (volume : Measure (Pt d))
  have h2 := h1.vadd_of_comm w
  haveI : VAddInvariantMeasure (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))) (Fin d → ℝ) volume :=
    ⟨fun g A _ => measure_preimage_add volume (g : Fin d → ℝ) A⟩
  have h3 := h2.setLIntegral_eq h1 G fun g x => by
    obtain ⟨g, hg⟩ := g
    rw [Module.Basis.mem_span_iff_repr_mem] at hg
    choose k hk using hg
    have e : g = fun i => (k i : ℝ) := by
      funext i
      have := hk i
      simp at this
      exact this.symm
    have : (⟨g, hg⟩ : Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))) +ᵥ x = x + fun i => (k i : ℝ) := by
      rw [← e, add_comm]; rfl
    rw [this, hG]
  rw [← box_one_eq] at h3
  rw [← h3]
  have h4 := (measurePreserving_add_right (volume : Measure (Pt d)) w).setLIntegral_comp_emb
    (MeasurableEquiv.addRight w).measurableEmbedding G (box d 1)
  refine h4.trans ?_
  congr 2
  ext x
  simp only [mem_image, mem_vadd_set, vadd_eq_add]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, by rw [add_comm]⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, by rw [add_comm]⟩

lemma isProb_box_one : IsProbabilityMeasure ((volume : Measure (Pt d)).restrict (box d 1)) := by
  constructor
  rw [Measure.restrict_apply_univ, box_eq_cube, volume_cube _ zero_le_one]; simp

/-! ## The averaged state -/

/-- Independent copies in all cells, translated by a uniform random vector. -/
noncomputable def avgState (u : Pt d → ℝ) (μ R L : ℝ) : Measure (Conf d) :=
  (((volume : Measure (Pt d)).restrict (box d 1)).prod ((copies u μ L).map (lay (L + R) univ))).map
    fun p => (core p.2).shift ((L + R) • p.1)

lemma measurable_avg (s : ℝ) : Measurable fun p : Pt d × Conf d => (core p.2).shift (s • p.1) :=
  measurable_core_shift.comp ((measurable_fst.const_smul s).prodMk measurable_snd)

section Avg

variable {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (μ : ℝ) {L : ℝ} (hL : 0 < L)

include hu hL

lemma isProb_lay : IsProbabilityMeasure ((copies u μ L).map (lay (L + R) univ)) := by
  haveI := isProb_copies (d := d) hu μ hL
  exact isProb_map (measurable_lay _ _)

theorem isState_avg : IsState (avgState u μ R L) := by
  haveI := isProb_lay (d := d) hu μ hL
  haveI := isProb_box_one (d := d)
  have hs : 0 < L + R := by linarith [hu.one_le]
  have hm := measurable_avg (d := d) (L + R)
  refine ⟨isProb_map hm, ?_, fun v => ?_⟩
  · rw [avgState, ae_map_iff hm.aemeasurable measurableSet_HC]
    exact Eventually.of_forall fun p => (HC_core p.2).shift _
  · set Q := (copies u μ L).map (lay (L + R) univ) with hQ
    refine Measure.ext fun A hA => ?_
    let G : Pt d → ℝ≥0∞ := fun t => Q {X | (core X).shift ((L + R) • t) ∈ A}
    have hG : ∀ (k : Fin d → ℤ) x, G (x + fun i => (k i : ℝ)) = G x := by
      intro k x
      have hper := lay_periodic (d := d) hu μ hL (L + R) k
      have hmA : MeasurableSet {X : Conf d | (core X).shift ((L + R) • x) ∈ A} :=
        ((measurable_shift _).comp measurable_core) hA
      simp only [G]
      conv_rhs => rw [hQ, ← hper, Measure.map_apply (measurable_shift _) hmA]
      congr 1
      ext X
      simp only [mem_setOf_eq, mem_preimage, core_shift, shift_shift]
      have e : (L + R) • (x + fun i => (k i : ℝ)) = corner (L + R) k + (L + R) • x := by
        funext i; simp only [corner, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
      rw [e]
    have e1 : ∀ w : Pt d, (avgState u μ R L) (Conf.shift w ⁻¹' A) = ∫⁻ t in box d 1, G (t + (L + R)⁻¹ • w) := by
      intro w
      have hA' := measurable_shift w hA
      rw [avgState, Measure.map_apply hm hA', Measure.prod_apply (hm hA')]
      refine lintegral_congr fun t => ?_
      simp only [G]
      congr 1
      ext X
      simp only [mem_preimage, mem_setOf_eq, shift_shift]
      rw [smul_add, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    rw [Measure.map_apply (measurable_shift v) hA, e1 v, setLIntegral_periodic hG]
    have e2 := e1 0
    simp only [smul_zero, add_zero] at e2
    rw [← e2]
    congr 1
    ext X; simp only [mem_preimage, shift_zero]

end Avg

/-! ## The exponent in two regions and under translations -/

lemma expo_shift (u : Pt d → ℝ) (μ : ℝ) {X : Conf d} (hX : HC X) (v : Pt d) (U : Set (Pt d)) :
    expo u μ U (X.shift v) = expo u μ ((fun x => x + v) ⁻¹' U) X := by
  rw [expo, expo, core_eq hX, core_eq (hX.shift v), cross_shift, ptsIn_shift, Finset.card_map]

lemma expo_le_add {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (μ : ℝ) {X : Conf d} (hX : HC X) {U V : Set (Pt d)}
    (hV : Bdd V) (h : U ⊆ V) :
    expo u μ V X ≤ expo u μ U X + (siteBound d R C + |μ|) * (ptsIn X (V \ U)).card := by
  classical
  have h1 := abs_cross_sub_le hu hX hV h
  have h2 : ((ptsIn X V).card : ℝ) = (ptsIn X U).card + (ptsIn X (V \ U)).card := by
    have e : ptsIn X V = ptsIn X U ∪ ptsIn X (V \ U) := by
      rw [← ptsIn_union_region hX (hV.mono h) (hV.mono diff_subset), union_diff_cancel h]
    rw [e, Finset.card_union_of_disjoint (disjoint_ptsIn disjoint_sdiff_right)]
    push_cast; rfl
  have h3 : μ * ((ptsIn X (V \ U)).card : ℝ) ≤ |μ| * (ptsIn X (V \ U)).card :=
    mul_le_mul_of_nonneg_right (le_abs_self μ) (by positivity)
  rw [expo, expo, core_eq hX, h2]
  rw [abs_le] at h1
  nlinarith [h1.1, h1.2]

/-- The error term in the entropy estimate for the cube with `n^d` cells. -/
noncomputable def avgErr (u : Pt d → ℝ) (d : ℕ) (R C μ L : ℝ) (n : ℕ) (Z : ℝ) : ℝ :=
  ((n:ℝ) + 1) ^ d * ((L + R) ^ d - Z)
    + (siteBound d R C + |μ|) * (layerC d (L + R) * (((n:ℝ) + 1) * (L + R)) ^ (d - 1))

section Avg2

variable {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (μ : ℝ) {L : ℝ} (hL : 0 < L)

include hu hL

/-- The entropy estimate for a fixed translation. -/
theorem relEnt_shifted_le {t : Pt d} (ht : t ∈ box d 1) (n : ℕ) :
    relEnt (((copies u μ L).map (lay (L + R) univ)).map (Conf.shift ((L + R) • t)))
        (cube (fun _ => L + R) (n * (L + R))) ≠ ∞ ∧
    (relEnt (((copies u μ L).map (lay (L + R) univ)).map (Conf.shift ((L + R) • t)))
        (cube (fun _ => L + R) (n * (L + R)))).toReal
      ≤ ∫ X, expo u μ (cube (fun _ => L + R) (n * (L + R))) X
          ∂(((copies u μ L).map (lay (L + R) univ)).map (Conf.shift ((L + R) • t)))
        + avgErr u d R C μ L n (Real.log (xi u μ (box d L))) := by
  haveI := isProb_lay (d := d) hu μ hL
  have hR := hu.one_le
  set s := L + R with hsdef
  have hs : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  set Q := (copies u μ L).map (lay s univ) with hQ
  have hns : (0:ℝ) ≤ n * s := by positivity
  have hBL : Bdd (cube (fun _ : Fin d => s) (n * s)) := bdd_cube _ hns
  set v : Pt d := s • t with hv
  have hv0 : ∀ k, 0 ≤ v k ∧ v k ≤ s := by
    intro k
    have := ht k (mem_univ k)
    simp only [hv, Pi.smul_apply, smul_eq_mul]
    constructor
    · exact mul_nonneg hs.le this.1
    · nlinarith [this.2]
  set w : Pt d := (fun _ : Fin d => s) - v with hw
  have hpre : (fun x : Pt d => x + v) ⁻¹' cube (fun _ : Fin d => s) (n * s) = cube w (n * s) := cube_preimage _ _ _
  rw [relEnt_shift (measurableSet_cube _ _) hBL.volume_ne_top v, hpre]
  have hW : cells s (latBox d (n + 1) : Set (Fin d → ℤ)) = cube (0 : Pt d) (((n:ℝ) + 1) * s) := by
    rw [cells_latBox hs, box_eq_cube]; push_cast; rfl
  have hWb : Bdd (cube (0 : Pt d) (((n:ℝ) + 1) * s)) := bdd_cube _ (by positivity)
  have hsub : cube w (n * s) ⊆ cube (0 : Pt d) (((n:ℝ) + 1) * s) := by
    intro x hx k hk
    have h1 := hx k hk
    have h2 := hv0 k
    simp only [hw, mem_Ico, Pi.sub_apply, Pi.zero_apply] at h1 ⊢
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  obtain ⟨h1, h2⟩ := relEnt_lay (d := d) hu μ hL (latBox d (n + 1))
  rw [← hsdef, hW, ← hQ] at h1 h2
  rw [card_latBox] at h2
  have h3 := relEnt_mono (ω := Q) (measurableSet_cube w (n * s)) (measurableSet_cube (0 : Pt d) (((n:ℝ) + 1) * s))
    hWb.volume_ne_top hsub
  refine ⟨ne_top_of_le_ne_top h1 h3, (ENNReal.toReal_mono h1 h3).trans (h2.trans ?_)⟩
  have hm1 := measurable_expo hu.measurable μ hWb (measurableSet_cube (0 : Pt d) (((n:ℝ) + 1) * s))
  have hm2 := measurable_expo hu.measurable μ hBL (measurableSet_cube (fun _ : Fin d => s) (n * s))
  have hi1 : Integrable (expo u μ (cube (0 : Pt d) (((n:ℝ) + 1) * s))) Q :=
    Integrable.of_bound hm1.aestronglyMeasurable _ (Eventually.of_forall
      (abs_expo_le hu μ (s := fun _ => ((n:ℝ) + 1) * s) (fun _ => by positivity) Subset.rfl))
  have hi2 : Integrable (fun X => expo u μ (cube (fun _ : Fin d => s) (n * s)) (X.shift v)) Q :=
    Integrable.of_bound (hm2.comp (measurable_shift v)).aestronglyMeasurable _ (Eventually.of_forall fun X =>
      abs_expo_le hu μ (s := fun _ => (n:ℝ) * s) (fun _ => hns) Subset.rfl (X.shift v))
  rw [integral_map (measurable_shift v).aemeasurable hm2.aestronglyMeasurable]
  set B := (siteBound d R C + |μ|) * (layerC d s * (((n:ℝ) + 1) * s) ^ (d - 1)) with hBdef
  have h4 : ∫ X, expo u μ (cube (0 : Pt d) (((n:ℝ) + 1) * s)) X ∂Q
      ≤ ∫ X, (expo u μ (cube (fun _ : Fin d => s) (n * s)) (X.shift v) + B) ∂Q := by
    refine integral_mono_ae hi1 (hi2.add (integrable_const _)) ?_
    filter_upwards [ae_lay_HC hu μ hL] with X hX
    rw [expo_shift u μ hX, hpre]
    refine (expo_le_add hu μ hX hWb hsub).trans (add_le_add le_rfl ?_)
    refine mul_le_mul_of_nonneg_left ?_ (add_nonneg (siteBound_nonneg hu) (abs_nonneg _))
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    refine card_layer_le hX hs.le (by nlinarith) (fun k => ?_) (fun k => ?_)
    · simp only [hw, Pi.sub_apply, Pi.zero_apply]; linarith [(hv0 k).1]
    · simp only [hw, Pi.sub_apply, Pi.zero_apply]; linarith [(hv0 k).2]
  rw [integral_add hi2 (integrable_const _)] at h4
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h4
  rw [avgErr, ← hsdef, ← hBdef]
  push_cast
  linarith

/-- The entropy estimate for the averaged state. -/
theorem relEnt_avg_le (n : ℕ) :
    relEnt (avgState u μ R L) (cube (fun _ => L + R) (n * (L + R))) ≠ ∞ ∧
    (relEnt (avgState u μ R L) (cube (fun _ => L + R) (n * (L + R)))).toReal
      ≤ ∫ X, expo u μ (cube (fun _ => L + R) (n * (L + R))) X ∂(avgState u μ R L)
        + avgErr u d R C μ L n (Real.log (xi u μ (box d L))) := by
  haveI := isProb_lay (d := d) hu μ hL
  haveI := isProb_box_one (d := d)
  have hst := isState_avg (d := d) hu μ hL
  haveI := hst.prob
  have hR := hu.one_le
  have hs : 0 < L + R := by linarith
  set Λ := cube (fun _ : Fin d => L + R) (n * (L + R)) with hΛ
  have hns : (0:ℝ) ≤ n * (L + R) := by positivity
  have hB : Bdd Λ := bdd_cube _ hns
  have hBm : MeasurableSet Λ := measurableSet_cube _ _
  set Q := (copies u μ L).map (lay (L + R) univ) with hQ
  set K0 := avgErr u d R C μ L n (Real.log (xi u μ (box d L))) with hK0
  have hrm := measurable_restrict (d := d) hBm
  haveI := isProbabilityMeasure_poi hB.volume_ne_top
  haveI : IsProbabilityMeasure ((avgState u μ R L).map fun X => X.restrict Λ) := isProb_map hrm
  have hme := measurable_expo hu.measurable μ hB hBm
  have hbe : ∀ X, |expo u μ Λ X| ≤ _ := abs_expo_le hu μ (s := fun _ => (n:ℝ) * (L + R)) (fun _ => hns) Subset.rfl
  refine klDiv_le_of_forall_bounded fun g hg ⟨M, hM⟩ => ?_
  set l := Real.log (∫ X, Real.exp (g X) ∂(poi Λ)) with hl
  let F : Conf d → ℝ := fun X => g (X.restrict Λ) - expo u μ Λ X
  have hF : Measurable F := (hg.comp hrm).sub hme
  have hFb : ∀ X, |F X| ≤ M + (siteBound d R C + |μ|) * cellBound (fun _ : Fin d => (n:ℝ) * (L + R)) := fun X =>
    (abs_sub _ _).trans (add_le_add (hM _) (hbe X))
  have hig : ∀ (ν : Measure (Conf d)) [IsProbabilityMeasure ν], Integrable (fun X => g (X.restrict Λ)) ν := fun ν _ =>
    Integrable.of_bound (hg.comp hrm).aestronglyMeasurable M (Eventually.of_forall fun X => hM _)
  have hie : ∀ (ν : Measure (Conf d)) [IsProbabilityMeasure ν], Integrable (expo u μ Λ) ν := fun ν _ =>
    Integrable.of_bound hme.aestronglyMeasurable _ (Eventually.of_forall hbe)
  -- a fixed translation
  have h1 : ∀ t ∈ box d 1, ∫ X, F ((core X).shift ((L + R) • t)) ∂Q ≤ K0 + l := by
    intro t ht
    obtain ⟨h2, h3⟩ := relEnt_shifted_le (d := d) hu μ hL ht n
    rw [← hQ, ← hΛ] at h2 h3
    set ωt := Q.map (Conf.shift ((L + R) • t)) with hωt
    haveI : IsProbabilityMeasure ωt := isProb_map (measurable_shift _)
    haveI : IsProbabilityMeasure (ωt.map fun X => X.restrict Λ) := isProb_map hrm
    have e1 : ∫ X, F ((core X).shift ((L + R) • t)) ∂Q = ∫ X, F X ∂ωt := by
      rw [hωt, integral_map (measurable_shift _).aemeasurable hF.aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [ae_lay_HC hu μ hL] with X hX
      rw [core_eq hX]
    have h6 := integral_le_klDiv_add_log (μ := ωt.map fun X : Conf d => X.restrict Λ) (π := poi Λ)
      (E := univ) (g := g) MeasurableSet.univ (by simp) hg h2
      (Integrable.of_bound hg.aestronglyMeasurable M (Eventually.of_forall hM))
      (Integrable.of_bound (C := Real.exp M) (Real.measurable_exp.comp hg).aestronglyMeasurable
        (Eventually.of_forall fun X => by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.2 ((le_abs_self _).trans (hM X))))
    rw [Measure.restrict_univ, integral_map hrm.aemeasurable hg.aestronglyMeasurable] at h6
    have h7 : ∫ X, F X ∂ωt = ∫ X, g (X.restrict Λ) ∂ωt - ∫ X, expo u μ Λ X ∂ωt := integral_sub (hig ωt) (hie ωt)
    rw [e1, h7]
    have h8 : (relEnt ωt Λ).toReal = (klDiv (ωt.map fun X : Conf d => X.restrict Λ) (poi Λ)).toReal := rfl
    linarith
  -- the average
  have h2 : ∫ X, F X ∂(avgState u μ R L) ≤ K0 + l := by
    have hm := measurable_avg (d := d) (L + R)
    have hi : Integrable (fun p : Pt d × Conf d => F ((core p.2).shift ((L + R) • p.1)))
        (((volume : Measure (Pt d)).restrict (box d 1)).prod Q) :=
      Integrable.of_bound (hF.comp hm).aestronglyMeasurable _ (Eventually.of_forall fun p => hFb _)
    rw [avgState, integral_map hm.aemeasurable hF.aestronglyMeasurable, integral_prod _ hi]
    calc ∫ t in box d 1, ∫ X, F ((core X).shift ((L + R) • t)) ∂Q
        ≤ ∫ _t in box d 1, (K0 + l) := by
          refine integral_mono_ae hi.integral_prod_left (integrable_const _) ?_
          exact (ae_restrict_iff' (measurableSet_box 1)).2 (Eventually.of_forall h1)
      _ = K0 + l := by simp
  have h3 : ∫ X, F X ∂(avgState u μ R L) = ∫ X, g (X.restrict Λ) ∂(avgState u μ R L)
      - ∫ X, expo u μ Λ X ∂(avgState u μ R L) := integral_sub (hig _) (hie _)
  rw [integral_map hrm.aemeasurable hg.aestronglyMeasurable]
  linarith

/-- The averaged state has a free energy of at most `-log Ξ / (L+R)^d`. -/
theorem freeLe_avg (hd : 1 ≤ d) :
    FreeLe u μ (-(Real.log (xi u μ (box d L)) / (L + R) ^ d)) (avgState u μ R L) := by
  have hst := isState_avg (d := d) hu μ hL
  haveI := hst.prob
  have hR := hu.one_le
  set s := L + R with hsdef
  have hs : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hsd : 0 < s ^ d := by positivity
  set ω := avgState u μ R L with hω
  set Z := Real.log (xi u μ (box d L)) with hZ
  set f := μ * density ω - energyDensity u ω with hf
  let a : ℕ → ℝ := fun n => f + siteBound d R C * layerC d (2 * R) * ((n:ℝ) * s + 2 * R) ^ (d - 1) / ((n:ℝ) * s) ^ d
    + (1 + 1 / (n:ℝ)) ^ d * (1 - Z / s ^ d)
    + (siteBound d R C + |μ|) * layerC d s * ((n:ℝ) * s + s) ^ (d - 1) / ((n:ℝ) * s) ^ d
  have hns : Tendsto (fun n : ℕ => (n:ℝ) * s) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hs
  have ha : Tendsto a atTop (𝓝 (f + 0 + (1 + 0) ^ d * (1 - Z / s ^ d) + 0)) := by
    refine ((tendsto_const_nhds.add ((tendsto_surface hd _ _).comp hns)).add ?_).add
      ((tendsto_surface hd _ _).comp hns)
    exact ((tendsto_one_div_atTop_nhds_zero_nat.const_add 1).pow d).mul_const _
  have key : ∀ n : ℕ, 1 ≤ n → relEnt ω (box d ((n:ℝ) * s)) / ENNReal.ofReal (((n:ℝ) * s) ^ d) ≤ ENNReal.ofReal (a n) ∧
      0 ≤ a n := by
    intro n hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hM1 : 1 ≤ (n:ℝ) * s := by nlinarith
    have hM : 0 < ((n:ℝ) * s) ^ d := by positivity
    obtain ⟨h1, h2⟩ := relEnt_avg_le (d := d) hu μ hL n
    rw [← hsdef, ← hω, relEnt_cube hst _ (by positivity)] at h1 h2
    have h3 := abs_integral_expo_sub_le hu μ hst (fun _ => s) hM1
    rw [abs_le] at h3
    have h4 : (relEnt ω (box d ((n:ℝ) * s))).toReal ≤ a n * ((n:ℝ) * s) ^ d := by
      have e : a n * ((n:ℝ) * s) ^ d = f * ((n:ℝ) * s) ^ d
          + siteBound d R C * (layerC d (2 * R) * ((n:ℝ) * s + 2 * R) ^ (d - 1)) + avgErr u d R C μ L n Z := by
        have e1 : (1 + 1 / (n:ℝ)) ^ d * (1 - Z / s ^ d) * ((n:ℝ) * s) ^ d = ((n:ℝ) + 1) ^ d * (s ^ d - Z) := by
          have e2 : (1 + 1 / (n:ℝ)) = ((n:ℝ) + 1) / n := by field_simp
          rw [e2, div_pow, mul_pow]; field_simp
        have e3 : ((n:ℝ) + 1) * s = (n:ℝ) * s + s := by ring
        rw [avgErr, ← hsdef, ← e1, e3]
        simp only [a]
        field_simp
        ring
      rw [e]
      linarith [h3.2]
    have h5 : 0 ≤ a n := by
      by_contra hcon
      have := mul_neg_of_neg_of_pos (not_le.1 hcon) hM
      linarith [(ENNReal.toReal_nonneg : 0 ≤ (relEnt ω (box d ((n:ℝ) * s))).toReal)]
    refine ⟨?_, h5⟩
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by simpa using hM)) (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul h5]
    exact (ENNReal.le_ofReal_iff_toReal_le h1 (by positivity)).2 h4
  have hlim := (tendsto_relEnt hst).comp hns
  have h6 : relDens ω ≤ ENNReal.ofReal (f + 0 + (1 + 0) ^ d * (1 - Z / s ^ d) + 0) := by
    refine le_of_tendsto_of_tendsto hlim (ENNReal.tendsto_ofReal ha) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (key n hn).1
  have h7 : 0 ≤ f + 0 + (1 + 0) ^ d * (1 - Z / s ^ d) + 0 := by
    refine ge_of_tendsto ha ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (key n hn).2
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top h6, ?_⟩
  have h8 := ENNReal.toReal_le_of_le_ofReal h7 h6
  simp only [add_zero, one_pow, one_mul] at h8
  rw [hf] at h8
  linarith

end Avg2

/-- For each `μ` there is a state with the free energy `-pressure`. -/
theorem exists_minimizer (hd : 1 ≤ d) (hc : StatesCompact d) {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (μ : ℝ) :
    ∃ ω : Measure (Conf d), IsState ω ∧ FreeLe u μ (-pressure u μ) ω := by
  have hR := hu.one_le
  have hL : ∀ n : ℕ, (0:ℝ) < (n:ℝ) + 1 := fun n => by positivity
  have h1 : Tendsto (fun L : ℝ => Real.log (xi u μ (box d L)) / (L + R) ^ d) atTop (𝓝 (pressure u μ)) := by
    have h2 : Tendsto (fun L : ℝ => 1 + R / L) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    have h3 := (pressure_spec hu μ).1.div (h2.pow d) (by simp)
    simp only [add_zero, one_pow, div_one] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    have e : 1 + R / L = (L + R) / L := by field_simp
    have : 0 < L + R := by linarith
    simp only [Pi.div_apply]
    rw [e, div_pow]; field_simp
  have h2 : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  obtain ⟨ω, h3, h4, -⟩ := exists_limit_state hc hu (fun n : ℕ => isState_avg (d := d) hu μ (hL n))
    (μ := fun _ => μ) tendsto_const_nhds (h1.comp h2).neg fun n => freeLe_avg hu μ (hL n) hd
  exact ⟨ω, h3, h4⟩

end VdW.Exist
