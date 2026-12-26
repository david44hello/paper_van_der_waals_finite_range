-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.ExistProof7

/-!
# Conditional laws of a state, and an ergodic state with extreme density
-/

@[expose] public section

open MeasureTheory Set Filter Topology InformationTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VdW.Exist

variable {d : ℕ} {ω : Measure (Conf d)}

/-! ## Conditional laws -/

/-- The conditional law of a state for an invariant event is a state. -/
lemma isState_cond (hω : IsState ω) {A : Set (Conf d)} (hA : MeasurableSet A)
    (hinv : ∀ v : Pt d, Conf.shift v ⁻¹' A = A) (h0 : ω A ≠ 0) : IsState (cond ω A) := by
  haveI := hω.prob
  refine ⟨cond_isProbabilityMeasure h0, cond_absolutelyContinuous.ae_le hω.hardcore, fun v => ?_⟩
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply (measurable_shift v) hS, cond_apply hA, cond_apply hA]
  congr 1
  conv_rhs => rw [← hω.invariant v, Measure.map_apply (measurable_shift v) (hA.inter hS)]
  rw [preimage_inter, hinv v]

lemma smul_cond [IsProbabilityMeasure ω] {A : Set (Conf d)} (h0 : ω A ≠ 0) :
    ENNReal.ofReal (ω.real A) • cond ω A = ω.restrict A := by
  rw [ProbabilityTheory.cond, smul_smul, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_smul]

lemma integral_cond [IsProbabilityMeasure ω] {A : Set (Conf d)} (h0 : ω A ≠ 0) (f : Conf d → ℝ) :
    ω.real A * ∫ X, f X ∂(cond ω A) = ∫ X in A, f X ∂ω := by
  rw [← smul_cond h0, integral_smul_measure, ENNReal.toReal_ofReal measureReal_nonneg, smul_eq_mul]

lemma integral_mix [IsProbabilityMeasure ω] {A : Set (Conf d)} (hA : MeasurableSet A) (h0 : ω A ≠ 0) (h1 : ω Aᶜ ≠ 0)
    {f : Conf d → ℝ} (hf : Integrable f ω) :
    ∫ X, f X ∂ω = ω.real A * ∫ X, f X ∂(cond ω A) + (1 - ω.real A) * ∫ X, f X ∂(cond ω Aᶜ) := by
  rw [← probReal_compl_eq_one_sub hA, integral_cond h0, integral_cond h1, integral_add_compl hA hf]

/-- The relative entropy of a mixture of two laws is almost the mean of the relative entropies. -/
lemma relEnt_mix [IsProbabilityMeasure ω] {A : Set (Conf d)} (hA : MeasurableSet A) (h0 : ω A ≠ 0) (h1 : ω Aᶜ ≠ 0)
    {U : Set (Pt d)} (hUm : MeasurableSet U) (hU : volume U ≠ ∞) (h : relEnt ω U ≠ ∞) :
    relEnt (cond ω A) U ≠ ∞ ∧ relEnt (cond ω Aᶜ) U ≠ ∞ ∧
    ω.real A * (relEnt (cond ω A) U).toReal + (1 - ω.real A) * (relEnt (cond ω Aᶜ) U).toReal
      ≤ (relEnt ω U).toReal + (-(ω.real A * Real.log (ω.real A)) - (1 - ω.real A) * Real.log (1 - ω.real A)) := by
  have hr := measurable_restrict (d := d) hUm
  haveI := isProbabilityMeasure_poi hU
  haveI := cond_isProbabilityMeasure (μ := ω) h0
  haveI := cond_isProbabilityMeasure (μ := ω) h1
  haveI := isProb_map (μ := ω) hr
  haveI := isProb_map (μ := cond ω A) hr
  haveI := isProb_map (μ := cond ω Aᶜ) hr
  have hp : 0 < ω.real A := ENNReal.toReal_pos h0 (measure_ne_top _ _)
  have hq : 0 < ω.real Aᶜ := ENNReal.toReal_pos h1 (measure_ne_top _ _)
  have hle : ∀ S : Set (Conf d), ω S ≠ 0 → ENNReal.ofReal (ω.real S) • (cond ω S).map (fun X => X.restrict U)
      ≤ ω.map fun X => X.restrict U := by
    intro S hS
    rw [← Measure.map_smul _ hr.aemeasurable, smul_cond hS]
    exact Measure.map_mono Measure.restrict_le_self hr
  obtain ⟨a1, a2⟩ := klDiv_component hp (hle A h0) h
  obtain ⟨b1, b2⟩ := klDiv_component hq (hle Aᶜ h1) h
  refine ⟨a1, b1, ?_⟩
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 h
  have hm := (measurable_llr (ω.map fun X => X.restrict U) (poi U)).aestronglyMeasurable
    (μ := ω.map fun X => X.restrict U)
  have e : (relEnt ω U).toReal = ω.real A * ∫ X, llr (ω.map fun X => X.restrict U) (poi U) X ∂((cond ω A).map fun X => X.restrict U)
      + (1 - ω.real A) * ∫ X, llr (ω.map fun X => X.restrict U) (poi U) X ∂((cond ω Aᶜ).map fun X => X.restrict U) := by
    rw [relEnt, toReal_klDiv_of_measure_eq hac (by simp), integral_map hr.aemeasurable (measurable_llr _ _).aestronglyMeasurable,
      integral_map hr.aemeasurable (measurable_llr _ _).aestronglyMeasurable,
      integral_map hr.aemeasurable (measurable_llr _ _).aestronglyMeasurable]
    exact integral_mix hA h0 h1 (hint.comp_measurable hr)
  rw [e]
  rw [probReal_compl_eq_one_sub hA] at b2 hq
  have a3 := mul_le_mul_of_nonneg_left a2 hp.le
  have b3 := mul_le_mul_of_nonneg_left b2 hq.le
  simp only [relEnt]
  linarith

lemma tendsto_relEnt_toReal (hω : IsState ω) (h : relDens ω ≠ ∞) :
    Tendsto (fun L : ℝ => (relEnt ω (box d L)).toReal / L ^ d) atTop (𝓝 (relDens ω).toReal) := by
  refine ((ENNReal.tendsto_toReal h).comp (tendsto_relEnt hω)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [Function.comp, ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity)]

lemma relDens_ne_top_of_le (hω : IsState ω) {K : ℝ}
    (h : ∀ L : ℝ, 1 ≤ L → relEnt ω (box d L) ≠ ∞ ∧ (relEnt ω (box d L)).toReal ≤ K * L ^ d) : relDens ω ≠ ∞ := by
  have h1 : relDens ω ≤ ENNReal.ofReal K := by
    refine le_of_tendsto (tendsto_relEnt hω) ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hLd : 0 < L ^ d := by positivity
    obtain ⟨h2, h3⟩ := h L hL
    have hK : 0 ≤ K := by
      by_contra hcon
      have := mul_neg_of_neg_of_pos (not_le.1 hcon) hLd
      linarith [(ENNReal.toReal_nonneg : 0 ≤ (relEnt ω (box d L)).toReal)]
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by simpa using hLd)) (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hK]
    exact (ENNReal.le_ofReal_iff_toReal_le h2 (by positivity)).2 h3
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1

/-- The entropy per volume of a mixture is at most the mean. -/
theorem relDens_mix (hd : 1 ≤ d) (hω : IsState ω) {A : Set (Conf d)} (hA : MeasurableSet A)
    (hinv : ∀ v : Pt d, Conf.shift v ⁻¹' A = A) (h0 : ω A ≠ 0) (h1 : ω Aᶜ ≠ 0) (h : relDens ω ≠ ∞) :
    relDens (cond ω A) ≠ ∞ ∧ relDens (cond ω Aᶜ) ≠ ∞ ∧
    ω.real A * (relDens (cond ω A)).toReal + (1 - ω.real A) * (relDens (cond ω Aᶜ)).toReal ≤ (relDens ω).toReal := by
  haveI := hω.prob
  have hs1 := isState_cond hω hA hinv h0
  have hs2 := isState_cond hω hA.compl (fun v => by rw [preimage_compl, hinv v]) h1
  have hp : 0 < ω.real A := ENNReal.toReal_pos h0 (measure_ne_top _ _)
  have hq : 0 < 1 - ω.real A := by
    rw [← probReal_compl_eq_one_sub hA]; exact ENNReal.toReal_pos h1 (measure_ne_top _ _)
  set p := ω.real A with hpdef
  set H := -(p * Real.log p) - (1 - p) * Real.log (1 - p) with hH
  have key : ∀ L : ℝ, 0 < L → relEnt (cond ω A) (box d L) ≠ ∞ ∧ relEnt (cond ω Aᶜ) (box d L) ≠ ∞ ∧
      p * (relEnt (cond ω A) (box d L)).toReal + (1 - p) * (relEnt (cond ω Aᶜ) (box d L)).toReal
        ≤ (relEnt ω (box d L)).toReal + H ∧ (relEnt ω (box d L)).toReal ≤ (relDens ω).toReal * L ^ d := by
    intro L hL
    have hLd : 0 < L ^ d := by positivity
    have hle := relEnt_box_le (ω := ω) hL
    have htop := ENNReal.mul_ne_top h (ENNReal.ofReal_ne_top (r := L ^ d))
    obtain ⟨a, b, c⟩ := relEnt_mix hA h0 h1 (measurableSet_box L) (bdd_box hL.le).volume_ne_top
      (ne_top_of_le_ne_top htop hle)
    refine ⟨a, b, c, ?_⟩
    have := ENNReal.toReal_mono htop hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hLd.le] at this
  have hbig : ∀ L : ℝ, 1 ≤ L → (relDens ω).toReal * L ^ d + H ≤ ((relDens ω).toReal + |H|) * L ^ d := by
    intro L hL
    have h2 : 1 ≤ L ^ d := one_le_pow₀ hL
    nlinarith [le_abs_self H, abs_nonneg H]
  have hf1 : relDens (cond ω A) ≠ ∞ := by
    refine relDens_ne_top_of_le hs1 (K := ((relDens ω).toReal + |H|) / p) fun L hL => ?_
    obtain ⟨a, b, c, e⟩ := key L (by linarith)
    refine ⟨a, ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    have := mul_nonneg hq.le (ENNReal.toReal_nonneg (a := relEnt (cond ω Aᶜ) (box d L)))
    linarith [hbig L hL]
  have hf2 : relDens (cond ω Aᶜ) ≠ ∞ := by
    refine relDens_ne_top_of_le hs2 (K := ((relDens ω).toReal + |H|) / (1 - p)) fun L hL => ?_
    obtain ⟨a, b, c, e⟩ := key L (by linarith)
    refine ⟨b, ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ hq]
    have := mul_nonneg hp.le (ENNReal.toReal_nonneg (a := relEnt (cond ω A) (box d L)))
    linarith [hbig L hL]
  refine ⟨hf1, hf2, ?_⟩
  have hl := ((tendsto_relEnt_toReal hs1 hf1).const_mul p).add ((tendsto_relEnt_toReal hs2 hf2).const_mul (1 - p))
  have hsurf : Tendsto (fun L : ℝ => (relEnt ω (box d L)).toReal / L ^ d + |H| * (L + 0) ^ (d - 1) / L ^ d) atTop
      (𝓝 ((relDens ω).toReal + 0)) := (tendsto_relEnt_toReal hω h).add (tendsto_surface hd |H| 0)
  rw [add_zero] at hsurf
  refine le_of_tendsto_of_tendsto hl hsurf ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hLd : 0 < L ^ d := by positivity
  obtain ⟨a, b, c, e⟩ := key L (by linarith)
  have h3 : H ≤ |H| * (L + 0) ^ (d - 1) := by
    rw [add_zero]
    have : 1 ≤ L ^ (d - 1) := one_le_pow₀ hL
    nlinarith [le_abs_self H, abs_nonneg H]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hLd.le

/-! ## The conditional laws of a minimizer with extreme density -/

/-- If a minimizer has an extreme density, then its conditional laws for an invariant event are minimizers with the same
density. -/
theorem cond_minimizer (hd : 1 ≤ d) {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) {μ : ℝ} (hω : IsState ω)
    (hF : FreeLe u μ (-pressure u μ) ω)
    (hext : (∀ ω' : Measure (Conf d), IsState ω' → FreeLe u μ (-pressure u μ) ω' → density ω' ≤ density ω) ∨
      (∀ ω' : Measure (Conf d), IsState ω' → FreeLe u μ (-pressure u μ) ω' → density ω ≤ density ω'))
    {A : Set (Conf d)} (hA : MeasurableSet A) (hinv : ∀ v : Pt d, Conf.shift v ⁻¹' A = A) (h0 : ω A ≠ 0) (h1 : ω Aᶜ ≠ 0) :
    (FreeLe u μ (-pressure u μ) (cond ω A) ∧ density (cond ω A) = density ω) ∧
    (FreeLe u μ (-pressure u μ) (cond ω Aᶜ) ∧ density (cond ω Aᶜ) = density ω) := by
  haveI := hω.prob
  have hs1 := isState_cond hω hA hinv h0
  have hs2 := isState_cond hω hA.compl (fun v => by rw [preimage_compl, hinv v]) h1
  have hp : 0 < ω.real A := ENNReal.toReal_pos h0 (measure_ne_top _ _)
  have hq : 0 < 1 - ω.real A := by
    rw [← probReal_compl_eq_one_sub hA]; exact ENNReal.toReal_pos h1 (measure_ne_top _ _)
  obtain ⟨r1, r2, r3⟩ := relDens_mix hd hω hA hinv h0 h1 hF.1
  have hρ : density ω = ω.real A * density (cond ω A) + (1 - ω.real A) * density (cond ω Aᶜ) := by
    refine integral_mix hA h0 h1 ?_
    have := integrable_card hω (bdd_box (d := d) zero_le_one) (measurableSet_box 1)
    simp_rw [card_ptsIn] at this
    exact this
  have he : energyDensity u ω = ω.real A * energyDensity u (cond ω A) + (1 - ω.real A) * energyDensity u (cond ω Aᶜ) := by
    refine integral_mix hA h0 h1 ?_
    have := (integrable_pairSum hu hω 0 zero_le_one).const_mul (1 / 2)
    rw [← box_eq_cube] at this
    exact this
  set p := ω.real A with hpdef
  have g1 := gibbs_ge hd hu μ hs1 r1
  have g2 := gibbs_ge hd hu μ hs2 r2
  have g := hF.2
  set G1 := energyDensity u (cond ω A) - μ * density (cond ω A) - (1 - (relDens (cond ω A)).toReal) with hG1
  set G2 := energyDensity u (cond ω Aᶜ) - μ * density (cond ω Aᶜ) - (1 - (relDens (cond ω Aᶜ)).toReal) with hG2
  have hsum : p * G1 + (1 - p) * G2 ≤ -pressure u μ := by
    refine le_trans ?_ g
    rw [hρ, he, hG1, hG2]
    linarith
  have k1 : G1 ≤ -pressure u μ := by
    by_contra hcon
    have := mul_pos hp (sub_pos.2 (not_le.1 hcon))
    have := mul_nonneg hq.le (sub_nonneg.2 g2)
    linarith
  have k2 : G2 ≤ -pressure u μ := by
    by_contra hcon
    have := mul_pos hq (sub_pos.2 (not_le.1 hcon))
    have := mul_nonneg hp.le (sub_nonneg.2 g1)
    linarith
  have f1 : FreeLe u μ (-pressure u μ) (cond ω A) := ⟨r1, k1⟩
  have f2 : FreeLe u μ (-pressure u μ) (cond ω Aᶜ) := ⟨r2, k2⟩
  have hden : density (cond ω A) = density ω ∧ density (cond ω Aᶜ) = density ω := by
    set x := density (cond ω A)
    set y := density (cond ω Aᶜ)
    set z := density ω
    rcases hext with hh | hh
    · have m1 : x ≤ z := hh _ hs1 f1
      have m2 : y ≤ z := hh _ hs2 f2
      constructor
      · by_contra hne
        have := mul_pos hp (sub_pos.2 (lt_of_le_of_ne m1 hne))
        have := mul_nonneg hq.le (sub_nonneg.2 m2)
        linarith
      · by_contra hne
        have := mul_pos hq (sub_pos.2 (lt_of_le_of_ne m2 hne))
        have := mul_nonneg hp.le (sub_nonneg.2 m1)
        linarith
    · have m1 : z ≤ x := hh _ hs1 f1
      have m2 : z ≤ y := hh _ hs2 f2
      constructor
      · by_contra hne
        have := mul_pos hp (sub_pos.2 (lt_of_le_of_ne m1 (Ne.symm hne)))
        have := mul_nonneg hq.le (sub_nonneg.2 m2)
        linarith
      · by_contra hne
        have := mul_pos hq (sub_pos.2 (lt_of_le_of_ne m2 (Ne.symm hne)))
        have := mul_nonneg hp.le (sub_nonneg.2 m1)
        linarith
  exact ⟨⟨f1, hden.1⟩, ⟨f2, hden.2⟩⟩

/-! ## A strictly convex functional -/

/-- The sum of the squares of the hitting probabilities with summable weights. -/
noncomputable def psi (B : ℕ → Set (Pt d)) (ω : Measure (Conf d)) : ℝ :=
  ∑' k : ℕ, (1 / 2 : ℝ) ^ k * ω.real (hit (B k)) ^ 2

lemma psi_term_le (B : ℕ → Set (Pt d)) (ω : Measure (Conf d)) [IsProbabilityMeasure ω] (k : ℕ) :
    |(1 / 2 : ℝ) ^ k * ω.real (hit (B k)) ^ 2| ≤ (1 / 2 : ℝ) ^ k := by
  have h1 : ω.real (hit (B k)) ≤ 1 := measureReal_le_one
  have h2 : 0 ≤ ω.real (hit (B k)) := measureReal_nonneg
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ h2 h1)

lemma summable_psi (B : ℕ → Set (Pt d)) (ω : Measure (Conf d)) [IsProbabilityMeasure ω] :
    Summable fun k : ℕ => (1 / 2 : ℝ) ^ k * ω.real (hit (B k)) ^ 2 :=
  Summable.of_norm_bounded summable_geometric_two fun k => psi_term_le B ω k

lemma tendsto_psi {B : ℕ → Set (Pt d)} (hB : ∀ k, MeasurableSet (B k) ∧ ∃ L, B k ⊆ sbox d L) {ω : ℕ → Measure (Conf d)}
    {ω' : Measure (Conf d)} (hω : ∀ n, IsState (ω n)) (hω' : IsState ω') (hc : LocalConv ω ω') :
    Tendsto (fun n => psi B (ω n)) atTop (𝓝 (psi B ω')) := by
  haveI := fun n => (hω n).prob
  haveI := hω'.prob
  refine tendsto_tsum_of_dominated_convergence (bound := fun k : ℕ => (1 / 2 : ℝ) ^ k) summable_geometric_two
    (fun k => ?_) (Eventually.of_forall fun n k => psi_term_le B (ω n) k)
  obtain ⟨hm, L, hL⟩ := hB k
  have h1 := localConv_map hc hm hL (measurableSet_hit hm)
  have e : ∀ ν : Measure (Conf d), ν.map (fun X => X.restrict (B k)) (hit (B k)) = ν (hit (B k)) := by
    intro ν
    rw [Measure.map_apply (measurable_restrict hm) (measurableSet_hit hm)]
    congr 1
    ext X; simp [hit, Conf.restrict, inter_assoc]
  simp_rw [e] at h1
  exact (((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h1).pow 2).const_mul _

/-- A set of minimizers with extreme density contains an ergodic one. -/
theorem exists_ergodic (hd : 1 ≤ d) (hc : StatesCompact d) {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) {μ m : ℝ}
    (hext : (∀ ω' : Measure (Conf d), IsState ω' → FreeLe u μ (-pressure u μ) ω' → density ω' ≤ m) ∨
      (∀ ω' : Measure (Conf d), IsState ω' → FreeLe u μ (-pressure u μ) ω' → m ≤ density ω'))
    (hne : ∃ ω : Measure (Conf d), IsState ω ∧ FreeLe u μ (-pressure u μ) ω ∧ density ω = m) :
    ∃ ω : Measure (Conf d), IsState ω ∧ FreeLe u μ (-pressure u μ) ω ∧ density ω = m ∧ IsErgodic ω := by
  obtain ⟨B, hB, hdet⟩ := exists_events d
  let K : Set (Measure (Conf d)) := {ω | IsState ω ∧ FreeLe u μ (-pressure u μ) ω ∧ density ω = m}
  have hKne : (psi B '' K).Nonempty := (show K.Nonempty from hne).image (psi B)
  have hbdd : BddAbove (psi B '' K) := by
    refine ⟨∑' k : ℕ, (1 / 2 : ℝ) ^ k, ?_⟩
    rintro _ ⟨ω, hω, rfl⟩
    haveI := hω.1.prob
    exact (summable_psi B ω).tsum_le_tsum (fun k => (le_abs_self _).trans (psi_term_le B ω k)) summable_geometric_two
  -- the maximum is attained
  obtain ⟨ω, hωK, hmax⟩ : ∃ ω ∈ K, ∀ ω' ∈ K, psi B ω' ≤ psi B ω := by
    obtain ⟨x, -, hx, hxK⟩ := exists_seq_tendsto_sSup hKne hbdd
    choose ν hν hνx using hxK
    obtain ⟨ω', h1, h2, ψ, hψ, h3, h4⟩ := exists_limit_state hc hu (fun n => (hν n).1) (μ := fun _ => μ)
      (q := fun _ => -pressure u μ) tendsto_const_nhds tendsto_const_nhds fun n => (hν n).2.1
    have h5 : density ω' = m := by
      refine tendsto_nhds_unique h4 ?_
      simp_rw [fun n => (hν (ψ n)).2.2]
      exact tendsto_const_nhds
    refine ⟨ω', ⟨h1, h2, h5⟩, fun ω'' h'' => ?_⟩
    have h6 := tendsto_psi hB (fun n => (hν (ψ n)).1) h1 h3
    have h7 : Tendsto (fun n => psi B (ν (ψ n))) atTop (𝓝 (sSup (psi B '' K))) := by
      simp_rw [hνx]; exact hx.comp hψ.tendsto_atTop
    rw [tendsto_nhds_unique h6 h7]
    exact le_csSup hbdd ⟨ω'', h'', rfl⟩
  obtain ⟨hω, hF, hm⟩ := hωK
  refine ⟨ω, hω, hF, hm, fun A hA hinv => ?_⟩
  haveI := hω.prob
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h0, h01⟩ := hcon
  have h1 : ω Aᶜ ≠ 0 := by
    rw [Ne, prob_compl_eq_zero_iff hA]; exact h01
  obtain ⟨⟨f1, d1⟩, ⟨f2, d2⟩⟩ := cond_minimizer hd hu hω hF (by rw [hm]; exact hext) hA hinv h0 h1
  have hs1 := isState_cond hω hA hinv h0
  have hs2 := isState_cond hω hA.compl (fun v => by rw [preimage_compl, hinv v]) h1
  haveI := hs1.prob
  haveI := hs2.prob
  have m1 := hmax _ ⟨hs1, f1, d1.trans hm⟩
  have m2 := hmax _ ⟨hs2, f2, d2.trans hm⟩
  have hp : 0 < ω.real A := ENNReal.toReal_pos h0 (measure_ne_top _ _)
  have hq : 0 < 1 - ω.real A := by
    rw [← probReal_compl_eq_one_sub hA]; exact ENNReal.toReal_pos h1 (measure_ne_top _ _)
  set p := ω.real A with hpdef
  -- strict convexity
  let D : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k * ((cond ω A).real (hit (B k)) - (cond ω Aᶜ).real (hit (B k))) ^ 2
  have hmix : ∀ k, ω.real (hit (B k)) = p * (cond ω A).real (hit (B k)) + (1 - p) * (cond ω Aᶜ).real (hit (B k)) := by
    intro k
    have hh := measurableSet_hit (d := d) (hB k).1
    have := integral_mix hA h0 h1 (f := (hit (B k)).indicator fun _ => (1:ℝ))
      ((integrable_const (1:ℝ)).indicator hh)
    simpa [integral_indicator_const _ hh] using this
  have hterm : ∀ k, p * (1 - p) * D k = p * ((1 / 2 : ℝ) ^ k * (cond ω A).real (hit (B k)) ^ 2)
      + (1 - p) * ((1 / 2 : ℝ) ^ k * (cond ω Aᶜ).real (hit (B k)) ^ 2) - (1 / 2 : ℝ) ^ k * ω.real (hit (B k)) ^ 2 := by
    intro k
    simp only [D]
    rw [hmix k]; ring
  have s1 := (summable_psi B (cond ω A)).mul_left p
  have s2 := (summable_psi B (cond ω Aᶜ)).mul_left (1 - p)
  have s3 := summable_psi B ω
  have hsumm : Summable fun k => p * (1 - p) * D k := by
    simp_rw [hterm]; exact (s1.add s2).sub s3
  have htot : ∑' k, p * (1 - p) * D k = p * psi B (cond ω A) + (1 - p) * psi B (cond ω Aᶜ) - psi B ω := by
    simp_rw [hterm]
    rw [(s1.add s2).tsum_sub s3, s1.tsum_add s2, tsum_mul_left, tsum_mul_left]
    rfl
  have hD0 : ∀ k, 0 ≤ p * (1 - p) * D k := fun k => by
    have : 0 ≤ D k := by simp only [D]; positivity
    positivity
  have hle : ∑' k, p * (1 - p) * D k ≤ 0 := by
    rw [htot]
    have := mul_le_mul_of_nonneg_left m1 hp.le
    have := mul_le_mul_of_nonneg_left m2 hq.le
    linarith
  have hzero : ∀ k, p * (1 - p) * D k = 0 := fun k =>
    le_antisymm ((hsumm.le_tsum k fun j _ => hD0 j).trans hle) (hD0 k)
  have heq : cond ω A = cond ω Aᶜ := by
    refine hdet _ _ hs1 hs2 fun k => ?_
    have h2 := hzero k
    have h3 : D k = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h (mul_pos hp hq).ne'
      · exact h
    simp only [D] at h3
    have h4 : (cond ω A).real (hit (B k)) = (cond ω Aᶜ).real (hit (B k)) := by
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd h (by positivity)
      · exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 h)
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h4
  have e1 : cond ω A A = 1 := cond_apply_self h0 (measure_ne_top _ _)
  have e2 : cond ω Aᶜ A = 0 := by rw [cond_apply hA.compl]; simp
  rw [heq, e2] at e1
  exact zero_ne_one e1

end VdW.Exist
