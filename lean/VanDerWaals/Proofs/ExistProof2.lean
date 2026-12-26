-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.ExistProof1

/-!
# Local convergence of states

The relative entropy is a supremum of functionals that are continuous under local convergence. The density and the energy
per volume are continuous. So a limit of states whose free energies converge has at most the limit as its free energy.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InformationTheory
open scoped ENNReal NNReal

namespace VdW.Exist

/-! ## The relative entropy as a supremum -/

section DV

variable {α : Type*} [MeasurableSpace α] {μ π : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure π]

lemma ac_of_forall_bounded {K : ℝ} (h : ∀ g : α → ℝ, Measurable g → (∃ M, ∀ x, |g x| ≤ M) →
    ∫ x, g x ∂μ ≤ K + Real.log (∫ x, Real.exp (g x) ∂π)) : μ ≪ π := by
  refine Measure.AbsolutelyContinuous.mk fun S hS hS0 => ?_
  by_contra hne
  have hpos : 0 < μ.real S := ENNReal.toReal_pos hne (measure_ne_top _ _)
  obtain ⟨n, hn⟩ := exists_nat_gt (K / μ.real S)
  have h1 := h (S.indicator fun _ => (n:ℝ)) (measurable_const.indicator hS) ⟨n, fun x => by
    by_cases hx : x ∈ S <;> simp [hx]⟩
  have h2 : ∫ x, Real.exp (S.indicator (fun _ => (n:ℝ)) x) ∂π = 1 := by
    have : (fun x => Real.exp (S.indicator (fun _ => (n:ℝ)) x)) =ᵐ[π] fun _ => 1 := by
      have h3 : ∀ᵐ x ∂π, x ∉ S := by rw [ae_iff]; simpa using hS0
      filter_upwards [h3] with x hx
      simp [hx]
    rw [integral_congr_ae this]; simp
  rw [h2, Real.log_one, add_zero, integral_indicator_const _ hS, smul_eq_mul] at h1
  rw [div_lt_iff₀ hpos] at hn
  linarith

/-- If all bounded functions satisfy the Gibbs inequality with the constant `K`, then the relative entropy is at most `K`. -/
theorem klDiv_le_of_forall_bounded {K : ℝ} (h : ∀ g : α → ℝ, Measurable g → (∃ M, ∀ x, |g x| ≤ M) →
    ∫ x, g x ∂μ ≤ K + Real.log (∫ x, Real.exp (g x) ∂π)) : klDiv μ π ≠ ∞ ∧ (klDiv μ π).toReal ≤ K := by
  have hac := ac_of_forall_bounded h
  set f : α → ℝ := fun x => (μ.rnDeriv π x).toReal with hf
  have hfm : Measurable f := (Measure.measurable_rnDeriv μ π).ennreal_toReal
  have hf0 : ∀ x, 0 ≤ f x := fun x => ENNReal.toReal_nonneg
  have hfi : Integrable f π := Measure.integrable_toReal_rnDeriv
  have hf1 : ∫ x, f x ∂π = 1 := by
    rw [Measure.integral_toReal_rnDeriv hac]; simp
  -- the clipped density
  let c : ℕ → ℝ → ℝ := fun n t => min (max t (1 / ((n:ℝ) + 1))) ((n:ℝ) + 1)
  have hc1 : ∀ (n : ℕ) (t : ℝ), 1 / ((n:ℝ) + 1) ≤ c n t := fun n t => le_min (le_max_right _ _) (by
    rw [div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  have hc2 : ∀ (n : ℕ) (t : ℝ), c n t ≤ (n:ℝ) + 1 := fun n t => min_le_right _ _
  have hc0 : ∀ (n : ℕ) (t : ℝ), 0 < c n t := fun n t => lt_of_lt_of_le (by positivity) (hc1 n t)
  have hcm : ∀ n, Measurable (c n) := fun n => (measurable_id.max measurable_const).min measurable_const
  have hc3 : ∀ (n : ℕ) (t : ℝ), 0 ≤ t → c n t ≤ t + 1 / ((n:ℝ) + 1) := fun n t ht =>
    (min_le_left _ _).trans (max_le (by linarith [show 0 ≤ 1 / ((n:ℝ) + 1) by positivity]) (by linarith))
  have hbd : ∀ (n : ℕ) (t : ℝ), |Real.log (c n t)| ≤ Real.log ((n:ℝ) + 1) := by
    intro n t
    rw [abs_le]
    refine ⟨?_, Real.log_le_log (hc0 n t) (hc2 n t)⟩
    rw [← Real.log_inv, ← one_div]
    exact Real.log_le_log (by positivity) (hc1 n t)
  have hint : ∀ n, Integrable (fun x => f x * Real.log (c n (f x))) π := by
    intro n
    refine hfi.mul_bdd (c := Real.log ((n:ℝ) + 1)) ((Real.measurable_log.comp ((hcm n).comp hfm)).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => hbd n _
  have hmean : ∀ n, ∫ x, f x * Real.log (c n (f x)) ∂π ≤ K + 1 / ((n:ℝ) + 1) := by
    intro n
    have h1 := h (fun x => Real.log (c n (f x))) (Real.measurable_log.comp ((hcm n).comp hfm)) ⟨_, fun x => hbd n _⟩
    have e1 : ∫ x, f x * Real.log (c n (f x)) ∂π = ∫ x, Real.log (c n (f x)) ∂μ := by
      have := integral_rnDeriv_smul (μ := μ) (ν := π) hac (f := fun x => Real.log (c n (f x)))
      simpa [smul_eq_mul] using this
    rw [e1]
    refine h1.trans (add_le_add le_rfl ?_)
    have hci : Integrable (fun x => c n (f x)) π :=
      Integrable.of_bound ((hcm n).comp hfm).aestronglyMeasurable ((n:ℝ) + 1) (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hc0 _ _).le]; exact hc2 _ _)
    have e2 : ∫ x, Real.exp (Real.log (c n (f x))) ∂π = ∫ x, c n (f x) ∂π :=
      integral_congr_ae (Eventually.of_forall fun x => Real.exp_log (hc0 _ _))
    have e3 : ∫ x, c n (f x) ∂π ≤ 1 + 1 / ((n:ℝ) + 1) := by
      calc ∫ x, c n (f x) ∂π ≤ ∫ x, (f x + 1 / ((n:ℝ) + 1)) ∂π :=
            integral_mono hci (hfi.add (integrable_const _)) fun x => hc3 n _ (hf0 x)
        _ = _ := by rw [integral_add hfi (integrable_const _), hf1]; simp
    have e4 : 0 < ∫ x, c n (f x) ∂π := by
      have : 1 / ((n:ℝ) + 1) ≤ ∫ x, c n (f x) ∂π := by
        calc 1 / ((n:ℝ) + 1) = ∫ _x, 1 / ((n:ℝ) + 1) ∂π := by simp
          _ ≤ _ := integral_mono (integrable_const _) hci fun x => hc1 n _
      exact lt_of_lt_of_le (by positivity) this
    rw [e2]
    have := Real.log_le_sub_one_of_pos e4
    linarith
  -- a lower bound
  have hlow : ∀ (n : ℕ) (t : ℝ), 0 ≤ t → 0 ≤ t * Real.log (c n t) + 1 := by
    intro n t ht
    rcases le_or_gt 1 t with h1 | h1
    · have : 1 ≤ c n t := le_min (h1.trans (le_max_left _ _)) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
      have := Real.log_nonneg this
      positivity
    · rcases eq_or_lt_of_le ht with h0 | h0
      · rw [← h0]; simp
      have h2 : t ≤ c n t := le_min (le_max_left _ _) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
      have h3 := Real.log_le_log h0 h2
      have h4 := Real.one_sub_inv_le_log_of_pos h0
      have h5 : t * (1 - t⁻¹) = t - 1 := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left (h4.trans h3) ht]
  have hlim : ∀ t, 0 ≤ t → Tendsto (fun n => t * Real.log (c n t) + 1) atTop (𝓝 (t * Real.log t + 1)) := by
    intro t ht
    rcases eq_or_lt_of_le ht with h0 | h0
    · rw [← h0]; simp
    refine tendsto_const_nhds.congr' ?_
    have h1 : ∀ᶠ n : ℕ in atTop, 1 / ((n:ℝ) + 1) < t := tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const h0
    have h2 : ∀ᶠ n : ℕ in atTop, t ≤ (n:ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop t
    filter_upwards [h1, h2] with n p1 p2
    have : c n t = t := by simp only [c]; rw [max_eq_left p1.le, min_eq_left (by linarith)]
    rw [this]
  -- Fatou
  have hF : ∫⁻ x, ENNReal.ofReal (f x * Real.log (f x) + 1) ∂π ≤ ENNReal.ofReal (K + 1) := by
    have h1 : ∀ x, ENNReal.ofReal (f x * Real.log (f x) + 1)
        = liminf (fun n => ENNReal.ofReal (f x * Real.log (c n (f x)) + 1)) atTop := fun x =>
      ((ENNReal.tendsto_ofReal (hlim (f x) (hf0 x))).liminf_eq).symm
    simp_rw [h1]
    refine (lintegral_liminf_le fun n => ((hfm.mul (Real.measurable_log.comp ((hcm n).comp hfm))).add_const 1).ennreal_ofReal).trans ?_
    have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal (K + 1 / ((n:ℝ) + 1) + 1)) atTop (𝓝 (ENNReal.ofReal (K + 1))) := by
      refine ENNReal.tendsto_ofReal ?_
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add K
      rw [add_zero] at this
      exact this.add_const 1
    rw [← h2.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
    have h3 : Integrable (fun x => f x * Real.log (c n (f x)) + 1) π := (hint n).add (integrable_const 1)
    have h4 : ∫ x, (f x * Real.log (c n (f x)) + 1) ∂π ≤ K + 1 / ((n:ℝ) + 1) + 1 := by
      have := hmean n
      rw [integral_add (hint n) (integrable_const 1)]
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
      linarith
    have h5 := ofReal_integral_eq_lintegral_ofReal h3 (Eventually.of_forall fun x => hlow n _ (hf0 x))
    exact h5.symm.le.trans (ENNReal.ofReal_le_ofReal h4)
  have hnn : ∀ x, 0 ≤ f x * Real.log (f x) + 1 := fun x => ge_of_tendsto' (hlim _ (hf0 x)) fun n => hlow n _ (hf0 x)
  have hmeas : Measurable fun x => f x * Real.log (f x) + 1 := (hfm.mul (Real.measurable_log.comp hfm)).add_const 1
  have hi1 : Integrable (fun x => f x * Real.log (f x) + 1) π := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)]
    exact hF.trans_lt ENNReal.ofReal_lt_top
  have hi2 : Integrable (fun x => f x * Real.log (f x)) π := by
    refine (hi1.sub (integrable_const 1)).congr (Eventually.of_forall fun x => ?_)
    simp
  have hi3 : Integrable (llr μ π) μ := (integrable_rnDeriv_mul_log_iff hac).1 hi2
  refine ⟨klDiv_ne_top hac hi3, ?_⟩
  have hK : 0 ≤ K + 1 := by
    have h1 := hmean 0
    have h2 : 0 ≤ ∫ x, (f x * Real.log (c 0 (f x)) + 1) ∂π := integral_nonneg fun x => hlow 0 _ (hf0 x)
    have h3 : ∀ x, Real.log (c 0 (f x)) = 0 := fun x => by
      have := hbd 0 (f x)
      simpa using this
    have h4 := h (fun _ => 0) measurable_const ⟨0, by simp⟩
    simp at h4
    linarith
  rw [toReal_klDiv_of_measure_eq hac (by simp), ← integral_rnDeriv_mul_log hac]
  have h1 : ∫ x, (f x * Real.log (f x) + 1) ∂π ≤ K + 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hmeas.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hK hF
  rw [integral_add hi2 (integrable_const 1)] at h1
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
  linarith

end DV

/-! ## Convergence of the probabilities of all events -/

/-- If the probabilities of all events converge, then the integrals of bounded functions converge. -/
theorem tendsto_integral_of_setwise {α : Type*} [MeasurableSpace α] {μ : ℕ → Measure α} {μ' : Measure α}
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure μ']
    (h : ∀ A, MeasurableSet A → Tendsto (fun n => μ n A) atTop (𝓝 (μ' A))) {f : α → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) : Tendsto (fun n => ∫ x, f x ∂(μ n)) atTop (𝓝 (∫ x, f x ∂μ')) := by
  have key : ∀ (ν : Measure α) [IsProbabilityMeasure ν],
      ∫ x, f x ∂ν = (∫ t in Ioc 0 (2 * M), ν.real {x | t ≤ f x + M}) - M := by
    intro ν _
    have hi : Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable M (Eventually.of_forall hM)
    have h1 := Integrable.integral_eq_integral_Ioc_meas_le (μ := ν) (f := fun x => f x + M) (M := 2 * M)
      (hi.add (integrable_const M)) (Eventually.of_forall fun x => by
        have := (abs_le.1 (hM x)).1; simp only [Pi.zero_apply]; linarith)
      (Eventually.of_forall fun x => by have := (abs_le.1 (hM x)).2; simp only; linarith)
    rw [← h1, integral_add hi (integrable_const M)]; simp
  rw [key μ']
  simp_rw [fun n => key (μ n)]
  refine Tendsto.sub_const ?_ M
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const 1) ?_ ?_
  · intro n
    refine Measurable.aestronglyMeasurable (Measurable.ennreal_toReal ?_)
    exact Antitone.measurable (fun s t hst => measure_mono fun x hx => le_trans hst hx)
  · intro n
    refine Eventually.of_forall fun t => ?_
    rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  · refine Eventually.of_forall fun t => ?_
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (h _ (measurableSet_le measurable_const (hf.add_const M)))

variable {d : ℕ}

/-- The cube `[-L, L)^d`. -/
def sbox (d : ℕ) (L : ℝ) : Set (Pt d) := Set.univ.pi fun _ => Ico (-L) L

lemma measurableSet_sbox (L : ℝ) : MeasurableSet (sbox d L) := MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma localConv_map {ω : ℕ → Measure (Conf d)} {ω' : Measure (Conf d)} (hc : LocalConv ω ω') {U : Set (Pt d)}
    (hUm : MeasurableSet U) {L : ℝ} (hU : U ⊆ sbox d L) {A : Set (Conf d)} (hA : MeasurableSet A) :
    Tendsto (fun n => (ω n).map (fun X => X.restrict U) A) atTop (𝓝 (ω'.map (fun X => X.restrict U) A)) := by
  have e : ∀ ν : Measure (Conf d), ν.map (fun X => X.restrict U) A
      = ν ((fun X : Conf d => X.restrict (Set.univ.pi fun _ => Ico (-L) L)) ⁻¹' ((fun X => X.restrict U) ⁻¹' A)) := by
    intro ν
    rw [Measure.map_apply (measurable_restrict hUm) hA]
    congr 1
    ext X
    simp only [mem_preimage, restrict_restrict]
    rw [inter_eq_right.2 (show U ⊆ Set.univ.pi fun _ => Ico (-L) L from hU)]
  simp_rw [e]
  exact hc L _ (measurable_restrict hUm hA)

/-- The mean value of a bounded function of the configuration in a bounded region is continuous. -/
theorem localConv_integral {ω : ℕ → Measure (Conf d)} {ω' : Measure (Conf d)} (hω : ∀ n, IsState (ω n))
    (hω' : IsState ω') (hc : LocalConv ω ω') {L : ℝ} {f : Conf d → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ X, |f X| ≤ M) (hloc : ∀ X, HC X → f (X.restrict (sbox d L)) = f X) :
    Tendsto (fun n => ∫ X, f X ∂(ω n)) atTop (𝓝 (∫ X, f X ∂ω')) := by
  haveI := fun n => (hω n).prob
  haveI := hω'.prob
  have hm := measurable_restrict (measurableSet_sbox (d := d) L)
  haveI : ∀ n, IsProbabilityMeasure ((ω n).map fun X => X.restrict (sbox d L)) := fun n => isProb_map hm
  haveI : IsProbabilityMeasure (ω'.map fun X => X.restrict (sbox d L)) := isProb_map hm
  have h := tendsto_integral_of_setwise (fun A hA => localConv_map hc (measurableSet_sbox L) Subset.rfl hA) hf hM
  have e : ∀ ν : Measure (Conf d), IsState ν → ∫ X, f X ∂(ν.map fun X => X.restrict (sbox d L)) = ∫ X, f X ∂ν := by
    intro ν hν
    rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hν.hardcore] with X hX
    exact hloc X hX
  rw [e ω' hω'] at h
  exact h.congr fun n => e _ (hω n)

lemma box_subset_sbox {L L' : ℝ} (h : L ≤ L') (hL' : 0 ≤ L') : box d L ⊆ sbox d L' := by
  intro x hx k hk
  have := hx k hk
  exact ⟨by linarith [this.1], this.2.trans_le h⟩

/-- Lower semicontinuity of the relative entropy per volume. -/
theorem relDens_le_of_localConv {ω : ℕ → Measure (Conf d)} {ω' : Measure (Conf d)} (hω : ∀ n, IsState (ω n))
    (hω' : IsState ω') (hc : LocalConv ω ω') {a : ℕ → ℝ} {b : ℝ} (ha : Tendsto a atTop (𝓝 b))
    (hle : ∀ n, relDens (ω n) ≠ ∞ ∧ (relDens (ω n)).toReal ≤ a n) :
    relDens ω' ≠ ∞ ∧ (relDens ω').toReal ≤ b := by
  haveI := fun n => (hω n).prob
  haveI := hω'.prob
  have hb : 0 ≤ b := ge_of_tendsto' ha fun n => ENNReal.toReal_nonneg.trans (hle n).2
  have key : relDens ω' ≤ ENNReal.ofReal b := by
    refine iSup₂_le fun L hL => ?_
    have hLd : 0 < L ^ d := by positivity
    have hm := measurable_restrict (measurableSet_box (d := d) L)
    haveI := isProbabilityMeasure_poi (bdd_box (d := d) hL.le).volume_ne_top
    haveI : ∀ n, IsProbabilityMeasure ((ω n).map fun X => X.restrict (box d L)) := fun n => isProb_map hm
    haveI : IsProbabilityMeasure (ω'.map fun X => X.restrict (box d L)) := isProb_map hm
    have h1 : relEnt ω' (box d L) ≠ ∞ ∧ (relEnt ω' (box d L)).toReal ≤ b * L ^ d := by
      refine klDiv_le_of_forall_bounded fun g hg ⟨M, hM⟩ => ?_
      have h2 := tendsto_integral_of_setwise
        (fun A hA => localConv_map hc (measurableSet_box L) (box_subset_sbox le_rfl hL.le) hA) hg hM
      refine le_of_tendsto_of_tendsto' h2 ((ha.mul_const (L ^ d)).add_const _) fun n => ?_
      have h3 : relEnt (ω n) (box d L) ≤ ENNReal.ofReal (a n * L ^ d) := by
        refine (relEnt_box_le hL).trans ?_
        rw [ENNReal.ofReal_mul (ENNReal.toReal_nonneg.trans (hle n).2)]
        gcongr
        exact (ENNReal.le_ofReal_iff_toReal_le (hle n).1 (ENNReal.toReal_nonneg.trans (hle n).2)).2 (hle n).2
      have h4 : relEnt (ω n) (box d L) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h3
      have h5 : (relEnt (ω n) (box d L)).toReal ≤ a n * L ^ d :=
        ENNReal.toReal_le_of_le_ofReal (mul_nonneg (ENNReal.toReal_nonneg.trans (hle n).2) hLd.le) h3
      have h6 := integral_le_klDiv_add_log (μ := (ω n).map fun X : Conf d => X.restrict (box d L)) (π := poi (box d L))
        (E := univ) (g := g) MeasurableSet.univ (by simp) hg h4
        (Integrable.of_bound hg.aestronglyMeasurable M (Eventually.of_forall hM))
        (Integrable.of_bound (C := Real.exp M) (Real.measurable_exp.comp hg).aestronglyMeasurable
          (Eventually.of_forall fun X => by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_exp.2 ((le_abs_self _).trans (hM X))))
      rw [Measure.restrict_univ] at h6
      exact h6.trans (add_le_add h5 le_rfl)
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by simpa using hLd)) (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul hb]
    exact (ENNReal.le_ofReal_iff_toReal_le h1.1 (by positivity)).2 h1.2
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top key, ENNReal.toReal_le_of_le_ofReal hb key⟩

/-! ## The density and the energy per volume -/

lemma density_eq {ω : Measure (Conf d)} (hω : IsState ω) :
    density ω = ∫ X, ((ptsIn (core X) (box d 1)).card : ℝ) ∂ω := by
  rw [density]
  refine integral_congr_ae ?_
  filter_upwards [hω.hardcore] with X hX
  rw [core_eq hX, card_ptsIn]

lemma energyDensity_eq {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) {ω : Measure (Conf d)} (hω : IsState ω) :
    energyDensity u ω
      = ∫ X, (1 / 2) * cross u (core X) (box d 1) (core X) (cube (fun k => (0 : Pt d) k - R) (1 + 2 * R)) ∂ω := by
  rw [energyDensity]
  refine integral_congr_ae ?_
  filter_upwards [hω.hardcore] with X hX
  rw [core_eq hX, box_eq_cube, pairSum_cube hu hX 0 zero_le_one]

lemma card_box_one_le (X : Conf d) : ((ptsIn (core X) (box d 1)).card : ℝ) ≤ cellBound (fun _ : Fin d => 1) := by
  rw [box_eq_cube]
  exact card_ptsIn_rect (HC_core X) 0 _ fun _ => zero_le_one

lemma abs_cross_box_one_le {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (X : Conf d) :
    |(1 / 2) * cross u (core X) (box d 1) (core X) (cube (fun k => (0 : Pt d) k - R) (1 + 2 * R))|
      ≤ cellBound (fun _ : Fin d => 1) * siteBound d R C := by
  have hR := hu.one_le
  have h1 := abs_cross_le hu (HC_core X) (bdd_box (d := d) zero_le_one)
    (bdd_cube (fun k => (0 : Pt d) k - R) (show 0 ≤ 1 + 2 * R by linarith))
  have h2 := mul_le_mul_of_nonneg_right (card_box_one_le X) (siteBound_nonneg (d := d) hu)
  have h3 := (abs_nonneg _).trans h1
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  linarith

lemma density_nonneg (ω : Measure (Conf d)) : 0 ≤ density ω := integral_nonneg fun X => by positivity

lemma density_le {ω : Measure (Conf d)} (hω : IsState ω) : density ω ≤ cellBound (fun _ : Fin d => 1) := by
  haveI := hω.prob
  rw [density_eq hω]
  have h := norm_integral_le_of_norm_le_const (μ := ω) (f := fun X => ((ptsIn (core X) (box d 1)).card : ℝ))
    (C := cellBound (fun _ : Fin d => 1)) (Eventually.of_forall fun X => by
      rw [Real.norm_of_nonneg (by positivity)]; exact card_box_one_le X)
  rw [probReal_univ, mul_one] at h
  exact (le_abs_self _).trans h

lemma abs_energyDensity_le {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) {ω : Measure (Conf d)} (hω : IsState ω) :
    |energyDensity u ω| ≤ cellBound (fun _ : Fin d => 1) * siteBound d R C := by
  haveI := hω.prob
  rw [energyDensity_eq hu hω]
  have h := norm_integral_le_of_norm_le_const (μ := ω) (f := fun X => (1 / 2) * cross u (core X) (box d 1) (core X)
    (cube (fun k => (0 : Pt d) k - R) (1 + 2 * R))) (Eventually.of_forall fun X => abs_cross_box_one_le hu X)
  rwa [probReal_univ, mul_one] at h

theorem tendsto_density {ω : ℕ → Measure (Conf d)} {ω' : Measure (Conf d)} (hω : ∀ n, IsState (ω n))
    (hω' : IsState ω') (hc : LocalConv ω ω') : Tendsto (fun n => density (ω n)) atTop (𝓝 (density ω')) := by
  rw [density_eq hω']
  simp_rw [fun n => density_eq (hω n)]
  refine localConv_integral hω hω' hc (L := 1)
    (measurable_card measurable_core HC_core (bdd_box zero_le_one) (measurableSet_box 1))
    (M := cellBound (fun _ : Fin d => 1)) (fun X => ?_) fun X hX => ?_
  · rw [abs_of_nonneg (by positivity)]; exact card_box_one_le X
  · rw [core_eq hX, core_eq (hX.restrict _), ptsIn_restrict X (box_subset_sbox le_rfl zero_le_one)]

theorem tendsto_energyDensity {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) {ω : ℕ → Measure (Conf d)}
    {ω' : Measure (Conf d)} (hω : ∀ n, IsState (ω n)) (hω' : IsState ω') (hc : LocalConv ω ω') :
    Tendsto (fun n => energyDensity u (ω n)) atTop (𝓝 (energyDensity u ω')) := by
  have hR := hu.one_le
  have hsub : cube (fun k => (0 : Pt d) k - R) (1 + 2 * R) ⊆ sbox d (1 + R) := by
    intro x hx k hk
    have := hx k hk
    simp only [mem_Ico, Pi.zero_apply] at this ⊢
    constructor <;> linarith [this.1, this.2]
  rw [energyDensity_eq hu hω']
  simp_rw [fun n => energyDensity_eq hu (hω n)]
  refine localConv_integral hω hω' hc (L := 1 + R)
    ((measurable_cross hu.measurable measurable_core HC_core measurable_core HC_core (bdd_box zero_le_one)
      (measurableSet_box 1) (bdd_cube _ (by linarith)) (measurableSet_cube _ _)).const_mul _)
    (abs_cross_box_one_le hu) fun X hX => ?_
  rw [core_eq hX, core_eq (hX.restrict _),
    cross_restrict u X (box_subset_sbox (by linarith) (by linarith)) hsub]

/-! ## States with small free energy -/

/-- The free energy `e - μ ρ - s` of the state is finite and at most `q`. -/
def FreeLe (u : Pt d → ℝ) (μ q : ℝ) (ω : Measure (Conf d)) : Prop :=
  relDens ω ≠ ∞ ∧ energyDensity u ω - μ * density ω - (1 - (relDens ω).toReal) ≤ q

/-- States with bounded free energies have a subsequence that converges to a state, and the free energy of the limit is at
most the limit of the free energies. -/
theorem exists_limit_state (hc : StatesCompact d) {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C)
    {ω : ℕ → Measure (Conf d)} (hω : ∀ n, IsState (ω n)) {μ q : ℕ → ℝ} {μ' q' : ℝ} (hμ : Tendsto μ atTop (𝓝 μ'))
    (hq : Tendsto q atTop (𝓝 q')) (hle : ∀ n, FreeLe u (μ n) (q n) (ω n)) :
    ∃ ω' : Measure (Conf d), IsState ω' ∧ FreeLe u μ' q' ω' ∧ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      LocalConv (fun n => ω (ψ n)) ω' ∧ Tendsto (fun n => density (ω (ψ n))) atTop (𝓝 (density ω')) := by
  obtain ⟨M, hM⟩ := hμ.abs.bddAbove_range
  obtain ⟨Q, hQ⟩ := hq.bddAbove_range
  have hM' : ∀ n, |μ n| ≤ M := fun n => hM ⟨n, rfl⟩
  have hQ' : ∀ n, q n ≤ Q := fun n => hQ ⟨n, rfl⟩
  set D := cellBound (fun _ : Fin d => 1) with hD
  have h1 : ∀ n, (relDens (ω n)).toReal ≤ 1 + Q + D * siteBound d R C + M * D := by
    intro n
    have h2 := (hle n).2
    have h3 := abs_energyDensity_le hu (hω n)
    have h4 := density_le (hω n)
    have h5 := density_nonneg (ω n)
    have h6 : μ n * density (ω n) ≤ M * D :=
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hM' n)) h5).trans
        (mul_le_mul_of_nonneg_left h4 ((abs_nonneg _).trans (hM' n)))
    have h7 := hQ' n
    rw [abs_le] at h3
    linarith [h3.1]
  obtain ⟨ω', hω', ψ, hψ, hloc⟩ := hc (1 + Q + D * siteBound d R C + M * D) ω hω fun n => by
    rw [entropyDensity_eq (hω n)]
    have h2 := h1 n
    obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, relDens (ω n) = r := ⟨_, (ENNReal.coe_toNNReal (hle n).1).symm⟩
    rw [hr] at h2 ⊢
    have e2 : ((r : ℝ≥0∞) : EReal) = ((r : ℝ) : EReal) := rfl
    rw [e2, ← EReal.coe_one, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    simp only [ENNReal.coe_toReal] at h2
    linarith
  have hωψ : ∀ n, IsState (ω (ψ n)) := fun n => hω (ψ n)
  have ht1 := tendsto_density hωψ hω' hloc
  have ht2 := tendsto_energyDensity hu hωψ hω' hloc
  have hψ' := hψ.tendsto_atTop
  have h3 := relDens_le_of_localConv hωψ hω' hloc
    (a := fun n => 1 + q (ψ n) - energyDensity u (ω (ψ n)) + μ (ψ n) * density (ω (ψ n)))
    (((tendsto_const_nhds.add (hq.comp hψ')).sub ht2).add ((hμ.comp hψ').mul ht1))
    fun n => ⟨(hle (ψ n)).1, by have := (hle (ψ n)).2; linarith⟩
  exact ⟨ω', hω', ⟨h3.1, by linarith [h3.2]⟩, ψ, hψ, hloc, ht1⟩

end VdW.Exist
