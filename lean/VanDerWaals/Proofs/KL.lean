-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Three facts on the Kullback--Leibler divergence

* `klDiv_prod_right_eq_add`: chain rule for a reference measure that is a product.
* `integral_le_klDiv_add_log`: the Gibbs variational inequality.
* `klDiv_component`: a component of a mixture.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InformationTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VdW

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

section Chain

variable {ρ : Measure (α × β)} {ν : Measure α} {π : Measure β}
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] [IsProbabilityMeasure π]

lemma isProb_map_fst : IsProbabilityMeasure (ρ.map Prod.fst) :=
  (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance

lemma ac_map_fst (h : ρ ≪ ν.prod π) : ρ.map Prod.fst ≪ ν := by
  have h1 := h.map (measurable_fst : Measurable (Prod.fst : α × β → α))
  rwa [Measure.map_fst_prod, measure_univ, one_smul] at h1

lemma rnDeriv_prod_left {μ : Measure α} [IsProbabilityMeasure μ] (h : μ ≪ ν) :
    (μ.prod π).rnDeriv (ν.prod π) =ᵐ[ν.prod π] fun p => μ.rnDeriv ν p.1 := by
  have h1 : μ.prod π = (ν.prod π).withDensity fun p => μ.rnDeriv ν p.1 := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ ν h]
    rw [prod_withDensity_left (Measure.measurable_rnDeriv μ ν)]
  conv_lhs => rw [h1]
  exact Measure.rnDeriv_withDensity _ ((Measure.measurable_rnDeriv μ ν).comp measurable_fst)

lemma ac_prod_map_fst (h : ρ ≪ ν.prod π) : ρ ≪ (ρ.map Prod.fst).prod π := by
  haveI := isProb_map_fst (ρ := ρ)
  have hac := ac_map_fst h
  set μ := ρ.map Prod.fst with hμ
  refine Measure.AbsolutelyContinuous.mk fun S hS hS0 => ?_
  have h1 : μ.prod π = (ν.prod π).withDensity fun p => μ.rnDeriv ν p.1 := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ ν hac]
    rw [prod_withDensity_left (Measure.measurable_rnDeriv μ ν)]
  have hm : Measurable fun p : α × β => μ.rnDeriv ν p.1 :=
    (Measure.measurable_rnDeriv μ ν).comp measurable_fst
  rw [h1, withDensity_apply_eq_zero hm] at hS0
  have h2 : ρ ({p | μ.rnDeriv ν p.1 ≠ 0} ∩ S) = 0 := h hS0
  have h3 : ρ {p | μ.rnDeriv ν p.1 = 0} = 0 := by
    have h4 : μ {x | μ.rnDeriv ν x = 0} = 0 := by
      have := Measure.rnDeriv_pos hac
      rw [ae_iff] at this
      simpa using this
    rw [hμ, Measure.map_apply measurable_fst] at h4
    · exact h4
    · exact (Measure.measurable_rnDeriv _ _) (measurableSet_singleton 0)
  refine measure_mono_null (t := ({p | μ.rnDeriv ν p.1 ≠ 0} ∩ S) ∪ {p | μ.rnDeriv ν p.1 = 0}) ?_
    (measure_union_null h2 h3)
  intro p hp
  by_cases h0 : μ.rnDeriv ν p.1 = 0
  · exact Or.inr h0
  · exact Or.inl ⟨h0, hp⟩

lemma llr_prod_eq_add (h : ρ ≪ ν.prod π) :
    llr ρ (ν.prod π) =ᵐ[ρ] fun p => llr ρ ((ρ.map Prod.fst).prod π) p + llr (ρ.map Prod.fst) ν p.1 := by
  haveI := isProb_map_fst (ρ := ρ)
  have hac := ac_map_fst h
  have hac2 := ac_prod_map_fst h
  set μ := ρ.map Prod.fst with hμ
  have h1 : ρ.rnDeriv (μ.prod π) * (μ.prod π).rnDeriv (ν.prod π) =ᵐ[ν.prod π] ρ.rnDeriv (ν.prod π) :=
    Measure.rnDeriv_mul_rnDeriv hac2
  have h2 := rnDeriv_prod_left (ν := ν) (π := π) hac
  have h3 : ∀ᵐ p ∂ρ, 0 < ρ.rnDeriv (μ.prod π) p := Measure.rnDeriv_pos hac2
  have h4 : ∀ᵐ p ∂ρ, ρ.rnDeriv (μ.prod π) p < ∞ := hac2.ae_le (Measure.rnDeriv_lt_top _ _)
  have h5 : ∀ᵐ p ∂ρ, 0 < μ.rnDeriv ν p.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (Measure.rnDeriv_pos hac)
  have h6 : ∀ᵐ p ∂ρ, μ.rnDeriv ν p.1 < ∞ :=
    ae_of_ae_map measurable_fst.aemeasurable (hac.ae_le (Measure.rnDeriv_lt_top _ _))
  filter_upwards [h.ae_le h1, h.ae_le h2, h3, h4, h5, h6] with p p1 p2 p3 p4 p5 p6
  simp only [llr]
  rw [← p1, Pi.mul_apply, p2, ENNReal.toReal_mul,
    Real.log_mul (ENNReal.toReal_pos p3.ne' p4.ne).ne' (ENNReal.toReal_pos p5.ne' p6.ne).ne']

/-- Chain rule of the relative entropy when the reference measure is a product. -/
theorem klDiv_prod_right_eq_add :
    klDiv ρ (ν.prod π) = klDiv (ρ.map Prod.fst) ν + klDiv ρ ((ρ.map Prod.fst).prod π) := by
  haveI := isProb_map_fst (ρ := ρ)
  have hle : klDiv (ρ.map Prod.fst) ν ≤ klDiv ρ (ν.prod π) := by
    have := klDiv_map_le (μ := ρ) (ν := ν.prod π) (measurable_fst : Measurable (Prod.fst : α × β → α))
    rwa [Measure.map_fst_prod, measure_univ, one_smul] at this
  by_cases hac : ρ ≪ ν.prod π
  swap
  · rw [klDiv_of_not_ac hac]
    by_cases h1 : ρ.map Prod.fst ≪ ν
    · have : ¬ ρ ≪ (ρ.map Prod.fst).prod π := fun h2 => hac (h2.trans (h1.prod Measure.AbsolutelyContinuous.rfl))
      rw [klDiv_of_not_ac this, add_top]
    · rw [klDiv_of_not_ac h1, top_add]
  have h1 := ac_map_fst hac
  have h2 := ac_prod_map_fst hac
  have hllr := llr_prod_eq_add hac
  by_cases hi1 : Integrable (llr (ρ.map Prod.fst) ν) (ρ.map Prod.fst)
  swap
  · have : klDiv (ρ.map Prod.fst) ν = ∞ := klDiv_of_not_integrable hi1
    rw [this] at hle ⊢
    rw [top_le_iff.1 hle, top_add]
  have hi1' : Integrable (fun p : α × β => llr (ρ.map Prod.fst) ν p.1) ρ :=
    hi1.comp_measurable measurable_fst
  by_cases hi2 : Integrable (llr ρ ((ρ.map Prod.fst).prod π)) ρ
  · have hi : Integrable (llr ρ (ν.prod π)) ρ := (hi2.add hi1').congr hllr.symm
    rw [klDiv_of_ac_of_integrable hac hi, klDiv_of_ac_of_integrable h1 hi1,
      klDiv_of_ac_of_integrable h2 hi2]
    simp only [probReal_univ, add_sub_cancel_right]
    have e1 : ∫ x, llr (ρ.map Prod.fst) ν x ∂(ρ.map Prod.fst) = ∫ p, llr (ρ.map Prod.fst) ν p.1 ∂ρ :=
      integral_map measurable_fst.aemeasurable (measurable_llr _ _).aestronglyMeasurable
    rw [← ENNReal.ofReal_add, integral_congr_ae hllr, integral_add hi2 hi1', e1, add_comm]
    · have := integral_llr_add_sub_measure_univ_nonneg h1 hi1
      simpa using this
    · have := integral_llr_add_sub_measure_univ_nonneg h2 hi2
      simpa using this
  · have hi : ¬ Integrable (llr ρ (ν.prod π)) ρ := by
      intro hi
      apply hi2
      refine (hi.sub hi1').congr ?_
      filter_upwards [hllr] with p hp
      simp [hp]
    rw [klDiv_of_not_integrable hi, klDiv_of_not_integrable hi2, add_top]

/-- The relative entropy of product measures. -/
theorem klDiv_prod_prod {μ₁ ν₁ : Measure α} {μ₂ ν₂ : Measure β} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    klDiv (μ₁.prod μ₂) (ν₁.prod ν₂) = klDiv μ₁ ν₁ + klDiv μ₂ ν₂ := by
  have h1 := klDiv_prod_right_eq_add (ρ := μ₁.prod μ₂) (ν := ν₁) (π := ν₂)
  rw [Measure.map_fst_prod, measure_univ, one_smul] at h1
  rw [h1]
  congr 1
  have hswap : klDiv (μ₁.prod μ₂) (μ₁.prod ν₂) = klDiv (μ₂.prod μ₁) (ν₂.prod μ₁) := by
    refine le_antisymm ?_ ?_
    · have := klDiv_map_le (μ := μ₂.prod μ₁) (ν := ν₂.prod μ₁) (measurable_swap : Measurable (Prod.swap : β × α → α × β))
      rwa [Measure.prod_swap, Measure.prod_swap] at this
    · have := klDiv_map_le (μ := μ₁.prod μ₂) (ν := μ₁.prod ν₂) (measurable_swap : Measurable (Prod.swap : α × β → β × α))
      rwa [Measure.prod_swap, Measure.prod_swap] at this
  have h2 := klDiv_prod_right_eq_add (ρ := μ₂.prod μ₁) (ν := ν₂) (π := μ₁)
  rw [Measure.map_fst_prod, measure_univ, one_smul, klDiv_self, add_zero] at h2
  rw [hswap, h2]

end Chain

section Gibbs

variable {μ π : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure π]

/-- The Gibbs variational inequality. The event `E` has full measure for `μ`. -/
theorem integral_le_klDiv_add_log {g : α → ℝ} {E : Set α} (hE : MeasurableSet E) (hμE : μ Eᶜ = 0)
    (hg : Measurable g) (hkl : klDiv μ π ≠ ∞) (hgi : Integrable g μ)
    (hexp : IntegrableOn (fun x => Real.exp (g x)) E π) :
    ∫ x, g x ∂μ ≤ (klDiv μ π).toReal + Real.log (∫ x in E, Real.exp (g x) ∂π) := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 hkl
  have hkl' : (klDiv μ π).toReal = ∫ x, llr μ π x ∂μ := by
    rw [toReal_klDiv_of_measure_eq hac (by simp)]
  have hπE : 0 < π E := by
    rcases eq_or_ne (π E) 0 with h | h
    · have h1 : μ E = 0 := hac h
      have h2 : μ univ = 0 := by
        rw [← union_compl_self E]; exact measure_union_null h1 hμE
      simp at h2
    · exact pos_iff_ne_zero.2 h
  set Z := ∫ x in E, Real.exp (g x) ∂π with hZ
  have hZpos : 0 < Z := by
    rw [hZ, setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun x => (Real.exp_pos _).le) hexp]
    have : Function.support (fun x => Real.exp (g x)) = univ := by
      ext x; simp [Real.exp_ne_zero]
    rwa [this, univ_inter]
  have hfpos : ∀ᵐ x ∂μ, 0 < μ.rnDeriv π x := Measure.rnDeriv_pos hac
  have hflt : ∀ᵐ x ∂μ, μ.rnDeriv π x < ∞ := hac.ae_le (Measure.rnDeriv_lt_top _ _)
  -- the comparison function
  let k : α → ℝ := fun x => E.indicator (fun x => Real.exp (g x) / Z) x * ((μ.rnDeriv π x).toReal)⁻¹
  have hkmeas : Measurable k :=
    ((hg.exp.div_const Z).indicator hE).mul (Measure.measurable_rnDeriv μ π).ennreal_toReal.inv
  have hk0 : ∀ x, 0 ≤ k x := fun x => mul_nonneg
    (indicator_nonneg (fun x _ => by positivity) x) (inv_nonneg.2 ENNReal.toReal_nonneg)
  have hlin : ∫⁻ x, ENNReal.ofReal (k x) ∂μ ≤ 1 := by
    calc ∫⁻ x, ENNReal.ofReal (k x) ∂μ
        = ∫⁻ x, μ.rnDeriv π x * ENNReal.ofReal (k x) ∂π := by
          rw [lintegral_rnDeriv_mul hac hkmeas.ennreal_ofReal.aemeasurable]
      _ ≤ ∫⁻ x, E.indicator (fun x => ENNReal.ofReal (Real.exp (g x) / Z)) x ∂π := by
          refine lintegral_mono_ae ?_
          filter_upwards [Measure.rnDeriv_lt_top μ π] with x hx
          by_cases hxE : x ∈ E
          · simp only [k, indicator_of_mem hxE]
            rcases eq_or_ne (μ.rnDeriv π x) 0 with h0 | h0
            · simp [h0]
            · have hpos := ENNReal.toReal_pos h0 hx.ne
              calc μ.rnDeriv π x * ENNReal.ofReal (Real.exp (g x) / Z * ((μ.rnDeriv π x).toReal)⁻¹)
                  = ENNReal.ofReal ((μ.rnDeriv π x).toReal) *
                    ENNReal.ofReal (Real.exp (g x) / Z * ((μ.rnDeriv π x).toReal)⁻¹) := by
                      rw [ENNReal.ofReal_toReal hx.ne]
                _ = ENNReal.ofReal ((μ.rnDeriv π x).toReal *
                      (Real.exp (g x) / Z * ((μ.rnDeriv π x).toReal)⁻¹)) :=
                      (ENNReal.ofReal_mul hpos.le).symm
                _ ≤ _ := by
                      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
                      field_simp
          · simp [k, indicator_of_notMem hxE]
      _ = ∫⁻ x in E, ENNReal.ofReal (Real.exp (g x) / Z) ∂π := lintegral_indicator hE _
      _ = ENNReal.ofReal (∫ x in E, Real.exp (g x) / Z ∂π) := by
          rw [ofReal_integral_eq_lintegral_ofReal (hexp.div_const Z)
            (Eventually.of_forall fun x => by positivity)]
      _ = 1 := by
          rw [integral_div, ← hZ, div_self hZpos.ne', ENNReal.ofReal_one]
  have hki : Integrable k μ := by
    refine ⟨hkmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hk0)]
    exact hlin.trans_lt ENNReal.one_lt_top
  have hkle : ∫ x, k x ∂μ ≤ 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hk0) hkmeas.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hlin)
  have hpt : ∀ᵐ x ∂μ, g x - llr μ π x - Real.log Z ≤ k x - 1 := by
    have hE' : ∀ᵐ x ∂μ, x ∈ E := by rw [ae_iff]; exact hμE
    filter_upwards [hfpos, hflt, hE'] with x h1 h2 h3
    have hpos := ENNReal.toReal_pos h1.ne' h2.ne
    have hkx : k x = Real.exp (g x) / Z * ((μ.rnDeriv π x).toReal)⁻¹ := by
      simp [k, indicator_of_mem h3]
    have hkpos : 0 < k x := by rw [hkx]; positivity
    have hlog : Real.log (k x) = g x - Real.log Z - llr μ π x := by
      rw [hkx, Real.log_mul (by positivity) (by positivity), Real.log_div (Real.exp_pos _).ne' hZpos.ne',
        Real.log_exp, Real.log_inv]
      simp [llr]; ring
    have := Real.log_le_sub_one_of_pos hkpos
    linarith
  have hint2 : Integrable (fun x => g x - llr μ π x - Real.log Z) μ :=
    (hgi.sub hint).sub (integrable_const _)
  have hmain : ∫ x, (g x - llr μ π x - Real.log Z) ∂μ ≤ ∫ x, (k x - 1) ∂μ :=
    integral_mono_ae hint2 (hki.sub (integrable_const 1)) hpt
  have e1 : ∫ x, (g x - llr μ π x - Real.log Z) ∂μ
      = ∫ x, g x ∂μ - ∫ x, llr μ π x ∂μ - Real.log Z := by
    rw [integral_sub (f := fun x => g x - llr μ π x) (hgi.sub hint) (integrable_const _),
      integral_sub hgi hint]
    simp
  have e2 : ∫ x, (k x - 1) ∂μ = ∫ x, k x ∂μ - 1 := by
    rw [integral_sub hki (integrable_const 1)]; simp
  rw [e1, e2] at hmain
  rw [hkl']
  linarith

end Gibbs

section Mixture

variable {μ π : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure π]

/-- One component of a mixture. -/
lemma klDiv_component {ν : Measure α} [IsProbabilityMeasure ν] {p : ℝ} (hp : 0 < p)
    (hle : ENNReal.ofReal p • ν ≤ μ) (hkl : klDiv μ π ≠ ∞) :
    klDiv ν π ≠ ∞ ∧ (klDiv ν π).toReal ≤ -Real.log p + ∫ x, llr μ π x ∂ν := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 hkl
  have hp' : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have hνμ : ν ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    have h1 : (ENNReal.ofReal p • ν) s ≤ 0 := (hle s).trans h0.le
    simpa [hp'] using h1
  have hνπ := hνμ.trans hac
  have hbound : ∀ᵐ x ∂μ, ν.rnDeriv μ x ≤ ENNReal.ofReal p⁻¹ := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv ν μ) fun s hs _ => ?_
    rw [Measure.setLIntegral_rnDeriv hνμ, setLIntegral_const]
    have h1 : ENNReal.ofReal p * ν s ≤ μ s := by simpa using hle s
    calc ν s = ENNReal.ofReal p⁻¹ * (ENNReal.ofReal p * ν s) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hp.ne']; simp
      _ ≤ ENNReal.ofReal p⁻¹ * μ s := by gcongr
  have hint1 : Integrable (llr ν μ) ν := by
    rw [← integrable_klFun_rnDeriv_iff hνμ]
    obtain ⟨C, hC⟩ : ∃ C, ∀ x ∈ Icc (0:ℝ) p⁻¹, ‖klFun x‖ ≤ C :=
      isCompact_Icc.exists_bound_of_continuousOn continuous_klFun.continuousOn
    refine Integrable.of_bound
      ((measurable_klFun.comp (Measure.measurable_rnDeriv ν μ).ennreal_toReal).aestronglyMeasurable) C ?_
    filter_upwards [hbound] with x hx
    exact hC _ ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal (by positivity) hx⟩
  have hint2 : Integrable (llr μ π) ν := by
    have h1 : Integrable (llr μ π) (ENNReal.ofReal p • ν) := hint.mono_measure hle
    exact (integrable_smul_measure hp' ENNReal.ofReal_ne_top).1 h1
  have hsum : llr ν π =ᵐ[ν] fun x => llr ν μ x + llr μ π x := by
    have h1 := Measure.rnDeriv_mul_rnDeriv (κ := π) hνμ
    filter_upwards [hνπ.ae_le h1, Measure.rnDeriv_pos hνμ, hνμ.ae_le (Measure.rnDeriv_lt_top ν μ),
      hνμ.ae_le (Measure.rnDeriv_pos hac), hνπ.ae_le (Measure.rnDeriv_lt_top μ π)] with x p1 p2 p3 p4 p5
    simp only [llr]
    rw [← p1, Pi.mul_apply, ENNReal.toReal_mul,
      Real.log_mul (ENNReal.toReal_pos p2.ne' p3.ne).ne' (ENNReal.toReal_pos p4.ne' p5.ne).ne']
  have hint3 : Integrable (llr ν π) ν := (hint1.add hint2).congr hsum.symm
  refine ⟨klDiv_ne_top hνπ hint3, ?_⟩
  rw [toReal_klDiv_of_measure_eq hνπ (by simp), integral_congr_ae hsum, integral_add hint1 hint2]
  gcongr
  have h1 : ∀ᵐ x ∂ν, llr ν μ x ≤ -Real.log p := by
    filter_upwards [hνμ.ae_le hbound, Measure.rnDeriv_pos hνμ, hνμ.ae_le (Measure.rnDeriv_lt_top ν μ)]
      with x p1 p2 p3
    rw [← Real.log_inv]
    exact Real.log_le_log (ENNReal.toReal_pos p2.ne' p3.ne)
      (ENNReal.toReal_le_of_le_ofReal (by positivity) p1)
  calc ∫ x, llr ν μ x ∂ν ≤ ∫ _x, -Real.log p ∂ν := integral_mono_ae hint1 (integrable_const _) h1
    _ = -Real.log p := by simp

end Mixture

end VdW
