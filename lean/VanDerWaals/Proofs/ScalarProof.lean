-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.Scalar

/-!
# Proof of the scalar theory

The maximizers of `μ ρ + α ρ² / 2 - a(ρ)`, the gaps between them, and how the gaps grow with `α`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace VdW

variable {a : ℝ → EReal} {R : ℝ}

/-- `ρ` maximizes `μ ρ + α ρ² / 2 - a(ρ)`. -/
def Mx (a : ℝ → EReal) (α μ ρ : ℝ) : Prop :=
  a ρ < ⊤ ∧ ∀ σ, a σ < ⊤ →
    (a ρ).toReal - μ * ρ - α / 2 * ρ ^ 2 ≤ (a σ).toReal - μ * σ - α / 2 * σ ^ 2

/-- `ρ₁` is the smallest and `ρ₂` the largest maximizer. -/
def GapAt (a : ℝ → EReal) (α μ ρ₁ ρ₂ : ℝ) : Prop :=
  IsLeast {ρ | Mx a α μ ρ} ρ₁ ∧ IsGreatest {ρ | Mx a α μ ρ} ρ₂

namespace Admissible

/-- A finite value of `a` is the coercion of its real part. -/
lemma coe_toReal (h : Admissible a R) {ρ : ℝ} (hρ : a ρ < ⊤) : ((a ρ).toReal : EReal) = a ρ :=
  EReal.coe_toReal hρ.ne (h.ne_bot ρ)

/-- `a` is finite only on `[0, R]`. -/
lemma mem_Icc (h : Admissible a R) {ρ : ℝ} (hρ : a ρ < ⊤) : ρ ∈ Icc 0 R := by
  constructor
  · by_contra hc
    exact hρ.ne (h.top_left ρ (not_le.1 hc))
  · by_contra hc
    exact hρ.ne (h.top_right ρ (not_le.1 hc))

/-- `a(0)` is finite. -/
lemma zero_lt (h : Admissible a R) : a 0 < ⊤ := by
  rw [h.zero]; exact EReal.zero_lt_top

/-- The maximizers, written with inequalities in the extended reals. -/
lemma mx_iff (h : Admissible a R) {α μ ρ : ℝ} : Mx a α μ ρ ↔ ∀ σ, a σ < ⊤ →
    a ρ ≤ (((a σ).toReal + μ * ρ + α / 2 * ρ ^ 2 - μ * σ - α / 2 * σ ^ 2 : ℝ) : EReal) := by
  constructor
  · rintro ⟨h1, h2⟩ σ hσ
    rw [← h.coe_toReal h1, EReal.coe_le_coe_iff]
    linarith [h2 σ hσ]
  · intro H
    have h1 : a ρ < ⊤ := (H 0 h.zero_lt).trans_lt (EReal.coe_lt_top _)
    refine ⟨h1, fun σ hσ => ?_⟩
    have h2 := H σ hσ
    rw [← h.coe_toReal h1, EReal.coe_le_coe_iff] at h2
    linarith

/-- The graph of the maximizers is closed. -/
lemma isClosed_mx (h : Admissible a R) (α : ℝ) : IsClosed {p : ℝ × ℝ | Mx a α p.1 p.2} := by
  have h1 : {p : ℝ × ℝ | Mx a α p.1 p.2} = ⋂ σ : ℝ, ⋂ _ : a σ < ⊤, {p : ℝ × ℝ | a p.2 ≤
      (((a σ).toReal + p.1 * p.2 + α / 2 * p.2 ^ 2 - p.1 * σ - α / 2 * σ ^ 2 : ℝ) : EReal)} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter]
    exact h.mx_iff
  rw [h1]
  refine isClosed_iInter fun σ => isClosed_iInter fun _ => ?_
  have h2 : Continuous fun p : ℝ × ℝ => ((p.2, (((a σ).toReal + p.1 * p.2 + α / 2 * p.2 ^ 2
      - p.1 * σ - α / 2 * σ ^ 2 : ℝ) : EReal)) : ℝ × EReal) :=
    continuous_snd.prodMk (continuous_coe_real_ereal.comp (by fun_prop))
  exact h.lsc.isClosed_epigraph.preimage h2

/-- The set of all `μ` that have a maximizer in a given closed set is closed. -/
lemma isClosed_proj (h : Admissible a R) (α : ℝ) {C : Set ℝ} (hC : IsClosed C) :
    IsClosed {μ : ℝ | ∃ ρ ∈ C, Mx a α μ ρ} := by
  have h1 : IsClosed {p : ℝ × Icc 0 R | (p.2 : ℝ) ∈ C ∧ Mx a α p.1 p.2} := by
    have h0 : IsClosed {p : ℝ × Icc 0 R | (p.2 : ℝ) ∈ C} :=
      hC.preimage (f := fun p : ℝ × Icc 0 R => (p.2 : ℝ)) (by fun_prop)
    have h0' : IsClosed {p : ℝ × Icc 0 R | Mx a α p.1 p.2} :=
      (h.isClosed_mx α).preimage (f := fun p : ℝ × Icc 0 R => ((p.1, (p.2 : ℝ)) : ℝ × ℝ))
        (by fun_prop)
    have e : {p : ℝ × Icc 0 R | (p.2 : ℝ) ∈ C ∧ Mx a α p.1 p.2} =
        {p : ℝ × Icc 0 R | (p.2 : ℝ) ∈ C} ∩ {p : ℝ × Icc 0 R | Mx a α p.1 p.2} := by
      ext p; exact Iff.rfl
    rw [e]
    exact h0.inter h0'
  have h2 := isClosedMap_fst_of_compactSpace _ h1
  convert h2 using 1
  ext μ
  constructor
  · rintro ⟨ρ, hρ, hM⟩
    exact ⟨(μ, ⟨ρ, h.mem_Icc hM.1⟩), ⟨hρ, hM⟩, rfl⟩
  · rintro ⟨⟨μ', ρ⟩, ⟨hρ, hM⟩, rfl⟩
    exact ⟨ρ, hρ, hM⟩

/-- There is a maximizer. -/
lemma exists_mx (h : Admissible a R) (α μ : ℝ) : ∃ ρ, Mx a α μ ρ := by
  have hl : LowerSemicontinuous fun ρ : ℝ => a ρ + ((-(μ * ρ) - α / 2 * ρ ^ 2 : ℝ) : EReal) := by
    refine h.lsc.add' (Continuous.lowerSemicontinuous
      (continuous_coe_real_ereal.comp (by fun_prop))) fun x => ?_
    exact EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  obtain ⟨ρ, hρ, hm⟩ := (hl.lowerSemicontinuousOn (Icc 0 R)).exists_isMinOn
    (nonempty_Icc.2 h.pos.le) isCompact_Icc
  refine ⟨ρ, h.mx_iff.2 fun σ hσ => ?_⟩
  have h1 : a ρ + ((-(μ * ρ) - α / 2 * ρ ^ 2 : ℝ) : EReal)
      ≤ a σ + ((-(μ * σ) - α / 2 * σ ^ 2 : ℝ) : EReal) := hm (h.mem_Icc hσ)
  have h2 : a ρ < ⊤ := by
    by_contra hc
    rw [not_lt_top_iff.1 hc, EReal.top_add_coe, ← h.coe_toReal hσ, ← EReal.coe_add] at h1
    exact absurd h1 (not_le.2 (EReal.coe_lt_top _))
  rw [← h.coe_toReal h2, ← h.coe_toReal hσ, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at h1
  rw [← h.coe_toReal h2, EReal.coe_le_coe_iff]
  linarith

/-- The set of maximizers is compact. -/
lemma isCompact_mx (h : Admissible a R) (α μ : ℝ) : IsCompact {ρ | Mx a α μ ρ} := by
  refine isCompact_Icc.of_isClosed_subset ?_ fun ρ hρ => h.mem_Icc hρ.1
  exact (h.isClosed_mx α).preimage (f := fun ρ : ℝ => ((μ, ρ) : ℝ × ℝ)) (by fun_prop)

/-- The smallest and the largest maximizer exist. -/
lemma exists_gapAt (h : Admissible a R) (α μ : ℝ) : ∃ ρ₁ ρ₂, GapAt a α μ ρ₁ ρ₂ := by
  obtain ⟨ρ₁, h1⟩ := (h.isCompact_mx α μ).exists_isLeast (h.exists_mx α μ)
  obtain ⟨ρ₂, h2⟩ := (h.isCompact_mx α μ).exists_isGreatest (h.exists_mx α μ)
  exact ⟨ρ₁, ρ₂, h1, h2⟩

/-- The value of `pv` at a maximizer. -/
lemma pv_eq (h : Admissible a R) {α μ ρ : ℝ} (hM : Mx a α μ ρ) :
    pv a α μ = μ * ρ + α / 2 * ρ ^ 2 - (a ρ).toReal := by
  refine IsGreatest.csSup_eq ⟨⟨ρ, hM.1, rfl⟩, ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩
  have := hM.2 σ hσ
  simp only
  linarith

/-- `μ ρ + α ρ² / 2 - a(ρ) ≤ pv(μ)`. -/
lemma le_pv (h : Admissible a R) (α μ : ℝ) {σ : ℝ} (hσ : a σ < ⊤) :
    μ * σ + α / 2 * σ ^ 2 - (a σ).toReal ≤ pv a α μ := by
  obtain ⟨ρ, hM⟩ := h.exists_mx α μ
  rw [h.pv_eq hM]
  linarith [hM.2 σ hσ]

/-- `W` at a point where `a` is finite. -/
lemma Wv_coe (h : Admissible a R) (α μ : ℝ) {σ : ℝ} (hσ : a σ < ⊤) :
    Wv a α μ σ = (((a σ).toReal - (μ * σ + α / 2 * σ ^ 2) + pv a α μ : ℝ) : EReal) := by
  rw [Wv]
  nth_rewrite 1 [← h.coe_toReal hσ]
  rw [← EReal.coe_add]
  congr 1
  ring

/-- `W` is `+∞` where `a` is. -/
lemma Wv_top {α μ σ : ℝ} (hσ : ¬ a σ < ⊤) : Wv a α μ σ = ⊤ := by
  rw [Wv, not_lt_top_iff.1 hσ, EReal.top_add_coe]

/-- `W ≥ 0`. -/
lemma Wv_nonneg (h : Admissible a R) (α μ σ : ℝ) : 0 ≤ Wv a α μ σ := by
  by_cases hσ : a σ < ⊤
  · rw [h.Wv_coe α μ hσ, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    linarith [h.le_pv α μ hσ]
  · rw [Wv_top hσ]; exact le_top

/-- The zeros of `W` are the maximizers. -/
lemma zeros_eq (h : Admissible a R) (α μ : ℝ) : {ρ | Wv a α μ ρ = 0} = {ρ | Mx a α μ ρ} := by
  ext ρ
  simp only [mem_ofPred_eq]
  by_cases hρ : a ρ < ⊤
  · rw [h.Wv_coe α μ hρ, ← EReal.coe_zero, EReal.coe_eq_coe_iff]
    constructor
    · intro h0
      exact ⟨hρ, fun σ hσ => by linarith [h.le_pv α μ hσ]⟩
    · intro hM
      rw [h.pv_eq hM]; ring
  · rw [Wv_top hρ]
    exact ⟨fun h0 => absurd h0 (by simp), fun hM => absurd hM.1 hρ⟩

end Admissible

/-- The maximizers increase with `μ`. -/
lemma Mx.mono {α μ μ' ρ ρ' : ℝ} (hM : Mx a α μ ρ) (hM' : Mx a α μ' ρ') (hμ : μ < μ') : ρ ≤ ρ' := by
  have h1 := hM.2 ρ' hM'.1
  have h2 := hM'.2 ρ hM.1
  by_contra hc
  nlinarith [mul_pos (sub_pos.2 hμ) (sub_pos.2 (not_le.1 hc))]

namespace Admissible

/-- Two different maximizers make a kink. -/
lemma not_differentiable (h : Admissible a R) {α μ ρ₁ ρ₂ : ℝ} (h1 : Mx a α μ ρ₁) (h2 : Mx a α μ ρ₂)
    (hne : ρ₁ ≠ ρ₂) : ¬ DifferentiableAt ℝ (pv a α) μ := by
  intro hd
  have key : ∀ ρ, Mx a α μ ρ → deriv (pv a α) μ = ρ := by
    intro ρ hM
    have hmin : IsLocalMin (fun ν => pv a α ν - ν * ρ) μ := by
      refine Eventually.of_forall fun ν => ?_
      have h3 := h.le_pv α ν hM.1
      have h4 := h.pv_eq hM
      simp only
      linarith
    have hder : HasDerivAt (fun ν => pv a α ν - ν * ρ) (deriv (pv a α) μ - 1 * ρ) μ :=
      hd.hasDerivAt.sub ((hasDerivAt_id μ).mul_const ρ)
    linarith [hmin.hasDerivAt_eq_zero hder]
  exact hne ((key _ h1).symm.trans (key _ h2))

/-- If there is only one maximizer, then `pv` is differentiable. -/
lemma differentiable_of_unique (h : Admissible a R) {α μ ρ : ℝ} (hM : Mx a α μ ρ)
    (hu : ∀ σ, Mx a α μ σ → σ = ρ) : DifferentiableAt ℝ (pv a α) μ := by
  have hd : HasDerivAt (pv a α) ρ μ := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hC : IsClosed {σ : ℝ | ε ≤ |σ - ρ|} := isClosed_le continuous_const (by fun_prop)
    have hev := (h.isClosed_proj α hC).isOpen_compl.mem_nhds (x := μ) (by
      rintro ⟨σ, hσ, hMσ⟩
      rw [hu σ hMσ] at hσ
      simp only [mem_ofPred_eq, sub_self, abs_zero] at hσ
      linarith)
    filter_upwards [hev] with ν hν
    obtain ⟨σ, hσ⟩ := h.exists_mx α ν
    have h1 : |σ - ρ| < ε := by
      by_contra hc
      exact hν ⟨σ, not_lt.1 hc, hσ⟩
    have h2 := h.le_pv α ν hM.1
    have h3 := h.pv_eq hM
    have h4 := h.le_pv α μ hσ.1
    have h5 := h.pv_eq hσ
    have h6 : 0 ≤ pv a α ν - pv a α μ - (ν - μ) * ρ := by linarith
    have h7 : pv a α ν - pv a α μ - (ν - μ) * ρ ≤ (ν - μ) * (σ - ρ) := by linarith
    rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h6]
    calc _ ≤ (ν - μ) * (σ - ρ) := h7
      _ ≤ |(ν - μ) * (σ - ρ)| := le_abs_self _
      _ = |σ - ρ| * |ν - μ| := by rw [abs_mul, mul_comm]
      _ ≤ ε * |ν - μ| := mul_le_mul_of_nonneg_right h1.le (abs_nonneg _)
  exact hd.differentiableAt

/-- A kink with its densities is the same as two different extreme maximizers. -/
lemma kinkWith_iff (h : Admissible a R) {α μ ρ₁ ρ₂ : ℝ} :
    KinkWith a α μ ρ₁ ρ₂ ↔ GapAt a α μ ρ₁ ρ₂ ∧ ρ₁ < ρ₂ := by
  constructor
  · rintro ⟨hk, h1, h2⟩
    rw [h.zeros_eq] at h1 h2
    refine ⟨⟨h1, h2⟩, lt_of_le_of_ne (h1.2 h2.1) fun he => hk ?_⟩
    refine h.differentiable_of_unique h1.1 fun σ hσ => le_antisymm ?_ (h1.2 hσ)
    rw [he]; exact h2.2 hσ
  · rintro ⟨⟨h1, h2⟩, hlt⟩
    refine ⟨h.not_differentiable h1.1 h2.1 hlt.ne, ?_, ?_⟩ <;> rw [h.zeros_eq]
    exacts [h1, h2]

/-- Every kink has its two densities. -/
lemma exists_gap_of_kink (h : Admissible a R) {α μ : ℝ} (hk : ¬ DifferentiableAt ℝ (pv a α) μ) :
    ∃ ρ₁ ρ₂, GapAt a α μ ρ₁ ρ₂ ∧ ρ₁ < ρ₂ := by
  obtain ⟨ρ₁, ρ₂, h1, h2⟩ := h.exists_gapAt α μ
  refine ⟨ρ₁, ρ₂, ⟨h1, h2⟩, lt_of_le_of_ne (h1.2 h2.1) fun he => hk ?_⟩
  refine h.differentiable_of_unique h1.1 fun σ hσ => le_antisymm ?_ (h1.2 hσ)
  rw [he]; exact h2.2 hσ

end Admissible

/-- A kink has two different densities, both in `[0, R]`, and `W ≥ 0`. -/
theorem scalarBasic : ScalarBasic := by
  intro a R h α μ ρ₁ ρ₂ hk
  obtain ⟨⟨h1, h2⟩, hlt⟩ := h.kinkWith_iff.1 hk
  exact ⟨(h.mem_Icc h1.1.1).1, hlt, (h.mem_Icc h2.1.1).2, h.Wv_nonneg α μ⟩

namespace Admissible

/-- `a` is bounded from below. -/
lemma exists_lower (h : Admissible a R) : ∃ C, ∀ ρ, a ρ < ⊤ → C ≤ (a ρ).toReal := by
  obtain ⟨ρ, hM⟩ := h.exists_mx 0 0
  refine ⟨(a ρ).toReal, fun σ hσ => ?_⟩
  have := hM.2 σ hσ
  linarith

/-- For every density `q` inside of `(0, R)` there is a `μ` with maximizers on both sides of `q`. -/
lemma crossing (h : Admissible a R) (α : ℝ) {q : ℝ} (hq : q ∈ Ioo 0 R) :
    ∃ μ σ₁ σ₂, Mx a α μ σ₁ ∧ Mx a α μ σ₂ ∧ σ₁ ≤ q ∧ q ≤ σ₂ := by
  obtain ⟨C, hC⟩ := h.exists_lower
  have hRsq : ∀ σ ∈ Icc 0 R, -(|α| * R ^ 2) ≤ α / 2 * σ ^ 2 ∧ α / 2 * σ ^ 2 ≤ |α| * R ^ 2 := by
    intro σ hσ
    have h1 : σ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hσ.1 hσ.2 2
    have h2 : |α / 2 * σ ^ 2| ≤ |α| * R ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg σ), abs_div, abs_two]
      have := abs_nonneg α
      have := mul_le_mul_of_nonneg_left h1 this
      nlinarith [sq_nonneg σ, mul_nonneg (abs_nonneg α) (sq_nonneg σ)]
    exact abs_le.1 h2
  have hS : ∃ μ, ∃ σ ∈ Iic q, Mx a α μ σ := by
    refine ⟨-((|α| * R ^ 2 + |C| + 1) / q), ?_⟩
    obtain ⟨σ, hσ⟩ := h.exists_mx α (-((|α| * R ^ 2 + |C| + 1) / q))
    refine ⟨σ, ?_, hσ⟩
    by_contra hc
    have hc : q < σ := not_le.1 hc
    have h0 := hσ.2 0 h.zero_lt
    rw [h.zero, EReal.toReal_zero] at h0
    have h1 := (hRsq σ (h.mem_Icc hσ.1)).2
    have h2 := hC σ hσ.1
    have h3 : |α| * R ^ 2 + |C| + 1 ≤ (|α| * R ^ 2 + |C| + 1) / q * σ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hq.1]
      exact mul_le_mul_of_nonneg_left hc.le (by positivity)
    have h4 := neg_abs_le C
    linarith
  have hT : ∃ μ, ∃ σ ∈ Ici q, Mx a α μ σ := by
    obtain ⟨p, hp1, hp2⟩ := exists_between hq.2
    have hp : a p < ⊤ := h.finite p (hq.1.trans hp1).le hp2
    have hpq : 0 < p - q := sub_pos.2 hp1
    set B := 2 * (|α| * R ^ 2) + |C| + |(a p).toReal| + 1 with hB
    have hB0 : 0 ≤ B := by positivity
    refine ⟨B / (p - q), ?_⟩
    obtain ⟨σ, hσ⟩ := h.exists_mx α (B / (p - q))
    refine ⟨σ, ?_, hσ⟩
    by_contra hc
    have hc : σ < q := not_le.1 hc
    have h0 := hσ.2 p hp
    have h1 := (hRsq σ (h.mem_Icc hσ.1)).2
    have h1' := (hRsq p (h.mem_Icc hp)).1
    have h2 := hC σ hσ.1
    have h3 : B ≤ B / (p - q) * (p - σ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hpq]
      exact mul_le_mul_of_nonneg_left (by linarith) hB0
    have h4 := neg_abs_le C
    have h5 := le_abs_self (a p).toReal
    have h6 : B / (p - q) * (p - σ) = B / (p - q) * p - B / (p - q) * σ := by ring
    linarith
  have hconn := isPreconnected_closed_iff.1 (isPreconnected_univ (α := ℝ)) _ _
    (h.isClosed_proj α (isClosed_Iic (a := q))) (h.isClosed_proj α (isClosed_Ici (a := q)))
    (fun μ _ => by
      obtain ⟨σ, hσ⟩ := h.exists_mx α μ
      rcases le_total σ q with hl | hl
      · exact Or.inl ⟨σ, hl, hσ⟩
      · exact Or.inr ⟨σ, hl, hσ⟩)
    (by obtain ⟨μ, hμ⟩ := hS; exact ⟨μ, mem_univ _, hμ⟩)
    (by obtain ⟨μ, hμ⟩ := hT; exact ⟨μ, mem_univ _, hμ⟩)
  obtain ⟨μ, -, ⟨σ₁, h1, h1'⟩, ⟨σ₂, h2, h2'⟩⟩ := hconn
  exact ⟨μ, σ₁, σ₂, h1', h2', h1, h2⟩

end Admissible

/-- A maximizer for a larger `α` is never strictly between two maximizers for the same `μ`. -/
lemma Mx.not_between {α α' μ μ' ρ₁ ρ₂ σ : ℝ} (hα : α < α') (h1 : Mx a α μ ρ₁) (h2 : Mx a α μ ρ₂)
    (hσ : Mx a α' μ' σ) (h3 : ρ₁ < σ) (h4 : σ < ρ₂) : False := by
  have e1 := hσ.2 ρ₁ h1.1
  have e2 := hσ.2 ρ₂ h2.1
  have e3 := h1.2 σ hσ.1
  have e4 := h2.2 σ hσ.1
  have k1 : (μ' - μ) * (ρ₁ - σ) + (α' - α) / 2 * (ρ₁ ^ 2 - σ ^ 2) ≤ 0 := by linarith
  have k2 : (μ' - μ) * (ρ₂ - σ) + (α' - α) / 2 * (ρ₂ ^ 2 - σ ^ 2) ≤ 0 := by linarith
  have k3 := mul_le_mul_of_nonneg_left k1 (sub_pos.2 h4).le
  have k4 := mul_le_mul_of_nonneg_left k2 (sub_pos.2 h3).le
  have k5 : 0 < (α' - α) / 2 * ((ρ₂ - σ) * (σ - ρ₁) * (ρ₂ - ρ₁)) :=
    mul_pos (by linarith) (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
  have k6 : (ρ₂ - σ) * ((μ' - μ) * (ρ₁ - σ) + (α' - α) / 2 * (ρ₁ ^ 2 - σ ^ 2)) +
      (σ - ρ₁) * ((μ' - μ) * (ρ₂ - σ) + (α' - α) / 2 * (ρ₂ ^ 2 - σ ^ 2)) =
      (α' - α) / 2 * ((ρ₂ - σ) * (σ - ρ₁) * (ρ₂ - ρ₁)) := by ring
  linarith

/-- For one `α` there is at most one gap around `q`. -/
lemma GapAt.unique {α μ μ' ρ₁ ρ₂ ρ₁' ρ₂' q : ℝ} (hg : GapAt a α μ ρ₁ ρ₂) (h1 : ρ₁ < q) (h2 : q < ρ₂)
    (hg' : GapAt a α μ' ρ₁' ρ₂') (h1' : ρ₁' < q) (h2' : q < ρ₂') : ρ₁ = ρ₁' ∧ ρ₂ = ρ₂' := by
  rcases lt_trichotomy μ μ' with hl | rfl | hl
  · have := Mx.mono hg.2.1 hg'.1.1 hl
    linarith
  · exact ⟨hg.1.unique hg'.1, hg.2.unique hg'.2⟩
  · have := Mx.mono hg'.2.1 hg.1.1 hl
    linarith

namespace Admissible

/-- The gap around `q` grows with `α`. -/
lemma growth (h : Admissible a R) {α α' μ ρ₁ ρ₂ q : ℝ} (hα : α < α') (hg : GapAt a α μ ρ₁ ρ₂)
    (h1 : ρ₁ < q) (h2 : q < ρ₂) :
    ∃ μ' ρ₁' ρ₂', GapAt a α' μ' ρ₁' ρ₂' ∧ ρ₁' ≤ ρ₁ ∧ ρ₂ ≤ ρ₂' := by
  have hq : q ∈ Ioo 0 R :=
    ⟨(h.mem_Icc hg.1.1.1).1.trans_lt h1, h2.trans_le (h.mem_Icc hg.2.1.1).2⟩
  obtain ⟨μ', σ₁, σ₂, hσ₁, hσ₂, hl, hr⟩ := h.crossing α' hq
  obtain ⟨ρ₁', ρ₂', hg'⟩ := h.exists_gapAt α' μ'
  refine ⟨μ', ρ₁', ρ₂', hg', (hg'.1.2 hσ₁).trans ?_, le_trans ?_ (hg'.2.2 hσ₂)⟩
  · by_contra hc
    exact Mx.not_between hα hg.1.1 hg.2.1 hσ₁ (not_le.1 hc) (hl.trans_lt h2)
  · by_contra hc
    exact Mx.not_between hα hg.1.1 hg.2.1 hσ₂ (h1.trans_le hr) (not_le.1 hc)

/-- The two ends of the gap around `q` as monotone functions of `α`; both are `q` if there is no gap. -/
lemma exists_ends (h : Admissible a R) (q : ℝ) : ∃ e₁ e₂ : ℝ → ℝ, Antitone e₁ ∧ Monotone e₂ ∧
    (∀ α, e₁ α < q → ∃ μ, GapAt a α μ (e₁ α) (e₂ α) ∧ q < e₂ α) ∧
    ∀ α μ ρ₁ ρ₂, GapAt a α μ ρ₁ ρ₂ → ρ₁ < q → q < ρ₂ → e₁ α = ρ₁ ∧ e₂ α = ρ₂ := by
  have H : ∀ α, ∃ x y, (∃ μ, GapAt a α μ x y ∧ x < q ∧ q < y) ∨
      (x = q ∧ y = q ∧ ∀ μ ρ₁ ρ₂, GapAt a α μ ρ₁ ρ₂ → ρ₁ < q → ¬ q < ρ₂) := by
    intro α
    by_cases hc : ∃ μ ρ₁ ρ₂, GapAt a α μ ρ₁ ρ₂ ∧ ρ₁ < q ∧ q < ρ₂
    · obtain ⟨μ, ρ₁, ρ₂, hg⟩ := hc
      exact ⟨ρ₁, ρ₂, Or.inl ⟨μ, hg⟩⟩
    · exact ⟨q, q, Or.inr ⟨rfl, rfl, fun μ ρ₁ ρ₂ hg h1 h2 => hc ⟨μ, ρ₁, ρ₂, hg, h1, h2⟩⟩⟩
  choose e₁ e₂ He using H
  have huniq : ∀ α μ ρ₁ ρ₂, GapAt a α μ ρ₁ ρ₂ → ρ₁ < q → q < ρ₂ → e₁ α = ρ₁ ∧ e₂ α = ρ₂ := by
    intro α μ ρ₁ ρ₂ hg h1 h2
    rcases He α with ⟨ν, hg', h1', h2'⟩ | ⟨-, -, hn⟩
    · exact hg'.unique h1' h2' hg h1 h2
    · exact absurd h2 (hn μ ρ₁ ρ₂ hg h1)
  have hle : ∀ α, e₁ α ≤ q ∧ q ≤ e₂ α := by
    intro α
    rcases He α with ⟨ν, -, h1', h2'⟩ | ⟨h1', h2', -⟩
    · exact ⟨h1'.le, h2'.le⟩
    · exact ⟨h1'.le, h2'.ge⟩
  have hmono : ∀ α α', α ≤ α' → e₁ α' ≤ e₁ α ∧ e₂ α ≤ e₂ α' := by
    intro α α' hα
    rcases hα.eq_or_lt with rfl | hα
    · exact ⟨le_rfl, le_rfl⟩
    rcases He α with ⟨ν, hg, h1, h2⟩ | ⟨h1, h2, -⟩
    · obtain ⟨μ', ρ₁', ρ₂', hg', h1', h2'⟩ := h.growth hα hg h1 h2
      obtain ⟨e, e'⟩ := huniq α' μ' ρ₁' ρ₂' hg' (h1'.trans_lt h1) (h2.trans_le h2')
      rw [e, e']
      exact ⟨h1', h2'⟩
    · rw [h1, h2]; exact hle α'
  refine ⟨e₁, e₂, fun _ _ hα => (hmono _ _ hα).1, fun _ _ hα => (hmono _ _ hα).2, ?_, huniq⟩
  intro α hα
  rcases He α with ⟨ν, hg, h1, h2⟩ | ⟨h1, h2, -⟩
  · exact ⟨ν, hg, h2⟩
  · exact absurd hα h1.ge.not_gt

end Admissible

/-- For `α'` near `α` there is a gap whose ends differ from `ρ₁, ρ₂` by at most `L |α' - α|`, and it is larger
for larger `α'`. -/
def StableGap (a : ℝ → EReal) (α ρ₁ ρ₂ : ℝ) : Prop :=
  ∃ L > 0, ∃ s₀ > 0, ∀ α' : ℝ, |α' - α| ≤ s₀ → ∃ μ' ρ₁' ρ₂', GapAt a α' μ' ρ₁' ρ₂' ∧ ρ₁' < ρ₂' ∧
    |ρ₁' - ρ₁| ≤ L * |α' - α| ∧ |ρ₂' - ρ₂| ≤ L * |α' - α| ∧ (α ≤ α' → ρ₁' ≤ ρ₁ ∧ ρ₂ ≤ ρ₂')

namespace Admissible

/-- At almost every `α` all gaps are stable. -/
lemma ae_stable (h : Admissible a R) : ∀ᵐ α : ℝ, ∀ μ ρ₁ ρ₂, GapAt a α μ ρ₁ ρ₂ → ρ₁ < ρ₂ →
    StableGap a α ρ₁ ρ₂ := by
  choose e₁ e₂ hanti hmono hgap huniq using h.exists_ends
  have h1 : ∀ᵐ α : ℝ, ∀ q : ℚ, DifferentiableAt ℝ (e₁ q) α ∧ DifferentiableAt ℝ (e₂ q) α := by
    rw [ae_all_iff]
    intro q
    filter_upwards [(hanti q).neg.ae_differentiableAt, (hmono q).ae_differentiableAt] with α h1 h2
    exact ⟨by simpa using h1.neg, h2⟩
  filter_upwards [h1] with α hα μ ρ₁ ρ₂ hg hlt
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  obtain ⟨hd1, hd2⟩ := hα q
  obtain ⟨E1, E2⟩ := huniq q α μ ρ₁ ρ₂ hg hq1 hq2
  obtain ⟨L₁, hL₁, hO₁⟩ := hd1.isBigO_sub.exists_pos
  obtain ⟨L₂, hL₂, hO₂⟩ := hd2.isBigO_sub.exists_pos
  have hc : ∀ᶠ α' in 𝓝 α, e₁ q α' < q :=
    hd1.continuousAt.eventually (gt_mem_nhds (by rw [E1]; exact hq1))
  obtain ⟨s, hs, hball⟩ := Metric.eventually_nhds_iff.1 (hO₁.bound.and (hO₂.bound.and hc))
  refine ⟨max L₁ L₂, lt_max_of_lt_left hL₁, s / 2, half_pos hs, fun α' hα' => ?_⟩
  obtain ⟨b1, b2, b3⟩ := hball (y := α') (by rw [Real.dist_eq]; linarith)
  obtain ⟨μ', hg', hq'⟩ := hgap q α' b3
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at b1 b2
  rw [E1] at b1
  rw [E2] at b2
  refine ⟨μ', e₁ q α', e₂ q α', hg', b3.trans hq', b1.trans ?_, b2.trans ?_, fun hle => ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  · rw [← E1, ← E2]
    exact ⟨hanti q hle, hmono q hle⟩

end Admissible

/-- The bound outside of the gap: `y` is a maximizer for `α + s`, strictly between `x` and the maximizer `z` for `α`. -/
lemma outer_bound {α s μ μ' x y z : ℝ} (hx : a x < ⊤) (hy : Mx a (α + s) μ' y) (hz : Mx a α μ z)
    (hb : 0 < (y - x) * (z - y)) :
    s / 2 * ((y - x) * (z - x)) ≤ ((a x).toReal - μ * x - α / 2 * x ^ 2)
      - ((a z).toReal - μ * z - α / 2 * z ^ 2) := by
  have e1 := hy.2 x hx
  have e2 := hy.2 z hz.1
  have e3 := hz.2 y hy.1
  have k1 : (μ' - μ) * (y - z) + s / 2 * (y ^ 2 - z ^ 2) ≥ 0 := by linarith
  have k2 : (a z).toReal - μ * z - α / 2 * z ^ 2 + (μ' - μ) * (x - y) + s / 2 * (x ^ 2 - y ^ 2)
      ≤ (a x).toReal - μ * x - α / 2 * x ^ 2 := by linarith
  have k3 : s / 2 * ((y - x) * (z - x)) ≤ (μ' - μ) * (x - y) + s / 2 * (x ^ 2 - y ^ 2) := by
    rcases lt_or_ge x y with hl | hl
    · have hz' : 0 < z - y := (pos_iff_pos_of_mul_pos hb).1 (sub_pos.2 hl)
      refine le_of_mul_le_mul_right ?_ hz'
      nlinarith [mul_le_mul_of_nonneg_left k1 (sub_pos.2 hl).le]
    · have hz' : 0 < y - z := by
        by_contra hc
        nlinarith [mul_nonneg (sub_nonneg.2 hl) (not_lt.1 hc |> neg_nonneg.2)]
      refine le_of_mul_le_mul_right ?_ hz'
      nlinarith [mul_le_mul_of_nonneg_left k1 (sub_nonneg.2 hl)]
  linarith

/-- The bound inside of the gap: `y₁ ≤ x ≤ y₂` with two maximizers `y₁ < y₂` for `α - s`, and a maximizer `z` for `α`. -/
lemma inner_bound {α s μ μ' x y₁ y₂ z : ℝ} (hx : a x < ⊤) (h1 : Mx a (α - s) μ' y₁)
    (h2 : Mx a (α - s) μ' y₂) (hz : Mx a α μ z) (hl : y₁ < y₂) (hx1 : y₁ ≤ x) (hx2 : x ≤ y₂) :
    s / 2 * ((x - y₁) * (y₂ - x)) ≤ ((a x).toReal - μ * x - α / 2 * x ^ 2)
      - ((a z).toReal - μ * z - α / 2 * z ^ 2) := by
  have e1 := h1.2 x hx
  have e2 := h2.2 x hx
  have e3 := hz.2 y₁ h1.1
  have e4 := hz.2 y₂ h2.1
  set w := ((a x).toReal - μ * x - α / 2 * x ^ 2) - ((a z).toReal - μ * z - α / 2 * z ^ 2) with hw
  have k1 : (μ - μ') * (y₁ - x) + s / 2 * (y₁ ^ 2 - x ^ 2) ≤ w := by rw [hw]; linarith
  have k2 : (μ - μ') * (y₂ - x) + s / 2 * (y₂ ^ 2 - x ^ 2) ≤ w := by rw [hw]; linarith
  have k3 := mul_le_mul_of_nonneg_left k1 (sub_nonneg.2 hx2)
  have k4 := mul_le_mul_of_nonneg_left k2 (sub_nonneg.2 hx1)
  refine le_of_mul_le_mul_right ?_ (sub_pos.2 hl)
  linear_combination k3 + k4

namespace Admissible

/-- A stable gap is a nondegenerate kink. -/
lemma nondeg_of_stable (h : Admissible a R) {α μ ρ₁ ρ₂ : ℝ} (hg : GapAt a α μ ρ₁ ρ₂) (hlt : ρ₁ < ρ₂)
    (hs : StableGap a α ρ₁ ρ₂) : NondegKink a α μ ρ₁ ρ₂ := by
  refine ⟨h.kinkWith_iff.2 ⟨hg, hlt⟩, ?_⟩
  obtain ⟨L, hL, s₀, hs₀, H⟩ := hs
  obtain ⟨κ, hκ, hκL, hκR⟩ : ∃ κ : ℝ, 0 < κ ∧ L * κ ≤ 1 / 2 ∧ κ * R ≤ s₀ := by
    refine ⟨min (1 / (2 * L)) (s₀ / R), lt_min (by positivity) (div_pos hs₀ h.pos), ?_, ?_⟩
    · calc L * min (1 / (2 * L)) (s₀ / R) ≤ L * (1 / (2 * L)) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hL.le
        _ = 1 / 2 := by field_simp
    · calc min (1 / (2 * L)) (s₀ / R) * R ≤ s₀ / R * R :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) h.pos.le
        _ = s₀ := div_mul_cancel₀ _ h.pos.ne'
  have hr₁ := h.mem_Icc hg.1.1.1
  have hr₂ := h.mem_Icc hg.2.1.1
  have hδ : 0 < ρ₂ - ρ₁ := sub_pos.2 hlt
  -- the neighbouring gaps at the distance `κ v`
  have Hp : ∀ v, 0 ≤ v → v ≤ R → ∃ μ' ρ₁' ρ₂', GapAt a (α + κ * v) μ' ρ₁' ρ₂' ∧ ρ₁' ≤ ρ₁ ∧
      ρ₂ ≤ ρ₂' ∧ ρ₁ - v / 2 ≤ ρ₁' ∧ ρ₂' ≤ ρ₂ + v / 2 := by
    intro v hv hvR
    have hκv : 0 ≤ κ * v := by positivity
    have e : |α + κ * v - α| = κ * v := by rw [add_sub_cancel_left, abs_of_nonneg hκv]
    obtain ⟨μ', ρ₁', ρ₂', hg', -, b1, b2, b3⟩ := H (α + κ * v)
      (by rw [e]; exact (mul_le_mul_of_nonneg_left hvR hκ.le).trans hκR)
    rw [e] at b1 b2
    have b4 : L * (κ * v) ≤ v / 2 := by
      have := mul_le_mul_of_nonneg_right hκL hv
      linarith
    obtain ⟨b5, b6⟩ := b3 (by linarith)
    have b7 := (abs_le.1 b1).1
    have b8 := (abs_le.1 b2).2
    exact ⟨μ', ρ₁', ρ₂', hg', b5, b6, by linarith, by linarith⟩
  have Hm : ∀ v, 0 ≤ v → v ≤ R → ∃ μ' ρ₁' ρ₂', GapAt a (α - κ * v) μ' ρ₁' ρ₂' ∧ ρ₁' < ρ₂' ∧
      ρ₁' ≤ ρ₁ + v / 2 ∧ ρ₂ - v / 2 ≤ ρ₂' := by
    intro v hv hvR
    have hκv : 0 ≤ κ * v := by positivity
    have e : |α - κ * v - α| = κ * v := by
      rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hκv]
    obtain ⟨μ', ρ₁', ρ₂', hg', hl', b1, b2, -⟩ := H (α - κ * v)
      (by rw [e]; exact (mul_le_mul_of_nonneg_left hvR hκ.le).trans hκR)
    rw [e] at b1 b2
    have b4 : L * (κ * v) ≤ v / 2 := by
      have := mul_le_mul_of_nonneg_right hκL hv
      linarith
    have b7 := (abs_le.1 b1).2
    have b8 := (abs_le.1 b2).1
    exact ⟨μ', ρ₁', ρ₂', hg', hl', by linarith, by linarith⟩
  refine ⟨κ * (ρ₂ - ρ₁) / 16, by positivity, fun ρ => ?_⟩
  by_cases hρ : a ρ < ⊤
  swap
  · rw [Wv_top hρ]; exact le_top
  have hρR := h.mem_Icc hρ
  rw [h.Wv_coe α μ hρ, EReal.coe_le_coe_iff, sq_abs, sq_abs]
  have hc : 0 ≤ κ * (ρ₂ - ρ₁) / 16 := by positivity
  -- it is enough to compare with one of the two squares
  have red₁ : ∀ w, κ * (ρ₂ - ρ₁) / 16 * (ρ - ρ₁) ^ 2 ≤ w →
      κ * (ρ₂ - ρ₁) / 16 * min ((ρ - ρ₁) ^ 2) ((ρ - ρ₂) ^ 2) ≤ w := fun w hw =>
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hc).trans hw
  have red₂ : ∀ w, κ * (ρ₂ - ρ₁) / 16 * (ρ - ρ₂) ^ 2 ≤ w →
      κ * (ρ₂ - ρ₁) / 16 * min ((ρ - ρ₁) ^ 2) ((ρ - ρ₂) ^ 2) ≤ w := fun w hw =>
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hc).trans hw
  have hp1 := h.pv_eq hg.1.1
  have hp2 := h.pv_eq hg.2.1
  rcases lt_or_ge ρ ρ₁ with c1 | c1
  · -- left of the gap
    obtain ⟨μ', ρ₁', ρ₂', hg', b1, b2, b3, b4⟩ := Hp (ρ₁ - ρ) (by linarith) (by linarith [hρR.1, hr₁.2])
    have hv : 0 < ρ₁ - ρ := sub_pos.2 c1
    have key := outer_bound hρ hg'.1.1 hg.2.1 (mul_pos (by linarith) (by linarith))
    apply red₁
    have k1 : (ρ₁ - ρ) / 2 * (ρ₂ - ρ₁) ≤ (ρ₁' - ρ) * (ρ₂ - ρ) :=
      mul_le_mul (by linarith) (by linarith) hδ.le (by linarith)
    have k2 := mul_le_mul_of_nonneg_left k1 (show 0 ≤ κ * (ρ₁ - ρ) / 2 by positivity)
    have k3 : 0 ≤ κ * (ρ₂ - ρ₁) * (ρ₁ - ρ) ^ 2 := by positivity
    nlinarith
  rcases lt_or_ge ρ₂ ρ with c2 | c2
  · -- right of the gap
    obtain ⟨μ', ρ₁', ρ₂', hg', b1, b2, b3, b4⟩ := Hp (ρ - ρ₂) (by linarith) (by linarith [hρR.2, hr₂.1])
    have hv : 0 < ρ - ρ₂ := sub_pos.2 c2
    have key := outer_bound hρ hg'.2.1 hg.1.1
      (mul_pos_of_neg_of_neg (by linarith) (by linarith))
    apply red₂
    have k1 : (ρ - ρ₂) / 2 * (ρ₂ - ρ₁) ≤ (ρ - ρ₂') * (ρ - ρ₁) :=
      mul_le_mul (by linarith) (by linarith) hδ.le (by linarith)
    have k2 := mul_le_mul_of_nonneg_left k1 (show 0 ≤ κ * (ρ - ρ₂) / 2 by positivity)
    have k3 : 0 ≤ κ * (ρ₂ - ρ₁) * (ρ - ρ₂) ^ 2 := by positivity
    nlinarith
  rcases le_total (ρ - ρ₁) ((ρ₂ - ρ₁) / 2) with c3 | c3
  · -- the left half of the gap
    have hv : 0 ≤ ρ - ρ₁ := sub_nonneg.2 c1
    obtain ⟨μ', ρ₁', ρ₂', hg', hl', b1, b2⟩ := Hm (ρ - ρ₁) hv (by linarith [hρR.2, hr₁.1])
    have key := inner_bound hρ hg'.1.1 hg'.2.1 hg.1.1 hl' (by linarith) (by linarith)
    apply red₁
    have k1 : (ρ - ρ₁) / 2 * ((ρ₂ - ρ₁) / 4) ≤ (ρ - ρ₁') * (ρ₂' - ρ) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have k2 := mul_le_mul_of_nonneg_left k1 (show 0 ≤ κ * (ρ - ρ₁) / 2 by positivity)
    nlinarith
  · -- the right half of the gap
    have hv : 0 ≤ ρ₂ - ρ := sub_nonneg.2 c2
    obtain ⟨μ', ρ₁', ρ₂', hg', hl', b1, b2⟩ := Hm (ρ₂ - ρ) hv (by linarith [hρR.1, hr₂.2])
    have key := inner_bound hρ hg'.1.1 hg'.2.1 hg.1.1 hl' (by linarith) (by linarith)
    apply red₂
    have k1 : (ρ₂ - ρ) / 2 * ((ρ₂ - ρ₁) / 4) ≤ (ρ₂' - ρ) * (ρ - ρ₁') :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have k2 := mul_le_mul_of_nonneg_left k1 (show 0 ≤ κ * (ρ₂ - ρ) / 2 by positivity)
    nlinarith

/-- A density inside of `(0, R)` that is never a maximizer lies in a gap. -/
lemma gap_of_not_mx (h : Admissible a R) {α q : ℝ} (hq : q ∈ Ioo 0 R) (hn : ∀ μ, ¬ Mx a α μ q) :
    ∃ μ ρ₁ ρ₂, GapAt a α μ ρ₁ ρ₂ ∧ ρ₁ < q ∧ q < ρ₂ := by
  obtain ⟨μ, σ₁, σ₂, h1, h2, hl, hr⟩ := h.crossing α hq
  obtain ⟨ρ₁, ρ₂, hg⟩ := h.exists_gapAt α μ
  refine ⟨μ, ρ₁, ρ₂, hg, (hg.1.2 h1).trans_lt (lt_of_le_of_ne hl ?_),
    (lt_of_le_of_ne hr ?_).trans_le (hg.2.2 h2)⟩
  · rintro rfl; exact hn μ h1
  · rintro rfl; exact hn μ h2

/-- The values of `a - α ρ² / 2` at `0 < q < p` violate convexity for large `α`. -/
lemma exists_large (h : Admissible a R) {q : ℝ} (hq : q ∈ Ioo 0 R) : ∃ p, q < p ∧ a p < ⊤ ∧
    ∃ A : ℝ, ∀ α ≥ A, q / p * ((a p).toReal - α / 2 * p ^ 2) < (a q).toReal - α / 2 * q ^ 2 := by
  obtain ⟨p, hp1, hp2⟩ := exists_between hq.2
  have hp0 : 0 < p := hq.1.trans hp1
  refine ⟨p, hp1, h.finite p hp0.le hp2,
    2 * (q / p * (a p).toReal - (a q).toReal + 1) / (q * (p - q)), fun α hα => ?_⟩
  have h1 : 0 < q * (p - q) := mul_pos hq.1 (sub_pos.2 hp1)
  rw [ge_iff_le, div_le_iff₀ h1] at hα
  have h2 : q / p * (α / 2 * p ^ 2) = α / 2 * (q * p) := by field_simp
  rw [mul_sub, h2]
  nlinarith

/-- A density inside of `(0, R)` is not a maximizer for large `α`. -/
lemma not_mx_large (h : Admissible a R) {q : ℝ} (hq : q ∈ Ioo 0 R) :
    ∃ A : ℝ, ∀ α ≥ A, ∀ μ, ¬ Mx a α μ q := by
  obtain ⟨p, hp1, hp, A, hA⟩ := h.exists_large hq
  have hp0 : 0 < p := hq.1.trans hp1
  refine ⟨A, fun α hα μ hM => (hA α hα).not_ge ?_⟩
  have e1 := hM.2 p hp
  have e0 := hM.2 0 h.zero_lt
  rw [h.zero, EReal.toReal_zero] at e0
  have hu : 0 ≤ q / p := (div_pos hq.1 hp0).le
  have hu1 : 0 ≤ 1 - q / p := sub_nonneg.2 ((div_le_one hp0).2 hp1.le)
  have k1 := mul_le_mul_of_nonneg_left e1 hu
  have k0 := mul_le_mul_of_nonneg_left e0 hu1
  have k2 : q / p * (μ * p) = μ * q := by field_simp
  linarith

/-- For large `α` the function `a - α ρ² / 2` is not convex. -/
lemma exists_not_convex (h : Admissible a R) :
    ∃ α : ℝ, ¬ ConvexFn fun ρ => a ρ + ((-(α / 2) * ρ ^ 2 : ℝ) : EReal) := by
  have hq : R / 2 ∈ Ioo 0 R := ⟨half_pos h.pos, half_lt_self h.pos⟩
  obtain ⟨p, hp1, hp, A, hA⟩ := h.exists_large hq
  refine ⟨A, fun hc => (hA A le_rfl).not_ge ?_⟩
  set q := R / 2 with hqd
  have hp0 : 0 < p := hq.1.trans hp1
  have hqf : a q < ⊤ := h.finite q hq.1.le hq.2
  have h1 := hc 0 p (1 - q / p) (q / p) (sub_nonneg.2 ((div_le_one hp0).2 hp1.le))
    (div_pos hq.1 hp0).le (by ring)
  have e : (1 - q / p) * 0 + q / p * p = q := by field_simp; ring
  have e0 : -(A / 2) * (0 : ℝ) ^ 2 = 0 := by ring
  simp only [e] at h1
  simp only [h.zero, e0, EReal.coe_zero, add_zero, mul_zero, zero_add] at h1
  rw [← h.coe_toReal hqf, ← h.coe_toReal hp] at h1
  norm_cast at h1
  linarith

/-- If every density inside of `(0, R)` is a maximizer for `α`, then `a - α₀ ρ² / 2` is convex for `α₀ ≤ α`. -/
lemma convex_of_mx (h : Admissible a R) {α α₀ : ℝ} (hα : α₀ ≤ α) (H : ∀ q ∈ Ioo 0 R, ∃ μ, Mx a α μ q) :
    ConvexFn fun ρ => a ρ + ((-(α₀ / 2) * ρ ^ 2 : ℝ) : EReal) := by
  intro x y s t hs ht hst
  rcases hs.eq_or_lt with rfl | hs
  · obtain rfl : t = 1 := by linarith
    simp
  rcases ht.eq_or_lt with rfl | ht
  · obtain rfl : s = 1 := by linarith
    simp
  have hbot : ∀ r : ℝ, 0 < r → ∀ z, (r : EReal) * (a z + ((-(α₀ / 2) * z ^ 2 : ℝ) : EReal)) ≠ ⊥ := by
    intro r hr z
    by_cases hz : a z < ⊤
    · rw [← h.coe_toReal hz, ← EReal.coe_add, ← EReal.coe_mul]
      exact EReal.coe_ne_bot _
    · rw [not_lt_top_iff.1 hz, EReal.top_add_coe, EReal.coe_mul_top_of_pos hr]
      exact top_ne_bot
  by_cases hx : a x < ⊤
  swap
  · simp only
    rw [not_lt_top_iff.1 hx, EReal.top_add_coe, EReal.coe_mul_top_of_pos hs, EReal.top_add_of_ne_bot]
    · exact le_top
    · exact hbot t ht y
  by_cases hy : a y < ⊤
  swap
  · simp only
    rw [not_lt_top_iff.1 hy, EReal.top_add_coe, EReal.coe_mul_top_of_pos ht, EReal.add_top_of_ne_bot]
    · exact le_top
    · exact hbot s hs x
  rcases eq_or_ne x y with rfl | hne
  · have e : s * x + t * x = x := by rw [← add_mul, hst, one_mul]
    simp only [e]
    rw [← h.coe_toReal hx]
    norm_cast
    rw [← add_mul, hst, one_mul]
  have hxR := h.mem_Icc hx
  have hyR := h.mem_Icc hy
  have hq : s * x + t * y ∈ Ioo 0 R := by
    obtain rfl : s = 1 - t := by linarith
    rcases lt_or_gt_of_ne hne with hl | hl
    · constructor
      · nlinarith [mul_pos ht (sub_pos.2 hl), hxR.1]
      · nlinarith [mul_pos hs (sub_pos.2 hl), hyR.2]
    · constructor
      · nlinarith [mul_pos hs (sub_pos.2 hl), hyR.1]
      · nlinarith [mul_pos ht (sub_pos.2 hl), hxR.2]
  obtain ⟨μ, hM⟩ := H _ hq
  have e1 := mul_le_mul_of_nonneg_left (hM.2 x hx) hs.le
  have e2 := mul_le_mul_of_nonneg_left (hM.2 y hy) ht.le
  simp only
  rw [← h.coe_toReal hM.1, ← h.coe_toReal hx, ← h.coe_toReal hy]
  norm_cast
  have e3 : (s * x + t * y) ^ 2 ≤ s * x ^ 2 + t * y ^ 2 := by
    obtain rfl : s = 1 - t := by linarith
    nlinarith [mul_nonneg (mul_nonneg hs.le ht.le) (sq_nonneg (x - y))]
  have e4 := mul_nonneg (sub_nonneg.2 hα) (sub_nonneg.2 e3)
  set F := (a (s * x + t * y)).toReal
  set Q := (s * x + t * y) ^ 2
  have e5 : s * (F - μ * (s * x + t * y) - α / 2 * Q) + t * (F - μ * (s * x + t * y) - α / 2 * Q)
      = F - μ * (s * x + t * y) - α / 2 * Q := by rw [← add_mul, hst, one_mul]
  linarith

/-- Above `alphaCv` there is a gap. -/
lemma exists_gap (h : Admissible a R) {α : ℝ} (hα : alphaCv a < α) :
    ∃ μ ρ₁ ρ₂, GapAt a α μ ρ₁ ρ₂ ∧ ρ₁ < ρ₂ := by
  obtain ⟨β, hβ⟩ := h.exists_not_convex
  obtain ⟨α₀, h0, hlt⟩ := exists_lt_of_csInf_lt
    (s := {α : ℝ | ¬ ConvexFn fun ρ => a ρ + ((-(α / 2) * ρ ^ 2 : ℝ) : EReal)}) ⟨β, hβ⟩ hα
  have : ∃ q ∈ Ioo 0 R, ∀ μ, ¬ Mx a α μ q := by
    by_contra hc
    push Not at hc
    exact h0 (h.convex_of_mx hlt.le hc)
  obtain ⟨q, hq, hn⟩ := this
  obtain ⟨μ, ρ₁, ρ₂, hg, h1, h2⟩ := h.gap_of_not_mx hq hn
  exact ⟨μ, ρ₁, ρ₂, hg, h1.trans h2⟩

end Admissible

/-- Theorem 1.2, second part, for an arbitrary admissible function: every density inside of `(0, R)` lies between the
two densities of a kink if `α` is large. -/
theorem scalarLarge : ScalarLarge := by
  intro a R h q hq
  obtain ⟨A, hA⟩ := h.not_mx_large hq
  refine ⟨A, fun α hα => ?_⟩
  obtain ⟨μ, ρ₁, ρ₂, hg, h1, h2⟩ := h.gap_of_not_mx hq (hA α hα)
  exact ⟨μ, ρ₁, ρ₂, h.kinkWith_iff.2 ⟨hg, h1.trans h2⟩, h1, h2⟩

/-- Theorem 1.2, first part, for an arbitrary admissible function: at almost every `α > alphaCv` there is a kink, and all
kinks are nondegenerate. -/
theorem scalarAE : ScalarAE := by
  intro a R h
  filter_upwards [h.ae_stable] with α hst hα
  constructor
  · obtain ⟨μ, ρ₁, ρ₂, hg, hlt⟩ := h.exists_gap hα
    exact ⟨μ, (h.kinkWith_iff.2 ⟨hg, hlt⟩).kink⟩
  · intro μ hk
    obtain ⟨ρ₁, ρ₂, hg, hlt⟩ := h.exists_gap_of_kink hk
    exact ⟨ρ₁, ρ₂, h.nondeg_of_stable hg hlt (hst μ ρ₁ ρ₂ hg hlt)⟩

/-- At almost every `α > alphaCv` there is a nondegenerate kink whose two densities are continuous in `α` there. -/
theorem scalarCont : ScalarCont := by
  intro a R h
  filter_upwards [h.ae_stable] with α hst hα
  obtain ⟨μ, ρ₁, ρ₂, hg, hlt⟩ := h.exists_gap hα
  have hs := hst μ ρ₁ ρ₂ hg hlt
  refine ⟨μ, ρ₁, ρ₂, h.nondeg_of_stable hg hlt hs, fun ε hε => ?_⟩
  obtain ⟨L, hL, s₀, hs₀, H⟩ := hs
  refine ⟨min s₀ (ε / L), lt_min hs₀ (div_pos hε hL), fun α' hα' => ?_⟩
  obtain ⟨μ', ρ₁', ρ₂', hg', hl', b1, b2, -⟩ := H α' (hα'.le.trans (min_le_left _ _))
  have hb : L * |α' - α| ≤ ε := by
    have := (hα'.le.trans (min_le_right _ _))
    rw [le_div_iff₀ hL] at this
    linarith
  exact ⟨μ', ρ₁', ρ₂', h.kinkWith_iff.2 ⟨hg', hl'⟩, b1.trans hb, b2.trans hb⟩

end VdW
