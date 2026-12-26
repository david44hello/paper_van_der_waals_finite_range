-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.FieldProof3
public import VanDerWaals.Proofs.FieldProof6

/-!
# Visible walls and types of a stationary random field of labels

Proof of `DomainField`, with the bound `AnimalCount` for the number of connected sets as a hypothesis.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace VdW

variable {d : ℕ}

/-! ## The types -/

open Classical in
/-- The type of a block: the label `1` or `2` of a block that is not hidden and is connected with it outside of `Γ`. -/
noncomputable def typ (t : Site d → ℕ) (H Γ : Set (Site d)) (b : Site d) : ℕ :=
  if ∃ b', t b' = 1 ∧ b' ∉ H ∧ Conn Γᶜ b b' then 1 else if ∃ b', t b' = 2 ∧ b' ∉ H ∧ Conn Γᶜ b b' then 2 else 0

/-- The type is invariant under translations. -/
theorem typ_pre (t : Site d → ℕ) (H Γ : Set (Site d)) (a b : Site d) :
    typ (fun x => t (a + x)) (pre a H) (pre a Γ) b = typ t H Γ (a + b) := by
  classical
  have h1 : ∀ k : ℕ, (∃ b', t (a + b') = k ∧ b' ∉ pre a H ∧ Conn (pre a Γ)ᶜ b b') ↔
      ∃ b', t b' = k ∧ b' ∉ H ∧ Conn Γᶜ (a + b) b' := by
    intro k
    constructor
    · rintro ⟨b', e1, e2, e3⟩
      rw [← pre_compl] at e3
      exact ⟨a + b', e1, e2, conn_pre.1 e3⟩
    · rintro ⟨b', e1, e2, e3⟩
      refine ⟨-a + b', by simpa using e1, by simpa [mem_pre] using e2, ?_⟩
      rw [← pre_compl, conn_pre]
      simpa using e3
  rw [typ, typ]
  exact if_congr (h1 1) rfl (if_congr (h1 2) rfl rfl)

/-- The type agrees with each function that is constant on neighbors outside of `Γ` and extends the labels. -/
theorem typ_eq {t τ : Site d → ℕ} {H Γ : Set (Site d)} (ht : ∀ b, t b ≤ 2)
    (h1 : ∀ b, t b ≠ 0 → b ∉ H → τ b = t b)
    (h2 : ∀ b b', b ∉ Γ → b' ∉ Γ → Nb b b' → τ b = τ b')
    (h3 : ∀ b, b ∉ Γ → ∃ b', t b' ≠ 0 ∧ b' ∉ H ∧ Conn Γᶜ b b') {b : Site d} (hb : b ∉ Γ) :
    typ t H Γ b = τ b := by
  have key : ∀ k : ℕ, k ≠ 0 → (∃ b', t b' = k ∧ b' ∉ H ∧ Conn Γᶜ b b') → τ b = k := by
    rintro k hk ⟨b', e1, e2, e3⟩
    rw [e3.eq_of τ fun u v hu hv huv => h2 u v hu hv huv, h1 b' (by omega) e2, e1]
  rw [typ]
  split_ifs with h4 h5
  · exact (key 1 (by norm_num) h4).symm
  · exact (key 2 (by norm_num) h5).symm
  · exfalso
    obtain ⟨b', e1, e2, e3⟩ := h3 b hb
    have := ht b'
    rcases (by omega : t b' = 1 ∨ t b' = 2) with h | h
    · exact h4 ⟨b', h, e2, e3⟩
    · exact h5 ⟨b', h, e2, e3⟩

/-- The type of a block is measurable. -/
theorem measurable_typ {Ω : Type} [MeasurableSpace Ω] {t : Ω → Site d → ℕ} {H Γ : Ω → Set (Site d)}
    (ht : ∀ b, Measurable fun w => t w b) (hH : ∀ b, Measurable fun w => b ∈ H w)
    (hΓ : ∀ b, Measurable fun w => b ∈ Γ w) (b : Site d) : Measurable fun w => typ (t w) (H w) (Γ w) b := by
  have h1 : ∀ k : ℕ, MeasurableSet {w | ∃ b', t w b' = k ∧ b' ∉ H w ∧ Conn (Γ w)ᶜ b b'} := by
    intro k
    refine measurableSet_setOf.2 (Measurable.exists fun b' => ?_)
    refine Measurable.and (measurableSet_setOf.1 (ht b' (measurableSet_singleton k))) ?_
    exact (hH b').not.and (measurable_conn (Z := fun w => (Γ w)ᶜ) (fun x => (hΓ x).not) b b')
  exact Measurable.ite (h1 1) measurable_const (Measurable.ite (h1 2) measurable_const measurable_const)

/-! ## The main statement -/

/-- **Visible walls and types.** `DomainField` follows from the bound for the number of connected sets. -/
theorem domainField (hA : AnimalCount) : DomainField := by
  intro d hd
  obtain ⟨A, hA1, hAsum⟩ := sum_around hA d
  obtain ⟨C0, hC0, hC⟩ := hA d
  set C1 : ℝ := Real.log (2 * C0) + 3 ^ d * Real.log 3 + 1 with hC1
  set C2 : ℝ := 2 * d + Real.log 3 with hC2
  refine ⟨max A (max C1 C2), hA1.trans (le_max_left _ _), ?_⟩
  set C := max A (max C1 C2) with hCdef
  have hCA : A ≤ C := le_max_left _ _
  have hCC1 : C1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCC2 : C2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  intro Ω _ P T hP t htm htT ht2 htnb κ hκ
  haveI := hP.prob
  have hκA : A ≤ κ := hCA.trans hκ
  have hκ0 : 0 ≤ κ := by linarith
  have hsum := hAsum κ hκA
  let Z : Ω → Set (Site d) := fun w => {x | t w x = 0}
  have hZ : ∀ b, Measurable fun w => b ∈ Z w := fun b =>
    measurableSet_setOf.1 (htm b (measurableSet_singleton 0))
  have hZT : ∀ a w, Z (T a w) = pre a (Z w) := by
    intro a w
    ext b
    simp only [Z, mem_setOf_eq, mem_pre, htT]
  let S : Set (Set (Site d)) := allShapes P Z κ
  have hS : ∀ a v, v ∈ S → pre a v ∈ S := allShapes_pre hP hZ hZT
  let H : Ω → Set (Site d) := fun w => hidden (Z w) S
  have hH : ∀ b, Measurable fun w => b ∈ H w := measurable_hidden hZ S
  have hHT : ∀ a w, H (T a w) = pre a (H w) := by
    intro a w
    simp only [H, hZT, hidden_pre hS]
  let Γ : Ω → Set (Site d) := fun w => Z w \ H w
  have hΓ : ∀ b, Measurable fun w => b ∈ Γ w := fun b => (hZ b).and (hH b).not
  have hΓT : ∀ a w, Γ (T a w) = pre a (Γ w) := by
    intro a w
    simp only [Γ, hZT, hHT]
    rfl
  let τ : Ω → Site d → ℕ := fun w => typ (t w) (H w) (Γ w)
  -- the types, almost surely
  have hty : ∀ᵐ w ∂P, (∀ b, b ∉ Γ w → τ w b = 1 ∨ τ w b = 2) ∧
      (∀ b b', b ∉ Γ w → b' ∉ Γ w → Nb b b' → τ w b = τ w b') ∧
      (∀ b b', b ∈ Γ w → b' ∉ Γ w → Nb b b' → t w b' ≠ 0 ∧ τ w b' = t w b') ∧
      (∀ b, b ∉ Γ w → b ∉ H w → τ w b = t w b) := by
    filter_upwards [finite_hidden (P := P) (Z := Z) hd hsum] with w hw
    obtain ⟨_, h2, τ', h3, h4, h5, h6⟩ := domainTypes d hd (t w) S (htnb w) hw
    have hτ : ∀ b, b ∉ Γ w → τ w b = τ' b := fun b hb =>
      typ_eq (ht2 w) (fun b hb hb' => h4 b hb hb') h5 h6 hb
    have hvis : ∀ b, b ∉ Γ w → b ∉ H w → t w b ≠ 0 ∧ τ w b = t w b := by
      intro b hb hbH
      have h7 : t w b ≠ 0 := fun h7 => hb ⟨h7, hbH⟩
      exact ⟨h7, (hτ b hb).trans (h4 b h7 hbH)⟩
    refine ⟨fun b hb => ?_, fun b b' hb hb' hbb => ?_, fun b b' hb hb' hbb => hvis b' hb' (h2 b b' hb hbb),
      fun b hb hbH => (hvis b hb hbH).2⟩
    · have h7 : τ w b ≠ 0 := by rw [hτ b hb]; exact h3 b hb
      have h8 : τ w b ≤ 2 := by
        simp only [τ, typ]
        split_ifs <;> omega
      omega
    · rw [hτ b hb, hτ b' hb', h5 b b' hb hb' hbb]
  refine ⟨Γ, τ, fun b => measurableSet_setOf.2 (hΓ b), measurable_typ htm hH hΓ, fun a w b => ?_, fun a w b => ?_,
    fun w b hb => hb.1, fun w b b' hb hbb hb' => ⟨hb', fun h => hb.2 ?_⟩, ?_, ?_, ?_⟩
  · rw [hΓT]; rfl
  · have h1 : t (T a w) = fun x => t w (a + x) := funext fun x => htT a w x
    simp only [τ, h1, hHT, hΓT]
    exact typ_pre _ _ _ _ _
  · exact hidden_of_conn (Conn.of_nb hb.1 hb' hbb) h
  · filter_upwards [hty] with w hw using ⟨hw.1, hw.2.1, hw.2.2.1⟩
  · have h1 : P {w | (0 : Site d) ∈ H w} ≤ ENNReal.ofReal (A * Real.exp (-κ / 2)) := prob_hidden (hsum 0)
    refine le_trans (measure_mono_ae ?_) (h1.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hCA (Real.exp_pos _).le)))
    filter_upwards [hty] with w hw
    rintro ⟨h2, h3⟩
    by_contra h4
    exact h3 (hw.2.2.2 0 h2 h4)
  · intro Zp hZp hZpτ K hK
    have hσ : ∀ b, P.real {w | b ∈ Γ w} = P.real {w | (0 : Site d) ∈ Γ w} := by
      intro b
      have h1 := (hP.mp b).measure_preimage (measurableSet_setOf.2 (hΓ 0)).nullMeasurableSet
      rw [Measure.real, Measure.real, ← h1]
      congr 2
      ext w
      simp only [mem_preimage, mem_setOf_eq, hΓT, mem_pre, add_zero]
    have hcomp : ∀ c : Finset (Site d), P {w | IsComp (Γ w) (c : Set (Site d))} = 0 ∨
        Real.exp (-κ * c.card) ≤ P.real {w | IsComp (Γ w) (c : Set (Site d))} := by
      intro c
      refine (prob_visible (P := P) (κ := κ) hZ c).imp id fun h => ?_
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h
    have hZc : ∀ᵐ w ∂P, ∀ b b', b ∉ Γ w → b' ∉ Γ w → Nb b b' → Zp w b = Zp w b' := by
      filter_upwards [hty, hZpτ] with w h1 h2 b b' hb hb' hbb
      exact Fin.ext (by rw [h2 b hb, h2 b' hb', h1.2.1 b b' hb hb' hbb])
    refine (patEntropy_le hΓ hκ0 hσ hC0 hC hcomp hZp hZc hK).trans ?_
    have hs0 : (0 : ℝ) ≤ P.real {w | (0 : Site d) ∈ Γ w} := measureReal_nonneg
    gcongr

end VdW
