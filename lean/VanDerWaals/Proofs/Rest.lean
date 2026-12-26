-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.Core

/-!
# The energy that is left when the energies of the domains are taken out

An inequality for stationary fields `n` (densities), `z` (values of the partition) and `U` (pair energies): Proposition 4.1 of
the paper, the part on the energy.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace VdW

variable {d : ℕ}

/-- The indicator function of the event that the block `b` has the value `i`. -/
noncomputable def ind {Ω : Type} (z : Ω → Site d → Fin 3) (i : Fin 3) (b : Site d) (w : Ω) : ℝ :=
  if z w b = i then 1 else 0

section

variable {Ω : Type} [MeasurableSpace Ω]

lemma ind_nonneg (z : Ω → Site d → Fin 3) (i : Fin 3) (b : Site d) (w : Ω) : 0 ≤ ind z i b w := by
  unfold ind; split_ifs <;> norm_num

lemma ind_le_one (z : Ω → Site d → Fin 3) (i : Fin 3) (b : Site d) (w : Ω) : ind z i b w ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

lemma measurable_ind {z : Ω → Site d → Fin 3} (hz : ∀ b, Measurable fun w => z w b) (i : Fin 3) (b : Site d) :
    Measurable (ind z i b) :=
  Measurable.ite (hz b (measurableSet_singleton i)) measurable_const measurable_const

/-- A set integral as an integral with an indicator function. -/
lemma setIntegral_ind {P : Measure Ω} {z : Ω → Site d → Fin 3} (hz : ∀ b, Measurable fun w => z w b) (i : Fin 3)
    (b : Site d) (f : Ω → ℝ) : ∫ w in {w | z w b = i}, f w ∂P = ∫ w, ind z i b w * f w ∂P := by
  have hm : MeasurableSet {w | z w b = i} := hz b (measurableSet_singleton i)
  rw [← integral_indicator hm]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  by_cases h : z w b = i <;> simp [ind, indicator_apply, h]

lemma integral_ind {P : Measure Ω} [IsProbabilityMeasure P] {z : Ω → Site d → Fin 3}
    (hz : ∀ b, Measurable fun w => z w b) (i : Fin 3) (b : Site d) :
    ∫ w, ind z i b w ∂P = P.real {w | z w b = i} := by
  have := setIntegral_ind (P := P) hz i b (fun _ => 1)
  simp only [mul_one] at this
  rw [← this]; simp

/-- Bounded measurable functions. -/
def BM (f : Ω → ℝ) : Prop := Measurable f ∧ ∃ K, ∀ w, |f w| ≤ K

lemma BM.integrable {f : Ω → ℝ} (h : BM f) (P : Measure Ω) [IsFiniteMeasure P] : Integrable f P := by
  obtain ⟨hm, K, hK⟩ := h
  exact Integrable.of_bound hm.aestronglyMeasurable K (Eventually.of_forall hK)

lemma BM.const (c : ℝ) : BM (fun _ : Ω => c) := ⟨measurable_const, |c|, fun _ => le_rfl⟩

lemma BM.add {f g : Ω → ℝ} (hf : BM f) (hg : BM g) : BM fun w => f w + g w := by
  obtain ⟨h1, K, hK⟩ := hf
  obtain ⟨h2, K', hK'⟩ := hg
  exact ⟨h1.add h2, K + K', fun w => (abs_add_le _ _).trans (add_le_add (hK w) (hK' w))⟩

lemma BM.mul {f g : Ω → ℝ} (hf : BM f) (hg : BM g) : BM fun w => f w * g w := by
  obtain ⟨h1, K, hK⟩ := hf
  obtain ⟨h2, K', hK'⟩ := hg
  refine ⟨h1.mul h2, K * K', fun w => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hK w) (hK' w) (abs_nonneg _) ((abs_nonneg _).trans (hK w))

lemma BM.neg {f : Ω → ℝ} (hf : BM f) : BM fun w => -f w := by
  obtain ⟨h1, K, hK⟩ := hf
  exact ⟨h1.neg, K, fun w => by rw [abs_neg]; exact hK w⟩

lemma BM.sub {f g : Ω → ℝ} (hf : BM f) (hg : BM g) : BM fun w => f w - g w := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma BM.pow {f : Ω → ℝ} (hf : BM f) (m : ℕ) : BM fun w => f w ^ m := by
  obtain ⟨h1, K, hK⟩ := hf
  exact ⟨h1.pow_const m, K ^ m, fun w => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hK w) m⟩

lemma BM.sum {ι : Type*} (F : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ F, BM (f i)) : BM fun w => ∑ i ∈ F, f i w := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using BM.const (Ω := Ω) 0
  | insert i F hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma BM.ind {z : Ω → Site d → Fin 3} (hz : ∀ b, Measurable fun w => z w b) (i : Fin 3) (b : Site d) :
    BM (ind z i b) :=
  ⟨measurable_ind hz i b, 1, fun w => by rw [abs_of_nonneg (ind_nonneg z i b w)]; exact ind_le_one z i b w⟩

end

/-- The data of a stationary field of densities, values and pair energies. -/
structure FieldData {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (T : Site d → Ω → Ω) (n : Ω → Site d → ℝ)
    (z : Ω → Site d → Fin 3) : Prop where
  prob : IsProbabilityMeasure P
  mp : ∀ a, MeasurePreserving (T a) P P
  bn : ∀ b, BM fun w => n w b
  mz : ∀ b, Measurable fun w => z w b
  sn : ∀ a w b, n (T a w) b = n w (a + b)
  sz : ∀ a w b, z (T a w) b = z w (a + b)

namespace FieldData

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {T : Site d → Ω → Ω} {n : Ω → Site d → ℝ}
  {z : Ω → Site d → Fin 3}

lemma integral_T (h : FieldData P T n z) (a : Site d) {f : Ω → ℝ} (hf : Measurable f) :
    ∫ w, f (T a w) ∂P = ∫ w, f w ∂P := by
  have := integral_map (μ := P) (h.mp a).measurable.aemeasurable (f := f) (hf.aestronglyMeasurable)
  rw [(h.mp a).map_eq] at this
  exact this.symm

lemma sind (h : FieldData P T n z) (i : Fin 3) (a b : Site d) (w : Ω) : ind z i b (T a w) = ind z i (a + b) w := by
  simp [ind, h.sz]

/-- One block functions have the same mean value at all blocks. -/
lemma one_block (h : FieldData P T n z) (i : Fin 3) (g : ℝ → ℝ) (hg : Measurable g) (k : Site d) :
    ∫ w, ind z i k w * g (n w k) ∂P = ∫ w, ind z i 0 w * g (n w 0) ∂P := by
  have := h.integral_T k (f := fun w => ind z i 0 w * g (n w 0))
    ((measurable_ind h.mz i 0).mul (hg.comp (h.bn 0).1))
  simp only [h.sind, h.sn, add_zero] at this
  exact this

/-- Exchange of the two blocks of a pair. -/
lemma two_block (h : FieldData P T n z) (i i' : Fin 3) (g : ℝ → ℝ → ℝ) (hg : Measurable (Function.uncurry g)) (k : Site d) :
    ∫ w, ind z i k w * ind z i' 0 w * g (n w k) (n w 0) ∂P
      = ∫ w, ind z i 0 w * ind z i' (-k) w * g (n w 0) (n w (-k)) ∂P := by
  have := h.integral_T k (f := fun w => ind z i 0 w * ind z i' (-k) w * g (n w 0) (n w (-k)))
    (((measurable_ind h.mz i 0).mul (measurable_ind h.mz i' (-k))).mul
      (hg.comp ((h.bn 0).1.prodMk (h.bn (-k)).1)))
  simp only [h.sind, h.sn, add_zero, add_neg_cancel] at this
  exact this

/-- The energy that is left when the energies of the domains of the types `1` and `2` are taken out. -/
theorem rest_lower (h : FieldData P T n z) (F : Finset (Site d)) (hF : ∀ k ∈ F, -k ∈ F) (h0 : (0 : Site d) ∈ F)
    {U : Site d → Ω → ℝ} (hU : ∀ k, BM (U k)) {j err : Site d → ℝ} (hj : ∀ k, 0 ≤ j k) (hjs : ∀ k, j (-k) = j k)
    (herr : ∀ k, 0 ≤ err k) {q : Ω → ℝ} (hq : BM q) {A : ℝ} (hA : 0 ≤ A)
    (hlow : ∀ k ∈ F, ∀ w, (if k = 0 then q w else 0) - A * j k * n w 0 * n w k - err k ≤ U k w)
    (ρ₁ ρ₂ : ℝ)
    (hno : ∀ k ∈ F, ∀ᵐ w ∂P, ¬ (z w 0 = 1 ∧ z w k = 2) ∧ ¬ (z w 0 = 2 ∧ z w k = 1)) :
    (1 / 2) * ∫ w, ind z 0 0 w * q w ∂P
      + A * ∑ k ∈ F, j k * (-(1 / 2) * ∫ w, ind z 0 0 w * n w 0 ^ 2 ∂P
          + (1 / 4) * ∫ w, ind z 0 0 w * ind z 0 k w * (n w 0 - n w k) ^ 2 ∂P
          - (1 / 2) * ∫ w, ind z 1 0 w * ind z 0 k w * (n w 0 - ρ₁) ^ 2 ∂P
          - (1 / 2) * ∫ w, ind z 2 0 w * ind z 0 k w * (n w 0 - ρ₂) ^ 2 ∂P)
      - (∑ k ∈ F, err k) * ∫ w, ind z 0 0 w ∂P
    ≤ (1 / 2) * ∑ k ∈ F, ∫ w, U k w ∂P
      + A * (∑ k ∈ F, j k) * (∫ w, ind z 1 0 w * (ρ₁ * n w 0 - ρ₁ ^ 2 / 2) ∂P)
      + A * (∑ k ∈ F, j k) * (∫ w, ind z 2 0 w * (ρ₂ * n w 0 - ρ₂ ^ 2 / 2) ∂P)
      - (1 / 2) * ∑ k ∈ F, ∫ w, ind z 1 0 w * ind z 1 k w *
          (U k w + A * j k * ((ρ₁ * n w 0 - ρ₁ ^ 2 / 2) + (ρ₁ * n w k - ρ₁ ^ 2 / 2))) ∂P
      - (1 / 2) * ∑ k ∈ F, ∫ w, ind z 2 0 w * ind z 2 k w *
          (U k w + A * j k * ((ρ₂ * n w 0 - ρ₂ ^ 2 / 2) + (ρ₂ * n w k - ρ₂ ^ 2 / 2))) ∂P := by
  haveI := h.prob
  have bi : ∀ i b, BM (ind z i b) := fun i b => BM.ind h.mz i b
  have bs : ∀ (ρ : ℝ) b, BM fun w => ρ * n w b - ρ ^ 2 / 2 := fun ρ b =>
    ((BM.const ρ).mul (h.bn b)).sub (BM.const _)
  have bd : ∀ (ρ : ℝ) b, BM fun w => (n w b - ρ) ^ 2 := fun ρ b => ((h.bn b).sub (BM.const ρ)).pow 2
  -- the two sides, pair by pair
  let L : Site d → Ω → ℝ := fun k w => (1 / 2) * U k w
    + (1 / 2) * (A * j k) * (ind z 1 0 w * (ρ₁ * n w 0 - ρ₁ ^ 2 / 2))
    + (1 / 2) * (A * j k) * (ind z 1 k w * (ρ₁ * n w k - ρ₁ ^ 2 / 2))
    + (1 / 2) * (A * j k) * (ind z 2 0 w * (ρ₂ * n w 0 - ρ₂ ^ 2 / 2))
    + (1 / 2) * (A * j k) * (ind z 2 k w * (ρ₂ * n w k - ρ₂ ^ 2 / 2))
    - (1 / 2) * (ind z 1 0 w * ind z 1 k w *
        (U k w + A * j k * ((ρ₁ * n w 0 - ρ₁ ^ 2 / 2) + (ρ₁ * n w k - ρ₁ ^ 2 / 2))))
    - (1 / 2) * (ind z 2 0 w * ind z 2 k w *
        (U k w + A * j k * ((ρ₂ * n w 0 - ρ₂ ^ 2 / 2) + (ρ₂ * n w k - ρ₂ ^ 2 / 2))))
  let Rk : Site d → Ω → ℝ := fun k w => (if k = 0 then (1 / 2 : ℝ) else 0) * (ind z 0 0 w * q w)
    + (A * j k) * (-(1 / 4)) * (ind z 0 0 w * n w 0 ^ 2)
    + (A * j k) * (-(1 / 4)) * (ind z 0 k w * n w k ^ 2)
    + (A * j k) * (1 / 4) * (ind z 0 0 w * ind z 0 k w * (n w 0 - n w k) ^ 2)
    + (A * j k) * (-(1 / 4)) * (ind z 1 0 w * ind z 0 k w * (n w 0 - ρ₁) ^ 2)
    + (A * j k) * (-(1 / 4)) * (ind z 1 k w * ind z 0 0 w * (n w k - ρ₁) ^ 2)
    + (A * j k) * (-(1 / 4)) * (ind z 2 0 w * ind z 0 k w * (n w 0 - ρ₂) ^ 2)
    + (A * j k) * (-(1 / 4)) * (ind z 2 k w * ind z 0 0 w * (n w k - ρ₂) ^ 2)
    + (-(1 / 2) * err k) * ind z 0 0 w + (-(1 / 2) * err k) * ind z 0 k w
  have hpt : ∀ k ∈ F, ∀ᵐ w ∂P, Rk k w ≤ L k w := by
    intro k hk
    filter_upwards [hno k hk] with w hw
    have h1 := hlow k hk w
    have h2 := herr k
    have h3 : 0 ≤ A * j k := mul_nonneg hA (hj k)
    have h4 : ∀ x y : ℝ, 0 ≤ (A * j k) * (x - y) ^ 2 := fun x y => mul_nonneg h3 (sq_nonneg _)
    by_cases hk0 : k = 0
    · subst hk0
      rw [if_pos rfl] at h1
      have h5 : z w 0 = 0 ∨ z w 0 = 1 ∨ z w 0 = 2 := by
        generalize z w 0 = y; fin_cases y <;> simp
      rcases h5 with h5 | h5 | h5 <;> simp only [Rk, L, ind, h5, if_true] <;> norm_num <;>
        nlinarith
    · rw [if_neg hk0] at h1
      have h5 : z w 0 = 0 ∨ z w 0 = 1 ∨ z w 0 = 2 := by
        generalize z w 0 = y; fin_cases y <;> simp
      have h6 : z w k = 0 ∨ z w k = 1 ∨ z w k = 2 := by
        generalize z w k = y; fin_cases y <;> simp
      rcases h5 with h5 | h5 | h5 <;> rcases h6 with h6 | h6 | h6 <;>
        first
        | (exfalso; exact hw.1 ⟨h5, h6⟩)
        | (exfalso; exact hw.2 ⟨h5, h6⟩)
        | (simp only [Rk, L, ind, h5, h6, if_neg hk0]; norm_num
           nlinarith [h4 (n w 0) (n w k)])
  have bL : ∀ k, BM (L k) := fun k => by
    refine BM.sub (BM.sub (BM.add (BM.add (BM.add (BM.add ?_ ?_) ?_) ?_) ?_) ?_) ?_
    · exact (BM.const _).mul (hU k)
    · exact (BM.const _).mul ((bi 1 0).mul (bs ρ₁ 0))
    · exact (BM.const _).mul ((bi 1 k).mul (bs ρ₁ k))
    · exact (BM.const _).mul ((bi 2 0).mul (bs ρ₂ 0))
    · exact (BM.const _).mul ((bi 2 k).mul (bs ρ₂ k))
    · exact (BM.const _).mul (((bi 1 0).mul (bi 1 k)).mul ((hU k).add ((BM.const _).mul ((bs ρ₁ 0).add (bs ρ₁ k)))))
    · exact (BM.const _).mul (((bi 2 0).mul (bi 2 k)).mul ((hU k).add ((BM.const _).mul ((bs ρ₂ 0).add (bs ρ₂ k)))))
  have bR : ∀ k, BM (Rk k) := fun k => by
    refine BM.add (BM.add (BM.add (BM.add (BM.add (BM.add (BM.add (BM.add (BM.add ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · exact (BM.const _).mul ((bi 0 0).mul hq)
    · exact (BM.const _).mul ((bi 0 0).mul ((h.bn 0).pow 2))
    · exact (BM.const _).mul ((bi 0 k).mul ((h.bn k).pow 2))
    · exact (BM.const _).mul (((bi 0 0).mul (bi 0 k)).mul (((h.bn 0).sub (h.bn k)).pow 2))
    · exact (BM.const _).mul (((bi 1 0).mul (bi 0 k)).mul (bd ρ₁ 0))
    · exact (BM.const _).mul (((bi 1 k).mul (bi 0 0)).mul (bd ρ₁ k))
    · exact (BM.const _).mul (((bi 2 0).mul (bi 0 k)).mul (bd ρ₂ 0))
    · exact (BM.const _).mul (((bi 2 k).mul (bi 0 0)).mul (bd ρ₂ k))
    · exact (BM.const _).mul (bi 0 0)
    · exact (BM.const _).mul (bi 0 k)
  have hsum : ∑ k ∈ F, ∫ w, Rk k w ∂P ≤ ∑ k ∈ F, ∫ w, L k w ∂P :=
    Finset.sum_le_sum fun k hk => integral_mono_ae ((bR k).integrable P) ((bL k).integrable P) (hpt k hk)
  -- the integrals of the left sides
  have eL : ∀ k, ∫ w, L k w ∂P = (1 / 2) * ∫ w, U k w ∂P
      + A * j k * (∫ w, ind z 1 0 w * (ρ₁ * n w 0 - ρ₁ ^ 2 / 2) ∂P)
      + A * j k * (∫ w, ind z 2 0 w * (ρ₂ * n w 0 - ρ₂ ^ 2 / 2) ∂P)
      - (1 / 2) * ∫ w, ind z 1 0 w * ind z 1 k w *
          (U k w + A * j k * ((ρ₁ * n w 0 - ρ₁ ^ 2 / 2) + (ρ₁ * n w k - ρ₁ ^ 2 / 2))) ∂P
      - (1 / 2) * ∫ w, ind z 2 0 w * ind z 2 k w *
          (U k w + A * j k * ((ρ₂ * n w 0 - ρ₂ ^ 2 / 2) + (ρ₂ * n w k - ρ₂ ^ 2 / 2))) ∂P := by
    intro k
    have c1 := (BM.const (Ω := Ω) (1 / 2)).mul (hU k)
    have c2 := (BM.const (Ω := Ω) ((1 / 2) * (A * j k))).mul ((bi 1 0).mul (bs ρ₁ 0))
    have c3 := (BM.const (Ω := Ω) ((1 / 2) * (A * j k))).mul ((bi 1 k).mul (bs ρ₁ k))
    have c4 := (BM.const (Ω := Ω) ((1 / 2) * (A * j k))).mul ((bi 2 0).mul (bs ρ₂ 0))
    have c5 := (BM.const (Ω := Ω) ((1 / 2) * (A * j k))).mul ((bi 2 k).mul (bs ρ₂ k))
    have c6 := (BM.const (Ω := Ω) (1 / 2)).mul (((bi 1 0).mul (bi 1 k)).mul
      ((hU k).add ((BM.const (A * j k)).mul ((bs ρ₁ 0).add (bs ρ₁ k)))))
    have c7 := (BM.const (Ω := Ω) (1 / 2)).mul (((bi 2 0).mul (bi 2 k)).mul
      ((hU k).add ((BM.const (A * j k)).mul ((bs ρ₂ 0).add (bs ρ₂ k)))))
    simp only [L]
    rw [integral_sub ((((((c1.add c2).add c3).add c4).add c5).sub c6).integrable P) (c7.integrable P),
      integral_sub ((((c1.add c2).add c3).add c4).add c5 |>.integrable P) (c6.integrable P),
      integral_add (((c1.add c2).add c3).add c4 |>.integrable P) (c5.integrable P),
      integral_add ((c1.add c2).add c3 |>.integrable P) (c4.integrable P),
      integral_add (c1.add c2 |>.integrable P) (c3.integrable P),
      integral_add (c1.integrable P) (c2.integrable P)]
    simp only [integral_const_mul]
    rw [h.one_block 1 (fun x => ρ₁ * x - ρ₁ ^ 2 / 2) (by fun_prop) k,
      h.one_block 2 (fun x => ρ₂ * x - ρ₂ ^ 2 / 2) (by fun_prop) k]
    ring
  have eR : ∀ k, ∫ w, Rk k w ∂P = (if k = 0 then (1 / 2 : ℝ) else 0) * (∫ w, ind z 0 0 w * q w ∂P)
      + (A * j k) * (-(1 / 2)) * (∫ w, ind z 0 0 w * n w 0 ^ 2 ∂P)
      + (A * j k) * (1 / 4) * (∫ w, ind z 0 0 w * ind z 0 k w * (n w 0 - n w k) ^ 2 ∂P)
      + (A * j k) * (-(1 / 4)) * (∫ w, ind z 1 0 w * ind z 0 k w * (n w 0 - ρ₁) ^ 2 ∂P)
      + (A * j k) * (-(1 / 4)) * (∫ w, ind z 1 0 w * ind z 0 (-k) w * (n w 0 - ρ₁) ^ 2 ∂P)
      + (A * j k) * (-(1 / 4)) * (∫ w, ind z 2 0 w * ind z 0 k w * (n w 0 - ρ₂) ^ 2 ∂P)
      + (A * j k) * (-(1 / 4)) * (∫ w, ind z 2 0 w * ind z 0 (-k) w * (n w 0 - ρ₂) ^ 2 ∂P)
      - err k * ∫ w, ind z 0 0 w ∂P := by
    intro k
    have c1 := (BM.const (Ω := Ω) (if k = 0 then (1 / 2 : ℝ) else 0)).mul ((bi 0 0).mul hq)
    have c2 := (BM.const (Ω := Ω) ((A * j k) * (-(1 / 4)))).mul ((bi 0 0).mul ((h.bn 0).pow 2))
    have c3 := (BM.const (Ω := Ω) ((A * j k) * (-(1 / 4)))).mul ((bi 0 k).mul ((h.bn k).pow 2))
    have c4 := (BM.const (Ω := Ω) ((A * j k) * (1 / 4))).mul (((bi 0 0).mul (bi 0 k)).mul (((h.bn 0).sub (h.bn k)).pow 2))
    have c5 := (BM.const (Ω := Ω) ((A * j k) * (-(1 / 4)))).mul (((bi 1 0).mul (bi 0 k)).mul (bd ρ₁ 0))
    have c6 := (BM.const (Ω := Ω) ((A * j k) * (-(1 / 4)))).mul (((bi 1 k).mul (bi 0 0)).mul (bd ρ₁ k))
    have c7 := (BM.const (Ω := Ω) ((A * j k) * (-(1 / 4)))).mul (((bi 2 0).mul (bi 0 k)).mul (bd ρ₂ 0))
    have c8 := (BM.const (Ω := Ω) ((A * j k) * (-(1 / 4)))).mul (((bi 2 k).mul (bi 0 0)).mul (bd ρ₂ k))
    have c9 := (BM.const (Ω := Ω) (-(1 / 2) * err k)).mul (bi 0 0)
    have c10 := (BM.const (Ω := Ω) (-(1 / 2) * err k)).mul (bi 0 k)
    simp only [Rk]
    rw [integral_add ((((((((c1.add c2).add c3).add c4).add c5).add c6).add c7).add c8).add c9 |>.integrable P)
        (c10.integrable P),
      integral_add (((((((c1.add c2).add c3).add c4).add c5).add c6).add c7).add c8 |>.integrable P) (c9.integrable P),
      integral_add ((((((c1.add c2).add c3).add c4).add c5).add c6).add c7 |>.integrable P) (c8.integrable P),
      integral_add (((((c1.add c2).add c3).add c4).add c5).add c6 |>.integrable P) (c7.integrable P),
      integral_add ((((c1.add c2).add c3).add c4).add c5 |>.integrable P) (c6.integrable P),
      integral_add (((c1.add c2).add c3).add c4 |>.integrable P) (c5.integrable P),
      integral_add ((c1.add c2).add c3 |>.integrable P) (c4.integrable P),
      integral_add (c1.add c2 |>.integrable P) (c3.integrable P),
      integral_add (c1.integrable P) (c2.integrable P)]
    simp only [integral_const_mul]
    have e1 := h.one_block 0 (fun x => x ^ 2) (by fun_prop) k
    have e2 := h.one_block 0 (fun _ => 1) (by fun_prop) k
    simp only [mul_one] at e2
    have e3 := h.two_block 1 0 (fun x _ => (x - ρ₁) ^ 2) (by fun_prop) k
    have e4 := h.two_block 2 0 (fun x _ => (x - ρ₂) ^ 2) (by fun_prop) k
    rw [e1, e2, e3, e4]
    ring
  simp_rw [eL, eR] at hsum
  -- exchange k and -k
  have flip : ∀ g : Site d → ℝ, ∑ k ∈ F, A * j k * (-(1 / 4)) * g (-k) = ∑ k ∈ F, A * j k * (-(1 / 4)) * g k := by
    intro g
    refine Finset.sum_nbij' (fun k => -k) (fun k => -k) hF hF (fun k _ => neg_neg k) (fun k _ => neg_neg k) ?_
    intro k _
    rw [hjs]
  have f1 := flip fun k => ∫ w, ind z 1 0 w * ind z 0 k w * (n w 0 - ρ₁) ^ 2 ∂P
  have f2 := flip fun k => ∫ w, ind z 2 0 w * ind z 0 k w * (n w 0 - ρ₂) ^ 2 ∂P
  have f3 : ∑ k ∈ F, (if k = 0 then (1 / 2 : ℝ) else 0) * (∫ w, ind z 0 0 w * q w ∂P)
      = (1 / 2) * ∫ w, ind z 0 0 w * q w ∂P := by
    rw [← Finset.sum_mul, Finset.sum_ite_eq' F 0, if_pos h0]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  rw [f1, f2, f3] at hsum
  simp only [Finset.mul_sum, Finset.sum_mul, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum ⊢
  refine le_trans (le_of_eq ?_) (hsum.trans (le_of_eq ?_))
  · have g1 : ∀ a : ℝ, ∑ k ∈ F, A * j k * -(1 / 4) * a + ∑ k ∈ F, A * j k * -(1 / 4) * a
        = ∑ k ∈ F, A * (j k * (-(1 / 2) * a)) := by
      intro a; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
    have g2 : ∀ g : Site d → ℝ, ∑ k ∈ F, A * (j k * (1 / 2 * g k)) = -(∑ k ∈ F, A * j k * -(1 / 4) * g k
        + ∑ k ∈ F, A * j k * -(1 / 4) * g k) := by
      intro g; rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have g3 : ∀ g : Site d → ℝ, ∑ k ∈ F, A * (j k * (1 / 4 * g k)) = ∑ k ∈ F, A * j k * (1 / 4) * g k := by
      intro g; exact Finset.sum_congr rfl fun k _ => by ring
    have g4 : ∀ a : ℝ, ∑ k ∈ F, A * (j k * (-(1 / 2) * a)) = ∑ k ∈ F, A * j k * -(1 / 2) * a := by
      intro a; exact Finset.sum_congr rfl fun k _ => by ring
    rw [g2, g2, g3, g4]
    ring
  · ring

end FieldData

end VdW
