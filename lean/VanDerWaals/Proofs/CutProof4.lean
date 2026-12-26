-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.CutProof3

/-!
# The properties of the cut partition for a stationary random field of densities
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace VdW

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- A stationary random field of densities `n` with means `m` and energies `w`, together with visible walls `Γ` and types `τ`. -/
structure Setup (P : Measure Ω) (T : Site d → Ω → Ω) (R : ℕ) (ρ₁ ρ₂ N c α : ℝ) (n m w : Ω → Site d → ℝ)
    (Γ : Ω → Set (Site d)) (τ : Ω → Site d → ℕ) : Prop where
  stat : Stationary P T
  c_pos : 0 < c
  α_pos : 0 < α
  ρ₁_nonneg : 0 ≤ ρ₁
  ρ_lt : ρ₁ < ρ₂
  n_meas : Measurable fun X => n X 0
  n_nonneg : ∀ X, 0 ≤ n X 0
  n_le : ∀ X, n X 0 ≤ N
  m_meas : ∀ b, Measurable fun X => m X b
  w_meas : Measurable fun X => w X 0
  w_shift : ∀ a X b, w (T a X) b = w X (a + b)
  w_bdd : ∃ Cw, ∀ X, |w X 0| ≤ Cw
  w_ge : ∀ᵐ X ∂P, ∀ b, c * min ((n X b - ρ₁) ^ 2) ((n X b - ρ₂) ^ 2) + α / 4 * (n X b - m X b) ^ 2 ≤ w X b
  Γ_meas : ∀ b, MeasurableSet {X | b ∈ Γ X}
  Γ_shift : ∀ a X b, b ∈ Γ (T a X) ↔ a + b ∈ Γ X
  τ_meas : ∀ b, Measurable fun X => τ X b
  walls : ∀ᵐ X ∂P, Walls R (gd ρ₁ ρ₂ (m X)) (Γ X) (τ X)

open Classical in
/-- The square of the distance of the density of the block `0` from the density of its type, and `0` if the block is bad. -/
noncomputable def vsq (ρ₁ ρ₂ : ℝ) (n m : Site d → ℝ) : ℝ :=
  (if gd ρ₁ ρ₂ m 1 0 then (n 0 - ρ₁) ^ 2 else 0) + (if gd ρ₁ ρ₂ m 2 0 then (n 0 - ρ₂) ^ 2 else 0)

lemma vsq_nonneg (ρ₁ ρ₂ : ℝ) (n m : Site d → ℝ) : 0 ≤ vsq ρ₁ ρ₂ n m := by
  unfold vsq
  split_ifs <;> positivity

/-- The integral over an event of a function with an almost sure bound there. -/
lemma setIntegral_le_of_ae {P : Measure Ω} {f g : Ω → ℝ} {A : Set Ω} (hA : MeasurableSet A)
    (hf : Integrable f P) (hg : Integrable g P) (hg0 : ∀ᵐ X ∂P, 0 ≤ g X) (h : ∀ᵐ X ∂P, X ∈ A → f X ≤ g X) :
    ∫ X in A, f X ∂P ≤ ∫ X, g X ∂P :=
  (setIntegral_mono_on_ae hf.integrableOn hg.integrableOn hA h).trans (setIntegral_le_integral hg hg0)

namespace Setup

variable {P : Measure Ω} {T : Site d → Ω → Ω} {R : ℕ} {ρ₁ ρ₂ N c α : ℝ} {n m w : Ω → Site d → ℝ}
  {Γ : Ω → Set (Site d)} {τ : Ω → Site d → ℕ}

lemma w_nonneg (S : Setup P T R ρ₁ ρ₂ N c α n m w Γ τ) : ∀ᵐ X ∂P, ∀ b, 0 ≤ w X b := by
  filter_upwards [S.w_ge] with X hX b
  have h1 : 0 ≤ min ((n X b - ρ₁) ^ 2) ((n X b - ρ₂) ^ 2) := le_min (sq_nonneg _) (sq_nonneg _)
  have h2 := S.c_pos
  have h3 := S.α_pos
  exact le_trans (by positivity) (hX b)

lemma w_int (S : Setup P T R ρ₁ ρ₂ N c α n m w Γ τ) : Integrable (fun X => w X 0) P := by
  haveI := S.stat.prob
  obtain ⟨Cw, hCw⟩ := S.w_bdd
  exact Integrable.of_bound S.w_meas.aestronglyMeasurable Cw (Eventually.of_forall hCw)

lemma sq_bdd (S : Setup P T R ρ₁ ρ₂ N c α n m w Γ τ) (X : Ω) (i : ℕ) :
    (n X 0 - (if i = 1 then ρ₁ else ρ₂)) ^ 2 ≤ (N + ρ₂) ^ 2 := by
  have h1 := S.n_nonneg X
  have h2 := S.n_le X
  have h3 := S.ρ₁_nonneg
  have h4 := S.ρ_lt
  split_ifs <;> exact sq_le_sq' (by linarith) (by linarith)

lemma sq_int (S : Setup P T R ρ₁ ρ₂ N c α n m w Γ τ) (i : ℕ) :
    Integrable (fun X => (n X 0 - (if i = 1 then ρ₁ else ρ₂)) ^ 2) P := by
  haveI := S.stat.prob
  refine Integrable.of_bound ((S.n_meas.sub_const _).pow_const 2).aestronglyMeasurable ((N + ρ₂) ^ 2)
    (Eventually.of_forall fun X => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact S.sq_bdd X i

lemma const_pos (S : Setup P T R ρ₁ ρ₂ N c α n m w Γ τ) : 0 < 1 / c + 8 / α := by
  have h2 := S.c_pos
  have h3 := S.α_pos
  positivity

/-- In a good block the energy `w` controls the square of the distance from the density of the type. -/
lemma sq_le (S : Setup P T R ρ₁ ρ₂ N c α n m w Γ τ) : ∀ᵐ X ∂P, ∀ i, gd ρ₁ ρ₂ (m X) i 0 →
    (n X 0 - (if i = 1 then ρ₁ else ρ₂)) ^ 2 ≤ (1 / c + 8 / α) * w X 0 := by
  filter_upwards [S.w_ge] with X hX i hi
  have hΔ : 0 < ρ₂ - ρ₁ := sub_pos.2 S.ρ_lt
  unfold gd at hi
  split_ifs at hi ⊢ with h1
  · exact good_bound S.c_pos S.α_pos hΔ (by rw [abs_sub_comm]; exact le_abs_self _) hi (hX 0)
  · exact good_bound S.c_pos S.α_pos hΔ (le_abs_self _) hi (by rw [min_comm]; exact hX 0)

lemma excl (S : Setup P T R ρ₁ ρ₂ N c α n m w Γ τ) (X : Ω) (b : Site d) :
    ¬ (gd ρ₁ ρ₂ (m X) 1 b ∧ gd ρ₁ ρ₂ (m X) 2 b) :=
  gd_excl S.ρ_lt (by rw [sub_self, abs_zero]; linarith [S.ρ_lt])

lemma vsq_meas (S : Setup P T R ρ₁ ρ₂ N c α n m w Γ τ) : Measurable fun X => vsq ρ₁ ρ₂ (n X) (m X) := by
  unfold vsq
  exact (Measurable.ite (measurableSet_gd S.m_meas 1 0) ((S.n_meas.sub_const _).pow_const 2) measurable_const).add
    (Measurable.ite (measurableSet_gd S.m_meas 2 0) ((S.n_meas.sub_const _).pow_const 2) measurable_const)

lemma vsq_le (S : Setup P T R ρ₁ ρ₂ N c α n m w Γ τ) (X : Ω) : vsq ρ₁ ρ₂ (n X) (m X) ≤ 2 * (N + ρ₂) ^ 2 := by
  have h1 := S.sq_bdd X 1
  have h2 := S.sq_bdd X 2
  rw [if_pos rfl] at h1
  rw [if_neg (by norm_num)] at h2
  have h3 := sq_nonneg (N + ρ₂)
  unfold vsq
  split_ifs <;> linarith

lemma vsq_int (S : Setup P T R ρ₁ ρ₂ N c α n m w Γ τ) : Integrable (fun X => vsq ρ₁ ρ₂ (n X) (m X)) P := by
  haveI := S.stat.prob
  refine Integrable.of_bound S.vsq_meas.aestronglyMeasurable (2 * (N + ρ₂) ^ 2) (Eventually.of_forall fun X => ?_)
  rw [Real.norm_of_nonneg (vsq_nonneg _ _ _ _)]
  exact S.vsq_le X

lemma vsq_le_w (S : Setup P T R ρ₁ ρ₂ N c α n m w Γ τ) :
    ∀ᵐ X ∂P, vsq ρ₁ ρ₂ (n X) (m X) ≤ (1 / c + 8 / α) * w X 0 := by
  filter_upwards [S.sq_le, S.w_nonneg] with X h1 h2
  have h3 := h1 1
  have h4 := h1 2
  rw [if_pos rfl] at h3
  rw [if_neg (by norm_num)] at h4
  have h5 : 0 ≤ (1 / c + 8 / α) * w X 0 := mul_nonneg S.const_pos.le (h2 0)
  unfold vsq
  split_ifs with e1 e2 e2
  · exact (S.excl X 0 ⟨e1, e2⟩).elim
  · rw [add_zero]; exact h3 e1
  · rw [zero_add]; exact h4 e2
  · rw [add_zero]; exact h5

/-- The mean energy of the blocks deep inside of the visible walls is at least a multiple of the density of the walls. -/
lemma mass (S : Setup P T R ρ₁ ρ₂ N c α n m w Γ τ) {s q K : ℕ}
    (hm : ∀ X b b', (∀ i, |b i - b' i| ≤ (s : ℤ)) → |m X b - m X b'| ≤ (ρ₂ - ρ₁) / 32) (hqs : q + s ≤ R) (hK : R + s ≤ K) :
    P.real {X | 0 ∈ Γ X} * ((2 * s + 1) ^ d * (min c (α / 4) * ((ρ₂ - ρ₁) / 32) ^ 2)) ≤
      (2 * K + 1) ^ d * ∫ X in inside Γ q, w X 0 ∂P := by
  obtain ⟨Cw, hCw⟩ := S.w_bdd
  refine mass_transport S.stat S.Γ_meas S.Γ_shift S.w_meas S.w_shift hCw S.w_nonneg hqs hK ?_
  filter_upwards [S.walls, S.w_ge] with X hX hw h0
  obtain ⟨b, h1, h2, h3, h4⟩ := hX.exists_cube h0
  refine ⟨b, fun i => by simpa using h1 i, h4, fun y hy => ?_⟩
  rw [gd_one, not_le] at h2
  rw [gd_two, not_le] at h3
  exact bad_bound S.c_pos S.α_pos (sub_pos.2 S.ρ_lt) h2 h3
    (hm X b y fun i => by rw [abs_sub_comm]; exact hy i) (hw y)

/-- The choice of the cut `j`. -/
lemma exists_cut (S : Setup P T R ρ₁ ρ₂ N c α n m w Γ τ) {k D : ℕ} {c₃ : ℝ} (hk : 1 ≤ k)
    (hu : ∀ i ≤ 2 * k, c₃ * P.real {X | 0 ∈ Γ X} ≤ ∫ X in inside Γ (i * D), w X 0 ∂P)
    (hbig : 2 * (N + ρ₂) ^ 2 + (1 / c + 8 / α) * c₃ <
      (1 + 1 / (8 * α * (1 / c + 8 / α))) ^ k * ((1 / c + 8 / α) * c₃)) :
    ∃ j, 1 ≤ j ∧ j + 1 ≤ 2 * k ∧
      α * ∫ X in inside Γ ((j - 1) * D) \ inside Γ (j * D), vsq ρ₁ ρ₂ (n X) (m X) ∂P ≤
        1 / 4 * ∫ X in inside Γ ((j + 1) * D), w X 0 ∂P := by
  haveI := S.stat.prob
  have hIm := measurableSet_inside S.Γ_meas
  have hv0 : ∀ A : Set Ω, 0 ≤ᵐ[P.restrict A] fun X => vsq ρ₁ ρ₂ (n X) (m X) := fun A =>
    Eventually.of_forall fun X => vsq_nonneg _ _ _ _
  obtain ⟨j, h1, h2, h3⟩ := VdW.exists_cut (a := fun i => ∫ X in inside Γ (i * D), vsq ρ₁ ρ₂ (n X) (m X) ∂P)
    (u := fun i => ∫ X in inside Γ (i * D), w X 0 ∂P) hk S.α_pos S.const_pos measureReal_nonneg
    (by
      rw [zero_mul, inside_zero]
      refine (setIntegral_mono S.vsq_int.integrableOn (integrable_const _).integrableOn S.vsq_le).trans ?_
      rw [setIntegral_const, smul_eq_mul, mul_comm])
    (fun i => integral_nonneg_of_ae (hv0 _))
    (fun i => setIntegral_mono_set S.vsq_int.integrableOn (hv0 _)
      (Eventually.of_forall fun _ hX => inside_anti Γ (Nat.mul_le_mul_right D (Nat.le_succ i)) hX))
    (fun i => by
      rw [← integral_const_mul]
      exact setIntegral_mono_ae S.vsq_int.integrableOn (S.w_int.const_mul _).integrableOn S.vsq_le_w)
    hu hbig
  refine ⟨j, h1, h2, ?_⟩
  rw [setIntegral_sdiff (hIm _) S.vsq_int.integrableOn (inside_anti Γ (Nat.mul_le_mul_right D (Nat.sub_le j 1)))]
  exact h3

/-! ## The properties of the partition -/

variable {j D : ℕ}

/-- The events of a cut lie in the layer number `j` of the visible walls. -/
lemma cut_event (S : Setup P T R ρ₁ ρ₂ N c α n m w Γ τ) (hj : 1 ≤ j) (hR : 2 * (j * D) + D ≤ 2 * R) :
    ∀ᵐ X ∂P, ∀ k ∈ near d D, cutZ (j * D) (Γ X) (τ X) 0 ≠ 0 →
      cutZ (j * D) (Γ X) (τ X) k ≠ cutZ (j * D) (Γ X) (τ X) 0 →
      cutZ (j * D) (Γ X) (τ X) k = 0 ∧ k ∈ Γ X ∧ X ∈ inside Γ ((j - 1) * D) \ inside Γ (j * D) := by
  filter_upwards [S.walls] with X hX k hk h0 h1
  obtain ⟨h2, h3, h4⟩ := hX.cutZ_cut hj hR (fun i => by simpa using mem_near.1 hk i) h0 h1
  simp only [Pi.zero_apply, sub_zero] at h3 h4
  exact ⟨h2, hX.cutZ_eq_zero.1 h2 k fun i => by simp only [Pi.zero_apply, sub_self, abs_zero]; exact Int.natCast_nonneg _, h3, h4⟩

lemma real_mem (S : Setup P T R ρ₁ ρ₂ N c α n m w Γ τ) (k : Site d) :
    P.real {X | k ∈ Γ X} = P.real {X | 0 ∈ Γ X} := by
  have h1 : T k ⁻¹' {X | 0 ∈ Γ X} = {X | k ∈ Γ X} := by
    ext X
    simp [S.Γ_shift]
  rw [← h1]
  exact congrArg ENNReal.toReal ((S.stat.mp k).measure_preimage (S.Γ_meas 0).nullMeasurableSet)

lemma real_cut (S : Setup P T R ρ₁ ρ₂ N c α n m w Γ τ) (hj : 1 ≤ j) (hR : 2 * (j * D) + D ≤ 2 * R) {k : Site d}
    (hk : k ∈ near d D) {i : Fin 3} (hi : i ≠ 0) :
    P.real {X | cutZ (j * D) (Γ X) (τ X) 0 = i ∧ cutZ (j * D) (Γ X) (τ X) k ≠ i} ≤ P.real {X | 0 ∈ Γ X} := by
  haveI := S.stat.prob
  rw [← S.real_mem k]
  refine real_mono_ae ?_
  filter_upwards [S.cut_event hj hR] with X hX h
  obtain ⟨rfl, h2⟩ := h
  exact (hX k hk hi h2).2.1

lemma real_zero (S : Setup P T R ρ₁ ρ₂ N c α n m w Γ τ) :
    P.real {X | cutZ (j * D) (Γ X) (τ X) 0 = 0} ≤ P.real {X | 0 ∈ Γ X} := by
  haveI := S.stat.prob
  refine real_mono_ae ?_
  filter_upwards [S.walls] with X hX h
  exact hX.cutZ_eq_zero.1 h 0 fun i => by simp only [Pi.zero_apply, sub_self, abs_zero]; exact Int.natCast_nonneg _

lemma ae_same (S : Setup P T R ρ₁ ρ₂ N c α n m w Γ τ) (hR : 2 * (j * D) + D ≤ 2 * R) {k : Site d}
    (hk : k ∈ near d D) : ∀ᵐ X ∂P, cutZ (j * D) (Γ X) (τ X) 0 ≠ 0 → cutZ (j * D) (Γ X) (τ X) k ≠ 0 →
      cutZ (j * D) (Γ X) (τ X) 0 = cutZ (j * D) (Γ X) (τ X) k := by
  filter_upwards [S.walls] with X hX h1 h2
  exact hX.cutZ_eq hR (fun i => by simpa using mem_near.1 hk i) h1 h2

/-- In the layers behind the cut the partition has the value `0`, also in all blocks at distance at most `D`. -/
lemma ae_inner (S : Setup P T R ρ₁ ρ₂ N c α n m w Γ τ) : ∀ᵐ X ∂P, X ∈ inside Γ ((j + 1) * D) →
    cutZ (j * D) (Γ X) (τ X) 0 = 0 ∧ ∀ k ∈ near d D, cutZ (j * D) (Γ X) (τ X) k = 0 := by
  filter_upwards [S.walls] with X hX h
  have key : ∀ k ∈ near d D, cutZ (j * D) (Γ X) (τ X) k = 0 := by
    intro k hk
    refine hX.cutZ_eq_zero.2 fun b hb => h b fun i => ?_
    have h1 := abs_le.1 (mem_near.1 hk i)
    have h2 := abs_le.1 (hb i)
    rw [add_mul, one_mul, abs_le]
    omega
  exact ⟨key 0 (mem_near.2 fun i => by simp), key⟩

/-- Without visible walls there is one domain. -/
lemma ae_one (S : Setup P T R ρ₁ ρ₂ N c α n m w Γ τ) (hR : j * D ≤ R) (h0 : P.real {X | 0 ∈ Γ X} = 0) :
    ∀ᵐ X ∂P, cutZ (j * D) (Γ X) (τ X) 0 ≠ 0 ∧ ∀ b, cutZ (j * D) (Γ X) (τ X) b = cutZ (j * D) (Γ X) (τ X) 0 := by
  haveI := S.stat.prob
  have h1 : ∀ᵐ X ∂P, 0 ∉ Γ X := by
    rw [ae_iff]
    simpa using (measureReal_eq_zero_iff (μ := P)).1 h0
  filter_upwards [S.walls, S.stat.ae_all h1] with X hX h2
  have h3 : ∀ b, b ∉ Γ X := fun b hb => h2 b ((S.Γ_shift b X 0).2 (by rwa [add_zero]))
  exact ⟨(hX.cutZ_of_empty h3 hR 0).1, fun b => (hX.cutZ_of_empty h3 hR b).2⟩

lemma measurableSet_Z (S : Setup P T R ρ₁ ρ₂ N c α n m w Γ τ) (q : ℕ) (b : Site d) (i : Fin 3) :
    MeasurableSet {X | cutZ q (Γ X) (τ X) b = i} :=
  measurable_cutZ S.Γ_meas S.τ_meas q b (measurableSet_singleton i)

/-- The densities in the domain with the value `i`. -/
lemma dens (S : Setup P T R ρ₁ ρ₂ N c α n m w Γ τ) (hR : j * D ≤ R) {i : Fin 3} (hi : i ≠ 0) :
    ∫ X in {X | cutZ (j * D) (Γ X) (τ X) 0 = i}, (n X 0 - (if (i : ℕ) = 1 then ρ₁ else ρ₂)) ^ 2 ∂P ≤
      (1 / c + 8 / α) * ∫ X, w X 0 ∂P +
        (N + ρ₂) ^ 2 * P.real {X | 0 ∉ Γ X ∧ τ X 0 ≠ lab R (gd ρ₁ ρ₂ (m X)) 0} := by
  haveI := S.stat.prob
  have hH : MeasurableSet {X | 0 ∉ Γ X ∧ τ X 0 ≠ lab R (gd ρ₁ ρ₂ (m X)) 0} :=
    (S.Γ_meas 0).compl.inter
      (measurableSet_eq_fun (S.τ_meas 0) (measurable_lab (measurableSet_gd S.m_meas) R 0)).compl
  have hI2 : Integrable ({X | 0 ∉ Γ X ∧ τ X 0 ≠ lab R (gd ρ₁ ρ₂ (m X)) 0}.indicator fun _ => (N + ρ₂) ^ 2) P :=
    (integrable_const _).indicator hH
  have hI1 := S.w_int.const_mul (1 / c + 8 / α)
  have h1 : ∫ X, ((1 / c + 8 / α) * w X 0 +
      {X | 0 ∉ Γ X ∧ τ X 0 ≠ lab R (gd ρ₁ ρ₂ (m X)) 0}.indicator (fun _ => (N + ρ₂) ^ 2) X) ∂P =
      (1 / c + 8 / α) * ∫ X, w X 0 ∂P +
        (N + ρ₂) ^ 2 * P.real {X | 0 ∉ Γ X ∧ τ X 0 ≠ lab R (gd ρ₁ ρ₂ (m X)) 0} := by
    rw [integral_add hI1 hI2, integral_const_mul, integral_indicator_const _ hH, smul_eq_mul, mul_comm (P.real _)]
  rw [← h1]
  have hn0 : ∀ X, 0 ≤ {X | 0 ∉ Γ X ∧ τ X 0 ≠ lab R (gd ρ₁ ρ₂ (m X)) 0}.indicator (fun _ => (N + ρ₂) ^ 2) X :=
    fun X => indicator_nonneg (fun _ _ => sq_nonneg _) X
  have hC := S.const_pos.le
  refine setIntegral_le_of_ae (S.measurableSet_Z _ _ _) (S.sq_int _) (hI1.add hI2) ?_ ?_
  · filter_upwards [S.w_nonneg] with X hX
    exact add_nonneg (mul_nonneg hC (hX 0)) (hn0 X)
  · filter_upwards [S.w_nonneg, S.sq_le, S.walls] with X hw hs hX hZ
    replace hZ : cutZ (j * D) (Γ X) (τ X) 0 = i := hZ
    by_cases hh : X ∈ {X | 0 ∉ Γ X ∧ τ X 0 ≠ lab R (gd ρ₁ ρ₂ (m X)) 0}
    · rw [indicator_of_mem hh]
      exact (S.sq_bdd X _).trans (le_add_of_nonneg_left (mul_nonneg hC (hw 0)))
    · refine (hs _ ?_).trans (le_add_of_nonneg_right (hn0 X))
      rw [← hZ] at hi ⊢
      by_cases h0 : (0 : Site d) ∈ Γ X
      · exact hX.cutZ_good hR h0 hi
      · have h2 : τ X 0 = lab R (gd ρ₁ ρ₂ (m X)) 0 := by
          by_contra hne
          exact hh ⟨h0, hne⟩
        rw [hX.cutZ_type hR h0, h2]
        refine lab_spec ?_ fun i => by simp
        rw [← h2]
        rcases hX.types 0 h0 with e | e <;> rw [e] <;> norm_num

/-- The blocks at the cuts: their energy is an integral over the layer number `j`. -/
lemma cost (S : Setup P T R ρ₁ ρ₂ N c α n m w Γ τ) (hj : 1 ≤ j) (hR : 2 * (j * D) + D ≤ 2 * R) :
    ∫ X in {X | cutZ (j * D) (Γ X) (τ X) 0 = 1 ∧ ∃ k ∈ near d D, cutZ (j * D) (Γ X) (τ X) k ≠ 1},
        (n X 0 - ρ₁) ^ 2 ∂P +
      ∫ X in {X | cutZ (j * D) (Γ X) (τ X) 0 = 2 ∧ ∃ k ∈ near d D, cutZ (j * D) (Γ X) (τ X) k ≠ 2},
        (n X 0 - ρ₂) ^ 2 ∂P ≤
      ∫ X in inside Γ ((j - 1) * D) \ inside Γ (j * D), vsq ρ₁ ρ₂ (n X) (m X) ∂P := by
  haveI := S.stat.prob
  have hU : ∀ i : Fin 3, MeasurableSet
      {X | cutZ (j * D) (Γ X) (τ X) 0 = i ∧ ∃ k ∈ near d D, cutZ (j * D) (Γ X) (τ X) k ≠ i} := by
    intro i
    have : {X | cutZ (j * D) (Γ X) (τ X) 0 = i ∧ ∃ k ∈ near d D, cutZ (j * D) (Γ X) (τ X) k ≠ i} =
        {X | cutZ (j * D) (Γ X) (τ X) 0 = i} ∩ ⋃ k ∈ near d D, {X | cutZ (j * D) (Γ X) (τ X) k = i}ᶜ := by
      ext X
      simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_compl_iff, exists_prop]
    rw [this]
    exact (S.measurableSet_Z _ _ _).inter
      (Finset.measurableSet_biUnion _ fun k _ => (S.measurableSet_Z _ _ _).compl)
  have hE := (measurableSet_inside S.Γ_meas ((j - 1) * D)).diff (measurableSet_inside S.Γ_meas (j * D))
  have hi1 := S.sq_int 1
  have hi2 := S.sq_int 2
  simp only [if_pos] at hi1
  rw [show (if (2 : ℕ) = 1 then ρ₁ else ρ₂) = ρ₂ from rfl] at hi2
  rw [← integral_indicator (hU 1), ← integral_indicator (hU 2), ← integral_indicator hE,
    ← integral_add (hi1.indicator (hU 1)) (hi2.indicator (hU 2))]
  refine integral_mono_ae ((hi1.indicator (hU 1)).add (hi2.indicator (hU 2))) (S.vsq_int.indicator hE) ?_
  have hle : j * D ≤ R := by omega
  filter_upwards [S.cut_event hj hR, S.walls] with X hc hX
  have hv := vsq_nonneg ρ₁ ρ₂ (n X) (m X)
  have key : ∀ i : Fin 3, i ≠ 0 →
      X ∈ {X | cutZ (j * D) (Γ X) (τ X) 0 = i ∧ ∃ k ∈ near d D, cutZ (j * D) (Γ X) (τ X) k ≠ i} →
      X ∈ inside Γ ((j - 1) * D) \ inside Γ (j * D) ∧ gd ρ₁ ρ₂ (m X) i 0 := by
    rintro i hi ⟨h1, k, hk, h2⟩
    subst h1
    have h3 := (hc k hk hi h2).2.2
    exact ⟨h3, hX.cutZ_good hle (h3.1 0 fun i => by simp only [Pi.zero_apply, abs_zero]; exact Int.natCast_nonneg _) hi⟩
  by_cases h1 : X ∈ {X | cutZ (j * D) (Γ X) (τ X) 0 = 1 ∧ ∃ k ∈ near d D, cutZ (j * D) (Γ X) (τ X) k ≠ 1}
  · have h2 : X ∉ {X | cutZ (j * D) (Γ X) (τ X) 0 = 2 ∧ ∃ k ∈ near d D, cutZ (j * D) (Γ X) (τ X) k ≠ 2} := by
      rintro ⟨h2, -⟩
      exact absurd (h1.1.symm.trans h2) (by decide)
    obtain ⟨h3, h4⟩ := key 1 (by decide) h1
    replace h4 : gd ρ₁ ρ₂ (m X) 1 0 := h4
    rw [indicator_of_mem h1, indicator_of_notMem h2, indicator_of_mem h3, add_zero, vsq, if_pos h4]
    refine le_add_of_nonneg_right ?_
    split_ifs <;> positivity
  · rw [indicator_of_notMem h1, zero_add]
    by_cases h2 : X ∈ {X | cutZ (j * D) (Γ X) (τ X) 0 = 2 ∧ ∃ k ∈ near d D, cutZ (j * D) (Γ X) (τ X) k ≠ 2}
    · obtain ⟨h3, h4⟩ := key 2 (by decide) h2
      replace h4 : gd ρ₁ ρ₂ (m X) 2 0 := h4
      rw [indicator_of_mem h2, indicator_of_mem h3, vsq, if_pos h4]
      refine le_add_of_nonneg_left ?_
      split_ifs <;> positivity
    · rw [indicator_of_notMem h2]
      exact indicator_nonneg (fun _ _ => vsq_nonneg _ _ _ _) X

end Setup

end VdW
