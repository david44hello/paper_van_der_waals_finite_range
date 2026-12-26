-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.States
public import VanDerWaals.Proofs.Local

/-!
# Compactness of the states with bounded entropy

A configuration with hard core has at most one point in each small cell. It is encoded by a point of the compact space
`(Fin d → ℤ) → [0,1]^d`: the position of the point in each cell, or the corner `(1, …, 1)` if the cell is empty.
The laws of the codes have a weakly convergent subsequence. A bound of the relative entropy in a bounded region makes the
laws in this region uniformly absolutely continuous, so the probabilities of all local events converge.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InformationTheory
open scoped ENNReal NNReal

namespace VdW

variable {d : ℕ}

/-! ## Uniform absolute continuity -/

/-- Laws with bounded relative entropy are uniformly absolutely continuous. -/
theorem uac_of_klDiv {α : Type*} [MeasurableSpace α] (ρ : Measure α) [IsProbabilityMeasure ρ] {K : ℝ≥0∞}
    (hK : K ≠ ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ ∀ μ : Measure α, IsProbabilityMeasure μ → klDiv μ ρ ≤ K →
      ∀ A, MeasurableSet A → ρ A ≤ δ → μ A ≤ ε := by
  rcases eq_or_ne ε ∞ with rfl | hεt
  · exact ⟨1, one_ne_zero, fun _ _ _ _ _ _ => le_top⟩
  have he : 0 < ε.toReal := ENNReal.toReal_pos hε hεt
  set M : ℝ := (K.toReal + 1) / ε.toReal with hM
  have hM0 : 0 < M := by positivity
  refine ⟨ENNReal.ofReal (Real.exp (-M)), by simp [Real.exp_pos], fun μ hμ hkl A hA hρ => ?_⟩
  have hρ' : ρ.real A ≤ Real.exp (-M) := ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hρ
  have hexp : (fun x => Real.exp (A.indicator (fun _ => M) x))
      = fun x => 1 + A.indicator (fun _ => Real.exp M - 1) x := by
    funext x
    by_cases hx : x ∈ A <;> simp [hx]
  have hint : Integrable (fun x => 1 + A.indicator (fun _ => Real.exp M - 1) x) ρ :=
    (integrable_const _).add ((integrable_const _).indicator hA)
  have h1 := integral_le_klDiv_add_log (μ := μ) (π := ρ) (g := A.indicator fun _ => M) MeasurableSet.univ
    (by simp) (measurable_const.indicator hA) (ne_top_of_le_ne_top hK hkl) ((integrable_const _).indicator hA)
    (by rw [hexp]; exact hint.integrableOn)
  rw [hexp, setIntegral_univ, integral_add (integrable_const _) ((integrable_const _).indicator hA),
    integral_indicator_const _ hA, integral_indicator_const _ hA] at h1
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
  have h2 : ρ.real A * (Real.exp M - 1) ≤ 1 := by
    have h3 : 0 ≤ Real.exp M - 1 := by linarith [Real.add_one_le_exp M]
    calc ρ.real A * (Real.exp M - 1) ≤ Real.exp (-M) * (Real.exp M - 1) := by gcongr
      _ = 1 - Real.exp (-M) := by rw [mul_sub, ← Real.exp_add]; simp
      _ ≤ 1 := by linarith [Real.exp_pos (-M)]
  have h0 : 0 ≤ ρ.real A * (Real.exp M - 1) :=
    mul_nonneg measureReal_nonneg (by linarith [Real.add_one_le_exp M])
  have h4 : Real.log (1 + ρ.real A * (Real.exp M - 1)) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 1 + ρ.real A * (Real.exp M - 1)) (by linarith)
    linarith
  have h5 : (klDiv μ ρ).toReal ≤ K.toReal := ENNReal.toReal_mono hK hkl
  have h6 : μ.real A * M ≤ K.toReal + 1 := by linarith
  have h7 : μ.real A ≤ ε.toReal := by
    rw [hM, mul_div_assoc', div_le_iff₀ he, mul_comm] at h6
    exact le_of_mul_le_mul_left h6 (by positivity)
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) hεt).1 h7

/-- Weak convergence of uniformly absolutely continuous laws implies the convergence of the probability of every event. -/
theorem tendsto_of_weak_of_uac {T : Type*} [TopologicalSpace T] [TopologicalSpace.PseudoMetrizableSpace T]
    [MeasurableSpace T] [BorelSpace T] {ν : ℕ → ProbabilityMeasure T} {ν' : ProbabilityMeasure T}
    (h : Tendsto ν atTop (𝓝 ν')) (ρ : Measure T) [IsFiniteMeasure ρ]
    (hac : ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ ∀ n A, MeasurableSet A → ρ A ≤ δ → (ν n : Measure T) A ≤ ε)
    {G : Set T} (hG : MeasurableSet G) :
    Tendsto (fun n => (ν n : Measure T) G) atTop (𝓝 ((ν' : Measure T) G)) := by
  have upper : ∀ B : Set T, MeasurableSet B → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, (ν n : Measure T).real B ≤ (ν' : Measure T).real B + ε := by
    intro B hB ε hε
    have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := by simpa using hε
    obtain ⟨δ, hδ, hδ2⟩ := hac _ hε2
    obtain ⟨C, hCB, hC, hC2⟩ := hB.exists_isClosed_diff_lt (μ := ρ) (measure_ne_top _ _) hδ
    have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hC
    have h2 : (ν' : Measure T) C < (ν' : Measure T) C + ENNReal.ofReal (ε / 2) :=
      ENNReal.lt_add_right (measure_ne_top _ _) hε2
    filter_upwards [eventually_lt_of_limsup_lt (h1.trans_lt h2)] with n hn
    have h3 : (ν n : Measure T) B ≤ (ν' : Measure T) B + ENNReal.ofReal ε := by
      calc (ν n : Measure T) B ≤ (ν n : Measure T) C + (ν n : Measure T) (B \ C) := by
            rw [measure_add_diff hC.measurableSet.nullMeasurableSet, union_eq_self_of_subset_left hCB]
        _ ≤ ((ν' : Measure T) C + ENNReal.ofReal (ε / 2)) + ENNReal.ofReal (ε / 2) :=
            add_le_add hn.le (hδ2 n _ (hB.diff hC.measurableSet) hC2.le)
        _ = (ν' : Measure T) C + ENNReal.ofReal ε := by
            rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
        _ ≤ _ := by gcongr
    have h4 := ENNReal.toReal_mono (by finiteness) h3
    rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_ofReal hε.le] at h4
  have hreal : Tendsto (fun n => (ν n : Measure T).real G) atTop (𝓝 ((ν' : Measure T).real G)) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [upper G hG (ε / 2) (by positivity), upper Gᶜ hG.compl (ε / 2) (by positivity)] with n h1 h2
    rw [probReal_compl_eq_one_sub hG, probReal_compl_eq_one_sub hG] at h2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have := (ENNReal.continuous_ofReal.tendsto _).comp hreal
  simpa [Function.comp_def, measureReal_def] using this

/-! ## Codes of configurations -/

/-- The code of a configuration: a point of the unit cube for each small cell. -/
abbrev Code (d : ℕ) := (Fin d → ℤ) → Fin d → Icc (0:ℝ) 1

/-- The point of the cell `i` with relative position `y`. -/
noncomputable def cellPos (i : Fin d → ℤ) (y : Fin d → Icc (0:ℝ) 1) : Pt d :=
  fun k => ((i k : ℝ) + y k) / ((d : ℝ) + 1)

/-- The configuration of a code. -/
noncomputable def decode (z : Code d) : Conf d := ⟨{x | cellPos (fl x) (z (fl x)) = x}⟩

open Classical in
/-- The code of a configuration. -/
noncomputable def encode (X : Conf d) : Code d := fun i =>
  if X ∈ hit (fl ⁻¹' {i}) then fun k => projIcc 0 1 zero_le_one (((d : ℝ) + 1) * cellPt i X k - i k) else fun _ => 1

open Classical in
/-- The code in which the cells outside of `F` are made empty. -/
noncomputable def keep (F : Set (Fin d → ℤ)) (z : Code d) : Code d := fun i => if i ∈ F then z i else fun _ => 1

lemma measurable_cellPos (i : Fin d → ℤ) : Measurable (cellPos i) := by
  refine measurable_pi_iff.2 fun k => ?_
  unfold cellPos
  fun_prop

lemma measurable_decode : Measurable (decode (d := d)) := by
  refine measurable_conf fun B hB => ?_
  have : {z : Code d | ((decode z).pts ∩ B).Nonempty}
      = ⋃ i, (fun z : Code d => cellPos i (z i)) ⁻¹' (B ∩ fl ⁻¹' {i}) := by
    ext z
    simp only [mem_setOf_eq, mem_iUnion, mem_preimage, mem_inter_iff, mem_singleton_iff, decode]
    constructor
    · rintro ⟨x, hx, hxB⟩
      have hx : cellPos (fl x) (z (fl x)) = x := hx
      exact ⟨fl x, by rw [hx]; exact ⟨hxB, rfl⟩⟩
    · rintro ⟨i, h1, h2⟩
      refine ⟨cellPos i (z i), ?_, h1⟩
      change cellPos (fl (cellPos i (z i))) (z (fl (cellPos i (z i)))) = cellPos i (z i)
      rw [h2]
  rw [this]
  exact MeasurableSet.iUnion fun i => ((measurable_cellPos i).comp (measurable_pi_apply i))
    (hB.inter (measurable_fl (measurableSet_singleton i)))

lemma measurable_encode : Measurable (encode (d := d)) := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold encode
  refine Measurable.ite (measurableSet_hit (measurable_fl (measurableSet_singleton i))) ?_ measurable_const
  refine measurable_pi_iff.2 fun k => ?_
  refine continuous_projIcc.measurable.comp ?_
  exact (((measurable_pi_apply k).comp (measurable_cellPt i)).const_mul _).sub_const _

lemma continuous_keep (F : Set (Fin d → ℤ)) : Continuous (keep F) := by
  refine continuous_pi fun i => ?_
  unfold keep
  split_ifs
  · exact continuous_apply i
  · exact continuous_const

lemma encode_of_mem {X : Conf d} (hX : HC X) {x : Pt d} (hx : x ∈ X.pts) :
    encode X (fl x) = fun k => projIcc 0 1 zero_le_one (((d : ℝ) + 1) * x k - fl x k) := by
  have h : X ∈ hit (fl ⁻¹' {fl x}) := ⟨x, hx, rfl⟩
  simp only [encode, if_pos h, cellPt_eq hX hx]

lemma encode_of_notMem {X : Conf d} {i : Fin d → ℤ} (h : X ∉ hit (fl ⁻¹' {i})) : encode X i = fun _ => 1 := by
  simp only [encode, if_neg h]

lemma cellPos_projIcc (x : Pt d) :
    cellPos (fl x) (fun k => projIcc 0 1 zero_le_one (((d : ℝ) + 1) * x k - fl x k)) = x := by
  funext k
  have hd : (0:ℝ) < (d:ℝ) + 1 := by positivity
  have h1 := Int.floor_le (((d : ℝ) + 1) * x k)
  have h2 := (Int.lt_floor_add_one (((d : ℝ) + 1) * x k)).le
  have h3 : ((d : ℝ) + 1) * x k - fl x k ∈ Icc (0:ℝ) 1 := by
    constructor <;> simp only [fl] <;> linarith
  simp only [cellPos]
  rw [projIcc_of_mem zero_le_one h3, div_eq_iff hd.ne']
  ring

lemma fl_cellPos_one (hd : 1 ≤ d) (i : Fin d → ℤ) : fl (cellPos i fun _ => 1) ≠ i := by
  intro h
  have h1 := congrFun h ⟨0, hd⟩
  have hd : ((d:ℝ) + 1) ≠ 0 := by positivity
  simp only [fl, cellPos] at h1
  rw [mul_div_cancel₀ _ hd] at h1
  simp at h1

/-- A configuration with hard core is determined by its code. -/
lemma decode_encode (hd : 1 ≤ d) {X : Conf d} (hX : HC X) : decode (encode X) = X := by
  ext x
  change cellPos (fl x) (encode X (fl x)) = x ↔ x ∈ X.pts
  constructor
  · intro h
    by_cases h1 : X ∈ hit (fl ⁻¹' {fl x})
    · obtain ⟨y, hy, hy2⟩ := h1
      have hy2 : fl y = fl x := hy2
      rw [← hy2, encode_of_mem hX hy, cellPos_projIcc] at h
      rwa [← h]
    · rw [encode_of_notMem h1] at h
      exact absurd (congrArg fl h) (fl_cellPos_one hd _)
  · intro hx
    rw [encode_of_mem hX hx, cellPos_projIcc]

/-- The code of the part of a configuration in a union of cells. -/
lemma encode_restrict {X : Conf d} (hX : HC X) (F : Set (Fin d → ℤ)) :
    encode (X.restrict (fl ⁻¹' F)) = keep F (encode X) := by
  funext i
  by_cases hi : i ∈ F
  · simp only [keep, if_pos hi]
    by_cases h : X ∈ hit (fl ⁻¹' {i})
    · obtain ⟨y, hy, rfl⟩ := h
      rw [encode_of_mem hX hy, encode_of_mem (hX.restrict _) (show y ∈ (X.restrict (fl ⁻¹' F)).pts from ⟨hy, hi⟩)]
    · rw [encode_of_notMem h, encode_of_notMem]
      rintro ⟨y, hy, hy2⟩
      exact h ⟨y, hy.1, hy2⟩
  · simp only [keep, if_neg hi]
    refine encode_of_notMem ?_
    rintro ⟨y, hy, hy2⟩
    have hy2 : fl y = i := hy2
    exact hi (hy2 ▸ hy.2)

lemma decode_keep (F : Set (Fin d → ℤ)) {U : Set (Pt d)} (hU : U ⊆ fl ⁻¹' F) (z : Code d) :
    (decode (keep F z)).restrict U = (decode z).restrict U := by
  ext x
  simp only [Conf.restrict, decode, mem_inter_iff, mem_setOf_eq, and_congr_left_iff]
  intro hx
  have : fl x ∈ F := hU hx
  simp only [keep, if_pos this]

/-! ## The entropy in a bounded union of cells -/

/-- The cells with coordinates in `{-N, …, N-1}`. -/
def cellBox (d : ℕ) (N : ℕ) : Set (Fin d → ℤ) := {i | ∀ k, -(N:ℤ) ≤ i k ∧ i k < N}

lemma measurableSet_cells (F : Set (Fin d → ℤ)) : MeasurableSet (fl ⁻¹' F : Set (Pt d)) :=
  measurable_fl (Set.to_countable F).measurableSet

lemma cells_subset_cube (N : ℕ) : (fl ⁻¹' cellBox d N : Set (Pt d)) ⊆ cube (fun _ => -(N:ℝ)) (2 * N) := by
  intro x hx k _
  have h := hx k
  simp only [fl] at h
  have h1 : (-(N:ℝ)) ≤ ((d:ℝ) + 1) * x k := by
    have := Int.le_floor.1 h.1; push_cast at this; exact this
  have h2 : ((d:ℝ) + 1) * x k < N := by
    have := Int.floor_lt.1 h.2; push_cast at this; exact this
  have hd : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  constructor
  · by_contra hlt
    have hlt := not_le.1 hlt
    nlinarith
  · by_contra hlt
    have hlt := not_lt.1 hlt
    nlinarith

lemma exists_cells (L : ℝ) : ∃ N : ℕ, 0 < N ∧
    (Set.univ.pi fun _ : Fin d => Ico (-L) L) ⊆ fl ⁻¹' cellBox d N := by
  obtain ⟨N, hN⟩ := exists_nat_gt (((d:ℝ) + 1) * |L|)
  have hd : (0:ℝ) < (d:ℝ) + 1 := by positivity
  refine ⟨N, ?_, fun x hx k => ?_⟩
  · have : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
    exact_mod_cast this
  · have h := hx k (mem_univ k)
    have h1 := neg_abs_le L
    have h2 := le_abs_self L
    simp only [fl]
    constructor
    · refine Int.le_floor.2 ?_
      push_cast
      nlinarith [h.1]
    · refine Int.floor_lt.2 ?_
      push_cast
      nlinarith [h.2]

/-- The relative entropy in a bounded union of cells is bounded, uniformly for all states with entropy at least `-c`. -/
lemma relEnt_cells_le (c : ℝ) {N : ℕ} (hN : 0 < N) : ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ ω : Measure (Conf d), IsState ω →
    ((-c : ℝ) : EReal) ≤ entropyDensity ω → relEnt ω (fl ⁻¹' cellBox d N) ≤ K := by
  refine ⟨ENNReal.ofReal (1 + c) * ENNReal.ofReal ((2 * N) ^ d), by finiteness, fun ω hω hc => ?_⟩
  haveI := hω.prob
  have hN' : (0:ℝ) < 2 * N := by positivity
  rw [entropyDensity_eq hω] at hc
  have h1 : relDens ω ≤ ENNReal.ofReal (1 + c) := by
    rcases eq_or_ne (relDens ω) ∞ with h | h
    · rw [h] at hc
      simp at hc
    · obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, relDens ω = r := ⟨_, (ENNReal.coe_toNNReal h).symm⟩
      rw [hr] at hc ⊢
      have e2 : ((r : ℝ≥0∞) : EReal) = ((r : ℝ) : EReal) := rfl
      rw [e2, ← EReal.coe_one, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hc
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  calc relEnt ω (fl ⁻¹' cellBox d N) ≤ relEnt ω (cube (fun _ => -(N:ℝ)) (2 * N)) :=
        relEnt_mono (measurableSet_cells _) (measurableSet_cube _ _) (bdd_cube _ hN'.le).volume_ne_top
          (cells_subset_cube N)
    _ = relEnt ω (box d (2 * N)) := relEnt_cube hω _ hN'.le
    _ ≤ relDens ω * ENNReal.ofReal ((2 * N) ^ d) := relEnt_box_le hN'
    _ ≤ _ := by gcongr

/-! ## Convergence of the probabilities of local events -/

/-- The law of the code of a state. -/
noncomputable def codeLaw (ω : Measure (Conf d)) (h : IsState ω) : ProbabilityMeasure (Code d) :=
  ⟨ω.map encode, haveI := h.prob; isProb_map measurable_encode⟩

/-- If the laws of the codes converge weakly, then the probabilities of all local events converge. -/
theorem tendsto_local (hd : 1 ≤ d) (c : ℝ) {ω : ℕ → Measure (Conf d)} (hω : ∀ n, IsState (ω n))
    (hc : ∀ n, ((-c : ℝ) : EReal) ≤ entropyDensity (ω n)) {ν' : ProbabilityMeasure (Code d)}
    (h : Tendsto (fun n => codeLaw (ω n) (hω n)) atTop (𝓝 ν')) {N : ℕ} (hN : 0 < N)
    {U : Set (Pt d)} (hU : MeasurableSet U) (hUN : U ⊆ fl ⁻¹' cellBox d N) {A : Set (Conf d)}
    (hA : MeasurableSet A) :
    Tendsto (fun n => ω n ((fun X : Conf d => X.restrict U) ⁻¹' A)) atTop
      (𝓝 ((ν' : Measure (Code d)).map decode ((fun X : Conf d => X.restrict U) ⁻¹' A))) := by
  set F := cellBox d N with hF
  set V : Set (Pt d) := fl ⁻¹' F with hVdef
  have hVm : MeasurableSet V := measurableSet_cells F
  have hV : volume V ≠ ∞ := ((bdd_cube _ (by positivity)).mono (cells_subset_cube N)).volume_ne_top
  haveI := isProbabilityMeasure_poi hV
  haveI := isProb_map (μ := poi V) measurable_encode
  obtain ⟨K, hK, hK2⟩ := relEnt_cells_le (d := d) c hN
  have hkm : Measurable (keep F) := (continuous_keep F).measurable
  have hAU : MeasurableSet ((fun X : Conf d => X.restrict U) ⁻¹' A) := measurable_restrict hU hA
  set G : Set (Code d) := decode ⁻¹' ((fun X : Conf d => X.restrict U) ⁻¹' A) with hGdef
  have hG : MeasurableSet G := measurable_decode hAU
  have hGk : keep F ⁻¹' G = G := by
    ext z
    simp only [hGdef, mem_preimage, decode_keep F hUN]
  have hmap : ∀ n, (((codeLaw (ω n) (hω n)).map (keep F) : ProbabilityMeasure (Code d)) : Measure (Code d))
      = ((ω n).map fun X => X.restrict V).map encode := by
    intro n
    change ((ω n).map encode).map (keep F) = _
    rw [Measure.map_map hkm measurable_encode, Measure.map_map measurable_encode (measurable_restrict hVm)]
    refine Measure.map_congr ?_
    filter_upwards [(hω n).hardcore] with X hX
    exact (encode_restrict hX F).symm
  have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h (continuous_keep F)
  have h2 := tendsto_of_weak_of_uac h1 ((poi V).map encode) ?_ hG
  · rw [Measure.map_apply measurable_decode hAU]
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hkm hG, hGk] at h2
    refine h2.congr fun n => ?_
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hkm hG, hGk]
    change (ω n).map encode G = _
    rw [Measure.map_apply measurable_encode hG]
    refine measure_congr ?_
    filter_upwards [(hω n).hardcore] with X hX
    change (decode (encode X)).restrict U ∈ A ↔ X.restrict U ∈ A
    rw [decode_encode hd hX]
  · intro ε hε
    obtain ⟨δ, hδ, hδ2⟩ := uac_of_klDiv ((poi V).map encode) hK hε
    refine ⟨δ, hδ, fun n B hB hB2 => ?_⟩
    refine hδ2 _ inferInstance ?_ B hB hB2
    rw [hmap n]
    haveI := (hω n).prob
    haveI := isProb_map (μ := ω n) (measurable_restrict hVm)
    exact (klDiv_map_le _ _ measurable_encode).trans (hK2 _ (hω n) (hc n))

/-! ## The limit is a state -/

/-- The cube `[-L, L)^d`. -/
def sbox (d : ℕ) (L : ℝ) : Set (Pt d) := Set.univ.pi fun _ => Ico (-L) L

lemma measurableSet_sbox (L : ℝ) : MeasurableSet (sbox d L) := MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma mem_sbox_of_norm_lt {x : Pt d} {L : ℝ} (h : ‖x‖ < L) : x ∈ sbox d L := by
  intro k _
  have h1 := (norm_le_pi_norm x k).trans_lt h
  rw [Real.norm_eq_abs, abs_lt] at h1
  exact ⟨h1.1.le, h1.2⟩

lemma sbox_mono {L L' : ℝ} (h : L ≤ L') : sbox d L ⊆ sbox d L' := fun x hx k hk =>
  ⟨(neg_le_neg h).trans (hx k hk).1, (hx k hk).2.trans_le h⟩

/-- Two finite measures are equal if they agree on the void events of bounded Borel sets. -/
theorem ext_of_void_bounded {μ ν : Measure (Conf d)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (L : ℕ) (B : Set (Pt d)), MeasurableSet B → B ⊆ sbox d L → μ (hit B)ᶜ = ν (hit B)ᶜ) : μ = ν := by
  refine ext_of_void fun B hB => ?_
  have hset : (hit B)ᶜ = ⋂ L : ℕ, (hit (B ∩ sbox d L))ᶜ := by
    ext X
    simp only [mem_compl_iff, mem_iInter, ← not_exists, not_iff_not]
    constructor
    · rintro ⟨x, hx, hxB⟩
      obtain ⟨L, hL⟩ := exists_nat_gt ‖x‖
      exact ⟨L, x, hx, hxB, mem_sbox_of_norm_lt hL⟩
    · rintro ⟨L, x, hx, hxB, _⟩
      exact ⟨x, hx, hxB⟩
  have hanti : Antitone fun L : ℕ => (hit (B ∩ sbox d L))ᶜ := by
    intro L L' hLL'
    refine compl_subset_compl.2 ?_
    rintro X ⟨x, hx, hxB, hxL⟩
    exact ⟨x, hx, hxB, sbox_mono (by exact_mod_cast hLL') hxL⟩
  have hm : ∀ L : ℕ, MeasurableSet (hit (B ∩ sbox d L))ᶜ := fun L =>
    (measurableSet_hit (hB.inter (measurableSet_sbox _))).compl
  have h1 := tendsto_measure_iInter_atTop (μ := μ) (fun L => (hm L).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  have h2 := tendsto_measure_iInter_atTop (μ := ν) (fun L => (hm L).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [← hset] at h1 h2
  refine tendsto_nhds_unique h1 (h2.congr fun L => ?_)
  exact (h L _ (hB.inter (measurableSet_sbox _)) inter_subset_right).symm

lemma shift_preimage_void (v : Pt d) (B : Set (Pt d)) :
    Conf.shift v ⁻¹' (hit B)ᶜ = (hit ((fun x : Pt d => x + v) ⁻¹' B))ᶜ := by
  ext X
  simp only [mem_preimage, mem_compl_iff, hit, Conf.shift, mem_setOf_eq, not_iff_not, Set.Nonempty,
    mem_inter_iff]
  constructor
  · rintro ⟨x, hx, hB⟩; exact ⟨x - v, hx, by simpa using hB⟩
  · rintro ⟨x, hx, hB⟩; exact ⟨x + v, by simpa using hx, hB⟩

lemma HC_of_restrict {X : Conf d} (h : ∀ L : ℕ, HC (X.restrict (sbox d L))) : HC X := by
  intro x hx y hy hne
  obtain ⟨L, hL⟩ := exists_nat_gt (max ‖x‖ ‖y‖)
  exact h L ⟨hx, mem_sbox_of_norm_lt ((le_max_left _ _).trans_lt hL)⟩
    ⟨hy, mem_sbox_of_norm_lt ((le_max_right _ _).trans_lt hL)⟩ hne

/-- The probability of no point in a bounded Borel set converges. -/
lemma LocalConv.void {ω : ℕ → Measure (Conf d)} {ω' : Measure (Conf d)} (h : LocalConv ω ω') {L : ℝ}
    {B : Set (Pt d)} (hB : MeasurableSet B) (hBL : B ⊆ sbox d L) :
    Tendsto (fun n => ω n (hit B)ᶜ) atTop (𝓝 (ω' (hit B)ᶜ)) := by
  have e : (fun X : Conf d => X.restrict (sbox d L)) ⁻¹' (hit B)ᶜ = (hit B)ᶜ := by
    ext X
    simp [hit, Conf.restrict, Set.inter_assoc, Set.inter_eq_right.2 hBL]
  have h1 := h L (hit B)ᶜ (measurableSet_hit hB).compl
  change Tendsto (fun n => ω n ((fun X : Conf d => X.restrict (sbox d L)) ⁻¹' (hit B)ᶜ)) atTop
    (𝓝 (ω' ((fun X : Conf d => X.restrict (sbox d L)) ⁻¹' (hit B)ᶜ))) at h1
  rwa [e] at h1

/-- A probability measure that is a local limit of states is a state. -/
theorem LocalConv.isState {ω : ℕ → Measure (Conf d)} (hω : ∀ n, IsState (ω n)) {ω' : Measure (Conf d)}
    [IsProbabilityMeasure ω'] (h : LocalConv ω ω') : IsState ω' := by
  refine ⟨inferInstance, ?_, fun v => ?_⟩
  · have h1 : ∀ L : ℕ, ∀ᵐ X ∂ω', HC (X.restrict (sbox d L)) := by
      intro L
      have hm : MeasurableSet ((fun X : Conf d => X.restrict (sbox d L)) ⁻¹' {X | HC X}) :=
        measurable_restrict (measurableSet_sbox _) measurableSet_HC
      have h2 : ω' ((fun X : Conf d => X.restrict (sbox d L)) ⁻¹' {X | HC X}) = 1 := by
        refine tendsto_nhds_unique (h L _ measurableSet_HC) (tendsto_const_nhds.congr fun n => ?_)
        haveI := (hω n).prob
        refine (prob_compl_eq_zero_iff hm).1 ?_ |>.symm
        filter_upwards [(hω n).hardcore] with X hX
        exact hX.restrict _
      exact (prob_compl_eq_zero_iff hm).2 h2
    filter_upwards [ae_all_iff.2 h1] with X hX
    exact HC_of_restrict hX
  · haveI := isProb_map (μ := ω') (measurable_shift v)
    refine ext_of_void_bounded fun L B hB hBL => ?_
    have hB' : MeasurableSet ((fun x : Pt d => x + v) ⁻¹' B) := measurable_id.add_const v hB
    have hBL' : (fun x : Pt d => x + v) ⁻¹' B ⊆ sbox d (L + ‖v‖) := by
      intro x hx k hk
      have h1 := hBL hx k hk
      have h2 := abs_le.1 (norm_le_pi_norm v k)
      simp only [Pi.add_apply, mem_Ico] at h1
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    rw [Measure.map_apply (measurable_shift v) (measurableSet_hit hB).compl, shift_preimage_void]
    refine tendsto_nhds_unique (h.void hB' hBL') ((h.void hB hBL).congr fun n => ?_)
    rw [← shift_preimage_void, ← Measure.map_apply (measurable_shift v) (measurableSet_hit hB).compl,
      (hω n).invariant v]

/-! ## The theorem -/

/-- Georgii and Zessin: the translation invariant states whose entropy per volume is at least `-c` are sequentially
compact in the topology of local convergence. -/
theorem statesCompact (d : ℕ) (hd : 1 ≤ d) : StatesCompact d := by
  intro c ω hω hc
  obtain ⟨ν', ψ, hψ, hlim⟩ := CompactSpace.tendsto_subseq fun n => codeLaw (ω n) (hω n)
  haveI : IsProbabilityMeasure ((ν' : Measure (Code d)).map decode) := isProb_map measurable_decode
  have hloc : LocalConv (fun n => ω (ψ n)) ((ν' : Measure (Code d)).map decode) := by
    intro L A hA
    obtain ⟨N, hN, hLN⟩ := exists_cells (d := d) L
    exact tendsto_local hd c (fun n => hω (ψ n)) (fun n => hc (ψ n)) hlim hN (measurableSet_sbox L) hLN hA
  exact ⟨_, hloc.isState fun n => hω (ψ n), ψ, hψ, hloc⟩

end VdW
