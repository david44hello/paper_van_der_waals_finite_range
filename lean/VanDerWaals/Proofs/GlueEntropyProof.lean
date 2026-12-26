-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.GlueEntropyProof5

/-!
# Gluing: the proof of `GlueEntropy`

The inequality for a given function of owners (part 5) is summed over all vectors of patterns. Shearer's inequality (part 2)
bounds the sum of the entropies from below.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InformationTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VdW.Shearer

variable {d m : ℕ}

/-! ## The function of owners -/

lemma own_eq_some_iff (Z : Conf d → Site d → Fin 3) (i : Fin 3) (X : Fin m → Conf d) (b : Site d) (j : Fin m) :
    own Z i X b = some j ↔ Z (X j) b = i ∧ ∀ k < j, Z (X k) b ≠ i := by
  classical
  unfold own
  split_ifs with h
  · rw [Option.some_inj, Fin.find_eq_iff]
  · simp only [reduceCtorEq, false_iff]
    exact fun h1 => h ⟨j, h1.1⟩

/-- The event that the copies have the patterns `zz`. -/
def patBox (Z : Conf d → Site d → Fin 3) {K : ℕ} (zz : Fin m → (Fin d → Fin K) → Fin 3) : Set (Fin m → Conf d) :=
  Set.univ.pi fun j => patEvent Z (zz j)

lemma own_boxSite {Z : Conf d → Site d → Fin 3} {i : Fin 3} {K : ℕ} {zz : Fin m → (Fin d → Fin K) → Fin 3}
    {X : Fin m → Conf d} (hX : X ∈ patBox Z zz) (b : Fin d → Fin K) (j : Fin m) :
    own Z i X (boxSite b) = some j ↔ b ∈ ownS i zz j := by
  have h : ∀ k, Z (X k) (boxSite b) = zz k b := fun k => hX k (mem_univ k) b
  rw [own_eq_some_iff]
  simp [ownS, h]

lemma own_congr {Z : Conf d → Site d → Fin 3} {i : Fin 3} {K : ℕ} {zz : Fin m → (Fin d → Fin K) → Fin 3}
    {X X' : Fin m → Conf d} (hX : X ∈ patBox Z zz) (hX' : X' ∈ patBox Z zz) {s : Site d} (hs : s ∈ latBox d K) :
    own Z i X s = own Z i X' s := by
  obtain ⟨b, rfl⟩ := exists_boxSite hs
  refine Option.ext fun j => ?_
  rw [own_boxSite hX, own_boxSite hX']

lemma full_own {Z : Conf d → Site d → Fin 3} {i : Fin 3} {K : ℕ} {zz : Fin m → (Fin d → Fin K) → Fin 3}
    {X : Fin m → Conf d} (hX : X ∈ patBox Z zz) (l : ℝ) (j : Fin m) :
    full l K (own Z i X) j = blockU l (ownS i zz j) := by
  ext x
  simp only [full, blockU, mem_setOf_eq, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨s, hs, hj, hx⟩
    obtain ⟨b, rfl⟩ := exists_boxSite hs
    exact ⟨b, (own_boxSite hX b j).1 hj, hx⟩
  · rintro ⟨b, hb, hx⟩
    exact ⟨boxSite b, boxSite_mem b, (own_boxSite hX b j).2 hb, hx⟩

lemma Fo_congr (φ J : Pt d → ℝ) (γ μ l : ℝ) {K : ℕ} (C : ℝ) {o o' : Site d → Option (Fin m)}
    (h : ∀ s ∈ latBox d K, o s = o' s) (X : Fin m → Conf d) : Fo φ J γ μ l K C o X = Fo φ J γ μ l K C o' X := by
  classical
  have h1 : ∀ b ∈ latBox d K, ∀ b' ∈ latBox d K, gE φ J γ l o X b b' = gE φ J γ l o' X b b' := by
    intro b hb b' hb'; simp only [gE, h b hb, h b' hb']
  have h2 : ∀ b ∈ latBox d K, gN l o X b = gN l o' X b := by
    intro b hb; simp only [gN, h b hb]
  have h3 : ∀ b ∈ latBox d K, (CutB K o b ↔ CutB K o' b) := by
    intro b hb
    refine exists_congr fun b' => and_congr_right fun hb' => ?_
    rw [h b hb, h b' hb']
  unfold Fo
  rw [Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl (h1 b hb), Finset.sum_congr rfl h2]
  congr 2
  exact Finset.sum_congr rfl fun b hb => by simp only [h3 b hb]

/-! ## Sums over the patterns -/

section Sum

variable {ω : Measure (Conf d)} {Z : Conf d → Site d → Fin 3} {l : ℝ} {K : ℕ}

lemma measurableSet_patBox (hZ : ∀ b, Measurable fun X => Z X b) (zz : Fin m → (Fin d → Fin K) → Fin 3) :
    MeasurableSet (patBox Z zz) := MeasurableSet.univ_pi fun j => measurableSet_patEvent hZ (zz j)

/-- The product measure on a box of patterns is a multiple of the product of the conditional laws. -/
lemma restrict_patBox [IsProbabilityMeasure ω] (hZ : ∀ b, Measurable fun X => Z X b)
    (zz : Fin m → (Fin d → Fin K) → Fin 3) (h0 : ∀ j, ω (patEvent Z (zz j)) ≠ 0) :
    (Measure.pi fun _ : Fin m => ω).restrict (patBox Z zz)
      = (∏ j, ω (patEvent Z (zz j))) • Measure.pi fun j => ProbabilityTheory.cond ω (patEvent Z (zz j)) := by
  haveI := fun j => cond_isProbabilityMeasure (h0 j)
  rw [patBox, Measure.restrict_pi_pi]
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Measure.restrict_apply (hs j), ProbabilityTheory.cond_apply (measurableSet_patEvent hZ _), ← mul_assoc,
    ENNReal.mul_inv_cancel (h0 j) (measure_ne_top _ _), one_mul, inter_comm]

lemma sum_wt_eq_one [IsProbabilityMeasure ω] (hZ : ∀ b, Measurable fun X => Z X b) :
    ∑ zz : Fin m → (Fin d → Fin K) → Fin 3, wt ω Z zz = 1 := by
  classical
  have h := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset ((Fin d → Fin K) → Fin 3)))
    (fun _ z => ω.real (patEvent Z z))
  rw [Fintype.piFinset_univ] at h
  unfold wt
  rw [← h]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [sum_patEvent hZ]; simp

/-- An integral is the sum of the integrals over the boxes of patterns. -/
lemma integral_eq_sum_patBox (hZ : ∀ b, Measurable fun X => Z X b) (P : Measure (Fin m → Conf d))
    {F : (Fin m → Conf d) → ℝ} (hF : ∀ zz : Fin m → (Fin d → Fin K) → Fin 3, IntegrableOn F (patBox Z zz) P) :
    ∫ X, F X ∂P = ∑ zz : Fin m → (Fin d → Fin K) → Fin 3, ∫ X in patBox Z zz, F X ∂P := by
  have hU : ⋃ zz : Fin m → (Fin d → Fin K) → Fin 3, patBox Z zz = (univ : Set (Fin m → Conf d)) := by
    refine eq_univ_of_forall fun X => mem_iUnion.2 ⟨fun j b => Z (X j) (boxSite b), fun j _ b => rfl⟩
  rw [← integral_iUnion_fintype (fun zz => measurableSet_patBox hZ zz) ?_ hF, hU, setIntegral_univ]
  intro zz zz' hne
  rw [Function.onFun, Set.disjoint_left]
  intro X h h'
  exact hne (funext fun j => funext fun b => (h j (mem_univ j) b).symm.trans (h' j (mem_univ j) b))

end Sum

/-! ## The upper bound for the partition function -/

lemma log_xi_box_le {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) (μ : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    Real.log (xi u μ (box d L)) ≤ pressure u μ * (L + R) ^ d := by
  have h1 : ∀ᶠ L' in 𝓝[>] L, Real.log (xi u μ (box d L)) ≤ pressure u μ * (L' + R) ^ d := by
    filter_upwards [self_mem_nhdsWithin] with L' hL'
    have hL'' : L < L' := hL'
    refine le_trans ?_ ((pressure_spec hu μ).2 L' (by linarith))
    refine Real.log_le_log (lt_of_lt_of_le one_pos (one_le_xi hu μ (bdd_box hL) (measurableSet_box L))) ?_
    refine xi_mono hu μ (bdd_box (by linarith)) (measurableSet_box _) (measurableSet_box _) fun x hx k hk => ?_
    exact ⟨(hx k hk).1, (hx k hk).2.trans hL''⟩
  have h2 : Tendsto (fun L' : ℝ => pressure u μ * (L' + R) ^ d) (𝓝[>] L) (𝓝 (pressure u μ * (L + R) ^ d)) :=
    (Continuous.tendsto (by fun_prop) L).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto h2 h1

/-! ## The theorem -/

end VdW.Shearer

namespace VdW

open Shearer

/-- The variational inequality for the glued configuration, with Shearer's inequality for the entropy. -/
theorem glueEntropy (d : ℕ) : GlueEntropy d := by
  classical
  intro _ φ r B M hφ
  obtain ⟨C₀, hC₀⟩ := hφ.bounded
  have hCφ : ∀ x, 1 ≤ eucl x → |φ x| ≤ |C₀| := fun x hx => (hC₀ x hx).trans (le_abs_self _)
  have hr := hφ.one_le
  have hr0 : 0 ≤ r := by linarith
  have hcS : 0 ≤ cSite d r |C₀| |B| := by
    have := siteBound_nonneg (tame_phi hφ (abs_nonneg C₀) hCφ)
    unfold cSite; positivity
  have hst := cStrip_nonneg (d := d) hr0
  refine ⟨(cSite d r |C₀| |B| + |M|) * cStrip d r + d * r, by positivity, ?_⟩
  intro J γ μ l ω Z i m K hJ hB hγ hγ1 hμ hl hrl hlγ hω hfin hZ
  haveI := hω.prob
  have hB' : ∀ x, J x ≤ |B| := fun x => (hB x).trans (le_abs_self _)
  have hl1 : 1 ≤ l := by linarith
  have hl0 : 0 < l := by linarith
  have hu := tame_pot hφ (abs_nonneg C₀) hCφ hJ hB' hγ hγ1
  set C := (cSite d r |C₀| |B| + |M|) * cStrip d r + d * r with hC
  have hCC : (cSite d r |C₀| |B| + |μ|) * cStrip d r + d * r ≤ C := by
    have : |μ| ≤ |M| := hμ.trans (le_abs_self _)
    rw [hC]; gcongr
  set F : (Fin m → Conf d) → ℝ := fun X => Fo φ J γ μ l K C (own Z i X) X with hF
  -- on a box of patterns the function of owners is constant
  have hFbox : ∀ (zz : Fin m → (Fin d → Fin K) → Fin 3) (X₀ : Fin m → Conf d), X₀ ∈ patBox Z zz →
      ∀ X ∈ patBox Z zz, F X = Fo φ J γ μ l K C (own Z i X₀) X := fun zz X₀ hX₀ X hX =>
    Fo_congr φ J γ μ l C (fun s hs => own_congr hX hX₀ hs) X
  have hFi : ∀ zz : Fin m → (Fin d → Fin K) → Fin 3, IntegrableOn F (patBox Z zz) (Measure.pi fun _ => ω) := by
    intro zz
    rcases (patBox Z zz).eq_empty_or_nonempty with h | ⟨X₀, hX₀⟩
    · rw [h]; exact integrableOn_empty
    · refine IntegrableOn.congr_fun (integrable_Fo (μ := μ) (K := K) (o := own Z i X₀) hφ (abs_nonneg C₀) hCφ hJ hB' hγ
        hl1 hlγ C _).integrableOn (fun X hX => (hFbox zz X₀ hX₀ X hX).symm) (measurableSet_patBox hZ.meas zz)
  -- the inequality for one vector of patterns
  set LX := Real.log (xi (pot φ J γ) μ (box d (K * l))) with hLX
  have key : ∀ zz : Fin m → (Fin d → Fin K) → Fin 3, wt ω Z zz *
      ∑ j, entR (ProbabilityTheory.cond ω (patEvent Z (zz j))) (blockU l (ownS i zz j)) ≤
        wt ω Z zz * LX + ∫ X in patBox Z zz, F X ∂(Measure.pi fun _ => ω) := by
    intro zz
    by_cases h0 : ∀ j, ω (patEvent Z (zz j)) ≠ 0
    · haveI := fun j => cond_isProbabilityMeasure (h0 j)
      have hne : ∀ j, (patEvent Z (zz j)).Nonempty := fun j => nonempty_of_measure_ne_zero (h0 j)
      choose X₀ hX₀ using hne
      have hX₀' : X₀ ∈ patBox Z zz := fun j _ => hX₀ j
      have hEm := fun j => measurableSet_patEvent hZ.meas (zz j)
      have h1 := glue_region (μ := μ) (K := K) (o := own Z i X₀) hφ (abs_nonneg C₀) hCφ hJ hB' hγ hγ1 hl1 hrl hlγ hCC
        (fun j => ProbabilityTheory.cond ω (patEvent Z (zz j)))
        (fun j => cond_absolutelyContinuous.ae_le hω.hardcore) (fun j => by
          rw [full_own hX₀']
          exact relEnt_cond_ne_top (hEm j) (h0 j) (bdd_blockU hl0.le _).volume_ne_top (measurableSet_blockU l _)
            (relEnt_ne_top_of_subset hfin (measurableSet_blockU l _) (by positivity) (blockU_subset_box hl0 _)))
      simp_rw [full_own hX₀'] at h1
      have hwt : wt ω Z zz = (∏ j, ω (patEvent Z (zz j))).toReal := by
        rw [ENNReal.toReal_prod]; rfl
      have h2 : ∫ X in patBox Z zz, F X ∂(Measure.pi fun _ => ω) = wt ω Z zz *
          ∫ X, Fo φ J γ μ l K C (own Z i X₀) X
            ∂(Measure.pi fun j => ProbabilityTheory.cond ω (patEvent Z (zz j))) := by
        rw [setIntegral_congr_fun (measurableSet_patBox hZ.meas zz) (hFbox zz X₀ hX₀'),
          restrict_patBox hZ.meas zz h0, integral_smul_measure, smul_eq_mul, hwt]
      rw [h2, ← mul_add]
      exact mul_le_mul_of_nonneg_left h1 (wt_nonneg zz)
    · push Not at h0
      obtain ⟨j, hj⟩ := h0
      have h1 : wt ω Z zz = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by rw [measureReal_def, hj]; rfl)
      have h2 : (Measure.pi fun _ : Fin m => ω) (patBox Z zz) = 0 := by
        rw [patBox, Measure.pi_pi]; exact Finset.prod_eq_zero (Finset.mem_univ j) hj
      rw [h1, zero_mul, zero_mul, Measure.restrict_eq_zero.2 h2, integral_zero_measure, zero_add]
  -- the sum
  have h1 := shearer_domEnt hω hfin hl0 hZ i m K
  have h2 := h1.trans (Finset.sum_le_sum fun zz _ => key zz)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_wt_eq_one hZ.meas, one_mul,
    ← integral_eq_sum_patBox hZ.meas _ hFi] at h2
  have h3 : LX ≤ pressure (pot φ J γ) μ * (K * l + (r + 1 / γ)) ^ d := log_xi_box_le hu μ (by positivity)
  refine h2.trans (add_le_add h3 (le_of_eq ?_))
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [hF, Fo]
  congr 1

end VdW
