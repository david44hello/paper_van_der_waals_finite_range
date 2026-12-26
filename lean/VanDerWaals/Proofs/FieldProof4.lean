-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.GridProof
public import VanDerWaals.Proofs.Field

/-!
# The inequality of Gibbs and the sum over all unions of components
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace VdW

variable {d : ℕ}

/-! ## The inequality of Gibbs -/

/-- One term of the inequality of Gibbs. -/
theorem negMulLog_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Real.negMulLog p ≤ p * (-Real.log q) + (q - p) := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hp.le
  have h3 : p * (q / p - 1) = q - p := by field_simp
  rw [h3] at h2
  rw [Real.negMulLog]
  linarith

/-- If `q` is a weight with sum at most `1` and `q (X) ≥ exp (-F)` almost surely, the entropy of `X` is at most
the mean of `F`. -/
theorem entropy_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*}
    [Fintype ι] {X : Ω → ι} (hX : ∀ z, MeasurableSet {w | X w = z}) {q : ι → ℝ} (hq0 : ∀ z, 0 ≤ q z)
    (hq1 : ∑ z, q z ≤ 1) {F : Ω → ℝ} (hF : Integrable F P) (h : ∀ᵐ w ∂P, Real.exp (-F w) ≤ q (X w)) :
    ∑ z, Real.negMulLog (P.real {w | X w = z}) ≤ ∫ w, F w ∂P := by
  have hU : (⋃ z, {w | X w = z}) = univ := by ext w; simp
  have hdis : Pairwise (Function.onFun Disjoint fun z => {w | X w = z}) := by
    intro z z' hz
    refine disjoint_left.2 fun w h1 h2 => hz ?_
    exact (show X w = z from h1).symm.trans h2
  have hsum : ∀ G : Ω → ℝ, Integrable G P → ∫ w, G w ∂P = ∑ z, ∫ w in {w | X w = z}, G w ∂P := by
    intro G hG
    rw [← integral_iUnion_fintype hX hdis fun z => hG.integrableOn, hU, setIntegral_univ]
  have hone : ∑ z, P.real {w | X w = z} = 1 := by
    have := hsum (fun _ => 1) (integrable_const _)
    simpa using this.symm
  have key : ∀ z, Real.negMulLog (P.real {w | X w = z}) ≤
      (∫ w in {w | X w = z}, F w ∂P) + (q z - P.real {w | X w = z}) := by
    intro z
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := P) (s := {w | X w = z})) with h0 | h0
    · have h1 : P {w | X w = z} = 0 := by
        rcases (ENNReal.toReal_eq_zero_iff _).1 h0.symm with h1 | h1
        · exact h1
        · exact absurd h1 (measure_ne_top _ _)
      rw [← h0, Real.negMulLog_zero, setIntegral_measure_zero _ h1]
      linarith [hq0 z]
    · have h1 : ∀ᵐ w ∂(P.restrict {w | X w = z}), Real.exp (-F w) ≤ q z := by
        filter_upwards [ae_restrict_of_ae h, ae_restrict_mem (hX z)] with w h1 h2
        rwa [show X w = z from h2] at h1
      have h2 : 0 < q z := by
        have h3 : (P.restrict {w | X w = z}) ≠ 0 := by
          intro h3
          rw [Measure.restrict_eq_zero] at h3
          rw [Measure.real, h3] at h0
          simp at h0
        have : NeBot (ae (P.restrict {w | X w = z})) := ae_neBot.2 h3
        obtain ⟨w, hw⟩ := h1.exists
        exact (Real.exp_pos _).trans_le hw
      refine (negMulLog_le h0 h2).trans ?_
      have h3 : ∫ w in {w | X w = z}, (-Real.log (q z)) ∂P ≤ ∫ w in {w | X w = z}, F w ∂P := by
        refine integral_mono_ae (integrable_const _) hF.integrableOn ?_
        filter_upwards [h1] with w hw
        have := (Real.le_log_iff_exp_le h2).2 hw
        linarith
      rw [setIntegral_const, smul_eq_mul] at h3
      linarith
  calc ∑ z, Real.negMulLog (P.real {w | X w = z})
      ≤ ∑ z, ((∫ w in {w | X w = z}, F w ∂P) + (q z - P.real {w | X w = z})) :=
        Finset.sum_le_sum fun z _ => key z
    _ = (∫ w, F w ∂P) + (∑ z, q z - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hone, ← hsum F hF]
    _ ≤ ∫ w, F w ∂P := by linarith

/-! ## The components of a finite set -/

open Classical in
/-- The components of a finite set. -/
noncomputable def comps (g : Finset (Site d)) : Finset (Finset (Site d)) :=
  g.powerset.filter fun c => IsComp (g : Set (Site d)) (c : Set (Site d))

/-- The members of `comps g` are the components of `g`. -/
theorem mem_comps {g c : Finset (Site d)} : c ∈ comps g ↔ IsComp (g : Set (Site d)) (c : Set (Site d)) := by
  classical
  simp only [comps, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  exact fun h => Finset.coe_subset.1 h.sub

/-- Each block of a finite set lies in a component. -/
theorem exists_comps {g : Finset (Site d)} {x : Site d} (hx : x ∈ g) : ∃ c ∈ comps g, x ∈ c := by
  classical
  have h1 : IsComp (g : Set (Site d)) {y | Conn (g : Set (Site d)) x y} := ⟨x, hx, rfl⟩
  have h2 : {y | Conn (g : Set (Site d)) x y}.Finite := g.finite_toSet.subset h1.sub
  exact ⟨h2.toFinset, mem_comps.2 (by simpa using h1), by simpa using Conn.refl (A := (g : Set (Site d))) hx⟩

open Classical in
/-- A finite set is the union of its components. -/
theorem biUnion_comps (g : Finset (Site d)) : (comps g).biUnion id = g := by
  ext x
  simp only [Finset.mem_biUnion, id]
  exact ⟨fun ⟨c, hc, hx⟩ => (mem_comps.1 hc).sub hx, fun hx => exists_comps hx⟩

/-- A finite set is determined by its components. -/
theorem comps_injective : Function.Injective (comps (d := d)) := by
  classical
  intro g g' h
  rw [← biUnion_comps g, h, biUnion_comps]

/-- The numbers of blocks of the components add up to the number of blocks. -/
theorem sum_card_comps (g : Finset (Site d)) : ∑ c ∈ comps g, c.card = g.card := by
  classical
  conv_rhs => rw [← biUnion_comps g]
  rw [Finset.card_biUnion]
  · rfl
  · intro c hc c' hc' hne
    rcases (mem_comps.1 hc).eq_or_disjoint (mem_comps.1 hc') with h | h
    · exact absurd (Finset.coe_injective h) hne
    · exact Finset.disjoint_coe.1 h

/-- There are at most as many components as blocks. -/
theorem card_comps_le (g : Finset (Site d)) : (comps g).card ≤ g.card := by
  rw [← sum_card_comps g, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun c hc => ?_
  exact Finset.card_pos.2 (by simpa using (mem_comps.1 hc).isConn.1)

/-- The sum over all subsets of `B` of the products of the weights of the components. -/
theorem sum_prod_comps (B : Finset (Site d)) {r : Finset (Site d) → ℝ} (hr : ∀ c, 0 ≤ r c) :
    ∑ g ∈ B.powerset, ∏ c ∈ comps g, r c ≤ Real.exp (∑ c ∈ B.powerset, r c) := by
  classical
  calc ∑ g ∈ B.powerset, ∏ c ∈ comps g, r c
      = ∑ t ∈ B.powerset.image comps, ∏ c ∈ t, r c :=
        (Finset.sum_image (f := fun t : Finset (Finset (Site d)) => ∏ c ∈ t, r c)
          fun g _ g' _ h => comps_injective h).symm
    _ ≤ ∑ t ∈ B.powerset.powerset, ∏ c ∈ t, r c := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun t _ _ => Finset.prod_nonneg fun c _ => hr c
        intro t ht
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 ht
        refine Finset.mem_powerset.2 fun c hc => Finset.mem_powerset.2 ?_
        exact (Finset.coe_subset.1 (mem_comps.1 hc).sub).trans (Finset.mem_powerset.1 hg)
    _ = ∏ c ∈ B.powerset, (1 + r c) := (Finset.prod_one_add _).symm
    _ ≤ ∏ c ∈ B.powerset, Real.exp (r c) :=
        Finset.prod_le_prod₀ (fun c _ => by linarith [hr c]) fun c _ => by
          linarith [Real.add_one_le_exp (r c)]
    _ = Real.exp (∑ c ∈ B.powerset, r c) := (Real.exp_sum _ _).symm

/-- A lower bound for the product of the weights of the components. -/
theorem exp_le_prod_comps {g : Finset (Site d)} {r : Finset (Site d) → ℝ} {a : ℝ}
    (h : ∀ c ∈ comps g, Real.exp (-a * c.card) ≤ r c) :
    Real.exp (-a * g.card) ≤ ∏ c ∈ comps g, r c := by
  calc Real.exp (-a * g.card) = ∏ c ∈ comps g, Real.exp (-a * c.card) := by
        rw [← Real.exp_sum, ← Finset.mul_sum, ← sum_card_comps g]
        push_cast
        rfl
    _ ≤ ∏ c ∈ comps g, r c := Finset.prod_le_prod₀ (fun c _ => (Real.exp_pos _).le) h

end VdW
