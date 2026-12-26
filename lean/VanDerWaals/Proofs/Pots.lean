-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.Heart

/-!
# The pair energy of the model satisfies the finite volume assumptions, and small facts on blocks
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace VdW

variable {d : ℕ}

lemma IsShortForce.tame {φ : Pt d → ℝ} {r : ℝ} (h : IsShortForce φ r) : ∃ C, Tame φ r C := by
  obtain ⟨C, hC⟩ := h.bounded
  exact ⟨max C 0, h.one_le, le_max_right _ _, h.even, h.measurable,
    fun x hx => (hC x hx).trans (le_max_left _ _), fun x hx => h.range x (hx.le.trans (norm_le_eucl x))⟩

lemma not_mem_cube_of_norm {x : Pt d} (hx : 1 < ‖x‖) : x ∉ Set.univ.pi (fun _ : Fin d => Icc (-1 : ℝ) 1) := by
  intro h
  have : ‖x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => by
    rw [Real.norm_eq_abs, abs_le]; exact h k (mem_univ k)
  linarith

lemma IsLongForce.kac_zero {J : Pt d → ℝ} (hJ : IsLongForce J) {γ : ℝ} (hγ : 0 < γ) {x : Pt d}
    (hx : 1 / γ < ‖x‖) : kac J γ x = 0 := by
  rw [kac, hJ.support, mul_zero]
  refine not_mem_cube_of_norm ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hγ]
  rwa [div_lt_iff₀ hγ, mul_comm] at hx

/-- The pair energy of the model, with constants that do not depend on `γ ≤ 1`. -/
lemma tame_pot {φ J : Pt d → ℝ} {r B Cφ : ℝ} (hφ : Tame φ r Cφ) (hJ : IsLongForce J) (hB : ∀ x, J x ≤ B)
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) : Tame (pot φ J γ) (r + 1 / γ) (Cφ + B) := by
  have hB0 : 0 ≤ B := (hJ.nonneg 0).trans (hB 0)
  have h1 : 0 < 1 / γ := by positivity
  refine ⟨by linarith [hφ.one_le], by linarith [hφ.nonneg], ?_, ?_, ?_, ?_⟩
  · intro x; simp only [pot]; rw [hφ.even, smul_neg, hJ.even]
  · unfold pot
    exact hφ.measurable.sub ((hJ.measurable.comp (measurable_const_smul γ)).const_mul _)
  · intro x hx
    have h2 : |γ ^ d * J (γ • x)| ≤ B := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) (hJ.nonneg _))]
      calc γ ^ d * J (γ • x) ≤ 1 * B := mul_le_mul (pow_le_one₀ hγ.le hγ1) (hB _) (hJ.nonneg _) zero_le_one
        _ = B := one_mul B
    calc |pot φ J γ x| ≤ |φ x| + |γ ^ d * J (γ • x)| := abs_sub _ _
      _ ≤ _ := add_le_add (hφ.bounded x hx) h2
  · intro x hx
    have h3 := hJ.kac_zero hγ (x := x) (by linarith [hφ.one_le])
    rw [kac] at h3
    rw [pot, hφ.range x (by linarith), h3, sub_zero]

lemma IsLongForce.smul {J : Pt d → ℝ} (hJ : IsLongForce J) {t : ℝ} (ht : 0 < t) :
    IsLongForce fun x => t * J x := by
  obtain ⟨C, hC⟩ := hJ.bounded
  refine ⟨fun x => mul_nonneg ht.le (hJ.nonneg x), fun x => by rw [hJ.even], hJ.measurable.const_mul t,
    ⟨t * C, fun x => mul_le_mul_of_nonneg_left (hC x) ht.le⟩, ?_, fun x hx => by rw [hJ.support x hx, mul_zero], ?_⟩
  · filter_upwards [hJ.continuous_ae] with x hx
    exact continuousAt_const.mul hx
  · rw [integral_const_mul]; exact mul_pos ht hJ.integral_pos

lemma IsLongForce.integrable {J : Pt d → ℝ} (hJ : IsLongForce J) : Integrable J := by
  obtain ⟨C, hC⟩ := hJ.bounded
  have h0 : ∀ x, x ∉ Set.univ.pi (fun _ : Fin d => Icc (-1 : ℝ) 1) → J x = 0 := hJ.support
  have hm : MeasurableSet (Set.univ.pi (fun _ : Fin d => Icc (-1 : ℝ) 1)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  rw [← integrableOn_iff_integrable_of_support_subset
    (s := Set.univ.pi (fun _ : Fin d => Icc (-1 : ℝ) 1)) (fun x hx => by_contra fun h => hx (h0 x h))]
  refine Measure.integrableOn_of_bounded (M := C) ?_ hJ.measurable.aestronglyMeasurable ?_
  · rw [volume_pi_pi]; exact ENNReal.prod_ne_top fun k _ => by simp
  · refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (hJ.nonneg x)]; exact hC x

/-! ## Blocks -/

lemma cross_comm {u : Pt d → ℝ} (hu : ∀ x, u (-x) = u x) (X Y : Conf d) (U V : Set (Pt d)) :
    cross u X U Y V = cross u Y V X U := by
  classical
  rw [cross, cross, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x = y
  · simp [h]
  · rw [if_neg h, if_neg (Ne.symm h), ← hu, neg_sub]

lemma core_shift (X : Conf d) (v : Pt d) : core (X.shift v) = (core X).shift v := by
  by_cases h : HC X
  · rw [core_eq h, core_eq (h.shift v)]
  · have h' : ¬ HC (X.shift v) := fun hh => h ((HC_shift_iff v).1 hh)
    unfold core
    rw [if_neg h, if_neg h']
    ext x; simp [emptyConf, Conf.shift]

lemma blk_preimage (l : ℝ) (a b : Site d) :
    (fun x : Pt d => x + -(corner l a)) ⁻¹' blk l b = blk l (a + b) := by
  rw [blk, cube_preimage, blk]
  congr 1
  funext k; simp [corner]; ring

lemma num_shift (l : ℝ) (X : Conf d) (a b : Site d) :
    num l (X.shift (-(corner l a))) b = num l X (a + b) := by
  rw [num, num, core_shift, ptsIn_shift, Finset.card_map, blk_preimage]

lemma nn_shift (l r : ℝ) (X : Conf d) (a b : Site d) :
    nn l r (X.shift (-(corner l a))) b = nn l r X (a + b) := by
  rw [nn, nn, num_shift]

lemma eb_shift (u : Pt d → ℝ) (l : ℝ) (X Y : Conf d) (a b b' : Site d) :
    eb u l (X.shift (-(corner l a))) (Y.shift (-(corner l a))) b b' = eb u l X Y (a + b) (a + b') := by
  rw [eb, eb, core_shift, core_shift, cross_shift, blk_preimage, blk_preimage]

lemma measurable_num (l : ℝ) (hl : 0 ≤ l) (b : Site d) : Measurable fun X : Conf d => num l X b :=
  measurable_card measurable_core HC_core (bdd_cube _ hl) (measurableSet_cube _ _)

lemma measurable_nn (l r : ℝ) (hl : 0 ≤ l) (b : Site d) : Measurable fun X : Conf d => nn l r X b :=
  (measurable_num l hl b).div_const _

lemma measurable_eb {u : Pt d → ℝ} (hu : Measurable u) (l : ℝ) (hl : 0 ≤ l) (b b' : Site d) :
    Measurable fun X : Conf d => eb u l X X b b' :=
  measurable_cross hu measurable_core HC_core measurable_core HC_core (bdd_cube _ hl) (measurableSet_cube _ _)
    (bdd_cube _ hl) (measurableSet_cube _ _)

lemma num_nonneg (l : ℝ) (X : Conf d) (b : Site d) : 0 ≤ num l X b := by unfold num; positivity

lemma nn_nonneg {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (X : Conf d) (b : Site d) : 0 ≤ nn l r X b :=
  div_nonneg (num_nonneg _ _ _) (by positivity)

/-- The bound for the coarse densities. -/
noncomputable def nmax (d : ℕ) : ℝ := ((d : ℝ) + 3) ^ d

lemma nmax_pos : 0 < nmax d := by unfold nmax; positivity

lemma num_le {l : ℝ} (hl : 1 ≤ l) (X : Conf d) (b : Site d) : num l X b ≤ nmax d * l ^ d := by
  have h := card_ptsIn_rect (HC_core X) (corner l b) (fun _ => l) fun _ => by linarith
  refine h.trans ?_
  rw [cellBound, Finset.prod_const, Finset.card_univ, Fintype.card_fin, nmax, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) d

lemma nn_le {l r : ℝ} (hl : 1 ≤ l) (hr : 0 ≤ r) (X : Conf d) (b : Site d) : nn l r X b ≤ nmax d := by
  have h0 : 0 < (l + r) ^ d := by positivity
  rw [nn, div_le_iff₀ h0]
  refine (num_le hl X b).trans (mul_le_mul_of_nonneg_left ?_ nmax_pos.le)
  exact pow_le_pow_left₀ (by linarith) (by linarith) d

lemma abs_eb_le {u : Pt d → ℝ} {R C : ℝ} (hu : Tame u R C) {l : ℝ} (hl : 1 ≤ l) (X : Conf d) (b b' : Site d) :
    |eb u l X X b b'| ≤ nmax d * l ^ d * siteBound d R C := by
  have h := abs_cross_le hu (HC_core X) (bdd_cube (corner l b) (by linarith : (0:ℝ) ≤ l))
    (bdd_cube (corner l b') (by linarith : (0:ℝ) ≤ l))
  exact h.trans (mul_le_mul_of_nonneg_right (num_le hl X b) (siteBound_nonneg hu))

end VdW
